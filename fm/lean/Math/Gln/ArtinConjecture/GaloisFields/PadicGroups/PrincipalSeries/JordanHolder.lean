import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
import Mathlib.Order.JordanHolder
import Mathlib.RepresentationTheory.Irreducible
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesJordanHolder
open ArtinGalois.PrincipalSeriesJacquet Matrix
open scoped Classical
variable {x : LocalCorrespondence.LF} {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {ρ : Representation ℂ (x.G n) E}

def Fac (P Q : Subrepresentation ρ) (τ : LocalCorrespondence.Irr x n) : Prop :=
  P ≤ Q ∧ ∃ T : E →ₗ[ℂ] τ.V, (∀ v, ∃ f ∈ Q, T f = v) ∧
    (∀ f ∈ Q, T f = 0 ↔ f ∈ P) ∧ ∀ g, ∀ f ∈ Q, T (ρ g f) = τ.π g (T f)

theorem surj {τ : LocalCorrespondence.Irr x n} (R : Subrepresentation ρ) (T : E →ₗ[ℂ] τ.V)
    (h : ∀ g, ∀ f ∈ R, T (ρ g f) = τ.π g (T f)) (h0 : ∃ f ∈ R, T f ≠ 0) : ∀ v, ∃ f ∈ R, T f = v := by
  let I : Subrepresentation τ.π := ⟨R.toSubmodule.map T, by
    rintro g _ ⟨f, hf, rfl⟩
    exact ⟨ρ g f, R.apply_mem_toSubmodule g hf, h g f hf⟩⟩
  obtain ⟨f, hf, hne⟩ := h0
  have := τ.irr
  rcases eq_bot_or_eq_top I with e | e
  · exfalso
    have hm : T f ∈ I := ⟨f, hf, rfl⟩
    rw [e] at hm
    exact hne hm
  · intro v
    have hm : v ∈ I := by rw [e]; trivial
    exact hm

theorem iso {τ σ : LocalCorrespondence.Irr x n} (U : Subrepresentation ρ) (S : E →ₗ[ℂ] τ.V) (T : E →ₗ[ℂ] σ.V)
    (hS : ∀ g, ∀ f ∈ U, S (ρ g f) = τ.π g (S f)) (hT : ∀ g, ∀ f ∈ U, T (ρ g f) = σ.π g (T f))
    (hsurj : ∀ v, ∃ f ∈ U, S f = v) (hne : ∃ f ∈ U, T f ≠ 0) (hk : ∀ f ∈ U, S f = 0 → T f = 0) :
    τ.Iso σ := by
  obtain ⟨s, hs⟩ := (S ∘ₗ U.toSubmodule.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun v => by obtain ⟨f, hf, e⟩ := hsurj v; exact ⟨⟨f, hf⟩, e⟩)
  let L : τ.V →ₗ[ℂ] σ.V := T ∘ₗ U.toSubmodule.subtype ∘ₗ s
  have hL : ∀ f ∈ U, L (S f) = T f := by
    intro f hf
    have e : S (s (S f) : E) = S f := LinearMap.congr_fun hs (S f)
    have := hk _ (U.toSubmodule.sub_mem (s (S f)).2 hf) (by rw [map_sub, e, sub_self])
    rwa [map_sub, sub_eq_zero] at this
  let F : Representation.IntertwiningMap τ.π σ.π := ⟨L, fun g => LinearMap.ext fun v => by
    obtain ⟨f, hf, rfl⟩ := hsurj v
    show L (τ.π g (S f)) = σ.π g (L (S f))
    rw [← hS g f hf, hL f hf, hL _ (U.apply_mem_toSubmodule g hf), hT g f hf]⟩
  have := τ.irr
  have := σ.irr
  rcases Representation.IsIrreducible.bijective_or_eq_zero F with hb | h0
  · refine ⟨LinearEquiv.ofBijective L hb, fun g a => ?_⟩
    obtain ⟨f, hf, rfl⟩ := hsurj a
    simp [← hS g f hf, hL f hf, hL _ (U.apply_mem_toSubmodule g hf), hT g f hf]
  · obtain ⟨f, hf, hf0⟩ := hne
    exact absurd ((hL f hf).symm.trans (congrArg (fun M : Representation.IntertwiningMap τ.π σ.π => M (S f)) h0)) hf0

theorem Fac.ne_zero {P Q : Subrepresentation ρ} {τ : LocalCorrespondence.Irr x n} (T : E →ₗ[ℂ] τ.V)
    (h : ∀ v, ∃ f ∈ Q, T f = v) : ∃ f ∈ Q, T f ≠ 0 := by
  have := τ.irr
  by_contra! hh
  have hz : ∀ v : τ.V, v = 0 := fun v => by obtain ⟨f, hf, rfl⟩ := h v; exact hh f hf
  exact bot_ne_top (α := Subrepresentation τ.π) (SetLike.ext fun v => ⟨fun _ => trivial, fun _ => hz v⟩)

theorem Fac.unique {P Q : Subrepresentation ρ} {τ σ : LocalCorrespondence.Irr x n} (h : Fac P Q τ) (h' : Fac P Q σ) : τ.Iso σ := by
  obtain ⟨-, S, s1, s2, s3⟩ := h
  obtain ⟨-, T, t1, t2, t3⟩ := h'
  exact iso Q S T s3 t3 s1 (Fac.ne_zero (P := P) T t1) fun f hf e => (t2 f hf).2 ((s2 f hf).1 e)

theorem Fac.covBy {P Q : Subrepresentation ρ} {τ : LocalCorrespondence.Irr x n} (h : Fac P Q τ) : P ⋖ Q := by
  obtain ⟨hle, T, t1, t2, t3⟩ := h
  obtain ⟨f, hf, hne⟩ := Fac.ne_zero (P := P) T t1
  refine ⟨lt_of_le_of_ne hle fun e => hne ((t2 f hf).2 (e ▸ hf)), fun R hPR hRQ => ?_⟩
  by_cases h0 : ∃ r ∈ R, T r ≠ 0
  · refine hRQ.not_ge fun q hq => ?_
    obtain ⟨r, hr, e⟩ := surj R T (fun g r hr => t3 g r (hRQ.le hr)) h0 (T q)
    have hd : q - r ∈ Q.toSubmodule := Q.toSubmodule.sub_mem hq (hRQ.le hr)
    have hP : q - r ∈ P := (t2 _ hd).1 (by rw [map_sub, e, sub_self])
    have := R.toSubmodule.add_mem (hPR.le hP) hr
    simp only [sub_add_cancel] at this
    exact this
  · push Not at h0
    exact hPR.not_ge fun r hr => (t2 r (hRQ.le hr)).1 (h0 r hr)

instance instIsModularLatticeSubrepresentationComplexG : IsModularLattice (Subrepresentation ρ) :=
  ⟨fun {a} b {c} h => show ((a ⊔ b) ⊓ c).toSubmodule ≤ (a ⊔ b ⊓ c).toSubmodule by
    simp only [Subrepresentation.toSubmodule_sup, Subrepresentation.toSubmodule_inf]
    exact IsModularLattice.sup_inf_le_assoc_of_le _ h⟩

theorem fac_sup_iff (P Q : Subrepresentation ρ) (τ : LocalCorrespondence.Irr x n) : Fac P (P ⊔ Q) τ ↔ Fac (P ⊓ Q) Q τ := by
  constructor
  · rintro ⟨-, T, t1, t2, t3⟩
    have hQ : ∀ f ∈ Q, f ∈ P ⊔ Q := fun f hf => (le_sup_right : Q ≤ P ⊔ Q) hf
    refine ⟨inf_le_right, T, fun v => ?_, fun f hf => ?_, fun g f hf => t3 g f (hQ f hf)⟩
    · obtain ⟨f, hf, rfl⟩ := t1 v
      have hf' : f ∈ (P ⊔ Q).toSubmodule := hf
      rw [Subrepresentation.toSubmodule_sup, Submodule.mem_sup] at hf'
      obtain ⟨a, ha, b, hb, rfl⟩ := hf'
      refine ⟨b, hb, ?_⟩
      rw [map_add, (t2 a ((le_sup_left : P ≤ P ⊔ Q) ha)).2 ha, zero_add]
    · exact (t2 f (hQ f hf)).trans ⟨fun a => ⟨a, hf⟩, fun a => a.1⟩
  · rintro ⟨-, T, t1, t2, t3⟩
    let h := P.toSubmodule.mkQ ∘ₗ Q.toSubmodule.subtype
    obtain ⟨s, hs⟩ := h.rangeRestrict.exists_rightInverse_of_surjective h.range_rangeRestrict
    obtain ⟨u, hu⟩ := LinearMap.exists_extend (T ∘ₗ Q.toSubmodule.subtype ∘ₗ s)
    let T' : E →ₗ[ℂ] τ.V := u ∘ₗ P.toSubmodule.mkQ
    have hP : ∀ a ∈ P, T' a = 0 := fun a ha => by
      show u (P.toSubmodule.mkQ a) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 ha, map_zero]
    have hQ : ∀ b ∈ Q, T' b = T b := by
      intro b hb
      have e1 : T' b = T (s (h.rangeRestrict ⟨b, hb⟩) : E) := LinearMap.congr_fun hu (h.rangeRestrict ⟨b, hb⟩)
      have e2 : h (s (h.rangeRestrict ⟨b, hb⟩)) = h ⟨b, hb⟩ :=
        congrArg Subtype.val (LinearMap.congr_fun hs (h.rangeRestrict ⟨b, hb⟩))
      have e3 : (s (h.rangeRestrict ⟨b, hb⟩) : E) - b ∈ P.toSubmodule := (Submodule.Quotient.eq _).1 e2
      have e4 := (t2 _ (Q.toSubmodule.sub_mem (s (h.rangeRestrict ⟨b, hb⟩)).2 hb)).2
        ⟨e3, Q.toSubmodule.sub_mem (s (h.rangeRestrict ⟨b, hb⟩)).2 hb⟩
      rw [map_sub, sub_eq_zero] at e4
      exact e1.trans e4
    refine ⟨le_sup_left, T', fun v => ?_, fun f hf => ?_, fun g f hf => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := t1 v
      exact ⟨b, (le_sup_right : Q ≤ P ⊔ Q) hb, hQ b hb⟩
    all_goals
      have hf' : f ∈ (P ⊔ Q).toSubmodule := hf
      rw [Subrepresentation.toSubmodule_sup, Submodule.mem_sup] at hf'
      obtain ⟨a, ha, b, hb, rfl⟩ := hf'
    · rw [map_add, hP a ha, hQ b hb, zero_add, t2 b hb]
      exact ⟨fun h => P.toSubmodule.add_mem ha h.1,
        fun h => ⟨(P.toSubmodule.add_mem_iff_right ha).1 h, hb⟩⟩
    · rw [map_add (ρ g), map_add T', map_add T', hP a ha, hP _ (P.apply_mem_toSubmodule g ha), hQ b hb,
        hQ _ (Q.apply_mem_toSubmodule g hb), zero_add, zero_add, t3 g b hb]

theorem perm {m m' : ℕ} {τ : Fin m → LocalCorrespondence.Irr x n} {τ' : Fin m' → LocalCorrespondence.Irr x n}
    (W : Fin (m + 1) → Subrepresentation ρ) (W' : Fin (m' + 1) → Subrepresentation ρ)
    (h0 : W 0 = W' 0) (hl : W (Fin.last m) = W' (Fin.last m'))
    (h : ∀ k : Fin m, Fac (W k.castSucc) (W k.succ) (τ k))
    (h' : ∀ k : Fin m', Fac (W' k.castSucc) (W' k.succ) (τ' k)) :
    ∃ p : Fin m ≃ Fin m', ∀ k, (τ k).Iso (τ' (p k)) := by
  let s₁ : CompositionSeries (Subrepresentation ρ) := ⟨m, W, fun k => (h k).covBy⟩
  let s₂ : CompositionSeries (Subrepresentation ρ) := ⟨m', W', fun k => (h' k).covBy⟩
  obtain ⟨p, hp⟩ := CompositionSeries.jordan_holder s₁ s₂ h0 hl
  refine ⟨p, fun k => ?_⟩
  have he := JordanHolderLattice.Iso.rel (fun a b => ∀ σ, Fac a.1 a.2 σ ↔ Fac b.1 b.2 σ)
    (fun _ => Iff.rfl) (fun e σ => (e σ).symm) (fun e e' σ => (e σ).trans (e' σ))
    (fun {a b} _ σ => fac_sup_iff a b σ) (hp k)
  exact Fac.unique ((he (τ k)).1 (h k)) (h' (p k))

theorem con {m : ℕ} {τ : Fin m → LocalCorrespondence.Irr x n} {σ : LocalCorrespondence.Irr x n} (W : Fin (m + 1) → Subrepresentation ρ)
    (h : ∀ k : Fin m, Fac (W k.castSucc) (W k.succ) (τ k)) {A B : Subrepresentation ρ}
    (h0 : W 0 ≤ A) (hB : B ≤ W (Fin.last m)) (hAB : Fac A B σ) : ∃ k, (τ k).Iso σ := by
  obtain ⟨hle, T, t1, t2, t3⟩ := hAB
  by_contra hno
  have key : ∀ k, B ⊓ W k ≤ A := by
    intro k
    induction k using Fin.induction with
    | zero => exact inf_le_right.trans h0
    | succ k ih =>
      intro f hf
      by_contra hfA
      obtain ⟨-, S, -, s2, s3⟩ := h k
      have hs : S f ≠ 0 := fun e => hfA (ih ⟨hf.1, (s2 f hf.2).1 e⟩)
      refine hno ⟨k, iso (B ⊓ W k.succ) S T (fun g a ha => s3 g a ha.2) (fun g a ha => t3 g a ha.1)
        (surj _ S (fun g a ha => s3 g a ha.2) ⟨f, hf, hs⟩) ⟨f, hf, fun e => hfA ((t2 f hf.1).1 e)⟩
        fun a ha e => (t2 a ha.1).2 (ih ⟨ha.1, (s2 a ha.2).1 e⟩)⟩
  obtain ⟨f, hf, hne⟩ := Fac.ne_zero (P := A) T t1
  exact hne ((t2 f hf).2 (key _ ⟨hf, hB hf⟩))

def sub (W : Submodule ℂ (x.G n → ℂ)) (h : Stab W) : Subrepresentation (rr (x := x) (n := n)) :=
  ⟨W, fun g f hf => h g f hf⟩

theorem fac_of {W1 W2 : Submodule ℂ (x.G n → ℂ)} {τ : LocalCorrespondence.Irr x n} (h : IsFac W1 W2 τ) :
    Fac (sub W1 h.2.1) (sub W2 h.2.2.1) τ := by
  obtain ⟨hle, -, -, T, t1, t2, t3⟩ := h
  exact ⟨hle, T, fun v => (Set.ext_iff.1 t1 v).2 trivial, t2, t3⟩

theorem stable_of_compositionSeries (C : Fin n → (x.Kˣ →* ℂˣ)) {m : ℕ} {τ : Fin m → LocalCorrespondence.Irr x n}
    {W : Fin (m + 1) → Submodule ℂ (x.G n → ℂ)} (h0 : W 0 = ⊥)
    (h : ∀ k : Fin m, IsFac (W k.castSucc) (W k.succ) (τ k)) (k : Fin (m + 1)) : Stab (W k) := by
  induction k using Fin.cases with
  | zero => rw [h0]; intro g f hf; rw [(Submodule.mem_bot ℂ).1 hf, map_zero]; exact Submodule.zero_mem _
  | succ k => exact (h k).2.2.1

end ArtinGaloisProofs.PrincipalSeriesJordanHolder

open ArtinGaloisProofs.PrincipalSeriesJordanHolder in
theorem ArtinGalois.PrincipalSeriesJacquet.jordanHolderPrincipalSeries_holds : ArtinGalois.PrincipalSeriesJacquet.JordanHolderPrincipalSeries := by
  unfold ArtinGalois.PrincipalSeriesJacquet.JordanHolderPrincipalSeries
  rintro x n C m τ ⟨W, h0, hl, h⟩
  have hs := stable_of_compositionSeries C h0 h
  refine ⟨?_, ?_⟩
  · rintro m' τ' ⟨W', h0', hl', h'⟩
    have hs' := stable_of_compositionSeries C h0' h'
    exact perm (fun k => sub (W k) (hs k)) (fun k => sub (W' k) (hs' k))
      (Subrepresentation.toSubmodule_injective (h0.trans h0'.symm))
      (Subrepresentation.toSubmodule_injective (hl.trans hl'.symm))
      (fun k => fac_of (h k)) fun k => fac_of (h' k)
  · rintro σ ⟨W1, W2, hle, hf⟩
    exact con (fun k => sub (W k) (hs k)) (fun k => fac_of (h k))
      (show W 0 ≤ W1 by rw [h0]; exact bot_le) (show W2 ≤ W (Fin.last m) by rw [hl]; exact hle) (fac_of hf)
