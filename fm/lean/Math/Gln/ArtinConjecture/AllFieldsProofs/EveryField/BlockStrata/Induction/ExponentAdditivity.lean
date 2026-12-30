import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Induction.Surjectivity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.RestrictedSystems
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.ParabolicLinearAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation.LeviFactorOperator
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

section lin
variable {R M₁ M₂ : Type} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

theorem pow_comm' {F : M₁ →ₗ[R] M₂} {T₁ : Module.End R M₁} {T₂ : Module.End R M₂} (h : ∀ x, F (T₁ x) = T₂ (F x))
    (c : R) (j : ℕ) (x : M₁) :
    F (((T₁ - c • LinearMap.id : Module.End R M₁) ^ j) x) = ((T₂ - c • LinearMap.id : Module.End R M₂) ^ j) (F x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, h]

end lin

section sys
variable {R Γ I A A' A'' : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup A''] [Module R A''] {Φ : Sys R Γ I A} {Ψ : Sys R Γ I A'} {Θ : Sys R Γ I A''} {f : A → A'} {g : A' → A''}

theorem map_comm (m : Φ.IsMap Ψ id id f) {q q' : Γ → Γ} {π : I → I} {σ : A → A} {τ : A' → A'}
    (hσ : Φ.IsMap Φ q π σ) (hτ : Ψ.IsMap Ψ q' π τ) (eq : ∀ a, f (σ a) = τ (f a)) (x : Φ.Ch) :
    Φ.map Ψ id f (Φ.map Φ π σ x) = Ψ.map Ψ π τ (Φ.map Ψ id f x) :=
  LinearMap.congr_fun (f := Φ.map Ψ id f ∘ₗ Φ.map Φ π σ) (g := Ψ.map Ψ π τ ∘ₗ Φ.map Ψ id f)
    (Sys.hom_ext fun s hs a ha => by
      have k : f a ∈ Ψ.sub s := by simpa using m.sub s hs a ha
      simp only [LinearMap.comp_apply, hσ.map_of ha, m.map_of (hσ.sub s hs a ha), m.map_of ha, List.map_id,
        hτ.map_of k, eq]) x

theorem map_inj (v : Φ.Valid) (w : Ψ.Valid) (m : Φ.IsMap Ψ id id f)
    (h : ∀ s, s ≠ [] → ∀ a, f a ∈ Ψ.null s → a ∈ Φ.null s) : Function.Injective (Φ.map Ψ id f) := by
  rw [← LinearMap.ker_eq_bot, m.ker v w, Submodule.span_eq_bot]
  rintro _ ⟨s, a, -, z, rfl⟩
  exact Sys.of_eq_zero (or_iff_not_imp_left.2 fun n => .inr (h s n a z))

theorem map_onto (m : Φ.IsMap Ψ id id f) (h : ∀ s, s ≠ [] → ∀ b ∈ Ψ.sub s, ∃ a ∈ Φ.sub s, f a = b) :
    Function.Surjective (Φ.map Ψ id f) := fun x =>
  LinearMap.mem_range.1 <| Sys.Ch.ind (fun s b hb => by
    by_cases n : s = []
    · simp [n]
    · obtain ⟨a, ha, rfl⟩ := h s n b hb
      exact ⟨_, by simpa using m.map_of ha⟩) (fun _ _ => add_mem) x

theorem map_exact (v : Ψ.Valid) (w : Θ.Valid) (m : Φ.IsMap Ψ id id f) (m' : Ψ.IsMap Θ id id g)
    (zero : ∀ a, g (f a) = 0) (h : ∀ s, s ≠ [] → ∀ b ∈ Ψ.sub s, g b ∈ Θ.null s → ∃ a ∈ Φ.sub s, b - f a ∈ Ψ.null s)
    (y : Ψ.Ch) : Ψ.map Θ id g y = 0 ↔ ∃ x, Φ.map Ψ id f x = y := by
  refine ⟨fun hy => ?_, ?_⟩
  · refine LinearMap.mem_range.1 (?_ : y ∈ LinearMap.range (Φ.map Ψ id f))
    rw [← LinearMap.mem_ker, m'.ker v w] at hy
    refine Submodule.span_le.2 ?_ hy
    rintro _ ⟨s, b, hb, z, rfl⟩
    by_cases n : s = []
    · simp [n]
    · obtain ⟨a, ha, hn⟩ := h s n b hb (by simpa using z)
      have k : f a ∈ Ψ.sub s := by simpa using m.sub s n a ha
      refine ⟨Φ.of s a, ?_⟩
      rw [m.map_of ha, List.map_id]
      have := (Ψ.isCo_of.lin s).add _ (sub_mem hb k) _ k
      rw [sub_add_cancel, Sys.of_null hn, zero_add] at this
      exact this.symm
  · rintro ⟨x, rfl⟩
    exact LinearMap.congr_fun (f := Ψ.map Θ id g ∘ₗ Φ.map Ψ id f) (g := 0) (Sys.hom_ext fun s hs a ha => by
      have k : f a ∈ Ψ.sub s := by simpa using m.sub s hs a ha
      simp only [LinearMap.comp_apply, m.map_of ha, m'.map_of k, List.map_id, zero, LinearMap.zero_apply, Sys.of_zero]) x

theorem killsBy_add (vΦ : Φ.Valid) (vΨ : Ψ.Valid) (vΘ : Θ.Valid) (m : Φ.IsMap Ψ id id f) (m' : Ψ.IsMap Θ id id g)
    (zero : ∀ a, g (f a) = 0) (inj : ∀ s, s ≠ [] → ∀ a, f a ∈ Ψ.null s → a ∈ Φ.null s)
    (onto : ∀ s, s ≠ [] → ∀ b ∈ Θ.sub s, ∃ a ∈ Ψ.sub s, g a = b)
    (mid : ∀ s, s ≠ [] → ∀ b ∈ Ψ.sub s, g b ∈ Θ.null s → ∃ a ∈ Φ.sub s, b - f a ∈ Ψ.null s)
    {q₁ q₂ q₃ : Γ → Γ} {π : I → I} {σ : A → A} {τ : A' → A'} {υ : A'' → A''}
    (h₁ : Φ.IsMap Φ q₁ π σ) (h₂ : Ψ.IsMap Ψ q₂ π τ) (h₃ : Θ.IsMap Θ q₃ π υ)
    (eq : ∀ a, f (σ a) = τ (f a)) (eq' : ∀ a, g (τ a) = υ (g a)) {c : R} {a b : ℕ}
    (k₁ : KillsBy Φ (Φ.map Φ π σ) c a) (k₃ : KillsBy Θ (Θ.map Θ π υ) c b) :
    KillsBy Ψ (Ψ.map Ψ π τ) c (a + b) := by
  intro x hx
  obtain ⟨y₃, hy₃⟩ := k₃ (Ψ.map Θ id g x) (by rw [(m'.isHom vΨ vΘ).comm, hx, map_zero])
  obtain ⟨y, rfl⟩ := map_onto m' onto y₃
  set P := ((Ψ.map Ψ π τ - c • LinearMap.id : Module.End R Ψ.Ch) ^ b) x with hP
  obtain ⟨w, hw⟩ := (map_exact vΨ vΘ m m' zero mid (P - DifferentialGrading.d y)).1 (by
    rw [map_sub, hP, pow_comm' (map_comm m' h₂ h₃ eq') c b x, ← (m'.isHom vΨ vΘ).comm, hy₃, sub_self])
  let dL : Module.End R Ψ.Ch := ⟨⟨DifferentialGrading.d, map_add _⟩, vΨ.isDifferentialGraded₂.d_smul⟩
  have dc : ∀ j z, DifferentialGrading.d (((Ψ.map Ψ π τ - c • LinearMap.id : Module.End R Ψ.Ch) ^ j) z)
      = ((Ψ.map Ψ π τ - c • LinearMap.id : Module.End R Ψ.Ch) ^ j) (DifferentialGrading.d z) := fun j z =>
    pow_comm' (F := dL) (fun z => (h₂.isHom vΨ vΨ).comm z) c j z
  have dP : DifferentialGrading.d P = 0 := by rw [hP, dc, hx, map_zero]
  have dw : DifferentialGrading.d w = 0 := map_inj vΦ vΨ m inj (by
    rw [← (m.isHom vΦ vΨ).comm, hw, map_zero, map_sub, dP, vΨ.isDifferentialGraded₂.dd, sub_zero])
  obtain ⟨v, hv⟩ := k₁ w dw
  refine ⟨((Ψ.map Ψ π τ - c • LinearMap.id : Module.End R Ψ.Ch) ^ a) y + Φ.map Ψ id f v, ?_⟩
  rw [map_add, (m.isHom vΦ vΨ).comm, hv, pow_comm' (map_comm m h₁ h₂ eq) c a w, hw, pow_add, Module.End.mul_apply,
    map_sub, ← hP]
  rw [dc]
  abel

end sys

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) (B : Blk N M K) (S : Set (Pl K)) (δ : Fin N → (Af K)ˣ →* Rˣ) (A₁ A : Set (Pos K)) (k : ℕ)

theorem isMap_sys {V V' : Rep.{0} R (GA K M)} (φ : V ⟶ V') :
    (Psi X (blockCoefficients X S δ B V) A₁ A k).IsMap (Psi X (blockCoefficients X S δ B V') A₁ A k) id id (φ.hom ∘ ·) where
  act _ _ := rfl
  lin _ _ := ⟨fun _ _ _ _ => funext fun _ => map_add φ.hom _ _, fun _ _ _ => funext fun _ => map_smul φ.hom _ _⟩
  eqv _ _ _ _ _ := rfl
  sub s _ a m := by
    simp only [List.map_id]
    change a ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V)) at m
    change (φ.hom ∘ a) ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V'))
    by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
    · rw [if_pos sh] at m ⊢
      obtain ⟨⟨a₁, b, c, C, hC, e⟩, z⟩ := m
      exact ⟨⟨fun x => (indMap _ φ ⟨_, a₁ x⟩).2, fun u h x => congrArg φ.hom (b u h x),
        c.mono fun _ h x => congrArg φ.hom (h x), C, hC, fun x h => by simp [e x h]⟩,
        mem_vanish.2 fun y hy => by simp [mem_vanish.1 z y hy]⟩
    · rw [if_neg sh, Submodule.mem_bot] at m ⊢
      subst m
      exact funext fun _ => map_zero φ.hom
  null s _ a _ m := by
    simp only [List.map_id]
    change a ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V)) at m
    change (φ.hom ∘ a) ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V'))
    by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
    · rw [if_pos sh] at m ⊢
      exact mem_vanish.2 fun y hy => by simp [mem_vanish.1 m y hy]
    · rw [if_neg sh, Submodule.mem_bot] at m ⊢
      subst m
      exact funext fun _ => map_zero φ.hom

theorem killsBy_psi (hS : IsChar p S δ) {V₁ V V₂ : Rep.{0} R (GA K M)} (i : V₁ ⟶ V) (q : V ⟶ V₂)
    (sV : IsSmoothRep V) (sV₂ : IsSmoothRep V₂) (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (he : ∀ v, q.hom v = 0 ↔ ∃ w, i.hom w = v) (z : par (EndAndLeviPositions.stp N K k)) {c : R} {a b : ℕ}
    (k₁ : KillsBy (Psi X (blockCoefficients X S δ B V₁) A₁ A k) (conjMap (flatB X (blockCoefficients X S δ B V₁) A₁ A k) (rad (EndAndLeviPositions.stp N K k)) z) c a)
    (k₃ : KillsBy (Psi X (blockCoefficients X S δ B V₂) A₁ A k) (conjMap (flatB X (blockCoefficients X S δ B V₂) A₁ A k) (rad (EndAndLeviPositions.stp N K k)) z) c b) :
    KillsBy (Psi X (blockCoefficients X S δ B V) A₁ A k) (conjMap (flatB X (blockCoefficients X S δ B V) A₁ A k) (rad (EndAndLeviPositions.stp N K k)) z) c (a + b) := by
  have fv (W : Rep.{0} R (GA K M)) : (flatB X (blockCoefficients X S δ B W) A₁ A k).Valid := StratumShapiroLemma.valid_flat
  have v (W : Rep.{0} R (GA K M)) := valid_restrictToSubgroup (fv W) (rad (EndAndLeviPositions.stp N K k))
  have nr := rad_normal (EndAndLeviPositions.stp N K k)
  have off := ExactFreeChains.off_par X δ B (S := S)
  refine killsBy_add (v V₁) (v V) (v V₂) (isMap_sys X B S δ A₁ A k i) (isMap_sys X B S δ A₁ A k q)
    (fun f => funext fun x => (he _).2 ⟨_, rfl⟩) ?_ ?_ ?_ (conj_isMap (fv V₁) _ nr z) (conj_isMap (fv V) _ nr z)
    (conj_isMap (fv V₂) _ nr z) (fun _ => rfl) (fun _ => rfl) k₁ k₃
  · intro s _ f m
    change (i.hom ∘ f) ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V)) at m
    change f ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V₁))
    by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
    · rw [if_pos sh] at m ⊢
      exact mem_vanish.2 fun y hy => hi ((mem_vanish.1 m y hy).trans (map_zero i.hom).symm)
    · rw [if_neg sh, Submodule.mem_bot] at m ⊢
      exact funext fun y => hi ((congrFun m y).trans (map_zero i.hom).symm)
  · intro s _ F m
    change F ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V₂)) at m
    by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
    · rw [if_pos sh] at m
      obtain ⟨G, hG, rfl⟩ := coef_lift q off (indMap_par_surj X B hS q sV sV₂ hq) m.1
      refine ⟨fun y => if q.hom (G y) = 0 then 0 else G y, ?_, funext fun y => ?_⟩
      · change _ ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V))
        rw [if_pos sh]
        refine ⟨ExactFreeChains.cut_mem (fun d hd => by obtain ⟨t, -, e⟩ := hd; exact ⟨_, e.symm⟩) hG m.1, mem_vanish.2 fun y hy => ?_⟩
        exact if_pos (mem_vanish.1 m.2 y hy)
      · show q.hom (if q.hom (G y) = 0 then 0 else G y) = q.hom (G y)
        split_ifs with h
        · rw [map_zero, h]
        · rfl
    · rw [if_neg sh, Submodule.mem_bot] at m
      subst m
      exact ⟨0, zero_mem _, funext fun _ => map_zero q.hom⟩
  · intro s _ f m n
    change f ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V)) at m
    change (q.hom ∘ f) ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V₂)) at n
    by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
    · rw [if_pos sh] at m n
      have hc : (fun y => if q.hom (f y) = 0 then 0 else f y) ∈ coef S (cong p K N) (indSub (parRel X S δ B) V) :=
        ExactFreeChains.cut_mem (fun d hd => by obtain ⟨t, -, e⟩ := hd; exact ⟨_, e.symm⟩) m.1
          (show (fun y => q.hom (f y)) ∈ coef S (cong p K N) (indSub (parRel X S δ B) V₂) from by
            obtain ⟨a₁, b, c, C, hC, e⟩ := m.1
            exact ⟨fun x => (indMap _ q ⟨_, a₁ x⟩).2, fun u h x => congrArg q.hom (b u h x),
              c.mono fun _ h x => congrArg q.hom (h x), C, hC, fun x h => by simp [e x h]⟩)
      have hw : ∀ y, ∃ w, i.hom w = f y - if q.hom (f y) = 0 then 0 else f y := fun y => (he _).1 (by
        split_ifs with h
        · simpa using h
        · rw [sub_self, map_zero])
      choose w hw using hw
      have mw : i.hom ∘ w ∈ coef S (cong p K N) (indSub (parRel X S δ B) V) := by
        rw [show i.hom ∘ w = f - fun y => if q.hom (f y) = 0 then 0 else f y from funext hw]
        exact sub_mem m.1 hc
      refine ⟨w, ?_, ?_⟩
      · change _ ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V₁))
        rw [if_pos sh]
        refine ⟨coef_pre i hi mw, mem_vanish.2 fun y hy => hi ?_⟩
        rw [hw, mem_vanish.1 m.2 y hy, map_zero, map_zero, if_pos rfl, sub_zero]
      · change _ ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V))
        rw [if_pos sh]
        refine mem_vanish.2 fun y hy => ?_
        show f y - i.hom (w y) = 0
        rw [hw, sub_sub_cancel]
        exact if_pos (mem_vanish.1 n y hy)
    · rw [if_neg sh, Submodule.mem_bot] at m
      subst m
      refine ⟨0, zero_mem _, ?_⟩
      change _ ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V))
      rw [if_neg sh, Submodule.mem_bot]
      exact funext fun y => by simp

end ArtinAllFieldsProofs.StrataBlockAnnihilation.LeviFactorOperator
