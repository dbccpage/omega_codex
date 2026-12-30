import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.PolarParts.MeromorphicFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.PolarParts.Sczech
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.Main
noncomputable section
open Filter Topology Matrix
namespace ArtinSoluble.C.Rec.Iota
open Disc Sczech
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {X Y : Type} {D : Disc p (Fin 1 ⊕ Fin n) X} {E : Disc p (Fin (n + 1)) Y}
  {R R' : Subring ℂ_[p]} {σ : Equiv.Perm (Fin n)} {s t : Fin n → Fin (n + 1) → MeromorphicField₂ D} {x y : MeromorphicField₂ D}

section Frames
variable {P b : Fin (n + 1) → MeromorphicField₂ D}

def IsRimSection (R : Subring ℂ_[p]) (P : Fin (n + 1) → MeromorphicField₂ D) (i : Fin n) (b : Fin (n + 1) → MeromorphicField₂ D) : Prop :=
  b ⬝ᵥ P = 1 ∧ ∀ k, b k ∈ fracs R (monics D (.inr '' {i}ᶜ))

variable (D) in
abbrev reg (ρ : Rad (Fin 1 ⊕ Fin n)) (l : Fin n) : Subring (MeromorphicField₂ D) := fracs ⊤ (free D ρ (.inr l))

theorem kills (ρ) (g : D.hol) (l) : ∀ x ∈ reg D ρ l, (pol D ρ).comp (.mulLeft (mer D g)) x = 0 :=
  fun _ h => pol_eq_zero (mul_mem (meromorphic_ofHol_mem_fracs g.2) h)

theorem IsRimSection.eventually {i} (h : IsRimSection R P i b) : ∀ᶠ ρ in Rad.radiiTendToOne _, Sec (reg D ρ) P i b :=
  (Eventually.of_forall fun _ => h.1).and <| eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hl =>
    eventually_all.2 fun k => eventually_free (h.2 k) ⟨l, hl, rfl⟩

theorem IsRimSection.mem {i} (h : IsRimSection R P i b) (k) : b k ∈ fracs R (monics D ∅) := monics_mono (h.2 k) le_rfl (Set.empty_subset _)

theorem path_eventually (h : Sczech.Path (IsRimSection R P) s t x) : ∀ᶠ ρ in Rad.radiiTendToOne _, Sczech.Path (Sec (reg D ρ) P) s t x := by
  induction h with
  | refl h => exact (eventually_all.2 fun i => (h i).eventually).mono fun _ => .refl
  | step i b _ hb ih => filter_upwards [ih, hb.eventually] with ρ using .step i b

theorem path_mem (h : Sczech.Path (IsRimSection R P) s t x) : x ∈ fracs R (monics D ∅) := h.mem _ fun _ _ => IsRimSection.mem

variable (ϕ : Aut D (.sumCongr 1 σ))

def Aut.fr (s : Fin n → Fin (n + 1) → MeromorphicField₂ D) (i : Fin n) : Fin (n + 1) → MeromorphicField₂ D := ϕ.hom ∘ s (σ.symm i)

theorem Aut.tw_bordered_det (b s) : ϕ.tw (dt b s) = dt (ϕ.hom ∘ b) (ϕ.fr s) := by
  refine Eq.trans ?_ (sczechDet_perm (s := fun i => ϕ.hom ∘ s i) σ.symm).symm
  rw [ϕ.tw_apply, map_borderedDet, Equiv.Perm.sign_sumCongr]; simp

theorem Aut.sec {i} (h : IsRimSection R P (σ.symm i) b) : IsRimSection R (ϕ.hom ∘ P) i (ϕ.hom ∘ b) :=
  ⟨by rw [← RingHom.map_dotProduct, h.1, map_one], fun k => ϕ.mem_monics (h.2 k) (by
    rintro _ ⟨l, hl, rfl⟩; exact ⟨σ.symm l, by simpa using hl, rfl⟩)⟩

theorem Aut.path (h : Sczech.Path (IsRimSection R P) s t x) : Sczech.Path (IsRimSection R (ϕ.hom ∘ P)) (ϕ.fr s) (ϕ.fr t) (ϕ.tw x) :=
  h.map (ϕ.hom ∘ ·) σ.symm ϕ.tw (fun _ _ => ϕ.sec) ϕ.tw_bordered_det
end Frames

theorem comb_of_radical {A A' B B' : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing B'] (f : A →+* B) (f' : A' →+* B')
    (g : B →+* B') (T : Fin n → A) (T' : Fin n → A') {Q : Fin n → A'} (e : ∀ k, g (f (T k)) = f' (T' k))
    (h : Ideal.span (insert (p : A') (Set.range T')) ≤ (Ideal.span (insert (p : A') (Set.range Q))).radical) {x : B}
    (hx : x ∈ ((Ideal.span (insert (p : A) (Set.range T))).map f).radical) :
    ∃ (d : ℕ) (r : B') (c : Fin n → B'), g x ^ d = r * p + ∑ k, c k * f' (Q k) := by
  have h1 {a} (ha : a ∈ insert (p : A') (Set.range T')) := Ideal.map_radical_le f' (Ideal.mem_map_of_mem f' (h (Ideal.subset_span ha)))
  have h2 : (Ideal.span (insert (p : A) (Set.range T))).map f ≤ ((Ideal.span (insert (p : A') (Set.range Q))).map f').radical.comap g := by
    refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
    rintro _ (rfl | ⟨k, rfl⟩)
    · simpa using h1 (.inl rfl)
    · simpa [e] using h1 (.inr ⟨k, rfl⟩)
  obtain ⟨d, hd⟩ := ((Ideal.radical_isRadical _).comap _).radical_le_iff.2 h2 hx
  simp only [Ideal.map_span, Set.image_insert_eq, ← Set.range_comp, Ideal.mem_span_insert, Ideal.mem_span_range_iff_exists_fun, map_natCast] at hd
  obtain ⟨r, _, ⟨c, rfl⟩, e⟩ := hd
  exact ⟨d, r, c, e⟩

variable (D E R σ) in
structure Setup where
  m : X → Y
  mor : D.IsMor E R m
  rad : ∀ i, D.var R (.inl 0) 1 * D.var R (.inr i) 1 ∈ ((E.defIdeal R).map mor.hom).radical
  ϕ : Aut D (.sumCongr 1 σ)
  inv : ∀ x, m (ϕ.map x) = m x
  Z : Submodule ℂ_[p] (M p (Fin 1 ⊕ Fin n))
  closed : IsClosed (Z : Set (M p (Fin 1 ⊕ Fin n)))
  mem : ∀ β, D.pull D ϕ.map β - β ∈ Z

namespace Setup
variable (S : Setup D E R σ) {P : Fin (n + 1) → E.hol} {g g' : E.hol} {α α' : M p (Fin (n + 1))} {β β' : M p (Fin 1 ⊕ Fin n)}

def lift : E.hol →+* D.hol := (S.mor.mono le_top).hom

def up : E.hol →+* MeromorphicField₂ D := (mer D).comp S.lift

theorem mer_lift_eq_up (g) : mer D (S.lift g) = S.up g := rfl

theorem hom_up (g) : S.ϕ.hom (S.up g) = S.up g :=
  (S.ϕ.hom_meromorphic_ofHol _).trans (congrArg (mer D) (Subtype.ext (funext fun x => congrArg g.1 (S.inv x))))

theorem hom_comp (P : Fin (n + 1) → E.hol) : S.ϕ.hom ∘ S.up ∘ P = S.up ∘ P := funext fun _ => S.hom_up _

theorem exists_comb [IsRingOfIntegersOfClosed R'] (hR : R ≤ R') {Q : Fin (n + 1) → E.holIn R'} (hP : E.IsSys fun i => Q i) (i) :
    ∃ (d : ℕ) (r : D.holIn R') (A : Fin (n + 1) → D.holIn R'),
      (D.var R' (.inl 0) 1 * D.var R' (.inr i) 1) ^ d = r * p + ∑ k, A k * (S.mor.mono hR).hom (Q k) := by
  have := comb_of_radical S.mor.hom (S.mor.mono hR).hom (Subring.inclusion (holIn_mono hR)) (E.var R · 1) (E.var R' · 1)
    (fun _ => Subtype.ext rfl) ((isSys_iff Q).1 hP) (S.rad i)
  have e (k) : Subring.inclusion (holIn_mono hR) (D.var R k 1) = D.var R' k 1 := Subtype.ext rfl
  rwa [RingHom.map_mul, e, e] at this

theorem monic_of_eq [IsRingOfIntegersOfClosed R'] {d : ℕ} {i} {r F : D.holIn R'} (e : (D.var R' (.inl 0) 1 * D.var R' (.inr i) 1) ^ d = r * p + F) :
    D.IsMonic F (Pi.single (.inl 0) (d • 1) + Pi.single (.inr i) (d • 1)) := fun x => by
  have e' := congrArg (·.1 x) e
  simp only [Subring.coe_pow, Subring.coe_mul, Subring.coe_add, Subring.coe_natCast, Pi.pow_apply, Pi.mul_apply, Pi.add_apply,
    Pi.natCast_apply, var] at e'
  have hs (k a) : D.mon (Pi.single k a) x = D.T x k a := by
    rw [mon, Fintype.prod_eq_single k fun l h => by simp [h]]; simp
  rw [Iota.mon_add, hs, hs, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, ← mul_pow, e', sub_add_cancel_right, norm_neg, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mem_int.1 (holIn_mono IsRingOfIntegersOfClosed.le r.2)).2 x)

theorem hom_val [IsRingOfIntegersOfClosed R'] {m : X → Y} (h : D.IsMor E R' m) (g) : (h.hom g).1 = g.1 ∘ m := rfl
theorem lift_val (g) : (S.lift g).1 = g.1 ∘ S.m := rfl

theorem sec_of_monic {A Q : Fin (n + 1) → D.hol} {i : Fin n} (hM : A ⬝ᵥ Q ∈ monics D (.inr '' {i}ᶜ))
    (h : (A ⬝ᵥ Q).1 ∈ D.holIn R') (hA : ∀ k, (A k).1 ∈ D.holIn R') : ∃ b, IsRimSection R' (mer D ∘ Q) i b := by
  have h0 := meromorphic_ofHol_ne_zero (ne_of_monics hM)
  refine ⟨(mer D (A ⬝ᵥ Q))⁻¹ • mer D ∘ A, ?_, fun k => ⟨_, hM, A k, h, hA k, ?_⟩⟩
  · rw [smul_dotProduct, ← RingHom.map_dotProduct, smul_eq_mul, inv_mul_cancel₀ h0]
  · rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ h0, Function.comp_apply]

theorem exists_sec [IsRingOfIntegersOfClosed R'] (hR : R ≤ R') (hP : E.IsSys fun i => P i) (hm : ∀ i, (P i).1 ∈ E.holIn R') (i) :
    ∃ b, IsRimSection R' (S.up ∘ P) i b := by
  obtain ⟨d, r, A, e⟩ := S.exists_comb hR (Q := fun i => ⟨_, hm i⟩) hP i
  have eq : ((fun k => ⟨_, mem_hol (A k).2⟩) ⬝ᵥ S.lift ∘ P).1 = (∑ k, A k * (S.mor.mono hR).hom ⟨_, hm k⟩).1 := by
    rw [dotProduct, AddSubmonoidClass.coe_finset_sum, AddSubmonoidClass.coe_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Subring.coe_mul, Subring.coe_mul, hom_val, Function.comp_apply, lift_val]
  rw [up, RingHom.coe_comp, Function.comp_assoc]
  have hM := monic_of_eq e
  rw [← eq] at hM
  exact sec_of_monic ⟨_, hM, by rintro _ ⟨l, (hl : l ≠ i), rfl⟩; simp [hl]⟩ (by rw [eq]; exact Subtype.prop _) fun k => (A k).2

theorem vecMul_mem {F : Type} [CommRing F] {T : Subring F} {b : Fin n → F} {A : Matrix (Fin n) (Fin n) F} (hb : ∀ k, b k ∈ T)
    (hA : ∀ l k, A l k ∈ T) (k) : (b ᵥ* A) k ∈ T := by
  unfold vecMul dotProduct; exact sum_mem fun l _ => mul_mem (hb l) (hA l k)

abbrev Loop (R' : Subring ℂ_[p]) (P : Fin (n + 1) → E.hol) (s : Fin n → Fin (n + 1) → MeromorphicField₂ D) (x : MeromorphicField₂ D) : Prop :=
  Sczech.Path (IsRimSection R' (S.up ∘ P)) s (S.ϕ.fr s) x

theorem exists_loop [IsRingOfIntegersOfClosed R'] (hR : R ≤ R') (hP : E.IsSys fun i => P i) (hm : ∀ i, (P i).1 ∈ E.holIn R') :
    ∃ s x, S.Loop R' P s x := by
  choose s hs using S.exists_sec hR hP hm
  exact ⟨s, exists_path hs fun i => S.hom_comp P ▸ S.ϕ.sec (hs _)⟩

theorem eventually_tw (h : y ∈ fracs (padicComplexIntegers₄ p) (monics D ∅)) :
    ∀ᶠ ρ in Rad.radiiTendToOne _, ∀ g, pol D ρ (S.up g * S.ϕ.tw y) - pol D ρ (S.up g * y) ∈ S.Z :=
  (S.ϕ.eventually_pol h).mono fun ρ h g => by
    have := h (S.lift g)
    rw [mer_lift_eq_up, hom_up] at this
    rw [this]; exact S.mem _

def Val (P : Fin (n + 1) → E.hol) (g : E.hol) (β : M p (Fin 1 ⊕ Fin n)) : Prop :=
  ∀ s x, S.Loop (padicComplexIntegers₄ p) P s x → ∀ᶠ ρ in Rad.radiiTendToOne _, pol D ρ (S.up g * x) - β ∈ S.Z

def Rel (α : M p (Fin (n + 1))) (β : M p (Fin 1 ⊕ Fin n)) : Prop :=
  ∃ (P : Fin (n + 1) → E.hol) (g : E.hol), E.IsSys (fun i => P i) ∧ α = E.mul g (E.inv fun i => P i) ∧ S.Val P g β

variable {S}

theorem val_of_loop (h : S.Loop (padicComplexIntegers₄ p) P s x) (H : ∀ᶠ ρ in Rad.radiiTendToOne _, pol D ρ (S.up g * x) - β ∈ S.Z) : S.Val P g β := by
  intro t x' h'
  obtain ⟨y, hy⟩ := exists_path h.left h'.left
  filter_upwards [H, path_eventually (hy.trans h'), path_eventually (h.trans (S.hom_comp P ▸ S.ϕ.path hy)),
    S.eventually_tw (path_mem hy)] with ρ H a b c
  have e := a.unique (kills ρ (S.lift g)) b
  simp only [map_add, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, mer_lift_eq_up] at e
  convert add_mem H (c g) using 1
  rw [eq_sub_of_add_eq' e]; abel

theorem Val.trans (h : S.Val P g β) (A : Matrix _ _ E.hol) (hA : ∀ i j, (A i j).1 ∈ E.int) : S.Val (A *ᵥ P) (g * A.det) β := by
  intro s x hx
  have := hx.map (S' := IsRimSection (padicComplexIntegers₄ p) (S.up ∘ P)) (· ᵥ* A.map S.up) 1 (.mulRight (S.up A.det))
    (fun i b hb => ⟨by
      rw [← dotProduct_mulVec, ← hb.1]; congr 1; funext k; exact (S.up.map_mulVec _ _ _).symm,
      vecMul_mem hb.2 fun l k => (meromorphic_ofHol_mem_fracs (g := S.lift (A l k)) (S.mor.int.comp_mem (hA l k)))⟩)
    (fun b t => by rw [sczechDet_vecMul, S.up.map_det]; rfl)
  refine (h (fun i => s i ᵥ* A.map S.up) (x * S.up A.det) ?_).mono fun ρ h => ?_
  · have e : S.ϕ.fr (fun i => s i ᵥ* A.map S.up) = fun i => S.ϕ.fr s i ᵥ* A.map S.up := by
      funext i k; simp [Aut.fr, vecMul, dotProduct, hom_up]
    rw [Loop, e]; exact this
  · rwa [map_mul S.up, mul_assoc, mul_comm _ x]

theorem coe_mulVec (A : Matrix (Fin (n + 1)) _ E.hol) (P : Fin (n + 1) → E.hol) :
    (fun i => ((A *ᵥ P) i).1) = A.map Subtype.val *ᵥ fun i => (P i).1 := funext (E.hol.subtype.map_mulVec A P)

theorem coe_det (A : Matrix (Fin (n + 1)) _ E.hol) : A.det.1 = (A.map Subtype.val).det := E.hol.subtype.map_det A

theorem exists_matrix {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Y → ℂ_[p])} (h : ∀ i j, A i j ∈ E.holIn R') :
    ∃ B : Matrix _ _ E.hol, B.map Subtype.val = A := ⟨.of fun i j => ⟨_, mem_hol (h i j)⟩, rfl⟩

theorem Rel.add (h : S.Rel α β) (h' : S.Rel α' β') : S.Rel (α + α') (β + β') := by
  obtain ⟨P, g, hP, rfl, h⟩ := h
  obtain ⟨Q, g', hQ, rfl, h'⟩ := h'
  obtain ⟨A, B, hA, hB, e, hs⟩ := hP.exists_le hQ
  obtain ⟨A, rfl⟩ := exists_matrix hA
  obtain ⟨B, rfl⟩ := exists_matrix hB
  refine ⟨A *ᵥ P, g * A.det + g' * B.det, by rwa [coe_mulVec], ?_, fun s x hx => ?_⟩
  · rw [coe_mulVec, inv_eq_mul_det hP.1 hA hs, inv_eq_mul_det hQ.1 hB (e ▸ hs), ← e, ← coe_det, ← coe_det,
      ← hs.isFin.mul_mul g.2 A.det.2, ← hs.isFin.mul_mul g'.2 B.det.2]
    exact (hs.isFin.add_mul (g * A.det).2 (g' * B.det).2).symm
  · rw [← coe_mulVec, ← coe_mulVec] at e
    have e : A *ᵥ P = B *ᵥ Q := funext fun i => Subtype.ext (congrFun e i)
    filter_upwards [h.trans A hA s x hx, h'.trans B hB s x (e ▸ hx)] with ρ a b
    rw [map_add, _root_.add_mul, map_add, add_sub_add_comm]; exact add_mem a b

variable (E) in
def const (c : ℂ_[p]) : E.hol := ⟨fun _ => c, const_mem trivial⟩

theorem pol_const (ρ c x) : pol D ρ (S.up (const E c * g) * x) = c • pol D ρ (S.up g * x) := by
  rw [map_mul S.up, mul_assoc]; exact (pol_mul _ _).trans (mul_const c _)

theorem Rel.smul (h : S.Rel α β) (c : ℂ_[p]) : S.Rel (c • α) (c • β) := by
  obtain ⟨P, g, hP, rfl, h⟩ := h
  refine ⟨P, const E c * g, hP, ((hP.isFin.mul_mul (const E c).2 g.2).trans (mul_const c _)).symm, fun s x hx =>
    (h s x hx).mono fun ρ h => ?_⟩
  rw [pol_const, ← smul_sub]; exact S.Z.smul_mem c h

theorem eventually_ideal (h : S.Loop (padicComplexIntegers₄ p) P s x) (k) : ∀ᶠ ρ in Rad.radiiTendToOne _, ∀ g, pol D ρ (S.up (g * P k) * x) ∈ S.Z := by
  have hk (T : Subring (MeromorphicField₂ D)) (l) : (Pi.single k 1 : _ → MeromorphicField₂ D) l ∈ T := by by_cases e : l = k <;> simp [e]
  filter_upwards [path_eventually h, S.eventually_tw (borderedDet_mem_subring _ (hk _) fun i => (h.left i).mem)] with ρ a b g
  have e := a.sub (kills ρ (S.lift g)) fun _ => hk _
  have e1 : S.ϕ.hom ∘ Pi.single k 1 = Pi.single k 1 := by funext l; by_cases e : l = k <;> simp [e]
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, mer_lift_eq_up, single_dotProduct, one_mul, Function.comp_apply] at e
  rw [map_mul S.up, mul_assoc, ← e, sub_mem_comm_iff]
  simpa only [S.ϕ.tw_bordered_det, e1] using b g

variable [IsRingOfIntegersOfClosed R]

theorem Rel.norm_le (h : S.Rel α β) {c : ℂ_[p]} (hc : ‖α‖ ≤ ‖c‖) : ∃ β', ‖β'‖ ≤ ‖c‖ ∧ β' - β ∈ S.Z := by
  obtain ⟨P, g, hP, rfl, h⟩ := h
  obtain ⟨r, hr, e⟩ := (hP.norm_le_iff g.2 c).1 hc
  obtain ⟨u, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 e
  obtain ⟨s, x, hx⟩ := S.exists_loop IsRingOfIntegersOfClosed.le hP hP.1
  obtain ⟨ω, h1, h2⟩ := exists_eventually_rim_polarPart_eq (path_mem hx)
  obtain ⟨ρ, a, b, d⟩ := (h2.and ((h s x hx).and (eventually_all.2 (eventually_ideal hx)))).exists
  refine ⟨pol D ρ (S.up (const E c * ⟨r, mem_hol hr⟩) * x), ?_, ?_⟩
  · rw [pol_const, norm_smul, ← mer_lift_eq_up, pol_mul, a]
    refine mul_le_of_le_one_right (norm_nonneg _) ((Disc.norm_mul_le (ε := 1) (Subtype.prop _) (fun x => (mem_int.1 hr).2 _) _).trans ?_)
    rw [one_mul]; exact M.norm_le_iff.2 h1
  · have : const E c * ⟨r, mem_hol hr⟩ = g - ∑ k, u k * P k := Subtype.ext (by
      push_cast; exact (sub_sub_cancel g.1 (c • r)).symm.trans (congrArg _ e.symm))
    rw [this, map_sub, _root_.sub_mul, map_sub, map_sum, Finset.sum_mul, map_sum, sub_right_comm]
    exact sub_mem b (sum_mem fun k _ => d k _)

variable (S) in
theorem exists_rel (a : Pole p (Fin (n + 1))) : ∃ β : M p _, (∀ b, β b ∈ R) ∧ S.Rel (.single a) β := by
  let P (i) : E.hol := E.var ⊤ i (a.e i)
  have hP : E.IsSys fun i => P i := isSys_pows a
  obtain ⟨s, x, h⟩ := S.exists_loop le_rfl hP fun i => T_mem _ _
  obtain ⟨β, h1, h2⟩ := exists_eventually_rim_polarPart_eq (path_mem h)
  exact ⟨β, h1, P, 1, hP, (((mul_const 1 _).trans (one_smul _ _)).trans (inv_pows a)).symm,
    val_of_loop (h.mono fun i b h => ⟨h.1, fun k => monics_mono (h.2 k) IsRingOfIntegersOfClosed.le le_rfl⟩) (h2.mono fun ρ h => by simp [h])⟩

variable (S) in
theorem exists_map : ∃ ι : M p (Fin (n + 1)) →L[ℂ_[p]] M p (Fin 1 ⊕ Fin n), M.IsOver R ι ∧ ∀ α β, S.Rel α β → ι α - β ∈ S.Z := by
  choose v h1 h2 using S.exists_rel
  obtain ⟨ι, e, hι⟩ := M.exists_clm v (B := 1) fun a => M.norm_le_iff.2 fun b => IsRingOfIntegersOfClosed.le (h1 a b)
  refine ⟨ι, fun a => e a ▸ h1 a, fun α β h => S.closed.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)⟩
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt ℂ_[p] (half_pos hε)
  obtain ⟨t, ht⟩ := (Metric.tendsto_nhds.1 (M.hasSum_single α) _ c0).exists
  rw [dist_comm, dist_eq_norm] at ht
  have : S.Rel (∑ a ∈ t, α a • .single a) (ι (∑ a ∈ t, α a • .single a)) :=
    Finset.sum_induction _ (fun α => S.Rel α (ι α)) (fun _ _ a b => map_add ι _ _ ▸ a.add b) (by simpa using h.smul 0)
      fun a _ => by rw [map_smul, e]; exact (h2 a).smul _
  generalize ∑ a ∈ t, α a • M.single a = α' at this ht
  have := h.add (this.smul (-1))
  simp only [neg_one_smul, ← sub_eq_add_neg] at this
  obtain ⟨β', a, b⟩ := this.norm_le ht.le
  refine ⟨_, b, ?_⟩
  rw [dist_eq_norm, show ι α - β - (β' - (β - ι α')) = ι (α - α') - β' by rw [map_sub]; abel]
  linarith [norm_sub_le (ι (α - α')) β', hι (α - α')]

theorem Rel.pull (h : S.Rel α β) (ψ : Aut D (.sumCongr 1 1)) {u : Y → Y} (hu : E.IsAdic E u) (hm : ∀ x, S.m (ψ.map x) = u (S.m x))
    (hc : ∀ x, S.ϕ.map (ψ.map x) = ψ.map (S.ϕ.map x)) (hZ : ∀ β ∈ S.Z, D.pull D ψ.map β ∈ S.Z) :
    S.Rel (E.pull E u α) (D.pull D ψ.map β) := by
  obtain ⟨P, g, hP, rfl, h⟩ := h
  obtain ⟨s, x, hx⟩ := S.exists_loop IsRingOfIntegersOfClosed.le hP hP.1
  have e (g) : ψ.hom (S.up g) = S.up (hu.1.hom g) :=
    (ψ.hom_meromorphic_ofHol _).trans (congrArg (mer D) (Subtype.ext (funext fun x => congrArg g.1 (hm x))))
  have H := ψ.path hx
  rw [show ψ.fr (S.ϕ.fr s) = S.ϕ.fr (ψ.fr s) from funext₂ fun i k => S.ϕ.hom_comm ψ hc _,
    show ψ.hom ∘ S.up ∘ P = S.up ∘ hu.1.hom ∘ P from funext fun _ => e _] at H
  refine ⟨hu.1.hom ∘ P, hu.1.hom g, hu.isSys hP, by rw [hP.isFin.pull_mul hu g.2, hu.pull_inv hP]; rfl, val_of_loop H ?_⟩
  filter_upwards [h s x hx, ψ.eventually_pol (path_mem hx)] with ρ a b
  rw [← e, ← mer_lift_eq_up, b, ← map_sub]; exact hZ _ a

end Setup
end ArtinSoluble.C.Rec.Iota
