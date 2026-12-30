import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.PolarParts.Basic
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.Iota
open Disc
variable {p : ℕ} [Fact p.Prime] {ι X : Type} [Fintype ι] (D : Disc p ι X) {R R' : Subring ℂ_[p]}

structure Frac (A : Type) [CommRing A] where
  F : Type
  [field : Field F]
  e : FractionRing A ≃+* F

instance (A : Type) [CommRing A] [IsDomain A] : Nonempty (Frac A) := ⟨⟨FractionRing A, .refl _⟩⟩

def MeromorphicField₂ : Type := (Classical.arbitrary (Frac D.hol)).F
instance : Field (MeromorphicField₂ D) := (Classical.arbitrary (Frac D.hol)).field

def fractionRingEquivMeromorphic : FractionRing D.hol ≃+* MeromorphicField₂ D := (Classical.arbitrary (Frac D.hol)).e

def mer : D.hol →+* MeromorphicField₂ D := (fractionRingEquivMeromorphic D).toRingHom.comp (algebraMap D.hol (FractionRing D.hol))

theorem meromorphicEquivFractionRing_symm_mer (g) : (fractionRingEquivMeromorphic D).symm (mer D g) = algebraMap D.hol (FractionRing D.hol) g := (fractionRingEquivMeromorphic D).symm_apply_apply _

def pol (ρ : Rad ι) : MeromorphicField₂ D →+ M p ι := (D.exists_pol ρ).choose.comp (fractionRingEquivMeromorphic D).symm.toAddMonoidHom

variable {D} {ρ : Rad ι} {x : MeromorphicField₂ D} {F g : D.hol} {i : ι} {t t' : Set ι}

theorem meromorphic_ofHol_injective : Function.Injective (mer D) := (fractionRingEquivMeromorphic D).injective.comp (IsFractionRing.injective D.hol (FractionRing D.hol))
theorem meromorphic_ofHol_ne_zero (h : F ≠ 0) : mer D F ≠ 0 := (map_ne_zero_iff _ meromorphic_ofHol_injective).2 h
theorem coe_ne (h : F ≠ 0) : F.1 ≠ 0 := fun e => h (Subtype.ext e)

theorem exists_frac (x : MeromorphicField₂ D) : ∃ F g : D.hol, F ≠ 0 ∧ mer D F * x = mer D g := by
  obtain ⟨⟨g, F⟩, h⟩ := IsLocalization.surj (nonZeroDivisors D.hol) (S := FractionRing D.hol) ((fractionRingEquivMeromorphic D).symm x)
  exact ⟨F, g, nonZeroDivisors.ne_zero F.2, (fractionRingEquivMeromorphic D).symm.injective (by rw [RingEquiv.map_mul, meromorphicEquivFractionRing_symm_mer, meromorphicEquivFractionRing_symm_mer, mul_comm, h])⟩

theorem pol_eq (hF : F ≠ 0) (h : mer D F * x = mer D g) : pol D ρ x = D.polar ρ g F :=
  (D.exists_pol ρ).choose_spec.1 g F ((fractionRingEquivMeromorphic D).symm x) hF (by rw [← meromorphicEquivFractionRing_symm_mer, ← meromorphicEquivFractionRing_symm_mer, ← h, RingEquiv.map_mul])

theorem pol_mul (g : D.hol) (x : MeromorphicField₂ D) : pol D ρ (mer D g * x) = D.mul g (pol D ρ x) :=
  (congrArg (D.exists_pol ρ).choose (((fractionRingEquivMeromorphic D).symm.map_mul _ _).trans (by rw [meromorphicEquivFractionRing_symm_mer]))).trans
    ((D.exists_pol ρ).choose_spec.2 g ((fractionRingEquivMeromorphic D).symm x))

def fracs (R : Subring ℂ_[p]) (S : Submonoid D.hol) : Subring (MeromorphicField₂ D) where
  carrier := {x | ∃ F ∈ S, ∃ g : D.hol, F.1 ∈ D.holIn R ∧ g.1 ∈ D.holIn R ∧ mer D F * x = mer D g}
  zero_mem' := ⟨1, one_mem _, 0, one_mem _, zero_mem _, by simp⟩
  one_mem' := ⟨1, one_mem _, 1, one_mem _, one_mem _, by simp⟩
  neg_mem' := fun ⟨F, h, g, a, b, e⟩ => ⟨F, h, -g, a, neg_mem b, by simp [e]⟩
  mul_mem' := fun ⟨F, h, g, a, b, e⟩ ⟨F', h', g', a', b', e'⟩ =>
    ⟨F * F', mul_mem h h', g * g', mul_mem a a', mul_mem b b', by simp only [map_mul, ← e, ← e']; ring⟩
  add_mem' := fun ⟨F, h, g, a, b, e⟩ ⟨F', h', g', a', b', e'⟩ => ⟨F * F', mul_mem h h', g * F' + F * g', mul_mem a a',
    add_mem (mul_mem b a') (mul_mem a b'), by simp only [map_add, map_mul, ← e, ← e']; ring⟩

theorem meromorphic_ofHol_mem_fracs {S : Submonoid D.hol} (h : g.1 ∈ D.holIn R) : mer D g ∈ fracs R S :=
  ⟨1, one_mem _, g, one_mem _, h, by simp⟩

theorem exists_common {S : Submonoid D.hol} {n : ℕ} {b : Fin n → MeromorphicField₂ D} (h : ∀ k, b k ∈ fracs R S) :
    ∃ F ∈ S, ∃ g : Fin n → D.hol, mer D F • b = mer D ∘ g := by
  choose F hF g _ _ e using h
  refine ⟨∏ k, F k, prod_mem fun k _ => hF k, fun k => (∏ l ∈ Finset.univ.erase k, F l) * g k, funext fun k => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, mul_assoc, e]

theorem mon_zero : D.mon 0 = 1 := by funext x; simp [mon]
theorem mon_add (a b : ι → PInvertedNaturals p) (x) : D.mon (a + b) x = D.mon a x * D.mon b x := by
  simp [mon, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

variable (D) in
def free (ρ : Rad ι) (i : ι) : Submonoid D.hol where
  carrier := {F | F ≠ 0 ∧ D.ord ρ F i = 0}
  one_mem' := ⟨one_ne_zero, by change D.ord ρ 1 i = 0; rw [← mon_zero (D := D), ord_mon]; rfl⟩
  mul_mem' {F F'} h h' := ⟨mul_ne_zero h.1 h'.1, by simp [ord_mul F.2 F'.2 (coe_ne h.1) (coe_ne h'.1), h.2, h'.2]⟩

variable (D) in
def monics (t : Set ι) : Submonoid D.hol where
  carrier := {F | ∃ a, D.IsMonic F a ∧ ∀ i ∈ t, a i = 0}
  one_mem' := ⟨0, fun x => by simp [mon], fun _ _ => rfl⟩
  mul_mem' := by
    rintro F F' ⟨a, h, e⟩ ⟨a', h', e'⟩
    refine ⟨a + a', fun x => ?_, fun i hi => by simp [e i hi, e' i hi]⟩
    have hm (a) : ‖D.mon a x‖ ≤ 1 := (mem_int.1 (mon_mem a)).2 x
    have : ‖F'.1 x‖ ≤ 1 := by
      simpa using (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ((h' x).trans (IsUltrametricDist.norm_natCast_le_one _ _)) (hm a'))
    rw [mon_add, show (F * F').1 x - D.mon a x * D.mon a' x = (F.1 x - D.mon a x) * F'.1 x + (F'.1 x - D.mon a' x) * D.mon a x by
      simp; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    exacts [(mul_le_of_le_one_right (norm_nonneg _) this).trans (h x), (mul_le_of_le_one_right (norm_nonneg _) (hm a)).trans (h' x)]

theorem ne_of_monics (h : F ∈ monics D t) : F ≠ 0 := fun e => (h.choose_spec.1.eventually F.2).1 (congrArg _ e)

theorem monics_mono (h : x ∈ fracs R (monics D t)) (hR : R ≤ R') (ht : t' ⊆ t) : x ∈ fracs R' (monics D t') :=
  let ⟨F, ⟨a, h, e⟩, g, u, v, w⟩ := h
  ⟨F, ⟨a, h, fun i hi => e i (ht hi)⟩, g, holIn_mono hR u, holIn_mono hR v, w⟩

theorem pol_eq_zero (h : x ∈ fracs ⊤ (free D ρ i)) : pol D ρ x = 0 := by
  obtain ⟨F, h, g, -, -, e⟩ := h
  rw [pol_eq h.1 e, polar_eq_zero h.2]

theorem eventually_free (h : x ∈ fracs R (monics D t)) (hi : i ∈ t) : ∀ᶠ ρ in Rad.radiiTendToOne ι, x ∈ fracs ⊤ (free D ρ i) := by
  obtain ⟨F, h, g, -, -, e⟩ := h
  have ⟨a, ha, h0⟩ := h
  exact (ha.eventually F.2).2.mono fun ρ hρ => ⟨F, ⟨ne_of_monics h, hρ ▸ h0 i hi⟩, g, F.2, g.2, e⟩

theorem exists_eventually_rim_polarPart_eq [IsRingOfIntegersOfClosed R] (h : x ∈ fracs R (monics D t)) : ∃ β : M p ι, (∀ b, β b ∈ R) ∧ ∀ᶠ ρ in Rad.radiiTendToOne ι, pol D ρ x = β := by
  obtain ⟨F, h, g, u, v, e⟩ := h
  have ⟨a, ha, _⟩ := h
  exact ⟨_, ha.mem u v, (ha.eventually F.2).2.mono fun ρ hρ => by rw [pol_eq (ne_of_monics h) e, polar, hρ]⟩

variable (D) in
structure Aut (s : Equiv.Perm ι) where
  map : X → X
  surj : Function.Surjective map
  l : ι → ℤ
  mono : D.IsMono map s l

namespace Aut
variable {s : Equiv.Perm ι} (ϕ : Aut D s)

theorem mor (R) : D.IsMor D R ϕ.map := fun i a => by simp only [ϕ.mono _ i a]; exact T_mem _ _

theorem inj : Function.Injective (ϕ.mor ⊤).hom := fun _ _ h => Subtype.ext (ϕ.surj.injective_comp_right (congrArg Subtype.val h))

def hom : MeromorphicField₂ D →+* MeromorphicField₂ D :=
  (IsLocalization.lift (M := nonZeroDivisors D.hol) (S := FractionRing D.hol) (g := (mer D).comp (ϕ.mor ⊤).hom) fun F =>
    (meromorphic_ofHol_ne_zero ((map_ne_zero_iff _ ϕ.inj).2 (nonZeroDivisors.ne_zero F.2))).isUnit).comp (fractionRingEquivMeromorphic D).symm.toRingHom

theorem hom_meromorphic_ofHol (g : D.hol) : ϕ.hom (mer D g) = mer D ((ϕ.mor ⊤).hom g) := by
  rw [hom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, meromorphicEquivFractionRing_symm_mer, IsLocalization.lift_eq, RingHom.comp_apply]

theorem hom_frac (h : mer D F * x = mer D g) : mer D ((ϕ.mor ⊤).hom F) * ϕ.hom x = mer D ((ϕ.mor ⊤).hom g) := by
  rw [← hom_meromorphic_ofHol, ← hom_meromorphic_ofHol, ← map_mul, h]

theorem hom_ne (h : F ≠ 0) : (ϕ.mor ⊤).hom F ≠ 0 := (map_ne_zero_iff _ ϕ.inj).2 h

theorem hom_comm {s'} (ψ : Aut D s') (h : ∀ x, ϕ.map (ψ.map x) = ψ.map (ϕ.map x)) (x : MeromorphicField₂ D) : ψ.hom (ϕ.hom x) = ϕ.hom (ψ.hom x) := by
  obtain ⟨F, g, hF, e⟩ := exists_frac x
  have (g : D.hol) : (ψ.mor ⊤).hom ((ϕ.mor ⊤).hom g) = (ϕ.mor ⊤).hom ((ψ.mor ⊤).hom g) := Subtype.ext (funext fun x => congrArg g.1 (h x))
  refine mul_left_cancel₀ (meromorphic_ofHol_ne_zero (ψ.hom_ne (ϕ.hom_ne hF))) ?_
  rw [ψ.hom_frac (ϕ.hom_frac e), this, this, ϕ.hom_frac (ψ.hom_frac e)]

def rad (ρ : Rad ι) : Rad ι where
  w i := (p : ℝ) ^ ϕ.l i * ρ.w (s i)
  pos i := mul_pos (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) (ρ.pos _)
  generic a c h := by
    have := ρ.generic (fun i => a (s.symm i) * (p : ℚ) ^ ϕ.l (s.symm i)) c (by rw [← h, ← Equiv.sum_comp s]; simp [mul_assoc])
    funext i
    simpa [zpow_ne_zero _ (show (p : ℚ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)] using congrFun this (s i)

theorem tendsto : Tendsto ϕ.rad (Rad.radiiTendToOne ι) (Rad.radiiTendToOne ι) :=
  tendsto_comap_iff.2 <| tendsto_pi_nhds.2 fun i => by
    simpa [rad, Rad.radiiTendToOne] using (tendsto_pi_nhds.1 (tendsto_comap (f := Rad.w (ι := ι)) (x := 𝓝 0)) (s i)).const_mul ((p : ℝ) ^ ϕ.l i)

theorem mem_free (h : x ∈ fracs ⊤ (free D (ϕ.rad ρ) i)) : ϕ.hom x ∈ fracs ⊤ (free D ρ (s i)) := by
  obtain ⟨F, h, g, -, -, e⟩ := h
  refine ⟨_, ⟨ϕ.hom_ne h.1, ?_⟩, _, Subtype.prop _, Subtype.prop _, ϕ.hom_frac e⟩
  exact (ϕ.mono.ord_comp (ρ' := ϕ.rad ρ) (fun _ => rfl) F.2 (coe_ne h.1) i).trans (by rw [h.2, MulZeroClass.mul_zero])

theorem mem_monics (h : x ∈ fracs R (monics D t)) (ht : ∀ i ∈ t', s.symm i ∈ t) : ϕ.hom x ∈ fracs R (monics D t') := by
  obtain ⟨F, ⟨a, h, h0⟩, g, u, v, e⟩ := h
  refine ⟨(ϕ.mor ⊤).hom F, ⟨fun i => ppow p (ϕ.l (s.symm i)) * a (s.symm i), fun x => ?_, fun i hi => by simp [h0 _ (ht i hi)]⟩,
    (ϕ.mor ⊤).hom g, (ϕ.mor R).comp_mem u, (ϕ.mor R).comp_mem v, ϕ.hom_frac e⟩
  refine le_of_eq_of_le (congrArg (‖F.1 (ϕ.map x) - ·‖) ?_) (h (ϕ.map x))
  rw [mon, ← Equiv.prod_comp s]
  simp [mon, ϕ.mono x]

variable [DecidableEq ι]

def tw : MeromorphicField₂ D →+ MeromorphicField₂ D := (Equiv.Perm.sign s : ℤ) • ϕ.hom.toAddMonoidHom

theorem tw_apply (x) : ϕ.tw x = Equiv.Perm.sign s • ϕ.hom x := rfl

theorem tw_mul (x y) : ϕ.tw (x * y) = ϕ.hom x * ϕ.tw y := by rw [tw_apply, tw_apply, map_mul, mul_smul_comm]

theorem pull_pol (x : MeromorphicField₂ D) : pol D ρ (ϕ.tw x) = D.pull D ϕ.map (pol D (ϕ.rad ρ) x) := by
  obtain ⟨F, g, hF, e⟩ := exists_frac x
  rw [pol_eq hF e, ϕ.mono.pull_polar (ρ := ρ) (fun _ => rfl) F.2 (coe_ne hF) g.2, tw_apply, Units.smul_def, map_zsmul,
    pol_eq (ϕ.hom_ne hF) (ϕ.hom_frac e)]
  rfl

theorem eventually_pol (h : x ∈ fracs (padicComplexIntegers₄ p) (monics D t)) :
    ∀ᶠ ρ in Rad.radiiTendToOne ι, ∀ g, pol D ρ (ϕ.hom (mer D g) * ϕ.tw x) = D.pull D ϕ.map (pol D ρ (mer D g * x)) := by
  obtain ⟨β, -, h⟩ := exists_eventually_rim_polarPart_eq h
  filter_upwards [h, ϕ.tendsto.eventually h] with ρ a b g
  rw [← tw_mul, pull_pol, pol_mul, pol_mul, a, b]

end Aut
end ArtinSoluble.C.Rec.Iota
