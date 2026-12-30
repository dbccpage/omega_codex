import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.GaloisActionOnPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (place_cases placeUnder_below_generator_pow orbit_split below_inert residueCard_eq_pow_inertiaDeg₂ one_lt_residueCard₁₁ cpow_pow cpow_shift)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
def aE (h : k ≤ k') (T : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (v : AutomorphicTensorProduct.Pl k) : ℂ[X] :=
  if e : ∃ p : AutomorphicTensorProduct.Pl k' × AutomorphicTensorProduct.Pl k', p.1 ≠ p.2 ∧ ov h v = {p.1, p.2} then eulerPolynomial₂ (tens (T e.choose.1) (T e.choose.2))
  else ∏ w ∈ ov h v, asP (T w)
theorem asaiEuler_eq_asaiFactor_satake (h : k ≤ k') (A : Isob k') (v : AutomorphicTensorProduct.Pl k) : asE h A v = aE h (satI A) v := rfl
abbrev tau (σ : k' ≃+* k') (w : AutomorphicTensorProduct.Pl k') : AutomorphicTensorProduct.Pl k' := below σ.toRingHom w
def IsSplitOrInertPlace (h : k ≤ k') (σ : k' ≃+* k') (v : AutomorphicTensorProduct.Pl k) : Prop :=
  (∃ w₁ w₂, w₁ ≠ w₂ ∧ ov h v = {w₁, w₂} ∧ fd h w₁ = 1 ∧ fd h w₂ = 1 ∧ tau σ w₁ = w₂ ∧ tau σ w₂ = w₁) ∨
  ∃ w, ov h v = {w} ∧ fd h w = 2 ∧ tau σ w = w
theorem tau_ne (C : CycExt k k' 2 s σ η) (v : AutomorphicTensorProduct.Pl k) (hs : SplitIn C.le v) (w : AutomorphicTensorProduct.Pl k') (hw : w ∈ ov C.le v) :
    tau σ w ≠ w := fun e => by
  obtain ⟨-, i⟩ := orbit_split C Nat.prime_two v hs w hw
  have := @i 0 (by simp) 1 (by simp) (by
    show below (σ ^ 0).toRingHom w = below (σ ^ 1).toRingHom w
    rw [pow_one]
    refine Eq.trans ?_ e.symm
    exact AutomorphicTensorProduct.below_id w)
  omega
theorem eventually_goodPlace_quadratic (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) : ∀ᶠ v in cofinite, IsSplitOrInertPlace C.le σ v := by
  filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae η] with v hur
  rcases place_cases hPl C Nat.prime_two v hur with ⟨e1, -, hc, hf⟩ | ⟨w, hw, hf, -⟩
  · left
    have hs : SplitIn C.le v := (hPl k k' 2 s σ η C Nat.prime_two v).2.1.2 e1
    obtain ⟨w₁, w₂, ne, e⟩ := Finset.card_eq_two.1 hc
    have m1 : w₁ ∈ ov C.le v := by rw [e]; simp
    have m2 : w₂ ∈ ov C.le v := by rw [e]; simp
    have t : ∀ w ∈ ov C.le v, tau σ w ∈ ov C.le v := fun w hw => by
      have := placeUnder_below_generator_pow C 1 w
      rw [pow_one] at this
      exact BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 (this.trans (BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 hw))
    have t1 := t w₁ m1
    have t2 := t w₂ m2
    rw [e, Finset.mem_insert, Finset.mem_singleton] at t1 t2
    exact ⟨w₁, w₂, ne, e, hf _ m1, hf _ m2, t1.resolve_left (tau_ne C v hs _ m1), t2.resolve_right (tau_ne C v hs _ m2)⟩
  · right
    refine ⟨w, hw, hf, ?_⟩
    have := below_inert C v w hw 1
    rwa [pow_one] at this
theorem asaiFactor_split (h : k ≤ k') (T : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (v : AutomorphicTensorProduct.Pl k) {w₁ w₂} (ne : w₁ ≠ w₂) (e : ov h v = {w₁, w₂}) :
    aE h T v = eulerPolynomial₂ (tens (T w₁) (T w₂)) := by
  have ex : ∃ p : AutomorphicTensorProduct.Pl k' × AutomorphicTensorProduct.Pl k', p.1 ≠ p.2 ∧ ov h v = {p.1, p.2} := ⟨(w₁, w₂), ne, e⟩
  rw [aE, dif_pos ex]
  obtain ⟨n2, e2⟩ := ex.choose_spec
  have e3 := e.symm.trans e2
  have a1 : ex.choose.1 ∈ ({w₁, w₂} : Finset (AutomorphicTensorProduct.Pl k')) := by rw [e3]; simp
  have a2 : ex.choose.2 ∈ ({w₁, w₂} : Finset (AutomorphicTensorProduct.Pl k')) := by rw [e3]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2
  rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
  · exact absurd (a1.trans a2.symm) n2
  · rw [a1, a2]
  · rw [a1, a2, b7_tens_comm]
  · exact absurd (a1.trans a2.symm) n2
theorem asaiFactor_of_unique_place (h : k ≤ k') (T : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (v : AutomorphicTensorProduct.Pl k) {w} (e : ov h v = {w}) : aE h T v = asP (T w) := by
  have ex : ¬ ∃ p : AutomorphicTensorProduct.Pl k' × AutomorphicTensorProduct.Pl k', p.1 ≠ p.2 ∧ ov h v = {p.1, p.2} := by
    rintro ⟨p, n, e2⟩
    rw [e] at e2
    have a1 : p.1 ∈ ({w} : Finset (AutomorphicTensorProduct.Pl k')) := by rw [e2]; simp
    have a2 : p.2 ∈ ({w} : Finset (AutomorphicTensorProduct.Pl k')) := by rw [e2]; simp
    simp only [Finset.mem_singleton] at a1 a2
    exact n (a1.trans a2.symm)
  rw [aE, dif_neg ex, e, Finset.prod_singleton]
def AsaiCrossTerm (h : k ≤ k') (σ : k' ≃+* k') (T T' : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (v : AutomorphicTensorProduct.Pl k) : ℂ[X] :=
  ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (tens (T w) (T' (tau σ w))))
theorem asaiFactor_add (h : k ≤ k') (T T' : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (v : AutomorphicTensorProduct.Pl k) (g : IsSplitOrInertPlace h σ v) :
    aE h (fun w => T w + T' w) v = aE h T v * aE h T' v * AsaiCrossTerm h σ T T' v := by
  rcases g with ⟨w₁, w₂, ne, e, f1, f2, t1, t2⟩ | ⟨w, e, f, t⟩
  · rw [asaiFactor_split h _ v ne e, asaiFactor_split h _ v ne e, asaiFactor_split h _ v ne e, AsaiCrossTerm, e, Finset.prod_pair ne, f1, f2, t1, t2,
      expand_one, expand_one, tens_add, tens_add_r, tens_add_r, b7_tens_comm (T' w₁) (T w₂)]
    simp only [eulerPolynomial_add_eq_mul]
    ring
  · rw [asaiFactor_of_unique_place h _ v e, asaiFactor_of_unique_place h _ v e, asaiFactor_of_unique_place h _ v e, AsaiCrossTerm, e, Finset.prod_singleton, f, t, asaiPolynomial_add]
abbrev cq (w : AutomorphicTensorProduct.Pl k') (y : ℝ) : ℂ := (SymplecticTransfer.qv w : ℂ) ^ (-(y : ℂ))
theorem tens_smul (c d : ℂ) (a b : Multiset ℂ) : tens (a.map (c * ·)) (b.map (d * ·)) = (tens a b).map (c * d * ·) := by
  simp only [tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]
  refine Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => ?_
  ring
theorem asaiFactor_shift (h : k ≤ k') (T : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (v : AutomorphicTensorProduct.Pl k) (g : IsSplitOrInertPlace h σ v) (y : ℝ) (z : ℂ) :
    evq v (aE h (fun w => (T w).map (cq w y * ·)) v) z = evq v (aE h T v) (z + y + y) := by
  have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith [one_lt_residueCard₁₁ v]
  have und : ∀ w ∈ ov h v, und h w = v := fun w hw => BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 hw
  rcases g with ⟨w₁, w₂, ne, e, f1, f2, t1, t2⟩ | ⟨w, e, f, t⟩
  · have m1 : w₁ ∈ ov h v := by rw [e]; simp
    have m2 : w₂ ∈ ov h v := by rw [e]; simp
    have e1 : SymplecticTransfer.qv w₁ = SymplecticTransfer.qv v := by rw [residueCard_eq_pow_inertiaDeg₂ h w₁, und _ m1, f1, pow_one]
    have e2 : SymplecticTransfer.qv w₂ = SymplecticTransfer.qv v := by rw [residueCard_eq_pow_inertiaDeg₂ h w₂, und _ m2, f2, pow_one]
    rw [asaiFactor_split h _ v ne e, asaiFactor_split h _ v ne e, evq, evq, tens_smul, eval_eulerPolynomial_map_mul, cq, cq, e1, e2, cpow_shift]
  · have m1 : w ∈ ov h v := by rw [e]; simp
    have e1 : SymplecticTransfer.qv w = SymplecticTransfer.qv v ^ 2 := by rw [residueCard_eq_pow_inertiaDeg₂ h w, und _ m1, f]
    have e2 : cq w y = cq v y * cq v y := by
      rw [cq, e1, cpow_pow _ q0 2 (y : ℂ), pow_two]
    rw [asaiFactor_of_unique_place h _ v e, asaiFactor_of_unique_place h _ v e, evq, evq, eval_asaiPolynomial_map_mul, e2, cpow_shift]
theorem eval_asaiCrossTerm (h : k ≤ k') (T T' : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (v : AutomorphicTensorProduct.Pl k) (z : ℂ) :
    evq v (AsaiCrossTerm h σ T T' v) z = ∏ w ∈ ov h v, (eulerPolynomial₂ (tens (T w) (T' (tau σ w)))).eval ((SymplecticTransfer.qv w : ℂ) ^ (-z)) := by
  rw [evq, AsaiCrossTerm, eval_prod]
  refine Finset.prod_congr rfl fun w hw => ?_
  have e := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 hw
  rw [expand_eval, residueCard_eq_pow_inertiaDeg₂ h w, e, cpow_pow _ (by linarith [one_lt_residueCard₁₁ v]) _ _]
end CMBaseChange
