import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M]
  [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem ord_prod_pow (V : Place k M) {ι : Type} (s : Finset ι) (f : ι → M) (hf : ∀ i, f i ≠ 0)
    (n : ι → ℕ) : ord V (∏ i ∈ s, f i ^ n i) = ∑ i ∈ s, (n i : ℤ) * ord V (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ord_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ord_mul V (pow_ne_zero _ (hf a))
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hf i)), ord_pow, ih]

theorem finsum_ord_eq_zero {h : M} (hh : h ≠ 0) : ∑ᶠ V : Place k M, ord V h = 0 := by
  have h1 := deg_principal_divisor_eq_zero₂ (k := k) h
  rw [deg_eq_finsum] at h1
  simpa [principal_divisor_apply_eq_ord] using h1

theorem dvd_ord_of_dvd_ord_other_places {h : M} (hh : h ≠ 0) (V0 : Place k M) (hd : ∀ V : Place k M, V ≠ V0 → (p : ℤ) ∣ ord V h) :
    (p : ℤ) ∣ ord V0 h := by
  have h1 := (Int.castAddHom (ZMod p)).map_finsum (ord_finite (k := k) h)
  simp only [Int.coe_castAddHom] at h1
  rw [finsum_ord_eq_zero hh, finsum_eq_single _ V0 fun V hV => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (hd V hV)] at h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by rw [← h1, Int.cast_zero])

theorem prod_prod_pow_pow_eq {r d : ℕ} (f : Fin r → M) (v : Fin d → Fin r → ℕ) (c : Fin d → ℕ) :
    ∏ j, (∏ i, f i ^ v j i) ^ c j = ∏ i, f i ^ (∑ j, v j i * c j) := by
  simp only [← Finset.prod_pow, ← pow_mul]
  rw [Finset.prod_comm]
  simp only [Finset.prod_pow_eq_pow_sum]

theorem ku2 (h : PicardGroupStatement p k M) : KummerStatement p k M := by
  classical
  intro S r f hS hf hoff
  obtain ⟨V0, hV0⟩ := hS
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set T := S.erase V0 with hT
  let φ : (Fin r → ZMod p) →ₗ[ZMod p] (T → ZMod p) := ∑ i : Fin r,
    (LinearMap.proj i : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p).smulRight
      (fun V : T => ((ord V.1 (f i) : ℤ) : ZMod p))
  have hφ : ∀ (a : Fin r → ZMod p) (V : T), φ a V = ∑ i, a i * ((ord V.1 (f i) : ℤ) : ZMod p) := by
    intro a V
    simp [φ, LinearMap.sum_apply, Finset.sum_apply]
  set K := LinearMap.ker φ
  set d := Module.finrank (ZMod p) K
  let b := Module.finBasis (ZMod p) K
  let v : Fin d → Fin r → ℕ := fun j i => ((b j : Fin r → ZMod p) i).val
  let g : Fin d → M := fun j => ∏ i, f i ^ v j i
  have hg0 : ∀ j, g j ≠ 0 := fun j => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hf.1 i)
  have hgo : ∀ (j : Fin d) (V : Place k M), ((ord V (g j) : ℤ) : ZMod p) =
      ∑ i, (b j : Fin r → ZMod p) i * ((ord V (f i) : ℤ) : ZMod p) := by
    intro j V
    simp only [g, ord_prod_pow V _ f hf.1, v]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  have hne : ∀ (j : Fin d) (V : Place k M), V ≠ V0 → (p : ℤ) ∣ ord V (g j) := by
    intro j V hV
    by_cases hVS : V ∈ S
    · have hVT : V ∈ T := Finset.mem_erase.2 ⟨hV, hVS⟩
      have h1 := congrFun (LinearMap.mem_ker.1 (b j).2) ⟨V, hVT⟩
      rw [hφ] at h1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by rw [hgo]; exact h1)
    · simp only [g, ord_prod_pow V _ f hf.1]
      exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hoff i V hVS) _
  have hall : ∀ (j : Fin d) (V : Place k M), (p : ℤ) ∣ ord V (g j) := by
    intro j V
    by_cases hV : V = V0
    · subst hV; exact dvd_ord_of_dvd_ord_other_places (hg0 j) V (hne j)
    · exact hne j V hV
  have hind : Ind p g := by
    refine ⟨hg0, fun c hc => ?_⟩
    rw [show (∏ j, g j ^ c j) = ∏ i, f i ^ (∑ j, v j i * c j) from prod_prod_pow_pow_eq f v c] at hc
    have hd := hf.2 _ hc
    have hz : ∑ j, (c j : ZMod p) • b j = 0 := by
      apply Subtype.ext
      funext i
      have h2 := (ZMod.natCast_eq_zero_iff _ p).2 (hd i)
      push_cast at h2
      simp only [v, ZMod.natCast_zmod_val] at h2
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_zero, Pi.zero_apply]
      rw [← h2]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    intro j
    have h3 := Fintype.linearIndependent_iff.1 b.linearIndependent _ hz j
    exact (ZMod.natCast_eq_zero_iff _ p).1 h3
  have hd2 : d ≤ 2 * gen k M := h d g hind hall
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hle : Module.finrank (ZMod p) (LinearMap.range φ) ≤ T.card := by
    have := Submodule.finrank_le (LinearMap.range φ)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  rw [Module.finrank_fin_fun] at hrk
  have hTc : T.card + 1 = S.card := Finset.card_erase_add_one hV0
  have hrk2 : Module.finrank (ZMod p) (LinearMap.range φ) + d = r := hrk
  omega

end
end AbsoluteGrothendieck.ClassGroupPTorsion
