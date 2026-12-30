import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.Frame
section

open scoped NumberField TensorProduct WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix WithZero DefiniteUnitaryGroup

set_option linter.unusedSectionVars false

namespace UnitaryBaseChange.LandherrOddDegree
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) {w : Pl E} (hw : conjPlace E w = w) {n : ℕ}

theorem fixed_unif {k : Type} [Field k] [StarRing k] [Valued k ℤᵐ⁰] (hv : ∀ x : k, Valued.v (star x) = Valued.v x)
    (hs : Function.Surjective (Valued.v : k → ℤᵐ⁰)) {b : k} (hb : Valued.v b ≤ 1)
    (hb' : Valued.v (star b - b) = 1) : ∃ p : k, star p = p ∧ Valued.v p = exp (-1 : ℤ) := by
  obtain ⟨π, hπ⟩ := hs (exp (-1 : ℤ))
  have e : (b * π + star (b * π)) - star b * (π + star π) = (b - star b) * π := by
    rw [star_mul']; ring
  have v1 : Valued.v ((b - star b) * π) = exp (-1 : ℤ) := by
    rw [map_mul, hπ, ← Valuation.map_neg, neg_sub, hb', one_mul]
  have le : ∀ y : k, Valued.v (y + star y) ≤ Valued.v y := fun y =>
    (Valuation.map_add _ _ _).trans (max_le le_rfl (hv y).le)
  by_cases h : Valued.v (π + star π) < exp (-1 : ℤ)
  · refine ⟨b * π + star (b * π), by rw [star_add, star_star, add_comm], le_antisymm ?_ ?_⟩
    · exact (le _).trans (by rw [map_mul, hπ]; exact mul_le_of_le_one_left zero_le hb)
    · by_contra! h2
      have h3 : Valued.v (star b * (π + star π)) < exp (-1 : ℤ) := by
        rw [map_mul, hv]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hb) h
      have := Valuation.map_sub_lt (Valued.v : Valuation k ℤᵐ⁰) h2 h3
      rw [e, v1] at this
      exact lt_irrefl _ this
  · exact ⟨π + star π, by rw [star_add, star_star, add_comm],
      le_antisymm ((le π).trans hπ.le) (not_lt.1 h)⟩

include hw in
theorem std_ex (ho : Odd n) (hu : ∃ b : 𝓞 E, w.valuation E (star (b : E) - b) = 1)
    (ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)) :
    ∃ ψ' : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w), DaggerIsConjTranspose C hw ψ' := by
  let _ := placeCompletionStarRing C hw
  let _ := localAlgebraStarRing (B := B) C hw
  have : StarModule (Ew E w) (LocalAlgebraAt B w) := ⟨localDagger_smul C hw⟩
  have hv : ∀ x : Ew E w, Valued.v (star x) = Valued.v x := valuation_localConj C hw
  have hf : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  obtain ⟨b₀, hb₀⟩ := hu
  set b := algebraMap E (Ew E w) (b₀ : E)
  have hb : Valued.v b ≤ 1 := by rw [v_alg]; exact w.valuation_le_one b₀
  have hb' : Valued.v (star b - b) = 1 := by
    change Valued.v (cw C hw _ - _) = 1
    rw [cw_algebraMap_eq_algebraMap_star, ← map_sub, v_alg, hb₀]
  obtain ⟨p, hps, hp⟩ := fixed_unif hv (w.valuedAdicCompletion_surjective E) hb hb'
  obtain ⟨β, hβ, -⟩ := exists_beta hb hb'
  have hN := norm_onto hv hf (int_cpt w)
    (Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)) (continuous_localConj C hw) hb hb'
  have hδ : star b - b ≠ 0 := by rintro h; simp [h] at hb'
  have hδ' : star (star b - b) = -(star b - b) := by simp
  have ho' : Odd (Fintype.card (Fin n)) := by simpa using ho
  have : Nonempty (Fin n) := ⟨⟨0, ho.pos⟩⟩
  obtain ⟨h, h1, h2, h3⟩ := exists_herm hδ hδ' ψ
  obtain ⟨x, hx⟩ := hN (p - 1) (by rw [star_sub, hps, star_one]) (by
    rw [Valuation.map_sub_swap]; exact Valuation.map_one_sub_of_lt _ (hp ▸ exp_lt))
  obtain ⟨y, a, ⟨y, rfl⟩, h4, h5⟩ := herm_odd (p := p) (x := x) hβ (by rw [hx]; ring)
    (by rintro h; rw [h, map_zero] at hp; exact exp_ne_zero hp.symm) (norm_or hps hp hN) ho' h1 h2
  exact ⟨_, std_of h3 y h4 h5⟩

end UnitaryBaseChange.LandherrOddDegree
end
section

open scoped NumberField TensorProduct WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix WithZero DefiniteUnitaryGroup

set_option linter.unusedSectionVars false

namespace UnitaryBaseChange.LandherrOddDegree
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) {w : Pl E} (hw : conjPlace E w = w) {n : ℕ}

include hw in
theorem std_stab (ho : Odd n) (hu : ∃ b : 𝓞 E, w.valuation E (star (b : E) - b) = 1)
    (ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w))
    (hψ : ∀ x ∈ ordOf B ψ, localDagger C hw x ∈ ordOf B ψ) :
    ∃ ψ' : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w), DaggerIsConjTranspose C hw ψ' ∧ ordOf B ψ' = ordOf B ψ := by
  let _ := placeCompletionStarRing C hw
  let _ := localAlgebraStarRing (B := B) C hw
  have : StarModule (Ew E w) (LocalAlgebraAt B w) := ⟨localDagger_smul C hw⟩
  have hv : ∀ x : Ew E w, Valued.v (star x) = Valued.v x := valuation_localConj C hw
  have hf : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  obtain ⟨b₀, hb₀⟩ := hu
  set b := algebraMap E (Ew E w) (b₀ : E)
  have hb : Valued.v b ≤ 1 := by rw [v_alg]; exact w.valuation_le_one b₀
  have hb' : Valued.v (star b - b) = 1 := by
    change Valued.v (cw C hw _ - _) = 1
    rw [cw_algebraMap_eq_algebraMap_star, ← map_sub, v_alg, hb₀]
  obtain ⟨p, hps, hp⟩ := fixed_unif hv (w.valuedAdicCompletion_surjective E) hb hb'
  obtain ⟨β, hβ, hβ'⟩ := exists_beta hb hb'
  have hN := norm_onto hv hf (int_cpt w)
    (Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)) (continuous_localConj C hw) hb hb'
  have hδ : star b - b ≠ 0 := by rintro h; simp [h] at hb'
  have hδ' : star (star b - b) = -(star b - b) := by simp
  have : Nonempty (Fin n) := ⟨⟨0, ho.pos⟩⟩
  obtain ⟨ψ', h1, h2⟩ := std_of_stab hv hβ hβ' hN hδ hδ'
    (fun x hx => (fixed_val hps hp x hx).elim fun r h => ⟨_, h⟩) ψ hψ
  exact ⟨ψ', h1, Set.ext h2⟩

include hw in
theorem std_J (ho : Odd n) (hu : ∃ b : 𝓞 E, w.valuation E (star (b : E) - b) = 1)
    (ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w))
    (hψ : ∀ x ∈ ordOf B ψ, localDagger C hw x ∈ ordOf B ψ) (J : Matrix (Fin n) (Fin n) (Ew E w))
    (hJh : Jᵀ.map (cw C hw) = J) (hJJ : J * J = 1) (hJi : ∀ i j, Valued.v (J i j) ≤ 1) :
    ∃ ψ' : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w),
      (∀ x, ψ' (localDagger C hw x) = J * (ψ' x)ᵀ.map (cw C hw) * J) ∧ ordOf B ψ' = ordOf B ψ := by
  obtain ⟨ψ₁, h₁, h₁'⟩ := std_stab C hw ho hu ψ hψ
  let _ := placeCompletionStarRing C hw
  have hv : ∀ x : Ew E w, Valued.v (star x) = Valued.v x := valuation_localConj C hw
  obtain ⟨b₀, hb₀⟩ := hu
  set b := algebraMap E (Ew E w) (b₀ : E)
  have hb : Valued.v b ≤ 1 := by rw [v_alg]; exact w.valuation_le_one b₀
  have hb' : Valued.v (star b - b) = 1 := by
    change Valued.v (cw C hw _ - _) = 1
    rw [cw_algebraMap_eq_algebraMap_star, ← map_sub, v_alg, hb₀]
  have hf : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  obtain ⟨β, hβ, hβ'⟩ := exists_beta hb hb'
  have hN := norm_onto hv hf (int_cpt w)
    (Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)) (continuous_localConj C hw) hb hb'
  obtain ⟨y, hy1, hy2, hy3⟩ := herm_int hv hβ hβ' hN (h := J) (g := J) hJh hJi hJi hJJ
  refine ⟨ψ₁.trans (cj y⁻¹), fun x => ?_, ?_⟩
  · have e1 : y.1ᴴ * J = (y⁻¹).1 := by
      rw [← Matrix.mul_one (y.1ᴴ * J), ← Units.mul_inv y, ← Matrix.mul_assoc, hy3, Matrix.one_mul]
    have hJ' : Jᴴ = J := hJh
    have e2 : J * ((y⁻¹).1)ᴴ = y.1 := by
      rw [← e1, conjTranspose_mul, conjTranspose_conjTranspose, hJ', ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
    change cj y⁻¹ (ψ₁ (localDagger C hw x)) = J * (cj y⁻¹ (ψ₁ x))ᴴ * J
    rw [conjByUnit_apply, conjByUnit_apply, h₁ x, inv_inv]
    change y.1 * (ψ₁ x)ᴴ * (y⁻¹).1 = J * (y.1 * ψ₁ x * (y⁻¹).1)ᴴ * J
    rw [conjTranspose_mul, conjTranspose_mul]
    simp only [← Matrix.mul_assoc]
    rw [e2, Matrix.mul_assoc _ y.1ᴴ J, e1]
  · rw [← h₁']
    ext x
    exact isIntegralMatrix_conjByUnit_iff (v := Valued.v) hy2 (by simpa using hy1) (ψ₁ x)

end UnitaryBaseChange.LandherrOddDegree
end
section

open scoped NumberField TensorProduct
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix DefiniteUnitaryGroup

set_option linter.unusedSectionVars false

namespace UnitaryBaseChange.LandherrOddDegree
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) {w u : Pl E} {N : ℕ}

noncomputable def jT (J0 : Matrix (Fin N) (Fin N) ℤ) (w : Pl E) : Matrix (Fin N) (Fin N) (Ew E w) :=
  (Int.castRingHom (Ew E w)).mapMatrix J0

theorem jT_mul_self_eq_one {J0 : Matrix (Fin N) (Fin N) ℤ} (hJJ : J0 * J0 = 1) (w : Pl E) : jT J0 w * jT J0 w = 1 := by
  rw [jT, ← map_mul, hJJ, map_one]

theorem v_int (w : Pl E) (k : ℤ) : Valued.v (k : Ew E w) ≤ 1 := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using v_nat w m
  · simpa using v_nat w m

theorem intM_jT (J0 : Matrix (Fin N) (Fin N) ℤ) (w : Pl E) : IsIntegralMatrix₆ Valued.v (jT J0 w) := fun i j => by
  simpa [jT] using v_int w (J0 i j)

theorem transpose_jT_map_cw {J0 : Matrix (Fin N) (Fin N) ℤ} (hJ0 : J0ᵀ = J0) (h : conjPlace E w = u) :
    (jT J0 w)ᵀ.map (cw C h) = jT J0 u := by
  ext i j
  have e := congrFun (congrFun hJ0 i) j
  rw [transpose_apply] at e
  simp only [jT, RingHom.mapMatrix_apply, Matrix.map_apply, transpose_apply, Int.coe_castRingHom, map_intCast, e]

noncomputable def jU {J0 : Matrix (Fin N) (Fin N) ℤ} (hJJ : J0 * J0 = 1) (w : Pl E) :
    (Matrix (Fin N) (Fin N) (Ew E w))ˣ := ⟨jT J0 w, jT J0 w, jT_mul_self_eq_one hJJ w, jT_mul_self_eq_one hJJ w⟩

theorem cj_jU_eq_jT_mul_mul_jT {J0 : Matrix (Fin N) (Fin N) ℤ} (hJJ : J0 * J0 = 1) (w : Pl E) (M) :
    cj (jU hJJ w) M = jT J0 w * M * jT J0 w := rfl

theorem exists_splitting_transport_involution {J0 : Matrix (Fin N) (Fin N) ℤ} (hJJ : J0 * J0 = 1) (h : conjPlace E w = u)
    (ψ : LocalAlgebraAt B u ≃ₐ[Ew E u] Matrix (Fin N) (Fin N) (Ew E u)) :
    ∃ ψ' : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin N) (Fin N) (Ew E w),
      (∀ x, ψ' x = jT J0 w * ((ψ (localDagger C h x)).map (cw C (cPl_symm h)))ᵀ * jT J0 w) ∧
      ∀ x, x ∈ ordOf B ψ' ↔ localDagger C h x ∈ ordOf B ψ := by
  have h' := cPl_symm h
  let ψ₁ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin N) (Fin N) (Ew E w) :=
          { toFun := fun x => ((ψ (localDagger C h x)).map (cw C h'))ᵀ
            invFun := fun M => localDagger C h' (ψ.symm (M.map (cw C h))ᵀ)
            left_inv := fun x => by
              have : (((ψ (localDagger C h x)).map (cw C h'))ᵀ.map (cw C h))ᵀ = ψ (localDagger C h x) := by
                ext; simp [localConj_localConj₂]
              simp only [this, ψ.symm_apply_apply, localDagger_localDagger]
            right_inv := fun M => by ext; simp [localDagger_localDagger, localConj_localConj₂]
            map_mul' := fun x y => by rw [localDagger_mul, map_mul, Matrix.map_mul, transpose_mul]
            map_add' := fun x y => by ext; simp
            commutes' := fun a => by
              rw [Algebra.algebraMap_eq_smul_one, localDagger_smul, localDagger_one, map_smul, map_one,
                Algebra.algebraMap_eq_smul_one]
              ext i j
              simp only [transpose_apply, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul,
                eq_comm (a := j)]
              split_ifs <;> simp [localConj_localConj₂] }
  refine ⟨ψ₁.trans (cj (jU hJJ w)), fun x => rfl, fun x => ?_⟩
  change IsIntegralMatrix₆ Valued.v (cj (jU hJJ w) (ψ₁ x)) ↔ _
  rw [isIntegralMatrix_conjByUnit_iff (intM_jT J0 w) (intM_jT J0 w)]
  change (∀ i j, Valued.v (cw C h' (ψ (localDagger C h x) j i)) ≤ 1) ↔ _
  simp only [valuation_localConj]; exact forall_comm

end UnitaryBaseChange.LandherrOddDegree
end
