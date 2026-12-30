import Gln.GaussianModel.FormsAsCovers.Boundary.Leaf.GraphNeighbourhood
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.EquationAtInfinity
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

namespace FormsAsCovers.Infinity.Pole
open Grand NumberField Patch FormsAsCovers.Tube
open FormsAsCovers.Graph (IsGauss)
open Matrix hiding vec

theorem exists_gaussian {F : Type} [Field F] [NumberField F] [IsGauss F] {i : 𝓞 F} (hi : i * i = -1) (two : Module.finrank ℚ F = 2) :
    ∃ φ : GaussianInt ≃+* 𝓞 F, ∀ z, φ z = z.re • 1 + z.im • i := by
  let φ : GaussianInt →+* 𝓞 F := Zsqrtd.lift ⟨i, by simpa⟩
  have := (IsGauss.out F).resolve_left (by omega)
  have sq : (i : F) ^ 2 = -1 := by simpa [pow_two] using congrArg (algebraMap _ F) hi
  have root : IsPrimitiveRoot (i : F) 4 := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow (p := 2) (n := 1) (by norm_num [sq]) (by grind))
  refine ⟨.ofBijective φ ⟨Zsqrtd.lift_injective _ fun a e => by nlinarith, fun x => ?_⟩, fun z => show φ z = _ by simp [φ]⟩
  refine Algebra.adjoin_le (S := φ.toIntAlgHom.range) (Set.singleton_subset_iff.2 ⟨⟨0, 1⟩, ?_⟩) (root.integralPowerBasis.adjoin_gen_eq_top.ge (Algebra.mem_top (x := x)))
  rw [root.integralPowerBasis_gen]; simp [φ]

theorem pow_four {z : GaussianInt} (h : IsUnit z) : z ^ 4 = 1 := by
  obtain ⟨a, b⟩ := z
  have e : a * a + b * b = 1 := by simpa [Zsqrtd.norm] using (Zsqrtd.norm_eq_one_iff' (by simp) _).2 h
  obtain ⟨_, _, _, _⟩ : -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 := by and_intros <;> nlinarith
  clear h
  interval_cases a <;> interval_cases b <;> revert e <;> decide

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {i : 𝓞 (Fld n)}

theorem exists_bases (hi : i * i = -1) (two : fdeg n = 2) : ∃ (K : Complexify n (frank n)) (t l : _), K.rot = Graph.GraphBandOrders.acting n i ∧ Deep.IsPair K t l ∧
    ∀ {c : Chain n} {h}, c.IsFixed → h ∈ linearGL n → Stays (view c h) → ∀ j,
      age (view c h) (t j) = left (view c h) j ∧ age (view c h).mirror (l j) = right (view c h) j := by
  obtain ⟨φ, eφ⟩ := exists_gaussian hi two
  obtain ⟨a, tr⟩ : ∃ a, ∀ z, (Tube.coords n).tr (φ z) = (a * z).re :=
    ⟨⟨(Tube.coords n).tr 1, -(Tube.coords n).tr i⟩, fun z => by rw [eφ, map_add, map_zsmul, map_zsmul]; simp [mul_comm]⟩
  obtain ⟨a, rfl⟩ : IsUnit a := by
    let j : Fin (frank n) := ⟨0, fieldRank_pos n⟩
    let L : (Fin n → ℤ) →+ ℤ := .mk' (fun u => (φ.symm ((Tube.coords n).vec.symm u j)).re) (by simp)
    obtain ⟨w, e⟩ : ∃ w, ∀ u, L u = u ⬝ᵥ w := ⟨_, L.toIntLinearMap.pi_apply_eq_sum_univ⟩
    obtain ⟨w, rfl⟩ := (Tube.coords n).covec.surjective w
    have this (z : GaussianInt) : (a * (φ.symm (w j) * z)).re = z.re := by
      have := e ((Tube.coords n).vec (Pi.single j (φ z)))
      rw [dotProduct_comm, Coords.pair] at this
      rw [← tr]; simpa [L] using this.symm
    simp only [← mul_assoc] at this
    refine .of_mul_eq_one (φ.symm (w j)) ?_
    generalize a * φ.symm (w j) = b at this
    exact Zsqrtd.ext (by simpa using this 1) (by simpa using this ⟨0, 1⟩)
  obtain ⟨K, eK⟩ := exists_complexify ((Tube.coords n).vec.symm.trans (.piCongrRight fun _ => φ.symm.toAddEquiv.trans (DistribMulAction.toAddEquiv _ a)))
  replace eK (v j) : K.f ((Tube.coords n).vec v) j = a * φ.symm (v j) := by simp [eK, Units.smul_def]
  obtain ⟨t, l, pair⟩ := Deep.exists_isPair K
  refine ⟨K, t, l, ext_of_mulVec_single fun b => (mulVec_single_one ..).trans (K.f.symm_apply_eq.2 (funext fun j => ?_)), pair, fun {c h} f m s j => ⟨?_, ?_⟩⟩
  · obtain ⟨v, e⟩ := (Tube.coords n).vec.surjective (Pi.single b 1)
    rw [← e, Graph.GraphBandOrders.acting, scalar_mulVec]
    simp [eK, φ.symm_apply_eq.2 (show i = φ ⟨0, 1⟩ by simp [eφ]), mul_left_comm]
  · let b : (Fld n)ˣ := Units.map ((algebraMap _ (Fld n)).comp φ.toRingHom).toMonoidHom a⁻¹
    have four : b ^ 4 = 1 := by rw [← map_pow, show a⁻¹ ^ 4 = 1 from Units.ext (pow_four a⁻¹.isUnit), map_one]
    have zero : c.fieldAnomaly b = 0 := by simpa [zpow_ofNat, four] using f.fieldAnomaly_zpow b 4
    have := s.age_smul f m (b := b) (a := φ a⁻¹.1) rfl (zero ▸ s.duration_pos) (v := Pi.single j 1) (by simp)
    rw [zero, add_zero] at this
    refine .trans (congrArg _ (K.f.injective (funext fun r => GaussianInt.toComplex_injective ((congrFun ((K.comm _).symm.trans (pair.left j)) r).trans ?_)))) this
    by_cases e : r = j <;> simp [eK, e]
  refine congrArg _ (dotProduct_eq _ _ fun u => ?_)
  have := pair.right j fun r => u r
  rw [K.comm] at this
  refine .trans (b := (K.f u j).re) (Int.cast_injective (α := ℝ) (by simpa [dotProduct, atomVec, Tests.Flat.int_apply] using this)) ?_
  obtain ⟨v, rfl⟩ := (Tube.coords n).vec.surjective u
  rw [eK, ← tr, Coords.pair]; simp

end FormsAsCovers.Infinity.Pole
