import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Derivations
import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.UniformizerPBasis
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerActions.Core
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory

theorem additive_derivation_pow {K A : Type} [Field K] [Field A] [Algebra K A] (d : K →+ A)
    (hd : ∀ x y, d (x * y) = x • d y + y • d x) (x : K) (n : ℕ) : d (x ^ n) = ((n : K) * x ^ (n - 1)) • d x := by
  have h1 : d 1 = 0 := by simpa using hd 1 1
  rcases n with _ | n
  · simp [h1]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hd, ih, smul_smul, ← add_smul]
    congr 1
    simp only [Nat.add_sub_cancel]
    push_cast; ring

theorem additive_derivation_sum_pow_char {K A : Type} [Field K] [Field A] [Algebra K A] (p : ℕ) [CharP K p] (d : K →+ A)
    (hd : ∀ x y, d (x * y) = x • d y + y • d x) (t : K) (b : Fin p → K) :
    d (∑ i, b i ^ p * t ^ (i : ℕ)) = (∑ i : Fin p, b i ^ p * (((i : ℕ) : K) * t ^ ((i : ℕ) - 1))) • d t := by
  rw [map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd, additive_derivation_pow d hd, additive_derivation_pow d hd, CharP.cast_eq_zero K p, zero_mul, zero_smul, smul_zero, add_zero, smul_smul]

theorem derivations_oneDimensional_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.DD := by
  intro l p _ ka K _ _ _ hB V t ht
  obtain ⟨hp, -, hfin, hch, hK⟩ := hB
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hPB : RamifiedWittVectors.IsPBasis₂ p (⊤ : Subfield K) ((⟨t, trivial⟩ : (⊤ : Subfield K)) : K) := by
    refine ⟨trivial, fun x _ => ?_⟩
    obtain ⟨b, hb, hu⟩ := existsUnique_pBasis_of_isUnif p hK ht x
    refine ⟨fun i => ⟨b i, trivial⟩, hb, fun c hc => funext fun i => Subtype.ext ?_⟩
    exact congrFun (hu (fun i => (c i : K)) hc) i
  obtain ⟨D, hD1, -⟩ := PBasisDerivation.exists_derivation_of_pBasis hPB
  let e : K →+ K := AddMonoidHom.mk' (fun x => (D ⟨x, trivial⟩ : K)) fun x y =>
    congrArg Subtype.val (D.map_add ⟨x, trivial⟩ ⟨y, trivial⟩)
  have he : ∀ x y, e (x * y) = x • e y + y • e x := fun x y =>
    congrArg Subtype.val (D.leibniz ⟨x, trivial⟩ ⟨y, trivial⟩)
  have het : e t = 1 := congrArg Subtype.val hD1
  have hc : ∀ c : ka, e (algebraMap ka K c) = 0 := fun c => by
    obtain ⟨d, rfl⟩ := exists_pow_char_eq p c
    rw [map_pow, additive_derivation_pow e he, CharP.cast_eq_zero K p, zero_mul, zero_smul]
  let L : K →ₗ[ka] K :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, he, hc, smul_zero, add_zero, RingHom.id_apply, Algebra.smul_def c, smul_eq_mul] }
  refine ⟨Derivation.mk' L he, het, fun x hx => ?_, fun A _ _ d hd x => ?_⟩
  · obtain ⟨b, rfl, -⟩ := existsUnique_pBasis_of_isUnif p hK ht x
    change e _ ∈ _
    rw [additive_derivation_sum_pow_char p e he, het, smul_eq_mul, mul_one]
    have htV : t ∈ V.1 := (V.1.valuation_le_one_iff t).1 ht.1.le
    exact sum_mem fun i _ => mul_mem (pow_mem (coeff_mem_of_sum_pBasis_mem p hK ht b hx i) _)
      (mul_mem (natCast_mem _ _) (pow_mem htV _))
  · obtain ⟨b, rfl, -⟩ := existsUnique_pBasis_of_isUnif p hK ht x
    change _ = e _ • _
    rw [additive_derivation_sum_pow_char p e he, het, smul_eq_mul, mul_one, additive_derivation_sum_pow_char p d hd]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
