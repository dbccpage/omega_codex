import Gln.ForMathlib.CommutativeAlgebra.Affine.DifferentialIdeal
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.ForMathlib.Field.Transcendence.AlgebraicIndependent
import Gln.ForMathlib.Derivation.Basic
import Gln.ForMathlib.WittJet.Pullback
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial Finsupp

noncomputable section

namespace WittJet

variable {ι : Type*} (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K] (dep : ι → ℕ)

variable {p K} in
def translate {S : Type*} [CommRing S] [Algebra K S] (y : ι → WittVector p S) :
    JetRing K dep →ₐ[K] JetRing S dep :=
  pullback dep dep fun l => C (y l) + X l

def taylor :
    JetRing K dep →ₐ[K] JetRing (JetRing K dep) dep := translate dep (genericWittPoint p K dep)

variable {dep} in
def hasseDeriv (I : WittIndex dep →₀ ℕ) : Module.End K (JetRing K dep) :=
  (lcoeff (JetRing K dep) I).restrictScalars K ∘ₗ (taylor p K dep).toLinearMap

variable {p K dep} {S : Type*} [CommRing S] [Algebra K S] {F G : JetRing K dep}
  {I J a : WittIndex dep →₀ ℕ}

theorem hasseDeriv_eq_coeff_taylor (I : WittIndex dep →₀ ℕ) (F : JetRing K dep) :
    hasseDeriv p K I F = (taylor p K dep F).coeff I := rfl

section Translate

theorem translate_eq_eval (y : ι → WittVector p S) : translate dep y =
    eval K dep fun l => WittVector.map C (y l) + genericWittPoint p S dep l := by
  simp [translate, pullback]

theorem eval_translate {S' : Type*} [CommRing S'] [Algebra K S'] [Algebra S S']
    [IsScalarTower K S S']
    (z : ι → WittVector p S') (y : ι → WittVector p S) (F : JetRing K dep) :
    eval S dep z (translate dep y F) =
      eval K dep (fun l => WittVector.map (algebraMap S S') (y l) + z l) F := by
  rw [translate_eq_eval]
  refine apply_eval_of_truncate_eq ((eval S dep z).restrictScalars K) (fun l => ?_) F
  simp only [map_add]
  congr 1 <;> ext j <;> simp [genericWittPoint]

theorem eval_translate_eq_eval_add (z y : ι → WittVector p S) (F : JetRing K dep) :
    eval S dep z (translate dep y F) = eval K dep (y + z) F := by
  simp [eval_translate, WittVector.map_id, Pi.add_def]

@[simp] theorem translate_zero (F : JetRing K dep) :
    translate dep (0 : ι → WittVector p K) F = F := by
  simpa [translate_eq_eval] using eval_genericWittPoint F

theorem translate_translate (y y' : ι → WittVector p K) (F : JetRing K dep) :
    translate dep y (translate dep y' F) = translate dep (y + y') F := by
  rw [translate_eq_eval y, eval_translate]
  simp only [translate_eq_eval, algebraMap_eq, Pi.add_apply, map_add, add_left_comm, add_assoc]

theorem constantCoeff_translate (y : ι → WittVector p S) (F : JetRing K dep) :
    constantCoeff (translate dep y F) = eval K dep y F := by
  rw [← eval_zero (p := p), eval_translate_eq_eval_add, add_zero]

theorem map_taylor (y : ι → WittVector p S) (F : JetRing K dep) :
    map (eval K dep y : JetRing K dep →+* S) (taylor p K dep F) = translate dep y F := by
  rw [← mapAlgHom_apply, taylor, translate_eq_eval, translate_eq_eval]
  refine apply_eval_of_truncate_eq _ (fun l => ?_) F
  simp only [map_add]
  congr 1 <;> ext j <;> simp [genericWittPoint]

theorem coeff_translate (y : ι → WittVector p S) (I : WittIndex dep →₀ ℕ) (F : JetRing K dep) :
    (translate dep y F).coeff I = eval K dep y (hasseDeriv p K I F) := by
  rw [← map_taylor, CompatibilityTheory.MvPolynomial.coeff_map]
  rfl

theorem translate_hasseDeriv (y : ι → WittVector p S) (I : WittIndex dep →₀ ℕ) (F : JetRing K dep) :
    translate dep y (hasseDeriv p K I F) = hasseDeriv p S I (translate dep y F) := by
  conv_lhs => rw [translate_eq_eval, ← coeff_translate, translate_eq_eval]
  conv_rhs => rw [hasseDeriv_eq_coeff_taylor, taylor,
    translate_eq_eval (genericWittPoint p S dep), eval_translate]
  simp only [map_add, add_assoc]
  rfl

theorem translate_mem_weightLE {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedCancelAddMonoid M] {ω : ι → M} {c : M} (hω : 0 ≤ ω) (y : ι → WittVector p S)
    (hF : F ∈ weightLE K (coordWeight p dep ω) c) :
    translate dep y F ∈ weightLE S (coordWeight p dep ω) c :=
  pullback_mem_weightLE
    (fun l ↦ add_mem (weightLE_mono (hω l) (monomial_mem_weightLE 0 _)) (X_mem_weightLE l)) hF

end Translate

section Rules

@[simp]
theorem hasseDeriv_zero (F : JetRing K dep) : hasseDeriv p K 0 F = F :=
  (constantCoeff_translate _ F).trans (eval_genericWittPoint F)

theorem hasseDeriv_mul_pow_char_pow_of_lt [CharP K p] {m : ℕ} (hI : ∀ v, I v < p ^ m)
    (F H : JetRing K dep) :
    hasseDeriv p K I (F * H ^ p ^ m) = hasseDeriv p K I F * H ^ p ^ m := by
  classical
  have vanishes {J} (le : J ≤ I) (ne : J ≠ 0) : (taylor p K dep H ^ p ^ m).coeff J = 0 := by
    obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 ne
    have not_dvd : ¬p ^ m ∣ J v :=
      Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hv) ((le v).trans_lt (hI v))
    rw [← map_iterateFrobenius_expand, CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_expand_of_not_dvd _ not_dvd, map_zero]
  rw [hasseDeriv_eq_coeff_taylor, map_mul, map_pow, CompatibilityTheory.MvPolynomial.coeff_mul,
    Finset.sum_eq_single_of_mem (I, 0) (by simp)]
  · simp only [← map_pow, ← hasseDeriv_eq_coeff_taylor, hasseDeriv_zero]
  · rintro ⟨L, J⟩ mem ne
    obtain rfl : L + J = I := by simpa using mem
    rw [vanishes le_add_self (by rintro rfl; simp at ne), mul_zero]

end Rules

section Support

variable {S : Set (WittIndex dep)}

theorem taylor_mem_subalgebra_of_mem_supported (hS : IsLowerSet S) (hF : F ∈ supported K S)
    {A : Subalgebra K (JetRing (JetRing K dep) dep)} (hX : ∀ v ∈ S, C (X v) ∈ A)
    (hY : ∀ v ∈ S, X v ∈ A) : taylor p K dep F ∈ A := by
  refine Algebra.adjoin_le (S := A.comap (taylor p K dep)) ?_ hF
  rintro _ ⟨⟨l, j⟩, hj, rfl⟩
  have mem (i : ℕ) (hi : i < j + 1) : ⟨l, i, hi.trans_le j.2⟩ ∈ S :=
    hS (Sigma.mk_le_mk_iff.mpr (Nat.le_of_lt_succ hi)) hj
  let W := WittVector.coeffSubring p (j + 1) A.toSubring
  have X_mem : WittVector.map C (genericWittPoint p K dep l) ∈ W :=
    WittVector.mem_coeffSubring.mpr fun i hi => by
      simpa [genericWittPoint, hi.trans_le j.2] using hX _ (mem i hi)
  have Y_mem : genericWittPoint p (JetRing K dep) dep l ∈ W :=
    WittVector.mem_coeffSubring.mpr fun i hi => by
      simpa [genericWittPoint, hi.trans_le j.2] using hY _ (mem i hi)
  show taylor p K dep (X ⟨l, j⟩) ∈ A
  rw [taylor, translate_eq_eval, eval_X]
  exact WittVector.mem_coeffSubring.mp (add_mem X_mem Y_mem) j (Nat.lt_succ_self j)

theorem hasseDeriv_mem_supported (hS : IsLowerSet S) (hF : F ∈ supported K S)
    (I : WittIndex dep →₀ ℕ) : hasseDeriv p K I F ∈ supported K S := by
  obtain ⟨G, hG⟩ : taylor p K dep F ∈ (mapAlgHom (supported K S).val).range :=
    taylor_mem_subalgebra_of_mem_supported hS hF
      (fun v hv => ⟨C ⟨X v, Algebra.subset_adjoin ⟨v, hv, rfl⟩⟩, by simp⟩)
      (fun v _ => ⟨X v, by simp⟩)
  simp [hasseDeriv_eq_coeff_taylor, ← hG, coeff_map]

theorem translate_mem_supported [Nontrivial K] (hS : IsLowerSet S) (hF : F ∈ supported K S)
    (y : ι → WittVector p K) : translate dep y F ∈ supported K S :=
  map_taylor y F ▸ taylor_mem_subalgebra_of_mem_supported hS hF
    (A := (supported K S).comap (mapAlgHom (eval K dep y)))
    (by simp [MvPolynomial.mem_supported]) (by simp)

end Support

end WittJet
