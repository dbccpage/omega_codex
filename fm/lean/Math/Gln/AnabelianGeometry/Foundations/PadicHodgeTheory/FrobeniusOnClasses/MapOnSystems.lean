import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.FixedConstants
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section Wb
variable {r : ℕ} {O B K : Type} [NormedCommRing O] [NormedField B] [NormedCommRing K] {D : PolarGapData r O}

def SystemMapOfClassMap (C : PolarGapLaurentChart D B K) (l : ℕ) (Fq : C.toCe.Q →+ C.toCe.Q) (hG1 : ∀ g ∈ C.toCe.G 1, Fq g ∈ C.toCe.G 1) :
    C.toCe.Z l →+ C.toCe.Z l where
  toFun x := ⟨fun n => ⟨Fq (x.1 n).1, hG1 _ (x.1 n).2⟩, by
    have hx : ∀ n, l • (x.1 (n + 1)) = x.1 n := smul_succ_eq_of_mem_system _ x.2
    refine AddMonoidHom.mem_ker.2 (funext fun n => ?_)
    apply Subtype.ext
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, LinearMap.toAddMonoidHom_coe, LinearMap.funLeft_apply,
      AddMonoidHom.id_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul,
      AddSubgroup.coe_zero]
    rw [← map_nsmul, ← AddSubgroup.coe_nsmul, hx n, sub_self]⟩
  map_zero' := by
    apply Subtype.ext; funext n; apply Subtype.ext
    simp
  map_add' x y := by
    apply Subtype.ext; funext n; apply Subtype.ext
    simp

theorem at_systemMapOfClassMap (C : PolarGapLaurentChart D B K) (l : ℕ) (Fq : C.toCe.Q →+ C.toCe.Q) (hG1 : ∀ g ∈ C.toCe.G 1, Fq g ∈ C.toCe.G 1)
    (x : C.toCe.Z l) (n : ℕ) : C.toCe.at (SystemMapOfClassMap C l Fq hG1 x) n = Fq (C.toCe.at x n) := rfl

theorem lifts_pow_systemMapOfClassMap (hN : N1) {l m : ℕ} [Fact l.Prime] [CharP B l] (C : PolarGapLaurentChart D B K) {ρ : ℝ} (hρ : ρ < 1)
    (Fq : C.toCe.Q →+ C.toCe.Q) (hG : ∀ ρ' g, g ∈ C.toCe.G ρ' → Fq g ∈ C.toCe.G ρ')
    (hcl : ∀ u u', IsUnit u → IsUnit u' → (∀ j i, C.co u' j i = C.co u j i ^ l ^ m) → Fq (C.toCe.cl u) = C.toCe.cl u') :
    C.LiftsCoefficientMap C (· ^ l ^ m) ρ (SystemMapOfClassMap C l Fq (hG 1)) := by
  have : ExpChar B l := ExpChar.prime (Fact.out : l.Prime)
  set q := l ^ m
  have hq : 0 < q := pow_pos (Fact.out : l.Prime).pos _
  let φ : B →+* B := iterateFrobenius B l m
  have hφ : ∀ c, φ c = c ^ q := fun c => iterateFrobenius_def l m c
  have hc : Continuous φ := by
    have : (φ : B → B) = fun c => c ^ q := funext hφ
    rw [this]; exact continuous_pow q
  have hn : ∀ c, ‖φ c‖ = ‖c‖ ^ q := fun c => by rw [hφ, norm_pow]
  intro x n u u' hu hat hco
  rw [at_systemMapOfClassMap, hat]
  obtain ⟨v, -, hv, -⟩ := (hN K C.toCe).1 _ hu
  have huu : IsUnit u := (Units.mkOfMulEqOne _ _ hv).isUnit
  set u'' := CoefficientwiseRingHom φ q C hc hn u
  have hco'' : C.co u'' = fun j i => φ (C.co u j i) := coeff_coefficientwiseMap₂ φ q C hc hn u
  have hU'' := (principalUnit_coefficientwiseRingHom φ q C hc hn hq hu).1
  have hd : ‖u' - u''‖ ≤ ρ := by
    have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hco 0 0)
    refine (C.nr _ ρ hρ0).2 fun j i => ?_
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, hco'']; simp only [hφ]; exact hco j i
  obtain ⟨-, hu''u, hu'u, hcl'⟩ := cl_sub_cl_mem_of_norm_sub_le hN C.toCe hρ hU'' hd
  rw [hcl u u'' huu hu''u (fun j i => by rw [hco'']; simp only [hφ])]
  rw [← neg_sub]; exact (C.toCe.G ρ).neg_mem hcl'
end Wb
end PadicSections.G.LocalCurveModels
