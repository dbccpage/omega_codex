import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.OpenStabilizers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Action

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem kernelConj_eq_left_mul_action_mul_inv_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) : kernelConj₂AtEveryPrime f v = f.left * A.ρ1 f.right v * f.left⁻¹ := by
  simp [kernelConj₂AtEveryPrime]

def openStabilizerSubfieldAtEveryPrime {K : Type*} [Field K] (ψ : ArithSemidirectProduct₂AtEveryPrime A → K →+* K) : Subfield K where
  carrier := {z | ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : ArithSemidirectProduct₂AtEveryPrime A, f.left ∈ N → galoisComponent₂AtEveryPrime f ∈ U → ψ f z = z}
  zero_mem' := ⟨⊤, ⊤, isOpen_univ, isOpen_univ, fun f _ _ => map_zero _⟩
  one_mem' := ⟨⊤, ⊤, isOpen_univ, isOpen_univ, fun f _ _ => map_one _⟩
  add_mem' := by
    rintro a b ⟨N1, U1, hN1, hU1, h1⟩ ⟨N2, U2, hN2, hU2, h2⟩
    refine ⟨N1 ⊓ N2, U1 ⊓ U2, hN1.inter hN2, hU1.inter hU2, fun f hf hu => ?_⟩
    rw [map_add, h1 f hf.1 hu.1, h2 f hf.2 hu.2]
  mul_mem' := by
    rintro a b ⟨N1, U1, hN1, hU1, h1⟩ ⟨N2, U2, hN2, hU2, h2⟩
    refine ⟨N1 ⊓ N2, U1 ⊓ U2, hN1.inter hN2, hU1.inter hU2, fun f hf hu => ?_⟩
    rw [map_mul, h1 f hf.1 hu.1, h2 f hf.2 hu.2]
  neg_mem' := by
    rintro a ⟨N1, U1, hN1, hU1, h1⟩
    exact ⟨N1, U1, hN1, hU1, fun f hf hu => by rw [map_neg, h1 f hf hu]⟩
  inv_mem' := by
    rintro a ⟨N1, U1, hN1, hU1, h1⟩
    exact ⟨N1, U1, hN1, hU1, fun f hf hu => by rw [map_inv₀, h1 f hf hu]⟩

theorem e3_w_one_atEveryPrime {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) : w 1 = 0 := by
  have h := hw.2.1 1 V.one_mem 1 V.one_mem
  rw [mul_one] at h
  exact left_eq_add.1 h

theorem exists_open_conjugateSubgroup_eq_and_eqOn_atEveryPrime {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : ArithSemidirectProduct₂AtEveryPrime A, f.left ∈ V → galoisComponent₂AtEveryPrime f ∈ U →
      conjugateSubgroup₄AtEveryPrime f V = V ∧ Set.EqOn (e3_tr_atEveryPrime f w) w V := by
  obtain ⟨_, hadd, U, hU, hUw⟩ := hw
  refine ⟨U, hU, fun f hf hσ => ?_⟩
  have hgood : ∀ g : ArithSemidirectProduct₂AtEveryPrime A, g.left ∈ V → galoisComponent₂AtEveryPrime g ∈ U → ∀ v ∈ V, kernelConj₂AtEveryPrime g v ∈ V := by
    intro g hg hgσ v hv
    rw [kernelConj_eq_left_mul_action_mul_inv_atEveryPrime]
    exact V.mul_mem (V.mul_mem hg (hUw g.right hgσ v hv).1) (V.inv_mem hg)
  have hσ' : galoisComponent₂AtEveryPrime f⁻¹ ∈ U := by rw [galoisComponent_inv₄_atEveryPrime]; exact U.inv_mem hσ
  have hf' : (f⁻¹).left ∈ V := by
    rw [SemidirectProduct.inv_left]
    exact (hUw (f.right)⁻¹ (by simpa [galoisComponent₂AtEveryPrime] using hσ') _ (V.inv_mem hf)).1
  have hcV : conjugateSubgroup₄AtEveryPrime f V = V := by
    ext v
    rw [mem_conjugateSubgroup_iff₅_atEveryPrime]
    constructor
    · intro h
      have := hgood f hf hσ _ h
      rwa [kernelConj_kernelConj_inv_atEveryPrime] at this
    · exact hgood f⁻¹ hf' hσ' v
  refine ⟨hcV, fun v hv => ?_⟩
  have hy : kernelConj₂AtEveryPrime f⁻¹ v ∈ V := hgood f⁻¹ hf' hσ' v hv
  set y := kernelConj₂AtEveryPrime f⁻¹ v
  have hv' : v = kernelConj₂AtEveryPrime f y := (kernelConj_kernelConj_inv_atEveryPrime f v).symm
  have hρ := hUw f.right hσ y hy
  have h0 : w 1 = 0 := e3_w_one_atEveryPrime ⟨‹_›, hadd, U, hU, hUw⟩
  have hsplit : w (f.left * A.ρ1 f.right y * f.left⁻¹) = w (A.ρ1 f.right y) := by
    rw [hadd _ (V.mul_mem hf hρ.1) _ (V.inv_mem hf), hadd _ hf _ hρ.1]
    have : w f.left + w f.left⁻¹ = 0 := by rw [← hadd _ hf _ (V.inv_mem hf), mul_inv_cancel, h0]
    linear_combination this
  show chi p (galoisComponent₂AtEveryPrime f) * galoisComponent₂AtEveryPrime f • w y = w v
  rw [hv', kernelConj_eq_left_mul_action_mul_inv_atEveryPrime, hsplit, hρ.2]

theorem e3_cont_atEveryPrime (H : e3_Hyp_atEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) (hB : T.Br) (z : T.KK) :
    z ∈ openStabilizerSubfieldAtEveryPrime (fun f => e3_ψ_atEveryPrime H T hT hB f) := by
  obtain ⟨V, hV, hz⟩ := hT z
  rw [KY_eq_adjoin_atEveryPrime H.gal H.om T hV] at hz
  let S := openStabilizerSubfieldAtEveryPrime (fun f => e3_ψ_atEveryPrime H T hT hB f)
  have halg : ∀ s : Qb p, algebraMap (Qb p) T.KK s ∈ S := by
    intro s
    refine ⟨⊤, MulAction.stabilizer (padicAbsGaloisGroup p) s, isOpen_univ, stabilizer_isOpen_of_isIntegral s,
      fun f _ hf => ?_⟩
    rw [(e3_ψ_good_atEveryPrime H T hT hB f).1]
    congr 1
  have hle : IntermediateField.adjoin (Qb p) (e3_S_atEveryPrime T.toPre0AtEveryPrime V) ≤ S.toIntermediateField halg := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨w, hw, w', hw', rfl⟩
    obtain ⟨U1, hU1, h1⟩ := exists_open_conjugateSubgroup_eq_and_eqOn_atEveryPrime hw
    obtain ⟨U2, hU2, h2⟩ := exists_open_conjugateSubgroup_eq_and_eqOn_atEveryPrime hw'
    refine ⟨V, U1 ⊓ U2, hV, hU1.inter hU2, fun f hf hσ => ?_⟩
    rw [(e3_ψ_good_atEveryPrime H T hT hB f).2 V hV w hw w' hw', (h1 f hf hσ.1).1, formRatio₂AtEveryPrime, formRatio₂AtEveryPrime,
      formOfWeightFunction_congr₂_atEveryPrime T.toPre0AtEveryPrime (h1 f hf hσ.1).2, formOfWeightFunction_congr₂_atEveryPrime T.toPre0AtEveryPrime (h2 f hf hσ.2).2]
  exact hle hz

end

end AbsoluteGrothendieck.CrossedProductTowers.E3
