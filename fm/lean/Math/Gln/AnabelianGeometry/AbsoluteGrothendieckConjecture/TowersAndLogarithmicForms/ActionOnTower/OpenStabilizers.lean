import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Action

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem kernelConj_eq_left_mul_action_mul_inv (f : ArithSemidirectProduct₂ A) (v : X.F) : kernelConj₂ f v = f.left * A.ρ1 f.right v * f.left⁻¹ := by
  simp [kernelConj₂]

def openStabilizerSubfield {K : Type*} [Field K] (ψ : ArithSemidirectProduct₂ A → K →+* K) : Subfield K where
  carrier := {z | ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : ArithSemidirectProduct₂ A, f.left ∈ N → galoisComponent₂ f ∈ U → ψ f z = z}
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

theorem e3_w_one {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A V) : w 1 = 0 := by
  have h := hw.2.1 1 V.one_mem 1 V.one_mem
  rw [mul_one] at h
  exact left_eq_add.1 h

theorem exists_open_conjugateSubgroup_eq_and_eqOn {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A V) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : ArithSemidirectProduct₂ A, f.left ∈ V → galoisComponent₂ f ∈ U →
      conjugateSubgroup₄ f V = V ∧ Set.EqOn (e3_tr f w) w V := by
  obtain ⟨_, hadd, U, hU, hUw⟩ := hw
  refine ⟨U, hU, fun f hf hσ => ?_⟩
  have hgood : ∀ g : ArithSemidirectProduct₂ A, g.left ∈ V → galoisComponent₂ g ∈ U → ∀ v ∈ V, kernelConj₂ g v ∈ V := by
    intro g hg hgσ v hv
    rw [kernelConj_eq_left_mul_action_mul_inv]
    exact V.mul_mem (V.mul_mem hg (hUw g.right hgσ v hv).1) (V.inv_mem hg)
  have hσ' : galoisComponent₂ f⁻¹ ∈ U := by rw [galoisComponent_inv₄]; exact U.inv_mem hσ
  have hf' : (f⁻¹).left ∈ V := by
    rw [SemidirectProduct.inv_left]
    exact (hUw (f.right)⁻¹ (by simpa [galoisComponent₂] using hσ') _ (V.inv_mem hf)).1
  have hcV : conjugateSubgroup₄ f V = V := by
    ext v
    rw [mem_conjugateSubgroup_iff₅]
    constructor
    · intro h
      have := hgood f hf hσ _ h
      rwa [kernelConj_kernelConj_inv] at this
    · exact hgood f⁻¹ hf' hσ' v
  refine ⟨hcV, fun v hv => ?_⟩
  have hy : kernelConj₂ f⁻¹ v ∈ V := hgood f⁻¹ hf' hσ' v hv
  set y := kernelConj₂ f⁻¹ v
  have hv' : v = kernelConj₂ f y := (kernelConj_kernelConj_inv f v).symm
  have hρ := hUw f.right hσ y hy
  have h0 : w 1 = 0 := e3_w_one ⟨‹_›, hadd, U, hU, hUw⟩
  have hsplit : w (f.left * A.ρ1 f.right y * f.left⁻¹) = w (A.ρ1 f.right y) := by
    rw [hadd _ (V.mul_mem hf hρ.1) _ (V.inv_mem hf), hadd _ hf _ hρ.1]
    have : w f.left + w f.left⁻¹ = 0 := by rw [← hadd _ hf _ (V.inv_mem hf), mul_inv_cancel, h0]
    linear_combination this
  show chi p (galoisComponent₂ f) * galoisComponent₂ f • w y = w v
  rw [hv', kernelConj_eq_left_mul_action_mul_inv, hsplit, hρ.2]

theorem e3_cont (H : e3_Hyp X A) (T : Pre A) (hT : T.Tower) (hB : T.Br) (z : T.KK) :
    z ∈ openStabilizerSubfield (fun f => e3_ψ H T hT hB f) := by
  obtain ⟨V, hV, hz⟩ := hT z
  rw [KY_eq_adjoin H.gal H.om T hV] at hz
  let S := openStabilizerSubfield (fun f => e3_ψ H T hT hB f)
  have halg : ∀ s : Qb p, algebraMap (Qb p) T.KK s ∈ S := by
    intro s
    refine ⟨⊤, MulAction.stabilizer (padicAbsGaloisGroup p) s, isOpen_univ, stabilizer_isOpen_of_isIntegral s,
      fun f _ hf => ?_⟩
    rw [(e3_ψ_good H T hT hB f).1]
    congr 1
  have hle : IntermediateField.adjoin (Qb p) (e3_S T.toPre0 V) ≤ S.toIntermediateField halg := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨w, hw, w', hw', rfl⟩
    obtain ⟨U1, hU1, h1⟩ := exists_open_conjugateSubgroup_eq_and_eqOn hw
    obtain ⟨U2, hU2, h2⟩ := exists_open_conjugateSubgroup_eq_and_eqOn hw'
    refine ⟨V, U1 ⊓ U2, hV, hU1.inter hU2, fun f hf hσ => ?_⟩
    rw [(e3_ψ_good H T hT hB f).2 V hV w hw w' hw', (h1 f hf hσ.1).1, formRatio₂, formRatio₂,
      formOfWeightFunction_congr₂ T.toPre0 (h1 f hf hσ.1).2, formOfWeightFunction_congr₂ T.toPre0 (h2 f hf hσ.2).2]
  exact hle hz

end
end AbsoluteGrothendieck.CrossedProductTowers.E3
