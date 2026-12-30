import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataExistence.FrobeniusConstants
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SpecialFibreStepConstruction
open PadicHodge BreuilKisin BreuilKisin.PowerSeriesFiltrations PadicHodge.O ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Classical
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

def rs (x : Qp p) (hx : ‖x‖ ≤ 1) : Fl p :=
  residueDatum ⟨(x : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩

theorem residue_eq_iff_norm_sub_lt_one {x y : Qp p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : rs x hx = rs y hy ↔ ‖x - y‖ < 1 := by
  unfold rs
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_norm_lt_one₂]
  show ‖(x : ℂ_[p]) - (y : ℂ_[p])‖ < 1 ↔ _
  rw [← BreuilKisin.FreenessAndGeneration.c_sub, PadicComplex.norm_extends]

theorem kk_rs_of_mem_of_norm_le_one {𝒦 : PadicCoeffField p} {c : Qp p} (hc : c ∈ 𝒦) (hc1 : ‖c‖ ≤ 1) : BreuilKisin.FreenessAndGeneration.kk 𝒦 (rs c hc1) := by
  refine ⟨(fl1.pi0 _).2, fun g hg => ?_⟩
  unfold rs
  rw [← residue_galois_equivariant₃]
  congr 1
  apply Subtype.ext
  show σC g (c : ℂ_[p]) = c
  rw [σC_coe, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg c hc]

theorem norm_τ_sub {𝒦 : PadicCoeffField p} (τ : SgK 𝒦 E) (c c' : 𝒦) :
    ‖((τ c : E) : Qp p) - ((τ c' : E) : Qp p)‖ = ‖(c : Qp p) - c'‖ := by
  have := norm_τ τ (c - c')
  simpa [map_sub] using this

theorem surj_τ (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) (τ : SgK B.𝒦 E) {b : Qp p} (hb : b ∈ B.𝒦)
    (hb1 : ‖b‖ ≤ 1) : ∃ c : B.𝒦, ‖(c : Qp p)‖ ≤ 1 ∧ ‖b - ((τ c : E) : Qp p)‖ < 1 := by
  let D : Set (Fl p) := {y | ∃ c : Qp p, c ∈ B.𝒦 ∧ ∃ hc : ‖c‖ ≤ 1, rs c hc = y}
  have hD : D.Finite := (BreuilKisin.FreenessAndGeneration.finite_residueField₂ BreuilKisin.wkR inferInstance).subset fun y ⟨c, hc, hc1, e⟩ => e ▸ kk_rs_of_mem_of_norm_le_one hc hc1
  have := hD.to_subtype
  have hKE := le_of_split hE.split
  have img : ∀ c : B.𝒦, ‖(c : Qp p)‖ ≤ 1 → ∃ h1 : ‖((τ c : E) : Qp p)‖ ≤ 1, rs _ h1 ∈ D := fun c hc => by
    have h1 : ‖((τ c : E) : Qp p)‖ ≤ 1 := by rw [norm_τ]; exact hc
    refine ⟨h1, ?_⟩
    obtain ⟨b2, hb2, hb21, e⟩ := hE.res ⟨_, (τ c).2, h1⟩
    exact ⟨b2, hb2, hb21, (residue_eq_iff_norm_sub_lt_one _ _).2 (by rw [norm_sub_rev]; exact e)⟩
  let pick : D → B.𝒦 := fun y => ⟨y.2.choose, y.2.choose_spec.1⟩
  have pick1 : ∀ y : D, ‖((pick y : B.𝒦) : Qp p)‖ ≤ 1 := fun y => y.2.choose_spec.2.choose
  have pick2 : ∀ y : D, rs _ (pick1 y) = y := fun y => y.2.choose_spec.2.choose_spec
  let T : D → D := fun y => ⟨rs _ (img (pick y) (pick1 y)).1, (img (pick y) (pick1 y)).2⟩
  have Tinj : Function.Injective T := fun y y' e => by
    have e1 := congrArg Subtype.val e
    simp only [T] at e1
    rw [residue_eq_iff_norm_sub_lt_one, norm_τ_sub] at e1
    apply Subtype.ext
    rw [← pick2 y, ← pick2 y']
    exact (residue_eq_iff_norm_sub_lt_one _ _).2 e1
  have Tsurj := Finite.injective_iff_surjective.1 Tinj
  obtain ⟨y, hy⟩ := Tsurj ⟨rs b hb1, b, hb, hb1, rfl⟩
  refine ⟨pick y, pick1 y, ?_⟩
  have e1 := congrArg Subtype.val hy
  simp only [T] at e1
  rw [residue_eq_iff_norm_sub_lt_one, norm_sub_rev] at e1
  exact e1

theorem lies_j (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) {σ σ' : Sg E} {τ : SgK B.𝒦 E}
    (h : Lies σ τ) (h' : Lies σ' τ) : jS σ = jS σ' := by
  have hKE := le_of_split hE.split
  refine AlgHom.ext fun a => ?_
  obtain ⟨b, hbK, hb1, hab⟩ := hE.res a
  obtain ⟨c, hc1, hbc⟩ := surj_τ B hE τ hbK hb1
  have hτ1 : ‖((τ c : E) : Qp p)‖ ≤ 1 := by rw [norm_τ]; exact hc1
  let t : OE E := ⟨_, (τ c).2, hτ1⟩
  have hat : ‖(a : Qp p) - (t : Qp p)‖ < 1 := by
    calc ‖(a : Qp p) - t‖ = ‖((a : Qp p) - b) + (b - t)‖ := by ring_nf
      _ ≤ max ‖(a : Qp p) - b‖ ‖b - t‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt hab hbc
  have e1 : ∀ s : Sg E, jS s a = jS s t := fun s => by
    rw [← sub_eq_zero, ← map_sub]; exact J_small _ (by simpa using hat)
  have e2 : ∀ s : Sg E, Lies s τ → jS s t = rs (c : Qp p) hc1 := fun s hs => by
    show residueDatum (thO s (algebraMap _ (IntegersTensorAinf E) t)) = _
    unfold rs
    congr 1
    apply Subtype.ext
    show thS s (algebraMap _ (IntegersTensorAinf E) t) = _
    rw [thetaEmbedding_algebraMap]
    show ((s (τ c) : Qp p) : ℂ_[p]) = _
    rw [hs c]
  rw [e1, e1, e2 σ h, e2 σ' h']

theorem theta_componentXiElement (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) {σ : Sg E} {τ : SgK B.𝒦 E} (h : Lies σ τ) :
    thS σ (componentXiElement B τ) = 0 := by
  have hj : jS σ = jK τ := lies_j B hE h (σOf_lies τ)
  rw [componentXiElement, map_add, map_mul, map_sub, map_sub, thetaEmbedding_idempotent, thetaEmbedding_ainfInclusion, thetaEmbedding_algebraMap, theta_teichmuller_eq_untilt₂, if_pos hj, map_one]
  have e1 : sO σ (πE B τ) = (B.π : ℂ_[p]) := by
    show ((σ (τ ⟨B.π, B.unif.1⟩) : Qp p) : ℂ_[p]) = _
    rw [h]
  rw [e1, B.h5.untilt]
  ring

end ArtinAllFieldsProofs.SpecialFibreStepConstruction
