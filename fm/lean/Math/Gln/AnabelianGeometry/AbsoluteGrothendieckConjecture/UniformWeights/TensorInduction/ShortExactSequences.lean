import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.GradedPieces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.FlagProjectors

namespace AbsoluteGrothendieck.UniformWeights.TensorInduction₃
open PiTensorProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {U : Subgroup G} (F : normalisedCyclicCharacter p G U)

theorem zero_T (x : G) (T : ModuleClass p G) (hT : Thick p U x T) :
    T PUnit (Representation.trivial (ZMod p) G PUnit) := by
  apply hT.1
  · intro m; convert isOpen_univ; ext y; simp
  · exact ⟨0, fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩

theorem thick_tensorInduction_of_shortExact {A B C : Type} [AddCommGroup A] [Module (ZMod p) A] [AddCommGroup B] [Module (ZMod p) B]
    [AddCommGroup C] [Module (ZMod p) C] (rA : Representation (ZMod p) U A) (rB : Representation (ZMod p) U B)
    (rC : Representation (ZMod p) U C) (i : A →ₗ[ZMod p] B) (πC : B →ₗ[ZMod p] C)
    (hU : IsOpen (U : Set G)) (hA : HasOpenStabilizers p rA) (hB : HasOpenStabilizers p rB) (hC : HasOpenStabilizers p rC)
    (hi : Function.Injective i) (hπ : Function.Surjective πC) (hex : Function.Exact i πC)
    (hiu : ∀ (y : U) (m : A), i (rA y m) = rB y (i m)) (hπu : ∀ (y : U) (m : B), πC (rB y m) = rC y (πC m))
    (T : ModuleClass p G) (hT : Thick p U F.x T) :
    T _ (tensorInducedRep F rB) → T _ (tensorInducedRep F rC) → T _ (tensorInducedRep F rA) := by
  classical
  intro hTB hTC
  obtain ⟨P0, hP0⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  obtain ⟨σ, hσ⟩ := πC.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  have hP0' : ∀ a, P0 (i a) = a := fun a => LinearMap.congr_fun hP0 a
  have hσ' : ∀ c, πC (σ c) = c := fun c => LinearMap.congr_fun hσ c
  have hπi : ∀ a, πC (i a) = 0 := fun a => (hex (i a)).2 ⟨a, rfl⟩
  let e : Module.End (ZMod p) B := i ∘ₗ P0
  have he : e * e = e := by
    apply LinearMap.ext; intro b; simp [e, hP0']
  have hei : ∀ a, e (i a) = i a := fun a => by simp [e, hP0']
  have h1e : ∀ a, (1 - e) (i a) = 0 := fun a => by simp [hei]
  have hflag : ∀ u : U, (1 - e) * rB u * e = 0 := by
    intro u; apply LinearMap.ext; intro b
    simp only [Module.End.mul_apply, LinearMap.zero_apply]
    change (1 - e) (rB u (i (P0 b))) = 0
    rw [← hiu, h1e]
  have hP : isGradedProjectorFamily F (tensorInducedRep F rB) (tensorPowerProjector e) :=
    ⟨tensorPowerProjector_mul e he, sum_tensorPowerProjector e, fun g S S' h => projector_mul_tensorInduction_mul_projector_eq_zero e F rB hflag g S S' h⟩
  have hsB : HasOpenStabilizers p (tensorInducedRep F rB) := smooth_tensorInduction F rB hU hB
  have hπe : πC ∘ₗ e = 0 := by apply LinearMap.ext; intro b; simp [e, hπi]
  have hker : ∀ y, map (fun _ : ZMod p => πC) y = 0 ↔ y ∈ factorFiltration (tensorPowerProjector e) 1 := by
    intro y
    have h0 : ∀ S : Finset (ZMod p), S.card < 1 → S = ∅ := fun S hS => Finset.card_eq_zero.1 (by omega)
    constructor
    · intro hy S hS
      rw [h0 S hS]
      have hc : (1 - e) ∘ₗ σ ∘ₗ πC = 1 - e := by
        apply LinearMap.ext; intro b
        obtain ⟨a, ha⟩ := (hex (σ (πC b) - b)).1 (by rw [map_sub, hσ', sub_self])
        have := congrArg (fun z : B => ((1 : Module.End (ZMod p) B) - e) z) ha
        rw [h1e, map_sub] at this
        simp only [LinearMap.comp_apply]
        exact (sub_eq_zero.1 this.symm)
      have := congrArg (map (fun _ : ZMod p => (1 - e) ∘ₗ σ)) hy
      rw [map_zero, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp] at this
      simp only [LinearMap.comp_assoc, hc] at this
      convert this using 2
      unfold tensorPowerProjector; simp
    · intro hy
      rw [eq_sum_gradedProjector_apply hP y, map_sum]
      refine Finset.sum_eq_zero fun S _ => ?_
      rcases Finset.eq_empty_or_nonempty S with h | ⟨q, hq⟩
      · rw [hy S (by simp [h]), map_zero]
      · rw [tensorPowerProjector, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, tensorPower_map_eq_zero_of_factor_eq_zero _ q, LinearMap.zero_apply]
        apply LinearMap.ext; intro b
        have := LinearMap.congr_fun hπe b
        simpa [hq] using this
  have hF1 : T _ (filtrationRep hP 1) := by
    refine ((hT.2 _ _ _ (filtrationRep hP 1) (tensorInducedRep F rB) (tensorInducedRep F rC) (factorFiltration (tensorPowerProjector e) 1).subtype
      (map (fun _ : ZMod p => πC)) (smooth_filtrationRep hP hsB 1) hsB (smooth_tensorInduction F rC hU hC)
      (Submodule.injective_subtype _) ?_ ?_ ?_ ?_).2.2 hTB hTC)
    · intro y
      refine ⟨map (fun _ : ZMod p => σ) y, ?_⟩
      rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
      have : (fun _ : ZMod p => πC ∘ₗ σ) = fun _ => LinearMap.id := by funext q; exact hσ
      rw [this, PiTensorProduct.map_id, LinearMap.id_apply]
    · intro y
      rw [hker]
      exact ⟨fun h => ⟨⟨y, h⟩, rfl⟩, fun ⟨z, hz⟩ => hz ▸ z.2⟩
    · intro y m; rfl
    · intro y m; exact map_tensorInduction_apply F rC rB πC hπu y m
  have hFp := filtrationRep_mem_thick_class hP hsB T hT hF1 p (Nat.Prime.one_lt Fact.out).le le_rfl
  have hmem : ∀ y, map (fun _ : ZMod p => i) y ∈ factorFiltration (tensorPowerProjector e) p := by
    intro y S hS
    have hne : S ≠ Finset.univ := by
      intro h; rw [h, Finset.card_univ, ZMod.card] at hS; omega
    obtain ⟨q, hq⟩ : ∃ q, q ∉ S := by
      by_contra h; push Not at h; exact hne (Finset.eq_univ_of_forall h)
    rw [tensorPowerProjector, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, tensorPower_map_eq_zero_of_factor_eq_zero _ q, LinearMap.zero_apply]
    apply LinearMap.ext; intro a; simp [hq, h1e]
  let j : primeTensorPower p A →ₗ[ZMod p] factorFiltration (tensorPowerProjector e) p := (map (fun _ : ZMod p => i)).codRestrict _ hmem
  refine ((hT.2 _ _ _ (tensorInducedRep F rA) (filtrationRep hP p) (Representation.trivial (ZMod p) G PUnit) j 0
    (smooth_tensorInduction F rA hU hA) (smooth_filtrationRep hP hsB p) ?_ ?_ (fun _ => ⟨0, Subsingleton.elim _ _⟩) ?_ ?_ ?_).2.2
    hFp (zero_T F.x T hT))
  · intro m; convert isOpen_univ; ext y; simp
  · intro y z hyz
    have := congrArg (fun w : factorFiltration (tensorPowerProjector e) p => map (fun _ : ZMod p => P0) (w : primeTensorPower p B)) hyz
    simp only [j, LinearMap.codRestrict_apply] at this
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp, ← LinearMap.comp_apply (map _),
      ← PiTensorProduct.map_comp] at this
    have h : (fun _ : ZMod p => P0 ∘ₗ i) = fun _ => LinearMap.id := by funext q; exact hP0
    rw [h, PiTensorProduct.map_id] at this
    exact this
  · intro y
    simp only [LinearMap.zero_apply, true_iff]
    refine ⟨map (fun _ : ZMod p => P0) y, Subtype.ext ?_⟩
    simp only [j, LinearMap.codRestrict_apply]
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have hy : (y : primeTensorPower p B) = tensorPowerProjector e Finset.univ y := by
      conv_lhs => rw [eq_sum_gradedProjector_apply hP (y : primeTensorPower p B)]
      rw [Finset.sum_eq_single Finset.univ]
      · intro S _ hS
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS)
        rw [Finset.card_univ, ZMod.card] at this
        exact y.2 S this
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_rhs => rw [hy]
    have hu : (fun q : ZMod p => if q ∈ Finset.univ then e else 1 - e) = fun _ => i ∘ₗ P0 := by
      funext q; simp [e]
    rw [tensorPowerProjector, hu]
  · intro y m; exact Subtype.ext (map_tensorInduction_apply F rB rA i hiu y m)
  · intro y m; rfl

end
end AbsoluteGrothendieck.UniformWeights.TensorInduction₃
