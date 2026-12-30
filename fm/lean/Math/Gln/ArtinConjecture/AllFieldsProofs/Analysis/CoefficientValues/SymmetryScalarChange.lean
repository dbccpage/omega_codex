import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.BoundaryVector
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UnitMeasures
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A}

theorem mem_nearSet_iff_padicComplex {χ : Chars G C} {δ : Chars G ℂ_[p]} (e : ∀ g, ((χ g : Cˣ) : C) = algebraMap ℂ_[p] C (δ g)) (c : ℕ) :
    χ ∈ Edge.nearSet C E c ↔ δ ∈ Edge.nearSet ℂ_[p] E c := by
  have n (z : ℂ_[p]) : ‖algebraMap ℂ_[p] C z‖ = ‖z‖ := norm_algebraMap' C z
  have t : ‖E.t χ‖ = ‖E.t δ‖ := by simp only [Edge.t, e, ← map_one (algebraMap ℂ_[p] C), ← map_sub, n]
  have d (g : G) : ‖((χ g : Cˣ) : C) - 1‖ = ‖((δ g : ℂ_[p]ˣ) : ℂ_[p]) - 1‖ := by rw [e, ← map_one (algebraMap ℂ_[p] C), ← map_sub, n]
  simp only [Edge.nearSet, Set.mem_ofPred_eq, t, d]

theorem far_character_padicComplex (hS : S.IsUniv) {s : Bool} {b : ℤ} {Q : Vec.Pt K × Chars G ℂ_[p] → Prop} (hQ : ∀ᶠ z in farOn ℂ_[p] 𝔈 S s b, Q z) :
    ∀ᶠ y in farOn C 𝔈 S s b, ∃ δ : Chars G ℂ_[p], (∀ g, ((y.2 g : Cˣ) : C) = algebraMap ℂ_[p] C (δ g)) ∧ Q (y.1, δ) := by
  have inj : Function.Injective (algebraMap ℂ_[p] C) := (algebraMap ℂ_[p] C).injective
  unfold farOn Vec.Site.far at hQ ⊢
  rw [Filter.Eventually, mem_inf_principal, mem_inf_principal, mem_prod_iff] at hQ
  obtain ⟨U, hU, V, hV, sub⟩ := hQ
  obtain ⟨I, hI, W, hW, rfl⟩ := Filter.mem_iInf.1 hV
  have hW' : (⋂ i : I, Edge.nearSet C E i) ∈ Edge.near C E :=
    haveI := hI.to_subtype; Filter.iInter_mem.2 fun i => Filter.mem_iInf_of_mem (i : ℕ) (Filter.mem_principal_self _)
  rw [Filter.Eventually, mem_inf_principal, mem_inf_principal]
  filter_upwards [prod_mem_prod hU hW'] with y ⟨y1, y2⟩ P1 L1
  have ex (g : G) : ∃ z : ℂ_[p]ˣ, ((y.2 g : Cˣ) : C) = algebraMap ℂ_[p] C z := by
    obtain ⟨u, hu, rfl⟩ := hS.surj g
    refine ⟨y.1.χ u, P1 u ?_⟩
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : K)) (y := (u : K) - 1) (by simpa using hu.ne')
    rw [add_sub_cancel, norm_one] at this
    exact this.trans (max_eq_left hu.le)
  choose δ' hδ using ex
  have one : δ' 1 = 1 := Units.ext (inj (by rw [← hδ]; simp))
  have mul (g g' : G) : δ' (g * g') = δ' g * δ' g' := Units.ext (inj (by rw [Units.val_mul, map_mul, ← hδ, ← hδ, ← hδ, map_mul, Units.val_mul]))
  have cont : Continuous δ' := by
    refine Units.isEmbedding_val₀.continuous_iff.2 ((algebraMap_isometry ℂ_[p] C).isEmbedding.continuous_iff.2 ?_)
    have : (algebraMap ℂ_[p] C ∘ Units.val ∘ δ') = Units.val ∘ y.2 := funext fun g => (hδ g).symm
    rw [this]
    exact Units.continuous_val.comp y.2.continuous
  let δ : Chars G ℂ_[p] := ⟨⟨⟨δ', one⟩, mul⟩, cont⟩
  refine ⟨δ, hδ, ?_⟩
  refine sub ⟨y1, ?_⟩ (fun u hu => ?_) L1
  · rw [Set.mem_iInter] at y2 ⊢
    exact fun i => hW i ((mem_nearSet_iff_padicComplex (E := E) (fun g => hδ g) i).1 (y2 i))
  · rw [Algebra.algebraMap_self, RingHom.id_apply]
    apply inj
    rw [← P1 u hu]
    exact (hδ _).symm

theorem ev_eq_ev_padicComplex {χ : Chars G C} {δ : Chars G ℂ_[p]} (e : ∀ g, ((χ g : Cˣ) : C) = algebraMap ℂ_[p] C (δ g)) (z : Iwasawa Λ G) :
    ev ι z χ = ev ι z δ := by
  unfold ev
  congr 1
  funext U
  refine Finsupp.sum_congr fun g _ => ?_
  rw [e, algebraMap_smul]

theorem val_eq_val_padicComplex {χ : Chars G C} {δ : Chars G ℂ_[p]} (e : ∀ g, ((χ g : Cˣ) : C) = algebraMap ℂ_[p] C (δ g)) (l : E.𝔸 Λ) :
    E.val ι l χ = E.val ι l δ := by
  have t : E.t χ = algebraMap ℂ_[p] C (E.t δ) := by simp [Edge.t, e]
  unfold Edge.val Bdry.val
  simp only [ev_eq_ev_padicComplex (ι := ι) e, t]
  split_ifs with h
  · congr 1; funext k
    rw [← map_pow, ← map_inv₀, algebraMap_smul]
  · rfl

end ArtinAllFieldsProofs.AnalyticCoefficientValues
