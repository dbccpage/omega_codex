import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonStep.Obstruction
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonStep.ChartExpansion
set_option maxSynthPendingDepth 3
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.NewtonStepAlgebra
open ArtinSoluble ArtinSoluble.L DiscreteCohomology ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy IsLocalRing Filter Topology
open ArtinAllFieldsProofs.NewtonLifting (MIn MatrixCongruent)
variable {n : ℕ} {R : Type} [CommRing R] [CA.IsCNL R] {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem exists_uniform_on {v : F.Prime} {α : Type} {f : Dec v → α} (h : ∀ t, ∀ᶠ t' in 𝓝 t, f t' = f t) :
    ∃ U : OpenNormalSubgroup (𝔾 p), ∀ a u : Dec v, (u.1 : 𝔾 p) ∈ U → f (a * u) = f a := by
  have : CompactSpace (Dec v) := isCompact_iff_compactSpace.1
    ((Place.isClosed_D v.place).preimage (continuous_subtype_val : Continuous fun g : F.G => (g : 𝔾 p))).isCompact
  have ex : ∀ t : Dec v, ∃ U : OpenNormalSubgroup (𝔾 p), ∀ u : Dec v, (u.1 : 𝔾 p) ∈ U → f (t * u) = f t := by
    intro t
    have h1 : ∀ᶠ u in 𝓝 (1 : Dec v), f (t * u) = f t := ((continuous_const_mul t).tendsto' 1 t (mul_one t)).eventually (h t)
    obtain ⟨V', hV', s'⟩ := (mem_nhds_subtype _ _ _).1 h1
    obtain ⟨V, hV, s⟩ := (mem_nhds_subtype _ _ _).1 hV'
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 hV)
    exact ⟨U, fun u hu => s' (s (interior_subset (s := V) (hU hu)))⟩
  choose U hU using ex
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover (fun t : Dec v => {g | ((t⁻¹ * g : Dec v).1 : 𝔾 p) ∈ U t})
    fun t _ => ((U t).isOpen.preimage (by fun_prop)).mem_nhds (by simp [one_mem])
  obtain ⟨V, hV⟩ : ∃ V : OpenNormalSubgroup (𝔾 p), ∀ t ∈ s, ∀ g ∈ V, g ∈ U t := by
    clear hs
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨default, by simp⟩
    | insert i r _ ih =>
      obtain ⟨V, hV⟩ := ih
      exact ⟨V ⊓ U i, fun t ht g hg => by rcases Finset.mem_insert.1 ht with rfl | ht; exacts [hg.2, hV t ht g hg.1]⟩
  refine ⟨V, fun a u hu => ?_⟩
  obtain ⟨t, ht, ha⟩ := Set.mem_iUnion₂.1 (hs.2 (Set.mem_univ a))
  have e := hU t (t⁻¹ * a * u) (MulMemClass.mul_mem ha (hV t ht _ hu))
  have e' := hU t (t⁻¹ * a) ha
  rw [mul_assoc, mul_inv_cancel_left] at e
  rw [mul_inv_cancel_left] at e'
  exact e.trans e'.symm

theorem res_cong {a : Mat n R} (h : IsResiduallyTrivial a) : MatrixCongruent (maximalIdeal R) a 1 := fun i j => (mem_maximalIdeal _).2 (h i j)

theorem exists_wild {I I₀ : Ideal R} {v : F.Prime} {x : F.G → Mat n R} {δ : F.G → R} {j : Mat n R} (hj : IsResiduallyTrivial j) {c : Dec v → Mat n R}
    (hc : IsLift c) (fr : ∀ g : Dec v, MatrixCongruent I (x g * j) (j * c g)) (dc : ∀ g : Dec v, (c g).det - δ g ∈ I₀) :
    ∃ c' : F.G → Mat n R, (∀ a b : F.G, ↑a ∈ v.place.D → ↑b ∈ v.place.D → c' (a * b) = c' a * c' b) ∧
      (∀ k : ℕ, SmoothOn v.place.D fun g => rd (maximalIdeal R ^ k) (c' g)) ∧ (∀ g : F.G, ↑g ∈ v.place.D → (c' g).det - δ g ∈ I₀) ∧
      (∀ g : F.G, ↑g ∈ v.place.D → MatrixCongruent I (x g) (c' g)) ∧ ∀ g : Dec v, c' g * j = j * c g := by
  classical
  have hu := isUnit_det (res_cong hj)
  let c' : F.G → Mat n R := fun g => if h : g ∈ Dec v then j * c ⟨g, h⟩ * j⁻¹ else 1
  have val : ∀ (g : F.G) (h : g ∈ Dec v), c' g = j * c ⟨g, h⟩ * j⁻¹ := fun g h => dif_pos h
  refine ⟨c', fun a b ha hb => ?_, fun k => ?_, fun g hg => ?_, fun g hg => ?_, fun g => ?_⟩
  · have e := hc.mul ⟨a, ha⟩ ⟨b, hb⟩
    rw [val a ha, val b hb, val (a * b) ((Dec v).mul_mem ha hb), show c ⟨a * b, (Dec v).mul_mem ha hb⟩ = _ from e]
    simp only [mul_assoc]; rw [← mul_assoc j⁻¹ j, Matrix.nonsing_inv_mul _ hu, one_mul]
  · obtain ⟨U, hU⟩ := exists_uniform_on (f := fun g => rd (maximalIdeal R ^ k) (c g))
      fun t => ((isCont_iff_isEntrywiseAdicContinuous.1 hc.cont) k t).mono fun t' h => reduce_eq_iff_matrixCongruent.2 h
    refine ⟨U, fun a u ha hu' hV => ?_⟩
    show rd _ (c' (a * u)) = rd _ (c' a)
    rw [val a ha, val _ ((Dec v).mul_mem ha hu'), map_mul, map_mul, map_mul, map_mul]
    exact congrArg (fun z => _ * z * _) (hU ⟨a, ha⟩ ⟨u, hu'⟩ hV)
  · rw [val g hg, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Matrix.mul_nonsing_inv _ hu, Matrix.det_one, one_mul]
    exact dc ⟨g, hg⟩
  · refine reduce_eq_iff_matrixCongruent.1 ?_
    rw [val g hg, map_mul, ← reduce_eq_iff_matrixCongruent.2 (fr ⟨g, hg⟩), ← map_mul, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  · rw [val _ g.2, Matrix.nonsing_inv_mul_cancel_right _ _ hu]

end ArtinAllFieldsProofs.NewtonStepAlgebra
