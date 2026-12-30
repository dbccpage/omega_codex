import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.CompactInduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Pointwise Topology
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx.Ind

variable {G R : Type} [Group G] [TopologicalSpace G] [CommRing R] {Hs : Subgroup G} {χ : Hs →* Rˣ} {V : Subgroup G}

theorem setOf_inv_mul_mem_nhds [IsTopologicalGroup G] (hV : IsOpen (V : Set G)) (x : G) : {y | x⁻¹ * y ∈ V} ∈ 𝓝 x :=
  (hV.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp [V.one_mem])

theorem exists_inv_mul_mem_of_mem_topologicalClosure [IsTopologicalGroup G] (hV : IsOpen (V : Set G)) {x : G} (hx : x ∈ Hs.topologicalClosure) :
    ∃ h : Hs, x⁻¹ * h ∈ V := by
  obtain ⟨h, m, k⟩ := mem_closure_iff_nhds.1 hx _ (setOf_inv_mul_mem_nhds hV x)
  exact ⟨⟨h, k⟩, m⟩

omit [TopologicalSpace G] in
theorem character_eq_of_inv_mul_mem (triv : ∀ h : Hs, (h : G) ∈ V → χ h = 1) {x : G} {h k : Hs} (a : x⁻¹ * h ∈ V) (b : x⁻¹ * k ∈ V) : χ h = χ k := by
  have : ((h⁻¹ * k : Hs) : G) ∈ V := by
    have := V.mul_mem (V.inv_mem a) b
    simpa [mul_assoc] using this
  have := triv _ this
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact this

variable [IsTopologicalGroup G] (hV : IsOpen (V : Set G)) (triv : ∀ h : Hs, (h : G) ∈ V → χ h = 1)
include hV triv

omit triv in
theorem exists_inv_mul_mem_and_mul_inv_mul_mem {x y : G} (hx : x ∈ Hs.topologicalClosure) {k : Hs} (hk : y⁻¹ * k ∈ V) :
    ∃ h : Hs, x⁻¹ * h ∈ V ∧ (x * y)⁻¹ * (h * k) ∈ V := by
  have o : {z | x⁻¹ * z ∈ V ∧ y⁻¹ * (x⁻¹ * z) * y ∈ V} ∈ 𝓝 x := by
    refine Filter.inter_mem (setOf_inv_mul_mem_nhds hV x) ((hV.preimage (by fun_prop)).mem_nhds ?_)
    simp [V.one_mem]
  obtain ⟨h, ⟨m, m'⟩, k'⟩ := mem_closure_iff_nhds.1 hx _ o
  refine ⟨⟨h, k'⟩, m, ?_⟩
  have := V.mul_mem m' hk
  simpa [mul_assoc] using this

variable (χ) in
def closureCharacter : Hs.topologicalClosure →* Rˣ where
  toFun x := χ (exists_inv_mul_mem_of_mem_topologicalClosure hV x.2).choose
  map_one' := by
    have := character_eq_of_inv_mul_mem triv (x := 1) (exists_inv_mul_mem_of_mem_topologicalClosure hV (Subgroup.one_mem _)).choose_spec (k := 1) (by simp [V.one_mem])
    simpa using this
  map_mul' x y := by
    obtain ⟨h, a, b⟩ := exists_inv_mul_mem_and_mul_inv_mul_mem hV x.2 (exists_inv_mul_mem_of_mem_topologicalClosure hV y.2).choose_spec
    rw [character_eq_of_inv_mul_mem triv (exists_inv_mul_mem_of_mem_topologicalClosure hV x.2).choose_spec a, ← map_mul]
    exact character_eq_of_inv_mul_mem triv (exists_inv_mul_mem_of_mem_topologicalClosure hV (x * y).2).choose_spec b

theorem closureCharacter_eq {x : Hs.topologicalClosure} {h : Hs} (m : (x : G)⁻¹ * h ∈ V) : closureCharacter χ hV triv x = χ h :=
  character_eq_of_inv_mul_mem triv (exists_inv_mul_mem_of_mem_topologicalClosure hV x.2).choose_spec m

theorem closureCharacter_of (h : Hs) : closureCharacter χ hV triv ⟨h, Hs.le_topologicalClosure h.2⟩ = χ h := closureCharacter_eq hV triv (by simp [V.one_mem])

theorem closureCharacter_lc : IsLocallyConstant (closureCharacter χ hV triv) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have o : ((↑) : Hs.topologicalClosure → G) ⁻¹' {y | (x : G)⁻¹ * y ∈ V} ∈ 𝓝 x :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (setOf_inv_mul_mem_nhds hV _)
  filter_upwards [o] with y hy
  obtain ⟨h, m⟩ := exists_inv_mul_mem_of_mem_topologicalClosure hV x.2
  rw [closureCharacter_eq hV triv m, closureCharacter_eq hV triv (x := y) (h := h) (by simpa [mul_assoc] using V.mul_mem (V.inv_mem hy) m)]

theorem isInd_iff_isInd_closure (cV : IsCompact (V : Set G)) {W : Type} [AddCommGroup W] [Module R W] (f : G → W) :
    IsInd χ f ↔ IsInd (closureCharacter χ hV triv) f := by
  constructor
  · intro i
    obtain ⟨C, c, s⟩ := i.cpt
    refine ⟨fun a x => ?_, i.lc, C, c, fun a n => let ⟨h, m⟩ := s a n; ⟨⟨h, Hs.le_topologicalClosure h.2⟩, m⟩⟩
    have e := (IsLocallyConstant.iff_eventually_eq _).1 (i.lc.comp_continuous (continuous_const_mul a)) x
    obtain ⟨h, ⟨m, m'⟩, k⟩ := mem_closure_iff_nhds.1 x.2 _ (Filter.inter_mem e (setOf_inv_mul_mem_nhds hV x))
    rw [closureCharacter_eq hV triv (h := ⟨h, k⟩) m']
    exact (congrArg f rfl).trans ((Eq.symm m).trans (i.eqv a ⟨h, k⟩))
  · intro i
    obtain ⟨C, c, s⟩ := i.cpt
    refine ⟨fun a h => ?_, i.lc, C * V, c.mul cV, fun a n => ?_⟩
    · rw [← closureCharacter_of hV triv h]
      exact i.eqv a ⟨h, Hs.le_topologicalClosure h.2⟩
    · obtain ⟨x, m⟩ := s a n
      obtain ⟨h, k⟩ := exists_inv_mul_mem_of_mem_topologicalClosure hV x.2
      exact ⟨h, by simpa [mul_assoc] using Set.mul_mem_mul m k⟩

end ArtinAllFieldsProofs.FineGroupModule
