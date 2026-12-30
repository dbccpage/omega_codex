import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.VanishingClass

namespace AbsoluteGrothendieck.UniformWeights.TateGroupBound
open Classical Topology
noncomputable section

theorem exists_combination_eq_operatorPowSum {R : Type*} [Ring R] {p : ℕ} {Z Q Φ : Type*} [AddCommGroup Z] [Module R Z] [AddCommGroup Q]
    [Module R Q] [AddCommGroup Φ] [Module R Φ] (tZ : Module.End R Z) (tQ : Module.End R Q)
    (tΦ : Module.End R Φ) (hQ : tQ ^ p = 1) (I : Z →ₗ[R] Q) (P : Q →ₗ[R] Φ) (hI : Function.Injective I)
    (hex : Function.Exact I P) (hIt : ∀ z, I (tZ z) = tQ (I z)) (hPt : ∀ q, P (tQ q) = tΦ (P q))
    (TQ : tateGroupsVanish p tQ) (TΦ : tateGroupsVanish p tΦ)
    (hdep : ∀ φ φ' : Φ, ∃ a b : R, (a ≠ 0 ∨ b ≠ 0) ∧ ∃ q, P q = a • φ + b • φ')
    (z z' : Z) (hz : tZ z = z) (hz' : tZ z' = z') :
    ∃ a b : R, (a ≠ 0 ∨ b ≠ 0) ∧ ∃ z₁, a • z + b • z' = operatorPowSum p tZ z₁ := by
  have NI := map_operatorPowSum (p := p) tZ tQ I hIt
  have NP := map_operatorPowSum (p := p) tQ tΦ P hPt
  have step : ∀ z, tZ z = z → ∃ w φ, I z = operatorPowSum p tQ w ∧ P w = tΦ φ - φ := by
    intro z hz
    obtain ⟨w, hw⟩ := TQ.1 (I z) (by rw [← hIt, hz])
    obtain ⟨φ, hφ⟩ := TΦ.2 (P w) (by rw [← NP, ← hw]; exact (hex _).2 ⟨z, rfl⟩)
    exact ⟨w, φ, hw, hφ⟩
  obtain ⟨w, φ, hw, hφ⟩ := step z hz
  obtain ⟨w', φ', hw', hφ'⟩ := step z' hz'
  obtain ⟨a, b, hab, q, hq⟩ := hdep φ φ'
  have h0 : P (a • w + b • w' - (tQ q - q)) = 0 := by
    simp only [map_sub, map_add, map_smul, hPt, hq, hφ, hφ', smul_sub]; abel
  obtain ⟨z₁, hz₁⟩ := (hex _).1 h0
  refine ⟨a, b, hab, z₁, hI ?_⟩
  have e : operatorPowSum p tQ (a • w + b • w' - (tQ q - q)) = operatorPowSum p tQ (a • w + b • w') - operatorPowSum p tQ (tQ q - q) := by
    simp only [operatorPowSum, map_sub, Finset.sum_sub_distrib]
  rw [NI, hz₁, e, normOperator_map_sub_eq_zero tQ hQ, sub_zero, operatorPowSum_add, operatorPowSum_smul, operatorPowSum_smul, ← hw, ← hw', map_add, map_smul,
    map_smul]

theorem exists_independent_pair_sum_mul_eq_zero {k : Type*} [Field k] (α : Fin 3 → k) : ∃ v v' : Fin 3 → k, ∑ i, v i * α i = 0 ∧
    ∑ i, v' i * α i = 0 ∧ ∀ a b : k, (a ≠ 0 ∨ b ≠ 0) → a • v + b • v' ≠ 0 := by
  by_cases h0 : α 0 = 0
  · by_cases h1 : α 1 = 0
    · refine ⟨![1, 0, 0], ![0, 1, 0], by simp [Fin.sum_univ_three, h0], by simp [Fin.sum_univ_three, h1],
        fun a b hab e => ?_⟩
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      simp at e0 e1
      tauto
    · refine ⟨![1, 0, 0], ![0, -α 2, α 1], by simp [Fin.sum_univ_three, h0],
        by simp [Fin.sum_univ_three, mul_comm], fun a b hab e => ?_⟩
      have e0 := congrFun e 0
      have e1 := congrFun e 2
      simp [h1] at e0 e1
      tauto
  · refine ⟨![-α 1, α 0, 0], ![-α 2, 0, α 0], by simp [Fin.sum_univ_three, mul_comm],
      by simp [Fin.sum_univ_three, mul_comm], fun a b hab e => ?_⟩
    have e0 := congrFun e 1
    have e1 := congrFun e 2
    simp [h0] at e0 e1
    tauto

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {M : Type} [AddCommGroup M] [Module (ZMod p) M]
variable {U : Subgroup G} {x : G} {χ : G → ZMod p}

def isClassFixedModOrbitFuns (U : Subgroup G) (s : Representation (ZMod p) G M) (F : locConstFuns p G M) : Prop :=
  ∀ u ∈ U, ∀ y, F.1 (y * u) - F.1 y = s y (F.1 u - F.1 1)

omit [CompactSpace G] in
theorem isClassFixedModOrbitFuns_of_mem_invariants (s : Representation (ZMod p) G M) (F : locConstFuns p G M)
    (h : (Submodule.Quotient.mk F : locConstQuotient s) ∈ subgroupInvariants p U (locConstQuotientRep s)) : isClassFixedModOrbitFuns U s F := by
  intro u hu y
  have h1 := h u hu
  rw [rQ_mk₂, Submodule.Quotient.eq] at h1
  obtain ⟨m, hm⟩ := h1
  have h2 : ∀ y, F.1 (y * u) - F.1 y = s y m := hm
  have h3 := h2 1
  rw [one_mul, map_one, Module.End.one_apply] at h3
  rw [h3, h2]

omit [CompactSpace G] in
theorem crossedHom_sub_one_of_Co (s : Representation (ZMod p) G M) (F : locConstFuns p G M) (h : isClassFixedModOrbitFuns U s F) :
    isLocConstCrossedHom (restrictRepToSubgroup U s) (fun u : U => F.1 u - F.1 1) := by
  refine ⟨?_, fun y z => ?_⟩
  · have h1 : IsLocallyConstant (fun u : U => F.1 u.1) := F.2.comp_continuous continuous_subtype_val
    exact h1.comp (fun v => v - F.1 1)
  · show F.1 (y * z) - F.1 1 = F.1 y - F.1 1 + s y (F.1 z - F.1 1)
    rw [← h z z.2 y]; abel

variable {d : ℕ} {a : Fin d → U} {ρ : Fin d → MonoidAlgebra (ZMod p) U}

theorem tateGroupBound_datA (hF : foxSecondClause (p := p) a ρ) (r : Representation (ZMod p) G M) (F : locConstFuns p G (locConstQuotient r))
    (h : isClassFixedModOrbitFuns U (locConstQuotientRep r) F) : ∃ (e : Fin d → locConstFuns p G M) (m : M),
      (∀ i, (orbitFuns r).mkQ (e i) = F.1 (a i) - F.1 1) ∧
      ∀ y, (∑ i, (restrictRepToSubgroup U (locConstRep p G M)).asAlgebraHom (ρ i) (e i)).1 y = r y m := by
  have hc := crossedHom_sub_one_of_Co _ F h
  have h0 := (hF _ (restrictRepToSubgroup U (locConstQuotientRep r)) (smooth_restrict _ (smooth_locConstQuotientRep r)) (fun i => F.1 (a i) - F.1 1)).2
    ⟨_, hc.1, hc.2, fun _ => rfl⟩
  choose e he using fun i => Submodule.mkQ_surjective (orbitFuns r) (F.1 (a i) - F.1 1)
  have hal := map_asAlgebraHom_of_equivariant (restrictRepToSubgroup U (locConstRep p G M)) (restrictRepToSubgroup U (locConstQuotientRep r)) (orbitFuns r).mkQ (fun g v => rfl)
  have h1 : (orbitFuns r).mkQ (∑ i, (restrictRepToSubgroup U (locConstRep p G M)).asAlgebraHom (ρ i) (e i)) = 0 := by
    rw [map_sum]; simp only [hal, he]; exact h0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨m, hm⟩ := h1
  exact ⟨e, m, he, hm⟩

theorem tateGroupBound_datB (hc : isCharacterWithKernel₂ p U x χ) (hUo : IsOpen (U : Set G))
    (hD : (Subgroup.closure (Set.range a)).topologicalClosure = ⊤) (hF : foxSecondClause (p := p) a ρ)
    (r : Representation (ZMod p) G M) (F : locConstFuns p G (locConstQuotient r)) (h : isClassFixedModOrbitFuns U (locConstQuotientRep r) F)
    (e : Fin d → locConstFuns p G M) (he : ∀ i, (orbitFuns r).mkQ (e i) = F.1 (a i) - F.1 1)
    (h0 : ∑ i, (restrictRepToSubgroup U (locConstRep p G M)).asAlgebraHom (ρ i) (e i) = 0) :
    ∃ q ∈ subgroupInvariants p U (locConstRep p G (locConstQuotient r)), (orbitFuns (locConstQuotientRep r)).mkQ q = (orbitFuns (locConstQuotientRep r)).mkQ F := by
  obtain ⟨c, hc1, hc2, hc3⟩ := (hF _ (restrictRepToSubgroup U (locConstRep p G M)) (smooth_restrict _ smooth_locConstRep) e).1 h0
  obtain ⟨g, hg⟩ := H1_E hc hUo c ⟨hc1, hc2⟩
  have hpi : isLocConstCrossedHom (restrictRepToSubgroup U (locConstQuotientRep r)) (fun u => (orbitFuns r).mkQ (c u)) :=
    ⟨hc1.comp (orbitFuns r).mkQ, fun y z => by beta_reduce; rw [hc2, map_add]; rfl⟩
  have hu := moduleCrossedHom_ext_of_dense a hD _ _ _ (crossedHom_sub_one_of_Co _ F h) hpi (fun i => by simp only [hc3, he])
  refine ⟨F - orbitFun (locConstQuotientRep r) (smooth_locConstQuotientRep r) ((orbitFuns r).mkQ g), fun u hu' => Subtype.ext (funext fun y => ?_), ?_⟩
  · show F.1 (y * u) - locConstQuotientRep r (y * u) ((orbitFuns r).mkQ g) = F.1 y - locConstQuotientRep r y ((orbitFuns r).mkQ g)
    have e1 : F.1 u - F.1 1 = locConstQuotientRep r u ((orbitFuns r).mkQ g) - (orbitFuns r).mkQ g := by
      have := hu ⟨u, hu'⟩
      simp only [hg, map_sub] at this
      exact this
    have e2 := h u hu' y
    rw [e1, map_sub, sub_eq_iff_eq_add] at e2
    rw [e2, map_mul, Module.End.mul_apply]; abel
  · rw [map_sub, Submodule.mkQ_apply _ (orbitFun _ _ _), (Submodule.Quotient.mk_eq_zero _).2 (orbitFunction_mem_S _ _ _),
      sub_zero]

end
end AbsoluteGrothendieck.UniformWeights.TateGroupBound
