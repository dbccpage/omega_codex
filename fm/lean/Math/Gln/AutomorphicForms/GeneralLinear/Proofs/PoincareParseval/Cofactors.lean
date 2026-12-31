import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_cof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open scoped Pointwise

theorem cut {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] (N : Subgroup G) (hN : IsClosed (N : Set G)) :
    ∃ χ : ℕ → G → ℝ, (∀ i, Continuous (χ i) ∧ (∀ y ∈ N, ∀ g, χ i (y * g) = χ i g) ∧ (∀ g, 0 ≤ χ i g ∧ χ i g ≤ 1) ∧ ∃ Ω, IsCompact Ω ∧ ∀ g, χ i g ≠ 0 → ∃ y ∈ N, y * g ∈ Ω) ∧
      ∀ Ω, IsCompact Ω → ∀ᶠ i in atTop, ∀ g ∈ Ω, χ i g = 1 := by
  haveI : T2Space (G ⧸ N) := by
    rw [t2Space_iff_of_isOpenQuotientMap (QuotientGroup.isOpenQuotientMap_mk (N := N))]
    have : {q : G × G | (q.1 : G ⧸ N) = q.2} = (fun q : G × G => q.1⁻¹ * q.2) ⁻¹' N := by
      ext q; simp [QuotientGroup.eq]
    rw [this]
    exact hN.preimage (by fun_prop)
  let K := CompactExhaustion.choice G
  let π : G → G ⧸ N := fun g => (g⁻¹ : G)
  have hπ : Continuous π := QuotientGroup.continuous_mk.comp continuous_inv
  have ho : IsOpenMap π := QuotientGroup.isOpenMap_coe.comp (Homeomorph.inv G).isOpenMap
  choose ρ h1 _ h3 h4 using fun i => exists_continuous_one_zero_of_isCompact ((K.isCompact i).image hπ) isClosed_empty (Set.disjoint_empty _)
  refine ⟨fun i g => ρ i (π g), fun i => ⟨(ρ i).continuous.comp hπ, fun y hy g => ?_, fun g => h4 i _, ?_⟩, fun Ω hΩ => ?_⟩
  · have : π (y * g) = π g := QuotientGroup.eq.2 (by simpa using hy)
    simp only [this]
  · obtain ⟨j, hj⟩ := (h3 i).isCompact.elim_directed_cover (fun j => π '' interior (K j)) (fun j => ho _ isOpen_interior)
      (fun x _ => by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨j, hj⟩ := K.exists_mem g⁻¹
        exact Set.mem_iUnion.2 ⟨j + 1, g⁻¹, K.subset_interior_succ _ hj, by simp [π]⟩)
      (Monotone.directed_le fun a b hab => Set.image_mono (interior_mono (K.subset hab)))
    refine ⟨K j, K.isCompact j, fun g hg => ?_⟩
    obtain ⟨x, hx, e⟩ := hj (subset_tsupport _ hg)
    exact ⟨x * g⁻¹, by simpa using QuotientGroup.eq.1 e, by simpa using interior_subset hx⟩
  · obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact hΩ
    filter_upwards [eventually_ge_atTop j] with i hi g hg
    exact h1 i ⟨g, K.subset hi (hj hg), rfl⟩

theorem main : ReductionTheory.St_mat → PoincareParseval.St_cof := by
  intro hM R _ _ _ _ _ _ n
  have M := hM R n
  haveI : LocallyCompactSpace (Matrix (Fin n) (Fin n) R) := inferInstanceAs (LocallyCompactSpace (_ → _ → _))
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) R) := inferInstanceAs (SecondCountableTopology (_ → _ → _))
  haveI : SecondCountableTopology (GL (Fin n) R) := sc_units _
  let N : Subgroup (GL (Fin n) R) :=
    { carrier := {y | Uni y}
      one_mem' := (M.z0 _).1.2 (M.qs 0).1
      mul_mem' := fun h h' => (M.z0 _).1.2 ((M.qs 0).2.1 _ _ ((M.z0 _).1.1 h) ((M.z0 _).1.1 h'))
      inv_mem' := fun h => (M.z0 _).1.2 ((M.qs 0).2.2 _ ((M.z0 _).1.1 h)) }
  have hN : IsClosed (N : Set (GL (Fin n) R)) := by
    show IsClosed {y : GL (Fin n) R | ∀ a b : Fin n, b ≤ a → y.val a b = if a = b then 1 else 0}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_eq (Units.continuous_val.matrix_elem a b) continuous_const
  refine ⟨inferInstance, inferInstance, fun Ω hΩ => ?_, ?_⟩
  · have : UnipotentSaturation₂ Ω = (N : Set (GL (Fin n) R)) * Ω := by
      ext g
      refine ⟨fun ⟨y, hy, h⟩ => ⟨y⁻¹, N.inv_mem hy, y * g, h, by simp⟩, ?_⟩
      rintro ⟨y, hy, o, ho, rfl⟩
      exact ⟨y⁻¹, N.inv_mem hy, by simpa using ho⟩
    rw [this]
    exact hN.mul_right_of_isCompact hΩ
  · obtain ⟨χ, h1, h2⟩ := cut N hN
    refine ⟨χ, fun i => ⟨(h1 i).1, fun y g hy => (h1 i).2.1 y hy g, (h1 i).2.2.1, ?_⟩, h2⟩
    obtain ⟨Ω, hΩ, h⟩ := (h1 i).2.2.2
    exact ⟨Ω, hΩ, fun g hg => h g fun e => hg (by simp [e])⟩

end GeneralLinearForms.Proofs₂.PoincareParseval_cof
