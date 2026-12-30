import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.PrincipalSeries.IwasawaDecomposition
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {H M M' X : Type} [Group H] [AddCommGroup M] [Module ℂ_[p] M] [AddCommGroup M'] [Module ℂ_[p] M']
  {f f' : H → M} {U : Subgroup H}

theorem apply_out {f : H → X} (h : U ≤ periods f) (g : H) : f (g : H ⧸ U).out = f g := by
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U g
  rw [e, h u.2]

theorem avg_eq [Fintype (H ⧸ U)] (h : U ≤ periods f) : avg p f = (U.index : ℂ_[p])⁻¹ • ∑ g : H ⧸ U, f g.out := by
  have : U.FiniteIndex := U.finiteIndex_of_finite_quotient
  have := Subgroup.finiteIndex_of_le h
  have := Fintype.ofFinite (H ⧸ periods f)
  have := Fintype.ofFinite (periods f ⧸ U.subgroupOf (periods f))
  rw [Fintype.sum_equiv (Subgroup.quotientEquivProdOfLE h) _ (fun g => f g.1.out) fun g =>
    QuotientGroup.induction_on g fun g => (apply_out h g).trans (apply_out le_rfl g).symm, Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ]
  rw [avg, finsum_eq_sum_of_fintype, ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul, ← Subgroup.relIndex_mul_index h, Nat.cast_mul,
    mul_inv_rev, show U.relIndex (periods f) = _ from Nat.card_eq_fintype_card, inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

@[simp] theorem avg_const (a : M) : avg p (fun _ : H => a) = a := by
  have := Fintype.ofFinite (H ⧸ (⊤ : Subgroup H))
  rw [avg_eq (U := ⊤) fun _ _ _ => rfl]
  simp [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]

abbrev Periodic (f : H → X) : Prop := (periods f).FiniteIndex

theorem Periodic.of_locConst [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] {f : H → X} (h : IsLocallyConstant f) :
    Periodic f := by
  have : ∀ᶠ u in 𝓝 (1 : H), ∀ g ∈ Set.univ, f (g * u) = f g := isCompact_univ.eventually_forall_of_forall_eventually fun g _ => by
    filter_upwards [(h.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1, g),
      (h.comp_continuous continuous_snd).eventually_eq ((1 : H), g)] with z a b
    exact a.trans ((congr_arg f (mul_one g)).trans b.symm)
  have := (periods f).quotient_finite_of_isOpen ((periods f).isOpen_of_mem_nhds (this.mono fun _ h g => h g trivial))
  exact Subgroup.finiteIndex_of_finite_quotient

theorem Periodic.map_avg (h : Periodic f) (l : M →ₗ[ℂ_[p]] M') : l (avg p f) = avg p fun g => l (f g) := by
  have := Fintype.ofFinite (H ⧸ periods f)
  rw [avg_eq le_rfl, avg_eq (U := periods f) (f := fun g => l (f g)) fun u hu g => congr_arg l (hu g), map_smul, map_sum]

theorem Periodic.avg_add (h : Periodic f) (h' : Periodic f') : avg p (fun g => f g + f' g) = avg p f + avg p f' := by
  have := Fintype.ofFinite (H ⧸ periods f ⊓ periods f')
  rw [avg_eq (U := periods f ⊓ periods f') fun u hu g => congr_arg₂ (· + ·) (hu.1 g) (hu.2 g), Finset.sum_add_distrib, smul_add,
    ← avg_eq inf_le_left, ← avg_eq inf_le_right]

theorem Periodic.avg_mul (h : Periodic f) (a b : H) : avg p (fun g => f (a * g * b)) = avg p f := by
  have le := (periods f).normalCore_le
  have le' : (periods f).normalCore ≤ periods fun g => f (a * g * b) := fun u hu g => by
    simpa [mul_assoc] using hu b⁻¹ (a * g * b)
  have := Fintype.ofFinite (H ⧸ (periods f).normalCore)
  rw [avg_eq le, avg_eq le']
  exact congr_arg _ (Fintype.sum_equiv ((Equiv.mulLeft (a : H ⧸ _)).trans (Equiv.mulRight (b : H ⧸ _))) _ _ fun g =>
    QuotientGroup.induction_on g fun g => (apply_out le' g).trans (apply_out le (a * g * b)).symm)

variable {K : PField p} {N : ℕ}

theorem hasBasis_cong : (𝓝 (1 : GL (Fin N) K)).HasAntitoneBasis (cong K N) := PS.basis

theorem exists_subgroup_cong [FiniteDimensional ℚ_[p] K] (c : ℕ) :
    ∃ U : OpenSubgroup (GL (Fin N) K), (U : Set (GL (Fin N) K)) = cong K N c ∧ IsCompact (cong K N c) :=
  ⟨⟨PS.CongruenceSubgroupOfDepth K N c, PS.isOpen_congruenceSubgroupOfDepth⟩, rfl, isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace (PS.CongruenceSubgroupOfDepth K N c)))⟩

instance Line.compactSpace [FiniteDimensional ℚ_[p] K] (Λ : Line K N) : CompactSpace Λ.J := PS.compactSpace Λ.isOpen (PS.le_K0 Λ.int)

end ArtinSoluble.L.Multivectors
