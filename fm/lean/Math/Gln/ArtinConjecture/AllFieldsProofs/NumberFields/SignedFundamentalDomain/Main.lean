import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.SignedFundamentalDomain
import Gln.ArtinConjecture.AllFieldsProofs.NumberFields.SignedFundamentalDomain.SignedCount
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField NumberField.InfinitePlace MeasureTheory Filter
open scoped Classical Matrix

namespace ArtinAllFieldsLemmas.SignedFundamentalDomain
open ArtinAllFieldsProofs.Z.X

theorem indep_log {K : Type} [Field K] [NumberField K] {n : ℕ} (v : Fin n → (𝓞 K)ˣ)
    (h : ∀ z : Fin n → ℤ, ∏ i, v i ^ z i = 1 → z = 0) :
    LinearIndependent ℝ fun i => Units.logEmbedding K (Additive.ofMul (v i)) := by
  have hz : LinearIndependent ℤ fun i => Units.logEmbedding K (Additive.ofMul (v i)) := by
    refine Fintype.linearIndependent_iff.2 fun z hz => congrFun ?_
    have h0 : Units.logEmbedding K (Additive.ofMul (∏ i, v i ^ z i)) = 0 := by
      rw [ofMul_prod, map_sum]; simpa [ofMul_zpow, map_zsmul] using hz
    rw [Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff] at h0
    obtain ⟨m, hm, hm'⟩ := isOfFinOrder_iff_pow_eq_one.1 ((CommGroup.mem_torsion _).1 h0)
    have := h (fun i => z i * (m : ℤ)) (by
      rw [← hm', ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => by rw [zpow_mul, zpow_natCast])
    funext i
    have := congrFun this i
    simpa [hm.ne'] using this
  have hd : DiscreteTopology
      (Submodule.span ℤ (Set.range fun i => Units.logEmbedding K (Additive.ofMul (v i)))) := by
    rw [← SetLike.isDiscrete_iff_discreteTopology]
    refine (inferInstance : DiscreteTopology (Units.unitLattice K)).isDiscrete.mono ?_
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Additive.ofMul (v i), Submodule.mem_top, rfl⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Real.finrank_eq_int_finrank_of_discrete hd]
  exact linearIndependent_iff_card_eq_finrank_span.1 hz

theorem prod_if {G : Type} [CommGroup G] {n : ℕ} (u : Fin n → G) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    (stdList u π).getD k 1 = ∏ i, u i ^ vz π k i := by
  simp only [stdList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k.isLt, Option.map_some,
    Option.getD_some]
  rw [← Equiv.prod_comp π (fun i => u i ^ vz π k i)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [vz, Equiv.symm_apply_apply]
  split_ifs <;> simp

theorem norm_prod_units {K : Type} [Field K] {n : ℕ} (σ : K →+* ℂ) (u : Fin n → Kˣ) (z : Fin n → ℤ) :
    ‖σ ((∏ i, u i ^ z i : Kˣ) : K)‖ ^ 2 = Real.exp (∑ i, (z i : ℝ) * Real.log (‖σ (u i : K)‖ ^ 2)) := by
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, norm_prod, norm_zpow,
    ← Finset.prod_pow, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : 0 < ‖σ (u i : K)‖ ^ 2 := by
    have : σ (u i : K) ≠ 0 := by simp
    positivity
  rw [mul_comm (z i : ℝ), ← Real.rpow_def_of_pos this, Real.rpow_intCast, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul, mul_comm]

theorem to_domain {K : Type} [Field K] [NumberField K] (Φ : Finset (K →+* ℂ)) {n : ℕ} (u : Fin n → Kˣ)
    (hc : Fintype.card (GaussianIndexRankOne Φ) = n + 1)
    (hfree : Function.Injective fun v : Fin n → ℤ => ∏ i, u i ^ v i)
    (hL : LinearIndependent ℝ fun (i : Fin n) (j : GaussianIndexRankOne Φ) => Real.log (‖(j.1.1 : K →+* ℂ) (u i : K)‖ ^ 2))
    (hL0 : ∀ i, ∑ j : GaussianIndexRankOne Φ, Real.log (‖(j.1.1 : K →+* ℂ) (u i : K)‖ ^ 2) = 0) :
    ∃ ε : ℤˣ, IsSignedDomain Φ u ε := by
  let e : GaussianIndexRankOne Φ ≃ Fin (n + 1) := (Fintype.equivFin (GaussianIndexRankOne Φ)).trans (finCongr hc)
  let L : Fin n → Vx n := fun i k => Real.log (‖((e.symm k).1.1 : K →+* ℂ) (u i : K)‖ ^ 2)
  have h1 : LinearIndependent ℝ L :=
    hL.map' (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap (LinearEquiv.ker _)
  have h2 : ∀ i, ∑ k, L i k = 0 := fun i => by
    rw [← hL0 i]; exact e.symm.sum_comp fun j : GaussianIndexRankOne Φ => Real.log (‖(j.1.1 : K →+* ℂ) (u i : K)‖ ^ 2)
  obtain ⟨ε, hε⟩ := signed h1 h2
  refine ⟨ε, ?_⟩
  let f : Multiplicative (Fin n → ℤ) →* Kˣ :=
    { toFun := fun z => ∏ i, u i ^ Multiplicative.toAdd z i
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add, Finset.prod_mul_distrib] }
  have hr : f.range = Subgroup.closure (Set.range u) := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      show ∏ i, u i ^ Multiplicative.toAdd z i ∈ Subgroup.closure (Set.range u)
      exact Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Multiplicative.ofAdd (Pi.single i 1), ?_⟩
      show ∏ j, u j ^ (Pi.single i 1 : Fin n → ℤ) j = u i
      rw [Finset.prod_eq_single i] <;> simp +contextual
  let g : (Fin n → ℤ) ≃ Subgroup.closure (Set.range u) :=
    Equiv.ofBijective (fun z => (⟨f (Multiplicative.ofAdd z), SetLike.le_def.1 hr.le (show f (Multiplicative.ofAdd z) ∈ f.range from ⟨_, rfl⟩)⟩ : Subgroup.closure (Set.range u)))
      ⟨fun a b h => hfree (congrArg Subtype.val h), fun γ => by
        have := γ.2
        obtain ⟨z, hz⟩ := SetLike.le_def.1 hr.ge this
        exact ⟨Multiplicative.toAdd z, Subtype.ext hz⟩⟩
  have hq := (volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => ℝ) e).quasiMeasurePreserving.ae hε
  filter_upwards [hq] with h hh hpos
  have he : ∀ k, MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) e h k = h (e.symm k) := fun k => by
    conv_lhs => rw [← e.apply_symm_apply k]
    exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _
  rw [← hh (fun k => he k ▸ hpos _)]
  set x := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) e h
  rw [← finsum_comp_equiv g, N, ← finsum_comp_equiv (Equiv.neg (Fin n → ℤ)) (f := fun z =>
    ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) * cc x (ConeVertexMatrix L 1 z π))]
  refine finsum_congr fun z => Finset.sum_congr rfl fun π _ => ?_
  have ha : ∀ k (w : Fin n → ℤ), ‖((e.symm k).1.1 : K →+* ℂ) ((∏ i, u i ^ w i : Kˣ) : K)‖ ^ 2 = ex L 1 w k := by
    intro k w
    rw [norm_prod_units]
    simp [ex, pt, ptR, L]
  have hV : coneVertexMatrix₂ Φ u π = (ConeVertexMatrix L 1 0 π).submatrix e e := by
    ext i j
    have hk : ((Fintype.equivFin (GaussianIndexRankOne Φ) i : ℕ)) = (e i : ℕ) := by simp [e]
    simp only [coneVertexMatrix₂, Matrix.of_apply, Matrix.submatrix_apply, ConeVertexMatrix, zero_add, hk, prod_if, ← ha, Equiv.symm_apply_apply]
  let M : Mx n := Matrix.diagonal (ex L 1 (-z))
  have hM : ConeVertexMatrix L 1 (Equiv.neg _ z) π = ConeVertexMatrix L 1 0 π * M := by
    ext i k
    simp [M, ConeVertexMatrix, Matrix.mul_diagonal, ex, pt_add, ← Real.exp_add, add_comm]
  have hMd : 0 < M.det := by
    rw [Matrix.det_diagonal]; exact Finset.prod_pos fun _ _ => Real.exp_pos _
  have hx : x = (fun k => ex L 1 z k * x k) ᵥ* M := by
    funext k
    simp only [M, Matrix.vecMul_diagonal, ex, one_mul, mul_assoc]
    rw [mul_comm (x k), ← mul_assoc, ← Real.exp_add, ← Pi.add_apply, ← pt_add]
    simp [pt, ptR]
  show _ = (Equiv.Perm.sign π : ℤ) * cc x (ConeVertexMatrix L 1 (Equiv.neg _ z) π)
  rw [hM]
  conv_rhs => rw [hx, cc_mul hMd.ne']
  rw [sign_pos hMd, SignType.coe_one, one_mul, cc, ← mul_assoc, hV, Matrix.det_submatrix_equiv_self]
  congr 1
  refine if_congr ?_ rfl rfl
  have hg : ∀ j : GaussianIndexRankOne Φ, ‖(j.1.1 : K →+* ℂ) ((g z : Kˣ) : K)‖ ^ 2 = ex L 1 z (e j) := by
    intro j
    rw [← ha, Equiv.symm_apply_apply]
    rfl
  simp only [hg, InCone]
  constructor
  · rintro ⟨t, ht, eq⟩
    refine ⟨t ∘ e.symm, fun k => ht _, funext fun k => ?_⟩
    have := congrFun eq (e.symm k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
    simp only [x, he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [this, ← e.symm.sum_comp]
    simp
  · rintro ⟨t, ht, eq⟩
    refine ⟨t ∘ e, fun k => ht _, funext fun j => ?_⟩
    have := congrFun eq (e j)
    simp only [x, he, Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.submatrix_apply, Function.comp_apply]
    rw [this, ← e.sum_comp]

end ArtinAllFieldsLemmas.SignedFundamentalDomain

namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z ArtinAllFieldsLemmas.SignedFundamentalDomain

theorem headSignedDomain_holds : ArtinAllFieldsProofs.Z.X.HeadSignedDomain := by
  intro p _ ι E _ _ ιE std K _ _ _ n u htop hunit hfree
  have : IsTotallyComplex E := std.imag
  have : IsTotallyComplex K := isTotallyComplex_of_algebra E K
  choose v hv using hunit
  have hmk : ComplexEmbedding.conjugate ιE ≠ ιE := fun h =>
    IsTotallyComplex.complexEmbedding_not_isReal ιE (ComplexEmbedding.isReal_iff.2 h)
  have two : ∀ τ : E →+* ℂ, τ = ιE ∨ τ = ComplexEmbedding.conjugate ιE := by
    intro τ
    have hcard : (Finset.univ : Finset (E →+* ℂ)).card = 2 := by
      rw [Finset.card_univ, Embeddings.card, std.quad]
    have : ({ιE, ComplexEmbedding.conjugate ιE} : Finset (E →+* ℂ)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair hmk.symm, ← hcard, Finset.card_univ])
    have hτ := Finset.mem_univ τ
    rw [← this] at hτ
    simpa using hτ
  let F : GaussianIndexRankOne (Φ E ιE K) → InfinitePlace K := fun j => InfinitePlace.mk j.1.1
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨⟨σ, hσ⟩, a, b⟩ ⟨⟨τ, hτ⟩, a', b'⟩ h
      simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and] at hσ hτ
      rcases InfinitePlace.mk_eq_iff.1 h with h | h
      · subst h; simp [Subsingleton.elim a a', Subsingleton.elim b b']
      · exfalso; apply hmk
        ext x
        have e1 := RingHom.congr_fun hσ x
        have e2 := RingHom.congr_fun hτ x
        have e3 := RingHom.congr_fun h (algebraMap E K x)
        simp [ComplexEmbedding.conjugate_coe_eq] at e1 e2 e3 ⊢
        rw [← e1, e3, e2, e1]
    · intro w
      rcases two (w.embedding.comp (algebraMap E K)) with h | h
      · exact ⟨⟨⟨w.embedding, by simp [Φ, h]⟩, 0, 0⟩, InfinitePlace.mk_embedding w⟩
      · refine ⟨⟨⟨ComplexEmbedding.conjugate w.embedding, ?_⟩, 0, 0⟩, ?_⟩
        · simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and]
          ext x
          have := RingHom.congr_fun h x
          simp [ComplexEmbedding.conjugate_coe_eq] at this ⊢
          simp [this]
        · simp [F, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
  let eF := Equiv.ofBijective F bij
  have hc : Fintype.card (GaussianIndexRankOne (Φ E ιE K)) = n + 1 := by
    rw [Fintype.card_congr eF, htop, ArtinSoluble.L.Op.top, card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero, IsTotallyComplex.finrank K]
    omega
  have hlog : ∀ (i : Fin n) (j : GaussianIndexRankOne (Φ E ιE K)),
      Real.log (‖(j.1.1 : K →+* ℂ) (u i : K)‖ ^ 2) = (F j).mult * Real.log (F j ((v i : 𝓞 K) : K)) := by
    intro i j
    rw [IsTotallyComplex.mult_eq, Real.log_pow, hv i]
    simp [F, InfinitePlace.apply]
  refine to_domain (Φ E ιE K) u hc hfree ?_ fun i => ?_
  · have hl := indep_log v (fun z hz => hfree (by
      show ∏ i, u i ^ z i = ∏ i, u i ^ (0 : Fin n → ℤ) i
      have e : ∀ i, Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) (v i) = u i := fun i => Units.ext (hv i)
      simp only [← e, ← map_zpow, ← map_prod, hz]
      simp))
    refine Fintype.linearIndependent_iff.2 fun c hcz => Fintype.linearIndependent_iff.1 hl c ?_
    funext w
    obtain ⟨j, hj⟩ := bij.2 w.1
    have := congrFun hcz j
    simp only [Finset.sum_apply, Pi.smul_apply, hlog, hj] at this
    simpa [Finset.sum_apply, Units.dirichletUnitTheorem.logEmbedding_component] using this
  · simp only [hlog]
    refine (eF.sum_comp (fun w : InfinitePlace K => (w.mult : ℝ) * Real.log (w ((v i : 𝓞 K) : K)))).trans ?_
    exact Units.sum_mult_mul_log (v i)

end ArtinAllFieldsProofs.Z.X
