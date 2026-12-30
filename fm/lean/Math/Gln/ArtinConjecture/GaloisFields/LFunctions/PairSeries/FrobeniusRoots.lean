import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.FinitePlace
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l1d
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SmallParameterLocalFactorBounds
variable {x : LocalCorrespondence.LF} {m n l : ℕ}

abbrev fr (V : WD x n) (Φ : x.W) : V.inertiaInvariantsKerMonodromy →ₗ[ℂ] V.inertiaInvariantsKerMonodromy := (V.ρ Φ).mulVecLin.restrict (mulVec_mem_invN V Φ)

def rt (V : WD x n) (Φ : x.W) : Multiset ℂ := (fr V Φ).charpoly.roots

theorem eig_basis (V : WD x n) (Φ : x.W) : ∃ (d : ℕ) (b : Module.Basis (Fin d) ℂ V.inertiaInvariantsKerMonodromy) (ν : Fin d → ℂ),
    (∀ i, fr V Φ (b i) = ν i • b i) ∧ rt V Φ = Finset.univ.val.map ν ∧ d ≤ n ∧
    ∀ s, V.WeilDeligneLFactorInv Φ s = ∏ i, (1 - (x.q : ℂ) ^ (-s) * ν i) := by
  let T : Module.End ℂ V.inertiaInvariantsKerMonodromy := fr V Φ
  let S : Set V.inertiaInvariantsKerMonodromy := {a | ∃ c : ℂ, T a = c • a}
  have hT : T.IsSemisimple := (V.ss Φ).restrict _
  have hS : Submodule.span ℂ S = ⊤ := by
    have hev := Module.End.iSup_maxGenEigenspace_eq_top T
    simp only [hT.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hev
    rw [eq_top_iff, ← hev]
    exact iSup_le fun c a ha => Submodule.subset_span ⟨c, Module.End.mem_eigenspace_iff.1 ha⟩
  obtain ⟨t, htS, htsp, htli⟩ := exists_linearIndependent ℂ S
  let b₀ : Module.Basis t ℂ V.inertiaInvariantsKerMonodromy := Module.Basis.mk htli (by simp [htsp, hS])
  have : Fintype t := FiniteDimensional.fintypeBasisIndex b₀
  let b := b₀.reindex (Fintype.equivFin t)
  have hb : ∀ i, ∃ c : ℂ, T (b i) = c • b i := fun i => by
    obtain ⟨c, hc⟩ := htS ((Fintype.equivFin t).symm i).2
    exact ⟨c, by simpa [b, b₀] using hc⟩
  choose ν hν using hb
  have hM : LinearMap.toMatrix b b T = Matrix.diagonal ν := by
    ext i j
    rw [LinearMap.toMatrix_apply, hν j, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  refine ⟨_, b, ν, hν, ?_, ?_, fun s => ?_⟩
  · rw [rt, ← LinearMap.charpoly_toMatrix (fr V Φ) b]
    show (LinearMap.toMatrix b b T).charpoly.roots = _
    rw [hM, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (ν i)) =
        (Finset.univ.val.map ν).map fun c => Polynomial.X - Polynomial.C c by rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]
  · have h := Submodule.finrank_le V.inertiaInvariantsKerMonodromy
    rw [Module.finrank_eq_card_basis b] at h
    simpa using h
  · have hst : ∀ a ∈ V.inertiaInvariantsKerMonodromy, (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin a ∈ V.inertiaInvariantsKerMonodromy := fun a ha => by
      simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      exact V.inertiaInvariantsKerMonodromy.sub_mem ha (V.inertiaInvariantsKerMonodromy.smul_mem _ (mulVec_mem_invN V Φ a ha))
    rw [WD.WeilDeligneLFactorInv, detOn, dif_pos hst, ← LinearMap.det_toMatrix b]
    have : LinearMap.toMatrix b b ((1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin.restrict hst) =
        Matrix.diagonal fun i => 1 - (x.q : ℂ) ^ (-s) * ν i := by
      ext i j
      have e : (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin.restrict hst (b j) = (1 - (x.q : ℂ) ^ (-s) * ν j) • b j := by
        refine Subtype.ext ?_
        have e' : V.ρ Φ *ᵥ (b j).1 = ν j • (b j).1 := congrArg Subtype.val (hν j)
        show (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ) *ᵥ (b j).1 = (1 - (x.q : ℂ) ^ (-s) * ν j) • (b j).1
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, e', smul_smul, sub_smul, one_smul]
      rw [LinearMap.toMatrix_apply, e, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        Matrix.diagonal_apply]
      by_cases h : i = j <;> simp [h, eq_comm]
    rw [this, Matrix.det_diagonal]

theorem card_frobeniusRoots_le (V : WD x n) (Φ : x.W) : (rt V Φ).card ≤ n := by
  obtain ⟨d, b, ν, -, h, hd, -⟩ := eig_basis V Φ
  simp [h, hd]

theorem Linv_eq_prod_rt (V : WD x n) (Φ : x.W) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = ((rt V Φ).map fun c => 1 - (x.q : ℂ) ^ (-s) * c).prod := by
  obtain ⟨d, b, ν, -, h, -, hl⟩ := eig_basis V Φ
  rw [h, hl, Multiset.map_map]; rfl

theorem exists_eigenvector_of_mem_frobeniusRoots (V : WD x n) (Φ : x.W) {c : ℂ} (hc : c ∈ rt V Φ) :
    ∃ a : Fin n → ℂ, a ∈ V.inertiaInvariantsKerMonodromy ∧ a ≠ 0 ∧ V.ρ Φ *ᵥ a = c • a := by
  obtain ⟨d, b, ν, hν, h, -, -⟩ := eig_basis V Φ
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (h ▸ hc)
  exact ⟨(b i).1, (b i).2, fun e => b.ne_zero i (Subtype.ext e), congrArg Subtype.val (hν i)⟩

theorem map_le_frobeniusRoots {ι : Type} [Fintype ι] (V : WD x n) (Φ : x.W) (v : ι → Fin n → ℂ) (c : ι → ℂ)
    (hv : LinearIndependent ℂ v) (hm : ∀ i, v i ∈ V.inertiaInvariantsKerMonodromy) (he : ∀ i, V.ρ Φ *ᵥ v i = c i • v i) :
    Finset.univ.val.map c ≤ rt V Φ := by
  obtain ⟨d, b, ν, hν, h, -, -⟩ := eig_basis V Φ
  rw [h, Multiset.le_iff_count]
  intro z
  rw [Multiset.count_map, Multiset.count_map]
  have hcard : ∀ {α : Type} [Fintype α] (f : α → ℂ),
      (Finset.univ.val.filter fun i => z = f i).card = Fintype.card {i // z = f i} := fun {α} _ f => by
    rw [Fintype.card_subtype]; rfl
  rw [hcard, hcard]
  let w : {i // z = c i} → V.inertiaInvariantsKerMonodromy := fun i => ⟨v i, hm i⟩
  have hw : LinearIndependent ℂ w := LinearIndependent.of_comp V.inertiaInvariantsKerMonodromy.subtype (hv.comp _ Subtype.val_injective)
  let P : Submodule ℂ V.inertiaInvariantsKerMonodromy := Submodule.span ℂ (Set.range fun i : {i // z = ν i} => b i)
  have hP : ∀ i, w i ∈ P := fun i => by
    rw [← b.sum_repr (w i)]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : z = ν j
    · exact P.smul_mem _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · have e : fr V Φ (w i) = z • w i := Subtype.ext (by
        show V.ρ Φ *ᵥ v i = z • v i
        rw [he, ← i.2])
      have e2 : b.repr (fr V Φ (w i)) j = ν j * b.repr (w i) j := by
        conv_lhs => rw [← b.sum_repr (w i)]
        simp only [map_sum, map_smul, hν, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply,
          Finsupp.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j (fun o _ ho => by simp [Finsupp.single_eq_of_ne, ho, ho.symm]) (by simp)]
        simp [mul_comm]
      rw [e, map_smul, Finsupp.smul_apply, smul_eq_mul] at e2
      have : b.repr (w i) j = 0 := by
        by_contra h0
        exact hj (mul_right_cancel₀ h0 e2)
      simp [this]
  refine le_trans ?_ (finrank_range_le_card (R := ℂ) fun i : {i // z = ν i} => b i)
  rw [← finrank_span_eq_card hw]
  exact Submodule.finrank_mono (Submodule.span_le.2 fun a ⟨i, hi⟩ => hi ▸ hP i)

theorem mem_inertiaInvariantKernel_iff (V : WD x n) (a : Fin n → ℂ) :
    a ∈ V.inertiaInvariantsKerMonodromy ↔ (∀ w, deg w = 0 → V.ρ w *ᵥ a = a) ∧ V.N *ᵥ a = 0 := by
  simp [WD.inertiaInvariantsKerMonodromy, WD.inv, Submodule.mem_iInf, Matrix.sub_mulVec, sub_eq_zero]

set_option maxHeartbeats 400000 in
theorem frobeniusRoots_tensor {U : WD x n} {V : WD x m} {W : WD x l} (h : U.IsTensorProductWD V W) (Φ : x.W) :
    (rt U Φ).bind (fun a => (rt V Φ).map fun b => a * b) ≤ rt W Φ := by
  obtain ⟨hl, t, hsp, ht⟩ := h
  obtain ⟨d, b, μ, hμ, hu, -, -⟩ := eig_basis U Φ
  obtain ⟨e, c, ν, hν, hv, -, -⟩ := eig_basis V Φ
  have hinj : Function.Injective (TensorProduct.lift t) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hl])).2 ?_
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨a, a', rfl⟩
    exact ⟨a ⊗ₜ[ℂ] a', TensorProduct.lift.tmul a a'⟩
  let v : Fin d × Fin e → Fin l → ℂ := fun p => t (b p.1).1 (c p.2).1
  have hli : LinearIndependent ℂ v := by
    have hb : LinearIndependent ℂ (fun i => ((b i).1 : Fin n → ℂ)) :=
      b.linearIndependent.map' U.inertiaInvariantsKerMonodromy.subtype (Submodule.ker_subtype _)
    have hc : LinearIndependent ℂ (fun i => ((c i).1 : Fin m → ℂ)) :=
      c.linearIndependent.map' V.inertiaInvariantsKerMonodromy.subtype (Submodule.ker_subtype _)
    have h1 := LinearIndependent.tmul_of_flat_left (R := ℂ) hb hc
    exact h1.map' (TensorProduct.lift t) (LinearMap.ker_eq_bot.2 hinj)
  have := map_le_frobeniusRoots W Φ v (fun p => μ p.1 * ν p.2) hli (fun p => ?_) (fun p => ?_)
  · refine le_trans (le_of_eq ?_) this
    rw [hu, hv, ← Finset.univ_product_univ, Finset.product_val]
    simp [SProd.sprod, Multiset.product, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  · obtain ⟨h1, h2⟩ := (mem_inertiaInvariantKernel_iff U _).1 (b p.1).2
    obtain ⟨h3, h4⟩ := (mem_inertiaInvariantKernel_iff V _).1 (c p.2).2
    refine (mem_inertiaInvariantKernel_iff W _).2 ⟨fun w hw => ?_, ?_⟩
    · rw [(ht _ _).2 w, h1 w hw, h3 w hw]
    · rw [(ht _ _).1, h2, h4, map_zero, map_zero, LinearMap.zero_apply, add_zero]
  · have e1 : U.ρ Φ *ᵥ (b p.1).1 = μ p.1 • (b p.1).1 := congrArg Subtype.val (hμ p.1)
    have e2 : V.ρ Φ *ᵥ (c p.2).1 = ν p.2 • (c p.2).1 := congrArg Subtype.val (hν p.2)
    rw [(ht _ _).2 Φ, e1, e2]
    simp [v, smul_smul, mul_comm]

end ArtinGaloisProofs.a12_l1d
