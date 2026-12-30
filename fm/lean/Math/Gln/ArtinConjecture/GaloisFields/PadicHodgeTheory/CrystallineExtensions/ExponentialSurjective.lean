import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineExtensions.CocycleClass

set_option autoImplicit false
set_option maxHeartbeats 800000

open PadicHodge PadicHodge.G PadicHodge.W ArtinSoluble.P ArtinGalois.TateSenFontaineInputs Filter Topology
open scoped TensorProduct

attribute [-instance] DworkFamily.St.instAlgebraPadicIntBdR DworkFamily.St.instCommRingBdR

namespace ArtinGaloisProofs.CrystallineDeRhamInclusion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem basis_fixed {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) :
    ∃ κ : Module.Basis (Fin H.index) ℚ_[p] (IntermediateField.fixedField H : IntermediateField ℚ_[p] (Qp p)),
      ∀ l, ∀ g ∈ H, g (κ l : Qp p) = κ l := by
  let L : IntermediateField ℚ_[p] (Qp p) := IntermediateField.fixedField H
  have hL : L.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, Subgroup.isClosed_of_isOpen H ho⟩
  have hd : Module.finrank ℚ_[p] L = H.index := (IntermediateField.finrank_eq_fixingSubgroup_index (Qp p) L).trans (congrArg Subgroup.index hL)
  have : Finite (Γ p ⧸ H) := Subgroup.quotient_finite_of_isOpen H ho
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : FiniteDimensional ℚ_[p] L :=
    Module.finite_of_finrank_pos (hd ▸ Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  exact ⟨(Module.finBasisOfFinrankEq ℚ_[p] L hd), fun l g hg => (IntermediateField.mem_fixedField_iff H _).1 (Subtype.mem _) g hg⟩

def fz (x : Qp p) : BdRScalarExtension p := pQ (p := p) ((1 : Qp p) ⊗ₜ[ℤ_[p]] fD p x)

theorem fz_σ (g : Γ p) (x : Qp p) : algClosureTensorMap (σD g) (fz x) = fz (g x) := by
  rw [fz, pQ_equivariant]
  change pQ ((1 : Qp p) ⊗ₜ[ℤ_[p]] σDp g (fD p x)) = _
  rw [galois_algClosureToBdRPlus]; rfl

theorem fz_indep {L : IntermediateField ℚ_[p] (Qp p)} {d : ℕ} (κ : Module.Basis (Fin d) ℚ_[p] L)
    (c : Fin d → Qp p) (h : ∑ l, c l • fz (κ l : Qp p) = 0) : c = 0 := by
  classical
  have : FiniteDimensional ℚ_[p] L := Module.Finite.of_basis κ
  have hδ : ∀ δ : Γ p, ∑ l, c l * δ (κ l : Qp p) = 0 := fun δ => by
    have h2 : (∑ l, c l • ((1 : Qp p) ⊗ₜ[ℤ_[p]] fD p (κ l : Qp p))) = (0 : Qp p ⊗[ℤ_[p]] BdRPlus p) :=
      pQ_injective (by simpa [map_sum, fz] using h)
    have h3 := congrArg (evP δ⁻¹) h2
    simp only [map_sum, evP_smul, evP_tmul, map_one, one_mul, map_zero, ← map_mul] at h3
    rw [← map_sum] at h3
    have h4 := congrArg δ ((fD p).injective (h3.trans (map_zero (fD p)).symm))
    simpa [map_sum, AlgEquiv.apply_symm_apply] using h4
  let T : (L →ₗ[ℚ_[p]] Qp p) →ₗ[Qp p] Qp p :=
    { toFun := fun F => ∑ l, c l * F (κ l)
      map_add' := fun F G => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a F => by simp [Finset.mul_sum, mul_left_comm] }
  have hT : ∀ σ : L →ₐ[ℚ_[p]] Qp p, T σ.toLinearMap = 0 := fun σ => by
    have := hδ (AlgEquiv.ofBijective _ (AlgHom.normal_bijective ℚ_[p] (Qp p) (Qp p) (σ.liftNormal (Qp p))))
    change ∑ l, c l * σ (κ l) = 0
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    congr 1
    exact (AlgHom.liftNormal_commutes σ (Qp p) (κ l)).symm
  have hspan : Submodule.span (Qp p) (Set.range fun σ : L →ₐ[ℚ_[p]] Qp p => σ.toLinearMap) = ⊤ := by
    have : Nonempty (L →ₐ[ℚ_[p]] Qp p) := ⟨L.val⟩
    refine (linearIndependent_toLinearMap ℚ_[p] L (Qp p)).span_eq_top_of_card_eq_finrank ?_
    rw [AlgHom.card, Module.finrank_linearMap_self]
  have hT0 : T = 0 := LinearMap.ext_on hspan (by rintro _ ⟨σ, rfl⟩; exact hT σ)
  funext i
  have := LinearMap.congr_fun hT0 ((Algebra.linearMap ℚ_[p] (Qp p)).comp (κ.coord i))
  simpa [T, Finsupp.single_apply, apply_ite] using this

variable (hT1 : @TateSenSemilinearTwist p _) (hT2 : @TateWeightUnique p _) (hT3 : @FundamentalExactSequenceAlgebraic p _) (hR : @FontaineRegularityCharacters p _) (hTate : @TateEulerCharacteristicDuality p _)
  {U : Type} [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
  {n m : ℕ} {f : ℕ} {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U}
  (hρ : IsRep H ρ) (η : Fin m → Γ p → (Qp p)ˣ) (b0 : Module.Basis (Fin m) (Qp p) U)
  (ht : ∀ g ∈ H, (LinearMap.toMatrix b0 b0 (ρ g)).BlockTriangular id ∧
      ∀ i, LinearMap.toMatrix b0 b0 (ρ g) i i = η i g)
  (hw : ∀ i, ∀ s, ∃ m : ℤ, 0 < m ∧ wt (η i) s = m)
  (b : Module.Basis (Fin n) (Qp p) U) (r : LRep p n)
  (hr : ∀ g ∈ H, (r g).val = LinearMap.toMatrix b b (ρ g))

omit [FiniteDimensional (Qp p) U] in
include hρ ht in
theorem η_char (i : Fin m) : IsChar H (η i) := by
  refine ⟨fun a ha c hc => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, ← (ht _ (H.mul_mem ha hc)).2, ← (ht a ha).2, ← (ht c hc).2, hρ.mul a ha c hc,
      LinearMap.toMatrix_mul, Matrix.mul_apply]
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_
    rcases lt_or_gt_of_ne hj with h | h
    · rw [(ht a ha).1 h, zero_mul]
    · rw [(ht c hc).1 h, mul_zero]
  · refine (hρ.cont (b0.coord i) (b0 i)).congr fun g hg => ?_
    simp [← (ht g hg).2, LinearMap.toMatrix_apply]

include hT1 hT2 hρ ht hw hr in
theorem pos_vec (ho : IsOpen (H : Set (Γ p))) (X : Fin n → BdRScalarExtension p) (hX : ∀ i, X i ∈ EBp p)
    (hi : ∀ g ∈ H, av r g X = X) : X = 0 := by
  refine base_zero b b0 r hr (EBp p) (fun g hg => (ht g hg).1) (fun i x hx hinv => ?_) X hX hi
  obtain ⟨z, rfl⟩ := mem_EBp_iff.1 hx
  rw [pos_zero hT1 hT2 ho (η_char hρ η b0 ht i) (hw i) z fun g hg => pQ_injective ?_, map_zero]
  rw [map_smul, ← pQ_equivariant, ← (ht g hg).2, hinv g hg]

include hT1 hT2 hT3 hR hρ ht hw hr in
theorem eq_zero_of_mem_EBe_of_av_eq_self (ho : IsOpen (H : Set (Γ p))) (X : Fin n → BdRScalarExtension p) (hX : ∀ i, X i ∈ EBe p)
    (hi : ∀ g ∈ H, av r g X = X) : X = 0 := by
  refine base_zero b b0 r hr (EBe p) (fun g hg => (ht g hg).1) (fun i x hx hinv => ?_) X hX hi
  refine eq_zero_of_mem_EBe_of_invariant_of_wt_pos hT1 hT2 hT3 hR ho (η_char hρ η b0 ht i) (hw i) x hx fun g hg => ?_
  rw [← (ht g hg).2, hinv g hg]

theorem co_mem (u : Fin n → Qp p) (i : Fin n) : co u i ∈ EBe p ∧ co u i ∈ EBp p :=
  ⟨mem_EBe_iff.2 ⟨algebraMap (Qp p) _ (u i), AlgHom.commutes _ _, AlgHom.commutes _ _⟩,
    mem_EBp_iff.2 ⟨algebraMap (Qp p) _ (u i), AlgHom.commutes _ _⟩⟩

include hT1 hT2 hT3 hR hTate hρ ht hw hr in
theorem all_exp (hf : IsExt f H) (hgen : ∀ i, Generic H (ofChar (η i))) (hc : IsRepL H r)
    (W : GL (Fin n) (Qp p ⊗[ℤ_[p]] Bcris p)) (hW : ∀ g ∈ H, act σB r g W.val = W.val)
    (c₀ : Γ p → U) (hc₀ : c₀ ∈ Z1 H ρ) :
    ∃ e : Fin n → BdRScalarExtension p, (∀ i, e i ∈ EBe p) ∧ ∀ g ∈ H, av r g e - e = co (b.equivFun (c₀ g)) := by
  classical
  obtain ⟨κ, hκ⟩ := basis_fixed hf.1
  let a : Fin n × Fin H.index → Fin n → BdRScalarExtension p := fun q i => jQ (W.val i q.1) * fz (κ q.2 : Qp p)
  have ha : ∀ q, ∀ g ∈ H, av r g (a q) = a q := fun q g hg => by
    funext i
    simp only [vectorAction_apply, a, map_mul, fz_σ, hκ q.2 g hg, ← smul_mul_assoc, ← Finset.sum_mul]
    congr 1
    conv_rhs => rw [← hW g hg]
    simp [act, Matrix.mul_apply, map_sum, ← Algebra.smul_def, jQ_equivariant, -Algebra.TensorProduct.algebraMap_apply]
  choose e he hez using fun q i => e_sum hT3 (a q i)
  choose z hz using fun q i => mem_EBp_iff.1 (hez q i)
  have hez' : ∀ q, e q = (fun i => pQ (z q i)) + a q := fun q => funext fun i => by
    simp [hz q i]
  have hcl : ∀ q, ∃ c ∈ Z1 H ρ, ∀ g ∈ H, av r g (e q) - e q = co (b.equivFun (c g)) := fun q =>
    ex_cls r b hr hT3 hc (e q) (he q) (z q) fun g hg => by
      rw [hez' q, map_add, ha q g hg]; abel
  choose c hc1 hc2 using hcl
  let v : Fin n × Fin H.index → H1 H ρ := fun q => Submodule.Quotient.mk ⟨c q, hc1 q⟩
  let E : (Fin n × Fin H.index → Qp p) → Fin n → BdRScalarExtension p := fun l => ∑ q, l q • e q
  have hE : ∀ l i, E l i ∈ EBe p := fun l i => by
    simp only [E, Finset.sum_apply, Pi.smul_apply]
    exact (EBe p).sum_mem fun q _ => (EBe p).smul_mem _ (he q i)
  have hadd : ∀ x y : Fin n → Qp p, co (x + y) = co x + co y := fun x y => funext fun i => map_add _ _ _
  have hEv : ∀ l, ∀ g ∈ H, av r g (E l) - E l = co (b.equivFun ((∑ q, l q • c q) g)) := fun l g hg => by
    simp only [E, map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub, hc2 _ g hg, Finset.sum_apply,
      Pi.smul_apply]
    funext i
    simp [co, map_sum, Finset.sum_apply, Algebra.smul_def, -Algebra.TensorProduct.algebraMap_apply]
  have hcl0 : ∀ l : Fin n × Fin H.index → Qp p, (∑ q, l q • v q = 0) ↔ ∃ u, ∀ g ∈ H, (∑ q, l q • c q) g = ρ g u - u := fun l => by
    have : ∑ q, l q • v q = Submodule.Quotient.mk (∑ q, l q • (⟨c q, hc1 q⟩ : Z1 H ρ)) := by
      simp only [v, ← Submodule.mkQ_apply, map_sum, map_smul]
    rw [this, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, map_sum]
    exact Iff.rfl
  have hli : LinearIndependent (Qp p) v := by
    refine Fintype.linearIndependent_iff.2 fun l hl => ?_
    obtain ⟨u, hu⟩ := (hcl0 l).1 hl
    have h0 : E l - co (b.equivFun u) = 0 := by
      refine eq_zero_of_mem_EBe_of_av_eq_self hT1 hT2 hT3 hR hρ η b0 ht hw b r hr hf.1 _ (fun i => (EBe p).sub_mem (hE l i) (co_mem _ i).1)
        fun g hg => ?_
      have h1 := hEv l g hg
      rw [hu g hg, map_sub, show b.equivFun (ρ g u) - b.equivFun u = b.equivFun (ρ g u) + -b.equivFun u from
        sub_eq_add_neg _ _, hadd, co_ρ r b hr hg] at h1
      have h2 : co (-b.equivFun u) = -co (b.equivFun u) := funext fun i => map_neg _ _
      rw [h2] at h1
      rw [map_sub]
      linear_combination (norm := abel) h1
    let A : Fin n → BdRScalarExtension p := ∑ q, l q • a q
    have hA : A = 0 := by
      refine pos_vec hT1 hT2 hρ η b0 ht hw b r hr hf.1 A (fun i => ?_) fun g hg => ?_
      · have : A = E l - ∑ q, l q • fun i => pQ (z q i) := by
          simp [A, E, hez', smul_add, Finset.sum_add_distrib]
        rw [this, sub_eq_zero.1 h0]
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
        exact (EBp p).sub_mem (co_mem _ i).2
          ((EBp p).sum_mem fun q _ => (EBp p).smul_mem _ (mem_EBp_iff.2 ⟨_, rfl⟩))
      · simp only [A, map_sum, map_smul, ha _ g hg]
    let V : Fin n → BdRScalarExtension p := fun j => ∑ k, l (j, k) • fz (κ k : Qp p)
    have hV : (W.val.map jQ).mulVec V = 0 := by
      refine Eq.trans (funext fun i => ?_) hA
      simp [A, a, V, Matrix.mulVec, dotProduct, Finset.mul_sum, Fintype.sum_prod_type]
    have hV0 : V = 0 := by
      have h1 : (W⁻¹).val.map jQ * W.val.map jQ = 1 := by
        rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      have h2 := congrArg ((W⁻¹).val.map jQ).mulVec hV
      rwa [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    exact fun q => congrFun (fz_indep κ (fun k => l (q.1, k)) (congrFun hV0 q.1)) q.2
  have hsp : ∃ l : Fin n × Fin H.index → Qp p, (Submodule.Quotient.mk ⟨c₀, hc₀⟩ : H1 H ρ) = ∑ q, l q • v q := by
    rcases isEmpty_or_nonempty (Fin n × Fin H.index) with hem | hne
    · have : Finite (Γ p ⧸ H) := Subgroup.quotient_finite_of_isOpen H hf.1
      have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have : IsEmpty (Fin n) := by
        rcases isEmpty_prod.1 hem with h | h
        · exact h
        · exact (h.false (⟨0, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩ : Fin H.index)).elim
      refine ⟨0, ?_⟩
      have : c₀ = 0 := funext fun g => b.equivFun.injective (Subsingleton.elim _ _)
      subst this
      simp
    · have hcard : Fintype.card (Fin n × Fin H.index) = Module.finrank (Qp p) (H1 H ρ) := by
        have h0 : galoisInvariantsSpan₂ H ρ = ⊥ := Submodule.span_eq_bot.2 fun u hu => b.equivFun.injective (co_inj (by
          rw [map_zero, show co (0 : Fin n → Qp p) = 0 from funext fun i => map_zero _]
          exact pos_vec hT1 hT2 hρ η b0 ht hw b r hr hf.1 _ (fun i => (co_mem _ i).2)
            fun g hg => by rw [← co_ρ r b hr hg, hu g hg]))
        rw [(hTate f H U ρ hf hρ).1, h0, inv0_dualR_eq_bot b0 ht hgen, finrank_bot, finrank_bot,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Module.finrank_eq_card_basis b, Fintype.card_fin]
        ring
      have := hli.span_eq_top_of_card_eq_finrank hcard
      obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
        (this.ge (Submodule.mem_top (x := Submodule.Quotient.mk ⟨c₀, hc₀⟩)))
      exact ⟨l, hl.symm⟩
  obtain ⟨l, hl⟩ := hsp
  have hd : (Submodule.Quotient.mk (⟨c₀, hc₀⟩ - ∑ q, l q • (⟨c q, hc1 q⟩ : Z1 H ρ)) : H1 H ρ) = 0 := by
    rw [Submodule.Quotient.mk_sub, hl, sub_eq_zero]
    simp only [v, ← Submodule.mkQ_apply, map_sum, map_smul]
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, map_sub, map_sum] at hd
  obtain ⟨u, hu⟩ := hd
  refine ⟨E l + co (b.equivFun u), fun i => (EBe p).add_mem (hE l i) (co_mem _ i).1, fun g hg => ?_⟩
  have h3 : c₀ g = (∑ q, l q • c q) g + (ρ g u - u) := by
    rw [← hu g hg]
    simp
  have h4 : co (b.equivFun (ρ g u - u)) + co (b.equivFun u) = av r g (co (b.equivFun u)) := by
    rw [← hadd, ← map_add, sub_add_cancel, co_ρ r b hr hg]
  rw [h3, map_add b.equivFun, hadd, ← hEv l g hg, map_add (av r g), ← h4]
  abel

end
end ArtinGaloisProofs.CrystallineDeRhamInclusion
