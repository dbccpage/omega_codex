import Gln.ArtinConjecture.AllFieldsProofs.Statements.LocalEulerCharacteristic.FiniteExtensionCoefficients
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Descent.BaireFieldOfDefinition
set_option autoImplicit false

open ArtinSoluble.P PadicHodge
open ArtinGalois.TateEulerLimit
open scoped Matrix

set_option maxHeartbeats 800000

namespace ArtinGaloisProofs.LimitEulerDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem baseChangeContinuousH1_holds : BaseChangeContinuousH1 p := by
  intro E H V U _ _ _ _ _ _ ρE ρ ι fdE hH hρE hρ h hfin
  classical
  have := fdE
  obtain ⟨nn, b, li, sp⟩ := h.basis
  let Bq : Module.Basis (Fin nn) (Qp p) U := Module.Basis.mk li sp.ge
  have hBq : ∀ i, Bq i = ι (b i) := fun i => Module.Basis.mk_apply li sp.ge i
  have hι : ∀ v, Bq.equivFun (ι v) = fun k => (b.repr v k : Qp p) := by
    intro v
    have e : ι v = Bq.equivFun.symm (fun k => (b.repr v k : Qp p)) := by
      rw [Module.Basis.equivFun_symm_apply]
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h.smul, hBq]
    rw [e, LinearEquiv.apply_symm_apply]
  let ME : Γ p → Matrix (Fin nn) (Fin nn) E := fun g => LinearMap.toMatrix b b (ρE g)
  have keyE : ∀ g v, b.equivFun (ρE g v) = ME g *ᵥ b.equivFun v := by
    intro g v
    simp only [Module.Basis.equivFun_apply, ME, LinearMap.toMatrix_mulVec_repr]
  have hMq : ∀ g ∈ H, LinearMap.toMatrix Bq Bq (ρ g) = (ME g).map (algebraMap E (Qp p)) := by
    intro g hg
    ext i j
    rw [LinearMap.toMatrix_apply, hBq, h.comm g hg, Matrix.map_apply, ← Module.Basis.equivFun_apply, hι]
    simp [ME, LinearMap.toMatrix_apply]
  have keyQ : ∀ g ∈ H, ∀ u, Bq.equivFun (ρ g u) = (ME g).map (algebraMap E (Qp p)) *ᵥ Bq.equivFun u := by
    intro g hg u
    rw [← hMq g hg]
    simp only [Module.Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]
  let κ := Module.Basis.ofVectorSpace E (Qp p)
  have hκ : ∀ (c : Qp p) (a : E) m, κ.repr (c * (a : Qp p)) m = a * κ.repr c m := by
    intro c a m
    have e : c * (a : Qp p) = a • c := by rw [mul_comm]; exact (Algebra.smul_def a c).symm
    rw [e, map_smul]
    rfl
  let pr : _ → U →+ V := fun m =>
    { toFun := fun w => b.equivFun.symm (fun k => κ.repr (Bq.equivFun w k) m)
      map_zero' := by simp
      map_add' := fun w w' => by
        rw [← map_add]
        congr 1
        funext k
        simp }
  have prq : ∀ m w, b.equivFun (pr m w) = fun k => κ.repr (Bq.equivFun w k) m :=
    fun m w => LinearEquiv.apply_symm_apply _ _
  have pr_ι : ∀ m (c : Qp p) v, pr m (c • ι v) = κ.repr c m • v := by
    intro m c v
    apply b.equivFun.injective
    rw [prq, map_smul, map_smul, hι]
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply]
    rw [hκ, mul_comm]
  have pr_ρ : ∀ m, ∀ g ∈ H, ∀ w, pr m (ρ g w) = ρE g (pr m w) := by
    intro m g hg w
    apply b.equivFun.injective
    rw [prq, keyE, prq, keyQ g hg]
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    exact hκ _ _ _
  have recon : ∀ (S : Finset _) w, (∀ k, (κ.repr (Bq.equivFun w k)).support ⊆ S) →
      w = ∑ m ∈ S, (κ m) • ι (pr m w) := by
    intro S w hS
    apply Bq.equivFun.injective
    funext k
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul, hι, Pi.smul_apply, smul_eq_mul]
    have hpr : ∀ m, (b.repr (pr m w) k : Qp p) = (κ.repr (Bq.equivFun w k) m : Qp p) := fun m => by
      have := congrFun (prq m w) k
      rw [Module.Basis.equivFun_apply] at this
      rw [this]
    simp only [hpr]
    conv_lhs => rw [← κ.linearCombination_repr (Bq.equivFun w k)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (hS k) (fun m a => a • κ m)
      (fun _ _ => zero_smul _ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl
  clear_value pr
  have L0 : ∀ c ∈ Z1F H ρE, (fun g => ι (c g)) ∈ Z1 H ρ := by
    intro c hc
    refine ⟨fun a ha b' hb' => ?_, fun φ => ?_⟩
    · simp only
      rw [hc.1 a ha b' hb', map_add, h.comm a ha]
    · have e : ∀ g, φ (ι (c g)) = ∑ k, (b.repr (c g) k : Qp p) * φ (Bq k) := by
        intro g
        conv_lhs => rw [← Bq.sum_equivFun (ι (c g))]
        simp only [map_sum, map_smul, hι, smul_eq_mul]
      refine (continuousOn_finsetSum _ fun k _ => ?_).congr fun g _ => e g
      exact (continuous_subtype_val.comp_continuousOn (hc.2 (b.coord k))).mul continuousOn_const
  have L1 : ∀ c ∈ B1F H ρE, (fun g => ι (c g)) ∈ B1 H ρ := by
    rintro c ⟨u, hu⟩
    exact ⟨ι u, fun g hg => by simp only; rw [hu g hg, map_sub, h.comm g hg]⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Z1F H ρE → Z1 H ρ, ∀ c g, (Φ c : Γ p → U) g = ι ((c : Γ p → V) g) :=
    ⟨fun c => ⟨fun g => ι ((c : Γ p → V) g), L0 _ c.2⟩, fun _ _ => rfl⟩
  obtain ⟨bH⟩ : Nonempty (Module.Basis (Fin (Module.finrank E (H1F H ρE))) E (H1F H ρE)) := ⟨Module.finBasis _ _⟩
  have hsurj := Submodule.mkQ_surjective ((B1F H ρE).comap (Z1F H ρE).subtype)
  choose xs hxs using fun i => hsurj (bH i)
  obtain ⟨cls, hcls⟩ : ∃ cls : Fin (Module.finrank E (H1F H ρE)) → ArtinGalois.TateSenFontaineInputs.H1 H ρ,
      ∀ i, cls i = Submodule.Quotient.mk (Φ (xs i)) := ⟨fun i => Submodule.Quotient.mk (Φ (xs i)), fun _ => rfl⟩
  have hli : LinearIndependent (Qp p) cls := by
    rw [Fintype.linearIndependent_iff]
    intro lam hlam i
    have hB : (∑ j, lam j • Φ (xs j)) ∈ (B1 H ρ).comap (Z1 H ρ).subtype := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa only [map_smul, Submodule.mkQ_apply, hcls] using hlam
    obtain ⟨u, hu⟩ := hB
    have hm : ∀ m, ∀ j, κ.repr (lam j) m = 0 := by
      intro m
      have hB' : (∑ j, κ.repr (lam j) m • xs j) ∈ (B1F H ρE).comap (Z1F H ρE).subtype := by
        refine ⟨pr m u, fun g hg => ?_⟩
        have e := congrArg (pr m) (hu g hg)
        rw [map_sub, pr_ρ m g hg] at e
        rw [← e]
        simp only [Submodule.coe_subtype, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
          Pi.smul_apply, map_sum, pr_ι, hΦ]
      have h0 : ∑ j, κ.repr (lam j) m • bH j = 0 := by
        rw [← (Submodule.Quotient.mk_eq_zero _).2 hB', ← Submodule.mkQ_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul, ← hxs j, Submodule.mkQ_apply]
      exact Fintype.linearIndependent_iff.1 bH.linearIndependent _ h0
    exact κ.repr.map_eq_zero_iff.1 (Finsupp.ext fun m => hm m i)
  have hΦspan : ∀ a : Z1F H ρE,
      (Submodule.Quotient.mk (Φ a) : ArtinGalois.TateSenFontaineInputs.H1 H ρ) ∈ Submodule.span (Qp p) (Set.range cls) := by
    intro a
    set c := bH.repr (Submodule.mkQ _ a) with hc
    have hdiff : a - ∑ i, c i • xs i ∈ (B1F H ρE).comap (Z1F H ρE).subtype := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
      have e2 : ∑ i, Submodule.mkQ ((B1F H ρE).comap (Z1F H ρE).subtype) (c i • xs i) = ∑ i, c i • bH i :=
        Finset.sum_congr rfl fun i _ => by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul, ← hxs i, Submodule.mkQ_apply]
      rw [e2, hc, bH.sum_repr, sub_self]
    obtain ⟨u, hu⟩ := L1 _ hdiff
    have hdiff' : Φ a - ∑ i, ((c i : E) : Qp p) • Φ (xs i) ∈ (B1 H ρ).comap (Z1 H ρ).subtype := by
      refine ⟨u, fun g hg => ?_⟩
      rw [← hu g hg]
      simp only [Submodule.coe_subtype, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, hΦ, map_sub, map_sum, h.smul]
    have e3 : (Submodule.Quotient.mk (Φ a) : ArtinGalois.TateSenFontaineInputs.H1 H ρ) = ∑ i, ((c i : E) : Qp p) • cls i := by
      simp only [hcls]
      have e4 := (Submodule.Quotient.mk_eq_zero _).2 hdiff'
      rw [Submodule.Quotient.mk_sub, sub_eq_zero] at e4
      rw [e4, ← Submodule.mkQ_apply, map_sum]
      simp only [map_smul, Submodule.mkQ_apply]
    rw [e3]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hsp : ⊤ ≤ Submodule.span (Qp p) (Set.range cls) := by
    rintro z -
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    have hy1 : ∀ a ∈ H, ∀ b' ∈ H, (y : Γ p → U) (a * b') = (y : Γ p → U) a + ρ a ((y : Γ p → U) b') := y.2.1
    have hy2 : ∀ φ : Module.Dual (Qp p) U, ContinuousOn (fun g => φ ((y : Γ p → U) g)) H := y.2.2
    obtain ⟨yh, hyh⟩ : ∃ yh : Γ p → Fin nn → Qp p, ∀ g, yh g = Bq.equivFun ((y : Γ p → U) g) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨Mq, hMqd⟩ : ∃ Mq : Γ p → Matrix (Fin nn) (Fin nn) (Qp p), ∀ g, Mq g = (ME g).map (algebraMap E (Qp p)) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨col, hcol⟩ : ∃ col : Γ p → Matrix (Fin nn) Unit (Qp p), ∀ g, col g = Matrix.of fun i _ => yh g i :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : Γ p → Matrix (Fin nn ⊕ Unit) (Fin nn ⊕ Unit) (Qp p), ∀ g,
        A g = Matrix.fromBlocks (Mq g) (col g) 0 1 := ⟨_, fun _ => rfl⟩
    have hMm : ∀ a ∈ H, ∀ b' ∈ H, Mq (a * b') = Mq a * Mq b' := fun a ha b' hb' => by
      simp only [hMqd, ME, hρE.2.1 a ha b' hb', LinearMap.toMatrix_mul, Matrix.map_mul]
    have hvm : ∀ a ∈ H, ∀ b' ∈ H, col (a * b') = Mq a * col b' + col a := fun a ha b' hb' => by
      ext i u
      have e := congrFun (keyQ a ha ((y : Γ p → U) b')) i
      simp only [hcol, hyh, hy1 a ha b' hb', map_add, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
        Pi.add_apply, hMqd, e, Matrix.mulVec, dotProduct]
      ring
    have hmA : ∀ a ∈ H, ∀ b' ∈ H, A (a * b') = A a * A b' := fun a ha b' hb' => by
      simp only [hA, Matrix.fromBlocks_multiply, hMm a ha b' hb', hvm a ha b' hb', Matrix.mul_zero,
        Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
    have hcA : ContinuousOn A H := by
      refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
      rcases i with i | u <;> rcases j with j | w
      · exact (continuous_subtype_val.comp_continuousOn (hρE.2.2 (b.coord i) (b j))).congr fun g _ => by
          simp [hA, hMqd, ME, LinearMap.toMatrix_apply]
      · exact (hy2 (Bq.coord i)).congr fun g _ => by simp [hA, hcol, hyh]
      · exact (continuousOn_const (c := (0 : Qp p))).congr fun g _ => by simp [hA]
      · exact (continuousOn_const (c := (1 : Qp p))).congr fun g _ => by simp [hA]
    obtain ⟨F, fdF, hF⟩ := ArtinGaloisProofs.desc.def_fld_mat hH A hmA hcA
    have hyF : ∀ g ∈ H, ∀ k, yh g k ∈ F := fun g hg k => by
      simpa [hA, hcol] using hF g hg (.inl k) (.inr ())
    have := fdF
    let fB := Module.finBasis ℚ_[p] F
    let S := Finset.univ.biUnion (fun i => (κ.repr (fB i : Qp p)).support)
    have hS : ∀ z ∈ F, (κ.repr z).support ⊆ S := by
      intro z hz
      have e : z = ∑ i, (fB.repr ⟨z, hz⟩ i) • (fB i : Qp p) := by
        have h' : ((∑ i, fB.repr ⟨z, hz⟩ i • fB i : F) : Qp p) = z :=
          congrArg Subtype.val (fB.sum_repr ⟨z, hz⟩)
        rw [IntermediateField.coe_sum] at h'
        exact h'.symm
      rw [e, map_sum]
      refine Finsupp.support_finsetSum.trans (Finset.biUnion_mono fun i _ => ?_)
      rw [← algebraMap_smul E (fB.repr ⟨z, hz⟩ i) (fB i : Qp p), map_smul]
      exact Finsupp.support_smul
    have hcont : ∀ m k, ContinuousOn (fun g => κ.repr (yh g k) m) H := by
      intro m k
      let θ : F →ₗ[ℚ_[p]] E := ((κ.coord m).restrictScalars ℚ_[p]).comp F.val.toLinearMap
      have hθ : Continuous θ := LinearMap.continuous_of_finiteDimensional θ
      let yF : Γ p → F := fun g => if hg : g ∈ H then ⟨yh g k, hyF g hg k⟩ else 0
      have hyFc : ContinuousOn yF H := by
        rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
        refine (hy2 (Bq.coord k)).congr fun g hg => ?_
        simp [yF, show g ∈ H from hg, hyh]
      exact (hθ.comp_continuousOn hyFc).congr fun g hg => by simp [θ, yF, show g ∈ H from hg]
    have hx : ∀ m, (fun g => pr m ((y : Γ p → U) g)) ∈ Z1F H ρE := by
      intro m
      refine ⟨fun a ha b' hb' => ?_, fun φ => ?_⟩
      · simp only
        rw [hy1 a ha b' hb', map_add, pr_ρ m a ha]
      · have e : ∀ g, φ (pr m ((y : Γ p → U) g)) = ∑ k, κ.repr (yh g k) m * φ (b k) := by
          intro g
          conv_lhs => rw [← b.sum_equivFun (pr m ((y : Γ p → U) g))]
          simp only [map_sum, map_smul, prq, hyh, smul_eq_mul]
        exact (continuousOn_finsetSum _ fun k _ => (hcont m k).mul continuousOn_const).congr fun g _ => e g
    have hd : y - ∑ m ∈ S, κ m • Φ ⟨_, hx m⟩ ∈ (B1 H ρ).comap (Z1 H ρ).subtype := by
      refine ⟨0, fun g hg => ?_⟩
      simp only [Submodule.coe_subtype, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, hΦ, map_zero, sub_zero]
      rw [sub_eq_zero]
      exact recon S _ (fun k => by rw [← hyh]; exact hS _ (hyF g hg k))
    have e5 := (Submodule.Quotient.mk_eq_zero _).2 hd
    rw [Submodule.Quotient.mk_sub, sub_eq_zero] at e5
    rw [Submodule.mkQ_apply, e5, ← Submodule.mkQ_apply, map_sum]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [map_smul, Submodule.mkQ_apply]
    exact Submodule.smul_mem _ _ (hΦspan _)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

end
end ArtinGaloisProofs.LimitEulerDescent
