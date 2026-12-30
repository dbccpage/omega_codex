import Gln.ArtinConjecture.GaloisFields.Lattices.CoefficientLattices.Assembly
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientLatticeEmbeddingPlaces
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois.Fam

variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {W0 : BasicWeightData D}

theorem mem_coefficientField_of_mem_integers {r : Ql J.p} (hr : r ∈ Oof J c.Ep) : r ∈ c.Ep := (Subring.mem_inf.1 hr).1

theorem gal_fix {s : Ql J.p ≃ₐ[c.Ep] Ql J.p} {f : AmbientWeightTensorSpace (WFb W0) →+ AmbientWeightTensorSpace (WFb W0)} (hf : IsGalV c W0 s f) :
    ∀ x ∈ DescendedBasicLattice c W0, f x = x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx.2 s f hf
  | zero => exact map_zero f
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul r x _ hx =>
    rw [Subring.smul_def, hf.1, hx]
    congr 1
    exact s.commutes (⟨(r : Ql J.p), mem_coefficientField_of_mem_integers r.2⟩ : c.Ep)

theorem fixed_bot {x : Ql J.p} (h : ∀ s : Ql J.p ≃ₐ[c.Ep] Ql J.p, s x = x) : ∃ e : c.Ep, (e : Ql J.p) = x := by
  have : x ∈ IntermediateField.fixedField (IntermediateField.fixingSubgroup (⊥ : IntermediateField c.Ep (Ql J.p))) :=
    (IntermediateField.mem_fixedField_iff _ _).2 fun s _ => h s
  rw [InfiniteGalois.fixedField_fixingSubgroup, IntermediateField.mem_bot] at this
  obtain ⟨e, he⟩ := this
  exact ⟨e, he⟩

theorem eq_zero_of_sum_smul_eq_zero_of_card_le (nd : ℕ) (b : Module.Basis (Fin nd) c.O (DescendedBasicLattice c W0)) :
    ∀ n : ℕ, ∀ a : Fin nd → Ql J.p, (Finset.univ.filter fun i => a i ≠ 0).card ≤ n →
      ∑ i, a i • (b i : AmbientWeightTensorSpace (WFb W0)) = 0 → a = 0 := by
  intro n
  induction n with
  | zero =>
    intro a ha _
    funext i
    by_contra hi
    have : i ∈ Finset.univ.filter fun i => a i ≠ 0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
    rw [Nat.le_zero, Finset.card_eq_zero] at ha
    rw [ha] at this
    simp at this
  | succ n ih =>
    intro a ha hs
    by_contra hne
    obtain ⟨i0, hi0⟩ : ∃ i0, a i0 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (funext hc)
    set a' : Fin nd → Ql J.p := fun i => (a i0)⁻¹ * a i with ha'
    have h1 : a' i0 = 1 := inv_mul_cancel₀ hi0
    have hs' : ∑ i, a' i • (b i : AmbientWeightTensorSpace (WFb W0)) = 0 := by
      simp only [a', mul_smul, ← Finset.smul_sum, hs, smul_zero]
    have hsupp : (Finset.univ.filter fun i => a' i ≠ 0) = Finset.univ.filter fun i => a i ≠ 0 := by
      ext i
      simp [a', hi0]
    have hfix : ∀ s : Ql J.p ≃ₐ[c.Ep] Ql J.p, ∀ i, s (a' i) = a' i := by
      intro s
      obtain ⟨f, hf⟩ := ArtinGalois.Fam.basicWeightGaloisActionExists_holds D c W0 s
      let d : Fin nd → Ql J.p := fun i => a' i - s (a' i)
      have hd : ∑ i, d i • (b i : AmbientWeightTensorSpace (WFb W0)) = 0 := by
        have e1 : f (∑ i, a' i • (b i : AmbientWeightTensorSpace (WFb W0))) = ∑ i, s (a' i) • (b i : AmbientWeightTensorSpace (WFb W0)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hf.1, gal_fix hf _ (b i).2]
        rw [hs', map_zero] at e1
        have e2 : ∑ i, d i • (b i : AmbientWeightTensorSpace (WFb W0)) =
            ∑ i, a' i • (b i : AmbientWeightTensorSpace (WFb W0)) - ∑ i, s (a' i) • (b i : AmbientWeightTensorSpace (WFb W0)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => sub_smul (R := Ql J.p) (M := AmbientWeightTensorSpace (WFb W0)) (a' i) (s (a' i)) _
        rw [e2, hs', ← e1, sub_zero]
      have hcard : (Finset.univ.filter fun i => d i ≠ 0).card ≤ n := by
        have hsub : (Finset.univ.filter fun i => d i ≠ 0) ⊆ (Finset.univ.filter fun i => a' i ≠ 0).erase i0 := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [Finset.mem_erase, Finset.mem_filter]
          refine ⟨fun h => hi ?_, Finset.mem_univ _, fun h => hi ?_⟩
          · subst h; simp [d, h1]
          · simp [d, h]
        refine (Finset.card_le_card hsub).trans ?_
        rw [Finset.card_erase_of_mem (by simp [h1]), hsupp]
        omega
      have := ih d hcard hd
      intro i
      have := congrFun this i
      simp only [d, Pi.zero_apply, sub_eq_zero] at this
      exact this.symm
    choose e he using fun i => fixed_bot (c := c) fun s => hfix s i
    obtain ⟨k, hk⟩ := ArtinGaloisProofs.CoefficientLatticeFiniteness.pow_norm_fin (B := J) a'
    have hO : ∀ i, (J.p : Ql J.p) ^ k * a' i ∈ Oof J c.Ep := by
      intro i
      have hpk : (J.p : Ql J.p) ^ k ∈ c.Ep := by
        have := c.Ep.algebraMap_mem ((J.p : ℚ_[J.p]) ^ k)
        simpa using this
      have hm : (J.p : Ql J.p) ^ k * a' i ∈ c.Ep := by
        rw [← he i]
        exact c.Ep.mul_mem hpk (e i).2
      exact Subring.mem_inf.2 ⟨hm, ArtinGaloisProofs.LatticeIntegralStability.mem_Zbp.2 (hk i)⟩
    let o : Fin nd → c.O := fun i => ⟨_, hO i⟩
    have hrel : ∑ i, o i • b i = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      have : ∑ i, ((J.p : Ql J.p) ^ k * a' i) • (b i : AmbientWeightTensorSpace (WFb W0)) = 0 := by
        simp only [mul_smul, ← Finset.smul_sum, hs', smul_zero]
      rw [← this]
      rfl
    have h0 : o i0 = 0 := by
      have := congrFun (b.repr_sum_self o) i0
      rw [hrel, map_zero] at this
      exact this.symm
    have h2 : (J.p : Ql J.p) ^ k * a' i0 = 0 := congrArg Subtype.val h0
    rw [h1, mul_one] at h2
    exact pow_ne_zero k (Nat.cast_ne_zero.2 J.fp.out.ne_zero) h2

theorem latticeBasisLinearIndependent_proof : ArtinGalois.CoefficientLatticeShape.LatticeBasisLinearIndependent := by
  intro J D c W0 nd b
  exact Fintype.linearIndependent_iff.2 fun g hg i => congrFun (eq_zero_of_sum_smul_eq_zero_of_card_le nd b _ g le_rfl hg) i

end ArtinGaloisProofs.CoefficientLatticeEmbeddingPlaces
