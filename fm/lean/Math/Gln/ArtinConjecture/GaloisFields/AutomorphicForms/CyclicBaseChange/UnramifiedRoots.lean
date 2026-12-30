import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.InverseLFactorPolynomial
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.Induction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.ReverseCharpoly
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
set_option autoImplicit false
set_option maxHeartbeats 400000
open Matrix Polynomial LocalCorrespondence LocalCorrespondence.LF
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicAdmissibilityWeights
variable {x y : LocalCorrespondence.LF} {n : ℕ}

def ev (a : Multiset ℂ) (c : ℂ) : ℂ := (a.map fun z => 1 - z * c).prod

theorem ev_lp (a : Multiset ℂ) (c : ℂ) : (ArtinGaloisProofs.DescendedBaseChange.lp a).eval c = ev a c := by
  simp [ArtinGaloisProofs.DescendedBaseChange.lp, ev, eval_multiset_prod, Multiset.map_map]

theorem ev_add (a b : Multiset ℂ) (c : ℂ) : ev (a + b) c = ev a c * ev b c := by
  simp [ev]

theorem ev_sum {ι : Type} (S : Finset ι) (a : ι → Multiset ℂ) (c : ℂ) : ev (∑ i ∈ S, a i) c = ∏ i ∈ S, ev (a i) c := by
  induction S using Finset.induction_on with
  | empty => simp [ev]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ev_add, ih]

theorem ev_nth {f : ℕ} (hf : 0 < f) (z c : ℂ) : ev (nthRoots f z) c = 1 - z * c ^ f := by
  have hcard : (nthRoots f z).card = f := by
    have := (IsAlgClosed.splits (X ^ f - C z : ℂ[X])).natDegree_eq_card_roots
    rw [natDegree_X_pow_sub_C] at this
    exact this.symm
  rcases eq_or_ne c 0 with rfl | hc
  · simp [ev, hf.ne']
  have h := congrArg (eval c⁻¹) ((IsAlgClosed.splits (X ^ f - C z : ℂ[X])).eq_prod_roots_of_monic (monic_X_pow_sub_C z hf.ne'))
  rw [eval_multiset_prod, eval_sub, eval_pow, eval_X, eval_C, Multiset.map_map] at h
  have h2 : ev (nthRoots f z) c = (((nthRoots f z).map fun r => c⁻¹ - r).map fun u => c * u).prod := by
    rw [ev, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
    show 1 - r * c = c * (c⁻¹ - r)
    field_simp
  rw [h2, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', Multiset.card_map, hcard]
  have h3 : ((nthRoots f z).map fun r => c⁻¹ - r).prod = c⁻¹ ^ f - z := by
    rw [h]; simp [nthRoots, Function.comp_def]
  rw [h3, mul_sub, ← mul_pow, mul_inv_cancel₀ hc, one_pow]; ring

theorem ev_bind {f : ℕ} (hf : 0 < f) (b : Multiset ℂ) (c : ℂ) : ev (b.bind (nthRoots f)) c = ev b (c ^ f) := by
  induction b using Multiset.induction_on with
  | empty => simp [ev]
  | cons z b ih => rw [Multiset.cons_bind, ev_add, ev_nth hf, ih]; simp [ev]

theorem q_one (x : LocalCorrespondence.LF) : 1 < x.q := by
  have h0 : x.q ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 x.v.ne_bot
  have h1 : x.q ≠ 1 := mt Ideal.absNorm_eq_one_iff.1 x.v.isPrime.ne_top
  omega

theorem q_surj (x : LocalCorrespondence.LF) {c : ℂ} (hc : c ≠ 0) : ∃ s : ℂ, (x.q : ℂ) ^ (-s) = c := by
  have hq : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := q_one x; omega)
  have hl : Complex.log x.q ≠ 0 := by
    rw [← Complex.natCast_log, Complex.ofReal_ne_zero]
    exact (Real.log_pos (by exact_mod_cast q_one x)).ne'
  refine ⟨-(Complex.log c / Complex.log x.q), ?_⟩
  rw [Complex.cpow_def_of_ne_zero hq, neg_neg, mul_div_cancel₀ _ hl, Complex.exp_log hc]

theorem q_pow {f : ℕ} (h : y.q = x.q ^ f) (s : ℂ) : (y.q : ℂ) ^ (-s) = ((x.q : ℂ) ^ (-s)) ^ f := by
  rw [h]
  push_cast
  rw [← Complex.cpow_nat_mul]
  exact (Complex.natCast_cpow_natCast_mul x.q f (-s)).symm

theorem unr_iff (V : WD x n) : V.Unr ↔ V.N = 0 ∧ ∀ w, deg w = 0 → V.ρ w = 1 := by
  simp only [WD.Unr, WD.inv, iInf_eq_top, LinearMap.ker_eq_top]
  refine and_congr_right fun _ => forall_congr' fun w => imp_congr_right fun _ => ?_
  rw [← sub_eq_zero (a := V.ρ w) (b := 1)]
  exact ⟨fun h => Matrix.toLin'.injective (h.trans (map_zero _).symm), fun h => by rw [h]; simp⟩

theorem invN_eq_top_of_unramified {V : WD x n} (h : V.Unr) : V.inertiaInvariantsKerMonodromy = ⊤ := by
  obtain ⟨h1, h2⟩ := h
  simp [WD.inertiaInvariantsKerMonodromy, h1, h2]

theorem unramified_of_invN_eq_top {V : WD x n} (h : V.inertiaInvariantsKerMonodromy = ⊤) : V.Unr := by
  simp only [WD.inertiaInvariantsKerMonodromy, inf_eq_top_iff] at h
  exact ⟨Matrix.toLin'.injective ((LinearMap.ker_eq_top.1 h.2).trans (map_zero _).symm), h.1⟩

theorem roots_card (V : WD x n) (Φ : x.W) : (V.ρ Φ).charpoly.roots.card = n := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem roots_ne (V : WD x n) (Φ : x.W) : (0 : ℂ) ∉ (V.ρ Φ).charpoly.roots :=
  ArtinGaloisProofs.DescendedBaseChange.zero_notMem_roots ((Group.isUnit Φ).map V.ρ).unit

theorem invLFactor_of_unramified {V : WD x n} (hV : V.Unr) (Φ : x.W) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = ev (V.ρ Φ).charpoly.roots ((x.q : ℂ) ^ (-s)) := by
  rw [← ev_lp, ← ArtinGaloisProofs.DescendedBaseChange.rev_eq, WD.WeilDeligneLFactorInv, detOn, dif_pos (ArtinGaloisProofs.e_loc3.L_stable V Φ s)]
  let E : V.inertiaInvariantsKerMonodromy ≃ₗ[ℂ] (Fin n → ℂ) := (LinearEquiv.ofEq _ _ (invN_eq_top_of_unramified hV)).trans Submodule.topEquiv
  rw [← LinearMap.det_conj _ E, Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det, ← LinearMap.det_toLin']
  congr 1
  refine LinearMap.ext fun a => ?_
  show (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ) *ᵥ a = _
  rw [Matrix.toLin'_apply]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite]
  ring

theorem unr_and_charpoly_roots_eq_of_linv {V : WD x n} {Φ : x.W} {a : Multiset ℂ} (h0 : (0 : ℂ) ∉ a) (hc : a.card = n)
    (h : ∀ s, V.WeilDeligneLFactorInv Φ s = ev a ((x.q : ℂ) ^ (-s))) : V.Unr ∧ (V.ρ Φ).charpoly.roots = a := by
  have ext' : ∀ P : ℂ[X], (∀ s, V.WeilDeligneLFactorInv Φ s = P.eval ((x.q : ℂ) ^ (-s))) → P = ArtinGaloisProofs.DescendedBaseChange.lp a := fun P hP => by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_ ((Set.finite_singleton (0 : ℂ)).infinite_compl))
    intro c hc'
    obtain ⟨s, hs⟩ := q_surj x hc'
    show P.eval c = _
    rw [← hs, ← hP, ev_lp, h]
  let T : V.inertiaInvariantsKerMonodromy →ₗ[ℂ] V.inertiaInvariantsKerMonodromy := (V.ρ Φ).mulVecLin.restrict (ArtinGaloisProofs.e_loc3.mulVec_mem_monodromyInvariants V Φ)
  let b := Module.finBasis ℂ V.inertiaInvariantsKerMonodromy
  let M := LinearMap.toMatrix b b T
  have hM : ∀ s, V.WeilDeligneLFactorInv Φ s = M.charpolyRev.eval ((x.q : ℂ) ^ (-s)) := fun s => by
    rw [WD.WeilDeligneLFactorInv, detOn, dif_pos (ArtinGaloisProofs.e_loc3.L_stable V Φ s), ← LinearMap.det_toMatrix b]
    have e : (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin.restrict (ArtinGaloisProofs.e_loc3.L_stable V Φ s) = 1 - (x.q : ℂ) ^ (-s) • T :=
      LinearMap.ext fun a => Subtype.ext (by
        simp [T, Matrix.sub_mulVec, Matrix.smul_mulVec]
        rfl)
    rw [e, map_sub (LinearMap.toMatrix b b) (1 : Module.End ℂ V.inertiaInvariantsKerMonodromy) ((x.q : ℂ) ^ (-s) • T), map_smul,
      LinearMap.toMatrix_one, Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a c
    simp [M, Matrix.one_apply, apply_ite]
    ring
  have e1 := ext' _ hM
  have h1 : M.charpolyRev.natDegree ≤ Module.finrank ℂ V.inertiaInvariantsKerMonodromy := by
    rw [← Matrix.reverse_charpoly]
    exact M.charpoly.reverse_natDegree_le.trans (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
  have h2 : n ≤ M.charpolyRev.natDegree := by
    rw [e1]
    have := Polynomial.card_roots' (ArtinGaloisProofs.DescendedBaseChange.lp a)
    rwa [ArtinGaloisProofs.DescendedBaseChange.roots_lp h0, Multiset.card_map, hc] at this
  have h3 : Module.finrank ℂ V.inertiaInvariantsKerMonodromy ≤ n := (Submodule.finrank_le _).trans (by simp)
  have hU : V.Unr := unramified_of_invN_eq_top (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
  refine ⟨hU, ArtinGaloisProofs.DescendedBaseChange.lp_inj (roots_ne V Φ) h0 ?_⟩
  exact ext' _ fun s => by rw [invLFactor_of_unramified hU, ev_lp]

theorem roots_sum {k : ℕ} {d : Fin k → ℕ} (U : ∀ i, WD x (d i)) (V : WD x n) (h : WD.IsSum U 0 V)
    (hU : ∀ i, (U i).Unr) (Φ : x.W) :
    (V.ρ Φ).charpoly.roots = ∑ i, ((U i).ρ Φ).charpoly.roots := by
  refine (unr_and_charpoly_roots_eq_of_linv ?_ ?_ fun s => ?_).2
  · rw [Multiset.mem_sum]
    rintro ⟨i, -, hi⟩
    exact roots_ne _ _ hi
  · rw [Multiset.card_sum]
    simpa only [roots_card] using h.1.symm
  · rw [ArtinGaloisProofs.e_loc3.inverse_lFactor_directSum U V h, ev_sum]
    exact Finset.prod_congr rfl fun i _ => invLFactor_of_unramified (hU i) Φ s

theorem roots_ind (hLLC : LocalCorrespondence.LLC) (hA : ArtinGalois.EL.WDa) {k d : ℕ} {z : Fin k → LocalCorrespondence.LF} (e : ∀ i, LocalCorrespondence.Ext x (z i))
    (U : ∀ i, WD (z i) d) (V : WD x n) (h : WD.IsInd e U V) (hU : ∀ i, (U i).Unr) (f : Fin k → ℕ) (hf : ∀ i, 0 < f i)
    (hq : ∀ i, (z i).q = x.q ^ f i) (hn : n = ∑ i, f i * d) (Φ : x.W) (hΦ : deg Φ = -1) (Ψ : ∀ i, (z i).W)
    (hΨ : ∀ i, deg (Ψ i) = -1) :
    (V.ρ Φ).charpoly.roots = ∑ i, (((U i).ρ (Ψ i)).charpoly.roots).bind (nthRoots (f i)) := by
  refine (unr_and_charpoly_roots_eq_of_linv ?_ ?_ fun s => ?_).2
  · rw [Multiset.mem_sum]
    rintro ⟨i, -, hi⟩
    obtain ⟨w, hw, hw'⟩ := Multiset.mem_bind.1 hi
    rw [mem_nthRoots (hf i), zero_pow (hf i).ne'] at hw'
    exact roots_ne _ _ (hw' ▸ hw)
  · rw [Multiset.card_sum, hn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Multiset.card_bind, Multiset.map_congr rfl (g := fun _ => f i) (fun w _ => ?_), Multiset.map_const',
      Multiset.sum_replicate, roots_card, smul_eq_mul, mul_comm]
    show (nthRoots (f i) w).card = f i
    have := (IsAlgClosed.splits (X ^ f i - C w : ℂ[X])).natDegree_eq_card_roots
    rw [natDegree_X_pow_sub_C] at this
    exact this.symm
  · rw [(ArtinGalois.EL.weilRepThirdReduction_holds hLLC hA x k n z e d U V h).2.2 Φ Ψ s hΦ hΨ, ev_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [invLFactor_of_unramified (hU i), ev_bind (hf i), q_pow (hq i)]

theorem deg_frob (x : LocalCorrespondence.LF) : ∃ Φ : x.W, deg Φ = -1 := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  exact ⟨WeilDeligneDictionary.WeilDeligneLFactor.modelFrobenius M, WeilDeligneDictionary.WeilDeligneLFactor.deg_modelFrobenius M⟩

theorem roots_res (e : LocalCorrespondence.Ext x y) (V : WD x n) (U : WD y n) (h : WD.IsRes e V U) (hV : V.Unr) {f : ℕ}
    (hq : y.q = x.q ^ f) (Φ : x.W) (hΦ : deg Φ = -1) (Ψ : y.W) (hΨ : deg Ψ = -1) :
    (U.ρ Ψ).charpoly.roots = (V.ρ Φ).charpoly.roots.map (· ^ f) := by
  obtain ⟨X, -, h2⟩ := h
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨M', hM'⟩ := WeilDeligneDictionary.exists_model_extension x y e M
  obtain ⟨g, g0, hg1, hg2, -⟩ := WeilDeligneTheory.Ov.exf WeilDeligneTheory.weil (WeilDeligneDictionary.ExtensionDegreeIndex.point_over_of_model_over hM')
  have hgf : g = f := by
    rw [M'.q, M.q, hq] at hg1
    exact (Nat.pow_right_injective (q_one x) hg1).symm
  have hd : deg (ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.iota e Ψ) = -(f : ℤ) := by
    rw [← M.deg, ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.theta_iota hM', ← ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.hP hM', hg2 _ (M'.θ Ψ).2, M'.deg, hΨ, hgf]
    simp
  have hw : V.ρ (ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.iota e Ψ) = V.ρ Φ ^ f := by
    have h0 : deg (Φ⁻¹ ^ f * ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.iota e Ψ) = 0 := by
      simp [deg] at hd hΦ ⊢
      rw [hd, hΦ]; ring
    have h1 := ((unr_iff V).1 hV).2 _ h0
    calc V.ρ (ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.iota e Ψ) = V.ρ (Φ ^ f * (Φ⁻¹ ^ f * ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.iota e Ψ)) := by
          rw [inv_pow, mul_inv_cancel_left]
      _ = _ := by rw [map_mul, h1, mul_one, map_pow]
  have h3 : U.ρ Ψ = X.val * V.ρ (ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.iota e Ψ) * (X⁻¹ : GL (Fin n) ℂ).val := by
    rw [← h2 Ψ _ (ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.iota_im e Ψ), mul_assoc, X.mul_inv, mul_one]
  rw [h3, Matrix.coe_units_inv, Matrix.charpoly_units_conj, hw, ArtinGaloisProofs.SlopeUniqueness.roots_pow]

theorem iso_roots {V U : WD x n} (h : V.Iso U) (hU : U.Unr) :
    V.Unr ∧ ∀ w, (V.ρ w).charpoly.roots = (U.ρ w).charpoly.roots := by
  obtain ⟨X, h1, h2⟩ := h
  refine ⟨?_, fun w => ?_⟩
  · rw [unr_iff] at hU ⊢
    refine ⟨?_, fun w hw => ?_⟩
    · rw [hU.1, zero_mul] at h1
      exact X.isUnit.mul_right_eq_zero.1 h1.symm
    · have := h2 w
      rw [hU.2 w hw, one_mul] at this
      exact X.isUnit.mul_eq_left.1 this.symm
  · have : U.ρ w = X.val * V.ρ w * (X⁻¹ : GL (Fin n) ℂ).val := by
      rw [← h2 w, mul_assoc, X.mul_inv, mul_one]
    rw [this, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

end ArtinGaloisProofs.CyclicAdmissibilityWeights
