import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisImplications
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CuspFormClasses
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.FiniteSystems
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IsobaricFromComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section forms
variable {K : Type} [Field K] [NumberField K]

theorem satake_eq_of_mem_span (f : RamanujanSelberg.Form K) (hf : ArtinGalois.Aut.Sph f.φ) {w : RamanujanSelberg.Pl K} {ψ : RamanujanSelberg.G K f.n → ℂ} {a b : Multiset ℂ}
    (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan f.φ) (h0 : ψ ≠ 0) (h : RamanujanSelberg.Sat w ψ a) (hb : RamanujanSelberg.Sat w f.φ b) : a = b :=
  (ArtinGaloisProofs.b1_b91.satake_good_and_param_eq_of_mem_span hf hψ h0 h).2.symm.trans (ArtinGaloisProofs.b1_b91.mk_sat hf hb).2

theorem orbit_scalar_coset_eq_singleton {n : ℕ} (w : RamanujanSelberg.Pl K) (u : (w.adicCompletion K)ˣ) :
    MulAction.orbit (RamanujanSelberg.KO w n) ((RamanujanSelberg.blockScalarDiagonal n u : GL (Fin n) (w.adicCompletion K)) : _ ⧸ RamanujanSelberg.KO w n) =
      {((RamanujanSelberg.blockScalarDiagonal n u : GL (Fin n) (w.adicCompletion K)) : _ ⧸ RamanujanSelberg.KO w n)} := by
  ext x
  simp only [Set.mem_singleton_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, rfl⟩
    refine (QuotientGroup.eq).2 ?_
    have h : (k : GL (Fin n) (w.adicCompletion K)) * RamanujanSelberg.blockScalarDiagonal n u =
        (RamanujanSelberg.blockScalarDiagonal n u : GL (Fin n) (w.adicCompletion K)) * (k : GL (Fin n) (w.adicCompletion K)) := by
      apply Units.ext; ext a b
      simp [RamanujanSelberg.blockScalarDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, a.2, b.2, mul_comm]
    show ((k : GL (Fin n) (w.adicCompletion K)) * RamanujanSelberg.blockScalarDiagonal n u)⁻¹ * RamanujanSelberg.blockScalarDiagonal n u ∈ RamanujanSelberg.KO w n
    rw [h]; simp
  · rintro rfl; exact ⟨1, one_smul _ _⟩

theorem norm_prod {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) {w : RamanujanSelberg.Pl K} {a : Multiset ℂ}
    (ha : RamanujanSelberg.Sat w φ a) : ‖a.prod‖ = 1 := by
  obtain ⟨u, hu⟩ := ArtinGaloisProofs.e_tw.exists_unif w
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 hc.ne
  have hg0' : 0 < ‖φ g0‖ := norm_pos_iff.2 (by simpa using hg0)
  let T : RamanujanSelberg.G K n := RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal n u)
  have he : ∀ g, φ (g * T) = a.prod * φ g := by
    intro g
    have h := ha.2.2 u hu n le_rfl g
    unfold RamanujanSelberg.hecke at h
    rw [orbit_scalar_coset_eq_singleton, finsum_mem_singleton] at h
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w n) (RamanujanSelberg.blockScalarDiagonal n u)
    rw [hk, map_mul, ← mul_assoc, ha.2.1 _ k.2] at h
    rw [Nat.sub_self, Nat.mul_zero, pow_zero, one_mul] at h
    rw [show a.esymm n = a.prod from by simp [Multiset.esymm, ← ha.1, Multiset.powersetCard_self]] at h
    exact h
  have hk : ∀ (k : ℕ) g, φ (g * T ^ k) = a.prod ^ k * φ g := by
    intro k
    induction k with
    | zero => intro g; simp
    | succ k ih => intro g; rw [pow_succ T, ← mul_assoc, he, ih, pow_succ]; ring
  obtain ⟨M, hM⟩ := hc.bdd
  have h1 : ∀ k : ℕ, ‖a.prod‖ ^ k * ‖φ g0‖ ≤ M := fun k => by
    have := hM (g0 * T ^ k); rwa [hk, norm_mul, norm_pow] at this
  have h2 : ∀ k : ℕ, ‖φ g0‖ ≤ ‖a.prod‖ ^ k * M := fun k => by
    have h3 := hk k (g0 * (T ^ k)⁻¹)
    rw [inv_mul_cancel_right] at h3
    rw [h3, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hM _) (pow_nonneg (norm_nonneg _) _)
  rcases lt_trichotomy ‖a.prod‖ 1 with h | h | h
  · exfalso
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).mul_const M
    rw [zero_mul] at t
    exact absurd (ge_of_tendsto' t h2) (not_le.2 hg0')
  · exact h
  · exfalso
    obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt (M / ‖φ g0‖) h
    rw [div_lt_iff₀ hg0'] at hk'
    exact absurd (h1 k) (not_le.2 hk')

theorem single_member (S : RamanujanSelberg.RealIsobaricSum K) (hr : S.r = 1) {w : RamanujanSelberg.Pl K} {a : Multiset ℂ} (h : S.HasIsobaricSatakeParameters w a) (i : Fin S.r) :
    ∃ b, RamanujanSelberg.Sat w (S.f i).φ b ∧ a = b.map fun z : ℂ => z * ((RamanujanSelberg.q w ^ (-S.x i) : ℝ) : ℂ) := by
  obtain ⟨b, hb, rfl⟩ := h
  refine ⟨b i, hb i, Finset.sum_eq_single i (fun j _ hj => absurd (Fin.ext ?_) hj) (by simp)⟩
  have := i.2; have := j.2; omega

theorem exp_eq_zero (S : RamanujanSelberg.RealIsobaricSum K) (hr : S.r = 1) {w : RamanujanSelberg.Pl K} {a : Multiset ℂ} (h : S.HasIsobaricSatakeParameters w a)
    (ha : ‖a.prod‖ = 1) (i : Fin S.r) : S.x i = 0 := by
  obtain ⟨b, hb, rfl⟩ := single_member S hr h i
  rw [Multiset.prod_map_mul, Multiset.map_id', norm_mul, norm_prod (S.f i).cusp hb, one_mul, Multiset.map_const',
    Multiset.prod_replicate, norm_pow, hb.1] at ha
  have hn : (S.f i).n ≠ 0 := (S.f i).pos.ne'
  have hw : 1 < RamanujanSelberg.q w := by
    show (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℕ)
    have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun e => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
    exact_mod_cast (show 1 < Ideal.absNorm w.asIdeal by omega)
  have hp : 0 < RamanujanSelberg.q w ^ (-S.x i) := Real.rpow_pos_of_pos (by linarith) _
  have h1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 ha
  rw [Complex.norm_real, Real.norm_of_nonneg hp.le] at h1
  have h2 := congrArg Real.log h1
  rw [Real.log_rpow (by linarith), Real.log_one, mul_eq_zero, neg_eq_zero] at h2
  exact h2.resolve_right (Real.log_pos hw).ne'

theorem sat_member (S : RamanujanSelberg.RealIsobaricSum K) (hr : S.r = 1) {w : RamanujanSelberg.Pl K} {a : Multiset ℂ} (h : S.HasIsobaricSatakeParameters w a) (i : Fin S.r)
    (hx : S.x i = 0) : RamanujanSelberg.Sat w (S.f i).φ a := by
  obtain ⟨b, hb, rfl⟩ := single_member S hr h i
  simpa [hx] using hb

end forms

section point
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem boundaries_subset_genEigenspace (C : Cx D c H) (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (i : ℕ) :
    (BoundariesAtPoint₂ (f.comp (evN n)) C.rk C.d i : Set _) ⊆ GEy (f.comp (evN n)) C.rk C.d C.opT i := by
  intro x hx
  refine ⟨?_, fun t => ⟨0, by rw [pow_zero, Matrix.one_mulVec]; exact hx⟩⟩
  cases i with
  | zero => rw [SetLike.mem_coe, BoundariesAtPoint₂, Submodule.mem_bot] at hx; rw [hx]; exact zero_mem _
  | succ i =>
    obtain ⟨z, rfl⟩ := hx
    rw [CyclesAtPoint₂, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    suffices h : matrixFamilyAtPoint (f.comp (evN n)) (fun m => C.d m (i + 1)) * matrixFamilyAtPoint (f.comp (evN n)) (fun m => C.d m i) = 0 by
      rw [h, Matrix.zero_mulVec]
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have e := ArtinGaloisProofs.ComplexRankBound.rankAtPoint_comp_eval n f (fun m => C.rk m (i + 1))
    have ea := ArtinGaloisProofs.ComplexRankBound.rankAtPoint_comp_eval n f (fun m => C.rk m (i + 1 + 1))
    have eb := ArtinGaloisProofs.ComplexRankBound.rankAtPoint_comp_eval n f (fun m => C.rk m i)
    let a' : Fin (C.rk n (i + 1 + 1)) := Fin.cast ea a
    let b' : Fin (C.rk n i) := Fin.cast eb b
    rw [← (finCongr e).symm.sum_comp]
    have hd := congrArg (fun M => f (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M a' b'))) (C.dd n i)
    simp only [Matrix.mul_apply, Matrix.zero_apply, map_sum, map_mul, map_zero] at hd
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hd
    rw [ArtinGaloisProofs.ComplexRankBound.matrixAtPoint_comp_eval n f (fun m => C.d m (i + 1)) a _ a' j rfl rfl,
      ArtinGaloisProofs.ComplexRankBound.matrixAtPoint_comp_eval n f (fun m => C.d m i) _ b j b' rfl rfl]

theorem dimH2_ne_zero_of_occ (C : Cx D c H) (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (i : ℕ) (h : C.OccursInDegree i (f.comp (evN n))) :
    C.dimH2 (f.comp (evN n)) i ≠ 0 := by
  obtain ⟨x, hx, hxB⟩ := h
  refine (Nat.sub_pos_of_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
    (fun z hz => Submodule.subset_span (boundaries_subset_genEigenspace C n f i hz)) fun e => hxB ?_))).ne'
  rw [e]; exact Submodule.subset_span hx

end point
end ArtinGaloisProofs.IsobaricFromComparison
