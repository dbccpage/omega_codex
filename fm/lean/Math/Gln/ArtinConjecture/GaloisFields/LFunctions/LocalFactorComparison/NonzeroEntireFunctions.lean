import Gln.ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.FrobeniusEigenvalues
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open LocalCorrespondence Complex Filter Topology
open scoped Matrix

lemma q_ne_zero' (x : LF) : (x.q : ℂ) ≠ 0 := by
  exact_mod_cast (ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt x).ne_bot

def Ent (f : ℂ → ℂ) : Prop := Differentiable ℂ f ∧ ∃ s, f s ≠ 0

lemma analyticOnNhd_univ_of_differentiable₂ {f : ℂ → ℂ} (hf : Differentiable ℂ f) : AnalyticOnNhd ℂ f Set.univ :=
  fun z _ => hf.analyticAt z

lemma cancel_ent {f g G : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hG : Ent G)
    (h : ∀ s, f s * G s = g s * G s) : ∀ s, f s = g s := by
  obtain ⟨hGd, z0, hz0⟩ := hG
  have hnear : ∀ᶠ z in 𝓝 z0, G z ≠ 0 := hGd.continuous.continuousAt.eventually_ne hz0
  have heq : f =ᶠ[𝓝 z0] g := by
    filter_upwards [hnear] with z hz
    exact mul_right_cancel₀ hz (h z)
  intro s
  exact (analyticOnNhd_univ_of_differentiable₂ hf).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_univ_of_differentiable₂ hg) isPreconnected_univ
    (Set.mem_univ z0) heq (Set.mem_univ s)

lemma ent_mul {f g : ℂ → ℂ} (hf : Ent f) (hg : Ent g) : Ent (fun s => f s * g s) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  by_contra hc
  simp only [not_exists, not_not] at hc
  obtain ⟨z0, hz0⟩ := hf.2
  have h0 : ∀ s, g s = (fun _ => (0 : ℂ)) s := by
    refine cancel_ent hg.1 (differentiable_const 0) ⟨hf.1, z0, hz0⟩ fun s => ?_
    rw [mul_comm, hc s, zero_mul]
  obtain ⟨z1, hz1⟩ := hg.2
  exact hz1 (h0 z1)

lemma ent_const {c : ℂ} (hc : c ≠ 0) : Ent (fun _ => c) := ⟨differentiable_const c, 0, hc⟩

lemma ent_prod {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, Ent (f i)) :
    Ent (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ent_const one_ne_zero
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact ent_mul (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma ent_mprod (m : Multiset (ℂ → ℂ)) (hm : ∀ f ∈ m, Ent f) : Ent (fun z => (m.map fun f => f z).prod) := by
  induction m using Multiset.induction_on with
  | empty => simpa using ent_const one_ne_zero
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ent_mul (hm a (Multiset.mem_cons_self a m)) (ih fun f hf => hm f (Multiset.mem_cons_of_mem hf))

lemma ent_affine {f : ℂ → ℂ} (hf : Ent f) (a b : ℂ) (ha : a ≠ 0) : Ent (fun s => f (a * s + b)) := by
  refine ⟨hf.1.comp ((differentiable_id.const_mul a).add_const b), ?_⟩
  obtain ⟨z, hz⟩ := hf.2
  refine ⟨(z - b) / a, ?_⟩
  simpa [mul_div_cancel₀ _ ha] using hz

lemma ent_shift {f : ℂ → ℂ} (hf : Ent f) (b : ℂ) : Ent (fun s => f (s + b)) := by
  simpa using ent_affine hf 1 b one_ne_zero

lemma ent_refl {f : ℂ → ℂ} (hf : Ent f) : Ent (fun s => f (1 - s)) := by
  have := ent_affine hf (-1) 1 (by norm_num)
  simpa [sub_eq_neg_add] using this

lemma zero_of_vertical {f : ℂ → ℂ} (hf : Differentiable ℂ f) (s0 : ℂ) (h : ∀ τ : ℝ, f (s0 + τ * I) = 0) :
    ∀ s, f s = 0 := by
  have hfr : ∃ᶠ z in 𝓝[≠] s0, f z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨O, hO, hs0, hOU⟩ := hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO s0 hs0
    refine ⟨s0 + ((ε / 2 : ℝ) : ℂ) * I, hOU ⟨hball ?_, ?_⟩, h _⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, mul_eq_zero, Complex.I_ne_zero,
        or_false, Complex.ofReal_eq_zero]
      linarith
  intro s
  exact (analyticOnNhd_univ_of_differentiable₂ hf).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ s0)
    hfr (Set.mem_univ s)

lemma eval_charpolyRev_at {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) (t : ℂ) :
    M.charpolyRev.eval t = (1 - t • M).det := by
  rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  rcases eq_or_ne i j with hij | hij <;> simp [hij] <;> ring

lemma detOn_poly {n : ℕ} (M : Mat n) (S : Submodule ℂ (Fin n → ℂ)) (hS : ∀ a ∈ S, M *ᵥ a ∈ S) :
    ∃ p : Polynomial ℂ, p.eval 0 = 1 ∧ ∀ c : ℂ, detOn (1 - c • M) S = p.eval c := by
  let B : S →ₗ[ℂ] S := M.mulVecLin.restrict (fun a ha => hS a ha)
  let b := Module.finBasis ℂ S
  refine ⟨(LinearMap.toMatrix b b B).charpolyRev, Matrix.eval_charpolyRev, fun c => ?_⟩
  have h : ∀ a ∈ S, (1 - c • M).mulVecLin a ∈ S := fun a ha => by
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact S.sub_mem ha (S.smul_mem c (hS a ha))
  have e : (1 - c • M).mulVecLin.restrict h = 1 - c • B := by
    ext ⟨a, ha⟩ i
    simp [B, LinearMap.restrict_apply]
    left; rfl
  unfold detOn
  rw [dif_pos h, e, eval_charpolyRev_at, ← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, LinearMap.toMatrix_apply, Matrix.one_apply]
  simp [Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

variable {x : LF} {n : ℕ}

lemma rho_mulVec_mem_monodromyInvariants (V : WD x n) (Φ : x.W) : ∀ a ∈ V.inertiaInvariantsKerMonodromy, V.ρ Φ *ᵥ a ∈ V.inertiaInvariantsKerMonodromy := by
  intro a ha
  simp only [WD.inertiaInvariantsKerMonodromy, WD.inv, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at ha ⊢
  constructor
  · intro w hw
    have h := ha.1 (Φ⁻¹ * w * Φ) (by rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_inv, hw]; ring)
    have : V.ρ w *ᵥ V.ρ Φ *ᵥ a = V.ρ Φ *ᵥ V.ρ (Φ⁻¹ * w * Φ) *ᵥ a := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
      congr 2
      group
    rw [this, h]
  · have e := congrArg (· *ᵥ a) (V.rel Φ)
    simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ha.2, Matrix.mulVec_zero] at e
    exact (smul_eq_zero.1 e.symm).resolve_left (ArtinGaloisProofs.SmallParameterLocalFactorBounds.nrm_ne _ _)

lemma cpow_ent (x : LF) : Differentiable ℂ (fun s : ℂ => (x.q : ℂ) ^ (-s)) :=
  (differentiable_id.neg).const_cpow (Or.inl (q_ne_zero' x))

lemma poly_ent (x : LF) (p : Polynomial ℂ) (hp : p.eval 0 = 1) : Ent (fun s => p.eval ((x.q : ℂ) ^ (-s))) := by
  refine ⟨p.differentiable.comp (cpow_ent x), ?_⟩
  have hc : ContinuousAt (fun t => p.eval t) 0 := p.continuous.continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), p.eval t ≠ 0 := hc.eventually_ne (by rw [hp]; exact one_ne_zero)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨(N : ℂ), hball ?_⟩
  have hq : (2 : ℝ) ≤ x.q := by exact_mod_cast ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt x
  rw [dist_zero_right, Complex.cpow_neg, Complex.cpow_natCast, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((x.q : ℝ) ^ N)⁻¹ ≤ ((2 : ℝ) ^ N)⁻¹ := by
        gcongr
    _ = (1 / 2) ^ N := by rw [one_div, inv_pow]
    _ < δ := hN

lemma entire_inverse_lFactor (V : WD x n) (Φ : x.W) : Ent (V.WeilDeligneLFactorInv Φ) := by
  obtain ⟨p, hp0, hp⟩ := detOn_poly (V.ρ Φ) V.inertiaInvariantsKerMonodromy (rho_mulVec_mem_monodromyInvariants V Φ)
  have e : V.WeilDeligneLFactorInv Φ = fun s => p.eval ((x.q : ℂ) ^ (-s)) := funext fun s => hp _
  rw [e]
  exact poly_ent x p hp0

lemma mono_ent (x : LF) (b : ℂ) (f : ℤ) (hb : b ≠ 0) :
    Ent (fun s => b * (x.q : ℂ) ^ (-(f * s))) ∧ ∀ s : ℂ, b * (x.q : ℂ) ^ (-(f * s)) ≠ 0 := by
  have hd : Differentiable ℂ (fun s : ℂ => b * (x.q : ℂ) ^ (-(f * s))) :=
    (((differentiable_id.const_mul (f : ℂ)).neg).const_cpow (Or.inl (q_ne_zero' x))).const_mul b
  have hne : ∀ s : ℂ, b * (x.q : ℂ) ^ (-(f * s)) ≠ 0 := fun s =>
    mul_ne_zero hb ((Complex.cpow_eq_zero_iff _ _).not.2 fun h => q_ne_zero' x h.1)
  exact ⟨⟨hd, 0, hne 0⟩, hne⟩

lemma ent_mprod' {α : Type} (P : Multiset α) (g : α → ℂ → ℂ) (hg : ∀ a ∈ P, Ent (g a)) :
    Ent (fun s => (P.map fun a => g a s).prod) := by
  induction P using Multiset.induction_on with
  | empty => simpa using ent_const one_ne_zero
  | cons a P ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ent_mul (hg a (Multiset.mem_cons_self a P)) (ih fun b hb => hg b (Multiset.mem_cons_of_mem hb))

lemma entire_inv_gammaReal : Ent (fun s => (Gammaℝ s)⁻¹) := ⟨differentiable_Gammaℝ_inv, 1, by simp⟩
lemma entire_inv_gammaComplex : Ent (fun s => (Gammaℂ s)⁻¹) :=
  ⟨differentiable_Gammaℂ_inv, 1, by simp [Gammaℂ_one, Real.pi_ne_zero]⟩

lemma entire_realIrreducible_inverseLFactor (a : SymmetricPowerDeduction.RI) : Ent (SymmetricPowerDeduction.RI.RealWeilLFactorInv a) := by
  rcases a with ⟨e, t⟩ | ⟨k, t⟩
  · have := ent_shift entire_inv_gammaReal ((t : ℂ) * I + (e.toNat : ℂ))
    convert this using 1; funext s; simp [SymmetricPowerDeduction.RI.RealWeilLFactorInv, add_assoc]
  · have := ent_shift entire_inv_gammaComplex ((t : ℂ) * I + ((k : ℕ) : ℂ) / 2)
    convert this using 1; funext s; simp [SymmetricPowerDeduction.RI.RealWeilLFactorInv, add_assoc]

lemma invLFactorReal_ent (P : ArtinGalois.Par.RealParameter₄) : Ent (ArtinGalois.Par.invLFactorReal P) := by
  have := ent_mprod' P (fun a s => SymmetricPowerDeduction.RI.RealWeilLFactorInv a.1 (s + a.2)) fun a _ => ent_shift (entire_realIrreducible_inverseLFactor a.1) _
  convert this using 1
  funext s; simp only [ArtinGalois.Par.invLFactorReal, SymmetricPowerDeduction.Loc.ParameterLFactorInv]; rfl

lemma invLFactorComplex_ent (P : ArtinGalois.Par.ComplexParameter₅) : Ent (ArtinGalois.Par.invLFactorComplex P) := by
  have := ent_mprod' P (fun c s => (Gammaℂ (s + (c.2 + (c.1.natAbs : ℂ) / 2)))⁻¹) fun c _ =>
    ent_shift entire_inv_gammaComplex _
  convert this using 1; funext s; simp only [ArtinGalois.Par.invLFactorComplex, add_assoc]

end ArtinGaloisProofs.LocalFactorComparisonTwist
