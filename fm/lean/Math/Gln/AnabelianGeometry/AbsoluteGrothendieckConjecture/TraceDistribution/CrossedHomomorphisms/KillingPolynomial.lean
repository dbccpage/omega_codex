import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.IdentityCoefficient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.LargerPowers

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem o2_U2_iff (b : ℤ_[p]) : b ∈ U2 p ↔ (p : ℤ_[p]) ^ 2 ∣ b - 1 := by
  have := PadicInt.norm_le_pow_iff_mem_span_pow (b - 1) 2
  rw [Ideal.mem_span_singleton] at this
  show ‖b - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) ↔ _
  simpa using this

theorem o2_U2_pow (b : ℤ_[p]) (hb : b ∈ U2 p) (k : ℕ) : b ^ k ∈ U2 p := by
  rw [o2_U2_iff] at hb ⊢
  have := sub_dvd_pow_sub_pow b 1 k
  rw [one_pow] at this
  exact dvd_trans hb this

theorem o2_p_ne_zero : (p : ℤ_[p]) ≠ 0 := by
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem o2_eq_zero_of_dvd (a : ℤ_[p]) (h : ∀ N : ℕ, ∃ r, a = (p : ℤ_[p]) ^ N * r) : a = 0 := by
  refine PadicInt.ext_of_toZModPow.1 fun N => ?_
  obtain ⟨r, hr⟩ := h N
  rw [hr, map_mul, map_pow, map_natCast, map_zero]
  have : ((p : ZMod (p ^ N))) ^ N = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [this, zero_mul]

theorem o2_geom_one (b : ℤ_[p]) (hb : b ∈ U2 p) :
    ∃ t, ∑ i ∈ Finset.range p, b ^ (p - 1 - i) = p + (p : ℤ_[p]) ^ 2 * t := by
  have hd : (p : ℤ_[p]) ^ 2 ∣ ∑ i ∈ Finset.range p, (b ^ (p - 1 - i) - 1) :=
    Finset.dvd_sum fun i _ => (o2_U2_iff p _).1 (o2_U2_pow p b hb _)
  obtain ⟨t, ht⟩ := hd
  refine ⟨t, ?_⟩
  rw [Finset.sum_sub_distrib] at ht
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at ht
  linear_combination ht

theorem o2_U2_root (u : ℤ_[p]) (hu : u ∈ U2 p) (v : ℕ) (h1 : u ^ p ^ v = 1) : u = 1 := by
  induction v generalizing u with
  | zero => simpa using h1
  | succ v ih =>
    have hup : u ^ p = 1 := by
      apply ih (u ^ p) (o2_U2_pow p u hu p)
      rw [← pow_mul, ← pow_succ']
      exact h1
    obtain ⟨t, ht⟩ := o2_geom_one p u hu
    have hg := geom_sum₂_mul u 1 p
    simp only [one_pow, mul_one, hup, sub_self] at hg
    have hs : (∑ i ∈ Finset.range p, u ^ i) ≠ 0 := by
      intro h0
      have hsum : (∑ i ∈ Finset.range p, u ^ i) = ∑ i ∈ Finset.range p, u ^ (p - 1 - i) :=
        (Finset.sum_range_reflect (fun i => u ^ i) p).symm
      rw [hsum, ht] at h0
      have h2 : (p : ℤ_[p]) * (1 + p * t) = 0 := by linear_combination h0
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact o2_p_ne_zero p h3
      · have h4 : (p : ℤ_[p]) * t = -1 := by linear_combination h3
        have hn := congrArg norm h4
        rw [norm_mul, norm_neg, norm_one, PadicInt.norm_p] at hn
        have ht1 : ‖t‖ ≤ 1 := PadicInt.norm_le_one t
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
        have hpi : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
        have : (p : ℝ)⁻¹ * ‖t‖ < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) ht1) hpi
        linarith
    have := mul_eq_zero.1 hg
    rcases this with h5 | h5
    · exact absurd h5 hs
    · exact sub_eq_zero.1 h5

theorem o2_E_ne_zero (E : ℤ_[p] → ℤ_[p]) (hE : IsExp p E) (s : ℤ_[p]) : E s ≠ 0 := by
  intro h
  have := hE.2.1 s (-s)
  rw [add_neg_cancel, isExp_map_zero p E hE, h, zero_mul] at this
  exact one_ne_zero this

theorem o2_E_inj (E : ℤ_[p] → ℤ_[p]) (hE : IsExp p E) (s t : ℤ_[p]) (h : E s = E t) :
    s = t := by
  have h1 : E (s - t) = 1 := by
    have := hE.2.1 (s - t) t
    rw [sub_add_cancel, h] at this
    exact (mul_eq_right₀ (o2_E_ne_zero p E hE t)).1 this.symm
  by_contra hst
  have hne : s - t ≠ 0 := sub_ne_zero.2 hst
  have hall : ∀ r : ℤ_[p], E (r * (s - t)) = 1 := by
    intro r
    refine PadicInt.denseRange_natCast.induction_on r ?_ ?_
    · exact isClosed_eq (hE.1.comp (continuous_id.mul continuous_const)) continuous_const
    · intro N
      rw [isExp_map_natCast_mul p E hE, h1, one_pow]
  have hspec := PadicInt.unitCoeff_spec hne
  have h2 := hall (↑(PadicInt.unitCoeff hne)⁻¹)
  have h2' : (↑(PadicInt.unitCoeff hne)⁻¹ : ℤ_[p]) * (s - t) =
      (p : ℤ_[p]) ^ (s - t).valuation := by
    calc (↑(PadicInt.unitCoeff hne)⁻¹ : ℤ_[p]) * (s - t)
        = ↑(PadicInt.unitCoeff hne)⁻¹ * (↑(PadicInt.unitCoeff hne) * (p : ℤ_[p]) ^ (s - t).valuation) :=
          congrArg (fun z => (↑(PadicInt.unitCoeff hne)⁻¹ : ℤ_[p]) * z) hspec
      _ = (p : ℤ_[p]) ^ (s - t).valuation := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [h2'] at h2
  have h3 : E (((p ^ (s - t).valuation : ℕ) : ℤ_[p]) * 1) = 1 := by
    rw [mul_one, Nat.cast_pow]; exact h2
  rw [isExp_map_natCast_mul p E hE] at h3
  exact hE.2.2.2 (o2_U2_root p (E 1) (hE.2.2.1 1) _ h3)

section Descent
variable {A : Type} (S : Set A) (G : Submodule ℤ_[p] (A → ℤ_[p]))

def preservesAndCongrOneModSq (L : Module.End ℤ_[p] (A → ℤ_[p])) : Prop :=
  (∀ f ∈ G, L f ∈ G) ∧ (∀ f : A → ℤ_[p], (∀ x ∈ S, f x = 0) → ∀ x ∈ S, L f x = 0) ∧
    ∀ f ∈ G, ∃ g ∈ G, ∀ x ∈ S, L f x = f x + (p : ℤ_[p]) ^ 2 * g x

variable {S G} {L : Module.End ℤ_[p] (A → ℤ_[p])}

theorem o2_aeval_mem (hL : preservesAndCongrOneModSq p S G L) (P : ℤ_[p][X]) :
    ∀ f ∈ G, aeval L P f ∈ G := by
  refine Polynomial.induction_on P ?_ ?_ ?_
  · intro a f hf
    rw [aeval_C, Module.algebraMap_end_apply]
    exact G.smul_mem a hf
  · intro P Q hP hQ f hf
    rw [map_add, LinearMap.add_apply]
    exact G.add_mem (hP f hf) (hQ f hf)
  · intro n a ih f hf
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply]
    exact ih _ (hL.1 f hf)

theorem o2_aeval_K (hL : preservesAndCongrOneModSq p S G L) (P : ℤ_[p][X]) :
    ∀ f : A → ℤ_[p], (∀ x ∈ S, f x = 0) → ∀ x ∈ S, aeval L P f x = 0 := by
  refine Polynomial.induction_on P ?_ ?_ ?_
  · intro a f hf x hx
    rw [aeval_C, Module.algebraMap_end_apply, Pi.smul_apply, hf x hx, smul_zero]
  · intro P Q hP hQ f hf x hx
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hP f hf x hx, hQ f hf x hx, add_zero]
  · intro n a ih f hf
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply]
    exact ih _ (hL.2.1 f hf)

theorem o2_aeval_congr (hL : preservesAndCongrOneModSq p S G L) (P : ℤ_[p][X]) (f g : A → ℤ_[p])
    (h : ∀ x ∈ S, f x = g x) : ∀ x ∈ S, aeval L P f x = aeval L P g x := by
  intro x hx
  have := o2_aeval_K p hL P (f - g) (fun y hy => by rw [Pi.sub_apply, h y hy, sub_self]) x hx
  rw [map_sub, Pi.sub_apply] at this
  exact sub_eq_zero.1 this

theorem o2_aeval_cong (hL : preservesAndCongrOneModSq p S G L) (P : ℤ_[p][X]) :
    ∀ f ∈ G, ∃ g ∈ G, ∀ x ∈ S, aeval L P f x = P.eval 1 * f x + (p : ℤ_[p]) ^ 2 * g x := by
  refine Polynomial.induction_on P ?_ ?_ ?_
  · intro a f _
    refine ⟨0, G.zero_mem, fun x _ => ?_⟩
    rw [aeval_C, Module.algebraMap_end_apply, Pi.smul_apply, eval_C, Pi.zero_apply, smul_eq_mul]
    ring
  · intro P Q hP hQ f hf
    obtain ⟨g1, hg1, h1⟩ := hP f hf
    obtain ⟨g2, hg2, h2⟩ := hQ f hf
    refine ⟨g1 + g2, G.add_mem hg1 hg2, fun x hx => ?_⟩
    rw [map_add, LinearMap.add_apply, Pi.add_apply, h1 x hx, h2 x hx, eval_add, Pi.add_apply]
    ring
  · intro n a ih f hf
    obtain ⟨g0, hg0, h0⟩ := hL.2.2 f hf
    obtain ⟨g1, hg1, h1⟩ := ih _ (hL.1 f hf)
    refine ⟨a • g0 + g1, G.add_mem (G.smul_mem a hg0) hg1, fun x hx => ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply, h1 x hx, h0 x hx]
    simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring

theorem o2_good_pow (hL : preservesAndCongrOneModSq p S G L) (q : ℕ) : preservesAndCongrOneModSq p S G (L ^ q) := by
  have he : L ^ q = aeval L (X ^ q : ℤ_[p][X]) := by rw [aeval_X_pow]
  rw [he]
  refine ⟨o2_aeval_mem p hL _, o2_aeval_K p hL _, fun f hf => ?_⟩
  obtain ⟨g, hg, h⟩ := o2_aeval_cong p hL (X ^ q) f hf
  refine ⟨g, hg, fun x hx => ?_⟩
  rw [h x hx]
  simp

def geomSumPolynomial (b : ℤ_[p]) : ℤ_[p][X] := ∑ i ∈ Finset.range p, X ^ i * C b ^ (p - 1 - i)

theorem o2_geom_mul (b : ℤ_[p]) : geomSumPolynomial p b * (X - C b) = X ^ p - C (b ^ p) := by
  rw [geomSumPolynomial, geom_sum₂_mul, C_pow]

theorem o2_geom_inj (hL : preservesAndCongrOneModSq p S G L) (b : ℤ_[p]) (hb : b ∈ U2 p) (f : A → ℤ_[p])
    (hf : f ∈ G) (h0 : ∀ x ∈ S, aeval L (geomSumPolynomial p b) f x = 0) : ∀ x ∈ S, f x = 0 := by
  obtain ⟨t, ht⟩ := o2_geom_one p b hb
  have hev : (geomSumPolynomial p b).eval 1 = p + (p : ℤ_[p]) ^ 2 * t := by
    rw [← ht, geomSumPolynomial]
    simp [eval_finsetSum]
  have key : ∀ N : ℕ, ∃ ρ ∈ G, ∀ x ∈ S, f x = (p : ℤ_[p]) ^ N * ρ x := by
    intro N
    induction N with
    | zero => exact ⟨f, hf, fun x _ => by simp⟩
    | succ N ih =>
      obtain ⟨ρ, hρ, hfρ⟩ := ih
      have h1 : ∀ x ∈ S, aeval L (geomSumPolynomial p b) ρ x = 0 := by
        intro x hx
        have := o2_aeval_congr p hL (geomSumPolynomial p b) f (((p : ℤ_[p]) ^ N) • ρ)
          (fun y hy => by rw [hfρ y hy, Pi.smul_apply, smul_eq_mul]) x hx
        rw [h0 x hx, map_smul, Pi.smul_apply, smul_eq_mul] at this
        rcases mul_eq_zero.1 this.symm with h | h
        · exact absurd h (pow_ne_zero _ (o2_p_ne_zero p))
        · exact h
      obtain ⟨g, hg, hcg⟩ := o2_aeval_cong p hL (geomSumPolynomial p b) ρ hρ
      refine ⟨-(t • ρ + g), G.neg_mem (G.add_mem (G.smul_mem t hρ) hg), fun x hx => ?_⟩
      have h2 := hcg x hx
      rw [h1 x hx, hev] at h2
      have h3 : (p : ℤ_[p]) * (ρ x + p * (t * ρ x + g x)) = 0 := by linear_combination -h2
      have h4 : ρ x = -(p * (t * ρ x + g x)) := by
        rcases mul_eq_zero.1 h3 with h | h
        · exact absurd h (o2_p_ne_zero p)
        · linear_combination h
      rw [hfρ x hx, h4]
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  intro x hx
  refine o2_eq_zero_of_dvd p _ fun N => ?_
  obtain ⟨ρ, _, hρ⟩ := key N
  exact ⟨ρ x, hρ x hx⟩

theorem aeval_prod_X_sub_C_eq_zero_of_X_pow_sub_C (hL : preservesAndCongrOneModSq p S G L) (W : Finset ℤ_[p]) (b : ℤ_[p] → ℤ_[p])
    (hb : ∀ w ∈ W, b w ∈ U2 p) :
    ∀ f ∈ G, (∀ x ∈ S, aeval L (∏ w ∈ W, (X ^ p - C (b w ^ p))) f x = 0) →
      ∀ x ∈ S, aeval L (∏ w ∈ W, (X - C (b w))) f x = 0 := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    intro f _ h x hx
    simpa using h x hx
  | insert a s ha ih =>
    intro f hf h
    have hbs : ∀ w ∈ s, b w ∈ U2 p := fun w hw => hb w (Finset.mem_insert_of_mem hw)
    have hba : b a ∈ U2 p := hb a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha] at h ⊢
    have hpoly : (X ^ p - C (b a ^ p)) * ∏ w ∈ s, (X ^ p - C (b w ^ p)) =
        geomSumPolynomial p (b a) * ((∏ w ∈ s, (X ^ p - C (b w ^ p))) * (X - C (b a))) := by
      rw [← o2_geom_mul]
      ring
    rw [hpoly, map_mul, Module.End.mul_apply] at h
    have hf1 : aeval L (X - C (b a)) f ∈ G := o2_aeval_mem p hL _ f hf
    have h2 := o2_geom_inj p hL (b a) hba _ (o2_aeval_mem p hL _ f hf) h
    rw [map_mul, Module.End.mul_apply] at h2
    have h3 := ih hbs _ hf1 h2
    intro x hx
    rw [mul_comm, map_mul, Module.End.mul_apply]
    exact h3 x hx

theorem o2_step' (hL : preservesAndCongrOneModSq p S G L) (W : Finset ℤ_[p]) (b : ℤ_[p] → ℤ_[p])
    (hb : ∀ w ∈ W, b w ∈ U2 p) (f : A → ℤ_[p]) (hf : f ∈ G)
    (h : ∀ x ∈ S, aeval (L ^ p) (∏ w ∈ W, (X - C (b w ^ p))) f x = 0) :
    ∀ x ∈ S, aeval L (∏ w ∈ W, (X - C (b w))) f x = 0 := by
  refine aeval_prod_X_sub_C_eq_zero_of_X_pow_sub_C p hL W b hb f hf fun x hx => ?_
  have hc : aeval (L ^ p) (∏ w ∈ W, (X - C (b w ^ p))) =
      aeval L (∏ w ∈ W, (X ^ p - C (b w ^ p))) := by
    have e1 : (∏ w ∈ W, (X ^ p - C (b w ^ p)) : ℤ_[p][X]) =
        (∏ w ∈ W, (X - C (b w ^ p))).comp (X ^ p) := by
      rw [Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [sub_comp, X_comp, C_comp]
    rw [e1, aeval_comp, aeval_X_pow]
  rw [← hc]
  exact h x hx

theorem o2_desc (hL : preservesAndCongrOneModSq p S G L) (W : Finset ℤ_[p]) (e : ℕ) :
    ∀ b : ℤ_[p] → ℤ_[p], (∀ w ∈ W, b w ∈ U2 p) → ∀ f ∈ G,
      (∀ x ∈ S, aeval (L ^ p ^ e) (∏ w ∈ W, (X - C (b w ^ p ^ e))) f x = 0) →
      ∀ x ∈ S, aeval L (∏ w ∈ W, (X - C (b w))) f x = 0 := by
  induction e with
  | zero =>
    intro b _ f _ h
    simpa using h
  | succ e ih =>
    intro b hb f hf h
    refine ih b hb f hf ?_
    have hb' : ∀ w ∈ W, b w ^ p ^ e ∈ U2 p := fun w hw => o2_U2_pow p _ (hb w hw) _
    refine o2_step' p (o2_good_pow p hL _) W (fun w => b w ^ p ^ e) hb' f hf ?_
    intro x hx
    have := h x hx
    simp only [pow_succ, pow_mul] at this ⊢
    exact this

end Descent

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def padicIntHomsSubmodule (U : Subgroup F) : Submodule ℤ_[p] (F → ℤ_[p]) where
  carrier := {f | IsHom p U f}
  add_mem' := fun {a b} ha hb => weightEnd_isHom_add p U a b ha hb
  zero_mem' := ⟨continuousOn_const, fun x _ y _ => by simp⟩
  smul_mem' := fun c f hf => weightEnd_isHom_smul p U c f hf

theorem levelCrossedHom_add_smul {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]} {n : ℕ}
    {c c' : F → levelGroupRing p h n} (hcr : isContinuousCrossedHom p V π n c) (hcr' : isContinuousCrossedHom p V π n c') (a : ℤ_[p]) :
    isContinuousCrossedHom p V π n (fun y => c y + a • c' y) := by
  refine ⟨fun q => ?_, fun x hx y hy => ?_⟩
  · simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    exact (hcr.1 q).add (continuousOn_const.mul (hcr'.1 q))
  · simp only
    rw [hcr.2 x hx y hy, hcr'.2 x hx y hy, smul_add, mul_add, mul_smul_comm]
    abel

end Group

theorem killingPolynomialOfPresentation_holds (_hL : levelSubgroupIsKernel p) (_hS : crossedHomsLevelHomsCorrespondence p) : killingPolynomialOfPresentation p := by
  classical
  intro F _ _ _ _ _ _ φ E m hCA V hV hPS
  obtain ⟨⟨hφc, _, hE, _, hSS⟩, _⟩ := hCA
  obtain ⟨h, π, r, x, hc, _, k, hk⟩ := hPS
  refine ⟨k, fun n => ?_⟩
  obtain ⟨hkeep, htriv, Z, Ψ, hZ1, hZ2, hU, hsat, hcomp, hΨ, _, hpow⟩ := hk n
  refine ⟨hkeep, ?_⟩
  set T : MulAut F := φ ^ p ^ (n + k) with hTdef
  have hsub : ∀ a, a ∈ levelKernelSubgroup p hc n ↔ a ∈ NN p n V := fun a => Iff.rfl
  have hTNN : ∀ y, T y ∈ NN p n V ↔ y ∈ NN p n V := by
    intro y
    constructor
    · intro hy
      have hyV : y ∈ V := (hkeep y).1 hy.1
      have ht := htriv y hyV
      have : T y * (y⁻¹ * T y)⁻¹ = y := by group
      rw [← this, ← hsub]
      exact (levelKernelSubgroup p hc n).mul_mem hy ((levelKernelSubgroup p hc n).inv_mem ht)
    · intro hy
      have ht := htriv y hy.1
      have : y * (y⁻¹ * T y) = T y := by group
      rw [← this, ← hsub]
      exact (levelKernelSubgroup p hc n).mul_mem hy ht
  have hNSset : (LevelKernelClosure p n V : Set F) = NN p n V := coe_NS_eq_NN p hc n
  have hNSopen : IsOpen (LevelKernelClosure p n V : Set F) := hNSset ▸ lev_isOpen p hV hc n
  have hTc : Continuous T := continuous_mulAut_pow₄ φ hφc _
  have hTkeep : Keeps T (LevelKernelClosure p n V) := by
    intro y
    rw [mem_NS_iff_mem_NN p hc, mem_NS_iff_mem_NN p hc]
    exact hTNN y
  have hcong : ∀ lam, IsHom p (LevelKernelClosure p n V) lam → ∃ mu, IsHom p (LevelKernelClosure p n V) mu ∧
      ∀ y ∈ NN p n V, lam (T y) = lam y + (p : ℤ_[p]) ^ 2 * mu y := by
    intro lam hlam
    obtain ⟨c, hcr, hcl⟩ := exists_crossedHom_zeroCoeff_eq p hV hc n lam hlam
    obtain ⟨w, hw⟩ := hpow 0 (crossedHomCoords p x c)
    simp only [pow_zero, pow_one, zero_add] at hw
    have hcT := hcomp c hcr
    rw [hΨ c hcr] at hw
    have hwZ2 : ((p : ℤ_[p]) ^ 2) • w ∈ Z := by
      rw [← hw]
      exact Z.sub_mem (hZ1 _ hcT) (hZ1 _ hcr)
    have hwZ : w ∈ Z := by
      refine hsat w (hsat _ ?_)
      rw [smul_smul, ← pow_two]
      exact hwZ2
    obtain ⟨c', hcr', hc'⟩ := hZ2 w hwZ
    have hcr2 := levelCrossedHom_add_smul p hcr hcr' ((p : ℤ_[p]) ^ 2)
    have hcrd : crossedHomCoords p x (fun y => c (T y)) =
        crossedHomCoords p x (fun y => c y + ((p : ℤ_[p]) ^ 2) • c' y) := by
      have : crossedHomCoords p x (fun y => c (T y)) = crossedHomCoords p x c + ((p : ℤ_[p]) ^ 2) • w := by
        rw [← hw]; abel
      rw [this, ← hc']
      rfl
    have hagree := hU _ _ hcT hcr2 hcrd
    refine ⟨crossedHomZeroCoeff p c', sh_isHom p hc n c' hcr', fun y hy => ?_⟩
    rw [← hcl y hy, ← hcl (T y) ((hTNN y).2 hy)]
    simp only [crossedHomZeroCoeff]
    rw [hagree y hy.1, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  have hGood : preservesAndCongrOneModSq p (NN p n V) (padicIntHomsSubmodule p (LevelKernelClosure p n V))
      (LinearMap.funLeft ℤ_[p] ℤ_[p] T) := by
    refine ⟨fun f hf => isHom_funLeft p T hTc _ hTkeep f hf, fun f hf y hy => ?_,
      fun f hf => ?_⟩
    · exact hf (T y) ((hTNN y).2 hy)
    · obtain ⟨mu, hmu, hm⟩ := hcong f hf
      exact ⟨mu, hmu, hm⟩
  obtain ⟨j, W, hKill⟩ := hSS (LevelKernelClosure p n V) hNSopen
  have hKill' := (kills_level_add p φ hφc E hE _ j W hKill (n + k)).2
  have hφpow : (φ ^ p ^ (j + (n + k)) : MulAut F) = T ^ p ^ j := by
    rw [hTdef, ← pow_mul, ← pow_add, add_comm j]
  have hEw : ∀ w, E ((p : ℤ_[p]) ^ (j + (n + k)) * w) = E ((p : ℤ_[p]) ^ (n + k) * w) ^ p ^ j := by
    intro w
    rw [← isExp_map_natCast_mul p E hE (p ^ j)]
    congr 1
    push_cast
    ring
  have hmain : ∀ lam, IsHom p (LevelKernelClosure p n V) lam → ∀ y ∈ NN p n V,
      aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] T : Module.End ℤ_[p] (F → ℤ_[p]))
        (∏ w ∈ W, (X - C (E ((p : ℤ_[p]) ^ (n + k) * w)))) lam y = 0 := by
    intro lam hlam
    refine o2_desc p hGood W j (fun w => E ((p : ℤ_[p]) ^ (n + k) * w))
      (fun w _ => hE.2.2.1 _) lam hlam ?_
    intro y hy
    have := hKill' lam hlam y ((mem_NS_iff_mem_NN p hc n y).2 hy)
    rw [hφpow, funLeft_mulAut_pow] at this
    have hprod : (∏ w ∈ W, (X - C (E ((p : ℤ_[p]) ^ (j + (n + k)) * w)))) =
        ∏ w ∈ W, (X - C (E ((p : ℤ_[p]) ^ (n + k) * w) ^ p ^ j)) :=
      Finset.prod_congr rfl fun w _ => by rw [hEw]
    rw [hprod] at this
    exact this
  refine ⟨W.image fun w => E ((p : ℤ_[p]) ^ (n + k) * w), ?_, ?_⟩
  · intro v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hv
    exact hE.2.2.1 _
  · intro lam hlam y hy
    rw [Finset.prod_image]
    · exact hmain lam hlam y hy
    · intro w1 _ w2 _ hw
      have := o2_E_inj p E hE _ _ hw
      exact mul_left_cancel₀ (pow_ne_zero _ (o2_p_ne_zero p)) this

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
