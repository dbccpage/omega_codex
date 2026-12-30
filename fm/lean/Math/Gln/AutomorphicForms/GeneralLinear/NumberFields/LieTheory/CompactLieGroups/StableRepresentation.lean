import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.CartanHighestWeightTheorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.ActionOnSimpleRoots

open Matrix Function Complex
open ModelCorollaries.Statement (Rep)
open GaussianFoundations.Lie (IsLie Exp Ad)
open Subgroup (center)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.StableP

section
variable {l : ℕ} {C V : Type} [CommMonoid C] [AddCommMonoid V]
theorem rel_nsmul_pow {T : V → C → Prop} (h0 : T 0 1) (add : ∀ x χ y ψ, T x χ → T y ψ → T (x + y) (χ * ψ)) {x χ} (h : T x χ) (n : ℕ) : T (n • x) (χ ^ n) := by
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [succ_nsmul, pow_succ]; exact add _ _ _ _ ih h

theorem core {T : (Fin l → ℝ) → C → Prop} (p : Fin l → (Fin l → ℝ) →+ ℝ) (h0 : T 0 1) (add : ∀ x χ y ψ, T x χ → T y ψ → T (x + y) (χ * ψ))
    (nn : ∀ x i, T x 1 → 0 ≤ p i x) (low : ∀ x i, T x 1 → 0 < p i x → T (x + x - Pi.single i 1) 1) (rich : ∀ i, ∃ x, T x 1 ∧ 0 < p i x) {x χ} (h : T x χ) :
    ∃ y, T y χ ∧ ∀ σ : Equiv.Perm (Fin l), (∀ x, T x 1 → T (x ∘ σ) 1) → (∀ i, ∃ n : ℤ, x (σ i) - x i = n) → y ∘ σ = y := by
  have sm {ι : Type} [Fintype ι] (f : ι → Fin l → ℝ) (k : ∀ a, T (f a) 1) : T (∑ a, f a) 1 ∧ ∀ i a, 0 < p i (f a) → 0 < p i (∑ a, f a) :=
    ⟨Finset.sum_induction _ (T · 1) (fun a b u v => by simpa using add _ _ _ _ u v) h0 fun a _ => k a, fun i a q => by
      rw [map_sum]; exact Finset.sum_pos' (fun b _ => nn _ i (k b)) ⟨a, Finset.mem_univ a, q⟩⟩
  choose w w1 wp using rich
  obtain ⟨z1, zp⟩ := sm w w1
  replace zp := fun i => zp i i (wp i)
  generalize ∑ a, w a = z at z1 zp
  let S : Submonoid (Equiv.Perm (Fin l)) := ⟨⟨{σ | ∀ x, T x 1 → T (x ∘ σ) 1}, fun a b x k => b _ (a x k)⟩, fun x k => k⟩
  obtain ⟨m1, mp⟩ := sm (fun σ : S => z ∘ σ.1) fun σ => σ.2 z z1
  replace mp := fun i => mp i 1 (zp i)
  have mi (τ : S) (k) : (∑ σ : S, z ∘ σ.1) (τ.1 k) = (∑ σ : S, z ∘ σ.1) k := by
    simp only [Finset.sum_apply]
    exact (Finite.injective_iff_bijective.1 (mul_left_injective τ)).sum_comp fun σ : S => z (σ.1 k)
  generalize ∑ σ : S, z ∘ σ.1 = m at m1 mp mi
  obtain ⟨c, hc⟩ := (Set.finite_range fun i => ⌊x i⌋).bddBelow
  have : ∀ i, ∃ n : ℕ, (n : ℤ) = ⌊x i⌋ - c := fun i => ⟨_, Int.toNat_of_nonneg (sub_nonneg.2 (hc ⟨i, rfl⟩))⟩
  choose n hn using this
  have := add _ _ _ _ h (sm (fun i => n i • (m + m - Pi.single i 1)) fun i => by simpa using rel_nsmul_pow h0 add (low m i m1 (mp i)) (n i)).1
  refine ⟨_, by simpa only [mul_one] using this, fun σ s u => funext fun k => ?_⟩
  have e (k) : (x + ∑ i, n i • (m + m - Pi.single i (1 : ℝ) : Fin l → ℝ)) k = Int.fract (x k) + c + (∑ i, n i : ℝ) * (2 * m k) := by
    have : (n k : ℝ) = ⌊x k⌋ - c := by exact_mod_cast hn k
    rw [Int.fract]
    simp [Finset.sum_apply, mul_sub, Pi.single_apply, Finset.sum_mul, two_mul, this, -Int.self_sub_floor, -smul_add, mul_add, Finset.sum_add_distrib]; ring
  rw [Function.comp, e, e, mi ⟨σ, s⟩, Int.fract_eq_fract.2 (u k)]
end

variable {d r : ℕ}
theorem smul_inj (p : 0 < d) {a b : ℂ} (h : a • (1 : Mat d) = b • 1) : a = b := by simpa using congrFun (congrFun h ⟨0, p⟩) ⟨0, p⟩
theorem unit (p : 0 < d) {U : unitaryGroup (Fin d) ℂ} {c : ℂ} (h : U.1 = c • 1) : ‖c‖ = 1 := by
  have : U.1ᴴ * U.1 = 1 := U.2.1
  rw [h, conjTranspose_smul, smul_mul_smul_comm, conjTranspose_one, one_mul] at this
  have := smul_inj p (this.trans (one_smul _ _).symm)
  rw [Complex.star_def, Complex.conj_mul'] at this
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [one_pow]; exact_mod_cast this)

variable {K : Cpt} {ρ : Rep K d}
theorem cen (i : IrrOn Set.univ ρ) : ∃ χ, HasCen ρ χ := by
  have (z : center K) : ∃ c : ℂ, (ρ z).1 = c • 1 := i.2 _ fun g _ => by
    show _ = _
    rw [← val_mul, ← val_mul, Subgroup.mem_center_iff.1 z.2]
  choose c hc using this
  exact ⟨MonoidHom.mk' (fun z => ⟨c z, mem_sphere_zero_iff_norm.2 (unit i.1 (hc z))⟩) fun a b => Circle.ext (smul_inj i.1 (by
    show c (a * b) • _ = (c a * c b) • _
    rw [← hc, Subgroup.coe_mul, val_mul, hc, hc, smul_mul_smul_comm, one_mul])), i, hc⟩
theorem cont {χ} (h : HasCen ρ χ) : Continuous χ := by
  refine continuous_induced_rng.2 ?_
  convert ((continuous_mats ρ).comp continuous_subtype_val).matrix_elem ⟨0, h.1.1⟩ ⟨0, h.1.1⟩ using 2 with z
  simp [h.2]; rfl
theorem fin (p : Der K = ⊤) {χ} (h : HasCen ρ χ) : χ ^ d = 1 := MonoidHom.ext fun z => Circle.ext (by simpa [h.2] using ChamberP.det_one p ρ z)
theorem irr_comp {K' : Cpt} (i : IrrOn Set.univ ρ) (b : K' →ₜ* K) (s : Surjective b) : IrrOn Set.univ (ρ.comp b) :=
  ⟨i.1, fun M c => i.2 M fun g _ => by obtain ⟨x, rfl⟩ := s g; exact c x trivial⟩

variable [IsLie K] [ConnectedSpace K] {j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra K} {H : RealCoordinateSpace₂ r} (P : Pin j H)
open McMullenTheorem₂
theorem move (h21 : St_top) (i : IrrOn Set.univ ρ) (b : K →ₜ* K) (s : Surjective b) (β : RealCoordinateSpace₂ r ≃ₗ[ℝ] RealCoordinateSpace₂ r) (σ : Equiv.Perm (Fin P.l))
    (e : ∀ Z, b (Exp (j Z)) = Exp (j (β Z))) (a : ∀ i Z, P.a (σ i) (β Z) = P.a i Z) {μ v} (hv : High (HermitianGenerator ρ ∘ j) (P.e ρ) μ v) :
    ∃ w, High (HermitianGenerator (ρ.comp b) ∘ j) (P.e (ρ.comp b)) (μ ∘ₗ β.toLinearMap) w := by
  have q (Z) : HermitianGenerator (ρ.comp b) (j Z) = HermitianGenerator ρ (j (β Z)) := by
    rw [hermitianGenerator_comp, (GaussianFoundations.Lie.differential_eq_iff (Z := j (β Z)) _ _).2 fun t => by rw [← map_smul, ← map_smul, ← map_smul]; exact e _]
  obtain ⟨ν, w, hw⟩ := (h21 K r j H P d (ρ.comp b)).2.1 i.1
  have A := (((h21 K r j H P d _).2.2 ν w hw).2 (irr_top (irr_comp i b s))).2.2 (μ ∘ₗ β.toLinearMap)
    (ne_bot_of_mem (mem_weightSpace_iff_mulVec.2 fun Z => by rw [Function.comp, q]; exact mem_weightSpace_iff_mulVec.1 hv.2.1 _) hv.1)
  have B := (((h21 K r j H P d ρ).2.2 μ v hv).2 (irr_top i)).2.2 (ν ∘ₗ β.symm.toLinearMap)
    (ne_bot_of_mem (mem_weightSpace_iff_mulVec.2 fun Z => by simpa [q] using mem_weightSpace_iff_mulVec.1 hw.2.1 (β.symm Z)) hw.1)
  have C : cone P.a ≤ (cone P.a).comap β.dualMap := AddSubmonoid.closure_le.2 (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨k, rfl⟩ := σ.surjective k
    exact AddSubmonoid.subset_closure ⟨k, LinearMap.ext fun Z => (a k Z).symm⟩)
  obtain rfl := eq_of_cones (fun i => (P.pos i).1) (fun i => (P.pos i).1) A (by convert AddSubmonoid.mem_comap.1 (C B) using 1; ext; simp)
  exact ⟨w, hw⟩

theorem val (h24 : St_inner) (i : Fin P.l) : ∃ z : center K, ∀ (d : ℕ) (ρ : Rep K d) χ x v, HasCen ρ χ →
    High (HermitianGenerator ρ ∘ j) (P.e ρ) (Fintype.linearCombination ℝ P.a x) v → (χ z : ℂ) = exp (x i * (2 * Real.pi * I)) := by
  obtain ⟨Z, hZ⟩ := ActP.solve P.indep (Pi.single i (2 * Real.pi))
  have := (h24.1 K r j H P).1 Z fun k => by
    rw [hZ, Pi.single_apply]; split_ifs <;> simp
  refine ⟨⟨Exp (j Z), GaussianFoundations.Lie.mem_center_iff_Ad.2 fun X => by rw [this]; rfl⟩, fun d ρ χ x v c hv => smul_left_injective ℂ hv.1 ?_⟩
  have := congrArg (· *ᵥ v) (c.2 ⟨Exp (j Z), GaussianFoundations.Lie.mem_center_iff_Ad.2 fun X => by rw [this]; rfl⟩)
  simp only [smul_mulVec, one_mulVec] at this
  refine this.symm.trans ?_
  rw [rep_Exp]
  refine CompactLieGroupWeights.exp_mulVec ?_
  rw [smul_mulVec, show HermitianGenerator ρ (j Z) *ᵥ v = _ from mem_weightSpace_iff_mulVec.1 hv.2.1 Z, smul_smul]
  congr 1
  simp [Fintype.linearCombination_apply, hZ, Pi.single_apply]; ring

end StableP
open StableP
theorem s_stable (h19 : St_roots) (h20 : St_pin) (h21 : St_top) (h23 : SatoTateAuxiliaryProperty) (h24 : St_inner) (h44 : St_dual) (h53 : St_chamber) (h56 : St_cartan) : St_stable := by
  intro K _ χ p c
  have := p.1
  obtain ⟨r, j, H, R⟩ := (h19 K).1
  obtain ⟨n, π, f⟩ := exists_faithful K
  obtain ⟨P, -⟩ := h20 K r n j H π f R
  obtain ⟨t0, ta, tl, tu⟩ := h56 K r j H P this
  obtain ⟨sp, ch⟩ := h53 K r j H P p
  let W := Fintype.linearCombination ℝ P.a
  have Ws : Surjective W := LinearMap.range_eq_top.1 ((Fintype.range_linearCombination _ _).trans sp)
  let T (x : Fin P.l → ℝ) (χ : CircleCharacters (center K)) := ∃ (d : ℕ) (ρ : Rep K d) (v : Fin d → ℂ), HasCen ρ χ ∧ High (HermitianGenerator ρ ∘ j) (P.e ρ) (W x) v
  have T0 : T 0 1 := by simpa only [T, map_zero] using t0
  have Ta x χ y ψ (a : T x χ) (b : T y ψ) : T (x + y) (χ * ψ) := by simpa only [T, map_add] using ta _ _ _ _ a b
  have Tf {x χ} (a : T x χ) : ∃ N, χ ^ (N + 1) = 1 := by
    obtain ⟨d, ρ, v, a, -⟩ := a
    exact ⟨d - 1, by rw [Nat.sub_add_cancel a.1.1, fin p.2 a]⟩
  let Y : Subgroup (CircleCharacters (center K)) := ⟨⟨⟨{χ | ∃ x, T x χ}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, Ta _ _ _ _ a b⟩⟩, _, T0⟩, fun ⟨_, a⟩ => by
    obtain ⟨N, e⟩ := Tf a
    rw [← eq_inv_of_mul_eq_one_left ((pow_succ _ _).symm.trans e)]
    exact ⟨_, rel_nsmul_pow T0 Ta a N⟩⟩
  obtain ⟨x, hx⟩ : χ ∈ Y := (h44 (K.sub _ GaussianFoundations.Lie.isClosed_center) Y fun y ⟨_, _, _, _, a, _⟩ => cont a).2 (fun a k => by
    obtain ⟨κ, _, d, σ, i, e⟩ := CharP.sum_irr (isCh_tr_rep π)
    refine Subtype.ext (f ((mem_continuousHomKer_iff.1 ((mem_ker_iff_trace_eq_dim π _).2 ?_)).trans (map_one π).symm))
    rw [← tr_one π, e, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨y, hy⟩ := cen (i s)
    obtain ⟨μ, v, hv⟩ := (h21 K r j H P _ (σ s)).2.1 (i s).1
    obtain ⟨x, rfl⟩ := Ws μ
    rw [tr, tr, hy.2 a, k y ⟨x, _, _, v, hy, hv⟩]; simp) χ c
  obtain ⟨y, ⟨d, ρ, v, a, hv⟩, inv⟩ := core (T := T) (fun i => (LinearMap.applyₗ (P.h i) ∘ₗ W).toAddMonoidHom) T0 Ta (fun x i a => (tl _ _ i a).1)
    (fun x i a q => by simpa [T, W] using (tl _ _ i a).2 q) (fun i => by
      obtain ⟨d, ρ, μ, v, ir, hv, -, n⟩ := (h23 K r j H P).2 i
      obtain ⟨x, rfl⟩ := Ws μ
      obtain ⟨y, hy⟩ := cen ir
      have a : T x y := ⟨_, _, v, hy, hv⟩
      obtain ⟨N, e⟩ := Tf a
      refine ⟨_, e ▸ rel_nsmul_pow T0 Ta a (N + 1), ?_⟩
      rw [map_nsmul]
      exact nsmul_pos ((tl _ _ i a).1.lt_of_ne n.symm) N.succ_ne_zero) hx
  refine ⟨d, ρ, a, fun b fx => ?_⟩
  obtain ⟨u, β, σ, e, q, -⟩ := ch b
  let b' : K →ₜ* K := ⟨(MulAut.conj u).toMonoidHom.comp b.toMulEquiv.toMonoidHom, (IsTopologicalGroup.continuous_conj u).comp b.continuous⟩
  have s : Surjective b' := (MulAut.conj u).surjective.comp b.surjective
  have Wβ x : W x ∘ₗ β.toLinearMap = W (x ∘ σ) := LinearMap.ext fun Z => by
    simp [W, Fintype.linearCombination_apply, ← Equiv.sum_comp σ fun i => x i * P.a i (β Z), q]
  have mv x ψ (k : ∀ z z' : center K, z'.1 = b z → ψ z' = ψ z) (a : T x ψ) : T (x ∘ σ) ψ := by
    obtain ⟨d, ρ, v, a, hv⟩ := a
    obtain ⟨w, hw⟩ := move P h21 a.1 b' s β σ e q hv
    refine ⟨d, _, w, ⟨irr_comp a.1 b' s, fun z => ?_⟩, Wβ x ▸ hw⟩
    have m : b z ∈ center K := Subgroup.mem_center_iff.2 fun g => by
      obtain ⟨g, rfl⟩ := b.surjective g
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 z.2]
    rw [← k z ⟨_, m⟩ rfl, ← a.2]
    show (ρ (u * b z * u⁻¹)).1 = _
    rw [Subgroup.mem_center_iff.1 m, mul_inv_cancel_right]
  have yi := inv σ (fun x => mv x 1 fun _ _ _ => rfl) fun i => by
    obtain ⟨z, hz⟩ := val P h24 i
    obtain ⟨_, _, _, a', hv'⟩ := mv x χ fx hx
    obtain ⟨_, _, _, a, hv⟩ := hx
    obtain ⟨n, e⟩ := exp_eq_exp_iff_exists_int.1 ((hz _ _ _ _ _ a' hv').symm.trans (hz _ _ _ _ _ a hv))
    rw [← add_mul, mul_left_inj' two_pi_I_ne_zero] at e
    exact ⟨n, sub_eq_iff_eq_add'.2 (by exact_mod_cast e)⟩
  obtain ⟨w, hw⟩ := move P h21 a.1 b' s β σ e q hv
  rw [Wβ, yi] at hw
  refine .trans (funext fun g => ?_) (tu _ _ _ _ _ _ _ (irr_comp a.1 b' s) a.1 hw hv)
  exact ((isCh_tr_rep ρ).conj u (b g)).symm

end GeneralLinearForms.Unique
