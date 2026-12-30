import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Fields
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.FrobeniusPolynomials
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs
noncomputable section
namespace ArtinSoluble.G.Base
open R Matrix Polynomial Setting.PointWeights

variable {p : ℕ} [Fact p.Prime] {D : Setting p} (C : Ctx D) {w v : Place p} {j k : ZMod p} {g : 𝔾 p}

theorem two_ne : (2 : C.κ) ≠ 0 := Ring.two_ne_zero ((ringChar.eq _ p).trans_ne (Nine.odd D))

theorem bar_injective : Function.Injective C.bar := RingHom.lift_injective_of_ker_le_ideal _ _ fun a => (C.red_algebraMap a).1

def θ : D.W →* C.κˣ := (Units.map (C.bar.comp C.X.axis₀).toMonoidHom).comp D.θ₀

theorem xi_eq : C.xi j g = θ C (D.ξ j g) := rfl

theorem θ_injective : Function.Injective (θ C) := fun _ _ h =>
  D.θ₀_injective (Units.ext (Nine.axis₀_injective C.X (bar_injective C (congrArg Units.val h))))

theorem V_bar (g : D.GK) : (C.X.V g).map C.bar = D.V (θ C) g := by rw [θ, ← D.V_map]; rfl

def rt (w : Place p) : C.κˣ := Units.map C.red.toMonoidHom (C.root w)

abbrev mk (w : Place p) : Marked p := ⟨w, C.τ w, C.φ w⟩

abbrev fr (w : Place p) : D.GK := ArtinSoluble.Lines.inK D.K (C.φ w)

theorem coe_fr (h : Line D w) : (fr C w : 𝔾 p) = C.φ w := by rw [fr, ArtinSoluble.Lines.inK_of_mem (C.isDeep h).isFrob.mem]

theorem φ_mem (h : Line D w) : C.φ w ∈ D.K := (C.isDeep h).isFrob.mem

theorem isFrob_fr (h : Line D w) : w.IsFrob D.K (fr C w) := coe_fr C h ▸ (C.isDeep h).isFrob

@[simp] theorem deg_self (L : LimitField p) (w : Place p) : deg L L w = 1 := Subgroup.relIndex_eq_one.mpr inf_le_right

@[simp] theorem mark_K (w : Place p) : C.mark D.K w = mk C w := by simp [Ctx.mark]

theorem notMem_exceptionalPlaces_of_line (h : Line D w) : w ∉ D.pR := fun e => e.elim h.deep.1.not_mem_pPlaces h.notMem

theorem I_le (h : Line D w) : w.I ≤ D.K := fun x hx => D.K_fixed x (h.deep.1.toAbsoluteGalois_eq_one_of_mem_inertia hx)

theorem frob_K1 {φ ψ : 𝔾 p} (h : w.IsFrob D.K φ) (h' : w.IsFrob D.K ψ) : φ⁻¹ * ψ ∈ D.K1 := 
  D.K1_unram w (And.imp_right (D.K_le_F ·) (h.isFrob_iff.mp h'))

theorem φ_sq (h : Line D w) : C.φ w * C.φ w ∈ D.K1 := by
  have hK := φ_mem C h
  obtain a | a : C.φ w ∈ D.K1 ∨ D.ω (C.φ w) = -1 := by
    rcases h.kind with ⟨q, g, hg, rfl⟩ | ⟨-, φ, hφ, a | a⟩
    · rw [C.φ_smul (probe_line_and_inert q .K).1 g (D.setting_le_conjugationFixedField hg), C.frob_testPrime]; exact .inl (D.conj_mem_K1 (D.K_le_F hg) q.φ_mem_K1)
    · exact .inl (by simpa using mul_mem a.1 (frob_K1 hφ (C.isDeep h).isFrob))
    · have := (D.mem_Kω.mp (D.K1_le_Kω (frob_K1 hφ (C.isDeep h).isFrob))).2
      rw [map_mul, map_inv, inv_mul_eq_one] at this
      exact .inr (this.symm.trans a.1)
  · exact mul_mem a a
  · exact D.mem_K1.mpr ⟨D.mem_Kω.mpr ⟨mul_mem hK hK, by simp [a]⟩, by simp [D.rot_mul _ (D.K_le_F hK) _ (D.K_le_F hK), a]⟩

structure IsIdx (w : Place p) (j : ZMod p) : Prop where
  act : D.act (C.φ w) j = j
  val : θ C (D.ξ j (C.φ w)) = rt C w
  sq : ∀ k, θ C (D.ξ k (C.φ w * C.φ w)) = rt C w ^ 2 ↔ k = j

theorem exists_idx (h : Line D w) : ∃ j, IsIdx C w j := by
  obtain ⟨α, hα, h0, hs⟩ := C.root_spec h
  have hK := φ_mem C h
  replace h0 : C.red (α 0) = rt C w := congrArg _ h0
  have hdet : ∀ x : C.κ, (1 - x • D.V (θ C) (fr C w)).det = ∏ i, (1 - C.red (α i) * x) := fun x => by
    rw [← V_bar, ← Amitsur.eval₂_charpolyRev, ← C.I.laws.H_axis w (notMem_exceptionalPlaces_of_line h) _ (isFrob_fr C h), eval₂_map,
      show C.bar.comp (Ideal.Quotient.mk C.X.𝔓) = C.red.comp (algebraMap _ _) from rfl, ← eval₂_map, hα, eval₂_finset_prod]
    simp
  have hpoly : ∏ k, (1 - .C (θ C (D.ξ k (C.φ w * C.φ w))).1 * X) = ∏ i, (1 - .C (C.red (α i) ^ 2) * X : C.κ[X]) := by
    refine Polynomial.funext fun y => ?_
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_eq_mul_self y
    have := congrArg₂ (· * ·) (hdet x) (hdet (-x))
    rw [← det_mul, show (1 - x • D.V (θ C) (fr C w)) * (1 - (-x) • D.V (θ C) (fr C w)) = 1 - (x * x) • D.V (θ C) (fr C w * fr C w) by
        simp [sub_mul, mul_add, smul_sub, smul_smul],
      D.V_K1 _ (by simpa [coe_fr C h] using φ_sq C h), ← diagonal_smul, ← diagonal_one, diagonal_sub, det_diagonal,
      ← Finset.prod_mul_distrib] at this
    simp only [eval_prod]
    convert this using 2 <;> simp [coe_fr C h] <;> ring
  have hz : ∀ a : C.κ, (1 - .C a * X : C.κ[X]).eval ((rt C w : C.κ) ^ 2)⁻¹ = 0 ↔ a = rt C w ^ 2 := fun a => by
    rw [eval_sub, eval_one, eval_C_mul, eval_X, sub_eq_zero, eq_comm, mul_inv_eq_one₀ (by simp)]
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp ((eval_prod _ _ _).symm.trans ((congrArg (eval _) hpoly).trans
    ((eval_prod _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ 0) ((hz _).mpr (by rw [h0]))))))
  rw [hz] at hj
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod p)), hj, h0] at hpoly
  replace hpoly := congrArg (eval ((rt C w : C.κ) ^ 2)⁻¹) (mul_left_cancel₀ (fun e => by simpa using congrArg (eval 0) e) hpoly)
  replace hj : θ C (D.ξ j (C.φ w * C.φ w)) = rt C w ^ 2 := Units.ext hj
  have hsq : ∀ k, θ C (D.ξ k (C.φ w * C.φ w)) = rt C w ^ 2 → k = j := fun k hk => by
    by_contra n
    rw [eval_prod, eval_prod, Finset.prod_eq_zero (i := k) (by simpa) ((hz _).mpr (congrArg Units.val hk))] at hpoly
    obtain ⟨i, hi, e⟩ := Finset.prod_eq_zero_iff.mp hpoly.symm
    exact Finset.ne_of_mem_erase hi (hs i (by rw [h0]; exact (hz _).mp e))
  have hact : D.act (C.φ w) j = j := hsq _ (by rw [← hj, ← D.ξ_conj hK (φ_sq C h) j]; simp [mul_assoc])
  refine ⟨j, hact, ?_, fun k => ⟨hsq k, (· ▸ hj)⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp ((hdet (θ C (D.ξ j (C.φ w)) : C.κ)⁻¹).symm.trans
    (det_eq_zero_of_column_eq_zero j fun i => by by_cases e : i = j <;> simp [D.V_apply, coe_fr C h, hact, e]))
  rw [sub_eq_zero, eq_comm, mul_inv_eq_one₀ (by simp)] at hi
  rw [D.ξ_mul hK hK, hact, map_mul, ← pow_two] at hj
  obtain rfl := hs i (by rw [hi, h0]; exact congrArg Units.val hj)
  exact Units.ext (hi.symm.trans h0)

def idx (w : Place p) : ZMod p := Classical.epsilon (IsIdx C w)

theorem isIdx (h : Line D w) : IsIdx C w (idx C w) := Classical.epsilon_spec (exists_idx C h)

theorem root_conj_smul_eq_inv (h : Line D w) : rt C (D.c • w) = (rt C w)⁻¹ := by rw [rt, C.root_c h, map_inv, rt]

theorem idx_c (h : Line D w) : idx C (D.c • w) = -idx C w := by
  refine (((isIdx C (h.smul D.conjugation_mem_conjugationFixedField)).sq _).mp ?_).symm
  rw [C.φ_smul h _ D.conjugation_mem_conjugationFixedField, conj_mul, D.ξ_c _ _ (D.K1_le_K (φ_sq C h)), neg_neg, map_inv, ((isIdx C h).sq _).mpr rfl, root_conj_smul_eq_inv C h, inv_pow]

theorem idx_K1 (h : Line D w) (hg : g ∈ D.K1) : idx C (g • w) = idx C w := by
  have hK := D.K1_le_K hg
  refine (((isIdx C (h.smul (D.setting_le_conjugationFixedField hK))).sq _).mp ?_).symm
  rw [C.φ_smul h _ (D.setting_le_conjugationFixedField hK), conj_mul, ← D.act_K1 hg (idx C w), D.ξ_conj hK (φ_sq C h), ((isIdx C h).sq _).mpr rfl, rt, rt,
    C.root_smul h g hK]

theorem idx_eq_zero_of_probe (q : D.Probe) : idx C q.w = 0 :=
  (((isIdx C (probe_line_and_inert q .K).1).sq _).mp (by
    simp [C.frob_testPrime, D.ξ_mul_K1 (D.K1_le_K q.φ_mem_K1) q.φ_mem_K1, rt, C.root_testPrime])).symm

def frobMat (w : Place p) : Matrix (ZMod p) (ZMod p) C.κ := ((rt C w)⁻¹ : C.κˣ).1 • D.V (θ C) (fr C w)

theorem frobMat_fixed (h : Line D w) : frobMat C w *ᵥ Pi.single (idx C w) 1 = Pi.single (idx C w) 1 := by
  ext i
  simp [frobMat, D.V_apply, coe_fr C h, (isIdx C h).act, (isIdx C h).val, Pi.single_apply]

theorem frobMat_line (h : Line D w) : IsLineMat 1 (frobMat C w) (Pi.single (idx C w) 1) 0 0 := by
  have I := isIdx C h
  have row : ∀ x, (frobMat C w *ᵥ x) (idx C w) = x (idx C w) := fun x => by
    have := D.V_mulVec (θ C) (fr C w) x (idx C w)
    rw [coe_fr C h, I.act, I.val] at this
    simp [frobMat, smul_mulVec, this]
  obtain ⟨d, hd, sq⟩ : ∃ d : ZMod p → C.κ, (∀ k, k ≠ idx C w → d k - 1 ≠ 0) ∧ ∀ x k, (frobMat C w *ᵥ frobMat C w *ᵥ x) k = d k * x k := by
    refine ⟨fun k => (θ C (D.ξ k (C.φ w * C.φ w)) / rt C w ^ 2 : C.κˣ), fun k hk => ?_, fun x k => ?_⟩
    · rwa [sub_ne_zero, Ne, Units.val_eq_one, div_eq_one, I.sq]
    · rw [mulVec_mulVec, frobMat, smul_mul_smul, ← map_mul, D.V_K1 _ (by simpa [coe_fr C h] using φ_sq C h)]
      simp [smul_mulVec, mulVec_diagonal, coe_fr C h]; ring
  refine isLineMat_iff.mpr ⟨fun a => ⟨fun _ => a, by simp⟩, by simp, by simp [row], fun x hx e => ?_, fun x hx => ?_⟩
  · ext k
    by_cases hk : k = idx C w
    · simpa [hk] using hx
    have := sq x k
    rw [toLin'_apply] at e
    rw [e, e] at this
    exact (mul_eq_zero.mp (show (d k - 1) * x k = 0 by linear_combination -this)).resolve_left (hd k hk)
  · replace hx : x (idx C w) = 0 := by simpa using hx
    refine ⟨frobMat C w *ᵥ (x / (d - 1)) + x / (d - 1), by simp [row, hx], ?_⟩
    ext k
    simp only [toLin'_apply, mulVec_add, Pi.add_apply, Pi.sub_apply, sq, Pi.div_apply, Pi.one_apply]
    by_cases hk : k = idx C w
    · simp [hk, hx]
    linear_combination div_mul_cancel₀ (x k) (hd k hk)

end ArtinSoluble.G.Base
