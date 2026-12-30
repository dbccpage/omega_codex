import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part46
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part25

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.K Topology Subgroup
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
theorem le_mul_and_mul_le_one_of_pow_eq {p j d M i Q b : ℕ} {a c c' ρ σ : ℝ} (p1 : 1 < p) (Q0 : Q ≠ 0) (M0 : M ≠ 0) (a0 : 0 < a) (a1 : a ≤ 1) (c0 : 0 ≤ c * c') (r0 : 0 < ρ) (s0 : 0 < σ) (l : j * p ^ d ≤ i) {f} (e : b + f = Q) (h1 : a ^ (M * p ^ i) * ρ⁻¹ ^ (Q * p ^ d) = 1)
    (h2 : c ^ (Q * p ^ d) * a ^ (p ^ d * (f + (j + 1))) = (ρ * σ * a) ^ (Q * p ^ d)) (h3 : c' ^ Q * (σ ^ Q * a ^ b) = a) : ρ ≤ c * c' ∧ c * c' ≤ 1 := by
  have n : Q * p ^ d ≠ 0 := by positivity
  have k : (c * c') ^ (Q * p ^ d) * a ^ (j * p ^ d) = ρ ^ (Q * p ^ d) := by
    refine mul_right_cancel₀ (show (σ ^ Q * a ^ b * a ^ (f + 1)) ^ p ^ d ≠ 0 by positivity) ?_
    have := congrArg₂ (· * ·) h2 (congrArg (· ^ p ^ d) h3)
    subst e
    refine mul_right_cancel₀ (pow_pos a0 (f * p ^ d)).ne' ?_
    linear_combination (exp := 1) (a ^ (f * p ^ d)) * this
  rw [inv_pow, mul_inv_eq_one₀ (by positivity)] at h1
  exact ⟨(pow_le_pow_iff_left₀ r0.le c0 n).1 (k ▸ mul_le_of_le_one_right (by positivity) (pow_le_one₀ a0.le a1)), (pow_le_one_iff_of_nonneg c0 n).1 (le_of_mul_le_mul_right (by
    rw [k, ← h1, one_mul]; exact pow_le_pow_of_le_one a0.le a1 (l.trans ((Nat.lt_pow_self p1).le.trans (Nat.le_mul_of_pos_left _ M0.bot_lt)))) (pow_pos a0 (j * p ^ d)))⟩
theorem Kl_sup_of_le {p : ℕ} [Fact p.Prime] {Y : Su p} {B K K' N : Subgroup Y.Q} {e : B →* Multiplicative ℤ_[p]} (h : K ≤ K') (a : ClassKillsSubgroup K' e) (b : ClassKillsSubgroup N e) : ClassKillsSubgroup (K ⊔ N) e := ⟨sup_le (h.trans a.1) b.1, b.2.1, fun _ m => (mem_map_iff_mem Subtype.val_injective).1
  ((sup_le (fun d m => ⟨⟨d, a.1 (h m)⟩, a.2.2 _ (h m), rfl⟩) (fun d m => ⟨⟨d, b.1 m⟩, b.2.2 _ m, rfl⟩) : _ ≤ e.ker.map B.subtype) m)⟩
theorem val_apply_eq_of_image_discRing_eq {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L W s} (cv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (k : CurveTowers.T.L.IsDiscParameter₂ v D L W s) (Γ : Subgroup (RingAut F))
    (h : ∀ σ ∈ Γ, (∀ c : Qb p, v (σ (algebraMap _ _ c)) = ‖c‖) ∧ σ '' W.A = W.A) : ∀ σ ∈ Γ, ∀ a ∈ L, v (σ a) = v a := by
  obtain ⟨-, -, e, -, fr, -, φ, -, f, -⟩ := k
  have l : ∀ σ ∈ Γ, ∀ a ∈ W.A, v (σ a) ≤ v a := fun σ m a o => by
    obtain ⟨n, q⟩ := (f ⟨a, o⟩).2.1.1
    rcases eq_or_ne a 0 with rfl | a0
    · simp
    have := ((e _).1 ((h σ m).2.le ⟨_, (e (a * algebraMap _ _ (PowerSeries.coeff n (φ ⟨a, o⟩))⁻¹)).2 ⟨mul_mem ((e a).1 o).1 (L.algebraMap_mem _), by rw [map_mul, cv, norm_inv, show ‖_‖ = v a from q]; exact mul_inv_le_one,
      fun V u => mul_mem (((e a).1 o).2.2 V u) (u.1.2 _ (isAlgebraic_algebraMap _))⟩, rfl⟩)).2.1
    rwa [map_mul, map_mul, (h σ m).1, norm_inv, show ‖_‖ = v a from q, mul_inv_le_iff₀ (v.pos a0), one_mul] at this
  replace l : ∀ σ ∈ Γ, ∀ a ∈ W.A, v (σ a) = v a := fun σ m a o => (l σ m a o).antisymm ((congrArg v (σ.symm_apply_apply a)).ge.trans (l σ⁻¹ (inv_mem m) _ ((h σ m).2.le ⟨a, o, rfl⟩)))
  intro σ m a o
  obtain ⟨b, x, y, w⟩ := (fr a o).1
  exact mul_right_cancel₀ (v.ne_zero y) (by rw [← map_mul v a, ← l σ m _ w, map_mul, map_mul, l σ m b x])
theorem abv_sub_lt_one_of_pow_near_same {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (h : v p < 1) {a b c : F} {n : ℕ} (c1 : v c ≤ 1) (x : v (a ^ p ^ n - c) < 1) (y : v (b ^ p ^ n - c) < 1) : v (a - b) < 1 := by
  have u : ∀ {a}, v (a ^ p ^ n - c) < 1 → v a ≤ 1 := fun x => (pow_le_one_iff_of_nonneg (v.nonneg _) (pow_ne_zero n hp.out.ne_zero)).1 (map_pow v _ _ ▸ absoluteValue_le_of_sub_le na x.le c1)
  have := absoluteValue_sub_lt_of_lt₂ na (absoluteValue_sub_lt_of_lt₂ na x y) (et_frob na h n (absoluteValue_le_of_sub_le na (a := a - b) (b := a) (by simpa using u y) (u x)) (u y))
  exact (pow_lt_one_iff_of_nonneg (v.nonneg _) (pow_ne_zero n hp.out.ne_zero)).1 (by simpa using this)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v w : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} {X X₀ : T.KK} {ϖ : Qb p} {C : ℕ} (nw : IsNonarchimedean w) (cw : ∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖)
include nw cw
theorem exists_Rl_deriv_div_deriv_pow {κ : Qb p} {b f : ℕ} (hf : p ^ C = b + f) (ϖ1 : ϖ ≠ 0) (wX : w X₀ = 1) (d1 : D X ≠ 0) (this : HasSameLeadingTerm₂ w (D (ϖ • X) ^ p ^ C) (algebraMap _ _ κ * ((ϖ ^ p ^ C • X₀) ^ (-f : ℤ) * D (ϖ ^ p ^ C • X₀) ^ p ^ C))) :
    ∃ c' : Qb p, c' ≠ 0 ∧ c' ^ p ^ C * (κ * (ϖ ^ p ^ C) ^ b) = ϖ ^ p ^ C ∧ HasSameLeadingTerm₂ w ((D X₀ / D X / algebraMap _ _ c') ^ p ^ C) (X₀ ^ f) ∧ w (D X₀ / D X) = ‖c'‖ := by
  have Q0 := pow_ne_zero C hp.out.ne_zero
  have ϖ0 := pow_ne_zero (p ^ C) ϖ1
  have X0 : X₀ ≠ 0 := w.pos_iff.1 (wX ▸ one_pos)
  obtain ⟨c', hc⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ ^ p ^ C / (κ * (ϖ ^ p ^ C) ^ b)) Q0.bot_lt
  rw [eq_div_iff (mul_ne_zero ((map_ne_zero _).1 (left_ne_zero_of_mul this.ne)) (pow_ne_zero _ ϖ0))] at hc
  have c0 := left_ne_zero_of_mul (hc.trans_ne ϖ0)
  have rδ : HasSameLeadingTerm₂ w ((D X₀ / D X / algebraMap _ _ c') ^ p ^ C) (X₀ ^ f) := by
    have q := congrArg (algebraMap _ T.KK) hc
    have sy : HasSameLeadingTerm₂ w _ _ := (w.map_sub _ _).trans_lt (this.trans_eq (this.eq nw).symm)
    convert sy.mul nw (.rf (div_ne_zero (pow_ne_zero f X0) sy.ne)) using 1
    · rw [← map_ne_zero (algebraMap _ T.KK)] at c0 ϖ0
      rw [map_mul, map_mul, map_pow _ (ϖ ^ _)] at q
      rw [div_pow, div_pow, ← map_pow (algebraMap (Qb p) T.KK) c', D.map_smul, D.map_smul, smul_pow ϖ, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, zpow_neg, zpow_natCast, mul_pow, mul_pow]
      have := pow_ne_zero (p ^ C) d1
      generalize algebraMap (Qb p) T.KK (ϖ ^ p ^ C) = π, algebraMap (Qb p) T.KK (c' ^ p ^ C) = y, D X₀ ^ p ^ C = a, D X ^ p ^ C = a' at *
      rw [hf, pow_add]
      field_simp
      linear_combination (-a) * q
    · rw [mul_div_cancel₀ _ sy.ne]
  refine ⟨c', ne_zero_pow Q0 c0, hc, rδ, ?_⟩
  have := rδ.eq nw
  rwa [map_pow, map_pow, wX, one_pow, pow_eq_one_iff_of_nonneg (w.nonneg _) Q0, map_div₀, cw, div_eq_one_iff_eq (norm_ne_zero_iff.2 (ne_zero_pow Q0 c0))] at this
omit cw in
theorem val_apply_eq_and_image_eq_of_mem_Zb (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) {N' W W'} {D' : Derivation (Qb p) T.KK T.KK} {B : Subgroup Y.Q} (zg : ∀ σ ∈ CurveTowers.T.B.InertialCentralizer T N' ∅, ∃ g : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p, ∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) (hσ : ∀ σ ∈ CurveTowers.T.B.InertialCentralizer T N' ∅, σ '' W.A = W.A)
    (hN : ϖ ^ p ^ C • X₀ ∈ N') (dk : CurveTowers.T.L.IsDiscParameter₂ v D (fx _ T.af ⊤) W (ϖ ^ p ^ C • X₀)) (dk' : CurveTowers.T.L.IsDiscParameter₂ w D' (fx _ T.af B) W' (X - 1)) {ρ} (ck : LiesOverCircle T W (ϖ ^ p ^ C • X₀) ρ w) (uq : ∀ w', LiesOverCircle T W (ϖ ^ p ^ C • X₀) ρ w' → ∀ a ∈ fx (Qb p) T.af ⊤, w' a = w a)
    (sz' : ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W' V ↔ CurveTowers.T.L.PlaceLiesInLocalDisc p W V ∧ ∃ c : Qb p, ‖c - 1‖ < 1 ∧ V.valuation (ϖ ^ p ^ C • X₀ - algebraMap _ _ (ϖ ^ p ^ C * c)) < 1) (oH : SubgroupPairCondition₂ {d | ∀ a, w (T.af d a) = w a} B ⊤) (ϖ1 : ϖ ≠ 0) (x1 : w X = 1) :
    ∀ σ ∈ CurveTowers.T.B.InertialCentralizer T N' ∅, σ (ϖ • X) = ϖ • X → (∀ a ∈ fx (Qb p) T.af B, w (σ a) = w a) ∧ (σ X = X → σ '' W'.A = W'.A) := by
  have A0 := (map_ne_zero (algebraMap (Qb p) T.KK)).2 ϖ1
  have ϖ0 := pow_ne_zero (p ^ C) ϖ1
  have sw' : ∀ σ ∈ CurveTowers.T.B.InertialCentralizer T N' ∅, ∀ a ∈ fx (Qb p) T.af B, w (σ a) = w a := fun σ m a o => by
    obtain ⟨y, -, k⟩ := CurveTowers.T.B.hu_one nw (U := ⊤) isClosed_univ σ (uq _ (Ck_comp_ringAut ck σ (zg σ m).choose_spec (m.2 ⟨_, .inl (.inl hN)⟩) (hσ σ m)))
    obtain ⟨d, i, b⟩ := oH y⁻¹ trivial
    rw [k, ← i, ← CurveTowers.T.B.section02_lemma5, (tower_mem_fixedField_iff T _ _).1 o _ (by simpa using inv_mem b)]
  refine fun σ m fϖ => ⟨sw' σ m, fun q => ?_⟩
  have fs : σ (ϖ ^ p ^ C • X₀) = ϖ ^ p ^ C • X₀ := m.2 ⟨_, .inl (.inl hN)⟩
  rw [Algebra.smul_def, map_mul, q, mul_left_inj' (w.pos_iff.1 (x1 ▸ one_pos))] at fϖ
  refine image_discRing_eq_of_fix_disc_and_circle cv dk dk' (X := X₀) (fun V' => (sz' V').trans (and_congr_right fun u => exists_congr fun b => and_congr_right fun _ => ?_)) _ (fun σ m => ⟨zg σ m, fun a o => ⟨(tower_mem_fixedField_iff T _ _).2 fun d k =>
    (DFunLike.congr_fun (m.1 _ ⟨d, rfl⟩) a).trans (congrArg σ ((tower_mem_fixedField_iff T _ _).1 o d k)), sw' σ m a o⟩, hσ σ m⟩) σ m (by rwa [Algebra.smul_def, map_mul, map_pow, map_pow, fϖ, mul_right_inj' (pow_ne_zero _ A0)] at fs)
  rw [Algebra.smul_def, map_mul, ← mul_sub, map_mul, le_antisymm ((V'.valuation_le_one_iff _).2 (u.1.2 _ (isAlgebraic_algebraMap _))) (not_lt.1 fun o => ((valuation_lt_one_iff_zero_or_inv_notMem _).1 o).elim ((map_ne_zero _).2 ϖ0) (· (u.1.2 _ (isAlgebraic_algebraMap _).inv))), one_mul]
end ProPGrothendieck.CurveTowers.W
