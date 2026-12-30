import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.IsogeniesAndForms

open Complex Matrix MvPolynomial Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Raw Q
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} [Fact l.Prime] {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ} {s s' : Fin n → ℂ} {ρ : Mx g ℤ_[l]}

def zp (l : ℕ) [Fact l.Prime] (m : Fin (g + g) → ℤ) : Fin (g + g) → ℤ_[l] := fun i => m i
def TorsionActionCongruence (ρ : Mx g ℤ_[l]) (a : ℕ) (m m' : Fin (g + g) → ℤ) : Prop := ∃ y, zp l m' = ρ *ᵥ zp l m + (l : ℤ_[l]) ^ a • y
lemma toPadicVector_nsmul (k : ℕ) (m : Fin (g + g) → ℤ) : zp l (k • m) = (k : ℤ_[l]) • zp l m := by funext i; simp [zp]
lemma toPadicVector_sub (m m' : Fin (g + g) → ℤ) : zp l (m - m') = zp l m - zp l m' := by funext i; simp [zp]
lemma toPadicVector_mulVec (φ : Mx g ℤ) (m) : zp l (φ *ᵥ m) = φ.map ((↑) : ℤ → ℤ_[l]) *ᵥ zp l m := by funext i; simp [zp, mulVec, dotProduct]
lemma TorsionActionCongruence.cg {a m m'} (h : TorsionActionCongruence ρ a m m') : (fun i => (m' i : ZMod (l ^ a))) = ρ.map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (l ^ a)) := by
  obtain ⟨y, e⟩ := h
  funext i
  have := congrArg (PadicInt.toZModPow a) (congrFun e i)
  have h0 : ((l : ZMod (l ^ a))) ^ a = 0 := by exact_mod_cast ZMod.natCast_self (l ^ a)
  simpa [zp, mulVec, dotProduct, h0] using this
lemma exists_congruent_bounded_representative (ρ : Mx g ℤ_[l]) (a m) : ∃ m', TorsionActionCongruence ρ a m m' ∧ ∀ i, 0 ≤ m' i ∧ m' i ≤ (l ^ a : ℕ) := by
  choose y hy using fun i => Ideal.mem_span_singleton'.1 (PadicInt.appr_spec a ((ρ *ᵥ zp l m) i))
  refine ⟨fun i => ((ρ *ᵥ zp l m) i).appr a, ⟨-y, funext fun i => ?_⟩, fun i => ⟨Int.natCast_nonneg _, Int.ofNat_le.2 (PadicInt.appr_lt _ _).le⟩⟩
  rw [zp, Int.cast_natCast, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination hy i
lemma TorsionActionCongruence.smul {a m m'} (h : TorsionActionCongruence ρ a m m') (k : ℕ) : TorsionActionCongruence ρ a (k • m) (k • m') :=
  let ⟨y, e⟩ := h; ⟨(k : ℤ_[l]) • y, by rw [toPadicVector_nsmul, toPadicVector_nsmul, e, mulVec_smul, smul_add, smul_comm]⟩
lemma l_ne (a : ℕ) : ((l : ℝ)) ^ a ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
def gr (ρ : Mx g ℤ_[l]) : AddSubgroup (Vr g × Vr g) := AddSubgroup.ofSub
  {p | ∃ a m m', TorsionActionCongruence ρ a m m' ∧ p = (rr (l ^ a) (4 • m), rr (l ^ a) (4 • m'))} ⟨_, 0, 0, _, (exists_congruent_bounded_representative ρ 0 0).choose_spec.1, rfl⟩ (by
    rintro _ ⟨a, m, m', ⟨y, e⟩, rfl⟩ _ ⟨b, k, k', ⟨z, e'⟩, rfl⟩
    have : ∀ m k : Fin (g + g) → ℤ, rr (l ^ a) (4 • m) + -rr (l ^ b) (4 • k) = rr (l ^ (a + b)) (4 • (l ^ b • m - l ^ a • k)) := fun m k => by
      funext i
      have := l_ne (l := l) a
      have := l_ne (l := l) b
      simp only [rr, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply]
      simp only [nsmul_eq_mul]
      push_cast
      rw [pow_add]
      field_simp
      ring
    refine ⟨a + b, _, _, ⟨y - z, ?_⟩, Prod.ext (this m k) (this m' k')⟩
    simp only [toPadicVector_sub, toPadicVector_nsmul, e, e', mulVec_sub, mulVec_smul, Nat.cast_pow, pow_add]
    module)
lemma gr_per (m m') : (zr (4 • m), zr (4 • m')) ∈ gr ρ :=
  ⟨0, m, m', ⟨zp l m' - ρ *ᵥ zp l m, by simp⟩, Prod.ext (by funext i; simp [zr, rr]) (by funext i; simp [zr, rr])⟩

omit [Fact l.Prime] in
lemma kk_prop (hU : SupRow) (hS : Std Φ Z c) (h : s ∈ Φ.T) (x y : Vr g) : (∃ a : ℂ, kk Φ s (rc x) = a • kk Φ s (rc y)) ↔ ∃ m, x - y = zr (4 • m) := by
  obtain ⟨β, hβ⟩ := hS.th
  obtain ⟨ν, h0, h1⟩ := hβ s h
  rw [← (hU g _ (hS.sieg s h).1 x).2 y]
  refine exists_congr fun a => ?_
  simp only [funext_iff, kk, h1, Pi.smul_apply, smul_eq_mul, Xv, mul_left_comm a, mul_right_inj' h0]
  exact β.forall_congr_right (q := fun b => X0 (Z s) b x = a * X0 (Z s) b y)

theorem int_of (hU : SupRow) (hS : Std Φ Z c) (hF : Φ.Fam l) (h : s ∈ Φ.T) (h' : s' ∈ Φ.T) {H : Φ.ι → MP Φ.ι ℂ} {e} (hH : ∀ i, (H i).IsHomogeneous e)
    {b : ℂ} (hb : b ≠ 0) (h0 : ∀ i, eval (kk Φ s 0) (H i) = b * kk Φ s' 0 i)
    (ht : ∀ a m m', TorsionActionCongruence ρ a m m' → ∃ ζ, ∀ i, eval (kk Φ s (rq (l ^ a) (8 • m))) (H i) = ζ * kk Φ s' (rq (l ^ a) (8 • m')) i) :
    ∃ φ : Mx g ℤ, φ.map ((↑) : ℤ → ℤ_[l]) = ρ ∧ Hom Φ s s' φ := by
  have hM : ∀ p ∈ (gr ρ).topologicalClosure, ∀ i j,
      eval (kk Φ s (rc p.1)) (H i) * kk Φ s' (rc p.2) j = eval (kk Φ s (rc p.1)) (H j) * kk Φ s' (rc p.2) i := fun p hp i j => by
    have cn : ∀ i j, Continuous fun p : Vr g × Vr g => eval (kk Φ s (rc p.1)) (H i) * kk Φ s' (rc p.2) j := fun i j =>
      ((continuous_eval _).comp ((continuous_twistedTheta hF h).comp (rc_c.comp continuous_fst))).mul
        ((continuous_apply j).comp ((continuous_twistedTheta hF h').comp (rc_c.comp continuous_snd)))
    refine closure_minimal ?_ (isClosed_eq (cn i j) (cn j i)) hp
    rintro _ ⟨a, m, m', k, rfl⟩
    obtain ⟨t, ho⟩ : Odd (l ^ a) := hF.b_dvd.1.pow
    have : ∀ m : Fin (g + g) → ℤ, rr (l ^ a) (4 • m) - rr (l ^ a) (8 • (t + 1) • m) = zr (4 • -m) := fun m => by
      funext i
      simp only [ho, rr, zr, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply]
      simp only [nsmul_eq_mul]
      push_cast
      field_simp
      ring
    obtain ⟨u, hu⟩ := (kk_prop hU hS h _ _).2 ⟨_, this m⟩
    obtain ⟨u', hu'⟩ := (kk_prop hU hS h' _ _).2 ⟨_, this m'⟩
    obtain ⟨ζ, e⟩ := ht a _ _ (k.smul (t + 1))
    show _ = _
    rw [hu, hu', D.eval_smul (hH i), D.eval_smul (hH j), toComplex_realFraction_eq, toComplex_realFraction_eq, e, e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have r0 : rc (0 : Vr g) = 0 := by funext i; simp [rc]
  have z0 : zr (4 • (0 : Fin (g + g) → ℤ)) = 0 := by funext i; simp [zr]
  have un : ∀ x y, (x, y) ∈ (gr ρ).topologicalClosure → ∀ y', (x, y') ∈ (gr ρ).topologicalClosure ↔ ∃ m, y' - y = zr (4 • m) := fun x y k y' => by
    constructor
    · intro k'
      obtain ⟨i, hi⟩ := th_nz hF h' 0
      rw [← twistedTheta_zero] at hi
      rw [← sub_zero (y' - y)]
      refine (kk_prop hU hS h' _ _).1 ⟨kk Φ s' (rc (y' - y)) i / kk Φ s' 0 i, funext fun j => ?_⟩
      have := hM _ (sub_mem k' k) i j
      simp only [Prod.mk_sub_mk, sub_self, r0, h0] at this
      rw [r0, Pi.smul_apply, smul_eq_mul]
      field_simp
      exact mul_left_cancel₀ hb (by linear_combination this)
    · rintro ⟨m, e⟩
      have := add_mem k ((gr ρ).le_topologicalClosure (gr_per 0 m))
      rwa [Prod.mk_add_mk, z0, add_zero, ← e, add_sub_cancel] at this
  obtain ⟨U, hV⟩ := B.lin_graph (fun x y => (x, y) ∈ (gr ρ).topologicalClosure) (gr ρ).isClosed_topologicalClosure (fun x => by
    obtain ⟨m, hm⟩ := exists_tendsto_power_torsion_point (Fact.out : l.Prime).one_lt x
    choose m' k1 k2 using fun a => exists_congruent_bounded_representative ρ a (2 • m a)
    obtain ⟨y, -, f, hf, hy⟩ := (isCompact_Icc (a := (0 : Vr g)) (b := fun _ => 4)).tendsto_subseq (x := fun a => rr (l ^ a) (4 • m' a)) fun a => by
      have h1 : (0 : ℝ) < (l ^ a : ℕ) := by exact_mod_cast pow_pos (Fact.out : l.Prime).pos a
      refine ⟨fun i => div_nonneg ?_ h1.le, fun i => (div_le_iff₀ h1).2 ?_⟩
      · exact Int.cast_nonneg (nsmul_nonneg (k2 a i).1 4)
      · have : ((m' a i : ℤ) : ℝ) ≤ (l ^ a : ℕ) := by exact_mod_cast (k2 a i).2
        rw [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul]
        exact mul_le_mul_of_nonneg (by norm_num) this (by norm_num) h1.le
    exact ⟨y, mem_closure_of_tendsto ((hm.comp hf.tendsto_atTop).prodMk_nhds hy) (.of_forall fun a => ⟨f a, _, _, k1 (f a), by
      rw [smul_smul]; rfl⟩)⟩) un (fun _ _ _ _ => add_mem) fun m => by
        rw [← z0]; exact (gr ρ).le_topologicalClosure (gr_per m 0)
  refine ⟨U, Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun a => ?_, hom_of hS hF h h' (fun i => frm Φ s (H i)) (fun i => frm_d hF h _) hb
    (fun i => ?_) fun i j x => ?_⟩
  · obtain ⟨m', k, -⟩ := exists_congruent_bounded_representative ρ a (Pi.single j 1)
    obtain ⟨t, e⟩ := (un _ _ ((gr ρ).le_topologicalClosure ⟨a, _, m', k, rfl⟩) _).1 (hV _)
    have e1 := congrFun e i
    have e2 : U i j = m' i + (l ^ a : ℕ) * t i := by
      have := l_ne (l := l) a
      simp [qr, zq, rr, zr, mulVec, dotProduct, Pi.single_apply, ite_div] at e1
      field_simp at e1
      have : (U i j : ℝ) = m' i + l ^ a * t i := by linarith
      exact_mod_cast this
    have e3 := congrFun k.cg i
    simp [mulVec, dotProduct, Pi.single_apply] at e3
    rw [map_apply, map_intCast, e2, ← e3, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  · rw [← twistedTheta_zero, ← h0, funext twistedTheta_zero]; rfl
  · have := hM _ (hV x) i j
    simp only [eval_twistedTheta_of_isHomogeneous (hH _), normalisedTheta_eq_factor_mul_theta, ← cm_rc] at this
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero e (ex_ne (Φ := Φ) (τ := s) (rc x))) (ex_ne (Φ := Φ) (τ := s') (cm U *ᵥ rc x))) (by linear_combination this)

omit [Fact l.Prime] in
theorem near_eq (hl : 1 < l) (hF : Φ.Fam l) (h : s ∈ Φ.T) {H H' : Φ.ι → MP Φ.ι ℂ} {e} (hH : ∀ i, (H i).IsHomogeneous e) (hH' : ∀ i, (H' i).IsHomogeneous e)
    {o} (h0 : frm Φ s (H o) 0 = frm Φ s (H' o) 0) (h1 : frm Φ s (H' o) 0 ≠ 0)
    (ht : ∀ a m, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ i, eval (kk Φ s (rq (l ^ a) (8 • m))) (H i) = ζ * eval (kk Φ s (rq (l ^ a) (8 • m))) (H' i)) :
    ∀ᶠ z in 𝓝 0, ∀ i, frm Φ s (H i) z = frm Φ s (H' i) z := by
  have cn : ∀ G : MP Φ.ι ℂ, Continuous fun x => frm Φ s G (Φ.P s *ᵥ x) := fun G => ((frm_d hF h G).comp (mv_d _)).continuous
  have h2 : ∀ a m, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ i, frm Φ s (H i) (Φ.P s *ᵥ rq (l ^ a) (8 • m)) = ζ * frm Φ s (H' i) (Φ.P s *ᵥ rq (l ^ a) (8 • m)) := fun a m =>
    (ht a m).imp fun ζ k => ⟨k.1, fun i => by
      have := k.2 i
      rw [eval_twistedTheta_of_isHomogeneous (hH i), eval_twistedTheta_of_isHomogeneous (hH' i), mul_left_comm] at this
      exact mul_left_cancel₀ (pow_ne_zero e (ex_ne _)) this⟩
  have h3 : ∀ z, ‖frm Φ s (H o) z‖ = ‖frm Φ s (H' o) z‖ ∧ ∀ i, frm Φ s (H i) z * frm Φ s (H' o) z = frm Φ s (H' i) z * frm Φ s (H o) z := fun z => by
    obtain ⟨x, rfl⟩ := onto hF h z
    refine ⟨continuous_ext_of_torsion_points hl (cn _).norm (cn _).norm (fun a m => ?_) x, fun i => continuous_ext_of_torsion_points hl ((cn _).mul (cn _)) ((cn _).mul (cn _)) (fun a m => ?_) x⟩
    all_goals obtain ⟨ζ, k1, k2⟩ := h2 a m
    · rw [k2, norm_mul, k1, one_mul]
    · simp only [Pi.mul_apply, k2]; ring
  have h4 := (frm_d hF h (H' o)).continuous.continuousAt.eventually_ne h1
  have h5 := Complex.eventually_eq_of_isLocalMax_norm (f := fun z => frm Φ s (H o) z * (frm Φ s (H' o) z)⁻¹) (c := 0)
    (h4.mono fun z k => (frm_d hF h _ z).mul ((frm_d hF h _ z).inv k)) (h4.mono fun z k => by
      simp only [Function.comp, norm_mul, (h3 _).1]
      rw [← norm_mul, ← norm_mul, mul_inv_cancel₀ k, mul_inv_cancel₀ h1])
  filter_upwards [h4, h5] with z k1 k2 i
  rw [h0, mul_inv_cancel₀ h1, mul_inv_eq_one₀ k1] at k2
  exact mul_right_cancel₀ k1 (((h3 z).2 i).trans (by rw [k2]))

end MumfordTateTateForms.LG.LevelRing.P
