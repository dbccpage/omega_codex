import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part30
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part14

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.K Topology Subgroup
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
theorem norm_primitiveRoot_sub_one_pow_bounds {p : ℕ} [hp : Fact p.Prime] {ζ : ℕ → Qb p} (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {j : ℕ} (j0 : j ≠ 0) {c₀ : ℝ} (c0 : 1 < c₀) : ∀ᶠ k in atTop,
    c₀⁻¹ < ‖ζ (k + 1) - 1‖ ^ j ∧ (p : ℝ)⁻¹ < ‖ζ (k + 1) - 1‖ ^ (j * 8) ∧ ‖ζ (k + 1) - 1‖ ^ j < 1 ∧ (‖ζ (k + 1) - 1‖ ^ j) ^ ((p - 1) * p ^ k) = (p : ℝ) ^ (-j : ℤ) := by
  have pp := hp.out
  have P1 : (1 : ℝ) < p := Nat.one_lt_cast.2 pp.one_lt
  have zn : ∀ k, ‖ζ (k + 1) - 1‖ ^ ((p - 1) * p ^ k) * p = 1 := fun k => by rw [mul_comm (p - 1), show _ ^ (p ^ k * _) = _ from SenTheoryCharts.norm_primitiveRoot_sub_one_pow₂ k.succ_pos (z _).1, inv_mul_cancel₀ (by positivity)]
  have nr : ∀ n, ∀ c > (1 : ℝ), ∀ᶠ y in 𝓝[<] (1 : ℝ), c⁻¹ < y ^ n := fun n c o => nhdsWithin_le_nhds (((continuous_pow n).tendsto' 1 1 (one_pow n)).eventually_const_lt (inv_lt_one_of_one_lt₀ o))
  refine ((eventually_of_pow_mul_eq_one_nhdsLT_one ((nr j c₀ c0).and ((nr (j * 8) p P1).and self_mem_nhdsWithin)) (Nat.sub_ne_zero_of_lt pp.one_lt) pp.one_lt P1)).mono fun k hk => ?_
  obtain ⟨ρ1, ρ2, ρ3⟩ := hk _ (norm_nonneg _) (zn k)
  replace ρ3 := pow_lt_one₀ (norm_nonneg _) ρ3 j0
  have ρ4 : (‖ζ (k + 1) - 1‖ ^ j) ^ ((p - 1) * p ^ k) = (p : ℝ) ^ (-j : ℤ) := by rw [pow_right_comm, eq_inv_of_mul_eq_one_left (zn k), zpow_neg, zpow_natCast, inv_pow]
  exact ⟨ρ1, ρ2, ρ3, ρ4⟩
theorem val_inv_pow_smul_and_mem {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (cv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {X : ℝ → Set F} (xb : ∀ ρ > 0, ∀ ξ : F, p * ξ ∈ X (ρ / p) → ξ ∈ X ρ) :
    (∀ i ξ, v (((p : Qb p) ^ i)⁻¹ • ξ) = v ξ * p ^ i) ∧ ∀ {ξ ρ}, 0 < ρ → ξ ∈ X ρ → ∀ i, ((p : Qb p) ^ i)⁻¹ • ξ ∈ X (ρ * p ^ i) := by
  have pp := hp.out
  have := pp.pos
  have p0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 pp.ne_zero
  have vp : ∀ i ξ, v (((p : Qb p) ^ i)⁻¹ • ξ) = v ξ * p ^ i := fun i ξ => by
    rw [Algebra.smul_def, map_mul, cv, norm_inv, norm_pow, show ‖(p : Qb p)‖ = (p : ℝ)⁻¹ by simpa using PadicAlgCl.norm_extends p (p : ℚ_[p]), inv_pow, inv_inv, mul_comm]
  have dv : ∀ {ξ ρ}, 0 < ρ → ξ ∈ X ρ → ∀ i, ((p : Qb p) ^ i)⁻¹ • ξ ∈ X (ρ * p ^ i) := fun {ξ ρ} o m i => i.rec (by simpa using m) fun i q => xb _ (by positivity) _ (by
    rwa [← map_natCast (algebraMap (Qb p) F), ← Algebra.smul_def, smul_smul, pow_succ' (p : Qb p), mul_inv, mul_inv_cancel_left₀ p0, pow_succ (p : ℝ), ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)])
  exact ⟨vp, dv⟩
theorem AE_base_and_three_leading_terms (bf : CuspidalFrameLemma) (gr : FreeLayersOverBase) (xb : LeadsFormGroups) (bt : BaseLemma) (lj : LeadsAtGenericPoint) : ForAllBasesWithClass fun p _ Y T v D ζ γ r S t W s τ => ∀ e ≠ 0, ∀ c₀ > (1 : ℝ), ∃ᶠ a in atTop, ∃ (B : OpenSubgroup Y.Q) (θ : B.toSubgroup →* _) (J : _) (C h j k d f n U C' M : ℕ) (ρ : ℝ) (ξ : Fin 3 → T.KK),
    IsBaseWithClosedClass S t θ T v D ζ W s C (p ^ h) τ ∧ J.Nonempty ∧ CuspidalDiscAuxiliaryCondition S B J ∧ (∀ q y, q * S.c 0 (ofAdd y) * q⁻¹ ∈ B → (p : ℤ_[p]) ^ a ∣ y) ∧ p ^ C = nb S B + f ∧ a + C' = C + d ∧ p ^ C * M = n * p ^ (U + C') ∧ M ≠ 0 ∧ n.Coprime (p * e) ∧ n.Coprime (p - 1) ∧ n.Coprime j ∧
    n * p ^ U + p ^ a * (p ^ C + nb S B) + p ^ C * r = p ^ a * (p ^ C * (2 * γ + r) + J.card) ∧ c₀⁻¹ < ρ ∧ (p : ℝ)⁻¹ < ρ ^ 8 ∧ ρ < 1 ∧ ρ ^ ((p - 1) * p ^ k) = (p : ℝ) ^ (-j : ℤ) ∧ v (ξ 0) = ρ * p ^ h ∧ v (ξ 1) = p ^ h ∧ v (ξ 2) = ρ * p ^ h ∧
    ∀ i, ξ i ∈ LeadsOfSize T v D ζ (Kf S B J a ⊔ t.range) (v (ξ i)) ∧ HasPowerOrderAt T v D (fx _ T.af ⊤) W s (ξ i) (C + d) (if i = 2 then -(p ^ d * (f + (j + 1)) : ℕ) else M - (p ^ d * (f + (j + 1)) : ℕ)) := by
  intro p hp Y T v D x fl na cv xm dx ζ γ r S V z mk t re tk W s τ dk sz v0 b0 e e0 c₀ c0
  have pp := hp.out
  have iv := (bf p Y T v D x fl na cv xm dx ζ γ r S V z mk).1
  obtain ⟨sm, ds, vs⟩ := Sm_disc_coordinate Y.odd na cv mk.2.2.2.1.1 dk
  rw [dx, map_one] at ds
  have E0 := mul_ne_zero e0 (p - 1).factorial_ne_zero
  obtain ⟨j, j0, jp, bt⟩ := bt p Y T v D x fl na cv xm dx ζ γ r S V z mk t re tk W s τ dk sz v0 b0 _ (Nat.not_dvd_ordCompl pp E0)
  refine ((lj p Y T v D x fl na cv xm dx ζ γ r S V z mk t re tk W s τ dk sz v0 b0 _ (Nat.not_dvd_ordCompl pp E0)).and_eventually (eventually_ne_atTop 0)).mono fun a ⟨⟨a1, lj⟩, a0⟩ => ?_
  obtain ⟨k, lj, ρ1, ρ2, ρ3, ρ4⟩ := (((tendsto_add_atTop_nat 1).eventually (lj j)).and (norm_primitiveRoot_sub_one_pow_bounds z j0 c0)).exists
  obtain ⟨B, θ, e₂, J, C, h, cJ, bz, ⟨di, rz, ke, -, ξ₂, -, -, -, -, l₂, v₂, m₂⟩, dp, cp⟩ := bt a a0 _ k.succ_ne_zero a1
  obtain ⟨ba, -, -, _, co, -⟩ := id bz
  obtain ⟨o, oJ⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨C', lj, ge⟩ := ((lj B J ba ⟨o, oJ⟩ di fun q m => (PadicInt.irreducible_p (p := p)).not_isUnit (isUnit_of_dvd_one ((dvd_pow_self _ a0).trans (dp q 1 m)))).and (eventually_ge_atTop C)).exists
  obtain ⟨ξ₀, x0, v₀, m₀⟩ := lj j (by simp)
  obtain ⟨ξ₁, x1, v₁, m₁⟩ := lj 0 (by simp)
  rw [pow_mul] at ρ2
  rw [pow_zero] at v₁ x1
  generalize ‖ζ (k + 1) - 1‖ ^ j = ρ at *
  have ρ0 := (inv_pos.2 (one_pos.trans c0)).trans ρ1
  obtain ⟨d, hd⟩ : ∃ d, a + C' = C + d := ⟨a + C' - C, by omega⟩
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le ((cusp_number_le_index (S := S)).trans co.1.le)
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' re.1
  obtain ⟨fk, O, KO, OB, -⟩ := gr p Y _ r S t re B J a _ ba ⟨o, oJ⟩ di rfl
  have KB := KO.trans OB
  have km : ∀ {J'}, J' ⊆ J → Kf S B J a ≤ Kf S B J' 0 := fun h => filledKernel_le_of_subset h
  have Kt : Kf S B J a ≤ t.ker := filledKernel_le_ker_retraction re
  have xb := xb p Y T v D ζ t x na cv z (mk.1 ▸ re.2.1) iv (fun d => Set.ext_iff.1 tk d) mk.2.2.2.1.1 dx B _ ⟨⊤, inferInstanceAs (⊤ : Subgroup Y.Q).Normal⟩ KB (filledKernel_le_and_normal re.1).2 Kt fk le_top
  simp only [show t.range ⊓ (⊤ : OpenSubgroup Y.Q).toSubgroup = t.range from inf_top_eq _] at xb
  obtain ⟨vp, dv⟩ := val_inv_pow_smul_and_mem cv (fun ρ o ξ => ((xb ρ o).2.2 ξ).1.2)
  clear xb
  obtain ⟨A, hA⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_pow a p pp.pos)
  have A' : (p : ℤ) ^ a = A + 1 := by exact_mod_cast hA
  have f' : (p : ℤ) ^ C = nb S B.toSubgroup + f := by exact_mod_cast hf
  obtain ⟨n, U, hn, cn⟩ := exists_eq_mul_pow_coprime pp (N := p ^ a * (p ^ C * (2 * g + 2) + f + (j + 1)) + p ^ C * r * A) (r := p ^ C * r) E0 a1 cp (by push_cast; linear_combination (-p ^ a) * f' - p ^ C * r * A') (by have := pp.pos; have := pp.pos; positivity)
  have up := fun {ξ ξ' C n c} => hasPowerOrderAt_add_of_hasSameLeadingTerm (ξ := ξ) (ξ' := ξ') (C := C) (n := n) (c := c) (L := fx (Qb p) T.af ⊤) na cv dk.1 vs ds
  have fc := fun i a b => cn.coprime_dvd_right (((Nat.dvd_factorial (m := i) (n := p - 1) a b).mul_left e).mul_left p)
  refine ⟨B, θ, J, C, h, j, k, d, f, n, U, C', p ^ d * (f + (j + 1)) + p ^ C' * (p ^ a * (2 * g + 2) + A * r), ρ, ![((p : Qb p) ^ h)⁻¹ • ξ₀, ((p : Qb p) ^ h)⁻¹ • ξ₁, ξ₂], bz, ⟨o, oJ⟩, di, dp, hf, hd,
    by rw [pow_add, ← mul_assoc, ← hn, mul_add, ← mul_assoc, ← pow_add, ← hd]; ring, by have := pp.pos; positivity, cn.coprime_dvd_right ⟨_, (mul_assoc _ _ _).symm⟩, fc _ (Nat.sub_pos_of_lt pp.one_lt) le_rfl, fc _ j0.bot_lt (by omega),
    by rw [← hn, cJ]; zify; linear_combination (-p ^ a) * f' - p ^ C * r * A', ρ1, ρ2, ρ3, ρ4, v₀ ▸ vp h _, (vp h _).trans (by rw [v₁, one_mul]), v₂, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
  · refine ⟨by have := dv ρ0 x0 h; rwa [← v₀, ← vp] at this, ?_⟩
    convert up m₀ (.rf (v.pos_iff.1 (by rw [vp h, v₀]; have := pp.pos; positivity))) 0 using 1
    exacts [rfl, hd.symm, by rw [if_neg (by decide)]; push_cast; rw [A']; ring]
  · refine ⟨by have := dv one_pos x1 h; rwa [← v₁, ← vp] at this, ?_⟩
    convert up m₁ (.rf (v.pos_iff.1 (by rw [vp h, v₁]; have := pp.pos; positivity))) 0 using 1
    exacts [rfl, hd.symm, by rw [if_neg (by decide)]; push_cast; rw [A']; ring]
  refine ⟨⟨B, e₂, KB, le_top, Kl_sup_of_le (km le_rfl) rz.1 ke, fun _ => ⟨le_rfl, lead_mono_radius l₂ (one_mul _).ge⟩⟩, ?_⟩
  convert up (c := 1) (ξ' := ξ₂) m₂ (by rw [one_smul]; exact .rf (v.pos_iff.1 (by rw [v₂]; have := pp.pos; positivity))) d using 1
  exacts [rfl, by rw [if_pos (by decide), cJ, f']; push_cast; ring]
end ProPGrothendieck.CurveTowers.W
