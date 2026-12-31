import Gln.Functoriality.Statements.Statements.LanglandsQuotients.RealQuotients
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
section
open Matrix Complex
open scoped ContDiff
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.IsSignStableMul
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
variable {n : ℕ}
def row (a j : Fin n) (g : G ℝ n) : ℂ := (g.val a j : ℝ)
theorem smoothG_row (a j : Fin n) : SmoothG (row a j) :=
  ⟨fun x => (x a j : ℝ), (Complex.ofRealCLM.contDiff.comp (by fun_prop)).contDiffOn, fun _ => rfl⟩
theorem row_mul (a j : Fin n) (g k : G ℝ n) : row a j (g * k) = ∑ i, (k.val i j : ℂ) * row a i g := by
  simp [row, mul_apply, mul_comm]
theorem rt_row_mul_eq_sum (a j : Fin n) (f : G ℝ n → ℂ) (k : G ℝ n) :
    rt k (row a j * f) = ∑ i, (k.val i j : ℂ) • (row a i * rt k f) := funext fun g => by
  simp [rt, row_mul, Finset.sum_mul, mul_assoc]
theorem row_fin (a j : Fin n) {f : G ℝ n → ℂ} {S : Set (G ℝ n)} (h : IsRightTranslationFinite S f) : IsRightTranslationFinite S (row a j * f) := by
  unfold IsRightTranslationFinite at h
  refine finiteUnder_of_rightTranslate_mem (⨆ i, (Submodule.span ℂ ((fun k => rt k f) '' S)).map (LinearMap.mulLeft ℂ (row a i))) fun k hk => ?_
  rw [rt_row_mul_eq_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i ⟨_, rightTranslate_mem_span_translates f hk, rfl⟩)
theorem row_der (a j : Fin n) (X : MM n) (g : G ℝ n) :
    HasDerivAt (fun t => row a j (g * matrixExpGL X t)) (∑ i, (X i j : ℂ) * row a i g) 0 := by
  have := (hasDerivAt_pi.1 (hasDerivAt_pi.1 (ent_deriv g X) a) j).ofReal_comp
  refine this.congr_deriv ?_
  simp [row, mul_apply, mul_comm]
theorem row_mul_lD_eq_sub_sum (a j : Fin n) {f : G ℝ n → ℂ} (h : SmoothG f) (X : MM n) :
    row a j * lD X f = lD X (row a j * f) - ∑ i, (X i j : ℂ) • (row a i * f) := funext fun g => by
  have := lD_eq_of_hasDerivAt (f := row a j * f) ((row_der a j X g).mul (hasDerivAt_lD_of_smoothG h X g))
  simp only [Pi.sub_apply, this, expG_zero, mul_one, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    Finset.sum_mul, mul_assoc]
  ring
theorem row_mul_rt (a j : Fin n) (f : G ℝ n → ℂ) (k : G ℝ n) :
    row a j * rt k f = rt k (∑ i, ((k⁻¹).val i j : ℂ) • (row a i * f)) := funext fun g => by
  have := row_mul a j (g * k) k⁻¹
  rw [mul_inv_cancel_right] at this
  simp only [rt, Pi.mul_apply, this, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
theorem orth {k : G ℝ n} (h : k ∈ MaximalCompactGL ℝ n) (a b : Fin n) : ∑ j, row a j k * row b j k = if a = b then 1 else 0 := by
  have h0 : k.val * k.valᴴ = 1 := mul_eq_one_comm.1 (mem_unitaryMaximalCompact.1 h)
  have := congrFun₂ h0 a b
  simp only [mul_apply, conjTranspose_apply, star_trivial, one_apply] at this
  simp only [row, ← ofReal_mul, ← ofReal_sum, this]
  split_ifs <;> simp
theorem chR_eq_mul_chR_succ_sub_one (e : ℕ) (u : ℂ) {x : ℝ} (h : x ≠ 0) : chR e u x = x * chR (e + 1) (u - 1) x := by
  have a : ((|x| : ℝ) : ℂ) ≠ 0 := by simpa using h
  rw [chR, chR, cpow_sub _ _ a, cpow_one, pow_succ]
  rcases lt_or_gt_of_ne h with l | l
  · simp only [abs_of_neg l, sign_neg l] at *; push_cast at *
    have : (x : ℂ) ≠ 0 := by simpa using h
    field_simp; simp
  · simp only [abs_of_pos l, sign_pos l] at *; field_simp; simp
theorem row_mul_mem_principalSeries {e : Fin (n + 1) → ℕ} {u : Fin (n + 1) → ℂ} {g} (h : g ∈ PrincipalSeriesSubmodule₂ (ch (eDn e) (lowerLastExponent u))) (j) :
    row (Fin.last n) j * g ∈ PrincipalSeriesSubmodule₂ (ch e u) := by
  refine ⟨smoothG_mul (smoothG_row _ _) h.1, row_fin _ _ h.2.1, fun b x hb => ?_⟩
  have a : row (Fin.last n) j (b * x) = b.val (Fin.last n) (Fin.last n) * row (Fin.last n) j x := by
    have z (c) (l : c ≠ Fin.last n) : b.val (Fin.last n) c = 0 := hb (Fin.lt_last_iff_ne_last.2 l)
    simp only [row, Units.val_mul, mul_apply]
    rw [Finset.sum_eq_single (Fin.last n) (fun c _ l => by rw [z c l, zero_mul]) (by simp)]
    simp
  simp only [Pi.mul_apply, a, h.2.2 b x hb, Fin.prod_univ_castSucc, ch, eDn, lowerLastExponent, Function.update_self,
    Function.update_of_ne (Fin.castSucc_ne_last _)]
  rw [chR_eq_mul_chR_succ_sub_one (e _) (u _) (tri_ne hb (Fin.last n))]; ring
theorem exists_mem_PR_eq_on_KK {F : G ℝ n → ℂ} (e : Fin n → ℕ) (u : Fin n → ℂ) (s : SmoothG F) (fd : IsRightTranslationFinite (MaximalCompactGL ℝ n) F)
    (h : ∀ t ∈ MaximalCompactGL ℝ n, t.val.BlockTriangular id → ∀ k ∈ MaximalCompactGL ℝ n, F (t * k) = (∏ c, (t.val c c : ℂ) ^ e c) * F k) :
    ∃ f ∈ PrincipalSeriesSubmodule₂ (ch e u), ∀ k ∈ MaximalCompactGL ℝ n, f k = F k := by
  obtain ⟨f, -, fK, -, fP⟩ := (LocalHarmonicAnalysis.Lr.ext n).2.2 (ch e u) F (fun _ => qc _ _) fun t ht b k hk => by
    rw [h t ht b k hk]; congr 1
    exact Finset.prod_congr rfl fun c _ => (realCharacter_of_eq_one_or_neg_one _ _ ((diagonal_sign_of_maximalCompact_triangular ht b).2 c)).symm
  unfold IsRightTranslationFinite at fd
  refine ⟨f, fP s (Submodule.finiteDimensional_of_le
    (S₂ := (Submodule.span ℂ ((fun k => rt k F) '' MaximalCompactGL ℝ n)).map (LinearMap.funLeft ℂ ℂ Subtype.val))
    (Submodule.span_le.2 ?_)), fK⟩
  rintro _ ⟨k, rfl⟩
  exact ⟨_, rightTranslate_mem_span_translates F k.2, rfl⟩
theorem extRow (a j : Fin n) {e e' : Fin n → ℕ} (u : Fin n → ℂ) {u' : Fin n → ℂ}
    (p : ∀ c, Even (e c) ↔ Even (e' c + if c = a then 1 else 0)) {h} (hh : h ∈ PrincipalSeriesSubmodule₂ (ch e' u')) :
    ∃ f ∈ PrincipalSeriesSubmodule₂ (ch e u), ∀ k ∈ MaximalCompactGL ℝ n, f k = (row a j * h) k := by
  refine exists_mem_PR_eq_on_KK e u (smoothG_mul (smoothG_row _ _) hh.1) (row_fin _ _ hh.2.1) fun t ht b k hk => ?_
  obtain ⟨d, s⟩ := diagonal_sign_of_maximalCompact_triangular ht b
  have x : row a j (t * k) = (∏ c, (t.val c c : ℂ) ^ (if c = a then 1 else 0)) * row a j k := by
    simp only [row, Units.val_mul, mul_apply]
    rw [Finset.sum_eq_single a (fun c _ l => by rw [d _ _ l.symm, zero_mul]) (by simp)]
    simp
  have y : ∏ c, (t.val c c : ℂ) ^ e c = (∏ c, (t.val c c : ℂ) ^ e' c) * ∏ c, (t.val c c : ℂ) ^ (if c = a then 1 else 0) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← pow_add]
    rcases s c with z | z
    · simp [z]
    · rw [z]; push_cast; exact neg_one_pow_congr (p c)
  simp only [Pi.mul_apply, x, y, PR_apply_mul_of_mem_KK hh ht b]; ring
variable (q : Adj n) {f : G ℝ n → ℂ}
theorem Fc_row_mul_of_ne {a : Fin n} (j) (h1 : a ≠ q.a) (h2 : a ≠ q.b) (m k) :
    Fc q m (row a j * f) k = row a j k * Fc q m f k := by
  rw [Fc, Fc, ← FI_const_mul]
  simp only [Pi.mul_apply, row, Units.val_mul, rr_val_eq_rot, rot_l, if_neg h1, if_neg h2]
theorem Fc_mul_of_two_frequencies {r : G ℝ n → ℂ} (s : SmoothG f) (x y : ℂ) (m k) (h : ∀ θ, r (rr q θ * k) = x * E 1 θ + y * E (-1) θ) :
    Fc q m (r * f) k = x * Fc q (m - 1) f k + y * Fc q (m + 1) f k := by
  have c := sl_cont q s k
  have c' (x : ℂ) (m) : Continuous fun θ => x * (E m θ * f (rr q θ * k)) := continuous_const.mul ((E_cont _).mul c)
  have : (fun θ => (r * f) (rr q θ * k)) = fun θ => x * (E 1 θ * f (rr q θ * k)) + y * (E (-1) θ * f (rr q θ * k)) :=
    funext fun θ => by rw [Pi.mul_apply, h]; ring
  rw [Fc, this, circleFourierIntegral_add (c' _ _) (c' _ _),
    FI_const_mul, FI_const_mul, FI_E_mul, FI_E_mul, sub_neg_eq_add]; rfl
theorem E_p (θ : ℝ) : E 1 θ = cos θ + sin θ * I := by simp [E, exp_mul_I]
theorem E_m (θ : ℝ) : E (-1) θ = cos θ - sin θ * I := by rw [E, exp_mul_I]; simp; ring
theorem Fc_row_b_mul (s : SmoothG f) (j m k) : Fc q m (row q.b j * f) k =
    (row q.b j k + I * row q.a j k) / 2 * Fc q (m - 1) f k + (row q.b j k - I * row q.a j k) / 2 * Fc q (m + 1) f k :=
  Fc_mul_of_two_frequencies q s _ _ m k fun θ => by
    have := I_sq
    simp only [row, Units.val_mul, rr_val_eq_rot, rot_l, if_neg q.ne.symm, if_true, E_p, E_m]; push_cast; grind
theorem Fc_row_a_mul (s : SmoothG f) (j m k) : Fc q m (row q.a j * f) k =
    -I * (row q.b j k + I * row q.a j k) / 2 * Fc q (m - 1) f k +
      I * (row q.b j k - I * row q.a j k) / 2 * Fc q (m + 1) f k :=
  Fc_mul_of_two_frequencies q s _ _ m k fun θ => by
    have := I_sq
    simp only [row, Units.val_mul, rr_val_eq_rot, rot_l, if_true, E_p, E_m]; push_cast; grind
end InducedModule.IsSignStableMul
end
end
section
open Matrix Complex
open scoped ContDiff
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.IsSignStableMul
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
variable {n : ℕ}
variable {e : Fin (n + 1) → ℕ} {u : Fin (n + 1) → ℂ} {D : Set (Adj (n + 1))} {κ : Adj (n + 1) → ℕ}
theorem a_ne (q : Adj (n + 1)) : Fin.last n ≠ q.a := (q.lt.trans_le (Fin.le_last _)).ne'
theorem good (g : Good e u D κ) : Good (eDn e) (lowerLastExponent u) D (kUp κ) := fun q hq => by
  obtain ⟨a, b⟩ := g q hq
  have := (a_ne q).symm
  by_cases h : q.b = Fin.last n
  · simp only [eDn, lowerLastExponent, kUp, h, if_true, Function.update_self, Function.update_of_ne this]
    rw [h] at a b
    exact ⟨by push_cast; linear_combination a, by grind⟩
  · simp only [eDn, lowerLastExponent, kUp, if_neg h, Function.update_of_ne h, Function.update_of_ne this]
    exact ⟨a, b⟩
theorem two (k0 : ∀ q ∈ D, 0 < κ q) {g} (hg : g ∈ PrincipalSeriesSubmodule₂ (ch (eDn e) (lowerLastExponent u))) :
    g ∈ PD (eDn e) (lowerLastExponent u) D (kUp κ) ↔ ∀ j, row (Fin.last n) j * g ∈ PD e u D κ := by
  refine ⟨fun h j => ⟨row_mul_mem_principalSeries hg j, fun q hq m l k hk => ?_⟩, fun h => ⟨hg, fun q hq m l k hk => ?_⟩⟩
  · have v := h.2 q hq
    by_cases b : q.b = Fin.last n
    · simp only [kUp, if_pos b] at v
      rw [abs_le] at l
      rw [← b, Fc_row_b_mul q hg.1, v _ (by rw [abs_le]; omega) k hk, v _ (by rw [abs_le]; omega) k hk]; simp
    · simp only [kUp, if_neg b] at v
      rw [Fc_row_mul_of_ne q j (a_ne q) (Ne.symm b), v m l k hk, mul_zero]
  · have v (j) := (h j).2 q hq
    by_cases b : q.b = Fin.last n
    · simp only [kUp, if_pos b] at l
      have key (m : ℤ) (l : |m| ≤ κ q) : Fc q (m - 1) g k = 0 ∧ Fc q (m + 1) g k = 0 := by
        have w (j) := v j m l k hk
        simp only [← b, Fc_row_b_mul q hg.1] at w
        have o1 := orth hk q.a q.a; have o2 := orth hk q.b q.b; have o3 := orth hk q.a q.b
        rw [if_pos rfl] at o1 o2; rw [if_neg q.ne] at o3
        have s1 : ∑ j, (row q.b j k * row q.b j k * (Fc q (m - 1) g k + Fc q (m + 1) g k) +
            row q.a j k * row q.b j k * (I * (Fc q (m - 1) g k - Fc q (m + 1) g k))) = 0 :=
          Finset.sum_eq_zero fun j _ => by linear_combination 2 * row q.b j k * w j
        have s2 : ∑ j, (row q.a j k * row q.b j k * (Fc q (m - 1) g k + Fc q (m + 1) g k) +
            row q.a j k * row q.a j k * (I * (Fc q (m - 1) g k - Fc q (m + 1) g k))) = 0 :=
          Finset.sum_eq_zero fun j _ => by linear_combination 2 * row q.a j k * w j
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, o1, o2, o3] at s1 s2
        have := I_sq
        constructor <;> grind
      have := k0 q hq
      rw [abs_le] at l
      by_cases c : m < 0 ∨ m = 0
      · simpa using (key (m + 1) (by rw [abs_le]; omega)).1
      · simpa using (key (m - 1) (by rw [abs_le]; omega)).2
    · simp only [kUp, if_neg b] at l
      have w (j) := v j m l k hk
      simp only [Fc_row_mul_of_ne q _ (a_ne q) (Ne.symm b)] at w
      have o := orth hk (Fin.last n) (Fin.last n)
      rw [if_pos rfl] at o
      rw [← one_mul (Fc q m g k), ← o, Finset.sum_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [mul_assoc, w, mul_zero]
theorem even_eDn_iff (c) : Even (eDn e c) ↔ Even (e c + if c = Fin.last n then 1 else 0) := by
  by_cases h : c = Fin.last n
  · simp [eDn, h]
  · simp [eDn, h]
theorem sum_row_mul_mem_principalSeries {g : Fin (n + 1) → G ℝ (n + 1) → ℂ} (h : ∀ j, g j ∈ PrincipalSeriesSubmodule₂ (ch (eDn e) (lowerLastExponent u))) :
    ∑ j, row (Fin.last n) j * g j ∈ PrincipalSeriesSubmodule₂ (ch e u) := Submodule.sum_mem _ fun j _ => row_mul_mem_principalSeries (h j) j
theorem three (dj : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → AdjacentPairsDisjoint p q) {f} (hf : f ∈ PD e u D κ) :
    ∃ g : Fin (n + 1) → G ℝ (n + 1) → ℂ, (∀ j, g j ∈ PD (eDn e) (lowerLastExponent u) D (kUp κ)) ∧ f = ∑ j, row (Fin.last n) j * g j := by
  choose g hg gK using fun j => extRow (Fin.last n) j (lowerLastExponent u) even_eDn_iff hf.1
  by_cases ex : ∃ p ∈ D, p.b = Fin.last n
  · obtain ⟨p, hp, b⟩ := ex
    let e' : Fin (n + 1) → ℕ := fun c => if c = p.a ∨ c = p.b then e c + 1 else e c
    have sy : AdjacentFourierRelation p e' e fun m => (m.sign : ℂ) := ⟨fun i x y => by simp [e', x, y], by simp only [e']; grind, fun m => by
      rw [Odd.neg_one_pow (by simp only [e']; grind)]; simp⟩
    obtain ⟨h, hh, gr, cm⟩ := ex_Gr (u := u) LocalHarmonicAnalysis.Lr.ext sy hf.1
    choose g' hg' gK' using fun j => extRow p.a j (e := eDn e) (lowerLastExponent u) (fun c => by
      have := p.ne
      rw [even_eDn_iff, ← b]; simp only [e']; grind) hh
    have P (j) : g j + I • g' j ∈ PrincipalSeriesSubmodule₂ (ch (eDn e) (lowerLastExponent u)) := add_mem (hg j) (Submodule.smul_mem _ _ (hg' j))
    refine ⟨fun j => g j + I • g' j, fun j => ⟨P j, fun q hq m l k hk => ?_⟩, K_ext hf.1 (sum_row_mul_mem_principalSeries P) fun k hk => ?_⟩
    · rw [Fc_add_of_smooth (hg j).1 (smoothG_smul _ (hg' j).1), Fc_const_smul, Fc_congr_on_KK (gK j) m hk, Fc_congr_on_KK (gK' j) m hk]
      by_cases c : q = p
      · subst c
        simp only [kUp, if_pos b] at l
        rw [abs_le] at l
        rw [← b, Fc_row_b_mul q hf.1.1, Fc_row_a_mul q hh.1, gr _ k hk, gr _ k hk]
        have x : (1 + ((m - 1).sign : ℂ)) * Fc q (m - 1) f k = 0 := by
          by_cases z : m - 1 < 0
          · simp [Int.sign_eq_neg_one_of_neg z]
          · rw [hf.2 q hq _ (by rw [abs_le]; omega) k hk, mul_zero]
        have y : (1 - ((m + 1).sign : ℂ)) * Fc q (m + 1) f k = 0 := by
          by_cases z : 0 < m + 1
          · simp [Int.sign_eq_one_of_pos z]
          · rw [hf.2 q hq _ (by rw [abs_le]; omega) k hk, mul_zero]
        have := I_sq
        grind
      · have d := dj q hq p hp c
        have nb : q.b ≠ Fin.last n := b ▸ d.2.2.2
        simp only [kUp, if_neg nb] at l
        rw [Fc_row_mul_of_ne q j (a_ne q) nb.symm, Fc_row_mul_of_ne q j d.1.symm d.2.2.1.symm, hf.2 q hq m l k hk,
          cm q m d.cm (hf.2 q hq m l) k hk]; simp
    · have o1 := orth hk (Fin.last n) (Fin.last n); have o2 := orth hk (Fin.last n) p.a
      rw [if_pos rfl] at o1; rw [if_neg (a_ne p)] at o2
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gK _ k hk, gK' _ k hk, mul_add,
        mul_left_comm _ I, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [← mul_assoc, ← Finset.sum_mul, o1, o2]; simp
  · refine ⟨g, fun j => ⟨hg j, fun q hq m l k hk => ?_⟩, K_ext hf.1 (sum_row_mul_mem_principalSeries hg) fun k hk => ?_⟩
    · have nb : q.b ≠ Fin.last n := fun x => ex ⟨q, hq, x⟩
      simp only [kUp, if_neg nb] at l
      rw [Fc_congr_on_KK (gK j) m hk, Fc_row_mul_of_ne q j (a_ne q) nb.symm, hf.2 q hq m l k hk, mul_zero]
    · have o1 := orth hk (Fin.last n) (Fin.last n)
      rw [if_pos rfl] at o1
      simp only [Finset.sum_apply, Pi.mul_apply, gK _ k hk, ← mul_assoc, ← Finset.sum_mul, o1, one_mul]
theorem four {N : Submodule ℂ (G ℝ n → ℂ)} (hN : IsGK N) (χ : Fin n → ℝ → ℂ) (a : Fin n) :
    ∃ M ≤ PrincipalSeriesSubmodule₂ χ, IsGK M ∧ ∀ g ∈ PrincipalSeriesSubmodule₂ χ, g ∈ M ↔ ∀ j, row a j * g ∈ N := by
  let M := PrincipalSeriesSubmodule₂ χ ⊓ ⨅ j, N.comap (LinearMap.mulLeft ℂ (row a j))
  have m (g) : g ∈ M ↔ g ∈ PrincipalSeriesSubmodule₂ χ ∧ ∀ j, row a j * g ∈ N := by simp [M]
  refine ⟨M, inf_le_left, fun g hg => ?_, fun g hg => by rw [m, and_iff_right hg]⟩
  obtain ⟨h, v⟩ := (m g).1 hg
  have s (c : Fin n → ℂ) : ∑ i, c i • (row a i * g) ∈ N := Submodule.sum_mem _ fun i _ => N.smul_mem _ (v i)
  refine ⟨h.1, h.2.1, fun k hk => (m _).2 ⟨rightTranslate_mem_principalSeriesKFinite h hk, fun j => ?_⟩, fun X => (m _).2 ⟨lie_lD_mem_prin h X, fun j => ?_⟩⟩
  · rw [row_mul_rt]; exact (hN _ (s _)).2.2.1 k hk
  · rw [row_mul_lD_eq_sub_sum a j h.1]; exact sub_mem ((hN _ (v j)).2.2.2 X) (s _)
end InducedModule.IsSignStableMul
namespace InducedModule
theorem principalSeriesMultipliers_holds : PrincipalSeriesMultipliers := fun n e u D κ g k0 dj =>
  ⟨IsSignStableMul.good g, fun _ hg => IsSignStableMul.two k0 hg, fun _ hf => IsSignStableMul.three dj hf, fun _ _ hN => IsSignStableMul.four hN _ (Fin.last n)⟩
end InducedModule
end
end
