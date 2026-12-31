import Gln.GaussianModel.FiniteCovers.Diffusion.Tower
import Gln.GaussianModel.FiniteCovers.Diffusion.PieceEstimates

noncomputable section
namespace FiniteCoverTheory.Diffusion
open GaussianFoundations GaussianFoundations.Rules Filter Topology MeasureTheory Set
open scoped ENNReal

variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} (F : Factor C) {α : Z → ℝ} {a b c h e r R M : ℝ} {n : ℕ}

def part (M' M : L.Sub Unit) (θ : Z) (t : ℝ) : ℝ := rk ((moved F θ t ⊔ M') ⊓ M) - rk M'

theorem continuous_part (M' M t) : Continuous (part F M' M · t) := by unfold part; fun_prop

theorem part_nonneg {M' M} (l : M' ≤ M) : 0 ≤ part F M' M := fun _ _ => sub_nonneg.2 (rk_mono (le_inf le_sup_right l))

theorem part_top : part F (base F 0) ⊤ = excess F := by ext; simp [part, excess, exc]

theorem exists_part_lt {M' M θ t u} (p : 0 ≤ t) (l : part F M' M θ t < u) : ∃ ε > 0, part F M' M θ (t + ε) < u := by
  have : Tendsto (fun ε => moved F θ (t + ε)) (𝓝[>] 0) (𝓝 (moved F θ t)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (((continuous_const_mul (speed F)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with ε (e : 0 < ε)
    rw [moved_eq, moved_eq, PartialRankEmbedding.dist_eq (X := base F _) (Y := base F _) _ (F.alg_K _) (F.alg_K _), dist_comm, dist_of_le (base_mono F (by linarith))]
    simpa using rk_base_le F p (by linarith : t ≤ t + ε)
  exact (eventually_mem_nhdsWithin.and ((((by fun_prop : Continuous fun N => rk ((N ⊔ M') ⊓ M) - rk M').tendsto _).comp this).eventually_lt_const l)).exists

variable [C.Wide] [C.Flat]

theorem exists_family [C.OneWidth] {f : Z → ℝ → ℝ} (o : IsOpenProfile α) (cont : ∀ t, Continuous (f · t)) (lt : comass α < a)
    (k : ∀ᶠ w : ℕ in atTop, ∫ u in Ioo 0 M, gap C (cutoffProfile α f u) a w ≤ R) (p : 0 < h) (q : 0 ≤ R) (l : n * h ≤ M) :
    ∃ u : Fin n → ℝ, (∀ j : Fin n, u j ∈ Ioo (j * h) (j * h + h) ∧ C.Fin (cutoffProfile α f (u j))) ∧ h * ∑ j, C.E (cutoffProfile α f (u j)) ≤ R := by
  have r := isOpenProfile_cutoffProfile o cont
  obtain ⟨w, k⟩ := eventually_atTop.1 (k.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass α)))
  replace k i := k (i + w) (by omega)
  have μ u i := (mass_mono (r u).profile o.profile (cutoffProfile_le o)).trans (k i).2
  have ν u := (comass_mono (r u).profile o.profile (cutoffProfile_le o)).trans_lt lt
  have int i := integrable_gap (C := C) o cont (k i).2 lt.le M
  let e (u) := ⨆ i : ℕ, ENNReal.ofReal (gap C (cutoffProfile α f u) a (i + w : ℕ))
  have total : ∫⁻ u in Ioo 0 M, e u ≤ .ofReal R := by
    rw [lintegral_iSup' (fun i => (int i).aemeasurable.ennreal_ofReal)
      (.of_forall fun u i j l => ENNReal.ofReal_le_ofReal (gap_mono (r u) (μ u i) (ν u).le (by gcongr)))]
    refine iSup_le fun i => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (int i) (.of_forall fun u => gap_nonneg (r u) (μ u i) (ν u).le)]
    exact ENNReal.ofReal_le_ofReal (k i).1
  let I (j : Fin n) := Ioo (j * h) (j * h + h)
  have gapless {i j : ℕ} (l : i < j) : i * h + h ≤ j * h := by rw [← add_one_mul]; gcongr; exact_mod_cast l
  have sub j : I j ⊆ Ioo 0 M := Ioo_subset_Ioo (by positivity) ((gapless j.2).trans l)
  have vol j : volume (I j) = .ofReal h := by simp [I]
  choose u mem le using fun j => exists_le_setLAverage (μ := volume) (s := I j) (f := e) (by simpa [vol]) (by simp [vol])
    ((AEMeasurable.iSup fun i => (int i).aemeasurable.ennreal_ofReal).mono_set (sub j))
  have sum : ENNReal.ofReal h * ∑ j, e (u j) ≤ .ofReal R := by
    refine le_trans ?_ ((lintegral_mono_set (iUnion_subset sub)).trans total)
    rw [lintegral_iUnion (fun _ => measurableSet_Ioo), tsum_fintype, Finset.mul_sum]
    · exact Finset.sum_le_sum fun j _ => ENNReal.mul_le_of_le_div' (by simpa only [setLAverage_eq, vol] using le j)
    · exact (pairwise_disjoint_on _).2 fun i j l => disjoint_left.2 fun x a b => by linarith [a.2, b.1, gapless (Fin.lt_def.1 l)]
  have ne j : e (u j) ≠ ∞ := ENNReal.sum_ne_top.1 (ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top (by simp) sum) (by simpa)).ne j (by simp)
  have fin j := fin_of_gap (C := C) (c := (e (u j)).toReal) (r (u j)) (ν _) <| (eventually_ge_atTop w).mono fun i l => by
    obtain ⟨i, rfl⟩ := le_iff_exists_add'.1 l
    exact (ENNReal.ofReal_le_iff_le_toReal (ne j)).1 (le_iSup_of_le i le_rfl)
  refine ⟨u, fun j => ⟨mem j, (fin j).1⟩, le_trans ?_ (ENNReal.toReal_le_of_le_ofReal q sum)⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal p.le, ENNReal.toReal_sum fun j _ => ne j]
  gcongr with j; exact (fin j).2

variable [Linear Z] [C.Subadditive] [C.Cancels] [C.Composes] {κ : Measure Z} {S : Zeros.Spectrum Z} (H : Cross.Solved C κ S)
include H

theorem integral_gap_le (o : IsOpenProfile α) (p : 0 ≤ h) (top : cut α h = α) (pos : 0 < n) (m : 2 * mass α ≤ n)
    (fin : ∀ t ≥ 0, C.Fin (cut α t) ∧ C.E (cut α t) + mass (cut α t) * comass (cut α t) ≤ c) (low : ∀ t ∈ Icc 0 h, ht (base F t) ≤ e)
    (b0 : 0 ≤ b) (r0 : 0 ≤ r) (near : ∀ θ, α θ ≠ 0 → excess F θ h ≤ r) :
    ∫ u in Ioo 0 (1 - rk (base F 0)), gap C (cutoffProfile α (excess F) u) (2 * comass α) n ≤ (e + speed F * h) * comass α + (3 + 4 * e) * c +
      mass α * (h1 ⊥ (base F 0) b + h0 (base F 0) ⊤ (-b) - ht (base F 0) + 2 * b * r) + b * h1 ⊥ (base F 0) (n - mass α) := by
  obtain ⟨G, w, d⟩ := C.exists_factor_eq F.countable pos
  obtain ⟨Y, y, ge, sec, le, deg⟩ := exists_subbundle F G H d o p top w m fin low
  obtain ⟨f, energy⟩ := fin h p
  rw [top] at f energy
  have μ := mass_nonneg o.profile
  have bB := bdl_coneBase F H 0
  have off : G.Off (base F 0) := by unfold base; member
  have i : Indep (base F 0) (G.K α) := G.indep' off.on (G.on_K α)
  have ⟨_, one⟩ := piece G f (by linarith) (continuous_part F ⊥ (base F 0)) (isSubbundlePair_bot bB) (Class.bot _) off.on (Bdl.inf bB y)
    (sup_le bot_le (inf_le_inf_left _ ge)) inf_le_left fun θ t q u l =>
      have ⟨ε, e, l⟩ := exists_part_lt F q l
      ⟨_, ε, e, by unfold moved; member, le_sup_right, l, inf_le_right.trans ((le θ t q ε).trans (sup_le_sup_right le_sup_left _))⟩
  have ⟨small, two⟩ := piece G f (by linarith) (continuous_part F (base F 0) ⊤) (isSubbundlePair_top bB) off.on (Class.top _) (Bdl.sup bB y)
    (sup_le_sup_left (inf_le_right.trans ge) _) le_top fun θ t q u l =>
      have ⟨ε, e, l⟩ := exists_part_lt F q l
      ⟨_, ε, e, by unfold moved; member, le_sup_right, l,
        sup_le (le_sup_right.trans le_sup_left) ((le θ t q ε).trans (sup_le_sup_right le_sup_left _))⟩
  have fub {M' M} (l : M' ≤ M) := integral_comass_sub_cutoffProfile_le (t := fun i => i * (h / n)) (m := n) o (continuous_part F M' M) (part_nonneg F l)
    (fun _ _ _ => by dsimp only; gcongr) (by simp) (by rwa [mul_div_cancel₀ _ (by positivity)]) (rk M - rk M')
  have sum := (add_le_add (fub (bot_le (a := base F 0))) (fub (le_top (a := base F 0)))).trans_eq <| Finset.sum_add_distrib.symm.trans <|
    Finset.sum_congr (g := fun i => rk (base F ((i + 1 : ℕ) * (h / n))) * comass (cut α ((i + 1 : ℕ) * (h / n)) - cut α (i * (h / n)))) rfl fun i _ => by
      have γ := (isOpen_cut (t := (i + 1 : ℕ) * (h / n)) o (by positivity)).profile.sub (isOpen_cut (t := i * (h / n)) o (by positivity)).profile
        (cut_mono (by gcongr; omega))
      rw [← integral_add (γ.integrable_mul (by unfold part; fun_prop)) (γ.integrable_mul (by unfold part; fun_prop)), comass, ← integral_const_mul]
      congr 1; ext θ
      rw [← (C.tr θ).rk_eq (X := base F _) (F.alg_K _), ← moved_eq, ← add_mul, ← add_mul, mul_assoc]; congr 1
      simp only [part, sup_bot_eq, inf_top_eq, rk_bot]; linarith [rk_sup_add_inf (moved F θ ((i + 1 : ℕ) * (h / n))) (base F 0)]
  have drop : 0 ≤ ∫ u in Ioo 0 (rk (base F 0) - rk (⊥ : L.Sub Unit)), gap C (cutoffProfile α (part F ⊥ (base F 0)) u) (2 * comass α) n := integral_nonneg fun u =>
    have r := isOpenProfile_cutoffProfile o (continuous_part F ⊥ (base F 0)) u
    gap_nonneg r (by linarith [mass_mono r.profile o.profile (cutoffProfile_le o)]) (by linarith [comass_mono r.profile o.profile (cutoffProfile_le o), comass_nonneg o.profile])
  replace small := small.trans <| le_trans (integral_mono ((integrable_const _).sub (integrable_of_monotone (mass_cutoffProfile_mono o (continuous_part F _ _)) _))
    ((integrable_const _).indicator measurableSet_Iic) fun u => by
      have q := (isOpenProfile_cutoffProfile o (continuous_excess F) u).profile
      simp only [part_top, indicator_apply, mem_Iic]; split_ifs with l
      · linarith [mass_nonneg q]
      · refine sub_nonpos.2 (mass_mono o.profile q fun θ => ?_)
        obtain z | z := eq_or_ne (α θ) 0
        exacts [z.trans_le (cutoffProfile_nonneg o), (congrFun top θ).ge.trans (cut_le_cutoffProfile o p (by linarith [near θ z]))]) (integral_ite_le r0 μ _)
  have rank : mass α * rk (base F 0) - h1 ⊥ (base F 0) (n - mass α) ≤ n * (rk Y - rk (G.K α)) := by
    have x := G.rk_Γ _ off
    have y := G.rk_Γ_K _ o.profile le_rfl off
    rw [G.T_width, inf_top_eq] at y
    rw [w] at x y
    have := mul_le_mul_of_nonneg_left (rk_mono (sup_le sec ge)) n.cast_nonneg
    linear_combination this - x + y - n * rk_sup_add_inf (G.Γ (base F 0)) (G.K α) + h0_sub_h1 ⊥ (base F 0) (n - mass α) -
      h0_sub_h1 ⊥ (base F 0) n + h1_nonneg (isSubbundlePair_bot bB) n + mass α * rk_bot (α := L.Sub Unit)
  have hts : ht (base F 0 ⊔ G.K α) + ht (base F 0 ⊓ G.K α) = ht (base F 0) + ht (G.K α) := by
    rw [i.ht_sup bB (G.bundle_kernel_of_finite f), i.ht_inf bB (G.bundle_kernel_of_finite f)]; ring
  specialize one b
  specialize two (-b)
  simp only [w, part_top, bot_sup_eq, top_inf_eq, rk_top, Nat.card_unique, Nat.cast_one] at one two small sum
  linear_combination one + two + drop + (n : ℝ) * sum + deg + energy + 2 * b * small + b * rank + (n : ℝ) * (ht_sup_add_inf bB y - hts) -
    n * b * (rk_sup_add_inf (base F 0) Y - rk_sup_add_inf (base F 0) (G.K α)) + mass α * h0_sub_h1 ⊥ (base F 0) b +
    mass α * ht_bot (L := L) (ι := Unit) - (mass α * b + C.E α + mass α * comass α) * rk_bot (α := L.Sub Unit)

end FiniteCoverTheory.Diffusion
