import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.NoShifts.SpectralNorms
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.NoShifts.HookSchurFunctions
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.NoShifts.AbelRandomDirichletSeries
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricExponents.Main
noncomputable section
namespace ArtinSoluble.X.Fr.Shift
open MeasureTheory Filter Topology
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGaloisProofs.e_e23 ArtinGaloisProofs.WeakTransferDataEquality
open ArtinGalois.Pair (Dat)
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)} {ν : Measure (Dat k)}

variable (r Sg ν) in
def OneSieve : Prop := ∃ S : RamanujanSelberg.Pl k → (Fin r → ℤ) → (Fin r → ℂ) → ℂ, (∀ v, IsSchur (S v)) ∧ ∃ C ≥ (0 : ℝ),
  ∀ (F : Finset (RamanujanSelberg.Pl k × ℕ)) (l : ℕ → Fin r → ℤ) (a : RamanujanSelberg.Pl k × ℕ → ℂ), ∀ Y > (0 : ℝ),
    Set.InjOn (fun p : RamanujanSelberg.Pl k × ℕ => (Pi.single p.1 (l p.2) : RamanujanSelberg.Pl k → Fin r → ℤ)) F →
    (∀ p ∈ F, p.1 ∉ Sg ∧ (Antitone (l p.2) ∧ ∀ b : Fin r, b.1 + 1 = r → l p.2 b = 0) ∧ RamanujanSelberg.q p.1 ^ (∑ b, l p.2 b) ≤ Y) →
    Mean ν (fun x => ∑ p ∈ F, a p * S p.1 (l p.2) (roots r x p.1)) (C * (Y + ∑ p ∈ F, ‖a p‖ ^ 2))

theorem oneSieve [NumberField.IsCMField k] (sat : SatakeG) (sv : Sieve) {Z : Fix k r} (hr : 0 < r) {h} (unr : Z.Unr Sg) (hc : Continuous h)
    (hs : HasCompactSupport h) (hK : ∀ v ∉ Sg, (∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding v x) = h g ∧ h (RamanujanSelberg.finitePlaceEmbedding v x * g) = h g) ∧
      ∀ g, h g ≠ 0 → cpt v g ∈ RamanujanSelberg.KO v r) (sp : Z.IsSphericalSpectralMeasure Sg (Z.P h) ν) (hw : Z.L2 Sg (Z.P h)) : OneSieve r Sg ν := by
  have (v : RamanujanSelberg.Pl k) (l : Fin r → ℤ) (hl : Antitone l) : ∃ (s : Finset (GL (Fin r) (v.adicCompletion k))) (c : _ → ℂ),
      ∀ t : Fin r → ℂ, (∀ b, t b ≠ 0) → weylNumeratorGL l t = (∑ g ∈ s, c g * sphericalHeckeEigenvalue₂ v t g⁻¹) * weylNumeratorGL 0 t := by
    obtain ⟨ϖ, hϖ⟩ := exists_unif v
    obtain ⟨s, c, -, e⟩ := (sat k v r).2 ϖ l hϖ hl
    exact ⟨s.map ⟨_, inv_injective⟩, fun g => c g⁻¹, by simpa only [Finset.sum_map, Function.Embedding.coeFn_mk, inv_inv] using e⟩
  choose! s c e using this
  have sch v : IsSchur fun l t => ∑ g ∈ s v l, c v l g * sphericalHeckeEigenvalue₂ v t g⁻¹ := fun l t ht =>
    ⟨tendsto_finset_sum _ fun g _ => .const_mul _ (continuousAt_heckeEigenvalue _ ht), fun hl => (e v l hl t ht).symm⟩
  obtain ⟨C, H⟩ := sv k r Z hr Sg h unr hc hs hK
  have := sp.1
  refine ⟨_, sch, (1 + ν.real .univ) * (|C| + 1), by positivity, fun F l a Y hY inj hF => ?_⟩
  let L (p : RamanujanSelberg.Pl k × ℕ) : RamanujanSelberg.Pl k → Fin r → ℤ := Pi.single p.1 (l p.2)
  let T := F.image (·.1)
  have hT : ∀ v ∈ T, v ∉ Sg := Finset.forall_mem_image.2 fun p hp => (hF p hp).1
  have mem {p} (hp : p ∈ F) : p.1 ∈ T := Finset.mem_image_of_mem _ hp
  let ι := F.equivFin.symm
  have re {M : Type} [AddCommMonoid M] (f : _ → M) : ∑ p ∈ F, f p = ∑ i, f (ι i) := (F.sum_coe_sort f).symm.trans (ι.sum_comp _).symm
  have le := H Y _ (fun i => a (ι i)) (fun i => L (ι i)) T (fun i v => s v (L (ι i) v)) (fun i v => c v (L (ι i) v))
    (Finset.disjoint_left.2 hT) (fun i j k => ι.injective (Subtype.ext (inj (ι i).2 (ι j).2 k))) fun i => by
      beta_reduce
      generalize ι i = p
      have an v : Antitone (L p v) ∧ ∀ b : Fin r, b.1 + 1 = r → L p v b = 0 := by
        simp only [L, Pi.single_apply]; split_ifs
        exacts [(hF p p.2).2.1, ⟨antitone_const, fun _ _ => rfl⟩]
      refine ⟨fun v hv => Pi.single_eq_of_ne (ne_of_mem_of_not_mem (mem p.2) hv).symm _, an, ?_, fun v _ => e v _ (an v).1⟩
      rw [Finset.prod_eq_single_of_mem _ (mem p.2) fun v _ n => by simp [L, n]]
      simpa [L] using (hF p p.2).2.2
  obtain ⟨int, eq⟩ := graph_norm sp hw (Submodule.sum_mem _ fun p (_ : p ∈ F) => Submodule.smul_mem _ (a p)
    (foldr_mem (fun v => s v (L p v)) (fun v => c v (L p v)) T.toList fun v h => hT v (Finset.mem_toList.1 h)))
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_map_toList] at int eq
  rw [re (M := RamanujanSelberg.G k r → ℂ)] at eq
  rw [← re fun p => ‖a p‖ ^ 2] at le
  have hA : 0 ≤ ∑ p ∈ F, ‖a p‖ ^ 2 := by positivity
  generalize ∑ p ∈ F, ‖a p‖ ^ 2 = A at *
  have hB : 0 < (|C| + 1) * (Y + A) := by positivity
  have CB : C * √(Y * A) ≤ (|C| + 1) * (Y + A) := mul_le_mul (by linarith [le_abs_self C])
    (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [hY, hA]⟩) (by positivity) (by positivity)
  rw [mul_assoc]
  generalize (|C| + 1) * (Y + A) = B at *
  replace eq := eq.trans_le (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hB.le (le.trans (ENNReal.ofReal_le_ofReal CB))) 2)
  refine ⟨_, (int.div_const B).add (integrable_const B), (ae_roots sp).mono fun x hx => ?_, ?_⟩
  · have am (y : ℂ) : ‖y‖ ≤ ‖y‖ ^ 2 / B + B := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hB]; nlinarith only [sq_nonneg (‖y‖ - B), sq_nonneg B, sq_nonneg ‖y‖]
    refine (congrArg norm (Finset.sum_congr rfl fun p hp => congrArg _ ?_)).trans_le (am _)
    rw [Finset.prod_eq_single_of_mem _ (mem hp) fun v hv n => ?_]
    · simp only [L, Pi.single_eq_same, (hx _ (hF p hp).1).2]
    · simp only [L, Pi.single_eq_of_ne n, (hx v (hT v hv)).2]; exact (sch v).zero (roots_ne x v)
  · rw [integral_add' (int.div_const B) (integrable_const B), integral_div, integral_const, add_mul, one_mul]
    exact add_le_add ((div_le_iff₀ hB).2 (eq.trans_eq (sq B))) le_rfl

def wt (p : RamanujanSelberg.Pl k × ℕ) : ℝ := (p.2 + 1) * .log (RamanujanSelberg.q p.1)

theorem two_le (v : RamanujanSelberg.Pl k) : 2 ≤ RamanujanSelberg.q v := Nat.ofNat_le_cast.2 (Nat.one_lt_cast.1 (SymplecticTransfer.one_lt_residueCard₇ v))
theorem q_pos (v : RamanujanSelberg.Pl k) : 0 < RamanujanSelberg.q v := SymplecticTransfer.residueCard_pos₃ v
theorem wt_nonneg (p : RamanujanSelberg.Pl k × ℕ) : 0 ≤ wt p := mul_nonneg (by positivity) (Real.log_nonneg (one_le_two.trans (two_le _)))

theorem summable_wt {σ : ℝ} (h : 1 < σ) : Summable fun p : RamanujanSelberg.Pl k × ℕ => RamanujanSelberg.q p.1 ^ p.2 / .exp (σ * wt p) := by
  refine ((SymplecticTransfer.summable_residueCard_rpow_neg₂ (F := k) h).mul_of_nonneg (summable_geometric_of_lt_one (r := 2 ^ (1 - σ)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))) (fun v => Real.rpow_nonneg (q_pos v).le _)
    fun _ => by simp only [Pi.zero_apply]; positivity).of_nonneg_of_le (fun p => by have := q_pos p.1; positivity) fun p => ?_
  have q := q_pos p.1
  calc _ = RamanujanSelberg.q p.1 ^ (-σ) * (RamanujanSelberg.q p.1 ^ (1 - σ)) ^ p.2 := by
        rw [← Real.rpow_natCast (RamanujanSelberg.q p.1)]
        simp only [Real.rpow_def_of_pos q, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_sub, wt]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_nonpos two_pos (two_le _) (by linarith)) _) (by positivity)

theorem wt_fin (u) : {p : RamanujanSelberg.Pl k × ℕ | wt p < u}.Finite :=
  (eventually_cofinite.1 ((summable_wt (k := k) one_lt_two).tendsto_cofinite_zero.eventually_lt_const (show 0 < 1 / Real.exp (2 * u) by positivity))).subset
    fun p (h : wt p < u) => not_lt.2 (div_le_div₀ (pow_pos (q_pos _) _).le (one_le_pow₀ (one_le_two.trans (two_le _))) (Real.exp_pos _) (by gcongr))

theorem OneSieve.pow (h : OneSieve r Sg ν) (ae : ∀ᵐ x ∂ν, ∀ v ∉ Sg, (∀ m, x v m = ∑ i, roots r x v i ^ m) ∧ ‖∏ i, roots r x v i‖ = 1)
    {σ : ℝ} (hσ : 1 < σ) : ∃ C ≥ (0 : ℝ), ∀ (F : Finset (RamanujanSelberg.Pl k × ℕ)) (a : RamanujanSelberg.Pl k × ℕ → ℂ), ∀ Y > (0 : ℝ),
      (∀ p ∈ F, p.1 ∉ Sg ∧ .exp (σ * wt p) ≤ Y) → Mean ν (fun x => ∑ p ∈ F, a p * x p.1 (p.2 + 1)) (C * (Y + ∑ p ∈ F, ‖a p‖ ^ 2)) := by
  obtain ⟨S, hS, C, hC, H⟩ := h
  let ω (p : RamanujanSelberg.Pl k × ℕ) := RamanujanSelberg.q p.1 ^ p.2 / .exp (σ * wt p)
  have ω0 p : 0 < ω p := div_pos (pow_pos (q_pos _) _) (Real.exp_pos _)
  obtain ⟨K, K1, hK⟩ : ∃ K ≥ 1, ∀ F : Finset _, ∑ p ∈ F, ω p ≤ K :=
    ⟨_, le_max_left _ _, fun F => le_max_of_le_right ((summable_wt hσ).sum_le_tsum F fun p _ => (ω0 p).le)⟩
  refine ⟨r * (C * K), by positivity, fun F a Y hY hF => ?_⟩
  have one (j : Fin r) : Mean ν (fun x => ∑ p ∈ F with j.1 ≤ p.2, a p * S p.1 (hook (p.2 + 1 - j) j) (roots r x p.1))
      (C * (K * Y + ∑ p ∈ F with j.1 ≤ p.2, ‖a p‖ ^ 2)) := by
    by_cases last : j.1 + 1 = r
    · refine (Mean.sum _ (B := fun p => C * (ω p * Y + ‖a p‖ ^ 2)) fun p hp => ?_).mono (.of_forall fun _ => le_rfl) ?_
      · obtain ⟨hp, le⟩ := Finset.mem_filter.1 hp
        obtain ⟨n, ln, z, e⟩ : ∃ n ≤ p.2, (r = 1 → n = 0) ∧ ∃ d : ℕ, hook (r := r) (p.2 + 1 - j) j = (d : Fin r → ℤ) + hook n 0 := by
          by_cases h : r = 1
          · exact ⟨0, by omega, fun _ => rfl, p.2 + 1, funext fun i => by simp only [hook, Pi.add_apply, Pi.natCast_apply]; split_ifs <;> omega⟩
          · exact ⟨p.2 - j, by omega, by omega, 1, funext fun i => by simp only [hook, Pi.add_apply, Pi.natCast_apply]; split_ifs <;> omega⟩
        obtain ⟨d, e⟩ := e
        refine (H {p} (fun _ => hook n 0) a _ (mul_pos (ω0 p) hY) (by simp) ?_).mono (ae.mono fun x hx => ?_) (by simp)
        · simp only [Finset.mem_singleton, forall_eq, sum_hook n j.pos, zpow_natCast]
          refine ⟨(hF p hp).1, ⟨hook_anti (.inr rfl), fun b hb => by simp only [hook]; split_ifs <;> omega⟩,
            (pow_le_pow_right₀ (one_le_two.trans (two_le _)) ln).trans ?_⟩
          exact (div_mul_cancel₀ _ (Real.exp_ne_zero _)).ge.trans (mul_le_mul_of_nonneg_left (hF p hp).2 (ω0 p).le)
        · rw [Finset.sum_singleton, norm_mul, norm_mul, e]
          clear e
          induction d with
          | zero => simp
          | succ d ih =>
            rwa [Nat.cast_succ, add_comm _ 1, add_assoc, (hS _).shift (roots_ne x _) (l := (d : Fin r → ℤ) + hook n 0) ((hook_anti (.inr rfl)).const_add (d : ℤ)),
              norm_mul, (hx _ (hF p hp).1).2, one_mul]
      · rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]; gcongr; exact hK _
    refine H _ (fun m => hook (m + 1 - j) j) a _ (by positivity) (fun p hp p' hp' e => ?_) fun p hp => ?_
    · have := congrFun₂ e p.1 ⟨0, j.pos⟩
      have l := (Finset.mem_filter.1 hp).2
      by_cases h : p.1 = p'.1
      · exact Prod.ext h (by simp [h, hook] at this; omega)
      · simp [h, hook] at this; omega
    · obtain ⟨hp, le⟩ := Finset.mem_filter.1 hp
      refine ⟨(hF p hp).1, ⟨hook_anti (by omega), fun b hb => by simp only [hook]; split_ifs <;> omega⟩,
        le_trans ?_ ((hF p hp).2.trans (le_mul_of_one_le_left hY.le K1))⟩
      rw [sum_hook _ j.2, zpow_natCast, Nat.sub_add_cancel (by omega), ← Real.rpow_natCast, Real.rpow_def_of_pos (q_pos _), mul_comm, Nat.cast_succ]
      exact Real.exp_le_exp.2 (le_mul_of_one_le_left (wt_nonneg p) hσ.le)
  refine (Mean.sum (α := Fin r) .univ (B := fun _ : Fin r => C * K * (Y + ∑ p ∈ F, ‖a p‖ ^ 2))
    (f := fun j x => (-1) ^ j.1 * ∑ p ∈ F with j.1 ≤ p.2, a p * S p.1 (hook (p.2 + 1 - j) j) (roots r x p.1))
    fun j _ => (one j).mono (by simp) ?_).mono (ae.mono fun x hx => (congrArg norm ?_).le) (by simp [mul_assoc])
  · rw [mul_assoc, mul_add K]
    gcongr
    exact (Finset.sum_le_sum_of_subset_of_nonneg (F.filter_subset _) fun _ _ _ => sq_nonneg _).trans (le_mul_of_one_le_left (by positivity) K1)
  · simp only [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(hx _ (hF p hp).1).1, (hS p.1).psum (roots_ne x _), Finset.mul_sum]
    simp only [mul_ite, mul_zero, mul_left_comm]

end ArtinSoluble.X.Fr.Shift
