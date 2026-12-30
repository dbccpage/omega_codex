import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.NonnegativeDirichletSeries
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.InverseRoots
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
namespace ArtinSoluble.X.A12
open ArtinGalois ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Par ArtinGaloisProofs.a12_l1d ArtinGaloisProofs.a12_ht
open Complex (I)

theorem isobaricSeries_properties : ArtinGalois.BaseChangeLemmaOfInputs.AuxiliaryOfFormOperations := by
  classical
  intro _ hT _ a ε r hL F _ _ _ R
  obtain ⟨w⟩ : Nonempty (RamanujanSelberg.Pl F) := let ⟨P, m⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers F)
    ⟨P, m.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField m (NumberField.RingOfIntegers.not_isField F)⟩
  have two (v : RamanujanSelberg.Pl F) : 2 ≤ (LocalCorrespondence.lf v).q := Nat.one_lt_cast.1 (ArtinGaloisProofs.SmallParameterLocalFactorBounds.qR_one_lt _)
  let q (v : RamanujanSelberg.Pl F) : ℕ+ := ⟨_, two_pos.trans_le (two v)⟩
  have q1 (v) : (1 : ℝ) ≤ q v := Nat.one_le_cast.2 (q v).pos
  obtain ⟨d, ed⟩ : ∃ d, ∑ _ : Fin 2, ∑ _ : Fin 2, R * R = d := ⟨_, rfl⟩
  refine ⟨(2 * d : ℕ), fun σ hσ => ⟨max (q w) ((q w : ℝ) ^ ((2 * d : ℕ) * σ)), fun h η E t hh hη => ?_⟩⟩
  have sp (i) := (hh i).1.1
  obtain ⟨Φ, hΦ⟩ := exists_frobs (F := F) hT
  choose B unr le using fun i => InverseRoots₂.exists_bad hT (sp i)
  have gd (i j) := rankinSelberg_gd_and_rank_le hT hL (sp i) (sp j) (hh i).2 (hh j).2 (hη i j).1
  obtain ⟨τ, τ0, τ1⟩ : ∃ τ : Fin 2 → ℝ, τ 0 = t ∧ τ 1 = 0 := ⟨![t, 0], rfl, rfl⟩
  choose! x hx ex using fun i j (s : ℂ) (o : 1 < s.re) => (hη i j).2.2 Φ hΦ (s + (τ i - τ j) * I) (by simpa)
  obtain ⟨z, hz⟩ : ∃ z : RamanujanSelberg.Pl F → Fin 2 → ℂ, ∀ v i j s, (q v : ℂ) ^ (-(s + (τ i - τ j) * I)) = (q v : ℂ) ^ (-s) * (z v i * starRingEnd ℂ (z v j)) := by
    refine ⟨fun v i => .exp (-(Real.log (q v) * τ i * I)), fun v i j s => ?_⟩
    simp only [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (q v).ne_zero), ← Complex.exp_conj, ← Complex.exp_add, map_neg, map_mul, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.natCast_log]
    ring_nf
  have z0 (v i j) : z v i * starRingEnd ℂ (z v j) = (q v : ℂ) ^ (-((τ i - τ j) * I)) := by simpa using (hz v i j 0).symm
  have key := @InverseRoots₂.exists_series (fun s => ∏ i, ∏ j, x i j s) _ q two (fun v => ∑ i, ∑ j, (rt ((η i j).fin v) (Φ v)).map (· * (z v i * starRingEnd ℂ (z v j))))
    (fun v c m => ?bd) d (fun v => ?card) ({w} ∪ (B 0 ∪ B 1)) (fun v n m => ?pos) w (by simp) ?one fun s o => ?prod
  case bd =>
    simp only [Multiset.mem_sum, Multiset.mem_map] at m
    obtain ⟨i, -, j, -, c, m, rfl⟩ := m
    obtain ⟨y, m, n, e⟩ := exists_eigenvector_of_mem_frobeniusRoots _ _ m
    rw [z0, norm_mul, Complex.norm_natCast_cpow_of_pos (q v).pos]
    refine le_trans (b := ‖c‖) (by simp) <| (norm_frobenius_eigenvalue_ker_monodromy_le ((gd i j).1 v _ (hΦ v)) n ((mem_inertiaInvariantKernel_iff _ _).1 m).2 e).trans (Real.rpow_le_self_of_one_le (q1 v) (sub_le_self _ (by positivity)))
  case card =>
    simp only [← ed, Multiset.card_sum, Multiset.card_map]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (card_frobeniusRoots_le _ _).trans ((gd i j).2 ⟨v⟩)
  case pos =>
    simp only [Finset.mem_union, not_or] at n
    choose V hV using fun i => InverseRoots₂.exists_unr hT (sp i) hL (unr i v ((Fin.forall_fin_two (p := (v ∉ B ·))).2 n.2 i))
    refine ⟨_, Complex.normSq_nonneg (∑ i, ((rt (V i) (Φ v)).map (· ^ m)).sum * z v i ^ m), ?_⟩
    simp only [fun i j => InverseRoots₂.inverseRoots_eq_pairProducts hT (sp i) hL (sp j) (hη i j).1 (hV i) (hV j) (hΦ v), ← Complex.mul_conj, Fin.sum_univ_two, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, Function.comp_def, sum_pairProducts_pow₂, map_add, map_mul, map_pow]
    ring
  case one => exact Multiset.mem_sum.2 ⟨0, by simp, Multiset.mem_sum.2 ⟨0, by simp, by simpa [z0] using InverseRoots₂.one_mem_inverseRoots hT (sp 0) hL (hη 0 0).1 w (Φ w)⟩⟩
  case prod =>
    refine (hasProd_prod fun i _ => hasProd_prod fun j _ => hx i j s o).congr_fun fun v => ?_
    have this (i j) : ((η i j).fin v).WeilDeligneLFactorInv (Φ v) (s + (τ i - τ j) * I) = pol ((rt ((η i j).fin v) (Φ v)).map (· * (z v i * starRingEnd ℂ (z v j)))) ((q v : ℂ) ^ (-s)) := by
      rw [Linv_eq_prod_rt, show (LocalCorrespondence.lf v).q = q v from rfl, hz, pol, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun c _ => by rw [Function.comp_apply]; ring)
    simp only [this, Fin.sum_univ_two, Fin.prod_univ_two, InverseRoots₂.pol_add, mul_inv]
  obtain ⟨b, H, b0, b1, df, bd, ser⟩ := key
  have c1 := one_le_mul_of_one_le_of_one_le (cond_one_le (h 0)) (cond_one_le (h 1))
  refine ⟨b, H, q w, b0, two w, (le_max_left ..).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow c1 (by positivity))), b1, df,
    fun s o => (bd σ hσ s o).trans ?_, fun s o => ⟨(ser s o).LSeriesSummable, ?_⟩⟩
  · have un {S T : Finset (RamanujanSelberg.Pl F)} {a b : ℝ} (x : ∏ v ∈ S, (q v : ℝ) ≤ a) (y : ∏ v ∈ T, (q v : ℝ) ≤ b) : ∏ v ∈ S ∪ T, (q v : ℝ) ≤ a * b := by
      refine le_trans ?_ (mul_le_mul x y (by positivity) (le_trans (by positivity) x))
      rw [← Finset.prod_union_inter]; exact le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun v _ => q1 v)
    refine (Real.rpow_le_rpow (by positivity) (un (Finset.prod_singleton _ w).le (un (le 0) (le 1))) (by positivity)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]; gcongr; apply le_max_right
  replace ex (i j) := ex i j s o
  simp only [Fin.forall_fin_two, τ0, τ1, sub_self, zero_mul, add_zero, Complex.ofReal_zero, sub_zero, zero_sub, neg_mul, ← sub_eq_add_neg] at ex
  rw [(ser s o).LSeries_eq, ex.1.1, ex.1.2, ex.2.1, ex.2.2, sub_add_eq_add_sub, sub_right_comm s 1]
  simp only [Fin.prod_univ_two]; ring

end ArtinSoluble.X.A12
