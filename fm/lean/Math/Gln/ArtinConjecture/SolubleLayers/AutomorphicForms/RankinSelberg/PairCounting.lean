import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PairEulerProduct
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PairTwists
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PairCountingAnalytic
open NumberField Filter Topology
namespace ArtinGaloisProofs.a12_l1d.PairCounting
open ArtinGalois ArtinGalois.Aut ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Par ArtinSoluble.X.A12
open LocalCorrespondence (lf WD)
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem exists_rankinSelbergFamily_isFin (hT : Tree) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (f g : RamanujanSelberg.Form k) (hf : IsNormalizedForm f) (hg : IsNormalizedForm g) :
    ∃ η E, IsRankinSelbergFamily r f g η ∧ IsFin η (fun s => (s - 1) ^ δ f g) E := by
  have one : ∀ h : RamanujanSelberg.Form k, Sph h.φ → ∃ φ, OfForm r h φ := fun h hh => by
    obtain ⟨φ, θ, hθ, -⟩ := (hT.comp a ε r hL k (Par.single h) (fun _ => hh)).1
    exact ⟨θ (0 : Fin 1), hθ (0 : Fin 1)⟩
  obtain ⟨φ, hφ⟩ := one f hf.1
  obtain ⟨ψ, hψ⟩ := one g hg.1
  obtain ⟨ψ', hd⟩ := ArtinGaloisProofs.LocalParameterResInd.ex_dual ψ
  obtain ⟨η, ht⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_tensor_family₃ φ ψ'
  have hη : IsRankinSelbergFamily r f g η := ⟨φ, ψ, ψ', hφ, hψ, hd, ht⟩
  have hR := hT.rankinSelbergFinitePart₂ a ε r hL k f g η hf.1 hg.1 hη
  by_cases hn : Pair.Near f g
  · obtain ⟨E, hE, -, -⟩ := hR.2 0 ((ArtinGaloisProofs.a12_ht.tw_zero f g).2 hn)
    exact ⟨η, E, hη, by simpa [δ, if_pos hn] using hE⟩
  · obtain ⟨E, hE, -, -⟩ := hR.1 fun t ht' => by
      have := tw_shift hT f g hf hg t ht'
      subst this
      exact hn ((ArtinGaloisProofs.a12_ht.tw_zero f g).1 ht')
    exact ⟨η, E, hη, by simpa [δ, if_neg hn, Pi.one_def] using hE⟩

theorem two_le (w : RamanujanSelberg.Pl k) : (2 : ℝ) ≤ (lf w).q := Nat.ofNat_le_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm w)
theorem one_le (w : RamanujanSelberg.Pl k) : (1 : ℝ) ≤ (lf w).q := one_le_two.trans (two_le w)

theorem pow_le_pow₀ {x y : ℝ} {m n : ℕ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : 1 ≤ y) (e : m ≤ n) : x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ h0 h m).trans (pow_le_pow_right₀ h1 e)

theorem norm_pol_le (e : ℤ) {M : Multiset ℂ} {u : ℂ} {b : ℝ} {d : ℕ} (hb : 1 ≤ b) (hd : M.card ≤ d) (h : ∀ c ∈ M, ‖1 - u * c‖ ^ e ≤ b) : ‖pol M u‖ ^ e ≤ b ^ d := by
  refine le_trans ?_ (pow_le_pow_right₀ hb hd)
  clear hd
  induction M using Multiset.induction_on with
  | empty => simp [pol]
  | cons c M ih =>
    rw [Multiset.forall_mem_cons] at h
    rw [pol, Multiset.map_cons, Multiset.prod_cons, norm_mul, mul_zpow, Multiset.card_cons, pow_succ']
    exact mul_le_mul h.1 (ih h.2) (by positivity) (by positivity)

noncomputable def nm (p : RamanujanSelberg.Pl k × ℕ) : ℝ := ((lf p.1).q : ℝ) ^ (p.2 + 1)
theorem residueCard_le_primePowerNorm (p : RamanujanSelberg.Pl k × ℕ) : (lf p.1).q ≤ nm p := le_self_pow₀ (one_le _) p.2.succ_ne_zero
theorem two_le_primePowerNorm₂ (p : RamanujanSelberg.Pl k × ℕ) : 2 ≤ nm p := (two_le _).trans (residueCard_le_primePowerNorm p)

variable (k) in
theorem exists_weight : ∃ L : ℕ, ∀ s : Finset (RamanujanSelberg.Pl k × ℕ), ∑ p ∈ s, (nm p ^ L)⁻¹ ≤ 1 / 2 := by
  have s : Summable fun w : RamanujanSelberg.Pl k => (((lf w).q : ℝ) ^ 2)⁻¹ := (ArtinGaloisProofs.a12_ht.q_summable (F := k) one_lt_two).congr fun w => by
    rw [show RamanujanSelberg.q w = (lf w).q from rfl, Real.rpow_neg (by positivity), Real.rpow_two]
  obtain ⟨S, s⟩ := s.mul_of_nonneg summable_geometric_two (fun _ => by simp) fun _ => by simp
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (2 * S) one_lt_two
  refine ⟨2 + 1 + L, fun t => ((Finset.sum_le_sum fun p _ => ?_).trans (sum_le_hasSum t (fun _ _ => by positivity) (s.mul_right (2 ^ L)⁻¹))).trans ?_⟩
  · have := two_le p.1; have := two_le_primePowerNorm₂ p; have := residueCard_le_primePowerNorm p
    rw [one_div, inv_pow, ← mul_inv, ← mul_inv, pow_add, pow_succ (nm p)]
    gcongr
    exact pow_le_pow₀ zero_le_two (two_le _) (one_le _) p.2.le_succ
  · rw [mul_inv_le_iff₀ (by positivity)]; linarith

section
variable (hT : AutomorphicAnalyticInputs.Tree) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {f g : RamanujanSelberg.Form k} {η : Fam k} {R : ℕ}
include hT hL

theorem standardInverseRoots_eq {w V Φ} (h : HasFiniteLocalParameter r w f.φ V) (u : ∀ X, HasFiniteLocalParameter r w f.φ X → rt X Φ = rt V Φ) (hΦ : LocalCorrespondence.LF.deg Φ = -1) : standardInverseRoots f w = rt V Φ := by
  obtain ⟨a', ε', r', V', Φ', hL', ⟨σ, hσ, hi⟩, hd, e⟩ := Classical.epsilon_spec
    (p := fun M => ∃ a ε r V Φ, LocalCorrespondence.IsLocalLanglandsData a ε r ∧ HasFiniteLocalParameter r w f.φ V ∧ LocalCorrespondence.LF.deg Φ = -1 ∧ M = rt V Φ) ⟨_, a, ε, r, V, Φ, hL, h, hΦ, rfl⟩
  exact e.trans ((frobeniusRoots_eq_of_frobenius _ hd hΦ).trans (u _ ⟨σ, hσ, ArtinGaloisProofs.StrongMultiplicityOneSatake₂.wdIso_trans (hT.llc.2.2.2.2.2.1 a ε r a' ε' r' hL hL' _ _ σ) hi⟩))

theorem pairProducts_standardInverseRoots_le (hf : Sph f.φ) (hg : Sph g.φ) (hη : IsRankinSelbergFamily r f g η) {w Φ} (hΦ : LocalCorrespondence.LF.deg Φ = -1) : (standardInverseRoots f w).card ≤ f.n ∧
    projectionDatum (standardInverseRoots f w) (standardInverseRoots g w) ≤ rt (η.fin w) Φ ∧ (Aut.Unr w f.φ → Aut.Unr w g.φ → projectionDatum (standardInverseRoots f w) (standardInverseRoots g w) = rt (η.fin w) Φ) := by
  obtain ⟨V, U, U', hV, hU, s, d, t⟩ := InverseRoots₂.exists_local_parameters_of_rankinSelbergFamily hT hf hL hg hη w
  rw [standardInverseRoots_eq hT hL ((hV V).2 (InverseRoots₂.iso_refl V)) (fun X h => rt_eq_of_iso ((hV X).1 h) Φ) hΦ,
    standardInverseRoots_eq hT hL ((hU U).2 (InverseRoots₂.iso_refl U)) (fun X h => rt_eq_of_iso ((hU X).1 h) Φ) hΦ]
  refine ⟨card_frobeniusRoots_le _ _, le_trans ?_ (frobeniusRoots_tensor t Φ), fun uf ug => ?_⟩
  · obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 (conj_frobeniusRoots_le_dual s d hΦ)
    simp [hu, projectionDatum, Multiset.bind_add]
  · obtain ⟨X, hX⟩ := InverseRoots₂.exists_unr hT hf hL uf
    obtain ⟨Y, hY⟩ := InverseRoots₂.exists_unr hT hg hL ug
    rw [InverseRoots₂.inverseRoots_eq_pairProducts hT hf hL hg hη hX hY hΦ, rt_eq_of_iso ((hV X).1 hX.1), rt_eq_of_iso ((hU Y).1 hY.1)]

theorem loc_ex (hf : IsNormalizedForm f) (hg : IsNormalizedForm g) (hfR : f.n ≤ R) (hgR : g.n ≤ R) : ∃ η E Φ B G, IsRankinSelbergFamily r f g η ∧
    Loc f g η E Φ (1 - 2 / ((R : ℝ) ^ 2 + 1)) B G ∧ (∀ w, (G w).card ≤ R * R) ∧ ∏ w ∈ B, ((lf w).q : ℝ) ≤ AutomorphicAnalyticInputs.cond f * AutomorphicAnalyticInputs.cond g := by
  classical
  obtain ⟨η, E, hη, hE⟩ := exists_rankinSelbergFamily_isFin hT hL f g hf hg
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.a12_ht.exists_frobs (F := k) hT
  obtain ⟨hGd, hdim⟩ := ArtinGaloisProofs.a12_ht.rankinSelberg_gd_and_rank_le hT hL hf.1 hg.1 hfR hgR hη
  obtain ⟨B, b1, b2⟩ := InverseRoots₂.exists_bad hT hf.1
  obtain ⟨C, c1, c2⟩ := InverseRoots₂.exists_bad hT hg.1
  have hle := fun w => (pairProducts_standardInverseRoots_le hT hL hf.1 hg.1 hη (hΦ w)).2
  have one (S : Finset (RamanujanSelberg.Pl k)) : 1 ≤ ∏ w ∈ S, RamanujanSelberg.q w := Finset.one_le_prod₀ fun w _ => one_le w
  refine ⟨η, E, Φ, (B ∪ C).filter fun w => ¬ (Aut.Unr w f.φ ∧ Aut.Unr w g.φ), fun w => rt (η.fin w) (Φ w) - projectionDatum (standardInverseRoots f w) (standardInverseRoots g w), hη,
    ⟨hE, hΦ, sub_lt_self _ (by positivity), fun w => (add_tsub_cancel_of_le (hle w).1).symm, fun w c hc => ?_, fun w hw => ?_, fun w hw => (Finset.mem_filter.1 hw).2⟩,
    fun w => (Multiset.card_le_card tsub_le_self).trans ((card_frobeniusRoots_le _ _).trans (hdim ⟨w⟩)), ?_⟩
  · obtain ⟨v, hv, hv0, he⟩ := exists_eigenvector_of_mem_frobeniusRoots _ _ hc
    exact ArtinGaloisProofs.a12_ht.norm_frobenius_eigenvalue_ker_monodromy_le (hGd w _ (hΦ w)) hv0 ((mem_inertiaInvariantKernel_iff _ _).1 hv).2 he
  · have : Aut.Unr w f.φ ∧ Aut.Unr w g.φ := by_contra fun n => n ⟨b1 w fun m => hw (Finset.mem_filter.2 ⟨by simp [m], n⟩),
      c1 w fun m => hw (Finset.mem_filter.2 ⟨by simp [m], n⟩)⟩
    rw [(hle w).2 this.1 this.2, tsub_self]
  · exact (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _) (fun _ _ => by positivity) fun w _ _ => one_le w).trans
      ((le_mul_of_one_le_right (zero_le_one.trans (one (B ∪ C))) (one (B ∩ C))).trans
        (Finset.prod_union_inter.trans_le (mul_le_mul b2 c2 (zero_le_one.trans (one C)) (zero_le_one.trans (ArtinGaloisProofs.a12_ht.cond_one_le f)))))

theorem psum_le (hf : IsNormalizedForm f) (hR : f.n ≤ R) (p : RamanujanSelberg.Pl k × ℕ) : ‖((standardInverseRoots f p.1).map (· ^ (p.2 + 1))).sum‖ ≤ nm p ^ (R + 1) := by
  obtain ⟨η, E, Φ, B, G, hη, l, -⟩ := loc_ex hT hL hf hf hR hR
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (nm p) ?_).trans ?_)
  · simp only [Multiset.forall_mem_map_iff, norm_pow]
    refine fun c h => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have := (l.bd p.1 (c * starRingEnd ℂ c) (by rw [l.eq]; exact Multiset.mem_add.2 (.inl (Multiset.mem_bind.2 ⟨c, h, Multiset.mem_map.2 ⟨c, h, rfl⟩⟩)))).trans
      (Real.rpow_le_self_of_one_le (one_le _) l.lt.le)
    rw [norm_mul, Complex.norm_conj] at this
    nlinarith [one_le p.1]
  · have := two_le_primePowerNorm₂ p
    rw [Multiset.card_map, Multiset.card_map, nsmul_eq_mul, pow_succ]
    gcongr
    exact le_trans (mod_cast ((pairProducts_standardInverseRoots_le hT hL hf.1 hf.1 hη (l.frob p.1)).1.trans hR).trans R.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two this R)

variable (k R) in
theorem exists_pair (h1 : EulerFactorUniformBound) (h2 : HarcosThornerConvexityBound) (h3 : Br) (A : ℕ) (hA : 1 ≤ A) : ∃ n b : ℕ, ∀ᶠ T : ℝ in atTop, ∀ f g : RamanujanSelberg.Form k, IsNormalizedForm f → IsNormalizedForm g → f.n ≤ R → g.n ≤ R →
    AutomorphicAnalyticInputs.cond f * AutomorphicAnalyticInputs.cond g ≤ T → ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ z : ℂ, -A ≤ z.re → ‖G z‖ ≤ (T * (2 + ‖z‖)) ^ (n + 1)) ∧
      (∀ z : ℂ, 0 < z.re → ∃ s, HasSum (term f g (1 + z)) s ∧ G z = z * s.exp) ∧ (¬ Pair.Near f g → G 0 = 0) ∧ (Pair.Near f g → (T ^ b)⁻¹ ≤ ‖G 0‖) := by
  obtain ⟨C₁, h1⟩ := h1 a ε r hL k R
  obtain ⟨c₁, h1⟩ := h1 A (mod_cast hA)
  obtain ⟨C₂, h2⟩ := h2 a ε r hL k R
  obtain ⟨c₂, h2⟩ := h2 1 one_pos
  obtain ⟨C₃, c₃, pos, h3⟩ := h3 a ε r hL k R
  obtain ⟨θ, θ1, hθ⟩ : ∃ θ : ℝ, θ < 1 ∧ 1 - 2 / ((R : ℝ) ^ 2 + 1) = θ := ⟨_, sub_lt_self 1 (by positivity), rfl⟩
  have gap : (0 : ℝ) < 1 - 2 ^ (θ - 1) := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 θ1))
  obtain ⟨L, hl⟩ := pow_unbounded_of_one_lt (1 - 2 ^ (θ - 1) : ℝ)⁻¹ one_lt_two
  have rp {X Y : ℝ} (C : ℝ) (h : 1 ≤ X) (h' : X ≤ Y) : X ^ C ≤ Y ^ ⌈C⌉₊ :=
    (Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil C)).trans (by rw [Real.rpow_natCast]; gcongr)
  refine ⟨⌈C₁ * A⌉₊ + 3 + (A + 1) * (R * R), 1 + ⌈C₃⌉₊ + L * (R * R), ?_⟩
  filter_upwards [eventually_ge_atTop c₁, eventually_ge_atTop c₂, eventually_ge_atTop c₃⁻¹] with T t1 t2 t3 f g hf hg hfR hgR le
  have c1 := one_le_mul_of_one_le_of_one_le (ArtinGaloisProofs.a12_ht.cond_one_le f) (ArtinGaloisProofs.a12_ht.cond_one_le g)
  obtain ⟨η, E, Φ, B, G, hη, l, card, hB⟩ := loc_ex hT hL hf hg hfR hgR
  rw [hθ] at l
  specialize h1 f g η E hf hg hfR hgR hη l.fin
  specialize h2 f g η E hf hg hfR hgR hη l.fin
  specialize h3 f g η E hf hg hfR hgR hη l.fin 0
  generalize AutomorphicAnalyticInputs.cond f * AutomorphicAnalyticInputs.cond g = Q at *
  have T1 := c1.trans le
  have d1 : δ f g ≤ 1 := by unfold δ; split_ifs <;> simp
  have root {w c} (h : c ∈ G w) (s : ℂ) : ‖uq w s * c‖ ≤ ((lf w).q : ℝ) ^ (θ - s.re) := by
    rw [sub_eq_neg_add, Real.rpow_add (one_pos.trans_le (one_le w))]
    exact norm_mul_le_of_le (norm_residueCard_cpow_neg w s).le (l.bd w c (by rw [l.eq]; simp [h]))
  have bad (e : ℤ) (s : ℂ) (n : ℕ) (h : ∀ w, ∀ c ∈ G w, ‖1 - uq w s * c‖ ^ e ≤ ((lf w).q : ℝ) ^ n) : ‖∏ w ∈ B, pol (G w) (uq w s)‖ ^ e ≤ T ^ (n * (R * R)) := by
    rw [norm_prod, ← Finset.prod_zpow]
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => norm_pol_le e (one_le_pow₀ (one_le w)) (card w) (h w)).trans ?_
    simp only [← pow_mul, Finset.prod_pow]
    exact pow_le_pow_left₀ (by positivity) (hB.trans le) _
  refine ⟨fun z => E (1 + z) * (∏ w ∈ B, pol (G w) (uq w (1 + z))) * z ^ (1 - δ f g), ?_, fun z h => ?_, fun z h => ?_, fun h => by simp [δ, h], fun h => ?_⟩
  · refine .fun_mul (.fun_mul (l.fin.1.comp (by fun_prop)) (.fun_finset_prod fun w _ => ?_)) (by fun_prop)
    have : Differentiable ℂ fun z => uq w (1 + z) := .const_cpow (by fun_prop) (.inl (by have := (one_pos.trans_le (one_le w)).ne'; exact_mod_cast this))
    induction G w using Multiset.induction_on with
    | empty => simp [pol]
    | cons c M ih => simp only [pol, Multiset.map_cons, Multiset.prod_cons]; exact ((this.mul_const c).const_sub 1).mul ih
  · have z0 := norm_nonneg z
    have y1 : T ≤ T * (2 + ‖z‖) := by nlinarith only [T1, z0]
    have y2 : 1 + ‖z‖ ≤ T * (2 + ‖z‖) := by nlinarith only [T1, z0]
    have y3 : Q * (2 + ‖z‖) ≤ T * (2 + ‖z‖) := by gcongr
    generalize T * (2 + ‖z‖) = Y at *
    have Y1 := T1.trans y1
    rw [pow_add, pow_add]
    refine norm_mul_le_of_le (norm_mul_le_of_le ?_ ?_) ((norm_pow _ _).trans_le (pow_le_pow₀ z0 (by linarith) Y1 (by omega)))
    · rcases le_total z.re 1 with u | u
      · refine (h1 _ (by simp; linarith) (by simp; linarith)).trans (le_trans ?_ (pow_le_pow_right₀ Y1 (show ⌈C₁ * A⌉₊ + 1 ≤ _ by omega)))
        rw [add_sub_cancel_left, pow_succ']
        exact mul_le_mul (t1.trans y1) (rp _ (by nlinarith only [c1, z0]) y3) (by positivity) (by positivity)
      · refine (h2 _ (by simp; linarith)).trans (le_trans ?_ (pow_le_pow_right₀ Y1 (show 3 ≤ _ by omega)))
        rw [add_sub_cancel_left, max_eq_right (by simp; linarith), mul_zero, zero_add, Real.rpow_one, show Y ^ 3 = Y * Y ^ 1 * Y by ring]
        exact mul_le_mul (mul_le_mul (t2.trans y1) (pow_le_pow₀ (norm_nonneg _) ((norm_add_le _ _).trans (by simpa)) Y1 d1) (by positivity) (by positivity))
          (by linarith) (by positivity) (by positivity)
    · refine (zpow_one _).ge.trans ((bad 1 _ (A + 1) fun w c m => ?_).trans (by gcongr))
      have := (root m (1 + z)).trans (Real.rpow_le_rpow_of_exponent_le (z := A) (one_le w) (by simp; linarith))
      rw [zpow_one, pow_succ]
      refine (norm_sub_le_of_le norm_one.le this).trans ?_
      rw [Real.rpow_natCast]; nlinarith only [one_le_pow₀ (n := A) (one_le w), two_le w]
  · obtain ⟨_, _, _, _, _, -, l1, -⟩ := loc_ex hT hL hf hf hfR hfR
    obtain ⟨_, _, _, _, _, -, l2, -⟩ := loc_ex hT hL hg hg hgR hgR
    have hs : 1 < (1 + z).re := by simpa
    have s := summable_pair l1 l2 hs
    have e := l.euler hs s ∅
    rw [Finset.prod_empty, mul_one, add_sub_cancel_left] at e
    refine ⟨_, s.hasSum, ?_⟩
    beta_reduce
    rw [e, mul_right_comm, ← pow_add, Nat.add_sub_cancel' d1, pow_one,
      ← ((Equiv.subtypeUnivEquiv (Finset.notMem_empty (α := RamanujanSelberg.Pl k))).prodCongr (.refl ℕ)).tsum_eq]; rfl
  · simp only [abs_zero, add_zero, mul_one, Complex.ofReal_zero, zero_mul] at h3
    simp only [δ, if_pos h, Nat.sub_self, pow_zero, mul_one, add_zero]
    rw [pow_add, pow_add, mul_inv, mul_inv, norm_mul, pow_one]
    refine mul_le_mul (le_trans (mul_le_mul (inv_le_of_inv_le₀ pos t3) ?_ (by positivity) pos.le) h3) ?_ (by positivity) (by positivity)
    · rw [Real.rpow_neg (by positivity)]; exact inv_anti₀ (by positivity) (rp _ c1 le)
    · refine inv_le_of_inv_le₀ (norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun w _ => (l.lsum (s := 1) le_rfl w).choose_spec.2.2.2))
        ((zpow_neg_one _).ge.trans (bad (-1) 1 L fun w c m => ?_))
      have := (root m 1).trans (Real.rpow_le_rpow_of_nonpos two_pos (two_le w) (sub_neg.2 θ1).le)
      rw [zpow_neg_one]
      exact (inv_anti₀ gap ((sub_le_sub norm_one.ge this).trans (norm_sub_norm_le _ _))).trans (hl.le.trans (pow_le_pow_left₀ zero_le_two (two_le w) L))
end

theorem _root_.ArtinSoluble.X.A12.brumleyThornerZaman_of_brumley (hT : AutomorphicAnalyticInputs.Tree) (h1 : EulerFactorUniformBound) (h2 : HarcosThornerConvexityBound) (h3 : Br) : BrumleyThornerZaman := by
  intro k _ _ _ R
  obtain ⟨a, ε, r, hL⟩ := exists_localLanglandsData hT
  obtain ⟨L, ws⟩ := exists_weight k
  obtain ⟨A, hA⟩ : ∃ A, A + 1 = 2 * (R + 1) + 7 * L := ⟨2 * R + 1 + 7 * L, by ring⟩
  obtain ⟨n, b, H⟩ := exists_pair k hT hL R h1 h2 h3 A (by omega)
  obtain ⟨T₀, T1, H⟩ := (atTop_basis' (1 : ℝ)).eventually_iff.1 H
  refine ⟨(2 * (n + 1 + b) : ℕ), T₀ ^ (n + 1 + b) * (√(729 * Real.exp 1) * (A + 4) ^ (n + 1) * (A + 1) ^ (n + 1)), fun Q m f Q1 hf inj => ?_⟩
  have Q2 := one_le_mul_of_one_le_of_one_le Q1 Q1
  have T2 := one_le_mul_of_one_le_of_one_le T1 Q2
  choose G d bd eq off res using fun i j => @H (T₀ * (Q * Q)) (le_mul_of_one_le_right (by positivity) Q2) (f i) (f j) (hf i).1 (hf j).1 (hf i).2.1 (hf j).2.1
    ((mul_le_mul (hf i).2.2 (hf j).2.2 (zero_le_one.trans (ArtinGaloisProofs.a12_ht.cond_one_le _)) (by positivity)).trans (le_mul_of_one_le_left (by positivity) T1))
  have np (p : RamanujanSelberg.Pl k × ℕ) : 0 < nm p := two_pos.trans_le (two_le_primePowerNorm₂ p)
  have := PairFunctionCombination.count (fun p => inv_pos.2 (pow_pos (np p) L)) ws (fun i p => ((standardInverseRoots (f i) p.1).map (· ^ (p.2 + 1))).sum / (nm p ^ (R + 1) : ℝ))
    (fun i p => ?_) (A := A) (n := n + 1) (M := (T₀ * (Q * Q)) ^ (n + 1)) (ρ := ((T₀ * (Q * Q)) ^ b)⁻¹) (Nat.cast_pos.2 (by omega)) (by positivity)
    n.succ_ne_zero (by positivity) G d (fun i j z h => (bd i j z h).trans_eq (mul_pow _ _ _)) (fun z h => ?_)
    (fun i j h => off i j fun e => h (inj i j e).symm) fun i => (res i i (.of_forall fun _ _ _ => rfl)).trans ?_
  · rw [mul_inv_le_iff₀ (by positivity)] at this
    grw [this, Real.sqrt_le_self_iff.2 (.inr (one_le_pow₀ T2)), Real.rpow_natCast]
    exact le_of_eq (by ring)
  · rw [norm_div, Complex.norm_of_nonneg (pow_pos (np p) _).le, div_le_one (pow_pos (np p) _)]
    exact psum_le hT hL (hf i).1 (hf i).2.1 p
  · refine ⟨fun p => (nm p ^ (R + 1) : ℝ) ^ 2 * uq p.1 (1 + z) ^ (p.2 + 1) / (p.2 + 1 : ℕ), fun p => ?_, fun i j => ?_⟩
    · rw [norm_div, Complex.norm_natCast]
      refine (div_le_self (norm_nonneg _) (by simp)).trans_eq ?_
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg (pow_pos (np p) _).le, norm_residueCard_cpow_neg, show (1 + z).re = (A + 1 : ℕ) by simp [h, add_comm],
        Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow, pow_right_comm _ (A + 1), ← nm, hA]
      have := np p; field_simp; ring
    · obtain ⟨s, hs, e⟩ := eq i j z (h ▸ Nat.cast_pos.2 (by omega))
      refine ⟨s, hs.congr_fun fun p => ?_, e⟩
      have := Complex.ofReal_ne_zero.2 (pow_pos (np p) (R + 1)).ne'
      rw [term, negLogTerm, sum_pairProducts_pow, map_div₀, Complex.conj_ofReal]; field_simp
  · have t : Tendsto (fun x : ℝ => G i i x) (𝓝[>] 0) (𝓝 (G i i 0)) := (((d i i).continuous.comp Complex.continuous_ofReal).tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto t.norm ((Complex.continuous_re.tendsto _).comp t) (eventually_nhdsWithin_of_forall fun x (h : 0 < x) => ?_)
    obtain ⟨s, hs, e⟩ := eq i i x h
    rw [← hs.tsum_eq, ← Complex.ofReal_one, ← Complex.ofReal_add, tsum_congr (term_sq _ _), ← Complex.ofReal_tsum, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at e
    simp only [Function.comp_apply, e]
    exact (Complex.norm_of_nonneg (by positivity)).le
end ArtinGaloisProofs.a12_l1d.PairCounting
