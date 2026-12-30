import Gln.AutomorphicForms.UnramifiedPlaces.Ramanujan

open NumberField Filter Complex RamanujanSelberg
open scoped ComplexConjugate

namespace UnramifiedPlaces.Join
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top

variable {k : Type} [Field k] [NumberField k] {S : Finset (Pl k)} {f g : Form k} {a b : Sys k} {v : Pl k}

theorem ae_one (T : ∀ n, TemperedAlmostEverywhereInRank k n) (hf : Par f S a) : ∀ᶠ u in cofinite, ∀ z ∈ a u, ‖z‖ = 1 := by
  have t : ∀ᶠ u in cofinite, ∃ c, Sat u f.φ c ∧ ∀ z ∈ c, ‖z‖ = 1 := T _ f rfl (eigen_of_par hf)
  refine (t.and S.eventually_cofinite_notMem).mono ?_
  rintro u ⟨⟨c, hc, one⟩, o⟩
  rwa [satake_uniqueness k f u c _ hc (hf u o)] at one

theorem shift_zero {x : ℝ} {s t z : ℂ} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (hz : ‖z‖ = 1) (e : s * t = z * (q v ^ (-x) : ℝ)) : x = 0 := by
  have hq : (1 : ℝ) < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds k).1 v)
  have n : ‖z * (q v ^ (-x) : ℝ)‖ = 1 := by rw [← e, norm_mul, hs, ht, one_mul]
  rw [norm_mul, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_zero (q v),
    Real.rpow_right_inj (by linarith) hq.ne'] at n
  exact neg_eq_zero.1 n

theorem exists_mul (T : ∀ n, TemperedAlmostEverywhereInRank k n) (pr : ProductsExactOff S) (hf : Par f S a) (hg : Par g S b) (o : v ∉ S) {x y : ℂ}
    (hx : x ∈ a v) (hy : y ∈ b v) : ∃ (h : Form k) (c : Sys k), Par h S c ∧ x * y ∈ c v := by
  obtain ⟨Y, hY⟩ := pr f g a b hf hg
  have ex : ∀ u, ∃ c : Fin Y.r → Multiset ℂ, u ∉ S → (∀ i, Sat u (Y.f i).φ (c i)) ∧
      ten (a u) (b u) = ∑ i, (c i).map fun z : ℂ => z * (q u ^ (-Y.x i) : ℝ) := fun u => by
    by_cases h : u ∈ S
    · exact ⟨fun _ => 0, fun h' => absurd h h'⟩
    · obtain ⟨c, hc⟩ := hY u h
      exact ⟨c, fun _ => hc⟩
  choose c hc using ex
  have P : ∀ i, Par (Y.f i) S fun u => c u i := fun i u h => (hc u h).1 i
  have U : ∀ i, Y.x i = 0 := fun i => by
    have := (numberFieldPlaces_residueCard_holds k).2.1
    obtain ⟨u, h, h1, h2, h3⟩ := (S.eventually_cofinite_notMem.and ((ae_one T hf).and ((ae_one T hg).and (ae_one T (P i))))).exists
    have p : 0 < (c u i).card := (Y.f i).pos.trans_eq ((hc u h).1 i).1.symm
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 p
    have m : z * (q u ^ (-Y.x i) : ℝ) ∈ ten (a u) (b u) := by
      rw [(hc u h).2]
      exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map.2 ⟨z, hz, rfl⟩⟩
    obtain ⟨s, hs, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨t, ht, e⟩ := Multiset.mem_map.1 m
    exact shift_zero (h1 s hs) (h2 t ht) (h3 z hz) e
  have m : x * y ∈ ten (a v) (b v) := Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_map.2 ⟨y, hy, rfl⟩⟩
  rw [(hc v o).2] at m
  obtain ⟨i, -, m⟩ := Multiset.mem_sum.1 m
  obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 m
  have e' : z = x * y := by simpa [U i] using e
  refine ⟨Y.f i, _, P i, ?_⟩
  rw [← e']
  exact hz

theorem exists_pow (T : ∀ n, TemperedAlmostEverywhereInRank k n) (pr : ProductsExactOff S) (hf : Par f S a) (o : v ∉ S) {x : ℂ} (hx : x ∈ a v) (j : ℕ) :
    ∃ (h : Form k) (c : Sys k), Par h S c ∧ x ^ (j + 1) ∈ c v := by
  induction j with
  | zero => exact ⟨f, a, hf, by simpa using hx⟩
  | succ j ih =>
    obtain ⟨h, c, hc, m⟩ := ih
    rw [pow_succ]
    exact exists_mul T pr hc hf o m hx

theorem norm_le_one (T : ∀ n, TemperedAlmostEverywhereInRank k n) (pr : ProductsExactOff S) (hf : Par f S a) (o : v ∉ S) {x : ℂ} (hx : x ∈ a v) : ‖x‖ ≤ 1 := by
  by_contra! l
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (q v) l
  obtain ⟨h, c, hc, m⟩ := exists_pow T pr hf o hx j
  have js : ‖x ^ (j + 1)‖ ^ 2 < q v := ((s_RankinSelbergIntegrals_satakeTheoryBasicProperties k).uni S c ⟨h, hc⟩ v o).2 _ m
  rw [norm_pow, ← pow_mul] at js
  have le : ‖x‖ ^ j ≤ ‖x‖ ^ ((j + 1) * 2) := pow_le_pow_right₀ l.le (by omega)
  linarith

theorem norm_eq_one (T : ∀ n, TemperedAlmostEverywhereInRank k n) (pr : ProductsExactOff S) (hf : Par f S a) (o : v ∉ S) {x : ℂ} (hx : x ∈ a v) : ‖x‖ = 1 := by
  have A := s_RankinSelbergIntegrals_satakeTheoryBasicProperties k
  have ne : x ≠ 0 := (A.nrm S a ⟨f, hf⟩ v o).2 x hx
  have m : x⁻¹ ∈ (a v).map (·⁻¹) := Multiset.mem_map.2 ⟨x, hx, rfl⟩
  rw [(A.uni S a ⟨f, hf⟩ v o).1] at m
  obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 m
  have n : ‖x‖⁻¹ = ‖y‖ := by rw [← norm_inv, ← e, RCLike.norm_conj]
  exact (norm_le_one T pr hf o hx).antisymm ((inv_le_one₀ (norm_pos_iff.2 ne)).1 (n.trans_le (norm_le_one T pr hf o hy)))

theorem ramanujan_at (T : ∀ n, TemperedAlmostEverywhereInRank k n) (pr : ∀ S : Finset (Pl k), ProductsExactOff S) : RamanujanAt k := by
  intro n v φ α c s i
  obtain ⟨X, o, rfl⟩ := exists_eigenform c s
  obtain ⟨f, hf⟩ := (s_eig k).2 n i.pos X
  exact norm_eq_one T (pr _) hf o (mem_params X v i)

theorem ramanujan_of (pr : ∀ S : Finset (Pl k), ProductsExactOff S) (w : WeakInduction ℚ k) : RamanujanAt k :=
  ramanujan_at (temperedAE_of_induction temperedOffLevel w) pr

theorem products (h : AdelicTransferComparison.UnramifiedProductTransfer k) (S : Finset (Pl k)) : ProductsExactOff S :=
  fun f g _ _ ha hb => (h f g).imp fun _ hY v hv => hY v _ _ (ha v hv) (hb v hv)

theorem weakInduction (h : AdelicTransferComparison.AlmostEverywhereInductionTransfer ℚ k) : WeakInduction ℚ k := fun f S b hb => by
  refine (h f).imp fun Y hY => ?_
  filter_upwards [hY, (S.finite_toSet.image fun w : Pl k => w.under (𝓞 ℚ)).compl_mem_cofinite] with v p hv
  exact p b fun w hw => hb w fun m => hv ⟨w, m, hw⟩

end UnramifiedPlaces.Join

theorem UnramifiedPlaces.ramanujan' (t : GeneralLinearForms.AdelicTransferComparison.Transfers) (n : ℕ) : RamanujanBound.Statement.Ramanujan n :=
  have h := GeneralLinearForms.AdelicTransferComparison.ofTransfers GeneralLinearForms.AdelicTransferComparison.cusps t
  fun k _ _ => UnramifiedPlaces.Join.ramanujan_of (UnramifiedPlaces.Join.products (h k).1) (UnramifiedPlaces.Join.weakInduction ((h ℚ).2 k).1) n
