import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.TestFormStatements
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.DirichletMeans.Rationals

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

namespace Glue
variable {n : ℕ} {v : Pl ℚ} {σ : Class n}

theorem one_le (v : Pl ℚ) : 1 ≤ q v := one_le_two.trans (Means.two_le v)

theorem fixed_princ_mono {m m' : ℕ} {φ : Fn n} (h : IsFixedByLocalSet v (princ v n m) φ) (l : m ≤ m') : IsFixedByLocalSet v (princ v n m') φ := fun x hx =>
  h x ⟨hx.1, fun i j => (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le v) l) (norm_nonneg _)).trans (hx.2 i j)⟩

theorem Fx_princ_of_spherical {φ : Fn n} (h : Sph v φ) (m : ℕ) : IsFixedByLocalSet v (princ v n m) φ := fun x hx => h x hx.1

theorem depth_mono {m m' : ℕ} (h : σ.Depth v m) (l : m ≤ m') : σ.Depth v m' := let ⟨φ, a, b, c⟩ := h; ⟨φ, a, b, fixed_princ_mono c l⟩

theorem depth_unr {S : Finset (Pl ℚ)} (h : σ.Unr S) (hv : v ∉ S) (m : ℕ) : σ.Depth v m := let ⟨φ, a, b, c⟩ := h; ⟨φ, a, b, Fx_princ_of_spherical (c v hv) m⟩

theorem Le_of_Occ_of_subset {S T : Finset (Pl ℚ)} {m₀ m M : ℕ} (h : ClassOccurs S m₀ v m σ) (sub : insert v S ⊆ T) (l₀ : m₀ ≤ M) (l : m ≤ M) : σ.LevelCondition T M := by
  refine ⟨h.1.imp fun φ k => ⟨k.1, k.2.1, fun u hu => k.2.2 u fun c => hu (sub c)⟩, fun u _ => ?_⟩
  by_cases c : u ∈ insert v S
  · rcases Finset.mem_insert.1 c with rfl | c
    exacts [depth_mono h.2.2 l, depth_mono (h.2.1 u c) l₀]
  · exact depth_unr h.1 c M

theorem sum_le {a : Multiset ℂ} {N : ℕ} (h : ∀ z ∈ a, ‖z‖ ≤ 1) (c : a.card ≤ N) : ‖a.sum‖ ≤ N := by
  refine (norm_multiset_sum_le a).trans ((Multiset.sum_le_card_nsmul _ 1 (Multiset.forall_mem_map_iff.2 h)).trans ?_)
  simpa using c

theorem log_size {d : ℕ} (z : Fin d → ℂ) : 0 ≤ Real.log (size z) :=
  Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))

theorem widen {C x l l' : ℝ} {m₀ m m' : ℕ} (h : x ≤ C * (1 + (m₀ + m + m' : ℕ) + l + l')) (a : 0 ≤ l) (b : 0 ≤ l') : x ≤ |C| * (1 + m₀) * (1 + m + m' + l + l') := by
  refine h.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
  push_cast
  have : (0 : ℝ) ≤ m₀ * (m + m' + l + l') := by positivity
  linarith

theorem norm_normPow_mul_I (v : Pl ℚ) (t : ℝ) : ‖qs v (t * I)‖ = 1 := by
  rw [qs, norm_cpow_eq_rpow_re_of_pos (one_pos.trans_le (one_le v))]; simp

theorem primes : ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v : Pl ℚ, q v ^ (-s) ≤ C * Real.log (s - 1)⁻¹ := by
  have t := (continuous_re.tendsto _).comp (Means.dirichletMean_of_logarithmicMean ⟨1, fun _ => norm_one.le⟩ (LanglandsGroupStatements.dirichletMeanRulesImplication_holds LanglandsGroupStatements.s_chr ℚ).one)
  refine ⟨2, ?_⟩
  filter_upwards [t.eventually_le_const (show (1 : ℂ).re < 2 by simp), Means.tendsto_neg_log_sub_one_atTop.eventually_gt_atTop 0] with s h p
  rw [Function.comp, Means.A_re, div_le_iff₀ p, Means.D] at h
  simp only [one_mul, ← ofReal_tsum, ofReal_re] at h
  exact h

theorem pair_eq {b t : Pl ℚ → ℂ} (h : LanglandsGroupStatements.Bd fun v => b v * conj (t v)) {s : ℝ} (hs : 1 < s) :
    (∑' v, b v * conj (t v) * (q v ^ (-s) : ℝ)).re = pair (fun v : Pl ℚ => q v) s b t := by
  rw [re_tsum (Means.summable_bounded_mul_rpow_neg Means.two_le Means.summable_log_mul_rpow_rat_places h hs)]
  exact tsum_congr fun v => re_mul_ofReal _ _

end Glue
open Glue

theorem rigid_of (lo : St_local) (cl : St_class) (convex : St_convex) (mellin : St_mellin) (geo : St_geometric) (seed : St_seed) (trace : St_trace)
    (shift : St_shift) (flat : St_flat) (cont : St_continued) (probe : TestKernelsExist) (last : St_end) : Rigid := by
  rintro - r r1 h v₀ v₁ v₂ ⟨_, pos, φ₀, cu⟩ n01 n02 n21 (rfl : _ = r + 1) ef ⟨⟨δ, ϖ, lv, un, eq⟩, -⟩
  obtain ⟨π, t, φ, φ0, has, eqv, sat⟩ : ∃ (π : Class (r + 1)) (t : ℝ) (φ : Fn (r + 1)), φ ≠ 0 ∧ π.Has φ ∧ ConverseTheoremPreliminaries.Eqv v₂ δ ϖ φ ∧
      ∀ᶠ u in cofinite, Sat u φ₀ ((π.sat u).map (· * qs u (t * I))) := flat _ v₂ δ ϖ ef (Nat.succ_le_succ r1) lv un eq
  obtain ⟨P, rfl, rfl, into⟩ := probe r r1 h v₀ v₁ n01
  obtain ⟨S₂, m₁, sph, fx⟩ := (lo.lvl _ φ has.cont).1 has.lvl
  obtain ⟨S₁, trace⟩ := trace r r1
  obtain ⟨d, z, cap, convex⟩ := convex r r1
  have api := (cl (r + 1) (Nat.succ_pos r)).1
  refine ⟨S₁ ∪ (S₂ ∪ {P.v₀, P.v₁, v₂}), fun S sub a off hyp corr => ?_⟩
  have s₁ : S₁ ⊆ S := Finset.subset_union_left.trans sub
  have s₂ : S₂ ⊆ S := Finset.subset_union_left.trans (Finset.subset_union_right.trans sub)
  have s₃ : {P.v₀, P.v₁, v₂} ⊆ S := Finset.subset_union_right.trans (Finset.subset_union_right.trans sub)
  have sphS : SphOff S φ := fun v hv => sph v fun c => hv (s₂ c)
  have off' : PotentialAutomorphy.Off S fun i v => conj (a i v) := fun i v => (norm_conj _).trans (off i v)
  have hyp' : PotentialAutomorphy.Hyp (fun i v => conj (a i v)) (r + 1) _ := hyp.mono fun k ⟨C, hC⟩ => ⟨C, fun f β e T ro =>
    ⟨(hC f β e T ro).2, by simpa only [conj_conj] using (hC f β e T ro).1⟩⟩
  have disc : Disc S fun i v => conj (a i v) := fun i v hv => by rw [off', ite_eq_right hv]
  have g := shift r r1 S _ _ t (geo r r1 S _ _ disc (mellin r r1 S _ _ disc (cont r r1 S _ _ ⟨_, s₃ (Finset.mem_insert_self ..)⟩ off' hyp')))
  obtain ⟨c, hc⟩ : ∃ c : Coef, c = fun i v => conj (a i v) * qs v (t * I) := ⟨_, rfl⟩
  rw [← hc] at g
  have nc (i v) : ‖c i v‖ = if v ∈ S then 0 else 1 := by rw [hc]; beta_reduce; rw [norm_mul, norm_normPow_mul_I, mul_one, off']
  have lb (v) : (listB r c v).map (· * qs v (t * I)) = systemOfFunctions (r + 1) a v := by
    rw [listB, Multiset.map_map, hc]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp, map_mul, conj_conj, mul_assoc, conj_mul', norm_normPow_mul_I]
    simp
  obtain ⟨f, sd, sees⟩ := seed r r1 S P π φ (s₃ (by simp)) (s₃ (by simp)) φ0 has sphS ⟨v₂, s₃ (by simp), n02.symm, n21, δ, ϖ, lv, un, eqv⟩
  obtain ⟨m₀, terms, l₀⟩ := ((trace S s₁ c _ P f π d z (fun i v hv => by rw [nc, ite_eq_right hv]) g into sd sees cap).and (eventually_ge_atTop m₁)).exists
  have bb (v) : ‖(listB r c v).sum‖ ≤ (r + 1 : ℕ) := sum_le (Multiset.forall_mem_map_iff.2 fun i _ => by
    rw [norm_conj, nc]; split_ifs <;> simp) (by simp [listB])
  have bt (σ : Class (r + 1)) (v) : ‖σ.tr v‖ ≤ (r + 1 : ℕ) := sum_le (fun z hz => (((api σ).unit v).1 z hz).le) (by
    by_cases e : σ.sat v = 0
    · simp [e]
    · exact (((api σ).unit v).2 e).le)
  have bd : LanglandsGroupStatements.Bd fun v => (listB r c v).sum * conj (π.tr v) := ⟨(r + 1 : ℕ) * (r + 1 : ℕ), fun v => by
    rw [norm_mul, norm_conj]; exact mul_le_mul (bb v) (bt π v) (norm_nonneg _) (by positivity)⟩
  have ae : (fun v => LanglandsGroupStatements.tr (systemOfFunctions (r + 1) a) v * conj (LanglandsGroupStatements.tr (LanglandsGroupStatements.FunctorialLifts₂.sat ⟨_, pos, φ₀, cu⟩) v)) =ᶠ[cofinite] fun v => (listB r c v).sum * conj (π.tr v) :=
    sat.mono fun v hv => by
      beta_reduce
      rw [LanglandsGroupStatements.tr, LanglandsGroupStatements.tr, LanglandsGroupStatements.FunctorialLifts₂.sat_eq (g := ⟨_, pos, φ₀, cu⟩) hv, ← lb, Multiset.sum_map_mul_right, Multiset.sum_map_mul_right, Multiset.map_id', Multiset.map_id',
        map_mul, mul_mul_mul_comm, mul_conj', norm_normPow_mul_I, Class.tr]
      simp
  obtain ⟨ε, ε0, fr⟩ := hasPositiveUpperDirichletMean_congr _ _ (let ⟨C, hC⟩ := bd; (LanglandsGroupStatements.dirichletMeanRulesImplication_holds LanglandsGroupStatements.s_chr ℚ).bd _ C (ae.mono fun v hv => (congrArg norm hv).trans_le (hC v))) ae corr
  have fin := last _ _ d (fun v : Pl ℚ => q v) (fun v => (listB r c v).sum) Class.tr z π (ClassOccurs S m₀) {w | w ∉ S ∧ listB r c w ≠ π.sat w}
    { one := one_le
      summable := fun s hs => Means.summable_norm_rpow_neg₂ Means.two_le Means.summable_log_mul_rpow_rat_places hs
      log := primes
      bdd := ⟨_, fun v => ⟨bb v, fun σ => bt σ v⟩⟩
      corr := ⟨ε, ε0, (fr.and_eventually self_mem_nhdsWithin).mono fun s hs => hs.1.trans_eq (pair_eq bd hs.2)⟩
      self := fun w hw => ⟨⟨φ, φ0, has, fun v hv => sphS v fun c => hv (Finset.mem_insert_of_mem c)⟩,
        fun v _ => ⟨φ, φ0, has, if e : v ∈ S₂ then fixed_princ_mono (fx v e) l₀ else Fx_princ_of_spherical (sph v e) _⟩, φ, φ0, has, Fx_princ_of_spherical (sphS w hw.1) _⟩
      two := fun w hw w' _ m m' σ ne o o' => ⟨o.1, o.2.1, depth_unr o'.1 (fun c => (Finset.mem_insert.1 c).elim ne hw.1) 0⟩
      convex := fun w _ w' _ => by
        obtain ⟨C, hC⟩ := convex (insert w (insert w' S))
        exact ⟨_, fun m m' σ σ' ne o o' s hs => widen (hC σ σ' (m₀ + m + m') ne
          (Le_of_Occ_of_subset o (Finset.insert_subset_insert _ (Finset.subset_insert ..)) (by omega) (by omega))
          (Le_of_Occ_of_subset o' (Finset.subset_insert ..) (by omega) (by omega)) s hs) (log_size _) (log_size _)⟩
      terms := fun w hw => ⟨_, terms w hw.1 hw.2⟩ }
  filter_upwards [fin.eventually_cofinite_notMem, S.eventually_cofinite_notMem, sat] with v h1 h2 h3
  rw [LanglandsGroupStatements.FunctorialLifts₂.sat_eq (g := ⟨_, pos, φ₀, cu⟩) h3, ← lb, not_not.1 fun c => h1 ⟨h2, c⟩]

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
