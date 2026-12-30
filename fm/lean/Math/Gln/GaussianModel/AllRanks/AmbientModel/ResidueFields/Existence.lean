import Gln.GaussianModel.AllRanks.AmbientModel.ResidueFields.Congruences
import Gln.GaussianModel.AllRanks.AmbientModel.ResidueFields.AdicAction
import Gln.GaussianModel.AllRanks.AmbientModel.ResidueFields.DeepReduction

noncomputable section
namespace Grand.Residue
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Motives.Fields (layer)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} {num : Qbar →+* PadicAlgCl p} {θ : ℝ}

theorem spot_eq (p : Nat.Primes) : Adic.spot p = some (Theta.ratPrimes p).1 := by
  obtain ⟨c, z, h⟩ := (Adic.exists_spot p).choose_spec
  have o := Real.log_pos (Nat.one_lt_cast.2 p.2.one_lt)
  have l := (Real.log_le_iff_le_exp (Logs.abs_pos (Adic.spot p) (Nat.cast_ne_zero.2 p.2.ne_zero))).2
    ((h (p : ℕ) (-Real.log p)).2 (by simp [Real.exp_neg, Real.exp_log (Nat.cast_pos.2 p.2.pos)]))
  by_contra n
  rw [← Logs.logs_apply, Logs.logs_prime, Finsupp.sub_apply, Finsupp.single_eq_of_ne n] at l
  have : 0 ≤ Finsupp.single none (Real.log p) (Adic.spot p) := Finsupp.single_nonneg.2 o.le _
  nlinarith

section
variable {ι : deepScale τ p → Type} {a : ∀ i, Matrix (ι i) (ι i) Qbar}

theorem admissible_level {K : Type} [Field K] [NumberField K] {a : ∀ i, Matrix (ι i) (ι i) K} :
    Adic.Admissible a → ∀ᶠ m in hyperfilter ℕ, Adic.Admissible fun i => a (m, i)
  | ⟨D, h⟩ => (Scale.eventually_stretch.1 h).mono fun m h => ⟨((p ^ m : ℕ) : ℝ) • D, h.mono fun i h v u u' => (h v u u').trans_eq (by
    rw [Finsupp.smul_apply, smul_eq_mul, mul_comm _ (D v), mul_assoc, ← Nat.cast_mul]; rfl)⟩

theorem entries_level (h : Entries Adm a) : ∀ᶠ m in hyperfilter ℕ, Entries Adm fun i => a (m, i) := by
  obtain ⟨K, _, _, e, b, m, k⟩ := h.exists_admissible
  filter_upwards [admissible_level m, Scale.eventually_stretch.1 k] with _ m k using (Entries.of_admissible e m).congr (k.mono fun _ => .symm)

theorem finitary (h : Entries (Moderate τ num) a) : @Port.Finitary ⟨p⟩ (τ.outer (hyperfilter ℕ)) ι ι fun i => (a i).map num := by
  let _ : Port.OnePrime := ⟨p⟩
  obtain ⟨n, h⟩ := moderate_uniform (s := fun i => {c | ∃ u v, a i u v = c}) h
  let b := Module.finBasis ℚ (layer n)
  refine ⟨⟨n, h.mono fun _ h u v => (h _ ⟨u, v, rfl⟩).2⟩, (Port.Coef.exists_subset (Set.finite_range fun t => num (b t))).imp fun 𝕜 m => h.mono fun i h u v => ?_⟩
  have e := congrArg (num.comp (algebraMap (layer n) Qbar)) (b.sum_repr ⟨_, (h _ ⟨u, v, rfl⟩).1⟩)
  simp only [map_sum, Rat.smul_def, map_mul, map_ratCast] at e
  exact Eq.subst (motive := (· ∈ 𝕜)) e (sum_mem fun t _ => mul_mem (SubfieldClass.ratCast_mem ..) (m ⟨t, rfl⟩))

theorem exists_lift (h : Entries (Moderate τ num) a) :
    ∃ f : deepScale τ p → Qbar → Qbar, (Entries Adm fun i => (a i).map (f i)) ∧ Entries (Null τ num) fun i => (a i).map (f i) - a i := by
  let _ : Port.OnePrime := ⟨p⟩
  have one : (1 : ℝ) < (p : ℕ) := Nat.one_lt_cast.2 p.2.one_lt
  have (D : ℕ) (y : ℚ_[p]) : ∃ n < (p : ℕ) ^ (D + D), ‖y‖ ≤ (p : ℕ) ^ D → ‖n * ((p : ℕ) : ℚ_[p])⁻¹ ^ D - y‖ ≤ (((p : ℕ) : ℝ) ^ D)⁻¹ := by
    by_cases l : ‖y‖ ≤ (p : ℕ) ^ D
    swap; exact ⟨0, pow_pos p.2.pos _, (absurd · l)⟩
    obtain ⟨z, e⟩ : ∃ z : ℤ_[p], z = (p : ℕ) ^ D * y := ⟨⟨_, by simpa using inv_mul_le_one_of_le₀ l (by positivity)⟩, rfl⟩
    refine ⟨_, z.appr_lt _, fun _ => ?_⟩
    obtain ⟨u, k⟩ := Ideal.mem_span_singleton.1 (z.appr_spec (D + D))
    replace k := congrArg ((↑) : ℤ_[p] → ℚ_[p]) k
    have n : ((p : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 p.2.ne_zero
    push_cast [e] at k
    rw [show z.appr (D + D) * ((p : ℕ) : ℚ_[p])⁻¹ ^ D - y = -((p : ℕ) ^ D * u) by rw [inv_pow]; field_simp; linear_combination -k]
    simpa using mul_le_of_le_one_right (a := (((p : ℕ) : ℝ) ^ D)⁻¹) (by positivity) u.norm_le_one
  choose n lt near using this
  obtain ⟨J, b, c, e⟩ := Port.exists_basis num
  obtain ⟨S, sum⟩ := Port.exists_sum (finitary h) b
  let D (i : deepScale τ p) := i.1 * τ.N i.2
  have le (i) : D i ≤ (deepScale τ p).N i := Nat.mul_le_mul_right _ (Nat.lt_pow_self p.2.one_lt).le
  have pow (d : ℕ) : ((p : ℕ) : ℝ) ^ d = Real.exp (Real.log p * d) := by rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
  have big (C) : ∀ᶠ i in (deepScale τ p).𝒰, Real.exp (C * τ.N i.2) ≤ (p : ℕ) ^ D i :=
    ((tendsto_level.const_mul_atTop (Real.log_pos one)).eventually_ge_atTop C).mono fun i l => by grw [l, pow, Nat.cast_mul, mul_assoc]
  let f (i x) := ∑ j ∈ S, n (D i) (b.coord j (num x)) * ((p : ℕ) : Qbar)⁻¹ ^ D i * c j
  have adm (x : deepScale τ p → Qbar) : Adm fun i => f i (x i) := SumClosed.sum fun j _ =>
    ((Adm.int (n := fun i => n (D i) (b.coord j (num (x i)))) (C := Real.log p * 2) (.of_forall fun i => by
      rw [Int.cast_natCast, Nat.abs_cast]; grw [lt, Nat.cast_pow, pow, le, Nat.cast_add, ← two_mul, mul_assoc])).mul (.pow _ ⟨1, .of_forall fun i => (le i).trans (one_mul _).ge⟩)).mul (.const _)
  refine ⟨f, .of_fun f (fun _ _ => True) (.of_forall fun i u v => ⟨_, trivial, rfl⟩) fun x _ => adm x,
    .of_fun (fun i x => f i x - x) (fun i x => ∃ u v, a i u v = x) (.of_forall fun i u v => ⟨_, ⟨u, v, rfl⟩, rfl⟩) fun x m => ?_⟩
  have small (C) : ∀ᶠ i in (deepScale τ p).𝒰, ‖num (f i (x i) - x i)‖ ≤ Real.exp (C * τ.N i.2) := by
    choose B bound using fun j => Port.bounded_coord (finitary h) (b.coord j)
    filter_upwards [m, sum, big (1 - C), S.eventually_all.2 fun j _ => (big (B j)).and ((eventually_le_exp ‖b j‖).and (bound j))] with i ⟨u, v, m⟩ sum l k
    replace sum : num (x i) = ∑ j ∈ S, algebraMap ℚ_[p] _ (b.coord j (num (x i))) * b j := by
      simpa [Matrix.sum_apply, m, mul_comm] using congrFun₂ sum u v
    rw [_root_.map_sub, sum, map_sum, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _) fun j o => ?_
    have := near (D i) (b.coord j (num (x i))) (m ▸ ((k j o).2.2 u v).trans (k j o).1)
    rw [← norm_algebraMap' (PadicAlgCl p)] at this
    simp only [map_mul, _root_.map_sub, map_pow, map_inv₀, map_natCast, e, ← sub_mul] at this ⊢
    refine (norm_mul_le_of_le this (k j o).2.1).trans ?_
    grw [← l, ← Real.exp_neg, ← Real.exp_add]
    exact le_of_eq (by ring_nf)
  obtain ⟨K, _, _, φ, _, k⟩ := adm x
  obtain ⟨l, ⟨g, rfl⟩, o⟩ := ((Adm.eventually_layer φ).and (h m).eventually).exists
  exact ⟨⟨l, 0, by filter_upwards [k, o, small 0] with i ⟨y, k, _⟩ o s using ⟨sub_mem (k ▸ (g y).2) o.1, s⟩⟩, small⟩

end

theorem exists_rk_inf_lt [HasCopies L] {J : Type} [Fintype J] {ι : J → Type} [∀ j, Finite (ι j)] {a : J → ℝ} {X Y : ∀ j, ℕ → L.Sub (ι j)} {b b' : ℝ}
    (z : ∀ j, 0 ≤ a j) (pos : 0 < θ) (l : b < b')
    (h : ∀ᶠ m in atTop, ∑ j, a j * rk (red (θ • W.splitting.div p) (X j m) ⊓ red _ (Y j m)) ≤ b) :
    ∃ 𝕜 : Residue W p, ∑ j, a j * rk (𝕜.lim (X j) ⊓ 𝕜.lim (Y j)) < b' := by
  obtain ⟨c, l, l'⟩ := exists_between l
  obtain ⟨k, _, _, _, x, deep, le, good⟩ := exists_point W p z pos l h
  rw [← spot_eq] at deep
  let _ : Port.OnePrime := ⟨p⟩
  obtain ⟨A, num, hat⟩ := Port.exists_deep deep Nat.hyperfilter_le_atTop
  obtain ⟨emb, const⟩ : ∃ emb : SitedFieldEmbedding L k, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), x (udiag _ L X) = emb X :=
    ⟨(x.comp (udiag _ L).toPoint).toSitedFieldEmbedding fun _ _ X Y => by simpa [Lin.Sub.sup_eq_map] using deep.rk_map (.fst + .snd) (X.prod Y), by simp⟩
  let out {ι : deepScale τ p → Type} (C : Chart ι) : Chart (σ := τ.outer (hyperfilter ℕ)) ι := ⟨C.sites, C.Copy, C.emb, C.inj⟩
  let 𝓜 := A.matrices
  obtain ⟨act, e⟩ : ∃ act : _ → k.Map Unit Unit, ∀ {ι : deepScale τ p → Type} (C : Chart ι) a, act (C.kernel a) = 𝓜.act ((out C).kernel fun i => (a i).map num) :=
    ⟨fun a => 𝓜.act fun i x y => num (a i x y), fun C a => congrArg _ ((out C).kernel_map a (fun _ => num) fun _ => map_zero _).symm⟩
  refine ⟨⟨k, x, le, emb, const, num, ⟨act, ?_, fun C a b h h' c => ?_, fun C a b h h' => ?_, fun C a b h h' => ?_, fun C C' d a b h h' => ?_, fun C g a h => ?_⟩,
    fun C a h => ?_, fun C a h adm => ?_⟩, good.trans_lt l'⟩
  · rw [e, ← 𝓜.act_unit]; simp only [Matrix.map_one _ (map_zero num) (map_one _)]; rfl
  · rw [e, e]; exact 𝓜.act_congr _ (finitary h) (finitary h') (c.mono fun _ h => by rw [h])
  · simp only [e, Matrix.map_add _ (map_add num)]; exact 𝓜.act_add _ (finitary h) (finitary h')
  · simp only [e, Matrix.map_mul]; exact 𝓜.act_mul _ (finitary h) (finitary h')
  · rw [e, e, e, ← 𝓜.act_tens (out C) (out C') d (finitary h) (finitary h')]; congr 2; ext; simp
  · rw [e, e]; exact 𝓜.perm_act _ g (finitary h)
  · exact (e C a).trans (A.act_null _ (finitary (h.mono fun _ h => h.1)) fun B =>
      (null_uniform (s := fun i => {c | ∃ u v, a i u v = c}) h B).mono fun _ h u => h _ ⟨_, _, rfl⟩)
  classical
  obtain ⟨K, _, _, j, b, m, eq⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* Qbar) (b : ∀ i, Matrix _ _ K),
      (∀ m, Adic.Admissible fun i => b (m, i)) ∧ ∀ᶠ i in (deepScale τ p).𝒰, a i = (b i).map j := by
    obtain ⟨K, _, _, j, b, m, eq⟩ := adm.exists_admissible
    refine ⟨K, _, inferInstance, j, fun i => if Adic.Admissible fun n => b (i.1, n) then b i else 0, fun m => ?_, Scale.eventually_stretch.2 ?_⟩
    · dsimp only; split_ifs with h; exacts [h, .zero]
    · filter_upwards [admissible_level m, Scale.eventually_stretch.1 eq] with m h eq; simpa only [h, ite_true]
  have eq' : ∀ᶠ i in (deepScale τ p).𝒰, (a i).map num = (b i).map (num.comp j) := eq.mono fun _ h => by rw [h]; rfl
  have o := (finitary h).congr eq'
  have := hat j (out C) b m o.1
  rw [Port.ordMap, ite_eq_left o, ← 𝓜.act_congr _ (finitary h) o eq', ← e] at this
  refine this.symm.trans (congrArg _ (ultralimit_congr₄ ((Scale.eventually_stretch.1 eq).mono fun n eq => ?_)))
  have k := Entries.of_admissible j (m n)
  rw [W.ordinary.act_congr _ (k.congr (eq.mono fun _ => .symm)) k eq, W.ordinary_act j _ (m n)]; rfl

instance [HasCopies L] : Nonempty (Residue W p) :=
  (exists_rk_inf_lt (J := Empty) (ι := fun _ => Unit) (a := 0) (X := ⊥) (Y := ⊥) (by simp) one_pos one_pos (by simp)).nonempty

end Grand.Residue
