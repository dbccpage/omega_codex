import Gln.GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.Atlas
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.FarTestsCommute

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.Limit FormsAsCovers.Graph Set Filter Topology NumberField FormsAsCovers.Tests FormsAsCovers.Tests.Global Boundary.Whittaker
open Grand.Cusp (IsCusp Decays height height_pos)
open RamanujanBound.Cusp (GA global)
open RamanujanBound.Change (detPos)
open scoped Matrix
variable {n N j : ℕ} {P : Type} [HasField n] [NeZero n] [Divisors P] {S : Support P n} {t : AdelicVector n} {e : j + 1 = frank n} {J J' : Set ℝ}
  {φ : GA (frank n) (Fld n) → ℂ} {X : GA (frank n) (Fld n) → ℝ} {r η : ℝ} {θ ψ χ : ℝ → ℝ}

theorem sum_inv_sq (s : Finset ℕ) : ∑ l ∈ s, ((l + 1 : ℝ) ^ 2)⁻¹ ≤ 2 :=
  le_trans (Finset.sum_le_sum_of_injOn (t := .Ioo 0 (s.sup id + 2)) (· + 1) (by simp [InjOn])
    (Finset.image_subset_iff.2 fun l m => by simpa [Nat.lt_succ_iff] using Finset.le_sup (f := id) m) (by simp) (by simp)) ((sum_Ioo_inv_sq_le 0 _).trans (by simp))

variable (S t e J) in
def Staged : Prop := ∀ K, IsCompact K → (∀ g ∈ K, -detPos g ∈ J) → ∃ᶠ w in 𝓝[>] 0, Horocycle S (earlyHalf S.chain w) (mirrorHalf S.chain w) t ∧
  ∀ g ∈ K, g.1 *ᵥ t = Pi.single 0 1 → Good (earlyHalf S.chain w) (mirrorHalf S.chain w) S j 0 (Fin.tail (rows e g))

theorem Staged.exists_null (h : Staged S t e J) (E : Type*) [Values E] (nz : t ≠ 0) (cusp : IsCusp φ) (decays : Decays φ) (det : ∀ g, φ g ≠ 0 → |detPos g| ≤ r)
    (c : Continuous θ) (sub : tsupport θ ⊆ J) (A : ℕ) (p : 0 < η) : ∃ X : GA (frank n) (Fld n) → ℝ, Continuous X ∧ HasCompactSupport X ∧
    (∀ g, height g ^ A * |(φ g).re - ∑' γ, X (global γ * g)| ≤ 3 * η) ∧ ∃ᶠ w in 𝓝[>] 0, Horocycle S (earlyHalf S.chain w) (mirrorHalf S.chain w) t ∧
    ∀ M : Measures S (mirrorHalf S.chain w) E, M.group e (fun g => θ (-detPos g) * X g) = 0 := by
  obtain ⟨W, s⟩ := exists_sumsTo (A := A) (r := r) (F := fun g => (φ g).re) (Complex.continuous_re.comp cusp.1) (by simp [cusp.left]) (fun g ne => det g (by aesop))
    (fun g => (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (pow_pos (height_pos g) _).le).trans ((decays (A + 1)).choose_spec g)) p
  obtain ⟨u, V, iw, near, v, eq⟩ := s.exists_error p cusp decays det (isPartition n) (fdiff n).ne_zero nz (eventually_cubes _)
  have cθ : Continuous fun g : GA (frank n) (Fld n) => -detPos g := by fun_prop
  have iw' : IsWhittaker (fdiff n).1 fun g => θ (-detPos g) * u g := ⟨(Complex.continuous_ofReal.comp (c.comp cθ)).mul iw.1, iw.2.mul_left, fun y g => by
    have := iw.left y g
    simp only [unipotentSum, detPos_global_mul, tsum_mul_left] at this ⊢
    simp [this, RamanujanBound.Change.detPos_mul, mul_left_comm]⟩
  refine ⟨fun g => W g - 2 * η * V g, s.1.sub (continuous_const.mul v.1), s.2.sub v.2.mul_left, fun g => ?_,
    (h _ iw'.2 fun g m => sub (closure_minimal (t := _ ⁻¹' _) (fun g ne => subset_tsupport _ (by simpa using left_ne_zero_of_mul ne))
      ((isClosed_tsupport θ).preimage cθ) m)).mono fun w ⟨horo, good⟩ => ⟨horo, fun M => ?_⟩⟩
  · have x := v.le g
    have := height_pos g
    rw [Pi.zero_apply, zero_sub, abs_neg] at x
    grw [(summable_global s.2 g).tsum_sub ((summable_global v.2 g).mul_left _), tsum_mul_left, ← sub_add, abs_add_le, abs_mul, abs_of_pos (mul_pos two_pos p)]
    nlinarith [s.le g]
  obtain ⟨W', rep, null⟩ := horo.exists_null M iw' (fun g m => near g (tsupport_mul_subset_right m)) good
  refine (horo.group_eq M ⟨rep.1, fun g far => (rep.eq g far).trans ?_⟩).trans null
  simp only [eq g (horo.rational far), add_sub_cancel_right, ← Complex.re_ofReal_mul, smoothed, ← MeasureTheory.integral_const_mul]
  congr with y; simp [RamanujanBound.Change.detPos_mul]; ring

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] {K : Atlas (allPlaces P) (frank n) (Flat.Label n) (frames n) (Lattices n N)} (R : K.Net)
  {U : Set (GL (Fin n) ℝ)} {τ : P → ℝ → ℝ} {δ ε ρ w c : ℝ} {ι : Type*} {F : Filter ι} [CountableInterFilter F] (A : Family S F) {B H : P → ℝ}
  {f : Lattices n N → ℝ} {l m : ℕ}

theorem spot_lat (g) : spot (lat (n := n) N g) = -detPos g := by rw [lat, Tests.Cusp.spot_lattice]; simp

def Covers : Prop := ∃ M : ℕ, ∀ x ∈ frames n, ∃ l : ℕ, l + 1 ≤ (2 * size x.1) ^ M ∧ R.bump l (span N x) = 1

variable {R} in
theorem Covers.height (h : Covers R) (c : IsCompact J) :
    ∃ D > (0 : ℝ), ∃ M : ℕ, ∀ g, -detPos g ∈ J → ∃ l : ℕ, l + 1 ≤ D * height g ^ M ∧ R.bump l (lat N g) = 1 := by
  obtain ⟨M, h⟩ := h
  obtain ⟨D, p, size⟩ := Tests.Cusp.exists_size n N
  obtain ⟨r, le⟩ := c.isBounded.exists_norm_le
  refine ⟨(2 * D * r.exp) ^ M, by positivity, M, fun g m => ?_⟩
  obtain ⟨x, lin, eq, b⟩ := size g⁻¹
  refine (h x lin).imp fun l k => ⟨k.1.trans ?_, by rw [lat, ← eq, k.2]⟩
  have := size_pos x.1
  have := height_pos g
  grw [b, Tests.Cusp.extent, inv_inv, show |detPos g⁻¹| ≤ r by simpa using le _ m]; apply le_of_eq; ring

theorem net_nonneg (l z) : 0 ≤ R.part l z := by
  simpa [Atlas.Net.part] using mul_nonneg (R.mem l z).1 (Finset.prod_nonneg (s := .range l) fun j _ => sub_nonneg.2 (R.mem j z).2)

theorem net_core {z} (ne : R.part l z ≠ 0) : z ∈ K.core (R.chart l) := R.core l (left_ne_zero_of_mul ne)

variable (ψ f l) in
def termWeight : P → ℝ :=
  ofWeight (K.patch (R.chart l)) (K.weight (R.chart l) (R.part l * f)) * onPatch (R.chart l).1 (K.patch (R.chart l)) ((ψ ∘ Real.log) ∘ density)

variable (a : IsAtlas S U τ δ ε ρ K) (b : IsProfile S τ K B ψ J')
include a b

theorem IsAtlas.term {D s} (c : ∀ l, Continuous fun x => R.bump l (span N x))
    (C : Chart N S U (R.chart l).1 (K.patch (R.chart l)) τ δ ε w) (act : ∀ p, 0 < (K.patch (R.chart l)).e p → spot (K.point (R.chart l) p) ∈ J')
    (bound : S.Proper {(K.patch (R.chart l)).e} ∧ CycleLE N A.degree (R.chart l).1 (K.patch (R.chart l)) D) (smooth : f ∈ K.smooth) (pos : 0 < s)
    (near : ∀ g, R.part l (lat N g) ≠ 0 → |χ (-detPos g) * ∑' γ, X (global γ * g) - f (lat N g)| ≤ s) :
    Term N A.degree w (fun g => χ (-detPos g) * (ψ (-detPos g) / (-detPos g).exp ^ frank n) * X g) U (R.chart l).1 (K.patch (R.chart l)) τ δ ε (R.part l ∘ lat N)
      (termWeight ψ R f l) s D := by
  refine ⟨C, bound.1, bound.2, fun _ => net_nonneg .., by simp [lat_global], ?_, fun y ne => a.inner (c l) (R.core l) (by rw [← lat_coframe]; exact left_ne_zero_of_mul ne),
    fun _ ne => a.reach (net_core R ne), addressed_of_labelled ((isWeights _).mul (ofWeight_mem ..) (b.isBand a C act).weight),
    (deep_gt .zero).mono fun p (q : 0 < _) ne => a.duration_eq q (net_core R fun z => ne (by simp [termWeight, ofWeight, Atlas.weight_eq (R.part_smooth l smooth) q, z])), pos, ?_⟩
  · simp only [Function.comp_def, lat_coframe, Atlas.Net.part, Pi.mul_apply, Finset.prod_apply]
    exact ((c l).mul (continuous_finsetProd _ fun j _ => continuous_const.sub (c j))).comp continuous_subtype_val
  filter_upwards [a.span_frameAt (h := R.chart l)] with M eq
  filter_upwards [eq, deep_gt .zero] with p eq (q : 0 < (K.patch (R.chart l)).e p) m
  replace eq := (lat_coframe (y := ⟨_, m⟩)).trans eq
  generalize coframe (n := n) ⟨_, m⟩ = g at eq
  have mem := b.mem _ (act p q)
  have sp := a.spot_point (h := R.chart l) p
  rw [← eq, spot_lat] at mem sp
  have := density_pos (basis (R.chart l).1 (K.patch (R.chart l)) p)
  simp only [termWeight, Pi.mul_apply, ofWeight, onPatch, q, ↓reduceIte, Atlas.weight_eq (R.part_smooth l smooth) q, Function.comp, detPos_global_mul, tsum_mul_left, ← eq, ← sp]
  by_cases z : R.part l (lat N g) = 0
  · simpa [z] using pos.le
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_mul_le_of_le (α := ℝ) (R.abs_part l (lat N g))
    (norm_mul_le_of_le (α := ℝ) ((abs_of_pos mem.1).trans_le mem.2) (near g z))).trans_eq (by simp))
  rw [← Real.exp_log this, ← sp]; field_simp

theorem IsAtlas.vanishes (legs : ∀ N ≠ 0, IsConvex fun p => legs (S.chain p) N) (cont : ∀ l, Continuous fun x => R.bump l (span N x)) (covers : Covers R)
    (bd : R.Bounded H m) (cχ : Continuous χ) (room : ∀ s ∈ tsupport χ, Metric.closedBall s (2 * ρ) ⊆ J') (adm : K.Admits (spot ⁻¹' tsupport χ) B c)
    (rapid : R.Rapid (spot ⁻¹' tsupport χ) f) (cusp : IsCusp φ) (decays : Decays φ) (det : ∀ g, φ g ≠ 0 → |detPos g| ≤ r)
    (val : ∀ g, f (lat N g) = χ (-detPos g) * (φ g).re) (nz : t ≠ 0) (staged : Staged S t e (tsupport χ)) (sχ : HasCompactSupport χ) :
    res A B (fun i => R.test (A.T i) f B (A.χ i)) = 0 := by
  classical
  obtain ⟨k, ⟨_, D, bD, rfl⟩, pD, norms⟩ := b.exists_norms A a legs bd.convex
  obtain ⟨G, pG, M, cover⟩ := covers.height sχ
  obtain ⟨Q, pQ, bχ⟩ := (sχ.isCompact_range cχ).isBounded.exists_pos_norm_le
  let live (l) := ∃ z ∈ K.core (R.chart l), spot z ∈ tsupport χ
  let x (l i) := (A.T i).act ((A.T i).todd B) (R.term (A.T i) f B (A.χ i) l) ((A.sheaf i).obj {B})
  have test (i) : (A.T i).IsTest ((A.T i).LiesOn B) 1 (A.χ i) := (A.test i).mono fun _ _ => trivial
  have on := liesOn A (.of_small b.div b.nonneg (by simpa using .zero) le_rfl) b.vertical b.div b.nonneg
  have far (l) := (A.rich.eventually (R.isFar adm rapid.1 rapid.2)).mono fun i h => h l _ _ (test i)
  have core {l p} (q : 0 < (K.patch (R.chart l)).e p) (ne : K.weight (R.chart l) (R.part l * f) ((K.patch (R.chart l)).label p) ≠ 0) :
      K.point (R.chart l) p ∈ K.core (R.chart l) ∧ spot (K.point (R.chart l) p) ∈ tsupport χ :=
    (mul_ne_zero_iff.1 ((Atlas.weight_eq (R.part_smooth l rapid.1) q).symm.trans_ne ne)).imp (net_core R) (rapid.2 ·)
  have dead (l) (no : ¬live l) : ∀ᶠ i in F, x l i = 0 := by
    filter_upwards [on, far l, A.rich.eventually ((K.patch (R.chart l)).vanishes adm.div adm.div le_rfl fun p _ q ne => (no ⟨_, core q ne⟩).elim)] with i on far z
    exact ((Sheaves.thick_liesOn B).act_congr (fun M m => z _ _ _ ((A.test i).mono fun _ _ => trivial) far M m m) _ on).trans (congrFun (map_zero _) _)
  let d := m * k + 2
  have partial' (η) (p : 0 < η) : ∃ L₀, ∀ L ≥ L₀, ∀ᶠ i in F, |∑ l ∈ .range L, x l i| ≤ η * (24 * Q * G ^ d * D i) := by
    obtain ⟨X, cX, sX, near, null⟩ := staged.exists_null (θ := fun s => χ s * (ψ s / s.exp ^ frank n)) A.sizes.germs nz cusp decays det
      (cχ.mul (b.smooth.continuous.div (by fun_prop) fun _ => by positivity)) tsupport_mul_subset_left (M * d) p
    obtain ⟨Y, big⟩ := sX.exists_bound_of_continuousOn (f := fun g => G * height g ^ M) (by fun_prop)
    refine ⟨⌈Y⌉₊, fun L ge => ?_⟩
    obtain ⟨w, ⟨horo, null⟩, pw, nar⟩ := (null.and_eventually (eventually_mem_nhdsWithin.and
      (((Finset.range L).eventually_all.2 fun l _ => eventually_narrow (a.tight.about (R.chart l).1)).filter_mono nhdsWithin_le_nhds))).exists
    have act {l} : live l → ∀ p, 0 < (K.patch (R.chart l)).e p → spot (K.point (R.chart l) p) ∈ J' := fun ⟨_, m, s⟩ _ q => room _ s (a.spot_near q m)
    have main := fold (W := fun g => χ (-detPos g) * (ψ (-detPos g) / (-detPos g).exp ^ frank n) * X g)
      (T := (Finset.range L).filter live) (s := fun l => Q * G ^ d * (3 * η) / (l + 1) ^ d) A.degree e (.second a.units a.fixed pw) horo a.tight.small
      (by have := b.smooth.continuous; fun_prop (disch := intro; positivity)) sX.mul_left (fun l mem => by
        have ⟨mem, live⟩ := Finset.mem_filter.1 mem
        have C := a.chart pw (nar l mem)
        refine a.term (χ := χ) (X := X) R A b cont C (act live) (norms C (act live) (one_le_pow₀ (by simp)) (bd l)) rapid.1 (by positivity) fun g ne => ?_
        by_cases z : χ (-detPos g) = 0
        · simp [val, z]; positivity
        obtain ⟨l', le, one⟩ := cover g (subset_tsupport _ z)
        have := height_pos g
        grw [val, ← mul_sub, abs_mul, abs_sub_comm, le_div_iff₀ (by positivity), ← near g, show |χ _| ≤ Q from bχ _ ⟨_, rfl⟩,
          show l ≤ l' from not_lt.1 fun lt => ne (R.part_eq_zero lt one), le]
        apply le_of_eq; ring) fun g mem => by
      have pos : -detPos g ∈ tsupport χ := tsupport_comp_subset_preimage χ (f := fun g => -detPos g) (by fun_prop) (tsupport_mul_subset_left (tsupport_mul_subset_left mem))
      obtain ⟨l, le, one⟩ := cover g pos
      simp only [Function.comp]
      rw [Finset.sum_filter_of_ne fun l _ ne => ⟨_, net_core R ne, (spot_lat (N := N) g).symm ▸ pos⟩, ← Finset.sum_apply, R.sum_part, Pi.sub_apply,
        R.prod_eq_zero (mod_cast le.trans ((le_of_abs_le (big g (tsupport_mul_subset_right mem))).trans (Nat.ceil_le.1 ge)) : l + 1 ≤ L) one]; simp
    rw [null, smul_zero, zero_sub, abs_neg] at main
    simp only [smul_smul, ← Finset.sum_smul] at main
    replace main := main.trans (smul_le_smul_of_nonneg_right (a₂ := η * (24 * Q * G ^ d)) (le_of_eq_of_le (Finset.sum_congr rfl fun l _ => by simp only [d]; field_simp; ring)
      ((Finset.mul_sum ..).ge.trans ((mul_le_mul_of_nonneg_left (sum_inv_sq _) (show 0 ≤ 12 * Q * G ^ d * η by positivity)).trans_eq (by ring)))) pD)
    have sum : (∑ l ∈ (Finset.range L).filter live, cycle A.degree (K.patch (R.chart l)) (termWeight ψ R f l)).1 = ↑(∑ l ∈ .range L, x l) := by
      rw [Submodule.coe_sum, Finset.sum_filter]
      refine .trans (Finset.sum_congr rfl fun l mem => ?_) (map_sum (Germ.coeAddHom (M := ℝ) F) x _).symm
      split_ifs with live
      exacts [((b.isBand a (a.chart pw (nar l mem)) (act live)).res_far A (norms (a.chart pw (nar l mem)) (act live) (one_le_pow₀ (by simp)) (bd l)).1
        (fun p q ne => a.duration_eq q (core q ne).1) (far l)).symm, (Germ.coe_eq.2 (dead l live)).symm]
    have : ∀ᶠ i in F, |(∑ l ∈ .range L, x l) i| ≤ η * (24 * Q * G ^ d) * D i := (congrArg (fun x : Germ F ℝ => x ⊔ -x) sum.symm).trans_le main
    simpa only [Finset.sum_apply, mul_assoc] using this
  choose L₀ le using fun q : ℕ => partial' _ (Nat.one_div_pos_of_nat (n := q))
  simp only [← eventually_countable_forall] at le
  refine Germ.coe_eq.2 ?_
  filter_upwards [le, on, A.rich.eventually (R.isTest bd adm b.concave rapid)] with i le on ⟨_, sum⟩
  have lim := ((Sheaves.thick_liesOn B).hasSum_act (fun M m => ((sum _ _ (test i)).1 M m).hasSum) ((A.T i).todd B) on).tendsto_sum_nat.abs
  simpa using! ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _) fun q => le_of_tendsto lim (eventually_atTop.2 ⟨_, le q⟩)

end FormsAsCovers.Boundary.FinitePlaceVanishing
