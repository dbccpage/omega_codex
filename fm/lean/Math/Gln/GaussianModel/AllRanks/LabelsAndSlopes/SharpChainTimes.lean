import Gln.GaussianModel.AllRanks.EntryTimes.SharpPlaces

namespace Grand.Label
open MeasureTheory Filter Topology 𝔸 Matrix Set Chain Entry
variable {n d M : ℕ} [NeZero M] {c : Chain n} {N : Window} {φ : Test (Fin n) ℝ} {t τ τ' w θ : ℝ} {x : N.Point n}

theorem before_add (h : τ ∈ c.times M) (φ ψ) : c.before M τ (φ + ψ) = c.before M τ φ + c.before M τ ψ := by
  simp only [before, map_add, Test.add_apply, add_sub_add_comm]
  rw [integral_add (c.integrableOn_Iic M h φ) (c.integrableOn_Iic M h ψ)]; ring

omit [NeZero M] in
theorem before_smul (a : ℝ) (φ) : c.before M τ (a • φ) = a * c.before M τ φ := by
  simp only [before, map_smul, Test.smul_apply, smul_eq_mul, ← mul_sub, integral_const_mul]; ring

theorem before_eq_add (h : τ ∈ c.times M) (l : τ ≤ τ') (e : ∀ t ∈ Ioo τ τ', c.mass M t φ = θ) : c.before M τ' φ = c.before M τ φ + θ * (τ' - τ) := by
  have e' : EqOn (fun t => c.mass M t φ - φ 0) (fun _ => θ - φ 0) (Ioo τ τ') := fun t ht => by simp only [e t ht]
  have i : IntegrableOn (fun t => c.mass M t φ - φ 0) (Ioc τ τ') := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (integrableOn_const (by simp)).congr_fun e'.symm measurableSet_Ioo
  rw [before, before, ← Iic_union_Ioc_eq_Iic l, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc (c.integrableOn_Iic M h φ) i,
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo e', setIntegral_const, Real.volume_real_Ioo_of_le l, smul_eq_mul]
  ring

theorem before_le_G (s : c.z = 0) (h : ∫ x, φ x = 0) (p : ∀ t > τ, ∀ ξ, (∀ u ∈ c.group M t, psi (ξ ⬝ᵥ u) = 1) → 0 ≤ Test.mirror φ ξ) :
    c.before M τ φ ≤ c.G φ := by
  have a : 0 ≤ ∫ t in Ioi τ, c.mass M t φ := setIntegral_nonneg measurableSet_Ioi fun t ht => c.mass_nonneg_of_sharp M s t (p t ht)
  have b := c.tailPart_nonneg h fun ξ e => p (τ + 1) (lt_add_one τ) ξ fun u hu => e u (c.group_le_core M _ hu)
  linarith [c.G_eq M τ h]

theorem before_eq_G (s : c.z = 0) (p : ∀ t > τ, ∀ ξ, (∀ u ∈ c.group M t, psi (ξ ⬝ᵥ u) = 1) → Test.mirror φ ξ = 0) : c.before M τ φ = c.G φ := by
  have h : ∫ x, φ x = 0 := by simpa using p (τ + 1) (lt_add_one τ) 0
  refine (before_le_G s h fun t l ξ e => (p t l ξ e).ge).antisymm ?_
  have := before_le_G (φ := (-1 : ℝ) • φ) (M := M) (τ := τ) s (by simp [integral_neg, h]) fun t l ξ e => by simp [p t l ξ e]
  rw [before_smul] at this
  simpa using this

theorem le_before (s : c.z = 0) (h : τ ∈ c.times N.mod) (f : N.Fits φ) (p : ∀ x, 0 ≤ φ x) : φ 0 * τ ≤ c.before N.mod τ φ :=
  le_add_of_nonneg_right <| setIntegral_nonneg measurableSet_Iic fun t ht => by
    simpa using le_hasSum (c.hasSum_mass N s (c.isLowerSet_times _ ht h) f) 0 fun _ _ => p _

variable (c N) in
noncomputable def entryTime (x : N.Point n) : ℝ := sInf {t | x ∈ c.atoms N t}

@[simp] theorem entryTime_zero : entryTime c N 0 = 0 := by simp [entryTime]

theorem mem_atoms_iff (s : c.z = 0) (h : x ∈ c.atoms N τ) (hx : x ≠ 0) : x ∈ c.atoms N t ↔ entryTime c N x ≤ t := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (c.eventually_atoms N s ‖x.1‖)
  refine ⟨fun m => csInf_le ⟨a, fun t m => le_of_not_ge fun l => hx (ha t l x m le_rfl)⟩ m, fun l => c.mem_atoms_of_forall_gt N fun t' l' => ?_⟩
  obtain ⟨r, m, hr⟩ := exists_lt_of_csInf_lt (s := {t | x ∈ c.atoms N t}) ⟨τ, h⟩ (l.trans_lt l')
  exact c.atoms_mono N hr.le m

theorem entryTime_le (s : c.z = 0) (h : x ∈ c.atoms N τ) (hx : x ≠ 0) : entryTime c N x ≤ τ := (mem_atoms_iff s h hx).1 h

theorem entryTime_eq_entry (s : c.z = 0) (hτ : τ ∈ c.times N.mod) (hw : 0 < w) (far : ∀ y ∈ c.atoms N τ, Within w y 0 → y = 0) (h : x ∈ c.atoms N τ) :
    entryTime c N x = entry c N 1 w x := by
  obtain rfl | hx := eq_or_ne x 0
  · rw [entry_one, show gap (Entry.round _ w) N.mod (N.point (0 : N.Point n)) = 0 by ext; simp [gap]]; simp
  have l := entryTime_le s h hx
  refine le_antisymm ?_ (entry_le_of_sharp s hw (fun t a _ y b => far y (c.atoms_mono N (a.le.trans l) b)) ((mem_atoms_iff s h hx).2 le_rfl)
    fun a => hx (far x h a))
  have := le_entry_of_sharp (τ := entryTime c N x) (x := x) s one_ne_zero hw fun t a => ⟨c.isLowerSet_times _ (a.le.trans l) hτ, fun y b e => by
    obtain rfl := sub_eq_zero.1 (far (y - x) (sub_mem (c.atoms_mono N (a.le.trans l) b) h) ⟨sub_eq_zero.2 e.1, by simpa using e.2⟩)
    exact (entryTime_le s b hx).not_gt a⟩
  rwa [c.fibreWeight_eq_zero c.leg_prime.not_dvd_one, add_zero] at this

open Classical in
theorem hasSum_mass_of_le (s : c.z = 0) (hτ : τ ∈ c.times N.mod) (f : N.Fits φ) (l : t ≤ τ) :
    HasSum (fun x : c.atoms N τ => if x.1 ∈ c.atoms N t then φ (N.point x) else 0) (c.mass N.mod t φ) := by
  refine ((AddSubgroup.inclusion_injective (c.atoms_mono N l)).hasSum_iff fun x hx => ite_eq_right fun m => hx ⟨⟨x, m⟩, rfl⟩).1 ?_
  simpa [Function.comp_def] using c.hasSum_mass N s (c.isLowerSet_times _ l hτ) f

theorem hasSum_entryTime (s : c.z = 0) (hτ : τ ∈ c.times N.mod) (f : N.Fits φ) (h : Summable fun x : c.atoms N τ => φ (N.point x) * entryTime c N x) :
    HasSum (fun x : c.atoms N τ => φ (N.point x) * entryTime c N x) (c.mass N.mod τ φ * τ - c.before N.mod τ φ) := by
  classical
  have : Countable (c.atoms N τ) := ((countable_iUnion fun k : ℕ => (c.finite_atoms N s hτ k).countable).mono
    (s₁ := c.atoms N τ) fun x hx => mem_iUnion.2 ⟨⌈‖x.1‖⌉₊, by exact ⟨hx, Nat.le_ceil _⟩⟩).to_subtype
  let v (x : c.atoms N τ) : ℝ := if x = 0 then 0 else φ (N.point x)
  have int (y a : ℝ) (l : a ≠ 0 → y ≤ τ) : ∫ t in Iic τ, (Ici y).indicator (fun _ => a) t = a * (τ - y) := by
    by_cases z : a = 0; · simp [z]
    rw [setIntegral_indicator measurableSet_Ici, Iic_inter_Ici, setIntegral_const, Real.volume_real_Icc_of_le (l z), smul_eq_mul, mul_comm]
  have le (x) (hx : v x ≠ 0) : entryTime c N x ≤ τ := entryTime_le s x.2 fun e => hx (ite_eq_left (Subtype.ext e))
  have sum : HasSum (fun x => v x * (τ - entryTime c N x)) (c.mass N.mod τ φ * τ - ∑' x : c.atoms N τ, φ (N.point x) * entryTime c N x - φ 0 * τ) := by
    refine ((((c.hasSum_mass N s hτ f).mul_right τ).sub h.hasSum).sub (hasSum_ite_eq 0 (φ 0 * τ))).congr_fun fun x => ?_
    by_cases z : x = 0 <;> simp [v, z, mul_sub]
  have key := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Iic τ)) (F := fun x : c.atoms N τ => (Ici (entryTime c N x)).indicator fun _ => v x)
    (fun x => (integrable_indicator_iff measurableSet_Ici).2 (integrableOn_const (by simp [Ici_inter_Iic]))) <| sum.summable.norm.congr fun x => by
      simp only [norm_indicator_eq_indicator_norm]
      rw [int _ _ fun z => le x (norm_ne_zero_iff.1 z)]
      by_cases z : v x = 0; · simp [z]
      rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.2 (le x z))]
  simp only [int _ _ (le _)] at key
  rw [setIntegral_congr_fun (g := fun t => c.mass N.mod t φ - φ 0) measurableSet_Iic fun t l => ?_] at key
  · convert h.hasSum using 1
    rw [before, key.unique sum]; ring
  refine (((hasSum_mass_of_le s hτ f l).sub (hasSum_ite_eq 0 (φ 0))).congr_fun fun x => ?_).tsum_eq
  by_cases z : x = 0; · simp [v, z]
  simp [v, z, indicator_apply, mem_atoms_iff (t := t) s x.2 (by simpa using z)]

def Free (L : AddSubgroup (N.Point n)) : Prop := ∀ x ∈ L, x.1 = 0 → x = 0

namespace Free
variable (h : Free (c.atoms N τ)) (s : c.z = 0) (hτ : τ ∈ c.times N.mod) (dv : M ∣ N.mod)
include h

theorem of_le (l : t ≤ τ) : Free (c.atoms N t) := fun x hx => h x (c.atoms_mono N l hx)

include s hτ dv

theorem speed_eq : c.speed N.mod M τ = 1 := by
  have z (a) (ha : a ∈ (c.ball N τ).tors) : a = 0 := by
    obtain ⟨j, f, e⟩ := (c.ball N τ).exists_frame
    rw [← e, AtomicBall.tors_ball] at ha
    refine congrArg Prod.snd (h (0, a) ?_ rfl)
    rw [← c.points_ball N s hτ, ← e, AtomicBall.points_ball]
    refine ⟨(0, ⟨a, ha⟩), Prod.ext ?_ (by simp [← Pi.zero_def])⟩
    rw [f.addr_fst, show f.coord (0, ⟨a, ha⟩) = 0 by ext; simp, map_zero]
  rw [c.speed_eq_card N M hτ dv, Nat.cast_eq_one, Nat.card_eq_one_iff_exists]
  exact ⟨⟨0, by simp⟩, fun a => Subtype.ext (z a a.2.1)⟩

theorem timeChange_eq_self : c.modulusChangeTime N.mod M τ = τ := by
  rw [(c.modulusChangeTime_eq_integral N.mod M hτ).2, setIntegral_eq_zero_of_forall_eq_zero, add_zero]
  exact fun t l => sub_eq_zero.2 ((h.of_le l).speed_eq s (c.isLowerSet_times _ l hτ) dv)

theorem mem_times : τ ∈ c.times M := h.timeChange_eq_self s hτ dv ▸ c.timeChange_mem_times N.mod M hτ

theorem group_eq : c.group M τ = c.group N.mod τ := by simpa only [h.timeChange_eq_self s hτ dv] using c.group_timeChange N.mod M hτ

theorem mass_eq (φ) : c.mass M τ φ = c.mass N.mod τ φ := by
  simpa only [h.timeChange_eq_self s hτ dv, h.speed_eq s hτ dv, one_mul] using c.speed_mul_mass_timeChange N.mod M hτ φ

theorem before_eq (φ) : c.before M τ φ = c.before N.mod τ φ := by simpa only [h.timeChange_eq_self s hτ dv] using c.before_timeChange N.mod M hτ φ

end Free

theorem anomaly_of_sharp (s : c.z = 0) (hd : d ≠ 0) : c.anomaly d = c.zp d := by rw [c.anomaly_nat hd, s, zero_mul, sub_zero]

theorem le_before_of_leg (s : c.z = 0) (h : τ ∈ c.times M) (hd : ¬c.leg ∣ d) (hM : ¬c.leg ∣ M) (f : φ.level ∣ d) (p : ∀ x, 0 ≤ φ x) :
    φ 0 * τ ≤ c.before M τ φ := by
  have : NeZero d := ⟨by rintro rfl; simp at hd⟩
  have h' : τ ∈ c.times (d * M) := by rwa [c.mem_times_mul M this.1, anomaly_of_sharp s this.1, c.fibreWeight_eq_zero hd, add_zero]
  have free : Free (c.atoms (.sym (d * M)) τ) := fun x a b => by
    obtain ⟨k, e⟩ := c.exists_leg_pow_smul (.sym (d * M)) s h' a b
    have u : IsUnit ((c.leg ^ k : ℕ) : ZMod ((d * M) ^ 2)) :=
      (ZMod.isUnit_iff_coprime _ _).2 (.pow _ _ (c.leg_prime.coprime_iff_not_dvd.2 (c.leg_prime.not_dvd_mul hd hM)))
    exact Prod.ext b (funext fun i => u.mul_right_eq_zero.1 ((nsmul_eq_mul _ _).symm.trans (congrArg (·.2 i) e)))
  rw [free.before_eq s h' (dvd_mul_left M d)]
  exact le_before (N := .sym (d * M)) s h' (Window.fits_of_level (f.mul_right M) (f.mul_right M)) p

theorem Free.shrink (h : Free (c.atoms N τ)) (s : c.z = 0) (hτ : τ ∈ c.times N.mod) (dv : d ∣ N.mod) (f : N.Fits φ) (f' : N.Fits (shrink d φ))
    (pure : ∀ x ∈ c.atoms N τ, (∃ a, d • a = x.2) → ∃ y ∈ c.atoms N τ, d • y = x) :
    c.mass N.mod τ (shrink d φ) = c.mass N.mod τ φ ∧ c.before N.mod τ (shrink d φ) = c.before N.mod τ φ + (φ 0 - c.mass N.mod τ φ) * c.zp d := by
  obtain ⟨M, e⟩ := dv
  have hd : d ≠ 0 := left_ne_zero_of_mul (e ▸ NeZero.ne N.mod)
  have : NeZero M := ⟨right_ne_zero_of_mul (e ▸ NeZero.ne N.mod)⟩
  have dv : M ∣ N.mod := Dvd.intro_left d e.symm
  have hq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have early (t) (l : t ≤ τ) : c.mass N.mod t (Chain.shrink d φ) = c.mass N.mod (t - c.zp d) φ := by
    rw [← (h.of_le l).mass_eq s (c.isLowerSet_times _ l hτ) dv, e, c.mass_mul M hd, anomaly_of_sharp s hd, sub_add_cancel]
  have late (t) (l : τ - c.zp d ≤ t) (l' : t ≤ τ) : c.mass N.mod t φ = c.mass N.mod τ φ := by
    refine (hasSum_mass_of_le s hτ f l').unique ((c.hasSum_mass N s hτ f).congr_fun fun x => ?_)
    by_cases z : φ (N.point x) = 0; · simp [z]
    obtain ⟨a, ha⟩ := Window.exists_inCell.2 (f'.support (x := (d : ℚ)⁻¹ • N.point x) (by rwa [shrink_apply hq, smul_inv_smul₀ hq]))
    have mul {y : Fin n → 𝔸f} {a} (h : N.InCell y a) : N.InCell ((d : ℚ) • y) (d • a) := by
      simpa only [natCast_zsmul, Nat.cast_smul_eq_nsmul] using h.zsmul d
    obtain ⟨y, ⟨v, hv, m⟩, hy⟩ := pure x x.2 ⟨a, (mul ha).unique (by rw [← map_smul, smul_inv_smul₀ hq]; exact Window.inCell_lift _)⟩
    refine ite_eq_left (hy ▸ c.atoms_mono N l ⟨(d : ℚ) • v, mul hv, ?_⟩)
    have := (c.smul_mem_group_mul M hd (t := τ - c.zp d) (x := vec y.1 v)).2 (by rwa [anomaly_of_sharp s hd, sub_add_cancel, h.group_eq s hτ dv])
    rw [← e, Nat.cast_smul_eq_nsmul] at this
    rwa [Nat.cast_smul_eq_nsmul]
  have l := sub_le_self τ (c.fibreWeight_nonneg d)
  refine ⟨(early τ le_rfl).trans (late _ le_rfl l), ?_⟩
  have z : Chain.shrink d φ 0 = φ 0 := by rw [shrink_apply hq, smul_zero]
  have := (measurePreserving_sub_right volume (c.zp d)).setIntegral_preimage_emb (measurableEmbedding_subRight _) (fun t => c.mass N.mod t φ - φ 0)
    (Iic (τ - c.zp d))
  rw [preimage_sub_const_Iic, sub_add_cancel] at this
  rw [before_eq_add (φ := φ) (c.isLowerSet_times _ l hτ) l fun t a => late t a.1.le a.2.le, before, before, z, ← this,
    setIntegral_congr_fun measurableSet_Iic fun t l => congrArg (· - φ 0) (early t l)]
  ring

end Grand.Label
