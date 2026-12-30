import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.FiniteTypeSubrings

noncomputable section
namespace ArthurParameters.Cut.Carrier
open RamanujanBound Variety Function Jet Filter
variable {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime] {X : Variety k} [X.Projective] [IsDomain X.A] [X.Integral] {Γ : Type} [Group Γ]
  {C : X.Covering Γ} [C.Smooth] {T : Bool → Cone k} {𝒦 : Carrier C T}
set_option linter.unusedSectionVars false
variable {c : 𝒦.Sites} {g h : X.G} {m n : ℤ} {f f' : Sec X} {d : 𝒦.Deg}

variable (𝒦 c) in
abbrev step : X.G := (𝒦.bump c).b • 𝒦.L c.1

theorem coeff_bump (p : ℕ) (h : f ∈ (𝒦.chart c.2).fil n) :
    (𝒦.bump c).val ^ p * f ∈ (𝒦.chart c.2).fil n ∧ (𝒦.chart c.2).coeff n ((𝒦.bump c).val ^ p * f) = (𝒦.chart c.2).coeff n f := by
  have a := Chart.fil_pow (𝒦.bump c).fil p
  have := Chart.coeff_mul a h
  rw [Chart.coeff_pow (𝒦.bump c).fil, (𝒦.bump c).coeff] at this
  exact ⟨by simpa using Chart.fil_mul a h, by simpa using this⟩

theorem eventually_bump (c : 𝒦.Sites) (j : ℕ) : ∀ᶠ q : ℕ in atTop, ∀ a b, toSec X b = (𝒦.bump c).val ^ q * toSec X a →
    ∀ x ∉ (𝒦.chart c.2).core, b ∈ x.near ((𝒦.base c.1).J ^ j) := by
  filter_upwards [eventually_near (𝒦.base c.1).J (isClosed_zeros (𝒦.base c.1).J) (fun _ h _ _ _ => h) j] with q H a b e x n
  by_cases hx : x ∈ X.zeros (𝒦.base c.1).J; swap
  · obtain ⟨t, m, ht⟩ := exists_form hx
    exact ⟨t ^ j, mt (x.isPrime.mem_of_pow_mem _) ht, Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow m j)⟩
  obtain ⟨⟨t, ht, p⟩, s, hs, v, r⟩ := And.intro ((𝒦.base c.1).exists_bump x 1) (Sat.exists_den (𝒦.bump c).val x.ideal.one_notMem)
  refine Point.near_of_smul (s := (t * s) ^ q) (mt (x.isPrime.mem_of_pow_mem _) (x.isPrime.mul_notMem ht hs)) ?_
  rw [show ((t * s) ^ q).val • b = a • (t.val * v) ^ q from Sat.of_injective 1 (by simp [e, ← r]; ring)]
  refine Submodule.smul_mem _ a (H x hx (Ideal.pow_mem_pow (mem_vanishing.2 fun z hz => ?_) q))
  by_cases m : z ∈ (𝒦.chart c.2).core
  · obtain ⟨u, hu, m⟩ := p c.2 z (by simp [m, n])
    exact z.ideal.mul_mem_right _ ((z.isPrime.mem_or_mem (hz (Ideal.pow_le_self one_ne_zero m))).resolve_left hu)
  · exact z.ideal.mul_mem_left _ (Sat.of_mem_one.1 (r ▸ Ideal.mul_mem_left _ _ ((𝒦.bump c).van z hz m)))

theorem exists_coeff (gen : X.Generated g) (y : (T c.1).Pt) : ∃ a ∈ X.deg g, ∃ n, (𝒦.chart c.2).coeff n (toSec X a) ∉ y.ideal := by
  obtain ⟨z, l, core, -⟩ := y.exists_core
  obtain ⟨a, h, n⟩ := gen ((𝒦.chart c.2).pt z.base)
  exact ⟨a, h, not_forall.1 fun m => n (Sat.of_mem_one.1 ((Chart.mem_van_iff _ core (Sat.of_mem h)).2 fun j => Cone.Pt.ideal_mono l (m j)))⟩

namespace Model
variable (R : 𝒦.Model) (c g n)

def SectionsOfWeightAt : Submodule k (Sec X) where
  carrier := {f | ∃ w, w c = n ∧ f ∈ R.has (g, w)}
  zero_mem' := ⟨fun _ => n, rfl, zero_mem _⟩
  add_mem' := fun ⟨v, a, p⟩ ⟨w, b, q⟩ => ⟨v ⊓ w, by simp [a, b], add_mem (has_mono p rfl inf_le_left) (has_mono q rfl inf_le_right)⟩
  smul_mem' r _ := fun ⟨w, a, p⟩ => ⟨w, a, Submodule.smul_mem _ r p⟩

def lifts : Submodule k (T c.1).Sec := ⨆ p : ℕ, (R.SectionsOfWeightAt c (g + p • 𝒦.step c) n).map ((𝒦.chart c.2).coeff n)

variable {R c g n}

theorem at_sec : f ∈ R.SectionsOfWeightAt c g n → f ∈ sec X g := fun ⟨_, _, _, h, e⟩ => e ▸ val_sec h
theorem at_fil : f ∈ R.SectionsOfWeightAt c g n → f ∈ (𝒦.chart c.2).fil n := fun ⟨_, w, _, h, e⟩ => w ▸ e ▸ val_fil h c

theorem at_mul {l : X.G} {j : ℤ} (p : f ∈ R.SectionsOfWeightAt c g m) (q : f' ∈ R.SectionsOfWeightAt c h n) (e : g + h = l := by first | rfl | abel | module) (w : m + n = j := by omega) :
    f * f' ∈ R.SectionsOfWeightAt c l j := by
  obtain ⟨⟨u, rfl, a⟩, v, rfl, b⟩ := And.intro p q
  exact ⟨u + v, w, e ▸ mul_mem_deg_of_add_eq (deg := R.has) a b⟩

theorem at_mono (p : f ∈ R.SectionsOfWeightAt c g n) (l : m ≤ n) : f ∈ R.SectionsOfWeightAt c g m :=
  let ⟨w, e, p⟩ := p; ⟨update w c m, by simp, has_mono p rfl (update_le_self_iff.2 (e ▸ l))⟩

theorem at_form {a : X.A} (h : a ∈ X.deg g) : toSec X a ∈ R.SectionsOfWeightAt c g (𝒦.low g c) := ⟨_, rfl, R.base h⟩

theorem at_bump (h : f ∈ R.SectionsOfWeightAt c g n) (p : ℕ) : (𝒦.bump c).val ^ p * f ∈ R.SectionsOfWeightAt c (g + p • 𝒦.step c) n := by
  induction p with
  | zero => simpa
  | succ p ih => rw [pow_succ', mul_assoc]; exact at_mul (m := 0) (g := 𝒦.step c) ⟨𝒦.low (𝒦.step c), by simp, _, R.σ_mem c, R.val_σ c⟩ ih (by module)

theorem mem_lifts {u : (T c.1).Sec} : u ∈ R.lifts c g n ↔ ∃ p : ℕ, ∃ f ∈ R.SectionsOfWeightAt c (g + p • 𝒦.step c) n, (𝒦.chart c.2).coeff n f = u :=
  Submodule.mem_iSup_of_directed (fun p : ℕ => (R.SectionsOfWeightAt c (g + p • 𝒦.step c) n).map ((𝒦.chart c.2).coeff n)) <| Monotone.directed_le <| monotone_nat_of_le_succ fun _ _ ⟨_, h, e⟩ =>
    ⟨_, by rw [add_smul, ← add_assoc]; exact at_bump h 1, (coeff_bump 1 (at_fil h)).2.trans e⟩

theorem lifts_mul {u v : (T c.1).Sec} (p : u ∈ R.lifts c g m) (q : v ∈ R.lifts c h n) : u * v ∈ R.lifts c (g + h) (m + n) := by
  obtain ⟨⟨i, _, a, rfl⟩, j, _, b, rfl⟩ := And.intro (mem_lifts.1 p) (mem_lifts.1 q)
  exact mem_lifts.2 ⟨i + j, _, at_mul a b (by module), Chart.coeff_mul (at_fil a) (at_fil b)⟩

theorem lifts_le {u : (T c.1).Sec} (h : u ∈ R.lifts c g n) : u ∈ (T c.1).sec ((𝒦.chart c.2).deg g, n) := by
  obtain ⟨p, f, a, rfl⟩ := mem_lifts.1 h
  simpa [𝒦.near] using (𝒦.chart c.2).coeff_mem (at_sec a) n

theorem eventually_at (h : f ∈ sec X g) (p : f ∈ (𝒦.chart c.2).fil n) : ∀ᶠ R in 𝒦.large, f ∈ R.SectionsOfWeightAt c g n :=
  (eventually_has (mem_update h p)).mono fun _ h => ⟨_, by simp, h⟩

theorem eventually_lifts {u : (T c.1).Sec} (h : u ∈ (T c.1).sec ((𝒦.chart c.2).deg g, n)) : ∀ᶠ R in 𝒦.large, u ∈ R.lifts c g n := by
  obtain ⟨p, H⟩ := eventually_atTop.1 (𝒦.eventually_lead c.2 g n)
  obtain ⟨f, a, b, e⟩ := H _ (Nat.le_mul_of_pos_right p (𝒦.bump c).pos) u h
  exact (eventually_at a b).mono fun _ h => mem_lifts.2 ⟨p, f, by rwa [mul_smul] at h, e⟩

variable (c) in
theorem eventually_coeff : ∀ᶠ R in 𝒦.large, ∀ g, ∀ a ∈ X.deg g, ∀ n, (𝒦.chart c.2).coeff n (toSec X a) ∈ R.lifts c g n := by
  have (a : X.Form) : ∀ᶠ R in 𝒦.large, ∀ n, (𝒦.chart c.2).coeff n (toSec X a.val) ∈ R.lifts c a.deg n := by
    have ha : toSec X a.val ∈ sec X a.deg := Sat.of_mem a.mem
    obtain ⟨Q, H⟩ := Cone.exists_generators ((𝒦.chart c.2).pull_mem ha)
    rw [← Chart.series_eq _ ha] at H
    filter_upwards [(eventually_all_finset Q).2 fun n _ => eventually_lifts (Chart.coeff_mem _ ha n),
      eventually_all.2 fun l => eventually_lifts (c := c) (g := 0) (map_zero (𝒦.chart c.2).deg ▸ Cone.coord_mem l)] with R p q n
    have := H (⨆ n, R.lifts c a.deg n) (fun l => iSup_le (a := (⨆ n, R.lifts c a.deg n).comap (.mulLeft k ((T c.1).coord l))) fun n u h =>
      Submodule.mem_iSup_of_mem _ (zero_add a.deg ▸ lifts_mul (q l) h)) (fun j h => Submodule.mem_iSup_of_mem j (p j h)) n
    rw [← DirectSum.decompose_of_mem_same _ ((𝒦.chart c.2).coeff_mem ha n)]
    refine iSup_le (a := (R.lifts c a.deg n).comap (GradedAlgebra.proj (T c.1).sec ((𝒦.chart c.2).deg a.deg, n))) (fun j u h => ?_) this
    rw [Submodule.mem_comap, GradedAlgebra.proj_apply]
    obtain rfl | ne := eq_or_ne j n
    · rwa [DirectSum.decompose_of_mem_same _ (lifts_le h)]
    · rw [DirectSum.decompose_of_mem_ne _ (lifts_le h) (by simpa)]; exact zero_mem _
  obtain ⟨t, gen⟩ := exists_generators X
  filter_upwards [(eventually_all_finset t).2 fun a _ => this a] with R H
  let S g := ⨅ n, (R.lifts c g n).comap ((𝒦.chart c.2).coeff n ∘ₗ (toSec X).toLinearMap)
  have mem {g a} : a ∈ S g ↔ ∀ n, (𝒦.chart c.2).coeff n (toSec X a) ∈ R.lifts c g n := Submodule.mem_iInf _
  refine fun g a h => mem.1 (gen S { one_mem := mem.2 fun n => ?_, mul_mem := fun g h a b p q => mem.2 fun n => ?_ } (fun a h => mem.2 (H a h)) g h)
  · obtain rfl | ne := eq_or_ne n 0
    · exact mem_lifts.2 ⟨0, _, by simpa using at_form (R := R) (c := c) X.one_mem, rfl⟩
    · simp [Chart.coeff_apply, ne]
  · rw [Chart.coeff_apply, map_mul, map_mul]
    exact coeff_mul_mem fun i j e => e ▸ lifts_mul (mem.1 p i) (mem.1 q j)

theorem at_pow (H : ∀ a ∈ (𝒦.base c.1).forms, toSec X a ∈ R.SectionsOfWeightAt c ((𝒦.base c.1).b • 𝒦.L c.1) 1) (j : ℕ) :
    ∀ a ∈ (𝒦.base c.1).J ^ j, ∀ g, toSec X (X.O.proj g a) ∈ R.SectionsOfWeightAt c g (𝒦.low g c + j) := by
  induction j with
  | zero => exact fun a _ g => by simpa using at_form (X.O.proj_mem g a)
  | succ j ih =>
    refine fun a h g => Submodule.mul_induction_on (C := fun a => toSec X (X.O.proj g a) ∈ _) (show a ∈ _ ^ j * (𝒦.base c.1).J from h) (fun a ha b hb => ?_)
      fun _ _ p q => by simpa only [map_add] using add_mem p q
    obtain ⟨u, -, rfl⟩ := Submodule.mem_span_finset.1 ((𝒦.base c.1).span.le hb)
    rw [Finset.mul_sum, map_sum, map_sum]
    refine sum_mem fun b hb => ?_
    rw [smul_eq_mul, ← mul_assoc, ← smul_eq_mul _ b, X.O.proj_smul_right ((𝒦.base c.1).mem b hb), smul_eq_mul, map_mul]
    exact at_mul (ih _ (Ideal.mul_mem_right _ _ ha) _) (H b hb) (sub_add_cancel ..) (by simp [add_assoc])

variable (c) in
theorem eventually_all_at : ∀ᶠ R in 𝒦.large, ∀ h, X.Ample h → ∀ g, ∃ q : ℕ, ∀ n, ∀ f ∈ sec X (g + q • h), f ∈ (𝒦.chart c.2).fil n →
    ∃ p : ℕ, (𝒦.bump c).val ^ p * f ∈ R.SectionsOfWeightAt c (g + q • h + p • 𝒦.step c) n := by
  have base (a) (h : a ∈ (𝒦.base c.1).forms) := eventually_at (c := c) (n := 1) (Sat.of_mem ((𝒦.base c.1).mem a h)) <|
    Chart.fil_mono ((𝒦.base c.1).fil c.2 h) (by exact_mod_cast Nat.mul_pos (T c.1).unit_pos (𝒦.base c.1).n_pos)
  filter_upwards [eventually_coeff c, (eventually_all_finset _).2 base] with R lift base h hh g
  obtain ⟨q, G, G'⟩ := ((Power.good_ring hh (𝒦.generated c.1) .zero g).and (Power.good_pow (J := (𝒦.base c.1).J) (s := fun f : (𝒦.base c.1).forms => f.1) hh
    (𝒦.generated c.1) .zero (fun f => (𝒦.base c.1).mem f f.2) (by simp [(𝒦.base c.1).span]) g)).exists
  refine ⟨q, fun n => ?_⟩
  generalize g + q • h = g at *
  have form (p : ℕ) {f} (h : f ∈ sec X (g + p • 𝒦.step c)) := exists_toSec (by simpa [mul_smul] using G (p * (𝒦.bump c).b) 0) h
  obtain ⟨e, near⟩ := ((𝒦.base c.1).near_of_jet c.2 (n - 𝒦.low g c).toNat).exists
  obtain ⟨N, depth⟩ := (𝒦.chart c.2).exists_depth ((𝒦.chart c.2).deg g) e
  obtain ⟨r, bump, le⟩ := ((eventually_bump c (n - 𝒦.low g c).toNat).and (eventually_ge_atTop ((n - 𝒦.low g c).toNat * (𝒦.base c.1).b))).exists
  have mul {p : ℕ} {f} (h : f ∈ sec X (g + p • 𝒦.step c)) (r : ℕ) : (𝒦.bump c).val ^ r * f ∈ sec X (g + (p + r) • 𝒦.step c) :=
    mul_mem_deg_of_add_eq (SetLike.pow_mem_graded r (𝒦.bump c).mem) h (by module)
  suffices ∀ (j : ℕ) (m : ℤ), n ≤ m → N ≤ m + j → ∀ p : ℕ, ∀ f ∈ sec X (g + p • 𝒦.step c), f ∈ (𝒦.chart c.2).fil m →
      ∃ r : ℕ, (𝒦.bump c).val ^ r * f ∈ R.SectionsOfWeightAt c (g + (p + r) • 𝒦.step c) n by simpa using this (N - n).toNat n le_rfl (by omega) 0
  intro j
  induction j with
  | zero =>
    intro m _ l p f hf z
    obtain ⟨⟨a, -, rfl⟩, b, hb, eq⟩ := And.intro (form _ hf) (form _ (mul hf r))
    have := at_pow base _ b (Power.mem_of_near (by
      simpa [mul_smul] using G' _ ((p + r) * (𝒦.bump c).b) 0 ((le.trans le_add_self).trans (Nat.le_mul_of_pos_right _ (𝒦.bump c).pos))) hb fun x =>
        (em _).elim (near hb (by
          rw [← Chart.pull_toSec, eq]
          exact depth _ (by simp [𝒦.near]) _ (mul hf r) (Chart.fil_mono (coeff_bump r z).1 (by omega))) x) (bump a b eq x)) (g + (p + r) • 𝒦.step c)
    rw [X.O.proj_of_mem hb, eq] at this
    exact ⟨r, at_mono this (by simp; omega)⟩
  | succ j ih =>
    intro m l l' p f hf z
    obtain ⟨a, ha, eq⟩ := form _ hf
    obtain ⟨s, f', h, e⟩ := mem_lifts.1 (eq ▸ lift _ a ha m)
    rw [add_assoc, ← add_smul] at h
    obtain ⟨r, H⟩ := ih (m + 1) (by omega) (by omega) _ _ (sub_mem (mul hf s) (at_sec h))
      (Chart.fil_succ (sub_mem (coeff_bump s z).1 (at_fil h)) (by rw [map_sub, (coeff_bump s z).2, e, sub_self]))
    have := at_mono (at_bump h r) l
    rw [add_assoc, ← add_smul] at this
    exact ⟨s + r, add_assoc p s r ▸ Set.mem_of_eq_of_mem (by ring) (add_mem H this)⟩

variable (R c) in
structure Near (P : Ideal R.M.A) : Prop where
  isPrime : P.IsPrime
  σ : R.σ c ∉ P
  t (e : 𝒦.Sites) : R.t e ∈ P → e = c
  ample : ∃ d : 𝒦.Deg, X.Ample d.1 ∧ ∃ a ∈ R.part d, a ∉ P

variable (R) in
class Full : Prop where
  near (c : 𝒦.Sites) (y : (T c.1).Pt) : R.Near c (y.ideal.comap (R.lead c))
  has {c P} {d : 𝒦.Deg} {f} : R.Near c P → f ∈ sec X d.1 → f ∈ (𝒦.chart c.2).fil (d.2 c) → ∃ e, ∃ b ∈ R.part e, b ∉ P ∧ R.val b * f ∈ R.has (e + d)

theorem eventually_full : ∀ᶠ R in 𝒦.large, R.Full := by
  filter_upwards [eventually_all.2 eventually_all_at, eventually_all.2 eventually_coeff] with R H lift
  refine ⟨fun c y => ⟨inferInstance, by simp [y.ideal.one_notMem], fun e h => by_contra fun n => by simp [n, y.ideal.one_notMem] at h, ?_⟩,
    fun {c P d f} ⟨i, σ, t, e, he, a, ha, n⟩ hf z => ?_⟩
  · obtain ⟨h, hh, gen⟩ := X.exists_polarises_generated
    obtain ⟨a, ha, n, m⟩ := exists_coeff gen y
    obtain ⟨p, _, ⟨w, rfl, b, hb, rfl⟩, e⟩ := mem_lifts.1 (lift c h a ha n)
    exact ⟨(_, w), hh.ample.add_generated (((𝒦.generated _).nsmul _).nsmul p), b, hb, by rwa [Ideal.mem_comap, (lead_eq hb).trans e]⟩
  obtain ⟨q, H⟩ := H c _ he d.1
  have hq := SetLike.pow_mem_graded q ha
  obtain ⟨p, w, eq, h⟩ := H _ _ (mul_mem_deg_of_add_eq (val_sec hq) hf (add_comm ..)) (Chart.fil_mul (val_fil hq c) z)
  refine ⟨_, _, mul_mem_deg_of_add_eq (mul_mem_deg_of_add_eq (SetLike.pow_mem_graded p (R.σ_mem c)) hq rfl) (R.prod_mem fun s => ((p • 𝒦.least (𝒦.step c) + q • e + d).2 s - w s).toNat) rfl,
    i.mul_notMem (i.mul_notMem (mt (i.mem_of_pow_mem _) σ) (mt (i.mem_of_pow_mem _) n)) fun m => ?_,
    Set.mem_of_eq_of_mem (by simp [mul_assoc]) (has_mono h (by simp; abel) fun s => ?_)⟩
  · obtain ⟨s, -, m⟩ := i.prod_mem_iff.1 m
    obtain rfl := t s (i.mem_of_pow_mem _ m)
    simp [eq, P.one_notMem] at m
  · simp only [Prod.snd_add, Pi.add_apply, step]; omega

namespace Near
variable [R.Full] {P : Ideal R.M.A} (N : R.Near c P)
include N

theorem surj {u : (T c.1).Sec} (h : u ∈ (T c.1).sec (𝒦.cone c d)) : ∃ e, ∃ b ∈ R.part e, b ∉ P ∧ ∃ a ∈ R.part (e + d), R.lead c a = R.lead c b * u := by
  obtain ⟨p, H⟩ := eventually_atTop.1 (𝒦.eventually_lead c.2 d.1 (d.2 c))
  obtain ⟨f, hf, z, rfl⟩ := H _ (Nat.le_mul_of_pos_right p (𝒦.bump c).pos) u h
  obtain ⟨e, b, hb, n, h⟩ := Full.has (d := p • 𝒦.least (𝒦.step c) + d) N (mem_deg_of_eq hf (by simp; module)) (by simpa)
  obtain ⟨a, ha, v⟩ := R.mem_has.1 h
  refine ⟨_, _, mul_mem_deg_of_add_eq hb (SetLike.pow_mem_graded p (R.σ_mem c)) rfl, N.isPrime.mul_notMem n (mt (N.isPrime.mem_of_pow_mem _) N.σ), a, mem_deg_of_eq ha (add_assoc ..).symm, ?_⟩
  simpa [lead_eq ha, lead_eq hb, v] using Chart.coeff_mul (val_fil hb c) z

theorem inj {a : R.M.A} (h : a ∈ R.part d) (z : R.lead c a = 0) : ∃ e, ∃ b ∈ R.part e, b ∉ P ∧ R.t c ∣ b * a := by
  obtain ⟨e, b, hb, n, p⟩ := Full.has (d := (d.1, d.2 + Pi.single c 1)) N (val_sec h :) (by simpa using Chart.fil_succ (val_fil h c) ((lead_eq h).symm.trans z))
  obtain ⟨r, hr, v⟩ := R.mem_has.1 p
  exact ⟨e, b, hb, n, r, val_inj (mul_mem_deg_of_add_eq hb h rfl) (mul_mem_deg_of_add_eq (R.t_mem c) hr (by ext <;> simp; ring)) (by simp [v])⟩

end Near
end Model
end ArthurParameters.Cut.Carrier
