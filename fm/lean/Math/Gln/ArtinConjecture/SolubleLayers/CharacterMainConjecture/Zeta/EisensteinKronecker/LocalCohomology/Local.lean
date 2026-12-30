import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.Finite
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.Residue
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
open Z.K
open CechFormalProperties
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {N d r : ℕ} {x y : n → k} {L : Submodule ℤ (n × X.Φ → ℂ)} {H H' : Matrix (n × X.Φ) (n × X.Φ) ℂ} {θ θ' G : (n × X.Φ → ℂ) → ℂ}
  {U : ChartCandidate (n × X.Φ)} {s t w : List (ChartCandidate (n × X.Φ))} {F F' : Fn (n × X.Φ)} {S T : Set (ChartCandidate (n × X.Φ))}
local notation "𝐞" => Z.K.emb X.Φ
variable {c : List (ChartCandidate (n × X.Φ)) → Fn (n × X.Φ)} {A : List (ChartCandidate (n × X.Φ)) → AddSubgroup (Fn (n × X.Φ))} {a : k}

variable (X N) in
def van (a : k) (x : n → k) : Set (ChartCandidate (n × X.Φ)) :=
  {U | IsChart X N U ∧ ∀ l : n → k, (∀ i, IsIntegral ℤ ((l i - x i) / a)) → U.2 (𝐞 l) = 0}

theorem sub_mem_lat {l : n → k} : 𝐞 l - 𝐞 x ∈ lat X n a ↔ ∀ i, IsIntegral ℤ ((l i - x i) / a) := by rw [← map_sub]; exact mem_lat

theorem exists_wide (h : ∀ σ ∈ X.Φ, (p : ℝ) ^ N ≤ ‖X.ι (σ a)‖) (x : n → k) : ∃ T ⊆ van X N a x, Wide N x (lat X n a) T := by
  have hL := isLev_lat (n := n) h
  obtain ⟨T, h1, h2⟩ := exists_charts hL.1 x
  refine ⟨{U | ∃ c ∈ T, ix c.1 = U}, ?_, T.finite_toSet.image (ix ∘ Subtype.val), ?_, hL,
    fun z hz => (h1 z hz).elim fun c h => ⟨ix c.1, ⟨c, h.1, rfl⟩, (tub_ix_eq_tube hL.tors c.1).ge h.2⟩,
    fun z hz => (h2 z hz).elim fun c h => ⟨ix c.1, ⟨c, h.1, rfl⟩, h.2⟩⟩ <;> rintro _ ⟨c, -, rfl⟩
  · exact ⟨hL.chart c.2.1, fun l hl => by_contra fun ne => c.2.2 ((c.1.isAff.add_mem_iff (sub_mem_lat.2 hl)).1 (by rwa [add_sub_cancel]))⟩
  · exact hL.chart c.2.1

theorem wide_of_far (hS : S ∈ chartsAvoidingLatticeFilter X n N) : ∃ a ≠ 0, ∃ T ⊆ S, Wide N 0 (lat X n a) T := by
  obtain ⟨D, D0, le⟩ := chartsAvoidingLatticeFilter_basis.mem_iff.1 hS
  have h (σ) (_ : σ ∈ X.Φ) : (p : ℝ) ^ N ≤ ‖X.ι (σ (D * p ^ N)⁻¹)‖ := by
    simpa [CechLocalCohomology.norm_p] using le_mul_of_one_le_right (a := (p : ℝ) ^ N) (by positivity)
      ((one_le_inv₀ (by simpa)).2 (IsUltrametricDist.norm_natCast_le_one ℂ_[p] D))
  obtain ⟨T, v, hT⟩ := exists_wide h (0 : n → k)
  refine ⟨_, ne_of_le h, T, fun U m => le ⟨(v m).1, fun l hl => (v m).2 l fun i => ?_⟩, hT⟩
  convert (hl i).nsmul (p ^ N) using 1; rw [div_inv_eq_mul]; simp; ring

instance chartsAvoidingLatticeFilter_neBot [Nonempty n] : (chartsAvoidingLatticeFilter X n N).NeBot := forall_mem_nonempty_iff_neBot.1 fun S hS => by
  obtain ⟨a, a0, T, le, hT⟩ := wide_of_far hS
  refine (hT.gen (𝐞 fun _ => a * (p : k)⁻¹) fun h => ?_).imp fun U h => le h.1
  simpa [a0, CechLocalCohomology.norm_p, (Fact.out : p.Prime).one_lt.not_ge] using norm_int (X := X) (sub_mem_lat.1 h (Classical.arbitrary n)) (Classical.arbitrary _)

theorem Wide.cover (hT : Wide N x L T) {c : Chart X.ι L} (h : 𝐞 x ∈ c.tube) : Cover N (insert (ix c) T) := by
  refine ⟨hT.fin.insert _, Set.forall_mem_insert.2 ⟨hT.lev.chart ⟨_, h⟩, hT.ch⟩,
    fun z => Set.exists_mem_insert.2 ((em _).imp (fun e => ?_) (hT.tube z)), fun z => Set.exists_mem_insert.2 ((em _).imp (fun e => ?_) (hT.gen z))⟩
  · exact (tub_ix_eq_tube hT.lev.tors c).ge (CMTypeData.IsConn.congr X hT.lev.1 c e h).1
  · simpa [gn_ix_eq_gen] using (c.isAff.add_mem_iff e).2 (c.tube_subset_gen h)

theorem Cyc.nsmul (z : Cyc S r c) (q : ℕ) : Cyc S r (q • c) := fun s h => (cob_smul q).trans (by rw [z s h, smul_zero])

theorem Bd.rat {q : ℕ} (h : Bd S A r (q • c)) (q0 : q ≠ 0) : Bd S (fun s => rat (A s)) r c := by
  obtain ⟨b, m, e⟩ := h
  have := Nat.cast_ne_zero (R := ℂ).2 q0
  exact ⟨fun s => (q : ℂ)⁻¹ • b s, fun s => ⟨q, q0, by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ this]; exact m s⟩,
    fun s h => by rw [cob_smul, ← e s h, Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ this]⟩

theorem Exact.rat (h : Exact T A r) (fin : T.Finite) : Exact T (fun s => rat (A s)) r := fun _ m z =>
  let ⟨q, q0, hq⟩ := exists_mul (r := r) fin fun s _ => m s; (h.bd hq (z.nsmul q)).rat q0

theorem Mono.rat (h : Mono S A) : Mono S fun s => rat (A s) := fun _ _ a b _ ⟨q, q0, m⟩ => ⟨q, q0, h a b m⟩

theorem sec_orig (hw : ∀ U ∈ w, Orig X N U) (hU : Orig X N U) : sec X N y (U :: (w ++ s)) ≤ stalk X N y s := by
  induction w generalizing U with
  | nil => exact le_iSup₂_of_le U hU le_rfl
  | cons V w ih =>
    rw [List.forall_mem_cons] at hw
    simpa only [sec, List.cons_append, den_cons, List.map_cons, List.sum_cons, add_assoc, mul_assoc] using ih hw.2 (orig_mul hU hw.1)

theorem exists_clear {φ : (n → k) → ℂ} (hφ : Vanishes X φ) (a0 : a ≠ 0) :
    ∃ U, Orig X N U ∧ ∀ x, 𝐞 x ∈ lat X n a → 𝐞 x ∈ gn U → φ x = 0 := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨M, hM⟩ := ((tendsto_add_atTop_nat N).eventually (eventually_all.2 fun σ : k →+* ℂ =>
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hp.one_lt)).eventually_ge_atTop ‖X.ι (σ a)‖)).exists
  obtain ⟨b, hb, z⟩ := tower_basis.eventually_iff.1 (hφ (M + N))
  have hL : IsLev X N (lat X n (p ^ M * b)) := isLev_lat fun σ h => by simp [hb σ h, CechLocalCohomology.norm_p, pow_add, hp.ne_zero]
  obtain ⟨R, hR⟩ := exists_reps hL.1 (isLevel_lat a0)
  obtain ⟨c, h1, -, h2⟩ := X.exists_chart hL.1 {0} {v ∈ R | ¬ X.IsConn (lat X n (p ^ M * b)) (-v)} ∅ (by simp) (by simp)
  specialize h1 0 (by simp)
  refine ⟨ix c, ⟨hL.chart ⟨_, h1⟩, by simpa [normalisedValue, ix] using h1.2⟩, fun x hx g => z fun i => ?_⟩
  obtain ⟨v, v1, v2⟩ := hR x hx
  have cn : X.IsConn _ (-v) := by_contra fun ne => h2 v (Finset.mem_filter.2 ⟨v1, ne⟩) ((c.isAff.add_mem_iff v2).1 (by rwa [map_sub, add_sub_cancel]))
  replace cn := conn_add (x := v) hL.1 (by simpa only [CMTypeData.IsConn, smul_neg, map_neg, neg_mem_iff] using cn) v2
  rw [add_sub_cancel] at cn
  let I : Ideal (NumberField.RingOfIntegers k) :=
    { carrier := {u | IsIntegral ℤ ((u : k) * (x i / b))}
      zero_mem' := by simp [isIntegral_zero]
      add_mem' := fun a b => by simpa [add_mul] using IsIntegral.add a b
      smul_mem' := fun u _ h => by simpa [mul_assoc] using u.isIntegral_coe.mul h }
  suffices 1 ∈ I by simpa [I] using this
  refine ideal_eq_top fun w => ?_
  obtain ⟨σ, m, ind⟩ | hw := em (w ∈ X.conn)
  · obtain ⟨u, u1, u2, u3⟩ := exists_unit_den (X := X) (x := x i / b) fun σ h => by
      have := norm_int (X := X) (mem_lat.1 hx i) σ
      simp only [map_div₀, norm_div, hb σ h] at this ⊢
      exact div_le_one_of_le₀ (((div_le_one (by simpa)).1 this).trans (hM σ)) (by positivity)
    exact ⟨⟨u, u1⟩, fun h => ((ind _).1 h).ne (u3 σ m), u2⟩
  refine (cn w hw).imp fun u h => ⟨h.1, show IsIntegral ℤ _ from ?_⟩
  have := hp.ne_zero
  convert (mem_lat.1 h.2 i).nsmul (p ^ M) using 1
  rw [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]; push_cast; field_simp

variable (o : Fin d ≃ n × X.Φ)
include o

theorem Wide.exact (hT : Wide N x L T) (hw : Good X N w) (hr : r < d) : Exact T (fun s => sec X N y (w ++ s)) r :=
  fun _ hc z => hT.bd_of o hw hr.le (fun s _ => hc s) (hT.noPole o hw hr (fun s _ => hc s) z)

theorem Wide.extend (hT : Wide N x L T) (le : T ⊆ S) (ch : ∀ U ∈ S, IsChart X N U) (hw : Good X N w) (hr : r ≤ d) :
    (∀ s, IsListOfLengthIn S r s → c s ∈ sec X N y (w ++ s)) → Cyc S r c → Bd T (fun s => sec X N y (w ++ s)) r c → Bd S (fun s => sec X N y (w ++ s)) r c :=
  .extend' (fun s t h le => sec_mono (hw.append fun U m => ch U (h U m)).2 (by grind)) le fun i s h j lt => by
    simpa using hT.exact (y := y) o (hw.append (h.ch ch)) (lt.trans_le hr)

theorem Wide.setup (hT : Wide N x L T) (le : T ⊆ S) (ch : ∀ U ∈ S, IsChart X N U) {T'} (cv : Cover N T') (y0 : Dvd X 0 y) (y1 : ¬ Dvd X N y) :
    Setup {U | IsChart X N U} S T' (sec X N y) d (p ^ N) :=
  ⟨fun _ _ => sec_mono, ch, cv.ch, fun _ _ => cv.acyclic y0 y1, fun _ _ h => cv.exact (h.good fun _ => id), fun _ _ h _ lt c m z =>
    hT.extend o le ch (h.good fun _ => id) lt.le (fun s _ => m s) z (hT.exact o (h.good fun _ => id) lt c m (z.mono le))⟩

theorem Wide.global (hT : Wide N 0 L T) (le : T ⊆ S) (ch : ∀ U ∈ S, IsChart X N U) (y0 : Dvd X 0 y) (y1 : ¬ Dvd X N y) (hr : r ≤ d)
    (hc : ∀ s, IsListOfLengthIn S r s → c s ∈ sec X N y s) (z : Cyc S r c) (h : r = d → ∀ x, NoPole r T c (𝐞 x)) : Bd S (sec X N y) r (p ^ N • c) := by
  obtain ⟨c₀, h0, -⟩ := X.exists_chart hT.lev.1 {0} ∅ ∅ (by simp) (by simp)
  refine (hT.setup o le ch (hT.cover (h0 0 (by simp))) y0 y1).bd hr hc fun U hU => ?_
  have hw : Good X N [U] := .cons hU (by simp)
  have m (s) (h : IsListOfLengthIn S r s) : c s ∈ sec X N y ([U] ++ s) := sec_mono (hw.append (h.ch ch)).2 (by simp) (hc s h)
  exact hT.extend (w := [U]) o le ch hw hr m z (hT.bd o hw hr (fun s h => m s (h.mono le)) (z.mono le) fun e z hz _ =>
    all_lat (P := NoPole r T c) hT.lev.tors (fun x _ => h e x) z hz)

theorem noPole {z} (h : PoleAt o S c z 0) (le : T ⊆ S) : NoPole d T c z := by
  obtain ⟨t, e, -, m, -, h⟩ := pole_of h le
  refine ⟨e, m, fun s hs => ?_⟩
  obtain ⟨v, rfl⟩ := exists_ofFn hs.1
  simpa using h v (List.forall_mem_ofFn_iff.1 hs.2)

theorem Wide.bd_stalk (hT : Wide N 0 L T) (hw : ∀ U ∈ w, IsChart X N U) (hU : Orig X N U) (hr : r ≤ d)
    (hc : ∀ s, IsListOfLengthIn T r s → c s ∈ stalk X N y (w ++ s)) (z : Cyc T r c) (h : r = d → ∀ z ∈ L, z ∈ gn U → NoPole r T c z) :
    Bd T (fun s => stalk X N y (w ++ s)) r c := by
  choose! V V1 V2 V3 using fun s (h : IsListOfLengthIn T r s) => (mem_stalk (List.forall_mem_append.2 ⟨hw, h.ch hT.ch⟩)).1 (hc s h)
  obtain ⟨u, u1, u2⟩ : ∃ u : List (ChartCandidate (n × X.Φ)), (∀ U ∈ u, Orig X N U) ∧ ∀ s, IsListOfLengthIn T r s → V s ∈ u :=
    ⟨(finite_in hT.fin r).toFinset.toList.map V, List.forall_mem_map.2 fun s h => ⟨V1 s (by simpa using h), V2 s (by simpa using h)⟩,
      fun s h => List.mem_map_of_mem (by simpa)⟩
  have gd : Good X N (U :: (u ++ w)) := .cons hU.1 (List.forall_mem_append.2 ⟨fun U m => (u1 U m).1, hw⟩)
  exact (hT.bd o gd hr (fun s h => sec_mono (gd.append (h.ch hT.ch)).2 (by have := u2 s h; clear * - this; grind) (V3 s h)) z
    fun e z a b => h e z a (b U (by simp))).mono fun s _ => by simpa using sec_orig u1 hU

theorem Wide.exact_stalk (hT : Wide N 0 L T) (hw : ∀ U ∈ w, IsChart X N U) (hr : r < d) : Exact T (fun s => stalk X N y (w ++ s)) r :=
  fun _ m z => hT.bd_stalk o hw (exists_orig X n N).choose_spec hr.le (fun s _ => m s) z fun e => absurd e hr.ne

omit o in
theorem IsLev.fn (hL : IsLev X N L) {c : Chart X.ι L} (m : IsMeet s c) (h : c.IsFn G) : (G : Fn (n × X.Φ)) ∈ sec X N 0 s :=
  let ⟨l, θ, i, e⟩ := h
  AddSubgroup.subset_closure ⟨l, θ, m.H ▸ hL.theta i, m.θ ▸ Germ.coe_eq.2 ((ok_of_isChart (hL.chart m.ne)).ne.mono e)⟩

omit o in
theorem exists_gen (hL : IsLev X N L) {y'} (hy : Dvd X N (y' - y)) (c : Chart X.ι L) (x : n → k) {b : ℂ} (hb : ‖X.ι b‖ ≤ 1) :
    ∃ (c' : Chart X.ι L) (G : (n × X.Φ → ℂ) → ℂ), 𝐞 x ∈ c'.tube ∧ (c.tube.Nonempty → (G : Fn (n × X.Φ)) ∈ sec X N y [ix (c'.mul c)]) ∧
      (∀ z ∈ c'.gen, AnalyticAt ℂ G z) ∧ ∀ l, 𝐞 (l - x) ∈ L → G (𝐞 l) = b * chr y' l := by
  classical
  obtain ⟨t, ht⟩ := exists_tw hL.tors (c.pol.nsmul two_ne_zero) y'
  obtain ⟨c', e, u⟩ := X.exists_unit_two hL.tors c.pol {x, x + t}
  rw [← e] at ht
  specialize ht _ c'.int
  have u0 := u x (by simp)
  have u1 : ‖X.ι (shift c'.H (𝐞 t) c'.θ (𝐞 x) / c'.θ (𝐞 x))‖ = 1 := by
    rw [← normalizedValue_div (H := c'.H), map_div₀, norm_div, Model.norm_map_normalisedValue_shift c'.pol (hL.tors.ge ⟨t, rfl⟩) u0.1, u0.2, ← map_add,
      (u _ (by simp)).2, div_one]
  generalize shift c'.H (𝐞 t) c'.θ = θ at ht u1
  have u2 : ‖X.ι (chr y' x)‖ = 1 := (X.ι.toMonoidHom.isOfFinOrder ((Complex.isPrimitiveRoot_exp_rat _).isOfFinOrder (Rat.den_ne_zero _))).norm_eq_one
  have th : IsTheta X N y c'.H θ := ⟨ht.1, ((hL.tw ht).2.and (chr_congr hy)).mono fun _ h => h.2 ▸ h.1, ht.3⟩
  refine ⟨c', (b * chr y' x / (θ (𝐞 x) / c'.θ (𝐞 x))) • θ / c'.θ, u0, fun ne => AddSubgroup.subset_closure
    ⟨1, (b * chr y' x / (θ (𝐞 x) / c'.θ (𝐞 x))) • θ * c.θ, ?_, Germ.coe_eq.2 ((ok_of_isChart (hL.chart ne)).ne.mono fun z (h : c.θ z ≠ 0) => ?_)⟩,
    fun z h => (analyticAt_const.mul (ht.1 z)).div (c'.int.1.1 z) h, fun l hl => ?_⟩
  · rw [one_smul, List.map_singleton, List.sum_singleton]
    exact theta_mul (theta_smul th (by rwa [map_div₀, norm_div, u1, map_mul, norm_mul, u2, div_one, mul_one])) (hL.theta c.int)
  · simp [EisensteinKronecker.den, ix, Chart.mul]; field_simp
  rw [← add_sub_cancel x l, map_add, Pi.div_apply, Pi.smul_apply, smul_div_assoc, ht.div c'.int.1 hl, chr_add, smul_eq_mul]
  generalize θ (𝐞 x) / _ = v at u1
  have : v ≠ 0 := fun e => by simp [e] at u1
  field_simp

theorem exists_pole : ∃ C : ℕ, C ≠ 0 ∧ ∀ (y y' x : n → k) (a : k) (b : ℂ), Dvd X 0 y → ¬ Dvd X N y → Dvd X N (y' - y) →
    (∀ σ ∈ X.Φ, (p : ℝ) ^ N ≤ ‖X.ι (σ a)‖) → ‖X.ι b‖ ≤ ∏ i : n × X.Φ, ‖X.ι (i.2.1 a)‖ →
    ∃ c : List (ChartCandidate (n × X.Φ)) → Fn (n × X.Φ), (∀ s, c s ∈ sec X N y s) ∧ Cyc (van X N a x) d c ∧
      ∀ l, Pole (𝐞 l) o (van X N a x) c (C * b * {l : n → k | ∀ i, IsIntegral ℤ ((l i - x i) / a)}.indicator (chr y') l) := by
  obtain ⟨D, D0, hD⟩ := exists_local o
  obtain ⟨q, q0, hq⟩ := exists_nat (p := p) ‖X.ι D‖
  refine ⟨p ^ N * q, mul_ne_zero (NeZero.ne _) q0, fun y y' x a b y0 y1 hy ha hb => ?_⟩
  obtain _ | d := d
  · exact absurd (fun i => (o.symm i).elim0) y1
  have hL := isLev_lat (n := n) ha
  have P0 : ∏ i : n × X.Φ, i.2.1 a ≠ 0 := Finset.prod_ne_zero_iff.2 (by simp [ne_of_le ha])
  obtain ⟨c, t, cx, ht, tg, tt, jac⟩ := hD a (ne_of_le ha) x
  obtain ⟨c', G, cx', G1, G2, G3⟩ := exists_gen hL hy c x (b := q * D * (b / ∏ i : n × X.Φ, i.2.1 a))
    (by simpa using mul_le_one₀ hq (by positivity) (div_le_one_of_le₀ hb (by positivity)))
  have Wx : 𝐞 x ∈ (c'.mul c).tube := by simp [cx, cx']
  have Wg := (gn_ix_eq_gen _).trans (c'.gen_mul c)
  have Wt := (tub_ix_eq_tube hL.tors _).trans (c'.tube_mul c)
  have hW := hL.chart ⟨_, Wx⟩
  set W := ix (c'.mul c)
  have (U : ChartCandidate (n × X.Φ)) : ∃ τ : Fin (d + 1) → Fn (n × X.Φ), (∀ j, τ j ∈ sec X N 0 [U, W]) ∧ (U ∈ van X N a x → ∑ j, τ j * (t j : Fn (n × X.Φ)) = 1) := by
    obtain hU | hU := em' (U ∈ van X N a x)
    · exact ⟨0, by simp [hU]⟩
    obtain ⟨L, ⟨lv, u, m⟩, le⟩ := ((Good.cons (s := [W]) hU.1 (by simpa)).ev.and (ev_le hL.mem)).exists
    have ug : u.gen ⊆ c.gen := fun z h => (Wg.le (m.gen.le h W (by simp))).2
    have ut : u.tube ⊆ c.tube := fun z h => (Wt.le (m.tube.le h W (by simp))).2
    have no : ∀ z ∈ lat X n a, 𝐞 x + z ∉ u.gen := all_lat hL.tors fun v h g =>
      m.gen.le g U (by simp) (by simpa using hU.2 (x + v) (sub_mem_lat (X := X).1 (by simpa)))
    obtain ⟨τ, h1, h2⟩ := exists_bezout lv.tors u (t := t) (fun j => (X.isFn_iff lv.tors u).2
      ⟨((ht j).isReg.subset ug).mono lv.lat (all_lat lv.tors le), fun z h => (ht j).norm_le (ut h)⟩)
      (fun z h => not_forall.1 fun e => no _ (tg z (ug h) e) (by simpa)) fun z h => by
        obtain ⟨z, rfl⟩ := lv.tors.le h.1
        by_contra! e
        obtain ⟨v, v1, v2⟩ := conn_lift lv.1 hL.1 (tt z (ut h) e)
        rw [sub_sub, ← neg_sub] at v2
        exact no _ v1 (map_add 𝐞 x v ▸ u.tube_subset_gen (CMTypeData.IsConn.congr X lv.1 u (y := x + v) (by simpa only [CMTypeData.IsConn, smul_neg, map_neg, neg_mem_iff] using v2) h).1)
    exact ⟨fun j => τ j, fun j => lv.fn m (h1 j), fun _ => (map_sum (Germ.coeRingHom _) (fun j => τ j * t j) _).symm.trans
      (Germ.coe_eq.2 ((ok_of_isChart (lv.chart m.ne)).ne.mono fun z h => by simpa using h2 z h))⟩
  choose τ τ1 τ2 using this
  obtain ⟨T, le, hT⟩ := exists_wide ha x
  obtain ⟨f, f1, f2, e, e1, e2⟩ := (hT.setup o le (fun _ h => h.1) (hT.cover Wx) y0 y1).exists_cyc (c := fun s => (G : Fn (n × X.Φ)) * cf τ s)
    (.inl rfl) (Set.insert_subset_insert le) (fun s h => by
      have ch := (Good.cons hW (h.ch fun _ h => h.1)).2
      let R : Subring (Fn (n × X.Φ)) :=
        { sec X N 0 (W :: s) with
          one_mem' := AddSubgroup.subset_closure ⟨0, 1, by simpa using theta_one, by simp⟩
          mul_mem' := sec_mul ch }
      exact sec_mul ch (sec_mono ch (by simp) (G1 ⟨_, cx⟩)) (cauchyFantappie_mem (S := R) fun U m j => sec_mono ch (by simp [m]) (τ1 U j)))
    fun s h => by rw [cob_mul, coboundary_cauchyFantappie_eq_zero h.1 fun U m => τ2 U (h.2 U m), mul_zero]
  refine ⟨f, f1, f2, fun l => ?_⟩
  by_cases hl : 𝐞 l - 𝐞 x ∈ lat X n a
  · have g : 𝐞 l ∈ gn W := add_sub_cancel (𝐞 x) (𝐞 l) ▸ ((c'.mul c).isAff.add_mem_iff hl).2 (Chart.tube_subset_gen _ Wx)
    have me {y s F} : F ∈ sec X N y (s ++ [W]) → F ∈ mer s (𝐞 l) :=
      mem_meromorphic_of_mem_sections (List.forall_mem_append.2 ⟨fun _ => .inl, List.forall_mem_singleton.2 (.inr ⟨hW, g⟩)⟩)
    convert pole_symbol o (fun j => (ht j).isReg.analyticAt (c.isAff.isOpen.mem_nhds (Wg.le g).2)) (jac _ hl).1
      ((Fr.AnalyticAtSubalgebra (𝐞 l)).nsmul_mem (G2 _ (Wg.le g).1) (p ^ N)) (jac _ hl).2 (div_ne_zero D0 P0) (fun U j => me (s := [U]) (τ1 U j)) τ2 (c := f)
      (fun s => me (e1 s)) (fun s h => by rw [← e2 s h, Germ.coe_smul, smul_mul_assoc]; exact (add_sub_cancel _ _).symm) using 1
    rw [Set.indicator_of_mem (by exact sub_mem_lat.1 hl), Pi.smul_apply, G3 l (by rwa [map_sub]), nsmul_eq_mul]
    push_cast; field_simp
  obtain ⟨U, m, g⟩ := hT.gen _ hl
  rw [Set.indicator_of_notMem (by exact mt sub_mem_lat.2 hl), mul_zero]
  refine ⟨0, fun s => f (U :: s), fun _ _ => zero_mem _, fun s => mem_meromorphic_of_mem_sections (List.forall_mem_cons.2 ⟨.inr ⟨hT.ch U m, g⟩, fun _ => .inl⟩) (f1 _),
    fun h => absurd rfl h, fun V h => ?_⟩
  rw [← f2.cone (le m) _ ⟨List.length_ofFn, List.forall_mem_ofFn_iff.2 h⟩]; simp

end ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
