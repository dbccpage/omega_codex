import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Basic
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.ThetaTower
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.LocalParameters
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.Gaga
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.LocalToGlobal
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic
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

variable (X N) in
structure IsLev (L : Submodule ℤ (n × X.Φ → ℂ)) : Prop extends X.IsLevel L where
  mem : ∀ᶠ x in tower X n N, 𝐞 x ∈ L

theorem ne_of_le {a : k} (h : ∀ σ ∈ X.Φ, (p : ℝ) ^ N ≤ ‖X.ι (σ a)‖) : a ≠ 0 := fun e =>
  ne_of_norm (X := X) (N := N) (fun σ m => le_antisymm (by simp [e]) (h σ m)) e

theorem isLev_lat {a : k} (h : ∀ σ ∈ X.Φ, (p : ℝ) ^ N ≤ ‖X.ι (σ a)‖) : IsLev X N (lat X n a) := by
  refine ⟨isLevel_lat (ne_of_le h), ?_⟩
  simp only [mem_lat, eventually_all]
  refine fun i => (eventually_int (y := Pi.single i a⁻¹) fun b => ?_).mono (by simp [div_eq_inv_mul])
  by_cases e : b.1 = i <;> simp [Z.K.emb, e, inv_mul_le_one_of_le₀ (h _ b.2.2)]

variable (X n N) in
def smallLevelLattices : Filter (Submodule ℤ (n × X.Φ → ℂ)) := (tower X n N).smallSets.comap (fun L => {x | 𝐞 x ∈ L}) ⊓ 𝓟 {L | IsLev X N L}

instance : (smallLevelLattices X n N).NeBot := ((tower_basis.smallSets.comap _).inf_principal _).neBot_iff.2 fun {a} h =>
  ⟨lat X n a, fun _ => mem_lat.1, isLev_lat fun σ m => (h σ m).ge⟩

theorem ev_lev : ∀ᶠ L in smallLevelLattices X n N, IsLev X N L := mem_inf_of_right (mem_principal_self _)

theorem ev_le {P : (n → k) → Prop} (h : ∀ᶠ x in tower X n N, P x) : ∀ᶠ L in smallLevelLattices X n N, ∀ x, 𝐞 x ∈ L → P x :=
  ((eventually_smallSets_forall.2 h).comap _).filter_mono inf_le_left

theorem all_lat (hL : tors L = X.M n) {P : (n × X.Φ → ℂ) → Prop} (h : ∀ x, 𝐞 x ∈ L → P (𝐞 x)) : ∀ z ∈ L, P z := fun z hz => by
  obtain ⟨x, rfl⟩ := hL.le (mem_tors hz); exact h x hz

variable (X) in
structure IsThetaAtLevel (L : Submodule ℤ (n × X.Φ → ℂ)) (y : n → k) (H : Matrix (n × X.Φ) (n × X.Φ) ℂ) (θ : (n × X.Φ → ℂ) → ℂ) : Prop where
  analytic : ∀ z, AnalyticAt ℂ θ z
  period : ∀ a, 𝐞 a ∈ L → shift H (𝐞 a) θ = chr y a • θ
  le : ∀ x ∈ X.M n, ‖X.ι (normalisedValue H θ x)‖ ≤ 1

theorem ev_tw (h : IsTheta X N y H θ) : ∀ᶠ L in smallLevelLattices X n N, IsThetaAtLevel X L y H θ := (ev_le h.2).mono fun _ e => ⟨h.1, e, h.3⟩
theorem IsLev.tw (hL : IsLev X N L) (h : IsThetaAtLevel X L y H θ) : IsTheta X N y H θ := ⟨h.1, hL.mem.mono h.2, h.3⟩
theorem IsLev.theta (hL : IsLev X N L) (h : IsInt X.ι L H θ) : IsTheta X N 0 H θ :=
  hL.tw ⟨h.1.1, fun a ha => by rw [h.1.2 _ ha, chr_zero, one_smul], hL.tors ▸ h.2⟩

theorem IsThetaAtLevel.div (h : IsThetaAtLevel X L y H θ) (h' : θ' ∈ theta L H) (hx : 𝐞 x ∈ L) (z) : θ (z + 𝐞 x) / θ' (z + 𝐞 x) = chr y x * (θ z / θ' z) := by
  rw [← mul_div_assoc, ← smul_eq_mul, ← Pi.smul_apply, ← h.2 x hx, ← congrFun (h'.2 _ hx) z]
  exact (mul_div_mul_left _ _ (Complex.exp_ne_zero _)).symm

theorem exists_tw (hL : tors L = X.M n) (h : IsPol L H) (y : n → k) : ∃ t, ∀ θ, IsInt X.ι L H θ → IsThetaAtLevel X L y H (shift H (𝐞 t) θ) :=
  (exists_commutator_eq_char hL h y).imp fun t e θ i => ⟨Th.analytic_shift i.1.1, fun a ha => by rw [Th.shift_comm h.pos.1, e, i.1.2 _ ha], fun x hx =>
    (Model.norm_map_normalisedValue_shift h (hL.ge ⟨t, rfl⟩) (hL.ge hx)).trans_le (i.2 _ (add_mem_tors (hL.ge hx) (hL.ge ⟨t, rfl⟩)))⟩

def ix (c : Chart X.ι L) : ChartCandidate (n × X.Φ) := (c.H, c.θ)
def gn (U : ChartCandidate (n × X.Φ)) : Set (n × X.Φ → ℂ) := {z | U.2 z ≠ 0}
def chartTube (U : ChartCandidate (n × X.Φ)) : Set (n × X.Φ → ℂ) := {x | x ∈ X.M n ∧ ‖X.ι (normalisedValue U.1 U.2 x)‖ = 1}

theorem gn_ix_eq_gen (c : Chart X.ι L) : gn (ix c) = c.gen := rfl
theorem tub_ix_eq_tube (hL : tors L = X.M n) (c : Chart X.ι L) : chartTube (ix c) = c.tube := by rw [chartTube, ← hL]; rfl

theorem IsLev.chart (hL : IsLev X N L) {c : Chart X.ι L} (h : c.tube.Nonempty) : IsChart X N (ix c) :=
  ⟨hL.theta c.int, c.pol.pos, ⟨_, hL.mem, fun _ a _ b => c.pol.even _ a _ b⟩, hL.tors ▸ h⟩

theorem ev_chart (h : IsChart X N U) : ∀ᶠ L in smallLevelLattices X n N, ∃ c : Chart X.ι L, ix c = U ∧ c.tube.Nonempty := by
  obtain ⟨A, hA, e⟩ := h.even
  filter_upwards [ev_lev, ev_tw h.1, ev_le (P := (· ∈ A)) hA] with L hL t le
  refine ⟨⟨U.1, U.2, ⟨hL.lat, h.pos, all_lat hL.tors fun a ha => all_lat hL.tors fun b hb => e a (le a ha) b (le b hb)⟩,
    ⟨t.1, all_lat hL.tors fun a ha => by rw [t.2 a ha, chr_zero, one_smul]⟩, hL.tors ▸ t.3⟩, rfl, ?_⟩
  rw [← tub_ix_eq_tube hL.tors]; exact h.unit

variable (X N) in
def Good (s : List (ChartCandidate (n × X.Φ))) : Prop := s ≠ [] ∧ ∀ U ∈ s, IsChart X N U

theorem Good.append (h : Good X N w) (hs : ∀ U ∈ s, IsChart X N U) : Good X N (w ++ s) := ⟨by simp [h.1], List.forall_mem_append.2 ⟨h.2, hs⟩⟩
theorem Good.cons (h : IsChart X N U) (hs : ∀ U ∈ s, IsChart X N U) : Good X N (U :: s) := ⟨by simp, List.forall_mem_cons.2 ⟨h, hs⟩⟩
theorem IsListOfLengthIn.ch (h : IsListOfLengthIn S r s) (ch : ∀ U ∈ S, IsChart X N U) : ∀ U ∈ s, IsChart X N U := fun U m => ch U (h.2 U m)
theorem IsListOfLengthIn.good (h : IsListOfLengthIn S (r + 1) s) (ch : ∀ U ∈ S, IsChart X N U) : Good X N s := ⟨List.ne_nil_of_length_eq_add_one h.1, h.ch ch⟩

structure IsMeet (s : List (ChartCandidate (n × X.Φ))) (c : Chart X.ι L) : Prop where
  H : c.H = (s.map Prod.fst).sum
  θ : c.θ = den s
  gen : c.gen = meet gn s
  tube : c.tube = meet chartTube s
  ne : c.tube.Nonempty

theorem Good.ev (h : Good X N s) : ∀ᶠ L in smallLevelLattices X n N, IsLev X N L ∧ ∃ c : Chart X.ι L, IsMeet s c := by
  induction s with
  | nil => exact absurd rfl h.1
  | cons U s ih =>
    obtain ⟨hU, hs⟩ := List.forall_mem_cons.1 h.2
    obtain rfl | ne := eq_or_ne s []
    · filter_upwards [ev_lev, ev_chart hU]
      rintro L hL ⟨c, rfl, e⟩
      exact ⟨hL, c, by simp [ix], by simp [ix, EisensteinKronecker.den], by simp [gn_ix_eq_gen], by simp [tub_ix_eq_tube hL.tors], e⟩
    filter_upwards [ih ⟨ne, hs⟩, ev_chart hU]
    rintro L ⟨hL, c', m⟩ ⟨c, rfl, e⟩
    exact ⟨hL, c.mul c', congrArg (c.H + ·) m.H, congrArg (c.θ * ·) m.θ, by simp [gn_ix_eq_gen, m.gen], by simp [tub_ix_eq_tube hL.tors, m.tube],
      by simpa using X.tube_inter hL.tors hL.tors c c' e m.ne⟩

theorem mem_meet_iff_den_ne_zero {z} : z ∈ meet gn s ↔ EisensteinKronecker.den s z ≠ 0 := by
  induction s with
  | nil => simp [EisensteinKronecker.den]
  | cons U s ih => rw [meet_cons, Set.mem_inter_iff, ih]; exact mul_ne_zero_iff.symm

theorem eventually_residual_mem_meet (hs : ∀ U ∈ s, IsChart X N U) : ∀ᶠ z in residual _, z ∈ meet gn s := (ok_den_of_forall fun U h => ok_of_isChart (hs U h)).ne.mono fun _ => mem_meet_iff_den_ne_zero.2
theorem den_append : EisensteinKronecker.den (s ++ t) = EisensteinKronecker.den s * EisensteinKronecker.den t := by simp [EisensteinKronecker.den]

theorem frac_mem {m : ℕ} (h : IsTheta X N y (m • (s.map Prod.fst).sum) θ) : (↑(θ / EisensteinKronecker.den s ^ m) : Fn (n × X.Φ)) ∈ sec X N y s :=
  AddSubgroup.subset_closure ⟨m, θ, h, rfl⟩

theorem sec_mul (hs : ∀ U ∈ s, IsChart X N U) (h : F ∈ sec X N y s) (h' : F' ∈ sec X N 0 s) : F * F' ∈ sec X N y s := by
  obtain ⟨m, θ, a, rfl⟩ := (mem_sec hs).1 h; obtain ⟨l, θ', b, rfl⟩ := (mem_sec hs).1 h'
  rw [← Germ.coe_mul, div_mul_div_comm, ← pow_add]
  exact frac_mem (by rw [add_smul]; exact theta_mul a b)

theorem sec_smul (hs : ∀ U ∈ s, IsChart X N U) (h : F ∈ sec X N y s) {a : ℂ} (ha : ‖X.ι a‖ ≤ 1) : a • F ∈ sec X N y s := by
  obtain ⟨m, θ, a, rfl⟩ := (mem_sec hs).1 h
  rw [← Germ.coe_smul, ← smul_div_assoc]; exact frac_mem (theta_smul a ha)

theorem mem_meromorphic_of_mem_sections {z} (hs : ∀ U ∈ s, U ∈ t ∨ IsChart X N U ∧ z ∈ gn U) (h : F ∈ sec X N y s) : F ∈ mer t z := by
  refine (AddSubgroup.closure_le (mer t z).toAddSubgroup).2 ?_ h
  rintro _ ⟨m, θ, hθ, rfl⟩
  rw [div_eq_mul_inv, ← inv_pow, Germ.coe_mul, Germ.coe_pow]
  refine (mer t z).mul_mem (mem_mer_of_isMeromorphicWithPolesAlong (isMeromorphicWithPolesAlong_coe (hθ.1 z))) (pow_mem ?_ _)
  refine List.prod_induction (fun f : (n × X.Φ → ℂ) → ℂ => (↑f⁻¹ : Fn (n × X.Φ)) ∈ mer t z) (fun a b => by rw [mul_inv, Germ.coe_mul]; exact mul_mem)
    (by simp) (List.forall_mem_map.2 fun U m => ?_)
  exact Subring.subset_closure ⟨_, (hs U m).symm.imp (fun h => (h.1.analytic z).inv h.2) fun h => ⟨U, h, rfl⟩, rfl⟩

variable (X N y s) in
def rep : AddSubgroup ((n × X.Φ → ℂ) → ℂ) where
  carrier := {G | (∀ z ∈ meet gn s, ContinuousAt G z) ∧ (G : Fn (n × X.Φ)) ∈ sec X N y s}
  zero_mem' := ⟨fun _ _ => continuousAt_const, (sec X N y s).zero_mem⟩
  add_mem' a b := ⟨fun z h => (a.1 z h).add (b.1 z h), (sec X N y s).add_mem a.2 b.2⟩
  neg_mem' a := ⟨fun z h => (a.1 z h).neg, (sec X N y s).neg_mem a.2⟩

theorem rep_mono (hs : ∀ U ∈ s, IsChart X N U) (le : t ⊆ s) : rep X N y t ≤ rep X N y s :=
  fun _ h => ⟨fun z m => h.1 z (meet_anti le m), sec_mono hs le h.2⟩

theorem frac_rep (hs : ∀ U ∈ s, IsChart X N U) {m : ℕ} (h : IsTheta X N y (m • (s.map Prod.fst).sum) θ) : θ / EisensteinKronecker.den s ^ m ∈ rep X N y s :=
  ⟨fun z hz => ((h.1 z).div (((theta_den hs).1 z).pow m) (pow_ne_zero m (mem_meet_iff_den_ne_zero.1 hz))).continuousAt, frac_mem h⟩

theorem exists_rep (hs : ∀ U ∈ s, IsChart X N U) (h : F ∈ sec X N y s) : ∃ G ∈ rep X N y s, (G : Fn (n × X.Φ)) = F :=
  let ⟨_, _, a, e⟩ := (mem_sec hs).1 h; ⟨_, frac_rep hs a, e.symm⟩

theorem eq_of_coe {z} (h : ContinuousAt G z) (h' : ContinuousAt θ z) (e : (G : Fn (n × X.Φ)) = θ) : G z = θ z :=
  eq_of_ae h h' ((Germ.coe_eq.1 e).filter_mono inf_le_right)

theorem chr_add (y x z : n → k) : chr y (x + z) = chr y x * chr y z := by simp [chr, ← Complex.exp_add, mul_add]
theorem chr_comm (y x : n → k) : chr y x = chr x y := by rw [chr, dotProduct_comm, chr]
theorem chr_nsmul (m : ℕ) : chr (m • y) x = chr y x ^ m := by
  induction m with
  | zero => simp [chr]
  | succ m ih => rw [succ_nsmul, pow_succ, ← ih, chr_comm, chr_add, chr_comm, chr_comm x]

theorem chr_int (h : IsIntegral ℤ (y ⬝ᵥ x)) : chr y x = 1 := by
  obtain ⟨m, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) h)
  exact Complex.exp_eq_one_iff.2 ⟨m, by rw [← e]; simp [mul_comm]⟩

variable (y) in
def IsChr (χ : AddChar L ℂ) : Prop := ∀ x h, χ ⟨𝐞 x, h⟩ = chr y x

theorem exists_chr (hL : tors L = X.M n) (y : n → k) : ∃ χ : AddChar L ℂ, IsChr y χ := by
  choose f hf using fun z : L => hL.le (mem_tors z.2)
  exact ⟨AddChar.compAddMonoidHom ⟨chr y, by simp [chr], chr_add y⟩ (.mk' f fun _ _ => X.emb_injective (by simp [hf])),
    fun x h => congrArg (chr y) (X.emb_injective (hf _))⟩

theorem ev_bundle (hs : Good X N s) (h : G ∈ rep X N y s) :
    ∀ᶠ L : Submodule ℤ _ in smallLevelLattices X n N, ∀ χ : AddChar L ℂ, IsChr y χ → G ∈ bundle χ (meet gn s) ∩ X.small 1 (meet chartTube s) := by
  obtain ⟨m, θ, hθ, e⟩ := (mem_sec hs.2).1 h.2
  replace e (z) (hz : z ∈ meet gn s) : G z = θ z / (EisensteinKronecker.den s ^ m) z := eq_of_coe (h.1 z hz) ((frac_rep hs.2 hθ).1 z hz) e
  filter_upwards [hs.ev, ev_tw hθ] with L ⟨hL, c, hc⟩ tw χ hχ
  simp only [← hc.H, ← hc.θ, ← hc.gen, ← hc.tube] at tw e ⊢
  obtain ⟨q, q0, hq⟩ := (X.isLevel_std (n := n)).tors.ge ⟨y, rfl⟩
  rw [← map_nsmul, mem_std] at hq
  have hl := hL.lat.inf (hL.tors.trans (isLevel_lat (Nat.cast_ne_zero.2 q0)).tors.symm)
  refine ⟨⟨⟨_, inf_le_left, (Variety.isReg_iff (c.pol.mono hl inf_le_left) (theta_anti inf_le_left c.int.1)).2
    ⟨m, θ, ⟨tw.1, fun a ha => ?_⟩, e⟩⟩, fun ⟨a, ha⟩ z hz => ?_⟩, fun z hz => ?_⟩
  · obtain ⟨x, rfl⟩ := hL.tors.le (mem_tors ha.1)
    rw [tw.2 x ha.1, chr_int (IsIntegral.sum _ fun i _ => ?_), one_smul]
    convert (hq i).mul (mem_lat.1 ha.2 i) using 1; simp; field_simp
  · obtain ⟨x, rfl⟩ := hL.tors.le (mem_tors ha)
    rw [hχ, e z hz, e _ ((c.isAff.add_mem_iff ha).2 hz), tw.div (c.int.pow m).1 ha]
  · rw [e z (c.tube_subset_gen hz), ← normalizedValue_div (H := m • c.H), normalisedValue_pow]
    simpa [hz.2] using tw.3 z (hL.tors.le hz.1)

theorem Good.reg (hs : Good X N s) (hL : IsLev X N L) {χ : AddChar L ℂ} (h : G ∈ bundle χ (meet gn s)) :
    ∃ L', tors L' = X.M n ∧ ∃ c : Chart X.ι L', IsMeet s c ∧ IsReg L' c.gen G := by
  obtain ⟨L₁, h1, c, hc⟩ := hs.ev.exists
  obtain ⟨L', le, r⟩ := h.1
  have e := (tors_eq hL.lat r.choose_spec.1.lat le).trans hL.tors
  have hl := h1.lat.inf (h1.tors.trans e.symm)
  have e' : tors (L₁ ⊓ L') = X.M n := by rw [tors_inf, e, h1.tors, Set.inter_self]
  have t := c.tube_down hl inf_le_left (e'.trans h1.tors.symm)
  exact ⟨_, e', c.down hl inf_le_left, ⟨hc.H, hc.θ, hc.gen, t.trans hc.tube, t ▸ hc.ne⟩, (r.mono hl inf_le_right).subset hc.gen.le⟩

theorem rep_of (hs : Good X N s) (hL : IsLev X N L) {χ : AddChar L ℂ} (hχ : IsChr y χ)
    (h : G ∈ bundle χ (meet gn s) ∩ X.small 1 (meet chartTube s)) : G ∈ rep X N y s := by
  obtain ⟨L', t, c, hc, r⟩ := hs.reg hL h.1
  obtain ⟨m, θ, i, e⟩ := (X.isFn_iff t c).2 ⟨r, fun x hx => by simpa using h.2 x (hc.tube.le hx)⟩
  simp only [hc.H, hc.θ, hc.gen] at i e
  refine ⟨fun z hz => (r.analyticAt (c.isAff.isOpen.mem_nhds (hc.gen.ge hz))).continuousAt,
    (mem_sec hs.2).2 ⟨m, θ, ⟨i.1.1, ?_, t ▸ i.2⟩, Germ.coe_eq.2 ((eventually_residual_mem_meet hs.2).mono e)⟩⟩
  filter_upwards [hL.mem, (theta_den hs.2).2, (theta_pow (theta_den hs.2) m).2] with a ha p1 p2
  rw [chr_zero, one_smul] at p1 p2
  refine funext fun z => eq_of_coe (Th.analytic_shift i.1.1 z).continuousAt ((i.1.1 z).continuousAt.const_smul _)
    (Germ.coe_eq.2 ((eventually_residual_mem_meet hs.2).mono fun z hz => ?_))
  replace e (z) (hz : z ∈ meet gn s) : θ z = G z * (EisensteinKronecker.den s ^ m) z := ((eq_div_iff (pow_ne_zero m (mem_meet_iff_den_ne_zero.1 hz))).1 (e z hz)).symm
  rw [shift_apply, Pi.smul_apply, e z hz, e _ (mem_meet_iff_den_ne_zero.2 fun e => mem_meet_iff_den_ne_zero.1 hz (p1 ▸ Th.shift_eq_zero.2 e)), h.1.2 ⟨_, ha⟩ z hz, hχ,
    ← congrFun p2 z, shift_apply, smul_eq_mul]; ring

theorem Good.bundle (hs : Good X N s) (h : G ∈ rep X N y s) :
    ∃ L, IsLev X N L ∧ ∃ χ : AddChar L ℂ, IsChr y χ ∧ G ∈ bundle χ (meet gn s) ∩ X.small 1 (meet chartTube s) :=
  let ⟨L, hL, h⟩ := (ev_lev.and (ev_bundle hs h)).exists; ⟨L, hL, (exists_chr hL.tors y).imp fun χ e => ⟨e, h χ e⟩⟩

theorem small_iff (hs : Good X N s) (h : G ∈ rep X N y s) {a : ℂ} : G ∈ X.small a (meet chartTube s) ↔ ∃ F ∈ sec X N y s, (G : Fn (n × X.Φ)) = a • F := by
  obtain ⟨L, hL, χ, hχ, b, -⟩ := hs.bundle h
  obtain ⟨L', t, c, hc, r⟩ := hs.reg hL b
  refine ⟨fun sm => ?_, fun ⟨F, hF, e⟩ z hz => ?_⟩
  · obtain rfl | a0 := eq_or_ne a 0
    · exact ⟨0, zero_mem _, Germ.coe_eq.2 ((eventually_residual_mem_meet hs.2).mono fun z hz =>
        (eq_zero_of_tube t c hc.ne r (fun x hx => by simpa using sm x (hc.tube.le hx)) (hc.gen.ge hz)).trans (by simp))⟩
    refine ⟨_, (rep_of (G := a⁻¹ • G) hs hL hχ ⟨⟨b.1.imp fun _ h => ⟨h.1, h.2.smul _⟩, fun l z hz => ?_⟩, fun z hz => ?_⟩).2, by simp [a0]⟩
    · simp [b.2 l z hz, mul_left_comm]
    · simpa using inv_mul_le_one_of_le₀ (sm z hz) (norm_nonneg _)
  obtain ⟨F, h', rfl⟩ := exists_rep hs.2 hF
  obtain ⟨_, -, _, -, -, sm⟩ := hs.bundle h'
  have g := hc.gen.le (c.tube_subset_gen (hc.tube.ge hz))
  rw [eq_of_coe (θ := a • F) (h.1 z g) ((h'.1 z g).const_smul a) e]
  simpa using mul_le_mul_of_nonneg_left (sm z hz) (norm_nonneg (X.ι a))

theorem norm_int {a : k} (h : IsIntegral ℤ a) (σ : k →+* ℂ) : ‖X.ι (σ a)‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation.comap (X.ι.comp σ))).isIntegral_iff_v_le_one.1 h.tower_top

theorem chr_ne (hy : ¬ Dvd X N y) : ∃ᶠ x in tower X n N, chr y x ≠ 1 := fun h => hy fun ⟨i, σ⟩ => by
  classical
  obtain ⟨a, ha, h⟩ := tower_basis.eventually_iff.1 h
  have := isIntegral_discr_mul_of_mem_traceDual (A := ℤ) (K := ℚ) (1 : Submodule (NumberField.RingOfIntegers k) k)
    (b := NumberField.integralBasis k) (fun i => by rw [NumberField.integralBasis_apply]; exact NumberField.RingOfIntegers.isIntegral_coe _)
    (a := 1) (x := y i * a) (Submodule.one_le.1 le_rfl) (Submodule.mem_traceDual.2 fun b hb => by
      obtain ⟨b, rfl⟩ := Submodule.mem_one.1 hb
      obtain ⟨m, e⟩ := Complex.exp_eq_one_iff.1 (not_not.1 (@h (Pi.single i (a * b)) fun j => by
        by_cases e : j = i <;> simp [e, ne_of_norm ha, isIntegral_zero, b.isIntegral_coe]))
      rw [mul_comm, mul_left_inj' Complex.two_pi_I_ne_zero, dotProduct_single, ← mul_assoc] at e
      exact ⟨m, Rat.cast_injective (α := ℂ) (by simpa using e.symm)⟩)
  have u : ‖(NumberField.discr k : ℂ_[p])‖ = 1 := by
    rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact (Padic.norm_int_le_one _).eq_of_not_lt (mt Padic.norm_intCast_lt_one_iff.1 X.unr)
  have e : Algebra.discr ℚ (NumberField.integralBasis k) = NumberField.discr k := by convert (NumberField.coe_discr k).symm
  simpa [e, Rat.smul_def, u, ha _ σ.2, Z.K.emb] using norm_int (X := X) this σ

theorem sec_nil (hy : ¬ Dvd X N y) (h : F ∈ sec X N y []) : F = 0 := by
  obtain ⟨m, θ, hθ, rfl⟩ := (mem_sec (by simp)).1 h
  obtain ⟨L, hL, t⟩ := (ev_lev.and (ev_tw hθ)).exists
  have per (z x) (h : 𝐞 x ∈ L) : θ (z + 𝐞 x) = chr y x * θ z := by simpa [shift_apply] using congrFun (t.2 x h) z
  have df : Differentiable ℂ θ := fun z => (t.1 z).differentiableAt
  obtain ⟨z, hz⟩ := Th.exists_max hL.lat df.continuous.norm fun z => all_lat hL.tors fun x h => by simp [per z x h, chr, Complex.norm_exp]
  obtain ⟨x, ne, hx⟩ := ((chr_ne hy).and_eventually hL.mem).exists
  refine Germ.coe_eq.2 (.of_forall fun w => div_eq_zero_iff.2 (.inl (eq_zero_of_mul_eq_self_left ne ?_)))
  exact (per w x hx).symm.trans (df.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨_, Set.forall_mem_range.2 hz⟩) _ _)

end ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
