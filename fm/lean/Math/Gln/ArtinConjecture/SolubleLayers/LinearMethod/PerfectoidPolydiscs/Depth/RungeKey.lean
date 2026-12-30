import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Sheets
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassCalculus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CompactSupportCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.SoftComplexes.MayerVietoris
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra ℂ_[p] R] {Z U C : Set (Pt p R)} {m k : ℤ}

namespace DepthOfSections
open AlexanderSpanierDeRhamCochain
variable {φ ψ : AlexanderSpanierDeRhamCochain p R} {x : Pt p R} {r B ε : ℝ} {F : CylinderFunction ℂ_[p] R}

theorem loc_ev {G} {G' : ℝ → AddSubgroup (Form ℂ_[p] R)} {l} (d : φ ∈ deRhamComplex.deg k) (h : φ ∈ AlexanderSpanierCochain₃.loc x G) (H : ∀ ω ∈ G, ∀ᶠ i in l, ω ∈ G' i) :
    ∀ᶠ i in l, φ ∈ AlexanderSpanierCochain₃.loc x (G' i) := by
  obtain ⟨s, fin, m⟩ := d.1; obtain ⟨U, hU, h⟩ := h
  exact ((fin.inter_of_left G).eventually_all.2 fun ω m => H ω m.2).mono fun i H => ⟨U, hU, fun y hy l hl => H _ ⟨m _ _, h y hy l hl⟩⟩

theorem val_mem {G} (h : φ ∈ AlexanderSpanierCochain₃.loc x G) : φ.val x [] ∈ G := let ⟨_, m, h⟩ := h; h x (mem_of_mem_nhds m) [] nofun

theorem unif {l} [NeBot l] (pos : ∀ᶠ r : ℝ in l, 0 < r ∧ ∀ᶠ s in l, r ≤ s) (hC : IsCompact C) (d : φ ∈ deRhamComplex.deg k)
    (h : ∀ x ∈ C, ∀ᶠ r in l, φ ∈ (small r).null x) : ∀ᶠ r in l, 0 < r ∧ (small r).NullOn C φ := by
  refine (pos.mono fun _ h => h.1).and (hC.induction_on (p := fun C => ∀ᶠ r in l, (small r).NullOn C φ) (.of_forall fun _ _ => False.elim)
    (fun _ _ s h => h.mono fun _ h x m => h x (s m)) (fun _ _ a b => (a.and b).mono fun _ h x m => m.elim (h.1 x) (h.2 x)) fun x m => ?_)
  obtain ⟨r, ⟨r0, le⟩, h⟩ := (pos.and (h x m)).exists
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (((isSoft_small r0.le).isOpen_null k φ d).mem_nhds h), le.mono fun s l y m => small_mono m r0.le l⟩

theorem bounded (hC : IsCompact C) (d : φ ∈ deRhamComplex.deg k) (h : ∀ x ∈ C, φ ∈ deRhamComplex.reg x) : ∃ r > 0, (small r).NullOn C φ :=
  (unif ((eventually_gt_atTop 0).and (.of_forall eventually_ge_atTop)) hC d fun x m => loc_ev d (h x m) fun ω a => by
    obtain ⟨s, t⟩ := Pt.IsAnalyticNear.exists_tendsto (x := x) (F := Form.body ω) (by rw [Form.body_eq_coeff]; exact a _)
    exact (eventually_gt_atTop (s + 1)).mono fun _ l => ⟨a, Calc.small_of_le (t.eventually_le_const (lt_add_one s)) fun _ => l⟩).exists

theorem slack (hC : IsCompact C) (d : φ ∈ deRhamComplex.deg k) (r0 : 0 < r) (h : (small r).NullOn C φ) : ∃ s < r, 0 < s ∧ (small s).NullOn C φ :=
  (eventually_mem_nhdsWithin.and <| unif (l := 𝓝[<] r) (by
      filter_upwards [Ioo_mem_nhdsLT r0] with s h using ⟨h.1, nhdsWithin_le_nhds (eventually_ge_nhds h.2)⟩) hC d fun x m => loc_ev d (h x m) fun ω a => by
    obtain ⟨s, -, l, e⟩ := Calc.le_of_small r0.le a.2
    filter_upwards [Ioo_mem_nhdsLT ((lt_or_ge 0 s).elim l (·.trans_lt r0))] with t h using ⟨a.1, Calc.small_of_le e fun _ => h.1⟩).exists

theorem exists_cut (hZ : IsSpace Z) (hU : OpenIn U Z) (hC : IsCompact C) (sub : C ⊆ U) : ∃ O ∈ 𝓝ˢ C, IsClosed O ∧ IsCompact (Z ∩ O) ∧ Z ∩ O ⊆ U := by
  obtain ⟨V, o, rfl⟩ := hU
  refine hC.induction_on ⟨∅, by simp⟩ (fun _ _ s => .imp fun _ => .imp_left (nhdsSet_mono s ·)) ?_ fun x m => ?_
  · rintro _ _ ⟨A, a⟩ ⟨B, b⟩
    exact ⟨_, union_mem_nhdsSet a.1 b.1, a.2.1.union b.2.1, Set.inter_union_distrib_left Z A B ▸ ⟨a.2.2.1.union b.2.2.1, Set.union_subset a.2.2.2 b.2.2.2⟩⟩
  obtain ⟨D, s, hD, n⟩ := hZ x (sub m).1
  obtain ⟨O, n, c, h⟩ := exists_mem_nhds_isClosed_subset (inter_mem (mem_inf_principal.1 n) (o.mem_nhds (sub m).2))
  refine ⟨interior O, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 n), O, subset_interior_iff_mem_nhdsSet.1 subset_rfl, c, ?_, fun _ m => ⟨m.1, (h m.2).2⟩⟩
  convert hD.inter_right c using 1; exact Set.ext fun _ => and_congr_left fun m => ⟨(h m).1, (s ·)⟩

theorem D_fn (h : fn F ∈ bdd x B) (g : φ ∈ deRhamComplex.reg x) (r0 : 0 ≤ r) : D (fn F * φ) - fn F * D φ ∈ (small r).null x := by
  rw [D_mul (deg_fn F), zpow_zero, one_smul, add_sub_cancel_right]
  exact small_mono (reg_mul_small g (small_D_fn (Calc.fn_mem_analyticForms_iff.1 (val_mem (reg_of_bdd h))))).2 le_rfl r0

theorem deg_fn_mul (d : φ ∈ deRhamComplex.deg k) : fn F * φ ∈ deRhamComplex.deg k := zero_add k ▸ deg_mul (deg_fn F) d

section
variable (h : ∀ x ∈ Z, fn F ∈ bdd x B) (b0 : 0 < B) (r0 : 0 ≤ r)
include h b0 r0

theorem chain_fn (c : (small r).Chain Z k φ) : (small (B * r)).Chain Z k (fn F * φ) :=
  let ⟨C, s, hC, n⟩ := c.supp
  ⟨deg_fn_mul c.deg, fun x m => reg_mul (reg_of_bdd (h x m)) (c.reg x m), C, s, hC, fun x m => (bdd_mul_small (h x m.1) (n x m) b0 r0).1⟩

theorem prim_fn (c : (small r).Chain Z k ψ) (e : (small r).NullOn Z (φ - D ψ)) : (small (B * r)).NullOn Z (fn F * φ - D (fn F * ψ)) := fun x m => by
  have := sub_mem (bdd_mul_small (h x m) (e x m) b0 r0).1 (D_fn (h x m) (c.reg x m) (by positivity))
  rwa [mul_sub, sub_sub_sub_cancel_right] at this

theorem exact_fn (e : (small r).Exact Z k φ) : (small (B * r)).Exact Z k (fn F * φ) :=
  let ⟨d, _, c, e⟩ := e; ⟨deg_fn_mul d, _, chain_fn h b0 r0 c, prim_fn h b0 r0 c e⟩

theorem closed_fn (c : (small r).Closed Z k φ) : (small (B * r)).Closed Z k (fn F * φ) := ⟨chain_fn h b0 r0 c.toChain, fun x m => by
  have := add_mem (D_fn (h x m) (c.reg x m) (mul_nonneg b0.le r0)) (bdd_mul_small (ψ := D φ) (h x m) (c.closed x m) b0 r0).1
  rwa [sub_add_cancel] at this⟩
end

section
variable (r0 : 0 ≤ r) (l : r ≤ B)
include r0 l
theorem chain_mono (c : (small r).Chain Z k φ) : (small B).Chain Z k φ :=
  let ⟨C, s, hC, n⟩ := c.supp; ⟨c.deg, c.reg, C, s, hC, fun x m => small_mono (n x m) r0 l⟩
theorem closed_mono (c : (small r).Closed Z k φ) : (small B).Closed Z k φ := ⟨chain_mono r0 l c.toChain, fun x m => small_mono (c.closed x m) r0 l⟩
theorem exact_mono (e : (small r).Exact Z k φ) : (small B).Exact Z k φ := let ⟨d, _, c, e⟩ := e; ⟨d, _, chain_mono r0 l c, fun x m => small_mono (e x m) r0 l⟩
end

theorem exact_unit (e : (small r).Exact Z k (fn F * φ)) (d : φ ∈ deRhamComplex.deg k) (h : ∀ x ∈ Z, ∀ᶠ u in x.near, F u = 1) : (small r).Exact Z k φ :=
  SoftComplexes.exact_congr e d fun x m => small_of_null (by
    rw [← sub_one_mul, ← map_one fn, ← map_sub]; exact null_mul (null_fn ((h x m).mono fun _ => sub_eq_zero.2)) _)

variable (p) in
def fr (ε : ℝ) (a b : R) : CylinderFunction ℂ_[p] R := .X a * .inv ε b

theorem bdd_fr (a) {b} (ε0 : 0 < ε) (h : ε < x b) : fn (fr p ε a b) ∈ bdd x (x a / x b) := by
  rw [fr, map_mul]; exact bdd_mul (bdd_var a) (bdd_inv ε0 h) (x.nonneg _) (inv_nonneg.2 (x.nonneg _))

theorem ev_fr {b} (ε0 : 0 < ε) (h : ε < x b) : ∀ᶠ u in x.near, u b ≠ 0 ∧ ∀ a, fr p ε a b u = u a / u b :=
  ((x.tendsto_coord b).eventually_const_lt h).mono fun u l => ⟨norm_pos_iff.1 (ε0.trans l), fun a => by rw [fr, CylinderFunction.mul_apply, CylinderFunction.inv_apply, if_pos ⟨ε0, l⟩]; rfl⟩

theorem exists_room (hZ : IsSpace Z) (hU : OpenIn U Z) (r0 : 0 < r) (c : (small r).Closed U k φ) : ∃ C ⊆ U, IsCompact C ∧ ∃ s < r, 0 < s ∧
    ∃ ω, (small r).NullOn U (φ - ω) ∧ (small s).Closed C k ω ∧ deRhamComplex.NullOn (Z \ C) ω := by
  have S := isSoft_small (p := p) (R := R) r0.le
  obtain ⟨C, sub, hC, n⟩ := c.supp
  obtain ⟨O, nb, cl, cp, le⟩ := exists_cut hZ hU hC sub
  have e : (small r).NullOn U (φ - (small r).cut O φ) := fun x m => by
    by_cases h : x ∈ C
    exacts [SoftComplexes.cut_in S _ (mem_nhdsSet_iff_forall.1 nb x h), sub_mem (n x ⟨m, h⟩) (S.cut_null _ _ _ (n x ⟨m, h⟩))]
  have d := S.cut_deg O _ _ c.deg
  obtain ⟨s, l, s0, h⟩ := slack cp (S.d_deg _ _ d) r0 fun x m => by
    have := sub_mem (c.closed x (le m)) (S.d_null _ _ (e x (le m))); rwa [map_sub, sub_sub_cancel] at this
  exact ⟨_, le, cp, s, l, s0, _, e, ⟨⟨d, fun x m => S.cut_reg _ _ _ (c.reg x (le m)), _, subset_rfl, cp, fun _ m => (m.2 m.1).elim⟩, h⟩,
    fun x m => isSoft_deRham.cut_out _ _ _ fun h => m.2 ⟨m.1, cl.closure_subset h⟩⟩

theorem key (h : Deep Z m) (hZ : IsSpace Z) (hU : OpenIn U Z) (sep : ∀ C ⊆ U, IsCompact C → ∀ η > (1 : ℝ), ∃ a b d : R, ∃ ε > 0, ∀ x ∈ Z,
    ε < x d ∧ x a / x d < η ∧ x b / x d < η ∧ (x ∈ C → x a / x d < x b / x d) ∧ (x ∉ U → x b / x d < x a / x d ∧ η⁻¹ < x a / x d)) : Deep U m := by
  intro r r0 k hk φ cφ
  have S := isSoft_small (p := p) (R := R) r0.le
  obtain ⟨sub, cl⟩ : U ⊆ Z ∧ ClosedIn (Z \ U) Z := by
    obtain ⟨O, o, rfl⟩ := hU; exact ⟨Set.inter_subset_left, Oᶜ, o.isClosed_compl, Set.diff_self_inter⟩
  obtain ⟨C, CU, hC, s, sr, s0, ω, e, c, z⟩ := exists_room hZ hU r0 cφ
  suffices ∃ ψ, (small s).Chain Z (k - 1) ψ ∧ (small s).NullOn Z (ω - D ψ) ∧ (small r).Exact (Z \ U) (k - 1) ψ by
    obtain ⟨ψ, c, n, ex⟩ := this; obtain ⟨χ, c', n'⟩ := SoftComplexes.exists_prim S hZ Set.diff_subset ex
    refine ⟨cφ.deg, _, S.chain_open hU (SoftComplexes.chain_sub (chain_mono s0.le sr.le c) (SoftComplexes.closed_d S c').toChain) n', fun x m => ?_⟩
    rw [map_sub, S.d_d, sub_zero, ← sub_add_sub_cancel φ ω]; exact add_mem (e x m) (small_mono (n x (sub m)) s0.le sr.le)
  clear e cφ S
  obtain ⟨η, η1, rfl⟩ : ∃ η > 1, η * (η * s) = r := ⟨√(r / s), Real.lt_sqrt_of_sq_lt (by rwa [one_pow, one_lt_div s0]), by
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity), div_mul_cancel₀ _ s0.ne']⟩
  have η0 := one_pos.trans η1; have CZ := CU.trans sub
  obtain ⟨a, b, d, ε, ε0, H⟩ := sep C CU hC η η1
  choose h1 h2 h3 h4 h5 h6 using H
  replace h4 (x) (m : x ∈ C) : x a < x b := (div_lt_div_iff_of_pos_right (ε0.trans (h1 x (CZ m)))).1 (h4 x (CZ m) m)
  have b0 (x m) := (Pt.nonneg x a).trans_lt (h4 x m)
  obtain ⟨δ, δ0, hδ⟩ := hC.exists_forall_le' (Pt.continuous_val b).continuousOn b0
  replace hδ (x m) := (half_lt_self δ0).trans_le (hδ x m)
  obtain ⟨t, t0, t1, hq⟩ : ∃ t > 0, t < 1 ∧ ∀ x ∈ C, fn (fr p (δ / 2) a b) ∈ bdd x t := by
    obtain ⟨t, l, h⟩ := hC.exists_forall_le' (f := fun x => -(x a / x b))
      ((Pt.continuous_val a).continuousOn.div (Pt.continuous_val b).continuousOn fun x m => (b0 x m).ne').neg fun x m => neg_lt_neg ((div_lt_one (b0 x m)).2 (h4 x m))
    exact ⟨max 2⁻¹ (-t), by positivity, max_lt (by norm_num) (neg_lt.1 l), fun x m => bdd_mono (bdd_fr a (half_pos δ0) (hδ x m)) (le_max_of_le_right (le_neg.1 (h x m)))⟩
  have hA (x m) := bdd_mono (bdd_fr a ε0 (h1 x m)) (h2 x m).le
  have hB (x m) := bdd_mono (bdd_fr b ε0 (h1 x m)) (h3 x m).le
  have ε' : 0 < η⁻¹ * ε := by positivity
  have la (x) (m : x ∈ Z \ U) : η⁻¹ * ε < x a := (mul_lt_mul_of_pos_left (h1 x m.1) (inv_pos.2 η0)).trans ((lt_div_iff₀ (ε0.trans (h1 x m.1))).1 (h6 x m.1 m.2))
  have hI (x) (m : x ∈ Z \ U) : fn (fr p (η⁻¹ * ε) d a) ∈ bdd x η ∧ fn (fr p (η⁻¹ * ε) d a * fr p ε b d) ∈ bdd x 1 := by
    have i := bdd_fr d ε' (la x m); rw [← inv_div] at i
    have := x.nonneg a; have := x.nonneg b; have := x.nonneg d
    rw [map_mul]; exact ⟨bdd_mono i (inv_le_of_inv_le₀ η0 (h6 x m.1 m.2).le),
      bdd_mono (bdd_mul i (bdd_fr b ε0 (h1 x m.1)) (by positivity) (by positivity)) (inv_mul_le_one_of_le₀ (h5 x m.1 m.2).le (by positivity))⟩
  obtain ⟨M, M0, bd⟩ := bounded hC c.deg c.reg
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos s0 M0) t1; rw [lt_div_iff₀ M0] at hn
  induction n generalizing ω M with
  | zero =>
    refine ⟨0, SoftComplexes.chain_zero, fun x m => ?_, .zero⟩
    rw [map_zero, sub_zero]; by_cases i : x ∈ C
    exacts [small_mono (bd x i) M0.le (by simpa using hn.le), small_of_null (z x ⟨m, i⟩)]
  | succ n ih =>
    obtain ⟨χ, c1, n1, ex⟩ := ih _ (closed_mono (by positivity) (mul_le_of_le_one_left s0.le t1.le) (closed_fn hq t0 s0.le c))
      (fun x m => mul_null _ (z x m)) _ (mul_pos t0 M0) (fun x m => (bdd_mul_small (hq x m) (bd x m) t0 M0.le).1) (by rwa [← mul_assoc, ← pow_succ])
    obtain ⟨-, ψ, c0, n0⟩ := h s s0 k hk ω ((isSoft_small s0.le).closed_extend CZ c fun x m => small_of_null (z x m))
    have e := h _ (mul_pos η0 s0) (k - 1) (by omega) _ ⟨SoftComplexes.chain_sub (chain_fn hA η0 s0.le c0) (chain_fn hB η0 s0.le c1), fun x m => by
      have : fn (fr p ε a d - fr p ε b d * fr p (δ / 2) a b) * ω ∈ deRhamComplex.null x := by
        by_cases i : x ∈ C; swap; · exact mul_null _ (z x ⟨m, i⟩)
        refine null_mul (null_fn ?_) _
        filter_upwards [ev_fr ε0 (h1 x m), ev_fr (half_pos δ0) (hδ x i)] with u e e'
        rw [CylinderFunction.sub_apply, CylinderFunction.mul_apply, e.2, e.2, e'.2, div_mul_div_cancel₀' e'.1, sub_self]
      have := sub_mem (small_of_null this) (sub_mem (prim_fn hA η0 s0.le c0 n0 x m) (prim_fn hB η0 s0.le c1 n1 x m))
      rwa [sub_sub_sub_comm, map_sub, sub_mul, map_mul fn, mul_assoc, sub_sub_cancel, ← map_sub] at this⟩
    replace ex := exact_fn (fun x m => (hI x m).2) one_pos r0.le ex; rw [one_mul] at ex
    replace e := (exact_fn (fun x m => (hI x m).1) η0 (by positivity) (e.restrict cl)).add ex
    rw [mul_sub, map_mul fn, mul_assoc, sub_add_cancel, ← mul_assoc (fn _), ← map_mul] at e
    refine ⟨ψ, c0, n0, exact_unit e c0.deg fun x m => ?_⟩
    filter_upwards [ev_fr ε0 (h1 x m.1), ev_fr ε' (la x m)] with u e e'
    rw [CylinderFunction.mul_apply, e.2, e'.2, div_mul_div_cancel₀ e'.1, div_self e.1]

end DepthOfSections
end ArtinSoluble.L.BerkovichSpaces
