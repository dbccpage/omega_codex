import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.PatchDecomposition
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.Defs

namespace FormsAsCovers.Infinity.True.Wall

open Tests Space Sheaves Filter Topology Finset Near.Arch
open FormsAsCovers.Infinity.Norm (Setup)
open Near (KilledByDominatedDivisor IsBand NormOn Inherits NearConvex)
open MvPolynomial (X)

variable {P : Type} {Y : Space P}

structure Data (Y : Space P) where
  F : Setup Y
  (τ W D : P → ℝ)
  (K L : ℝ)
  C : ℕ → ℝ
  band : IsBand Y F.z W
  div : τ ∈ Y.Div
  K_pos : 0 < K
  L_pos : 0 < L

structure Scale (P : Type) where
  T : Sheaves P
  s : ℝ
  l : ℕ

theorem kills_smul {T : Sheaves P} {M} {a b : ℝ} {u : P → ℝ} (h : T.Kills (a • u) M) (p : 0 ≤ u) (l : a ≤ b) : T.Kills (b • u) M :=
  T.kills_mono h fun q _ => mul_le_mul_of_nonneg_right l (p q)

theorem firm_twist_of_firm {T : Sheaves P} {M c G} (h : KilledByDominatedDivisor T c G M) (u) : KilledByDominatedDivisor T c G (T.twist u M) := h.imp fun _ h => ⟨h.1, h.2.1, T.kills_twist u h.2.2.1, h.2.2.2⟩

namespace Data

variable (S : Data Y) {G E H u v : P → ℝ} {ζ : Tests.Poly P} {a b c : ℝ}

def late : Filter (Scale P) where
  sets := {A | ∀ᶠ T in S.F.theories, ∀ s, IsLong S.F S.τ S.W S.D Empty.elim S.K T s → Layered T S.L S.C → ∀ᶠ l in atTop, Scale.mk T s l ∈ A}
  univ_sets := by simp
  sets_of_superset h l := Eventually.mono (Set.mem_ofPred.1 h) fun _ h s a b => (h s a b).mono fun _ m => l m
  inter_sets h k := (Eventually.and (Set.mem_ofPred.1 h) (Set.mem_ofPred.1 k)).mono fun _ h s a b => (h.1 s a b).and (h.2 s a b)

theorem theories {p : Sheaves P → Prop} (h : ∀ᶠ T in S.F.theories, p T) : ∀ᶠ x in S.late, p x.T := h.mono fun _ h _ _ _ => .of_forall fun _ => h

theorem rich {p : Sheaves P → Prop} (h : ∀ᶠ T in Y.rich, p T) : ∀ᶠ x in S.late, p x.T := S.theories (S.F.rich h)

theorem isLong : ∀ᶠ x in S.late, IsLong S.F S.τ S.W S.D Empty.elim S.K x.T x.s := Eventually.of_forall (f := S.F.theories) fun _ _ h _ => .of_forall fun _ => h

theorem layered : ∀ᶠ x in S.late, Layered x.T S.L S.C := Eventually.of_forall (f := S.F.theories) fun _ _ _ h => .of_forall fun _ => h

theorem depth {Q : ℕ → Sheaves P → Prop} (h : ∀ᶠ l in atTop, ∀ᶠ T in S.F.theories, Q l T) : ∀ᶠ x in S.late, Q x.l x.T :=
  (eventually_countable_forall.2 fun l => eventually_imp_distrib_left.2 (id (α := ∀ᶠ T in S.F.theories, Q l T))).mono fun _ k _ _ _ => h.mono k

theorem small {Q : ℕ → Scale P → Prop} (h : ∀ n, ∀ᶠ x in S.late, Q n x) (p : 0 < a) : ∀ᶠ x in S.late, ∃ n : ℕ, 1 / (n + 1) ≤ a * x.s ∧ Q n x :=
  ((eventually_countable_forall (l := S.F.theories)).2 h).mono fun _ k s long layers =>
    let ⟨n, lt⟩ := exists_nat_one_div_lt (mul_pos p long.pos); (k n s long layers).mono fun _ q => ⟨n, lt.le, q⟩

theorem eventually_dom (t : u ∈ S.F.Tame) (p : 0 < c) : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ x in S.late, x.T.Dom c (θ • u) := by
  obtain ⟨R, pR, d⟩ := t
  filter_upwards [nhdsWithin_le_nhds (((continuous_abs.mul_const (R * S.F.R)).tendsto 0).eventually_le_const (u := c) (by simpa))] with θ le
  exact S.theories ((Near.Arch.eventually_dom d pR).mono fun _ d => (d.smul le_rfl).mono le)

abbrev deep (l : ℕ) : P → ℝ := S.W - (l : ℝ) • S.F.z

theorem concave (cG : -G ∈ Y.Convex) (l) : -(G ⊓ S.deep l) ∈ Y.Convex := neg_inf G _ ▸ Y.sup_mem cG (concave_deep S.band l)

def Deep (Q : ∀ T : Sheaves P, T.Ob → Prop) (ζ : Tests.Poly P) (a : ℝ) : Prop :=
  ∀ᶠ x in S.late, NormOn x.T (fun M => Q x.T M ∧ x.T.LiesOn (S.deep x.l) M) ζ (a * x.s)

theorem abs_le_of_killed_case (cG : -G ∈ Y.Convex) (p : 0 < c) : ∀ᶠ T in Y.rich, Layered T S.L S.C → ∀ {t a M}, 0 ≤ a → T.Additive (fun _ => True) t → T.LiesOn G M →
    (∀ N, Inherits T M N → KilledByDominatedDivisor T c G N → |t N| ≤ a * T.mass N) → |t M| ≤ S.L * a * T.mass M := by
  filter_upwards [eventually_nef cG, eventually_nef (Y.sup_mem cG (zero_mem _)), eventually_eff (neg_mem_iff.1 (Space.mem_div cG))] with T x y eff h t a M pa add on le
  obtain ⟨R, one, dom⟩ := exists_dom eff.1
  have pos : 0 < c / R := by positivity
  refine ((h.thin (A := (c / R) • G) (by simpa using T.Nef.smul_mem pos.le x) (by
    convert T.Nef.smul_mem pos.le y using 1; ext; simp [mul_max_of_nonneg _ _ pos.le]) (on.of_le (R / c) fun _ _ => le_of_eq (by dsimp; field_simp))).abs_le
      thick_top (fun _ _ => trivial) add pa fun N k => le N k.1 ⟨(c / R) • (G ⊔ 0), smul_nonneg pos.le le_sup_right,
        (dom.smul (abs_of_pos pos).le).mono (le_of_eq (by field_simp)), T.kills_mono k.2 fun _ _ => mul_le_mul_of_nonneg_left (le_max_left ..) pos.le,
          fun _ h => liesOn_sup_zero ▸ h.of_smul pos.le⟩).trans_eq (by ring)

def Tiny (Q : ∀ T : Sheaves P, T.Ob → Prop) (ζ : Tests.Poly P) : Prop := ∀ q : ℕ, ∀ a > 0,
  ∀ᶠ x in S.late, NormOn x.T (fun M => (x.T.LiesOn S.F.z M ∧ Q x.T M) ∧ x.T.LiesOn (S.deep x.l) M) ζ (a * x.s / (x.l + 2) ^ q)

variable {S} in
theorem Tiny.deep {Q} (h : S.Tiny Q ζ) (p : 0 < a) : S.Deep (fun T M => T.LiesOn S.F.z M ∧ Q T M) ζ a := by simpa [Deep] using h 0 a p

theorem level_of {U} {l : ℕ} (top : S.W ≤ S.τ) (fin : IsFinite S.F S.τ U) (on : ∀ᶠ p in U, 0 < S.deep l p) : ∃ k ≥ l, Level S.F S.W k U :=
  let ⟨_, up⟩ := fin.2; (exists_level ((on.and up).mono fun p h => ⟨sub_pos.1 h.1, (top p).trans h.2.le⟩)).imp fun _ => .imp_right And.right

theorem infinity (mem : ζ ∈ S.F.polys) (dG : G ∈ Y.Div) (cH : -H ∈ Y.Convex) (top : S.W ≤ S.τ) (h : ∀ q : ℕ, ∀ᶠ l in atTop, ∀ U, IsFinite S.F S.τ U → Level S.F S.W l U →
    (∀ᶠ p in U, 0 < G p) → ‖S.F.cls (S.F.near S.F.z U) ζ‖ ≤ 1 / (l + 2) ^ q) :
    S.Tiny (fun T M => T.LiesOn H M ∧ ∀ N, Inherits T M N → T.LiesOn H N → T.LiesOn G N) ζ := fun q a p => by
  have := S.K_pos
  have small : ∀ᶠ x in S.late, 2 * S.K / (x.l + 2) ≤ a * x.s := Eventually.of_forall (f := S.F.theories) fun _ _ h _ =>
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_div_atTop _).eventually_le_const (mul_pos p h.pos)
  filter_upwards [S.isLong, small, S.depth ((eventually_forall_ge_atTop.2 (h (q + 1))).mono fun l x =>
    (normOn_of_based (K := S.K) (u := Empty.elim) (b := 1 / (l + 2) ^ (q + 1)) mem nofun (S.concave cH l) (inf_div dG (S.band.deep l)) S.div le_rfl (by positivity)
      fun U fin on => let ⟨k, le, level⟩ := S.level_of top fin (on.mono fun _ q => (lt_min_iff.1 q).2)
        based_of_norm le_rfl ((x k le U fin level (on.mono fun _ q => (lt_min_iff.1 q).1)).trans (by gcongr))).and
      (S.F.rich ((eventually_inf dG (S.band.deep l)).and (eventually_inf (neg_mem_iff.1 (Space.mem_div cH)) (S.band.deep l)))))] with x long le k c χ test M on
  exact (k.1 long.shallow _ long.pos nofun).mono (by grw [← le]; apply le_of_eq; simp [pow_succ]; field_simp) test
    ⟨on.1.1, k.2.2 M on.1.2.1 on.2, fun N i h => k.2.1 N (on.1.2.2 N i (h.mono fun _ _ => min_le_left ..)) (h.mono fun _ _ => min_le_right ..)⟩

theorem even (p : 0 < c) (one : c ≤ 1) : ∀ᶠ x in S.late, ∀ {t a M}, 0 ≤ a → x.T.Additive (fun _ => True) t → x.T.LiesOn (S.deep x.l) M →
    (∀ N, Inherits x.T M N → KilledByDominatedDivisor x.T c (S.deep x.l) N → x.T.LiesOn S.F.z N → |t N| ≤ a * x.s * x.T.mass N) →
    (∀ᶠ δ in 𝓝[>] 0, ∀ N, Inherits x.T M N → KilledByDominatedDivisor x.T c (S.deep x.l) N → |t N| ≤ a * x.s * x.T.mass N + a * Near.slope x.T δ N S.F.z) →
    |t M| ≤ 2 * S.L * S.K * a * x.s * x.T.mass M := by
  filter_upwards [S.isLong, S.layered, S.depth (.of_forall fun l => S.F.rich (S.abs_le_of_killed_case (concave_deep S.band l) p))] with x long layers firm t a M pa add on h k
  have := long.pos; have := S.K_pos
  refine (firm layers (by positivity) add on fun N i f => long.rules.abs_le S.F.nonneg long.fibre long.pos add (a := a * x.s) (by positivity) pa
    (fun A j => h A (fun _ p d k => j p d (i p d k)) (f.inherits j one)) (k.mono fun _ k A j => k A (fun _ p d k => j p d (i p d k)) (f.inherits j one))).trans_eq (by ring)

theorem exists_mass {R : ℝ} (pR : 0 ≤ R) : ∃ A ≥ 0, ∀ {E H u}, E ∈ Y.Div → H ∈ Y.Div → u ∈ Y.Div → NearConvex Y S.F.z S.W {p | 0 < E p} (H + u) →
    NearConvex Y S.F.z S.W {p | 0 < E p} (H - u) → ∀ᶠ x in S.late, x.T.Dom R H → ∀ᶠ δ in 𝓝[>] 0, ∀ M, x.T.LiesOn (E ⊓ S.deep x.l) M →
      x.T.mass (x.T.twist u M) ≤ A * (x.T.mass M + Near.slope x.T δ M S.F.z) := by
  have := S.K_pos
  refine ⟨S.K * (2 * ((2 * S.K + 1) * R + 1)) ^ S.F.C, by positivity, fun {E H u} dE dH du ⟨v, cv, w⟩ ⟨v', cv', w'⟩ => ?_⟩
  have dv := Space.mem_div cv; have dv' := Space.mem_div cv'
  have de (n : ℕ) : (n : ℝ) • (v' - (H - u)) + (n - 1 : ℝ) • (v - (H + u)) ∈ Y.Div := by divisor
  refine (S.F.rich ((eventually_nef cv).and ((eventually_nef cv').and ((eventually_div du).and (eventually_countable_forall.2 fun n => (eventually_div (de n)).and
    (Near.eventually_mass_twist (C := S.F.C) (K := S.K) S.band dE (de n) fun ε p =>
      add_halves ε ▸ (Near.Within.little w' S.F.nonneg _ _ (half_pos p)).add (Near.Within.little w S.F.nonneg _ _ (half_pos p)))))))).mono ?_
  rintro T ⟨cv, cv', du, k⟩ s long -
  filter_upwards [(Set.finite_Iic ⌊S.K⌋₊).eventually_all.2 fun n _ => (k n).2 long.rules (long.fibre.mono long.le_one) 1 one_pos] with l x dom
  filter_upwards [(Set.finite_Iic ⌊S.K⌋₊).eventually_all.2 x] with δ x M on
  have d := sub_mem du (T.mem_div cv)
  rw [← add_sub_cancel v u, T.twist_add (T.mem_div cv) d, mul_assoc]
  refine long.rules.segre cv cv' fun n le => ?_
  rw [← T.twist_add (T.Div.smul_mem _ (T.mem_div (add_mem cv cv'))) d,
    show (n : ℝ) • (v + v') + (u - v) = (2 * n - 1 : ℝ) • H + ((n : ℝ) • (v' - (H - u)) + (n - 1 : ℝ) • (v - (H + u))) by module,
    T.twist_add (T.Div.smul_mem _ dom.div) (k n).1]
  have : T.Dom ((2 * S.K + 1) * R + 1) ((2 * n - 1 : ℝ) • H) :=
    (dom.smul (abs_le.2 ⟨by linarith [n.cast_nonneg (α := ℝ)], by linarith⟩)).mono (le_add_of_nonneg_right zero_le_one)
  grw [this.mass_le (le_add_of_nonneg_left (by positivity)), Objects.cost, long.rules.const, x n (Nat.le_floor le) M on, one_mul]

theorem exists_degree (t : H ∈ S.F.Tame) : ∃ A ≥ 0, ∀ {E u}, E ∈ Y.Div → u ∈ Y.Div → NearConvex Y S.F.z S.W {p | 0 < E p} (H + u) →
    NearConvex Y S.F.z S.W {p | 0 < E p} (H - u) → ∀ᶠ x in S.late, ∀ᶠ δ in 𝓝[>] 0, ∀ M ψ b, x.T.LiesOn (E ⊓ S.deep x.l) M → 0 ≤ b →
      (∀ v, |ψ (x.T.twist v M)| ≤ b * x.T.mass (x.T.twist v M)) → |x.T.op (X u) ψ M| ≤ A * (b * (x.T.mass M + Near.slope x.T δ M S.F.z)) := by
  suffices ∀ Q : Polynomial ℝ, ∃ A ≥ 0, ∀ {E u}, E ∈ Y.Div → u ∈ Y.Div → NearConvex Y S.F.z S.W {p | 0 < E p} (H + u) →
      NearConvex Y S.F.z S.W {p | 0 < E p} (H - u) → ∀ᶠ x in S.late, ∀ᶠ δ in 𝓝[>] 0, ∀ M ψ b, x.T.LiesOn (E ⊓ S.deep x.l) M → 0 ≤ b →
        (∀ v, |ψ (x.T.twist v M)| ≤ b * x.T.mass (x.T.twist v M)) →
          |x.T.act (Polynomial.aeval (x.T.shift (-u)) Q) ψ M| ≤ A * (b * (x.T.mass M + Near.slope x.T δ M S.F.z)) from
    (this ((.X * (exists_logPoly (2 * S.F.C)).choose).comp (1 - .X))).imp fun A => .imp_right fun h E u a b c d => ((h a b c d).and S.isLong).mono fun x h => by
      simpa [op_X, Sheaves.log, todd, Polynomial.aeval_comp, h.2.rules.const] using h.1
  intro Q
  induction Q using Polynomial.induction_on' with
  | add _ _ x y =>
    obtain ⟨⟨A, p, x⟩, B, q, y⟩ := And.intro x y
    exact ⟨A + B, add_nonneg p q, fun a b c d => ((x a b c d).and (y a b c d)).mono fun _ h => (h.1.and h.2).mono fun _ h M ψ b on p k => by
      rw [map_add, map_add, add_mul]; exact norm_add_le_of_le (E := ℝ) (h.1 M ψ b on p k) (h.2 M ψ b on p k)⟩
  | monomial j r =>
    obtain ⟨R, pR, dom⟩ := id t
    obtain ⟨A, pA, mass⟩ := S.exists_mass (R := j * (R * S.F.R)) (by have := S.F.one_le; positivity)
    refine ⟨|r| * A, by positivity, fun {E u} dE du a b => ?_⟩
    filter_upwards [S.theories (Near.Arch.eventually_dom dom pR), S.rich (eventually_div (neg_mem du)),
      mass (H := (j : ℝ) • H) (u := (j : ℝ) • -u) dE (Y.Div.smul_mem _ (Setup.tame_div t)) (by divisor)
        (by convert b.smul S.F.nonneg j.cast_nonneg using 1; module) (by convert a.smul S.F.nonneg j.cast_nonneg using 1; module)] with x dom du mass
    filter_upwards [mass (dom.smul (by simp))] with δ mass M ψ b on pb le
    have pow : x.T.shift (-u) ^ j = x.T.shift ((j : ℝ) • -u) := by
      clear * - du
      induction j with
      | zero => simp [shift_zero]
      | succ j i => rw [pow_succ, i, ← shift_add (x.T.Div.smul_mem _ du) du, Nat.cast_succ, add_smul, one_smul]
    rw [Polynomial.aeval_monomial, pow, ← Algebra.smul_def, map_smul, LinearMap.smul_apply, Pi.smul_apply, act_shift (x.T.Div.smul_mem _ du), smul_eq_mul]
    grw [abs_mul, le, mass M on]; apply le_of_eq; ring

structure IsEdge (E : P → ℝ) (Θ : Tests.Poly P) : Prop where
  tame : E ∈ S.F.Tame
  nonneg : 0 ≤ E
  mem : Θ ∈ S.F.polys
  infinity : S.Tiny (KilledByDominatedDivisor · 1 E) Θ
  firm : ∃ b > 0, ∃ c > 0, c ≤ 1 ∧ ∀ᶠ x in S.late, NormOn x.T (fun M => x.T.Kills (c • E) M ∧ KilledByDominatedDivisor x.T c (S.deep x.l) M) Θ (b * x.s)

theorem exists_eventually_kills_and_firm (t : E ∈ S.F.Tame) (pE : 0 ≤ E) (p : 0 < c) : ∃ θ > 0, θ ≤ c ∧ ∀ᶠ x in S.late, ∀ {M N}, x.T.Kills (θ • E) M → Inherits x.T M N →
    x.T.Kills (c • E) N ∧ KilledByDominatedDivisor x.T 1 E N := by
  obtain ⟨θ, dom, pθ, le⟩ := ((S.eventually_dom t one_pos).and (Ioc_mem_nhdsGT p)).exists
  exact ⟨θ, pθ, le, dom.mono fun x d M N k i => have k := i (smul_nonneg pθ.le pE) d k
    ⟨kills_smul k pE le, _, smul_nonneg pθ.le pE, d, k, fun _ h => h.of_smul pθ.le⟩⟩

variable {S} {Θ : Tests.Poly P}

theorem IsEdge.deep (h : S.IsEdge E Θ) : ∃ b > 0, ∃ c > (0 : ℝ), S.Deep (fun T => T.Kills (c • E)) Θ b := by
  obtain ⟨b, pb, c, pc, -, le⟩ := h.firm
  obtain ⟨θ, pθ, -, keep⟩ := S.exists_eventually_kills_and_firm h.tame h.nonneg pc
  refine ⟨S.L * b, mul_pos S.L_pos pb, θ, pθ, ?_⟩
  filter_upwards [S.isLong, S.layered, le, keep, S.depth (.of_forall fun l => S.F.rich (S.abs_le_of_killed_case (concave_deep S.band l) pc))] with x long layers le keep firm a χ t M on
  have := long.pos; have := t.2
  exact (firm layers (by positivity) (thick_top.additive_op t.1 Θ) on.2 fun N i f => le t ⟨(keep on.1 i).1, f⟩).trans_eq (by ring)

theorem IsEdge.weighted (h : S.IsEdge E Θ) (t : H ∈ S.F.Tame) : ∃ b ≥ 0, ∃ c > (0 : ℝ), ∀ u ∈ S.F.Tame, NearConvex Y S.F.z S.W {p | 0 < E p} (H + u) →
    NearConvex Y S.F.z S.W {p | 0 < E p} (H - u) → S.Deep (fun T => T.Kills (c • E)) (X u * Θ) b := by
  obtain ⟨b, pb, c, pc, one, le⟩ := h.firm
  obtain ⟨θ, pθ, -, keep⟩ := S.exists_eventually_kills_and_firm h.tame h.nonneg pc
  obtain ⟨A, pA, degree⟩ := S.exists_degree t
  have := S.L_pos; have := S.K_pos; have dE := Setup.tame_div h.tame
  refine ⟨2 * S.L * S.K * (A * b + 1), by positivity, θ, pθ, fun u tame p q => ?_⟩
  obtain ⟨R, bdd⟩ := bounded_of_mem (Setup.X_mem tame)
  have pR := bdd.nonneg
  filter_upwards [S.isLong, le, keep, S.even pc one, degree dE (Setup.tame_div tame) p q, h.infinity.deep (a := (R + 1)⁻¹) (by positivity), S.theories bdd.norm,
    S.depth (.of_forall fun l => S.F.rich (eventually_inf dE (S.band.deep l)))] with x long le keep even degree top norm inf a χ t M on
  have := long.pos; have := t.2
  refine (even (a := (A * b + 1) * a) (by positivity) (thick_top.additive_op t.1 _) on.2 (fun N i f z => ?_) (degree.mono fun δ k N i f => ?_)).trans_eq (by ring)
    <;> have := x.T.mass_nonneg N
  · grw [mul_comm (X u), op_mul, op_apply (ζ := X u), top ((norm.mono (lt_add_one R).le) thick_top t) ⟨⟨z, (keep on.1 i).2⟩, f.liesOn⟩, ← show 0 ≤ A from pA]
    apply le_of_eq; field_simp; ring
  have := Near.slope_nonneg (T := x.T) (δ := δ) (M := N) (z := S.F.z)
  grw [op_mul, k N _ (b * x.s * a) (inf N (keep on.1 i).2.liesOn f.liesOn) (by positivity) fun v => le t ⟨x.T.kills_twist v (keep on.1 i).1, firm_twist_of_firm f v⟩,
    ← le_add_of_nonneg_right (a := A * b) zero_le_one]
  linarith [mul_le_of_le_one_left (show 0 ≤ A * b * a * Near.slope x.T δ N S.F.z by positivity) long.le_one]

variable (S)

set_option maxHeartbeats 400000 in
theorem deep_of_local (ty : E ∈ S.F.Tame) (py : 0 ≤ E) (cG : -G ∈ Y.Convex) (mem : Θ ∈ S.F.polys) (t : H ∈ S.F.Tame)
    (top : S.Tiny (·.LiesOn G) (X u * Θ))
    (h : ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (A v : ι → P → ℝ), ∑ i, A i = E ∧ ∀ i, A i ∈ Y.Div ∧ 0 ≤ A i ∧ v i ∈ Y.Div ∧
      X u - (1 / (n + 1) : ℝ) • X (v i) ∈ Y.null (A i ⊓ G) ∧ NearConvex Y S.F.z S.W {p | 0 < A i p} (H + v i) ∧ NearConvex Y S.F.z S.W {p | 0 < A i p} (H - v i)) :
    ∃ c > (0 : ℝ), ∀ a > 0, S.Deep (fun T M => T.Kills (c • E) M ∧ T.LiesOn G M) (X u * Θ) a := by
  obtain ⟨θ, dom, pθ⟩ := ((S.eventually_dom (c := 2⁻¹) ty (by simp)).and eventually_mem_nhdsWithin).exists
  replace pθ : 0 < θ := pθ
  obtain ⟨B, pB, degree⟩ := S.exists_degree t
  obtain ⟨R, bdd⟩ := bounded_of_mem mem
  choose ι _ A v sum dA pA dv null up down using h
  have := S.L_pos; have := S.K_pos; have := bdd.nonneg; have dG := neg_mem_iff.1 (Space.mem_div cG)
  refine ⟨θ, pθ, fun a₀ p₀ => ?_⟩
  obtain ⟨a, pa, rfl⟩ : ∃ a > 0, a₀ = 2 * S.L ^ 2 * S.K ^ 3 * a := ⟨a₀ / (2 * S.L ^ 2 * S.K ^ 3), by positivity, by field_simp⟩
  filter_upwards [S.isLong, S.layered, dom, S.theories bdd.norm, top.deep pa, S.even one_pos le_rfl, S.depth (.of_forall fun l => S.F.rich ((S.abs_le_of_killed_case (S.concave cG l) one_pos).and (eventually_inf dG (S.band.deep l)))),
    S.small (a := a / (B * R + 1)) (fun n => eventually_all.2 fun i => (degree (dA n i) (dv n i) (up n i) (down n i)).and (S.depth (.of_forall fun l =>
      S.F.rich ((eventually_div (dA n i)).and ((eventually_inf (dA n i) dG).and ((eventually_inf (dA n i) (S.band.deep l)).and
        (eventually_null (null n i) (inf_div (dA n i) dG)))))))) (by positivity)] with x long layers dom norm top even ⟨firm, both⟩ ⟨n, small, all⟩ c χ t M on
  have := long.pos; have := t.2
  have add := thick_top.additive_op t.1 (X u * Θ)
  have test : x.T.IsTest (fun _ => True) (R * c) (x.T.op Θ χ) := norm thick_top t
  have last (i N) (f : KilledByDominatedDivisor x.T 1 (A n i) N) (g : KilledByDominatedDivisor x.T 1 (G ⊓ S.deep x.l) N) :=
    even (a := a * c) (M := N) (by positivity) add (g.mono inf_le_right).liesOn
      (fun Q j k z => (top t ⟨⟨z, ((g.mono inf_le_left).inherits j).liesOn⟩, k.liesOn⟩).trans_eq (by ring)) <| (all i).1.mono fun δ le Q j k => by
        have := x.T.mass_nonneg Q; have := Near.slope_nonneg (T := x.T) (δ := δ) (M := Q) (z := S.F.z)
        have zero := (all i).2.2.2.2 (test.mono (by simp)) ((all i).2.2.1 Q (f.inherits j).liesOn ((g.mono inf_le_left).inherits j).liesOn)
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at zero
        grw [op_mul, zero, abs_mul, abs_of_pos (by positivity), small, le Q _ (R * c) ((all i).2.2.2.1 Q (f.inherits j).liesOn k.liesOn) test.2 fun _ => test.le trivial]
        refine le_trans (b := B * R / (B * R + 1) * (a * c * x.s * x.T.mass Q + x.s * (a * c * Near.slope x.T δ Q S.F.z))) (le_of_eq (by ring)) ?_
        grw [div_le_one_of_le₀ (lt_add_one _).le (by positivity), one_mul, mul_le_of_le_one_left (by positivity) long.le_one]
  obtain ⟨k, tiny⟩ := (eventually_all.2 fun s : Finset (ι n) => ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1))).atTop_div_const
    (mul_pos two_pos pθ)).eventually (Sheaves.eventually_dom (sum_mem (t := s) fun i _ => (all i).2.1))).exists
  have pk : 0 < θ / (k + 1) := by positivity
  replace tiny (s : Finset (ι n)) : x.T.Dom 2⁻¹ (∑ i ∈ s, (θ / (k + 1)) • A n i) :=
    smul_sum (M := ℝ) (N := P → ℝ) ▸ ((tiny s).smul (abs_of_pos pk).le).mono (le_of_eq (by field_simp))
  refine (firm layers (a := 2 * S.L * S.K * (a * c) * x.s * S.K * S.K) (by positivity) add (both M on.1.2 on.2) fun N i g => ?_).trans_eq (by ring)
  refine ((long.rules.cut (D := fun _ : Fin (k + 1) => (θ / (k + 1)) • E) (fun _ => smul_nonneg pk.le py) (fun s => ?_) ?_).abs_le thick_top (fun _ _ => trivial) add
    (by positivity) fun N' j => ?_).trans_eq (mul_assoc ..).symm
  · convert dom.smul (c := #s / (k + 1)) (a := 1) (by rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; exact mod_cast card_finset_fin_le s) using 1
    · simp
    · ext; simp; ring
  · convert i (smul_nonneg pθ.le py) (dom.mono (by norm_num)) on.1.1 using 1; ext; simp; field_simp
  exact ((long.rules.cut (fun i => smul_nonneg pk.le (pA n i)) tiny (by rw [← smul_sum, sum]; exact j.2.choose_spec)).abs_le thick_top (fun _ _ => trivial) add
    (by positivity) fun Q ⟨q, i, kills⟩ => last i Q ⟨_, smul_nonneg pk.le (pA n i), by simpa using (tiny {i}).mono (R' := 1) (by norm_num), kills, fun _ h => h.of_smul pk.le⟩
      ((g.inherits j.1).inherits q)).trans_eq (mul_assoc ..).symm

end Data

end FormsAsCovers.Infinity.True.Wall
