import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeRhamCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ContourIntegrals.Flags
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
open C.Rec Loc IteratedIntegrals
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F} {J : Type} [LinearOrder J] [Fintype J]
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ_[p] H]
attribute [local irreducible] Pt.nullForms Pt.analyticForms Pt.smallForms AlexanderSpanierCochain₃.loc

variable (Λ J H) in
structure Gauge where
  wt : Sp Λ J → ℝ
  cont : ContinuousOn wt (NonzeroLegsLocus Λ J)
  pos : ∀ x ∈ NonzeroLegsLocus Λ J, 0 < wt x
  cl : (ℝ → AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ J))) →ₗ[ℂ_[p]] H
  fin : Submodule ℂ_[p] (ℝ → AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ J)))
  le : ∀ B > 0, ∀ φ, (∀ᶠ ε in 𝓝[>] 0, (weighted fun x => B * wt x).Exact (Apart Λ J) (Fintype.card J) (φ ε)) → φ ∈ fin ∧ ‖cl φ‖ ≤ B

variable (G : Gauge Λ J H) {b : Prop} {s c B M : ℝ} {Ψ : J → Option J → K → ℂ_[p]} {ρ ρ' : J → Sp Λ J → ℂ_[p]} {C : Set (Sp Λ J)} {A : Set K} {a d : Hol (LegDisc Λ J)}
def Den (d : Hol (LegDisc Λ J)) : Prop := ∀ x ∈ spec _, (∀ j, Off x j) → x d ≠ 0
theorem IsBox.den (h : IsBox C) (hd : Den d) (x) (m : x ∈ C) : x d ≠ 0 := hd x (h.le m) (h.off x m)
theorem IsBox.low (h : IsBox C) (hd : Den d) : ∃ m > 0, ∀ x ∈ C, m < x d :=
  exists_small (eventually_low h.compact (Pt.continuous_val d).continuousOn fun x m => (x.nonneg d).lt_of_ne' (h.den hd x m))
theorem IsBox.legged (h : IsBox C) : C ⊆ NonzeroLegsLocus Λ J := fun x m => (mem_legged (h.le m)).2 fun j => (h.off x m j).pos (h.le m)
theorem Flag.isBox (h : Flag True Ψ ρ) : IsBox (supp ρ) := ⟨h.compact, fun _ m => m.1, fun _ m j => (h.free m j).off m.1 trivial⟩
def pt (ω : Node Λ J) : Sp Λ J := cpt _ ω.y
theorem pt_mem (ω : Node Λ J) : pt ω ∈ spec _ := cpt_mem _ _
theorem l_pt (ω : Node Λ J) (j σ) : leg (pt ω) j (lE Λ σ) = ‖Λ.l σ (ω.y j)‖ := by rw [pt, leg_cpt, l_cpt]
def value (a d : Hol (LegDisc Λ J)) (Ψ : J → Option J → K → ℂ_[p]) (ω : Node Λ J) : ℂ_[p] := (∏ j, Ψ j (ω.par j) (ω.u j)) * (Hol.ev _ ω.y a / Hol.ev _ ω.y d)

theorem exists_common {ι : Type} (T : Finset ι) (k : ι → ℂ_[p]) (a : ι → Hol (LegDisc Λ J)) {d : ι → Hol (LegDisc Λ J)} (h : ∀ i, Den (d i)) :
    ∃ a' d', Den d' ∧ ∀ {L : Type} [Field L] [Algebra ℂ_[p] L] (φ : Hol (LegDisc Λ J) →ₐ[ℂ_[p]] L), φ d' ≠ 0 → ∑ i ∈ T, k i • (φ (a i) / φ (d i)) = φ a' / φ d' := by
  induction T using Finset.cons_induction with
  | empty => exact ⟨0, 1, by simp [Den], by simp⟩
  | cons i T _ ih =>
    obtain ⟨a', d', h', e⟩ := ih
    refine ⟨k i • a i * d' + d i * a', d i * d', fun x m o => by rw [map_mul]; exact mul_ne_zero (h i x m o) (h' x m o), fun φ n => ?_⟩
    rw [map_mul, mul_ne_zero_iff] at n
    rw [Finset.sum_cons, e φ n.2, ← smul_div_assoc, div_add_div _ _ n.1 n.2]; simp only [map_add, map_mul, map_smul]
theorem act_inv (γ : J → Kˣ) (x : Sp Λ J) : (x.comap (monomialPullback Λ γ 1)).comap (monomialPullback Λ γ⁻¹ 1) = x := by simp [Pt.comap_comap, actP_comp, actP_one]

namespace Gauge
def act (γ : J → Kˣ) : Gauge Λ J H where
  wt x := G.wt (x.comap (monomialPullback Λ γ⁻¹ 1))
  cont := G.cont.comp (Pt.continuous_comap _).continuousOn (mapsTo_legged _ _)
  pos _ m := G.pos _ (mapsTo_legged _ _ m)
  cl := G.cl ∘ₗ (AlexanderSpanierDeRhamCochain.map (monomialPullback Λ γ 1)).toLinearMap.compLeft ℝ
  fin := G.fin.comap ((AlexanderSpanierDeRhamCochain.map (monomialPullback Λ γ 1)).toLinearMap.compLeft ℝ)
  le B b φ h := G.le B b (fun ε => AlexanderSpanierDeRhamCochain.map (monomialPullback Λ γ 1) (φ ε)) <| h.mono fun ε h => by
    simpa only [act_inv] using h.exact_weighted_map (Z' := Apart Λ J) (.of_bijective (actP_bijective γ 1) fun x =>
      ⟨fun m => by simpa only [act_inv] using mapsTo_apart γ⁻¹ 1 m, fun m => mapsTo_apart γ 1 m⟩)

def pair (a d : Hol (LegDisc Λ J)) : AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ J)) →ₗ[ℂ_[p]] H := G.cl ∘ₗ .pi fun ε => .mulLeft ℂ_[p] (AlexanderSpanierDeRhamCochain.fn (fr a d ε))
theorem pair_eq (φ) : G.pair a d φ = G.cl fun ε => AlexanderSpanierDeRhamCochain.fn (fr a d ε) * φ := rfl
def int (a d : Hol (LegDisc Λ J)) : MultilinearMap ℂ_[p] (fun _ : J => Option J → K → ℂ_[p]) H :=
  (G.pair a d).compMultilinearMap (beta.compLinearMap fun j => (exists_lin Λ j).choose)
theorem exists_int (s0 : 0 < s) (h : ∀ j, IsContour s (Ψ j)) : ∃ ρ : J → Sp Λ J → ℂ_[p], (∀ j, Univ True j (Ψ j) (ρ j)) ∧ ∀ a d, G.int a d Ψ = G.pair a d (beta ρ) :=
  ⟨_, fun j => (exists_lin Λ j).choose_spec s s0 _ (h j), fun _ _ => rfl⟩

theorem pair_flag (h : Flag b Ψ ρ) (h' : ∀ j, Univ b j (Ψ j) (ρ' j)) (hd : ∀ x ∈ spec _, (∀ j, Free b x j) → x d ≠ 0) : G.pair a d (beta ρ) = G.pair a d (beta ρ') := by
  have e := beta.map_sub_map_piecewise ρ ρ' .univ
  simp only [Finset.piecewise_univ, Finset.mem_univ, true_imp_iff] at e
  rw [← sub_eq_zero, ← map_sub, e, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  generalize q : (fun j => if j < k then ρ j else if k = j then ρ j - ρ' j else ρ' j) = τ
  have lo {j} (l : j < k) : τ j = ρ j := by simp [← q, l]
  have hi {j} (l : k < j) : τ j = ρ' j := by simp [← q, l.not_gt, l.ne]
  have mid : Fits b k (fun x => (∀ i < k, x ∈ sing (ρ i)) ∧ ∀ i < k, Free b x i) (fun a u => Ψ k a u - Ψ k a u) (τ k) := by
    rw [show τ k = ρ k - ρ' k by simp [← q]]
    exact Fits.map₂ ⟨(h k).1, (h k).2, fun x m y => (h k).3 x m y.1⟩ ⟨(h' k).1, (h' k).2, fun x m y => (h' k).3 x m y.2⟩ (· - ·) (sub_zero 0)
  have all (j) : (Set.range (τ j)).Finite ∧ Tame j (tsupport (τ j)) := by
    rcases lt_trichotomy j k with l | rfl | l
    exacts [lo l ▸ ⟨(h j).1, (h j).2⟩, ⟨mid.1, mid.2⟩, hi l ▸ ⟨(h' j).1, (h' j).2⟩]
  let C (i) := if i = k then tsupport (τ i) else sing (τ i)
  have cpt := isCompact_tame (C := C) (fun j => by unfold C; split_ifs; exacts [isClosed_tsupport _, isClosed_sing])
    fun j => (all j).2.sub (by unfold C; split_ifs; exacts [le_rfl, sing_le])
  have free : ∀ x ∈ {x ∈ spec _ | ∀ j, x ∈ C j}, ∀ j, Free b x j := fun x m j => WellFoundedLT.induction j fun j ih => by
    have early (i) (l : i < k) : x ∈ sing (ρ i) := by simpa only [C, l.ne, if_false, lo l] using m.2 i
    rcases lt_trichotomy j k with l | rfl | l
    · exact (h j).free m.1 (fun i n => early i (n.trans l)) (early j l)
    · exact fun a u e => notMem_tsupport_iff_eventuallyEq.2 ((mid.ends x m.1 ⟨early, ih⟩ a u e).mono fun _ h => h.trans (sub_self _)) (by simpa only [C, if_true] using m.2 j)
    · exact (h' j).free m.1 ih (by simpa only [C, l.ne', if_false, hi l] using m.2 j)
  obtain ⟨c, dg, reg, e, n⟩ := beta_prim (fun j => (all j).1) k
  rw [← e, pair_eq]
  exact norm_le_zero_iff.1 <| le_of_forall_gt_imp_ge_of_dense fun B B0 => And.right <| G.le B B0 _ <| (val_fr cpt fun x m => hd x m.1 (free x m)).mono fun ε v =>
    exact_fn_D dg reg (fun x m => apart_of_free m.1 (free x m)) cpt (fun x m k => (not_forall.1 (not_and.1 k m.1.1)).elim (n x)) (fun x m => (v x m a).isAnalytic_of_value)
      fun x m => (mul_pos B0 (G.pos x m.1)).le
theorem int_flag (s0 : 0 < s) (h : ∀ j, IsContour s (Ψ j)) (f : Flag True Ψ ρ) (hd : Den d) : G.int a d Ψ = G.pair a d (beta ρ) := by
  obtain ⟨ρ', u, e⟩ := G.exists_int s0 h
  rw [e, G.pair_flag f u fun x m k => hd x m fun j => (k j).off m trivial]
theorem int_regular (s0 : 0 < s) (h : ∀ j, IsContour s (Ψ j)) {j} (z : ∀ i, Ψ j (some i) = 0) (hd : ∀ x ∈ NonzeroLegsLocus Λ J, x d ≠ 0) : G.int a d Ψ = 0 := by
  obtain ⟨ρ, u, e⟩ := G.exists_int s0 h
  choose g gu _ using fun j => exists_univ Λ j False s0 (h j)
  rw [e, G.pair_flag (b := False) (ρ' := Function.update g j 0) (Flag.of_univ u).weak ?_ fun x m k => hd x (apart_of_free m k).1, MultilinearMap.map_update_zero, map_zero]
  refine (Function.forall_update_iff g fun j => Univ False j (Ψ j)).2 ⟨⟨Set.finite_range_const, .of_forall (by simp), ?_⟩, fun i _ => gu i⟩
  rintro x - - (_ | i) u e
  · simp [e.1.resolve_left id, ← (h j).small (some j) 0 (by simpa using s0.le), z]
  · simp [z]

theorem exists_wt' (h : IsCompact C) (le : C ⊆ NonzeroLegsLocus Λ J) (M : ℝ) : ∃ c > 0, ∀ x ∈ C, M < c * G.wt x := by
  obtain ⟨m, m0, l⟩ := exists_small (eventually_low h (G.cont.mono le) fun x m => G.pos x (le m))
  obtain ⟨c, c0, k⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const m0).eventually_gt_atTop M)).exists
  exact ⟨c, c0, fun x m => k.trans (mul_lt_mul_of_pos_left (l x m) c0)⟩
theorem exists_wt (h : IsBox C) (M : ℝ) : ∃ c > 0, ∀ x ∈ C, M < c * G.wt x := G.exists_wt' h.compact h.legged M
section
variable (f : Flag True Ψ ρ) (M0 : 0 ≤ M) (bd : ∀ j y, ‖ρ j y‖ ≤ M) (c0 : 0 < c) (w : ∀ x ∈ supp ρ, M ^ Fintype.card J < c * G.wt x) (B0 : 0 < B)
include f M0 bd c0 w B0
theorem le_beta {φ : ℝ → AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ J))} (dg : ∀ ε, φ ε ∈ deRhamComplex.deg (Fintype.card J))
    (h : ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ spec _, ∃ E, Wall.germ x (φ ε) = Wall.germ x (AlexanderSpanierDeRhamCochain.fn E * beta ρ) ∧ (x ∈ supp ρ → ∃ v, PerfectoidKunneth.Val x E v ∧ ‖v‖ ≤ B)) :
    φ ∈ G.fin ∧ ‖G.cl φ‖ ≤ c * B := G.le _ (mul_pos c0 B0) _ <| h.mono fun ε h => exact_of_small (dg ε) fun x m => by
  obtain ⟨E, e, h⟩ := h x m.1.1
  rw [← sub_add_cancel (φ ε) (AlexanderSpanierDeRhamCochain.fn E * beta ρ)]
  refine add_mem (AlexanderSpanierDeRhamCochain.small_of_null (Wall.germ_eq.1 e)) ?_
  by_cases k : x ∈ supp ρ
  · obtain ⟨v, hv, l⟩ := h k
    exact small_fn_beta M0 bd hv ((mul_lt_mul' l (w x k) (pow_nonneg M0 _) B0).trans_eq (by ring))
  · exact AlexanderSpanierDeRhamCochain.small_of_null (AlexanderSpanierDeRhamCochain.mul_null _ (beta_null (not_and.1 k m.1.1)))
theorem le_sum (s0 : 0 < s) (h : ∀ j, IsContour s (Ψ j)) {ι : Type} [Fintype ι] (k : ι → ℂ_[p]) (a d : ι → Hol (LegDisc Λ J)) (hd : ∀ i, Den (d i))
    (l : ∀ x ∈ supp ρ, ‖∑ i, k i • (x.ev (a i) / x.ev (d i))‖ ≤ B) : ‖∑ i, k i • G.int (a i) (d i) Ψ‖ ≤ c * B := by
  refine le_trans (congrArg norm ?_).le (G.le_beta f M0 bd c0 w B0 (fun ε => deg_fn_mul (∑ i, k i • fr (a i) (d i) ε) (beta_deg fun j => (f j).fin)) ?_).2
  · simp only [G.int_flag s0 h f (hd _), pair_eq, ← G.cl.map_smul, ← map_sum]
    refine congrArg _ (funext fun ε => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
  · filter_upwards [eventually_all.2 fun i => val_fr f.compact (f.isBox.den (hd i))] with ε v x _
    exact ⟨_, rfl, fun m => ⟨_, .sum fun i _ => val_smul _ (v i x m _), l x m⟩⟩
end

theorem int_expand {T : J → Type} [∀ j, Fintype (T j)] {b : ∀ j, T j → Option J → K → ℂ_[p]} {c : ∀ j, T j → ℂ_[p]} (e : ∀ j, Ψ j = ∑ t, c j t • b j t) :
    G.int a d Ψ = ∑ t : ∀ j, T j, (∏ j, c j (t j)) • G.int a d fun j => b j (t j) := by
  rw [funext e, MultilinearMap.map_sum]; simp only [MultilinearMap.map_smul_univ]

def pres (s : ℝ) (A : Set K) : Submodule ℂ_[p] ((Node Λ J → ℂ_[p]) × H) :=
  .span _ {z | ∃ a d Ψ, Den d ∧ (∀ j, IsContourOn s (Ψ j) A) ∧ z = (value a d Ψ, G.int a d Ψ)}
theorem mem_pres (a) (hd : Den d) (h : ∀ j, IsContourOn s (Ψ j) A) : (value a d Ψ, G.int a d Ψ) ∈ G.pres s A := Submodule.subset_span ⟨a, d, Ψ, hd, h, rfl⟩

theorem pres_le [IsUltrametricDist H] (s0 : 0 < s) (car : Carries s A C) (c0 : 0 < c) (w : ∀ x ∈ C, 1 < c * G.wt x) (B0 : 0 < B) {z} (hz : z ∈ G.pres s A)
    (l : ∀ x ∈ C, ∀ᶠ ω in comap pt (𝓝 x), (∀ j, ω.u j ∈ A) → ‖z.1 ω‖ ≤ B) : ‖z.2‖ ≤ c * (2 * B) := by
  obtain ⟨n, k, g, rfl⟩ := Submodule.mem_span_set'.1 hz
  choose a d Ψ hd on e using fun i => (g i).2
  choose T _ b q ind eq sum using fun j => exists_pure fun i => on i j
  simp only [e, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, Finset.sum_apply, Pi.smul_apply] at l ⊢
  simp only [fun a d i => G.int_expand (a := a) (d := d) (Ψ := Ψ i) (sum · i), Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => ?_
  obtain ⟨a', d', hd', E⟩ := exists_common .univ (fun i => k i * ∏ j, q j (t j) i) a hd
  obtain ⟨ρ, f, bd, sub⟩ := car.flag _ (fun j => ind j (t j)) {x | x ∈ NonzeroLegsLocus Λ J → 1 < c * G.wt x ∧ x d' ≠ 0 ∧ x a' / x d' < 2 * B} fun x m h => by
    choose par u ne h using h
    have At (j i) (e : par j = some i) : IsEndAt True x j (some i) (u j) := by simpa [e] using h j
    have d0 := (Pt.continuous_val d').continuousAt.eventually_ne (car.den hd' x m)
    have lim := ((Pt.continuous_val a').tendsto x).div ((Pt.continuous_val d').tendsto x) (car.den hd' x m)
    have : x a' / x d' ≤ B := le_of_tendsto_of_frequently lim <| (mem_closure_iff_frequently.1 (mem_closure_nodes (car.le m) At)).mp <| by
      have o : ∀ᶠ y in 𝓝 x, ∀ j, Off y j := eventually_all.2 fun j => eventually_all.2 fun σ =>
        (Pt.continuous_val (legAt Λ j (lE Λ σ))).continuousAt.eventually_ne (car.off x m j σ)
      filter_upwards [eventually_comap.1 (l x m), d0, o]
      rintro _ l d0 o ⟨y, hy, rfl⟩
      refine le_trans (le_of_eq ((norm_div (Hol.ev _ y a') (Hol.ev _ y d')).symm.trans ?_)) (l ⟨par, u, y, fun j σ => by simpa only [leg_cpt, l_cpt, norm_ne_zero_iff] using o j σ,
        fun j i e => (At j i e).1, fun j i e _ => hy j i e⟩ rfl fun j => (ind j _).1.2 _ _ (ne j))
      rw [← E (Hol.ev _ y) (norm_ne_zero_iff.1 d0)]
      simp only [value, fun j => eq j _ _ _ (ne j), smul_eq_mul, mul_assoc]
    filter_upwards [eventually_nhdsWithin_iff.1 ((Tendsto.const_mul c (G.cont x (car.legged m))).eventually_const_lt (w x m)), d0,
      lim.eventually_lt_const (this.trans_lt (lt_two_mul_self B0))] with y a b c m using ⟨a m, b, c⟩
  replace sub (x) (m : x ∈ supp ρ) := sub m (f.isBox.legged m)
  refine G.le_sum f zero_le_one bd c0 (fun x m => (one_pow _).trans_lt (sub x m).1) (by positivity) s0 (fun j => (ind j _).1.1) _ a d hd fun x m => ?_
  rw [E x.ev (mt x.ev_eq_zero.1 (sub x m).2.1), norm_div, x.norm_ev, x.norm_ev]; exact (sub x m).2.2.le

theorem div_near {L : Type} [NormedField L] {a d a' d' : L} {m ε : ℝ} (e0 : 0 < ε) (em : ε < m / 2) (hd : m < ‖d‖) (ha : ‖a‖ ≤ M) (h : ‖a - a'‖ ≤ ε) (k : ‖d - d'‖ ≤ ε) :
    d' ≠ 0 ∧ ‖a / d - a' / d'‖ ≤ (ε + M / m * ε) / (m / 2) := by
  have m0 : 0 < m := by linarith
  have l : m / 2 < ‖d'‖ := by linarith [norm_sub_norm_le d d']
  have d0 := norm_pos_iff.1 (m0.trans hd)
  have d0' := norm_pos_iff.1 ((half_pos m0).trans l)
  have M0 := (norm_nonneg a).trans ha
  rw [show a / d - a' / d' = (a - a' - a / d * (d - d')) / d' by field_simp; ring, norm_div]
  exact ⟨d0', div_le_div₀ (by positivity) (norm_sub_le_of_le h (by rw [norm_mul, norm_div]; gcongr)) (half_pos m0) l.le⟩

theorem exists_countable : ∃ X : Set H, X.Countable ∧ ∀ S : Submodule ℂ_[p] H, IsClosed (S : Set H) → X ⊆ S → ∀ s > 0, G.pres s .univ ≤ S.comap (.snd _ _ _) := by
  obtain ⟨D, cD, hD⟩ := exists_dense (LegDisc Λ J)
  refine ⟨_, ((cD.prod cD).prod (Set.countable_pi fun _ : J => countable_pure)).image fun z => G.int z.1.1 z.1.2 z.2, fun S cl le s s0 => Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, d, Ψ, hd, on, rfl⟩
  choose T _ b q ind _ sum using fun j => exists_pure fun _ : Unit => on j
  show G.int a d Ψ ∈ S
  rw [G.int_expand (sum · ())]
  refine sum_mem fun t _ => S.smul_mem _ (cl.closure_subset (Metric.mem_closure_iff.2 fun δ δ0 => ?_))
  obtain ⟨ρ, u, e⟩ := G.exists_int s0 fun j => (ind j (t j)).1.1
  have f := Flag.of_univ u
  obtain ⟨M, M0, bd⟩ := exists_bdd fun j => (f j).fin
  obtain ⟨c, c0, w⟩ := G.exists_wt f.isBox (M ^ Fintype.card J)
  obtain ⟨m, m0, lo⟩ := f.isBox.low hd
  obtain ⟨N, N0, up⟩ := (f.compact.bddAbove_image (Pt.continuous_val a).continuousOn).exists_ge 0
  obtain ⟨r, hr, sub⟩ := PerfectoidCovers.exists_rad (PerfectoidCovers.eventually_ball f.isBox.le f.compact)
  obtain ⟨ε, ε0, εm, εδ⟩ := ((eventually_lt_nhds (half_pos m0)).and
    ((Continuous.tendsto' (f := fun ε : ℝ => c * ((ε + N / m * ε) / (m / 2))) (by fun_prop) 0 0 (by simp)).eventually_lt_const δ0)).exists_gt
  obtain ⟨a', ma, ha⟩ := hD a r hr.2 ε ε0
  obtain ⟨d', md, hd'⟩ := hD d r hr.2 ε ε0
  have key (x) (k : x ∈ supp ρ) := div_near (M := N) (a := x.ev a) (d := x.ev d) (a' := x.ev a') (d' := x.ev d') ε0 εm (by simpa using lo x k) (by simpa using up _ ⟨x, k, rfl⟩)
    (by rw [← map_sub, x.norm_ev]; exact ha x (sub k)) (by rw [← map_sub, x.norm_ev]; exact hd' x (sub k))
  refine ⟨_, le ⟨((a', d'), fun j => b j (t j)), ⟨⟨ma, md⟩, fun j => ⟨s, ind j _⟩⟩, rfl⟩, lt_of_le_of_lt ?_ εδ⟩
  simp only [e, dist_eq_norm, pair_eq, ← map_sub]
  have dg (E) := deg_fn_mul E (beta_deg fun j => (f j).fin)
  refine (G.le_beta f M0 bd c0 w (by positivity) (fun _ => sub_mem (dg _) (dg _)) ?_).2
  filter_upwards [val_fr f.compact (f.isBox.den hd), val_fr f.compact fun x k => mt x.ev_eq_zero.2 (key x k).1] with η v v' x _
  exact ⟨fr a d η - fr a' d' η, by rw [map_sub AlexanderSpanierDeRhamCochain.fn, sub_mul], fun k => ⟨_, (v x k a).sub (v' x k a'), (key x k).2⟩⟩
end Gauge
end ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
