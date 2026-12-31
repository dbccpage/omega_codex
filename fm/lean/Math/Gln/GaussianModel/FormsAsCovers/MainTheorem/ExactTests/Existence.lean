import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.ThickComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.ThickAlongDivisor

noncomputable section

namespace FormsAsCovers.Summit.Exact

open FormsAsCovers.Tests Sheaves Filter FormsAsCovers.Near
open FormsAsCovers.Infinity.True (Layered HasNormsOnClassAndDivisor)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open FormsAsCovers.Near.Copy (whole)

variable {P Q : Type} {κ κ' : TheoryConstantsCost} {T : Sheaves P} {C : ℕ}

instance : Preorder TheoryConstantsCost := .lift fun κ => (κ.C, κ.K, κ.layers)

instance : IsDirectedOrder TheoryConstantsCost := ⟨fun a b => ⟨⟨a.C ⊔ b.C, a.K ⊔ b.K, a.layers ⊔ b.layers, le_sup_of_le_left a.one_le, fun n => lt_sup_of_lt_left (a.pos n)⟩,
  ⟨le_sup_left, le_sup_left, le_sup_left⟩, le_sup_right, le_sup_right, le_sup_right⟩⟩

theorem built_raise {S a b M} (h : T.Built S a M) (l : a ≤ b) : Objects.Built { T.T with C } S b M := by
  induction h generalizing b with
  | zero z k => exact .zero z (k.trans l)
  | of q k => exact .of q (k.trans l)
  | ext t _ _ k x y => exact .ext t (x le_rfl) (y le_rfl) (k.trans l)

theorem mul_mass_le_pow_mul_mass_for_cost (l : T.C ≤ C) {R : ℝ} (one : 1 ≤ R) {M} : T.cost R * T.mass M ≤ (2 * R) ^ C * T.mass M :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) l) (T.mass_nonneg M)

abbrev raise (T : Sheaves P) (l : T.C ≤ C) : Sheaves P :=
  ⟨{ T.T with C }, T.one_le.trans l, T.nef, T.absorbs, T.rotate, T.mass_nonneg, T.mass_ext, T.ext_zero, T.kills_zero, T.kills_mono, T.kills_ext, T.kills_inf, T.twist_zero,
    T.twist_add, T.ext_twist, T.kills_twist, fun h M => (T.koszul h M).imp fun N ⟨e, z, t⟩ => ⟨e, Nat.le_induction (P := fun k _ => T.mass (N k) = 0) z (fun k _ z =>
      have q := T.thick_liesOn 0
      (q.ext₃ (t k) (q.twist _ (q.zero z)) (q.zero z)).mass_eq le_rfl) C l, t⟩,
    fun one a b e => (T.mass_twist one a b e).trans (mul_mass_le_pow_mul_mass_for_cost l one), T.ext_cone, T.kills_cone, T.cone_add, T.cone_twist, T.cone_comm, T.cone_ext,
    fun one z m d k => built_raise (T.cut one z m d k) (mul_mass_le_pow_mul_mass_for_cost l one), fun a b k => built_raise (T.layers a b k) (mul_mass_le_pow_mul_mass_for_cost l le_rfl), T.glue⟩

theorem isTest_raise {l : T.C ≤ C} {S c χ} : (raise T l).IsTest S c χ ↔ T.IsTest S c χ := ⟨fun t => ⟨t.1, t.2, t.3⟩, fun t => ⟨t.1, t.2, t.3⟩⟩

theorem op_raise (l : T.C ≤ C) {c χ} (t : T.IsTest (fun _ => True) c χ) (θ M) : (raise T l).op θ χ M = T.op θ χ M := by
  have one u : Ideal.Quotient.mkₐ ℝ T.triv ((raise T l).log u) = Ideal.Quotient.mkₐ ℝ T.triv (T.log u) := by
    have z : Ideal.Quotient.mkₐ ℝ T.triv (1 - T.shift (-u)) ^ (2 * T.C) = 0 := by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (pow_mem_triv _)
    change Ideal.Quotient.mkₐ ℝ T.triv ((1 - T.shift (-u)) * Polynomial.aeval (1 - T.shift (-u)) (exists_logPoly (2 * C)).choose) = _
    simp only [Sheaves.log, todd, map_mul, ← Polynomial.aeval_algHom_apply]
    exact neg_injective (((exists_logPoly _).choose_spec _ _ (pow_eq_zero_of_le (by omega) z)).symm.trans ((exists_logPoly _).choose_spec _ _ z))
  have all : MvPolynomial.aeval (S₁ := T.Ring) (raise T l).log θ - MvPolynomial.aeval T.log θ ∈ T.triv := Ideal.Quotient.eq.1 <|
    (MvPolynomial.comp_aeval_apply _ (Ideal.Quotient.mkₐ ℝ T.triv) θ).trans <|
      (congrArg (MvPolynomial.aeval · θ) (funext one)).trans (MvPolynomial.comp_aeval_apply _ (Ideal.Quotient.mkₐ ℝ T.triv) θ).symm
  have := IsThick.act_triv (T := T) thick_top all t.1 (M := M) trivial
  rw [map_sub] at this
  exact sub_eq_zero.1 this

theorem layered_raise (h : Layered T κ.K κ.layers) (le : κ ≤ κ') (l : T.C ≤ C) : Layered (raise T l) κ'.K κ'.layers := by
  have K : κ.K ≤ κ'.K := le.2.1
  have more {M} := mul_le_mul_of_nonneg_right K (T.mass_nonneg M)
  have dom {u} (d : T.Dom κ'.K⁻¹ u) := d.mono (inv_anti₀ (one_pos.trans_le κ.one_le) K)
  have kills {u N} (p : 0 ≤ u) (k : T.Kills (κ.K • u) N) : T.Kills (κ'.K • u) N := T.kills_mono k fun _ _ => mul_le_mul_of_nonneg_right K (p _)
  refine ⟨fun a b k => built_raise (h.thin a b k) more, fun {z A G M R} n nef p below two concavity a b c on => ?_⟩
  have L : κ.layers n ≤ κ'.layers n := le.2.2 n
  have := T.mass_nonneg M; have := T.mass_nonneg (T.cone (A ⊔ 0) M)
  have one := one_le_two.trans two
  obtain ⟨B, k, near⟩ := h.flat n nef p below two concavity (Objects.Dom.mono (T := T) a (inv_anti₀ (κ.pos n) L)) b c on
  refine ⟨B, ⟨fun p l d => (k.piece p l (dom d)).imp_right (.imp (kills p) (·.trans more)),
    fun p q e a b ⟨x, y, u, v⟩ => (k.split p q e (dom a) (dom b) ⟨x, y, u, v⟩).trans ?_, fun p q e a b ⟨x, y, u, v⟩ => (k.swap p q e (dom a) (dom b)
      ⟨x, y, fun m => u ⟨m.1, kills p m.2.1, kills q m.2.2⟩, fun m => v ⟨m.1, kills p m.2.1, kills q m.2.2⟩⟩).trans ?_⟩, fun φ a ⟨x, y, u, v⟩ => (near φ a ⟨x, y, u, v⟩).trans ?_⟩
  all_goals obtain ⟨_, _⟩ := y; dsimp only; gcongr

theorem Fit.le (f : Fit κ T) (le : κ ≤ κ') : T.C ≤ κ'.C := f.rules.const.trans_le le.1

theorem Fit.raise (f : Fit κ T) (le : κ ≤ κ') : Fit κ' (raise T (f.le le)) := by
  have K : κ.K ≤ κ'.K := le.2.1
  have r := f.rules
  have more {a M} (p : 0 ≤ a) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right K p) (T.mass_nonneg M)
  refine ⟨⟨rfl, κ'.one_le, fun a b h => (r.segre a b fun n l => h n (l.trans K)).trans
      (mul_le_mul_of_nonneg_right K ((T.mass_nonneg _).trans (h 0 (by simpa using zero_le_one.trans κ'.one_le)))), r.summand,
    fun p d k => built_raise (r.cut p d k) (mul_le_mul_of_nonneg_right K (T.mass_nonneg _)), fun p d n a t x y => (r.even p d n a t x y).trans (more a)⟩,
    fun e => ⟨(f.thick e).1, fun A M t c a x y on test p cover => ((f.thick e).2 x y on ⟨test.1, test.2, test.3⟩ p cover).trans (more p)⟩, layered_raise f.layered le _,
    fun G Z t M a b k n concavity p d pk pn pb test off on => (f.quiet concavity p d pk pn pb ⟨test.1, test.2, test.3⟩ off on).trans (mul_le_mul_of_nonneg_right K ?_),
    fun a b c d => have q := f.sub a b c d; ⟨⟨q.1.1, q.1.2, q.1.3, q.1.4⟩, q.cone, fun s one z m d k => built_raise (q.cut s one z m d k) (mul_mass_le_pow_mul_mass_for_cost (f.le le) one),
      fun s a b k => built_raise (q.layers s a b k) (mul_mass_le_pow_mul_mass_for_cost (f.le le) le_rfl), q.glue⟩,
    fun Z t M a b k n p d pk pn pb test off on => (f.calm p d pk pn pb ⟨test.1, test.2, test.3⟩ off on).trans (mul_le_mul_of_nonneg_right K ?_)⟩
  all_goals have := T.mass_nonneg M; have := T.mass_nonneg (T.cone ((k : ℝ)⁻¹ • Z) M); have := test.nonneg; positivity

variable [Divisors P] [Divisors Q] {ζ : Class P} {V : P → ℝ} {H Z : P × ℝ → ℝ} {m : ℕ} {B : ℝ}

theorem Class.IsExact.lower (h : ζ.IsExact V H Z κ' m B) (le : κ ≤ κ') : ζ.IsExact V H Z κ m B := fun Y _ σ p => by
  obtain ⟨s, sub, count, k⟩ := Space.exists_countable_of_eventually_rich (h Y σ p)
  filter_upwards [(eventually_countable_ball count).2 fun _ m => Space.eventually_nef (sub m)] with T rich f R a b N c d
  exact Eventually.mono (k (raise T (f.le le)) rich (f.raise le) R a b N c d) fun j n _ χ t M q => op_raise (f.le le) t _ M ▸ n (isTest_raise.2 t) q

theorem Class.IsThin.lower (h : ζ.IsThin V H Z κ') (le : κ ≤ κ') : ζ.IsThin V H Z κ := fun δ a R b ε c => by
  obtain ⟨A, pos, B, N₀, h⟩ := h δ a R b ε c
  refine ⟨A, pos, B, N₀, fun Y _ σ p => ?_⟩
  obtain ⟨s, sub, count, k⟩ := Space.exists_countable_of_eventually_rich (h Y σ p)
  filter_upwards [(eventually_countable_ball count).2 fun _ m => Space.eventually_nef (sub m)] with T rich f N a b c
  exact (k (raise T (f.le le)) rich (f.raise le) N a b c).mono fun j n χ t M q => op_raise (f.le le) t _ M ▸ n χ (isTest_raise.2 t) M q

variable {d : ℕ} [NeZero d] {X : Model Q d} {L : (convex Q).Convex} {u : Q → ℝ} {σ : Q → P × ℝ} {δ R N : ℝ}

variable (Q) in
def polarisations : Filter (convex Q).Convex := .countableGenerate ((fun u => {L | u ∈ Deg L}) '' {u | IsConvex u})

instance : CountableInterFilter (polarisations Q) := inferInstanceAs (CountableInterFilter (.countableGenerate _))

theorem eventually_deg (c : IsConvex u) : ∀ᶠ L in polarisations Q, u ∈ Deg L := CountableGenerateSets.basic ⟨u, c, rfl⟩

theorem exists_tiny {Φ : _ → Prop} (h : ∀ᶠ L in polarisations Q, Φ L) {η : ℝ} (pos : 0 < η) :
    ∃ H₀ : Q → ℝ, IsConvex H₀ ∧ H₀ ∈ Set.Icc 0 (η • majorant) ∧ ∀ L : (convex Q).Convex, ∀ c > (0 : ℝ), IsConvex (L.1 - c • H₀) → Φ L := by
  obtain ⟨S, sub, count, k⟩ := mem_countableGenerate_iff.1 h
  choose! u cu e using sub
  obtain ⟨U, cU, dom⟩ := Tests.exists_dominates (count.image u) (Set.forall_mem_image.2 cu)
  obtain ⟨M, le⟩ := Divisors.exists_le cU
  obtain ⟨t, pt, small⟩ := exists_pos_mul_lt pos (2 * |M|)
  have more : IsConvex (|M| • majorant : Q → ℝ) := Divisors.smul_mem (abs_nonneg M) Divisors.majorant_mem
  replace le p := abs_le.1 ((le p).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (majorant_pos p).le))
  refine ⟨t • (U + |M| • majorant), Divisors.smul_mem pt.le (Divisors.add_mem cU more), ⟨fun p => ?_, fun p => ?_⟩, fun L c pc above => k fun s m => e m ▸ ?_⟩
  · dsimp; nlinarith [le p]
  · dsimp; nlinarith [le p, majorant_pos p]
  obtain ⟨a, pa, dom⟩ := dom _ ⟨s, m, rfl⟩
  have sub : (a / (c * t)) • L.1 - @u s ∈ (convex Q).Convex :=
    ((above.const_mul (by positivity : 0 ≤ a / (c * t))).add (dom.add (more.const_mul pa.le))).congr fun p => by dsimp; field_simp; ring
  exact ⟨_, add_mem ((convex Q).Convex.smul_mem (by positivity) L.2) (cu m), sub⟩

def modelConstantsCost (d : ℕ) [NeZero d] : TheoryConstantsCost := (exists_fit_thickSheaves d 0).choose

open Classical in
def direction (L : (convex Q).Convex) : Deg L := if h : majorant ∈ Deg L then ⟨_, h⟩ else 0

theorem direction_nonneg : 0 ≤ (direction L).1 := by unfold direction; split; exacts [fun p => (majorant_pos p).le, le_rfl]

abbrev theory (Y : X.Over) (L : (convex Q).Convex) : Sheaves Q := thickSheaves Y.Cᵐᵒᵖ (Y.all.cox L) (Y.all.regular L) (direction L)

variable {Y : X.Over}

abbrev object {E : Y.Cx L} (h : Model.Over.IsThickComplex E) : (theory Y L).Ob := thickObject _ (h.along direction_nonneg)

theorem isTest_euler : (theory Y L).IsTest (fun _ => True) 1 fun M => (Cox.IsomorphismClass.out M.1).obj.chi 0 :=
  have t := Cox.isTest_chi (R := Y.Cᵐᵒᵖ) (Y.all.cox L) (Y.all.regular L) fun _ => True
  ⟨fun _ _ _ e => t.additive e, zero_le_one, fun {M} => t.le (M := M.1)⟩

theorem sub_mem_nef (p : 0 ≤ R) (c : IsConvex u) (h : IsConvex (R • L.1 - u)) : R • (theory Y L).H - u ∈ (theory Y L).Nef :=
  Y.all.nef_of_dom (u := R • L.1 - u) Y.Cᵐᵒᵖ p h (by simpa)

theorem polar_sub_mem (c : IsConvex u) (h : IsConvex (L.1 - u)) : (theory Y L).H - u ∈ (theory Y L).Nef := by
  simpa only [one_smul] using sub_mem_nef (Y := Y) (L := L) zero_le_one c (by rwa [one_smul])

theorem eventually_true {Φ : _ → Prop} (h : ∀ᶠ T in (whole Q).rich, Fit (modelConstantsCost d) T → Φ T) : ∀ᶠ L in polarisations Q, ∀ {X : Model Q d} (Y : X.Over), Φ (theory Y L) := by
  obtain ⟨s, sub, count, k⟩ := Space.exists_countable_of_eventually_rich h
  filter_upwards [(eventually_countable_ball count).2 fun _ m => eventually_deg (sub m), eventually_deg Divisors.majorant_mem] with L rich big X Y
  refine k _ (fun u m => (Y.all.mem_nef L).2 ⟨sub m, rich u m⟩) ((exists_fit_thickSheaves d 0).choose_spec _ _ _ _ direction_nonneg fun g => ?_)
  obtain ⟨U, c, le⟩ := Model.exists_convex_ge g
  rw [show direction L = ⟨_, big⟩ by simp [direction, big]]
  exact (Divisors.exists_le c).imp fun M h p => (le p).trans (le_of_abs_le (h p))

def Class.IsExactAt (ζ : Class P) (V : P → ℝ) (H Z : P × ℝ → ℝ) (σ : Q → P × ℝ) (d m : ℕ) [NeZero d] (B : ℝ) (L : (convex Q).Convex) : Prop :=
  ∀ {X : Model Q d} (Y : X.Over), ∀ R ≥ (1 : ℝ), IsConvex (R • L.1 - H ∘ σ) → ∀ N ≥ (1 : ℝ), IsConvex (L.1 - N • Z ∘ σ) →
    (ζ.pull (σ · |>.1)).HasNorm (theory Y L) (point (V ∘ Prod.fst) Prod.snd ∘ σ) (B * R ^ (m + 1) / N)

variable (H Z σ δ R N) in
structure Affords (L : Q → ℝ) : Prop where
  large : ∀ θ ∈ ({1, δ} : Set ℝ), IsConvex (R • L - H ∘ thin θ ∘ σ) ∧ IsConvex (L - (θ * N) • Z ∘ thin θ ∘ σ)
  line : IsConvex (L - N • Near.Line.pt ∘ σ)

def Class.IsThinAt (ζ : Class P) (V : P → ℝ) (H Z : P × ℝ → ℝ) (σ : Q → P × ℝ) (d : ℕ) [NeZero d] (δ R ε A B N₀ : ℝ) (L : (convex Q).Convex) : Prop :=
  ∀ {X : Model Q d} (Y : X.Over), ∀ N ≥ N₀, Affords H Z σ δ R N L.1 →
    letI T := theory Y L
    letI t (θ : ℝ) (j : ℕ) := (θ * N) • (ζ.pull (σ · |>.1)).poly (point (V ∘ Prod.fst) Prod.snd ∘ thin θ ∘ σ) j
    ∀ᶠ j in atTop, ∀ χ, T.IsTest (fun _ => True) 1 χ → ∀ M, T.LiesOn ((δ • V ∘ Prod.fst - Near.Line.pt) ∘ σ) M →
      |T.op (t 1 j - t δ j) χ M| ≤ ε * T.mass M + B * T.mass (T.cone (A • Near.Line.pt ∘ σ) M)

theorem convex_pt : IsConvex (Near.Line.pt (P := P)) := Divisors.sup_mem (Divisors.unit_mem Infinity.True.unit_snd) (Divisors.unit_mem (zero_mem _))

section
variable (s : Pulls σ) (cH : IsConvex H) (cZ : IsConvex Z)
include s cH cZ

theorem exists_affords (pδ : 0 ≤ δ) (pR : 0 < R) (pN : 0 ≤ N) :
    letI U := R⁻¹ • (H ∘ thin 1 ∘ σ + H ∘ thin δ ∘ σ) + N • (Z ∘ thin 1 ∘ σ + δ • Z ∘ thin δ ∘ σ + Near.Line.pt ∘ σ)
    IsConvex U ∧ ∀ H₀, IsConvex H₀ → Affords H Z σ δ R N (H₀ + U) := by
  have a θ := ((pulls_thin θ).comp s cH).const_mul (inv_pos.2 pR).le
  have b := ((pulls_thin 1).comp s cZ).const_mul pN
  have c := ((pulls_thin δ).comp s cZ).const_mul (mul_nonneg pδ pN)
  have e := (s convex_pt).const_mul pN
  refine ⟨(((a 1).add (a δ)).add ((b.add c).add e)).congr fun _ => by dsimp; ring, fun H₀ h => ?_⟩
  have f := h.add ((a 1).add (a δ)); have g := h.add ((b.add c).add e)
  refine ⟨Set.forall_mem_insert.2 ⟨⟨((g.add (a δ)).const_mul pR.le).congr ?_, (f.add (c.add e)).congr ?_⟩,
    forall_eq.2 ⟨((g.add (a 1)).const_mul pR.le).congr ?_, (f.add (b.add e)).congr ?_⟩⟩, (f.add (b.add c)).congr ?_⟩
  all_goals intro p; dsimp; grind

theorem Class.IsExact.true (h : ζ.IsExact V H Z κ m B) (le : modelConstantsCost d ≤ κ) : ∀ᶠ L in polarisations Q, ζ.IsExactAt V H Z σ d m B L :=
  (eventually_true (h.lower le Q σ s)).mono fun _ k _ Y R a b N c e =>
    k Y R a (sub_mem_nef (zero_le_one.trans a) (s cH) b) N c (polar_sub_mem (Divisors.smul_mem (zero_le_one.trans c) (s cZ)) e)

theorem Class.IsThin.true (h : ζ.IsThin V H Z κ) (le : modelConstantsCost d ≤ κ) (o : δ ∈ Set.Ioc 0 1) (one : 1 ≤ R) {ε} (pos : 0 < ε) :
    ∃ A > 0, ∃ B N₀, ∀ᶠ L in polarisations Q, ζ.IsThinAt V H Z σ d δ R ε A B N₀ L := by
  obtain ⟨A, pA, B, N₀, h⟩ := h.lower le δ o R one ε pos
  refine ⟨A, pA, B, max N₀ 1, (eventually_true (h Q σ s)).mono fun L k _ Y N big f => ?_⟩
  have pN : 0 < N := one_pos.trans_le (le_of_max_le_right big)
  have p := (inv_pos.2 pN).le
  have sub := sub_mem_nef (Y := Y) (L := L) p (s convex_pt) ((f.line.const_mul p).congr fun _ => by dsimp; field_simp)
  refine k Y N (le_of_max_le_left big) (fun θ m => ⟨sub_mem_nef (zero_le_one.trans one) ((pulls_thin θ).comp s cH) (f.large θ m).1,
    polar_sub_mem (Divisors.smul_mem (mul_nonneg (by rcases m with rfl | rfl; exacts [zero_le_one, o.1.le]) pN.le) ((pulls_thin θ).comp s cZ)) (f.large θ m).2⟩) ⟨?_, sub⟩
  exact add_mem ((theory Y L).Nef.smul_mem p (theory Y L).nef) (Y.all.nef_of_dom Y.Cᵐᵒᵖ p (s convex_pt) ((Y.all.mem_nef L).1 sub).1)

end

namespace Suite
open NumberField Grand
variable {n N o k : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {J : Type} {pr : P → Graph.Pair n} {ε : ℝ} {F : J → Tests.Global.Lattices n N → ℝ}

theorem exists_true [Countable J] {A : TubeFamily N pr ε} (S : Suite A V F o κ) (le : modelConstantsCost d ≤ κ) (s : Pulls σ) {Δ : Set ℝ} (count : Δ.Countable) (sub : Δ ⊆ .Ioc 0 1) {η : ℝ} (pos : 0 < η) :
    ∃ H₀ : Q → ℝ, IsConvex H₀ ∧ H₀ ∈ Set.Icc 0 (η • majorant) ∧
      letI above := {L : (Summit.convex Q).Convex | ∃ c > (0 : ℝ), IsConvex (L.1 - c • H₀)}
      (∀ L ∈ above, ∀ {X : Model Q d} (Y : X.Over), Fit (modelConstantsCost d) (theory Y L)) ∧ ∀ a, (∀ L ∈ above, (S.ζ a).IsExactAt V S.H S.Z σ d (frank n - 1) S.B L) ∧
        ∀ δ ∈ Δ, ∀ R e : ℕ, ∃ A > 0, ∃ B N₀, ∀ L ∈ above, (S.ζ a).IsThinAt V S.H S.Z σ d δ (R + 1) (e + 1)⁻¹ A B N₀ L := by
  have cZ : IsConvex S.Z := (S.dominates _ (.inl rfl)).convex
  have := count.to_subtype
  choose C pC B N₀ h using fun i : J × Δ × ℕ × ℕ =>
    (S.thin i.1).true s S.convex cZ le (sub i.2.1.2) (R := i.2.2.1 + 1) (by simp) (ε := (i.2.2.2 + 1 : ℝ)⁻¹) (by positivity)
  obtain ⟨H₀, c, small, k⟩ := exists_tiny ((eventually_true (d := d) (.of_forall fun _ => id)).and
    ((eventually_countable_forall.2 fun a => (S.exact a).true s S.convex cZ le).and (eventually_countable_forall.2 h))) pos
  exact ⟨H₀, c, small, fun L ⟨c, p, l⟩ => (k L c p l).1, fun a => ⟨fun L ⟨c, p, l⟩ => (k L c p l).2.1 a,
    fun δ m R e => ⟨_, pC (a, ⟨δ, m⟩, R, e), _, _, fun L ⟨c, p, l⟩ => (k L c p l).2.2 (a, ⟨δ, m⟩, R, e)⟩⟩⟩

theorem exists_common {A : TubeFamily N (moved k pr) ε} {V} (S : Suite A V F o κ) {I : Type} (l : I → ℝ) {w : I → ℝ} (pos : ∀ i, 0 < w i) (sum : Summable fun i => (w i)⁻¹) :
    ∃ U : P × ℝ → ℝ, IsConvex U ∧ ∀ i, IsConvex ((w i * Real.exp |l i| ^ k) • U - S.H ∘ Prod.map (place k (l i)) id) := by
  obtain ⟨M, le⟩ := S.exists_size
  obtain ⟨U, c, h⟩ := Infinity.Polar.eventually_weights (S := fun i => (|M| + 1) * Real.exp |l i| ^ k) (fun i => (pulls_place (l i)).map S.convex) (fun i x => (le (l i) x.1 x.2).trans <| by
    have := majorant_pos x.1
    have one := le_mul_of_one_le_left (abs_nonneg x.2) (one_le_pow₀ (n := k) (Real.one_le_exp (abs_nonneg (l i))))
    change _ ≤ _ * (majorant x.1 + |x.2|)
    rw [mul_assoc]; gcongr; exacts [by linarith [le_abs_self M], by linarith]) (fun _ => by positivity) pos sum
  exact ⟨(|M| + 1) • U, c.const_mul (by positivity), fun i => (h U (by simpa using! IsConvex.of_unit (zero_mem _)) i).congr fun _ => by dsimp; ring⟩

end Suite
end FormsAsCovers.Summit.Exact
