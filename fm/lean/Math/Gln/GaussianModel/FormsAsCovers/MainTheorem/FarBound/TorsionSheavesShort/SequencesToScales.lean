import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LinePushforward
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.SizeOneMultiples

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Fibres Summit.Boundary Layers Joint
open Real (exp exp_pos)
open Transport (IsFine HasModulus cost cost_twist_constant_pos Dom)
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} {s : ℝ}
  {mid : P → P}

theorem product_eq {H H' : (convex P).Convex} (π : Deg H →ₗ[ℝ] Deg H') (eq : ∀ g, (π g).1 = g.1) {ι : Type} {k : List ι} {θ : ι → ℕ → Tests.Poly P}
    (vars : ∀ x ∈ k, ∀ j, ∀ u ∈ (θ x j).vars, u ∈ Deg H) (F) : Scales.product d H k θ (F ∘ π) = Scales.product d H' k θ F := by
  suffices ∀ c, (k.map fun i => limit H c (θ i)).prod (F ∘ π) = (k.map fun i => limit H' c (θ i)).prod F ∘ π from (congrFun (this _) 0).trans (congrArg _ π.map_zero)
  intro c
  induction k with
  | nil => rfl
  | cons x k old =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 vars
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, old rest]
    generalize (k.map fun i => limit H' c (θ i)).prod F = F
    refine funext fun g => congrArg exists_linearLimit.choose (funext fun j => ?_)
    have e := congrFun (derive_pull (σ := id) π eq c (first j) (F <| · + π g)) 0
    rw [show MvPolynomial.rename (· ∘ id) (θ x j) = θ x j from MvPolynomial.rename_id_apply _, Function.comp_apply, map_zero] at e
    exact .trans (congrArg (derive H c (θ x j) · 0) (funext fun a => congrArg F (map_add π a g))) e

theorem Rig.eventually_vars (ρ : Rig w s) (c) : ∀ᶠ H in polars P, ∀ x ∈ ρ.lineTestList c, ∀ j, ∀ u ∈ (x.θ j).vars, u ∈ Deg H :=
  (List.finite_toSet _).eventually_all.2 fun x m => eventually_countable_forall.2 fun j => polars_vars <| by
    obtain m | m := List.mem_append.1 m <;> obtain ⟨y, k, rfl⟩ := List.mem_pmap.1 m
    · exact MvPolynomial.X_mem_supported.2 (unit_div (ρ.long y k).1)
    have h := ρ.serves y.1 (c.eq ▸ List.mem_map_of_mem k) y.2
    rw [Scales.Source.Serves.theta_eq_poly_point]
    exact ((ρ.source y.2).valid.pull h.pulls).poly (Exact.point_div (Exact.div_of_concave ρ.b.concave) h.unit) (fun _ => le_max_right ..) j

omit [NeZero d] in
theorem mem_deg_of_le {H : (convex P).Convex} (h : Deg H) {u} (c : IsConvex u) (le : IsConvex (h.1 - u)) : u ∈ Deg H := let ⟨t, x, y⟩ := h.2
  ⟨t, (((IsConvex.add x y).const_mul one_half_pos.le).add c).congr fun _ => by dsimp; ring, (IsConvex.add y le).congr fun _ => sub_add_sub_cancel ..⟩

theorem error_nonneg {b : Scales.Band P} (n) : ∀ x : Scales.Point b, 0 ≤ error n x
  | .finite .. => le_rfl
  | .ball _ _ good _ => by have := good.nonneg; have := b.one_le; unfold error Scales.Band.error; positivity

variable (X) in
set_option maxHeartbeats 800000 in
theorem exists_abs_global_chi_le (K o : ℝ) : ∃ J ≥ (1 : ℝ), ∃ A > (0 : ℝ), ∀ ⦃H Z : (convex P).Convex⦄ ⦃W D a b⦄ ⦃k : List (Scales.LinePolynomialData d b)⦄, X.IsBig H.1 → 0 ≤ Z.1 →
    (∀ z ∈ insert W D, 0 ≤ z) → (∀ x ∈ k, ∀ j, ∀ u ∈ (x.θ j).vars, u ∈ Deg H) → (∀ E : Sequence X H.1 Z.1 W D K, ∃ i, |E.value k o i| ≤ a) → ∀ ⦃ω⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) →
      ∀ᶠ n : ℕ in atTop, ∀ ⦃H' : (convex P).Convex⦄ ⦃h : Deg H'⦄ ⦃Y : X.Over⦄ ⦃E : Y.Cx H'⦄, ∀ m > 0, IsConvex (h.1 - J • (H.1 + (4 ^ n : ℝ) • Z.1)) →
        IsFine (insert ((4 ^ n : ℝ) • W) D) h E → HasModulus h ω m E → (4 ^ n) ^ k.length * |Scales.global k H' E.obj.chi| ≤ A * m * a := by
  obtain ⟨K', one, unit⟩ := ((eventually_ge_atTop 1).and (Robustness.Covers.exists_size_one X K)).exists
  have := cost_twist_constant_pos d |o|; have := cost_twist_constant_pos d d
  have J1 : 1 ≤ K' + |o| := le_add_of_le_of_nonneg one (abs_nonneg o)
  refine ⟨_, J1, cost d |o| * ((d + 1) * cost d d), by positivity, fun H Z W D a b k big Z0 nonneg vars bound ω lim => ?_⟩
  have late : ∀ᶠ n : ℕ in atTop, ∀ (h : (convex P).Convex) (Y : X.Over) (E : Y.Cx h), h.1 = H.1 + (4 ^ n : ℝ) • Z.1 → X.IsBig h.1 →
      IsFine (insert ((4 ^ n : ℝ) • W) D) (K • (convex P).polar h) E → HasModulus ((convex P).polar h) (Robustness.Covers.modulus d (pushed d d ω) 1) 1 E →
        |(4 ^ n) ^ k.length * Scales.global k h fun g => E.obj.chi (g + o • (convex P).polar h)| ≤ a := by
    by_contra! no
    choose n late h Y E eq big fine mod lt using frequently_atTop.1 no
    exact (bound ⟨n, h, Y, E, _, late, eq, big, Robustness.Covers.tendsto_modulus (tendsto_pushed lim d d) d 1, fine, mod⟩).elim fun i => (lt i).not_ge
  refine late.mono fun n late H' h' Y E m m0 more fine mod => ?_
  have cZ : IsConvex ((4 ^ n : ℝ) • Z.1) := Divisors.smul_mem (by positivity) Z.2
  obtain ⟨h, eq⟩ : ∃ h : (convex P).Convex, h.1 = H.1 + (4 ^ n : ℝ) • Z.1 := ⟨⟨_, Divisors.add_mem H.2 cZ⟩, rfl⟩
  rw [← eq] at more
  have le : H.1 ≤ h.1 := (le_add_of_nonneg_right (smul_nonneg (by positivity) Z0)).trans eq.ge
  replace big : X.IsBig h.1 := ⟨h.2, big.nonneg.trans le, big.pos.trans_le ((Model.Effective.of_nonneg (X := X) (sub_nonneg.2 le)).vol_le H.2 h.2)⟩
  replace le : IsConvex (h'.1 - h.1) := (more.add (IsConvex.const_mul h.2 (sub_nonneg.2 J1))).congr fun _ => by dsimp; ring
  let p := (convex P).polar h
  obtain ⟨F, rows, good, -, tame⟩ := exists_image (H := h) (h := p) fine mod lim (.refl X) (mem_deg_of_le h' h.2 le) .polar le
  replace good := good (g := K' • p + |o| • p) (by rw [← add_smul]; exact more) fun _ => id
  have dom : Dom (((Model.Hom.refl X).under Y).all.rich h) (|o| • p) (-o • p) := .of_abs h.2 (abs_neg o).le
  obtain ⟨T, x, y, chi⟩ := unit (s := cost d |o| * ((d + 1) * cost d d * m)) (tendsto_pushed lim d d) big .polar
    (Set.forall_mem_insert.2 ((Set.forall_mem_insert.1 nonneg).imp_left (smul_nonneg (by positivity)))) (by positivity) (good.twisted dom)
    ⟨(Transport.size_tw h.2 dom F).trans (by grw [tame.size]), fun x i => (Transport.thin_tw h.2 dom _ _ F).trans (by rw [mul_assoc (cost d |o|)]; gcongr; exact tame.thin x i)⟩
  have back : F.obj.chi = (cost d |o| * ((d + 1) * cost d d * m)) • fun g => T.obj.chi (g + o • p) := funext fun g =>
    (congrArg _ (show g = g + o • p + -o • p by module)).trans (.trans (by simp [RamanujanBound.Axes.Large.chi]) (congrFun chi (g + o • p)))
  rw [← product_eq (d := d) (H := h) ((Model.Hom.refl X).isPull.deg (mem_deg_of_le h' h.2 le)) (fun _ => rfl)
    fun x m j u i => deg_le (mem_deg_of_le p H.2 (show IsConvex (h.1 - H.1) by rwa [eq, add_sub_cancel_left])) (vars x m j u i), ← rows, back, map_smul]
  grw [← late h _ T eq big x y]
  rw [smul_eq_mul, abs_mul, abs_mul (_ ^ _), abs_of_pos (a := cost d |o| * _) (by positivity), abs_of_pos (a := (_ ^ _ : ℝ)) (by positivity)]
  exact le_of_eq (by ring)

variable (w mid) in
def HasPoints : Prop := ∃ U, IsConvex U ∧ ∃ A ≥ 1, (∀ s : ℚ, OnPoints w s mid U A {majorant ∘ mid} 0) ∧ ∃ e : ℕ, ∀ᶠ s : ℚ in atTop, OnPoints w s mid U A ∅ (s ^ e * primeClassSize w s)

theorem OnPoints.limit {U A D} {a : ℝ} (middle : IsMiddle w mid) (A0 : 0 ≤ A) (a0 : 0 ≤ a) (h : ∀ ε > 0, ∃ b ≤ a + ε, OnPoints w s mid U A D b) :
    OnPoints w s mid U (Family.singleCutConstant d * A) D a := fun ρ c x true => by
  choose b le h using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  filter_upwards [eventually_countable_forall.2 fun n => h n ρ c true] with S h fixed heavy small ⟨t, fits⟩ W mW inside
  have one := Family.one_le_singleCutConstant (d := d); have := error_nonneg (ρ.lineTestList c).length x
  replace fits : ρ.Fits mid A S := ⟨t, (fits.add ((ρ.b.convex.1.add (middle.pulls ρ.b.convex.1)).const_mul (mul_nonneg (sub_nonneg.2 one) A0))).congr fun _ => by dsimp; ring⟩
  obtain ⟨y, y0, dom⟩ := (Family.eventually_dom (F := S.fits.family) (S.posPart mW) (half_pos (slight_pos d))).exists
  refine ⟨y, y0, fun ω lim ε ε0 => ?_⟩
  obtain ⟨n, tiny⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_mul_le (Family.singleCutConstant d * A) (half_pos ε0))).exists
  have deep : S.fits.family.Deep _ _ (Family.singleCutConstant d * (A * (a + 1 / (n + 1) + error (ρ.lineTestList c).length x))) :=
    Family.Small.deep (F := S.fits.family.ray (posPart_nonneg W) (S.posPart mW)) small (U := W) (c := y) ((h n fixed heavy small fits W mW inside).mono (by grw [le n])) (by positivity) ⟨y, rfl⟩
      (smul_nonneg y0.le (posPart_nonneg W)) le_rfl dom
  obtain ⟨ι, _, b, θ, k, sum, bound⟩ := deep lim _ (half_pos ε0)
  exact ⟨ι, ‹_›, b, θ, ⟨k.1, k.2, fun j => (k.3 j).trans (half_le_self ε0.le)⟩, sum.trans (half_le_self ε0.le), bound.mono fun _ bound _ _ fine =>
    (bound fine).trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [tiny]) (Transport.size_nonneg ..)) le_rfl)⟩

end FormsAsCovers.Summit.Far.Short
