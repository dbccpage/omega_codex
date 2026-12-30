import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.PowerSeriesIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.NilpotentPart

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]
section
variable {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)}
theorem isValueCombination_of_sum_eval {I : Type} [Fintype I] {b : X.PP t Bᶜ → ℂ_[p]} (a : I → ℂ_[p]) (G : I → X.Ω) (h : ∀ V : X.PP t Bᶜ, (∀ i, G i ∈ V.1) ∧ b V = ∑ i, a i * X.ev V (G i)) : IsSumOfFunctionValues X t B b :=
  ⟨_, a ∘ (Fintype.equivFin I).symm, G ∘ (Fintype.equivFin I).symm, fun V => ⟨fun _ => (h V).1 _,
    (h V).2.trans ((Fintype.equivFin I).symm.sum_comp fun i => a i * X.ev V (G i)).symm⟩⟩
theorem isValueCombination_mvPolynomial_eval {I : Type} (y : X.PP t Bᶜ → I → ℂ_[p]) (h : ∀ j, IsSumOfFunctionValues X t B (y · j)) (q : MvPolynomial I ℂ_[p]) : IsSumOfFunctionValues X t B fun V => MvPolynomial.eval (y V) q := by
  induction q using MvPolynomial.induction_on with
  | C a => exact isValueCombination_of_sum_eval (fun _ : Unit => a) 1 fun V => ⟨fun _ => one_mem _, by simp [placeValue_one V.2.1, UniformSpace.Completion.coe_one]⟩
  | add f g hf hg =>
    obtain ⟨_, a, G, u⟩ := hf
    obtain ⟨_, a', G', u'⟩ := hg
    exact isValueCombination_of_sum_eval (Sum.elim a a') (Sum.elim G G') fun V => ⟨Sum.rec (u V).1 (u' V).1, by
      rw [map_add, Fintype.sum_sum_type]; exact congrArg₂ _ (u V).2 (u' V).2⟩
  | mul_X f j hf =>
    obtain ⟨_, a, G, u⟩ := hf
    obtain ⟨_, a', G', u'⟩ := h j
    refine isValueCombination_of_sum_eval (fun i : _ × _ => a i.1 * a' i.2) (fun i => G i.1 * G' i.2) fun V => ⟨fun i => mul_mem ((u V).1 _) ((u' V).1 _), ?_⟩
    rw [map_mul, MvPolynomial.eval_X, Fintype.sum_prod_type]
    refine (congrArg₂ _ (u V).2 (u' V).2).trans ((Finset.sum_mul_sum _ _ _ _).trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_))
    rw [place_ev_mul V.2.1 ((u V).1 _) ((u' V).1 _)]
    push_cast
    ring
end
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q}
theorem exists_isExponentialOnLine (hp : p ≠ 2) {l : Q → ℂ_[p]} (hl : IsBoundedHom O l) {ζ ψ : CharacterSpace₂ p O} (h : Tr ζ) {z : ℂ_[p]} (hz : ‖z‖ < (p : ℝ)⁻¹) (e : ∀ u ∈ O, ψ.1 u = ζ.1 u * exp (z * l u)) : ∃ n, IsExponentialOnLine l n z ψ := by
  obtain ⟨m, hm⟩ := h
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  refine ⟨m, hz.le.trans ((inv_le_one_of_one_le₀ p1).trans (one_le_pow₀ p1)), fun u hu => ?_⟩
  have := SurfaceGroupOuterActions.C.padic_exp_mul_intCast hp (p ^ (m + 2) : ℕ) (z := z * l u) (by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hl.2 u hu)).trans hz.le)
  rw [e u hu, mul_pow, pow_add, pow_mul, hm u hu, one_pow, one_mul, ← pow_add, ← zpow_natCast, ← this]
  congr 1
  push_cast
  ring
theorem germ_eq_zero_of_vanishing_off_zero (hp : p ≠ 2) {l : Q → ℂ_[p]} (hl : IsBoundedHom O l) {ζ : CharacterSpace₂ p O} (h : Tr ζ) {φ : CharacterSpace₂ p O → ℂ_[p]} {f} (g : IsGermAt l ζ φ f) (u : ∃! f, IsGermAt l ζ 0 f)
    (v : ∀ n z ψ, IsExponentialOnLine l n z ψ → z ≠ 0 → φ ψ = 0) : f = 0 := by
  obtain ⟨⟨M, b⟩, g⟩ := g
  have bx : Bd (p : ℝ)⁻¹ (p : ℝ)⁻¹ (PowerSeries.X : PowerSeries ℂ_[p]) := fun k => by
    rw [PowerSeries.coeff_X]
    split_ifs with c
    · simp [c]
    · simp
  refine (mul_eq_zero.1 (u.unique (y₁ := PowerSeries.X * f) ⟨⟨_, series_bounded_mul (by positivity) bx b⟩, fun z ψ hz e => ?_⟩
    ⟨⟨0, series_bounded_zero le_rfl⟩, fun z _ _ _ => (mp_zero z).symm⟩)).resolve_left PowerSeries.X_ne_zero
  obtain ⟨n, o⟩ := exists_isExponentialOnLine hp hl h hz e
  rw [mp_mul bx b hz, mp_X, ← g z ψ hz e]
  exact (mul_eq_zero.2 (or_iff_not_imp_left.2 (v n z ψ o))).symm
omit [Fact p.Prime] in
theorem isSurfaceMarking_cusp_mem {g n : ℕ} {a b : Fin g → Q} {y : Fin (n + 1) → Q} (h : IsSurfaceMarking p O a b y) (k) : y k ∈ O := by
  obtain ⟨⟨-, -, z, hz, -⟩, r⟩ := h
  have m : ∀ i, Fin.append (Fin.append a b) (y ∘ .succ) i ∈ O := fun i => hz i ▸ (z i).2
  have s : ∀ i : Fin n, y i.succ ∈ O := fun i => by simpa using m (.natAdd _ i)
  have ha : ∀ i, a i ∈ O := fun i => by simpa only [Fin.append_left] using m (.castAdd _ (.castAdd _ i))
  have hb : ∀ i, b i ∈ O := fun i => by simpa only [Fin.append_left, Fin.append_right] using m (.castAdd _ (.natAdd _ i))
  refine k.cases ?_ s
  rw [List.ofFn_succ, List.prod_cons] at r
  refine (mul_mem_cancel_right (list_prod_mem ?_)).1 ((mul_mem_cancel_left (list_prod_mem ?_)).1 (r ▸ one_mem O :))
  · simpa using s
  · rw [List.forall_mem_ofFn_iff]
    exact fun i => mul_mem (mul_mem (mul_mem (ha i) (hb i)) (inv_mem (ha i))) (inv_mem (hb i))
theorem k3_of (hP : CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (ri : RowsStatement) (mk : MarkingStatement) (cw : KernelDimension) (k2 : K2) : K3 := by
  obtain ⟨ec', wa, -, vn, cn, -, -, -, zz, -⟩ := hP
  intro p _ X hp Q _ _ _ _ _ _ A tg na cs
  obtain ⟨N₁, mk⟩ := mk p X hp Q A tg na cs
  obtain ⟨N₂, k2⟩ := k2 p X hp Q A tg na cs
  refine ⟨N₁ ⊓ N₂, fun O le r x ch r1 fr _ σ m km ky => ?_⟩
  obtain ⟨g, n, a, b, y, g3, gn, -, mc⟩ := mk O (le.trans inf_le_left) r x ch r1 fr
  replace k2 := k2 O (le.trans inf_le_right) r x ch r1 fr σ m
  obtain ⟨e1, -, ⟨l₀, hl₀, -⟩, e4, -⟩ := ec' p Q O r x hp r1 fr
  obtain ⟨w1, w2⟩ := wa p Q O r x hp r1 fr
  obtain ⟨-, i2, i3, i4⟩ := ri p X hp Q A O r x r1 fr
  have xO : ∀ i, x i ∈ O := fun i => let ⟨z, hz, _⟩ := fr.2.2; hz i ▸ (z i).2
  have inj : ∀ f : AnalyticFunctionAlgebra₂ p O, (∀ ζ, Tr ζ → f.1 ζ = 0) → f = 0 := fun f h => by
    by_contra c
    exact (cn p Q O r x hp r1 fr).2.1 ⟨f.1, f.2, fun e => c (Subtype.ext e), fun ζ t e => e (h ζ t)⟩
  let δ : AnalyticFunctionAlgebra₂ p O := ⟨fun ψ => ψ.1 (x 0) - 1, sub_mem (w1 (x 0)) (one_mem _)⟩
  have δ0 : δ ≠ 0 := fun e => by
    obtain ⟨ψ, h⟩ := (e1 fun _ => p + 1).1 fun _ => by
      rw [add_sub_cancel_right, mp_norm_p]
      exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
    have : ψ.1 (x 0) - 1 = 0 := congrFun (congrArg Subtype.val e) ψ
    rw [show ψ.1 (x 0) = p + 1 from congrFun h 0, add_sub_cancel_right, Nat.cast_eq_zero] at this
    exact (Fact.out : p.Prime).ne_zero this
  refine ⟨fun f h => inj f fun ζ t => h ⟨ζ, t⟩, fun ζ q h z => ?_, fun v h => ?_, δ, δ0, fun ζ h => ⟨fun y0 => ?_, fun S hS => ?_⟩⟩
  · refine congrFun ((zz p X hp A.t A.B A.mp.rc.1 A.mp.rc.2.1).1 _ (isValueCombination_mvPolynomial_eval (fun V (j : Fin r) => A.yv O x ζ.1.1 V j.succ) (fun j => i3 ζ.1 j.succ ζ.2) q) ?_) z
    have h' := frequently_cofinite_iff_infinite.1 ((frequently_comap (f := fun V : A.P => X.ev V A.t)).1 h)
    refine Set.Infinite.mono ?_ h'
    rintro c ⟨V, u, w⟩
    exact ⟨V, w, u⟩
  · obtain ⟨l, k, V, lf, -⟩ := ky Set.univ univ_mem
    change Fin r → AnalyticFunctionAlgebra₂ p O at v
    obtain ⟨w3, w4⟩ := w2 l lf.hb.1
    have wt : ∀ i (s : Finset (Fin r)), IsAnalyticAlongLineWithGrowth l (1 / ((1 : ℕ) + 1) + 0) (∑ j ∈ s, (fun ψ : CharacterSpace₂ p O => A.yv O x ψ.1 (V i) j.succ) * (v j).1) := fun i s => by
      have u := fun j => w4 _ _ ((i4 l lf.hb.1).2 (V i) 1 j one_pos (lf.hb.2.2 i))
      induction s using Finset.cons_induction with
      | empty => simpa using ((u 0).1 _ _ (w3 _ (zero_mem _))).1
      | cons j s _ ih =>
        rw [Finset.sum_cons]
        exact ((w4 _ _ ((u _).1 _ _ (w3 _ (v j).2)).1).1 _ _ ih).2 le_rfl
    refine funext fun j => (mul_eq_zero.1 (inj (δ * v j) fun ζ t => ?_)).resolve_left δ0
    obtain ⟨⟨f, hf, -⟩, u⟩ := (w4 _ _ (w3 _ (δ * v j).2)).2.2 ζ t
    rw [← (u f hf).2.1, germ_eq_zero_of_vanishing_off_zero hp lf.hb.1 t hf ((w4 _ _ (w3 _ (zero_mem _))).2.2 ζ t).1 fun n z ψ o z0 => ?_, map_zero]
    obtain ⟨c1, c2, -⟩ := e4 ψ.1 (Fin.cons 0 fun j => (v j).1 ψ) ψ.2.1
    obtain ⟨β, hβ⟩ := lf.bb n z ψ _ o z0 c1 fun i => by
      have := vn p Q O r x hp r1 fr l _ _ lf.hb.1 (by norm_num) (wt i .univ) (fun ζ t => (Finset.sum_apply _ _ _).trans (h ⟨ζ, t⟩ (V i))) n z ψ o
      rw [i2 _ _ _ c1, c2, dotProduct, Fin.sum_univ_succ]
      simpa using this
    have b0 : 0 = β * (ψ.1 (x 0) - 1) := (congrFun c2 0).symm.trans (hβ _ (xO 0))
    have b1 : (v j).1 ψ = β * (ψ.1 (x j.succ) - 1) := (congrFun c2 j.succ).symm.trans (hβ _ (xO _))
    change (ψ.1 (x 0) - 1) * (v j).1 ψ = 0
    rw [b1]
    linear_combination -(ψ.1 (x j.succ) - 1) * b0
  · obtain ⟨ζ, k, t⟩ := ζ
    replace h : ζ.1 (x 0) - 1 ≠ 0 := h
    have y1 : ∀ V (j : Fin r), A.yv O x ζ.1 V j.succ = 0 := fun V j => congrFun (congrFun y0 V) j
    have y2 : ∀ V, A.yv O x ζ.1 V = 0 := fun V => funext (Fin.cases (by
      have := congrFun ((i4 l₀ hl₀).1 k 0 ζ ⟨by simp, fun u hu => by simp [pow_add, pow_mul, t u hu]⟩) V
      rw [i2 _ (ζ.1 - 1) _ ⟨ζ.2.1.1, ζ.2.1.1.sub continuousOn_const, ζ.2.1.2.2.1, fun u hu w hw => ⟨(ζ.2.1.2.2.2 u hu w hw).1, by
        simp only [Pi.sub_apply, Pi.one_apply, (ζ.2.1.2.2.2 u hu w hw).1]; ring⟩⟩, dotProduct, Fin.sum_univ_succ] at this
      simpa [y1, h] using this) (y1 V))
    have fi : A.Fi O x ζ.1 = ⊤ := eq_top_iff.2 fun w _ => Submodule.subset_span (funext fun V => by
      rw [i2 _ _ _ (e4 _ w ζ.2.1).1, y2, zero_dotProduct]; rfl)
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    have pr : IsPrimitiveRoot (X.ζ k : ℂ_[p]) (p ^ k) := (X.ep k).1.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective
    choose e e1 e2 using fun i => pr.eq_pow_of_pow_eq_one (ξ := (ζ.1 (y i))⁻¹) (by rw [inv_pow, t _ (isSurfaceMarking_cusp_mem mc.1 i), inv_one])
    have := cw p X hp Q A O r x r1 fr g n a b y ζ k e tg ⟨fun u hu q => (ch (MulAut.conj q) (show Continuous fun u => q * u * q⁻¹ by fun_prop) u).2 hu⟩ mc ⟨k, t⟩
      ⟨x 0, xO 0, sub_ne_zero.1 h⟩ fun i => ⟨e1 i, by
        rw [e2, mul_inv_cancel₀ fun o => by simpa only [o, zero_pow (NeZero.ne (p ^ k)), zero_ne_one] using t _ (isSurfaceMarking_cusp_mem mc.1 i)]⟩
    rw [fi, finrank_top, Module.finrank_fin_fun, ← gn] at this
    have s : ∑ i, e i ≤ (n + 1) * p ^ k := by simpa using Finset.sum_le_card_nsmul .univ e _ fun i _ => (e1 i).le
    have := Nat.pos_of_neZero (p ^ k)
    nlinarith
  · obtain ⟨l, k, V, lf, hV⟩ := ky S hS
    obtain ⟨γ, P, i, u⟩ := k2 ζ l k V km (sub_ne_zero.1 h) lf
    exact ⟨γ, P, _, u, fun _ => hV _⟩
end ProPGrothendieck.HyperbolicCurves
