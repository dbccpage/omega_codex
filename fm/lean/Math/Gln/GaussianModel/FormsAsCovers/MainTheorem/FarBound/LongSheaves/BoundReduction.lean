import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.BadPrimeUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.Atlases
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.BoundedTests

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Set Main Joint Transport Layers Layers.Family
open Fibres (FactorWithLines)
open _root_.FormsAsCovers.Summit.Boundary (Scale scales scales_base scales_polars on_of_cover)
open Real (exp exp_pos)
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant)
open Short (primeClassSize)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d n : ℕ} [NeZero d] {X : Summit.Model P d} (w : FactorWithLines C.pr C.total X)

section
variable {Y : Main.Scene G} {k N o : ℕ} [NeZero N] {ε η : ℝ} {A : Exact.TubeFamily N (Y.T.moved k) ε} {κ : Exact.TheoryConstantsCost} {S : Finset (GaussianFoundations.Ideles.Place (Grand.Fld G.n))}
  (K : Main.Classes Y A o η κ S)

theorem exists_outer : ∃ S : Set (Grand.Exponent (Graph.base G.n)), (S.Countable ∧ ∃ a : ℝ, ∀ φ ∈ S, ∀ p, letI c := (Y.T.moved k p).det
    Graph.IsFinite c ∨ Infinity.Pole.IsQuaternion c → c.val φ ≤ 2 * K.V p + a * (c.z + c.mirror.z)) ∧ ∃ M, Exact.IsBase o (Y.T.moved k · |>.det) 0 M ∧ 0 ≤ M ∧
    Boundary.Approach ((fun φ p => (Y.T.moved k p).det.val φ) '' S) ((2 : ℝ) • K.V) (fun p => (Y.T.moved k p).det.z + (Y.T.moved k p).det.mirror.z) M :=
  let ⟨M, a, b, S, c, d⟩ := exists_flats (n := Graph.base G.n) G.bases.two K.family.dets K.bell.smooth K.bell.compact K.bell.nonneg (NeZero.ne _) A.ne K.outer.strict (fun p l => Five.legs K p (pos_of_mul_pos_right l zero_le_two)) o
  ⟨S, c, M, a, b, d⟩

def flats : Set (Grand.Exponent (Graph.base G.n)) := (exists_outer K).choose

theorem countable_flats : (flats K).Countable := (exists_outer K).choose_spec.1.1

theorem le_of_mem_flats {φ} (m : φ ∈ flats K) : ∃ a : ℝ, ∀ p, letI c := (Y.T.moved k p).det
    Graph.IsFinite c ∨ Infinity.Pole.IsQuaternion c → c.val φ ≤ 2 * K.V p + a * (c.z + c.mirror.z) := (exists_outer K).choose_spec.1.2.imp fun _ h => h φ m

end

def flat (s : ℝ) (φ : Grand.Exponent (Graph.base G.n)) : P → ℝ := (2⁻¹ : ℝ) • fun p => (Exact.scale (-s) (C.pr (w.σ p))).det.val φ

def HasStrips : Prop := ∃ (e : ℕ) (U : P → ℝ), IsConvex U ∧ ∀ᶠ s : ℚ in atTop, ∀ k, k.map Prod.fst = w.l → ∀ φ ∈ flats C.classes,
  (∃ K : ℕ, ∀ p, 0 < placeClassProfile w s p → flat w s φ p ≤ placeClassProfile w s p + K * C.fast (w.σ p)) →
    ∃ V ≥ 0, IsConvex V ∧ OnStrips w s k U V (flat w s φ) ((s : ℝ) ^ e * primeClassSize w s)

def HasSmoothings (X' : Summit.Model P d) : Prop :=
  Nonempty (X.Hom X' id) ∧ ∃ (e : ℕ) (U : P → ℝ), IsConvex U ∧ ∀ m, ∀ᶠ s : ℚ in atTop, ∀ k, k.map Prod.fst = w.l → OnPlain w s k U m ((s : ℝ) ^ e) X'

def HasUnits (X' : Summit.Model P d) : Prop := ∃ (e₂ e₃ : ℕ) (U₂ : P → ℝ), IsConvex U₂ ∧ ∀ (e₁ : ℕ) ⦃U⦄, IsConvex U → 0 ≤ U → IsConvex (U + majorant - U₂) → ∃ A ≥ (1 : ℝ),
  ∀ᶠ s : ℚ in atTop, ∀ k, k.map Prod.fst = w.l → ∀ φ ∈ {φ ∈ flats C.classes | ∃ K : ℕ, ∀ p, 0 < placeClassProfile w s p → flat w s φ p ≤ placeClassProfile w s p + K * C.fast (w.σ p)},
    Ahead X' w s k (U + majorant) (core w s (spare w s) (depth s) ⊓ flat w s φ) (A * (s : ℝ) ^ e₂ * (singleCutConstant d ^ 2 * 2 * ((s : ℝ) ^ (e₁ + e₃) * primeClassSize w s)))

def HasInfinite : Prop := ∃ e : ℕ, ∀ᶠ x in heavy w, letI s : ℝ := x.1; ∀ k, k.map Prod.fst = w.l →
  x.2.fits.family.HasDeepNormOnLayer (test w s (raw s k) (spare w s) x.2) (fun _ => ∅) (core w s (spare w s) (depth s) ⊓ C.fast ∘ w.σ) (s ^ e * primeClassSize w s)

variable {w}

theorem OnStrips.mono {s k U U' V y a b} (h : OnStrips w s k U V y a) (more : IsConvex (U' - U)) (le : a ≤ b) : OnStrips w s k U' V y b := fun R =>
  (h R).imp fun _ => .imp_right <| .imp_right <| .imp_right fun h e pos => (h e pos).mono fun _ h => Frequently.mono h fun _ => .imp_right fun h S x₁ x₂ x₃ x₄ x₅ x₆ x₇ =>
    Eventually.mono (h S x₁ ((x₂.add more).congr fun _ => by at_place; ring) x₃ x₄ x₅ x₆ x₇) fun _ h ω lim => (h ω lim).imp fun _ =>
      .imp fun _ => .imp_right (·.mono fun _ h _ _ _ _ _ r x y z u v t => (h r x y z u v t).trans (mul_le_mul_of_nonneg_right le ((size_nonneg ..).trans z)))

theorem one_le_pow_mul_primeClassSize {s : ℝ} (s1 : 1 ≤ s) (e : ℕ) : 1 ≤ s ^ e * primeClassSize w s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ s1)
  (one_le_pow₀ (Real.one_le_exp (by nlinarith only [s1, show (3 : ℝ) ≤ frank G.n from mod_cast G.rank])))

theorem hasInfinite {mid} (sound : IsSound w) (middle : Short.IsMiddle w mid) (h : Short.HasPoints w mid) : HasInfinite w := by
  obtain ⟨U, cU, j, B, one, A, pos, e, h⟩ := h.infinite sound middle
  refine ⟨e + 1, (eventually_scaleFilter_iff w).2 ⟨U, cU, ?_⟩⟩
  filter_upwards [h, Short.eventually_depthError_le w one one_pos j, Eventually.ratCast_atTop ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (2 * A)))] with s h ⟨l, eq, late, le⟩ ⟨s1, large⟩
  have big := one_le_pow_mul_primeClassSize (w := w) s1 e
  refine h.mono fun S h fixed heavy k same => eq ▸ (h fixed heavy ⟨k, same⟩ l late).mono ?_
  grw [le, (Real.exp_le_one_iff.2 (by linarith)).trans big, pow_succ' _ e]; linarith [mul_le_mul_of_nonneg_right large (zero_le_one.trans big)]

theorem cover_le {x y z g e K : ℝ} (K1 : 1 ≤ K) (e0 : 0 ≤ e) (x0 : 0 ≤ x) (l : x ≤ y + K * z + e) (le : z ≤ g) : x ≤ K * (max (min x y) 0 + max (min x g) 0) + e := by
  have a := le_mul_of_one_le_left (le_max_right (min x y) 0) K1; have b := le_mul_of_one_le_left (le_max_right (min x g) 0) K1
  have c (k : g ≤ x) : K * z ≤ K * max (min x g) 0 := mul_le_mul_of_nonneg_left (by grind) (by positivity)
  rw [mul_add]; generalize K * max (min x y) 0 = s, K * max (min x g) 0 = t, K * z = u at *; grind

theorem legs_le {s : ℝ} {p} (l : 0 < placeClassProfile w s p) : (Exact.scale (-s) (C.pr (w.σ p))).det.z + (Exact.scale (-s) (C.pr (w.σ p))).det.mirror.z ≤ 3 * C.fast (w.σ p) := by
  have : (C.pr (w.σ p)).det.mirror.z ≤ _ := Short.slow_le l
  rw [Summit.Near.scale_mirror, show (Exact.scale (-s) (C.pr (w.σ p))).det.z = C.fast (w.σ p) from Grand.Chain.smul_z .., neg_neg]
  grw [this, Real.exp_neg]; apply le_of_eq; field_simp; ring

theorem flat_plain (s φ) : flat w s φ ∈ Grand.Limit.units P ∧ Plain w s (flat w s φ) ∧ Plain w s (-flat w s φ) ∧ (flat w s φ).FactorsThrough fun p => (C.pr (w.σ p)).det := by
  obtain ⟨ψ, e⟩ := Five.exists_moved (G := G) (-s) φ
  have plain (c : ℝ) : Plain w s (c • fun p => (C.pr (w.σ p)).det.val ψ) := (Plain.unit (c • ψ.val)).congr fun _ => map_smul ..
  simp only [flat, e, ← neg_smul]
  exact ⟨Submodule.smul_mem _ _ (w.factors.family.dets.unit ψ.val), plain _, plain _, fun _ _ e => by simp only [Pi.smul_apply, e]⟩

theorem HasInfinite.exists_edge (infinite : HasInfinite w) (sound : IsSound w) : ∃ (e₁ : ℕ) (U₁ : P → ℝ), IsConvex U₁ ∧ ∀ᶠ s : ℚ in atTop, letI s : ℝ := s
    ∀ (e₃ : ℕ) ⦃U⦄, IsConvex (U + majorant - U₁) → ∀ k, k.map Prod.fst = w.l → ∀ᶠ S in scales X (pencils w), IsConvex (S.U.1 - (U + majorant)) → IsSaturatedBaseScale w s S → S.fits.family.HasDeepNormOnLayer (test w s (Joint.raw s k) (spare w s) S) (fun _ => ∅)
      (core w s (spare w s) (depth s) ⊓ (C.fast ∘ w.σ + tips w s)) (singleCutConstant d ^ 2 * 2 * (s ^ (e₁ + e₃) * primeClassSize w s)) := by
  obtain ⟨⟨e₁, infinite⟩, B, B0, raws⟩ := And.intro infinite (exists_areUnreducedClasses sound)
  obtain ⟨U₁, c₁, infinite⟩ := (eventually_scaleFilter_iff w).1 infinite
  refine ⟨e₁, U₁, c₁, ?_⟩
  filter_upwards [infinite, Eventually.ratCast_atTop ((eventually_ge_atTop 1).and
    (Lines.leak_eventually_mul_exp_neg_depth_le (singleCutConstant d ^ (w.spare.length + w.l.length)) B (frank G.n - 1 + 1) (w.spare.length + w.l.length + 1)))] with s infinite ⟨s1, tiny⟩ e₃ U more₁ k e
  generalize (s : ℝ) = s at *
  have r0 : 0 < primeClassSize w s := by unfold primeClassSize; positivity
  have r1 := one_le_pow_mul_primeClassSize (w := w) s1 (e₁ + e₃); have z0 : 0 ≤ C.fast ∘ w.σ := w.grid.first.1; have t1 := one_le_singleCutConstant d
  choose f raw using raws s
  filter_upwards [infinite, scales_polars ((raw k e).exact 1 ⟨one_pos, le_rfl⟩), scales_base (Five.isLow_leg sound.unit).1, scales_base (low_core sound s (depth s)),
    (List.finite_toSet _).eventually_all.2 fun υ m => scales_base (sound.line s υ m)] with S infinite exact mz mW ml fixed heavy
  specialize infinite ((fixed.add more₁).congr fun _ => sub_add_sub_cancel ..) heavy
  replace exact := exact (F := S.fits.family) ⟨S.lim, fun _ => ((convex P).polar S.H).2⟩
  specialize raw k e
  obtain ⟨-, edge⟩ := on_edges (j := depth s) exact (raw.fits heavy) (D := fun _ => ∅) (fun _ _ => False.elim) (fun x m => let ⟨_, m, a, e⟩ := raw.classes x m; e ▸ (C.classes.far.valid a).pull (Basic.pulls w s m))
    (Exact.div_of_concave (isConvex_neg_band w s)) (raw.lines ▸ ml) B0 (exp_pos _).le (Nat.floor_pos.2 (Real.one_le_exp (by positivity))) mW (fun q _ => by
      have pos : 0 ≤ ends (units w s (spare w s)) q ∧ 0 ≤ depth s * (C.fast ∘ w.σ) q := ⟨ends_nonneg _ q, mul_nonneg (Nat.cast_nonneg _) (z0 q)⟩
      rw [raw.lines, show core w s (spare w s) (depth s) q = placeClassProfile w s q - ends (units w s (spare w s)) q - depth s * (C.fast ∘ w.σ) q by simp [core]]
      refine ⟨by linarith only [pos], by linarith only [pos], fun u m => ?_⟩
      have : u q ≤ ends _ q := (le_posPart u).trans (List.single_le_sum (List.forall_mem_map.2 fun _ _ => posPart_nonneg _) _ (List.mem_map_of_mem m)) q
      linarith only [this, pos]) mz (by positivity : 0 ≤ s ^ e₁ * primeClassSize w s) (raw.test S ▸ infinite k e)
  rw [raw.lines, raw.test] at edge
  exact edge.mono (show _ ≤ singleCutConstant d ^ 2 * 2 * (s ^ (e₁ + e₃) * primeClassSize w s) by
    rw [wallNormBoundLeak, raw.length, spare, List.length_map]
    grw [tiny, (Real.exp_le_one_iff.2 (by linarith only [s1])).trans r1, pow_le_pow_right₀ s1 (e₁.le_add_right e₃)]; linarith only)

theorem FrobeniusLineData.hasUnits [NeZero n] (ρ : FrobeniusLineData w n) (sound : IsSound w) {X'} (infinite : HasInfinite w) (blurs : HasSmoothings w X') (strips : HasStrips w) : HasUnits w X' := by
  obtain ⟨⟨e₀, U₁, c₁, edge⟩, ⟨⟨f⟩, e₂, U₂, c₂, blurs⟩, e₃, U₃, c₃, strips⟩ := And.intro (infinite.exists_edge sound) (And.intro blurs strips)
  refine ⟨e₂, e₀ + e₃, U₁ + U₂ + U₃, (c₁.add c₂).add c₃, fun e₁ U cU U0 more => ?_⟩
  obtain ⟨more₁, more₂, more₃⟩ : IsConvex (U + majorant - U₁) ∧ IsConvex (U + majorant - U₂) ∧ IsConvex (U + majorant - U₃) := by
    refine ⟨((c₂.add c₃).add more).congr fun _ => ?_, ((c₁.add c₃).add more).congr fun _ => ?_, ((c₁.add c₂).add more).congr fun _ => ?_⟩ <;> at_place <;> ring
  obtain ⟨bound, A, A1, main⟩ := ρ.exists_on sound cU U0
  refine ⟨A, A1, ?_⟩
  filter_upwards [edge, blurs bound, strips, Eventually.ratCast_atTop (main.and (eventually_ge_atTop 1))] with s edge blurs strips ⟨main, s1⟩ k e φ m
  generalize (s : ℝ) = s at *
  have r0 : 0 < primeClassSize w s := by unfold primeClassSize; positivity
  have r1 := one_le_pow_mul_primeClassSize (w := w) s1 (e₀ + (e₁ + e₃)); have t1 := one_le_singleCutConstant d; have each := flat_plain (w := w) s φ
  obtain ⟨b, h⟩ := strips k e φ m.1 m.2
  rw [add_left_comm]
  exact main e each.1 each.2.1 each.2.2.1 each.2.2.2 h.2.1 h.1 (by grw [← r1, ← t1]; norm_num) (one_le_pow₀ (n := e₂) s1) f (isBounded sound e)
    (Exists.imp (fun _ => .imp_right <| .imp_right fun h => Frequently.mono h fun _ => .imp_right fun h S x y => h S x ((y.add more₂).congr fun _ => sub_add_sub_cancel ..)) (blurs k e))
    (h.2.2.mono more₃ (by grw [← t1, pow_le_pow_right₀ s1 (show e₃ ≤ e₀ + (e₁ + e₃) by omega)]; linarith only [r1])) (edge _ more₁ k e)

set_option maxHeartbeats 1600000 in
theorem FrobeniusLineData.hasFarBound [NeZero n] (ρ : FrobeniusLineData w n) (sound : IsSound w) (infinite : HasInfinite w) (ahead : HasUnits w X) : HasFarBound w := by
  obtain ⟨⟨e₁, U₁, c₁, edge⟩, e₂, e₃, U₂, c₂, ahead⟩ := And.intro (infinite.exists_edge sound) ahead
  obtain ⟨U, cU, U0, more₁, more₂⟩ : ∃ U : P → ℝ, IsConvex U ∧ 0 ≤ U ∧ IsConvex (U + majorant - U₁) ∧ IsConvex (U + majorant - U₂) := by
    obtain ⟨M, size⟩ := (c₁.add c₂).exists_size
    have cM := IsConvex.const_mul (Divisors.majorant_mem (P := P)) size.nonneg; have c := cM.add Divisors.majorant_mem
    refine ⟨_, (c₁.add c₂).add cM, fun p => neg_le_iff_add_nonneg.1 (neg_le_of_abs_le (size p)), (c₂.add c).congr fun _ => ?_, (c₁.add c).congr fun _ => ?_⟩ <;> at_place <;> ring
  obtain ⟨⟨A₀, large₀, main⟩, ⟨A₁, large₁, up⟩, B, B0, raws⟩ := And.intro (ahead e₁ cU U0 more₂) (And.intro (exists_up sound cU U0) (exists_areUnreducedClasses sound))
  obtain ⟨A, A1, product⟩ : ∃ A ≥ 1, A = A₁ * A₀ := ⟨_, one_le_mul_of_one_le_of_one_le large₁ large₀, rfl⟩
  have t1 := one_le_singleCutConstant d; have p1 := price_one_le_frameConstant d
  have few : {k : List (_ × Bool) | k.map Prod.fst = w.l}.Countable :=
    .mono (s₂ := .range fun b : List Bool => w.l.zip b) (fun _ e => ⟨_, (List.zip_of_prod e rfl).symm⟩) (countable_range _)
  refine ⟨e₁ + e₃ + e₂ + 1, (eventually_scaleFilter_iff w).2 ⟨U + majorant, cU.add Divisors.majorant_mem, ?_⟩⟩
  filter_upwards [edge, main, Eventually.ratCast_atTop (up.and <| (eventually_ge_atTop 1).and (eventually_ge_atTop (2 ^ w.l.length * (290 * price d ^ 5 * A * singleCutConstant d ^ 2 * 2))))]
    with s edge main ⟨up, s1, large⟩
  generalize (s : ℝ) = s at *
  have r0 : 0 < primeClassSize w s := by unfold primeClassSize; positivity
  have r1 := one_le_pow_mul_primeClassSize (w := w) s1 (e₁ + e₃); have z0 : 0 ≤ C.fast ∘ w.σ := w.grid.first.1
  obtain ⟨M, base, M0, near⟩ := (exists_outer C.classes).choose_spec.2
  have each := flat_plain (w := w) s
  choose f raw using raws s
  replace edge := edge e₃ more₁
  have unit (k) (e : k.map Prod.fst = w.l) : ∀ᶠ S in scales X (pencils w), ∀ φ ∈ {φ ∈ flats C.classes | ∃ K : ℕ, ∀ p, 0 < placeClassProfile w s p → flat w s φ p ≤ placeClassProfile w s p + K * C.fast (w.σ p)},
      IsConvex (S.U.1 - (U + majorant)) → IsSaturatedBaseScale w s S → S.fits.family.HasDeepNormOnLayer (test w s (Joint.raw s k) (spare w s) S) (fun _ => ∅) (core w s (spare w s) (depth s) ⊓ flat w s φ)
        (A * s ^ e₂ * (singleCutConstant d ^ 2 * 2 * (s ^ (e₁ + e₃) * primeClassSize w s))) :=
    (eventually_countable_ball ((countable_flats C.classes).mono (sep_subset _ _))).2 fun φ m => by
      simpa only [product, mul_assoc A₁] using up e (by simpa only [neg_sup, neg_neg] using ((low_core sound s (depth s)).neg.sup ((each φ).2.1.low sound).2.neg).neg) (by positivity) (main k e φ m)
  filter_upwards [(eventually_countable_ball few).2 fun k e => (scales_polars ((raw k e).exact 1 ⟨one_pos, le_rfl⟩)).and ((edge k e).and (unit k e)),
    eventually_countable_ball (countable_flats C.classes) |>.2 fun φ _ => scales_base ((each φ).2.1.low sound).2, scales_base ((Plain.legs.1.add (.tips (s := s))).low sound).2,
    scales_base (low_core sound s (depth s)), scales_base (sound.base s base (base.basic.convex C.classes.family.dets (zero_mem _)))] with S all my mG mW mM fixed heavy
  have small : S.fits.family.Small fun _ => ∅ := fun _ _ => False.elim
  refine (Short.on_normalised (a := 290 * price d ^ 5 * A * singleCutConstant d ^ 2 * 2 * s ^ (e₁ + e₃ + e₂)) (by positivity) small mW fun k e => ?_).mono
    (by rw [← mul_assoc, pow_succ' s (_ + e₂)]; gcongr)
  obtain ⟨exact, edge, all⟩ := all k e
  replace exact := exact (F := S.fits.family) ⟨S.lim, fun _ => ((convex P).polar S.H).2⟩
  specialize edge fixed heavy; specialize raw k e
  obtain ⟨c, c0, crude⟩ := raw.test S ▸ raw.abs_value_le_mul_size_of_isThick heavy exact
  refine (on_of_cover (a := A * s ^ e₂ * (singleCutConstant d ^ 2 * 2 * (s ^ (e₁ + e₃) * primeClassSize w s))) small (by positivity) c0.le mW mM (fun _ => M0 _) crude fun ε ε0 => ?_).mono (le_of_eq (by ring))
  obtain ⟨K, near⟩ := near ε ε0
  obtain ⟨T, sub, fin, near⟩ := exists_subset_image_finite_and.1 near
  obtain ⟨m, φ, -, rfl⟩ := fin.fin_param
  have legs {p} (l : 0 < placeClassProfile w s p) : (Exact.scale (-s) (C.pr (w.σ p))).det.z + (Exact.scale (-s) (C.pr (w.σ p))).det.mirror.z ≤ 3 * C.fast (w.σ p) := legs_le l
  simp only [forall_mem_image, exists_mem_image, forall_mem_range, exists_range_iff] at near
  replace near p (l : 0 < placeClassProfile w s p) : (∀ i, flat w s (φ i) p ≤ placeClassProfile w s p + (2 * K + 1 : ℕ) * C.fast (w.σ p)) ∧
      ∃ i, placeClassProfile w s p ≤ flat w s (φ i) p + (2 * K + 1 : ℕ) * C.fast (w.σ p) + ε * M (Exact.place C.k (-s) (w.σ p)) := by
    have h : (∀ i, _ ≤ 2 * placeClassProfile w s p + K * ((Exact.scale (-s) (C.pr (w.σ p))).det.z + (Exact.scale (-s) (C.pr (w.σ p))).det.mirror.z)) ∧ ∃ i, 2 * placeClassProfile w s p ≤ _ :=
      near (Exact.place C.k (-s) (w.σ p)) (mul_pos two_pos l)
    have a : 0 ≤ C.fast (w.σ p) := z0 p; have b := mul_nonneg K.cast_nonneg a; have c := mul_nonneg ε0.le (M0 (Exact.place C.k (-s) (w.σ p)))
    have twice i : (C.T.moved C.k (Exact.place C.k (-s) (w.σ p))).det.val (φ i) = 2 * flat w s (φ i) p := (mul_inv_cancel_left₀ two_ne_zero _).symm
    have le := mul_le_mul_of_nonneg_left (legs l) K.cast_nonneg
    push_cast
    exact ⟨fun i => by linarith only [twice i, h.1 i, le, a, b], h.2.imp fun i h => by linarith only [twice i, h.trans (add_le_add (add_le_add le_rfl le) le_rfl), a, b, c]⟩
  refine ⟨m + 1, 2 * K + 1, fun i => core w s (spare w s) (depth s) ⊓ if l : i < m then flat w s (φ ⟨i, l⟩) else C.fast ∘ w.σ + tips w s, fun i => ?_, fun p => ?_⟩
  · dsimp only; split
    · exact ⟨S.fits.family.inf_mem mW (my _ (sub ⟨_, rfl⟩)), all _ ⟨sub ⟨_, rfl⟩, _, (near · · |>.1 _)⟩ fixed heavy⟩
    exact ⟨S.fits.family.inf_mem mW mG, edge.mono (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le A1 (one_le_pow₀ s1)))⟩
  have error := mul_nonneg ε0.le (M0 (Exact.place C.k (-s) (w.σ p)))
  obtain l | l := le_or_gt (core w s (spare w s) (depth s) p) 0
  · exact l.trans (add_nonneg (nsmul_nonneg (M := P → ℝ) (Finset.sum_nonneg fun _ _ => posPart_nonneg _) (2 * K + 1) p) error)
  have low : core w s (spare w s) (depth s) ≤ placeClassProfile w s := (sub_le_self _ (nsmul_nonneg z0 _)).trans (sub_le_self _ (ends_nonneg _))
  obtain ⟨i, le⟩ := (near p (l.trans_le (low p))).2
  rw [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_range_succ, nsmul_eq_mul]
  refine (cover_le (by simp) error l.le ((low p).trans le) (le_add_of_nonneg_right ((ρ.lined s).nonneg p))).trans
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ (by simp only [lt_irrefl, dite_false]; rfl)) (Nat.cast_nonneg _)) le_rfl)
  exact le_trans (by simp only [i.2, dite_true]; rfl) (Finset.single_le_sum (fun _ _ => le_max_right ..) (Finset.mem_range.2 i.2))

theorem eventuallyOnAllWings_regularRays : EventuallyOnAllWings G fun _ _ _ _ _ _ w => ∃ n, Nonempty (FrobeniusLineData w (n + 1)) := by
  filter_upwards [Five.eventually_charts (G := G)] with C ⟨chart, _⟩ _
  obtain ⟨one, two⟩ := Five.isAxial chart
  refine ⟨fun a => ⟨1, .intro ⟨(productWithTwoLines C.total).scale one_pos ?_, fun _ _ => rfl, List.forall_mem_singleton.2 fun _ _ => rfl, ?_, (one a).le⟩⟩,
    fun a => ⟨3, .intro ⟨(productWithFourLines C.square).scale one_pos ?_, fun _ _ => rfl,
      List.forall_mem_cons.2 ⟨fun _ _ => rfl, List.forall_mem_singleton.2 fun _ _ => rfl⟩, ?_, (two a).le⟩⟩⟩
  · ext p; change |p.1.2| + (|p.2| + 0) = 1 * (|p.1.2| + |p.2|); ring
  · rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) r p <;> exact congrArg (· * _) (Rat.cast_natCast _)
  · ext p; change |p.1.1.1.2| + (|p.1.2| + (|p.1.1.2| + (|p.2| + 0))) = 1 * (|p.1.1.1.2| + |p.1.1.2| + |p.1.2| + |p.2|); ring
  rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩) r p <;> exact congrArg (· * _) (Rat.cast_natCast _)

set_option maxHeartbeats 800000 in
theorem eventuallyOnAllWings_hasFarBound (infinite : EventuallyOnAllWings G fun _ _ _ _ _ _ w => HasInfinite w) (blurs : ∀ᶠ C : Choices G in Main.choices G, ∀ᶠ A in WingBlurStep.atlases C.toScene, ∀ [C.HasGrids],
      (∀ a, HasSmoothings (C.oneFactorWithLines a) A.one.model.line.line) ∧ ∀ a, HasSmoothings (C.wings a) A.above.model.line.line.line.line) (strips : EventuallyOnAllWings G fun _ _ _ _ _ _ w => HasStrips w) :
    EventuallyOnAllWings G fun _ _ _ _ _ _ w => HasFarBound w := by
  refine WingBlurStep.of_atlases (blurs.and <| (grids G).and <| Eventually.and infinite <| Eventually.and strips (Eventually.and eventuallyOnAllWings_isSound eventuallyOnAllWings_regularRays)) fun C all => ?_
  obtain ⟨_, blurs, _, infinite₀, strips, sound₀, rails₀⟩ := all.exists
  filter_upwards [blurs, all] with _ blurs ⟨_, _, infinite, _, sound, regularRays⟩ _
  exact ⟨fun a => (regularRays.1 a).choose_spec.some.hasFarBound (sound.1 a) (infinite.1 a) ((rails₀.1 a).choose_spec.some.hasUnits (sound₀.1 a) (infinite₀.1 a) (blurs.1 a) (strips.1 a) :),
    fun a => (regularRays.2 a).choose_spec.some.hasFarBound (sound.2 a) (infinite.2 a) ((rails₀.2 a).choose_spec.some.hasUnits (sound₀.2 a) (infinite₀.2 a) (blurs.2 a) (strips.2 a) :)⟩

end FormsAsCovers.Summit.Far.Long
