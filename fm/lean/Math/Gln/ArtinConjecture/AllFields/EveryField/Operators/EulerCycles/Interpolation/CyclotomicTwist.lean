import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.SchwartzProducts
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.LogarithmSite
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.LocallyAlgebraicSpan
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundaryTwistKernel
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
open ArtinAllFields.Cx Lc
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc algHom)
open ArtinSoluble.L.Op (Quad AllEmbeddings)
open Kron (IsTest IsDist)
open MC (𝕆 Ints)
open scoped MC
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} {𝔰 : Stage Q K F}
  [Fact (7 ≤ p)] [NeZero N] {O O' : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O] [Algebra (Witt p) O]
  [CommRing O'] [ArtinSoluble.CA.IsCNL O'] [ArtinSoluble.PComplete p O'] [Algebra (Witt p) O'] {S : Set (Pl K)} {e e' : ℕ} {h : Mat K N N → 𝕆 O}

variable (𝔰) in
def spot (v) : Spot (MC.unitLog₂.comp ((eps p .univ ℤ_[p]).comp (𝔰.X.inc v).toMonoidHom)) :=
  Classical.choice (nonempty_spot fun u h => (MC.coe_toAdd_unitLog _).trans (congrArg ArtinSoluble.P.padicLogarithm (eps_inc 𝔰 v u h)))

variable (𝔰 O e) in
def stdTw [Algebra (Z2 p) O] [Agree p O] : 𝔰.Twist O⟦X⟧ (LaurentQuotientRing O e) :=
  ⟨fun v => (spot 𝔰 v).bd O e, (Units.map (algebraMap O⟦X⟧ (LaurentQuotientRing O e)).toMonoidHom).comp (cyclotomicTwistIdele p O), fun v u _ => Units.ext ((spot 𝔰 v).char_eq O e u).symm⟩

variable (𝔰 O e) in
theorem exists_std : ∃ τ : 𝔰.Twist O⟦X⟧ (LaurentQuotientRing O e), IsStd τ := (exists_agree p O).elim fun _ _ => ⟨stdTw 𝔰 O e, fun _ => rfl⟩

variable {τ : 𝔰.Twist O⟦X⟧ (LaurentQuotientRing O e)}

variable (N τ) in
theorem exists_pre : ∃ c, τ.IsPre (N := N) c := by
  have := ((algebraMap (Witt p) O).comp ((algebraMap (Z2 p) _).comp ArtinSoluble.L.Vec.toUnramifiedQuadraticIntegers)).toAlgebra
  exact τ.exists_pre N

variable (𝔰 O) in
include 𝔰 in
theorem isLocallyConstant_einf_part_compl_wild : IsLocallyConstant fun x : (Af K)ˣ => (cyclotomicTwistIdele p O (part (wild p K)ᶜ x)).val := (eps_tame 𝔰).comp fun u => (MC.onePow O (MC.unitLog₂ u)).val

theorem isGlobal (std : IsStd τ) (hS : 𝔰.IsModulus S) : τ.IsGlobal S := by
  have one {x} (h : eps p .univ ℤ_[p] x = 1) : τ.ψ x = 1 := Units.ext (by simp [std x, cyclotomicTwistIdele, h])
  have tc := 𝔰.X.totallyComplex
  refine ⟨hS, fun u => one ?_, ?_, fun u h => one (by apply eps_unit (h := (lev_of hS).2) (u := h) (tc := tc))⟩
  · simp [eps, EpsilonCharacter.isEps.princ]
  · rw [show τ.tame = _ from funext fun x => std _]; exact (isLocallyConstant_einf_part_compl_wild 𝔰 O).comp _

theorem smooth_red [Ints p O] {Y : Type} [TopologicalSpace Y] {f : Y → O} (c : Continuous (ee p O ∘ f)) :
    IsLocallyConstant (red O e ∘ algebraMap O _ ∘ f) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun y => (near_of_cont (p := p) (f := f) c e y).mono fun _ => red_alg

theorem isCts_mul [Ints p O] (hS : 𝔰.IsModulus S) {𝒱 : Weight N} {w} {h : Mat K N N → O} (m : ee p O ∘ h ∈ alg 𝔰 S 𝒱 w) {φ : Mat K N N → 𝕆 O}
    (sm : ∀ y ∈ invOn N S, ∀ᶠ y' in 𝓝 y, φ y' = φ y) : IsCts 𝔰 fun y => algebraMap O _ (h y) * φ y := by
  obtain ⟨Y, t, le⟩ := EulerCycleRatio.exists_test m
  have z {y} (n : y ∉ Y) : h y = 0 := (map_eq_zero_iff (ee p O) Ints.inj).1 (support_subset_iff'.1 le y n)
  refine ⟨⟨Y, t.mono (le_dom hS), support_subset_iff'.2 fun y n => by simp [z n]⟩, fun e => (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_⟩
  by_cases i : y ∈ Y
  · filter_upwards [sm y (t.3 i), (smooth_red (e := e) (continuous_of_mem 𝔰 (lev_of hS) m)).eventually_eq y] with x a b
    simp only [Function.comp_apply] at b
    simp only [Function.comp_apply, map_mul, a, b]
  · filter_upwards [t.1.isClosed.compl_mem_nhds i] with x j using by simp [z i, z j]

theorem isCts_theta [Ints p O] (hS : 𝔰.IsModulus S) {𝒱 : Weight N} {w} {h : Mat K N N → O} (m : ee p O ∘ h ∈ alg 𝔰 S 𝒱 w) {la : (Af K)ˣ → O}
    (sm : ∀ e : ℕ, IsLocallyConstant (Ideal.Quotient.mk (maximalIdeal O ^ e) ∘ la)) (x) :
    IsCts 𝔰 fun y => (la (cl S x y) * h y) • MC.𝕆.of O (cyclotomicTwistIdele p O (part (wild p K)ᶜ (cl S x y))) := by
  have c (e) := isCts_mul hS m (smooth_cl hS.1 ((sm e).comp₂ (isLocallyConstant_einf_part_compl_wild 𝔰 O) fun a s => algebraMap O _ a.out * MC.𝕆.of O s) x)
  refine ⟨(EulerCycleRatio.exists_test m).imp fun Y t => ⟨t.1.mono (le_dom hS), fun y n => t.2 fun z => n (by simp [(map_eq_zero_iff (ee p O) Ints.inj).1 z])⟩, fun e => ?_⟩
  have o (a : O) := red_alg (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk (maximalIdeal O ^ e) a)))
  simpa only [comp_def, Algebra.smul_def, map_mul, o, mul_comm (la _), mul_assoc] using (c e).2 e

theorem isSchwartz_reduction_of_continuous (c : IsCts 𝔰 h) (e) : IsSch (dom p 𝔰.j K N) (red O e ∘ h) := c.1.elim fun _ ⟨t, le⟩ =>
  have le := (support_comp_subset (map_zero (red O e)) h).trans le
  ⟨c.2 e, .of_support_subset_isCompact t.1 le, le.trans t.3⟩

theorem transport (φ₀ : O⟦X⟧ →+* O'⟦X⟧) [IsLocalHom φ₀] (φ : LaurentQuotientRing O e →+* LaurentQuotientRing O' e') (comm : ∀ x, φ (algebraMap _ _ x) = algebraMap _ _ (φ₀ x))
    (witt : ∀ w : Witt p, φ₀ (algebraMap _ _ w) = algebraMap _ _ w) (ei : ∀ x : (Af K)ˣ, φ₀ (cyclotomicTwistIdele p O x) = cyclotomicTwistIdele p O' x) {τ' : 𝔰.Twist O'⟦X⟧ (LaurentQuotientRing O' e')}
    (s : IsStd τ) (s' : IsStd τ') {c c'} (a : τ.IsPre c) (a' : τ'.IsPre c') (ch : IsCts 𝔰 h) (r) :
    φ (integ (c r) (red O e ∘ h)) = integ (c' r) fun y => φ (red O e (h y)) :=
  (integ_mapₛₗ (a.dist r trivial) (isSchwartz_reduction_of_continuous ch e) φ.toSemilinearMap).symm.trans (integ_congr ((isSchwartz_reduction_of_continuous ch e).comp φ φ.map_zero) fun _ t _ =>
    isPre_map comm witt (fun _ _ => by rw [s, s', comm, ei]) a a' r t)

theorem red_pre (ch : IsCts 𝔰 h) (r : List (MatrixSiteVertex k K N)) :
    ∀ e (τ : 𝔰.Twist O⟦X⟧ (LaurentQuotientRing O e)) c, IsStd τ → τ.IsPre c → red O e (pre 𝔰 r h) = integ (c r) (red O e ∘ h) := by
  refine Classical.epsilon_spec (p := fun Z => ∀ e (τ : 𝔰.Twist O⟦X⟧ (LaurentQuotientRing O e)) c, IsStd τ → τ.IsPre c → red O e Z = integ (c r) (red O e ∘ h)) ?_
  choose τ s using exists_std 𝔰 O
  choose c a using fun e => exists_pre N (τ e)
  choose x hx using fun e => show ∃ x, red O e (toO O x) = integ (c e r) (red O e ∘ h) from Quot.mk_surjective _
  have key {e e'} (le : e' ≤ e) {τ' : 𝔰.Twist O⟦X⟧ (LaurentQuotientRing O e')} {c'} (s' : IsStd τ') (a' : τ'.IsPre c') : red O e' (toO O (x e)) = integ (c' r) (red O e' ∘ h) := by
    obtain ⟨φ, k⟩ : ∃ φ : LaurentQuotientRing O e →+* LaurentQuotientRing O e', ∀ x, φ (red O e x) = red O e' x := ⟨Ideal.Quotient.factor (Ideal.map_mono (Ideal.pow_le_pow_right le)), fun _ => rfl⟩
    rw [← k, hx, transport (.id _) φ (fun _ => k _) (fun _ => rfl) (fun _ => rfl) (s e) s' (a e) a' ch]
    simp only [k, comp_def]
  obtain ⟨y, k⟩ := LocalMeasure.exists_lim (ArtinSoluble.L.Bdry.ideal (PowerSeriesMaxIdealExtension O) .X) x fun e _ le => red_eq.1 ((hx e).trans (key le (s e) (a e)).symm)
  exact ⟨toO O y, fun e _ _ s a => (red_eq.2 (k e)).symm.trans (key le_rfl s a)⟩

variable (𝔰 O e) in
theorem exists_dist (r : List (MatrixSiteVertex k K N)) : ∃ m : _ → LaurentQuotientRing O e, IsDist (dom p 𝔰.j K N) m ∧ ∀ h, IsCts 𝔰 h → red O e (pre 𝔰 r h) = integ m (red O e ∘ h) :=
  (exists_std 𝔰 O e).elim fun τ s => (exists_pre N τ).elim fun c a => ⟨c r, a.dist r trivial, fun _ ch => red_pre ch r e τ c s a⟩

theorem pre_add (ch : IsCts 𝔰 h) (r : List (MatrixSiteVertex k K N)) {h'} (ch' : IsCts 𝔰 h') : pre 𝔰 r (h + h') = pre 𝔰 r h + pre 𝔰 r h' := red_ext fun e => by
  obtain ⟨m, d, k⟩ := exists_dist 𝔰 O e r
  obtain ⟨⟨Y, t, le⟩, Y', t', le'⟩ := And.intro ch.1 ch'.1
  rw [map_add, k _ ch, k _ ch', k (h + h') ⟨⟨_, t.union t', (support_add _ _).trans (Set.union_subset_union le le')⟩,
    fun e => by rw [map_comp_add]; exact (ch.2 e).add (ch'.2 e)⟩, map_comp_add]
  exact integ_add d (isSchwartz_reduction_of_continuous ch e) (isSchwartz_reduction_of_continuous ch' e)

theorem isCts_comp (ch : IsCts 𝔰 h) (f : 𝕆 O → 𝕆 O') (z : f 0 = 0) (φ : ∀ e, LaurentQuotientRing O e → LaurentQuotientRing O' e) (k : ∀ e x, red O' e (f x) = φ e (red O e x)) : IsCts 𝔰 (f ∘ h) :=
  ⟨ch.1.imp fun _ => .imp id (support_comp_subset z h).trans, fun e => by simpa only [comp_def, k] using (ch.2 e).comp (φ e)⟩

theorem pre_smul (ch : IsCts 𝔰 h) (r : List (MatrixSiteVertex k K N)) (a : 𝕆 O) : pre 𝔰 r (a • h) = a * pre 𝔰 r h := red_ext fun e => by
  obtain ⟨m, d, k⟩ := exists_dist 𝔰 O e r
  rw [map_mul, k _ ch, k (a • h) (isCts_comp ch (a * ·) (mul_zero a) (red O · a * ·) fun _ _ => map_mul _ _ _)]
  exact .trans (congrArg _ (funext fun _ => map_mul (red O e) a _)) (integ_smul d (isSchwartz_reduction_of_continuous ch e) (red O e a))

theorem map_pre (ch : IsCts 𝔰 h) (r : List (MatrixSiteVertex k K N)) (i : O →+* O') [IsLocalHom i] (hi : ∀ x : Witt p, i (algebraMap _ O x) = algebraMap _ O' x) :
    MC.𝕆.map i (pre 𝔰 r h) = pre 𝔰 r (MC.𝕆.map i ∘ h) := red_ext fun e => by
  have (e : ℕ) : ∃ φ : LaurentQuotientRing O e →+* LaurentQuotientRing O' e, ∀ x, red O' e (MC.𝕆.map i x) = φ (red O e x) :=
    ⟨Ideal.quotientMap _ (MC.𝕆.map i) (Ideal.map_le_iff_le_comap.2 fun a m => by
      rw [Ideal.mem_comap, Ideal.mem_comap, ← MC.𝕆.of_C, MC.𝕆.map_of, PowerSeries.map_C, MC.𝕆.of_C]
      exact Ideal.mem_map_of_mem _ (Ideal.le_comap_pow i e (Ideal.pow_right_mono (map_nonunit i) e m))), fun _ => rfl⟩
  choose φ k using this
  obtain ⟨⟨τ, s⟩, τ', s'⟩ := And.intro (exists_std 𝔰 O e) (exists_std 𝔰 O' e)
  obtain ⟨⟨c, a⟩, c', a'⟩ := And.intro (exists_pre N τ) (exists_pre N τ')
  rw [k, red_pre ch r e τ c s a, red_pre (isCts_comp ch _ (map_zero _) (φ ·) k) r e τ' c' s' a',
    transport (PowerSeries.map i) (φ e) (fun x => (k e _).symm.trans (congrArg (red O' e) (MC.𝕆.map_of i x))) (by simp [PowerSeries.algebraMap_apply, hi])
      (fun x => by ext; simp [cyclotomicTwistIdele, MC.onePow]) s s' a a' ch]
  simp only [k, comp_def]

end ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
