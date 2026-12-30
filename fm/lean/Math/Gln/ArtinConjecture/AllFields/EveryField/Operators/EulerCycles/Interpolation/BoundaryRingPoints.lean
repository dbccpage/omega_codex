import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.BoundedFamilies
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.CyclotomicKernelDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WeakTopology
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
noncomputable section
open scoped Classical PowerSeries
open Filter Topology IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
open ArtinSoluble ArtinSoluble.L
open MC (𝕆 Ints onePow)
open scoped MC
variable {p : ℕ} [Fact p.Prime] {O G : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [CommGroup G] [TopologicalSpace G]

variable (O) in
abbrev PowerSeriesMaxIdealExtension : Ideal O⟦X⟧ := (maximalIdeal O).map (PowerSeries.C (R := O))
variable (O) in
abbrev BB : Type := Bdry (PowerSeriesMaxIdealExtension O) PowerSeries.X

theorem induction_on_mem_II_pow {k : ℕ} {P : O⟦X⟧ → Prop} (add : ∀ a b, P a → P b → P (a + b)) (of : ∀ f, ∀ a ∈ maximalIdeal O ^ k, P (f * .C a)) (x) (m : x ∈ PowerSeriesMaxIdealExtension O ^ k) : P x := by
  rw [← Ideal.map_pow] at m
  suffices ∀ f, P (f * x) by simpa using this 1
  induction m using Submodule.span_induction with intro f
  | mem _ m => obtain ⟨a, m, rfl⟩ := m; exact of f a m
  | zero => simpa using of f 0 (zero_mem _)
  | add _ _ _ _ a b => rw [mul_add]; exact add _ _ (a f) (b f)
  | smul _ _ _ a => rw [smul_eq_mul, ← mul_assoc]; exact a _

instance regular : Bdry.Regular (PowerSeriesMaxIdealExtension O) PowerSeries.X := ⟨fun k a m => by
  refine Set.mem_of_eq_of_mem (by ext; simp) (induction_on_mem_II_pow (P := fun x => (PowerSeries.mk fun n => x.coeff (n + 1)) ∈ PowerSeriesMaxIdealExtension O ^ k) (fun _ _ a b => ?_) (fun f a m => ?_) _ m)
  · exact Set.mem_of_eq_of_mem (by ext; simp) (add_mem a b)
  · rw [← Ideal.map_pow]
    exact Set.mem_of_eq_of_mem (by ext; simp) (Ideal.mul_mem_left _ (PowerSeries.mk fun n => f.coeff (n + 1)) (Ideal.mem_map_of_mem (PowerSeries.C (R := O)) m))⟩

theorem mem_max {s : O⟦X⟧} : s ∈ maximalIdeal O⟦X⟧ ↔ s.constantCoeff ∈ maximalIdeal O := PowerSeries.isUnit_iff_constantCoeff.not

variable (p G) in
structure GroupOverPadicInt where
  l : G →ₜ* Multiplicative ℤ_[p]
  γ : G
  l_γ : l γ = .ofAdd 1

def GroupOverPadicInt.E (D : GroupOverPadicInt p G) [IsFiniteZpModule p G] : Edge p G where
  ℓ := .comp ⟨(PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.toMultiplicative, continuous_subtype_val⟩ D.l
  D := ⊤
  zpFinite := .subgroup _ isClosed_univ
  γ := D.γ
  γ_mem := trivial
  ℓ_γ := show ((D.l D.γ).toAdd : ℚ_[p]) ≠ 0 by simp [D.l_γ]
  norm_le d _ := show ‖(D.l d).toAdd‖ ≤ ‖(D.l D.γ).toAdd‖ from (PadicInt.norm_le_one _).trans (by rw [D.l_γ, toAdd_ofAdd, norm_one])

variable (p) in
def ed₀ : GroupOverPadicInt p (Multiplicative ℤ_[p]) := ⟨.id _, _, rfl⟩

variable (p) in
abbrev RootOfUnityPoint : Type := ℕ × Roots p ℂ_[p]
variable (p) in
def far : Filter (RootOfUnityPoint p) := comap Prod.fst atTop
def root (ξ : RootOfUnityPoint p) : ℂ_[p] := ξ.2.e (.ofAdd (1 / (p : ℚ_[p]) ^ (2 * ξ.1)))

theorem tendsto_two : Tendsto (fun ξ : RootOfUnityPoint p => 2 * ξ.1) (far p) atTop := tendsto_atTop_mono (f := Prod.fst) (fun _ => by omega) tendsto_comap

variable [IsFiniteZpModule p G] (D : GroupOverPadicInt p G) (ξ : RootOfUnityPoint p)

abbrev GroupOverPadicInt.θ : Chars G ℂ_[p] := D.E.θ ξ.2 (2 * ξ.1)

theorem GroupOverPadicInt.θ_γ : (D.θ ξ D.γ).val = root ξ := congrArg (fun a => ((ed₀ p).θ ξ a).val) D.l_γ

theorem GroupOverPadicInt.near (δ : Chars G ℂ_[p]) : Tendsto (fun ξ => D.θ ξ * δ) (far p) (D.E.near ℂ_[p]) := by
  obtain ⟨r, -, l, m⟩ := Chars.exists_ball (p := p) δ
  have t : Tendsto (fun ξ : RootOfUnityPoint p => (ξ.2, δ)) (far p) (𝓟 {y | y.2 ∈ Chars.ball ℂ_[p] (D.E.D : Set G) r}) := tendsto_principal.2 (.of_forall fun _ d _ => m d trivial)
  have := (Vec.FarTwistSite.near_all (E := D.E) (C := ℂ_[p]) l).comp (tendsto_two.prodMk t)
  simpa only [Function.comp_def] using this

theorem GroupOverPadicInt.near_one : Tendsto D.θ (far p) (D.E.near ℂ_[p]) := (D.near 1).congr fun _ => mul_one _

theorem root_lt : ‖root ξ - 1‖ < 1 := by
  obtain ⟨r, -, l, m⟩ := Chars.exists_ball (p := p) ((ed₀ p).θ ξ)
  exact (m (.ofAdd 1) trivial).trans_lt l

theorem exists_root (𝔈 : Loc.Curve p) {n : ℕ} (pos : 0 < n) {ζ : ℂ_[p]} (h : IsPrimitiveRoot ζ (p ^ (2 * n))) : ∃ z, root (n, z) = ζ := by
  obtain ⟨z, hz⟩ := Vec.CoefficientExtension₂.exists_roots 𝔈 1
  have pw (i : ℕ) : root (n, z) ^ i = z.e (.ofAdd (i / (p : ℚ_[p]) ^ (2 * n))) := by
    rw [root, ← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one_div]
  have one (i : ℕ) : root (n, z) ^ i = 1 ↔ p ^ (2 * n) ∣ i := by
    rw [pw, Units.val_eq_one, z.ker, norm_div, div_le_one (norm_pos_iff.2 (pow_ne_zero _ (NeZero.ne _))), Padic.norm_p_pow, ← Int.cast_natCast i,
      Padic.norm_int_le_pow_iff_dvd]
    norm_cast
  obtain ⟨i, -, co, rfl⟩ := (IsPrimitiveRoot.isPrimitiveRoot_iff ⟨(one _).2 dvd_rfl, fun i => (one i).1⟩).1 h
  obtain ⟨u, e⟩ : IsUnit (i : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_pow_right_iff (by omega) _ _).1 co).symm)
  exact (Vec.CoefficientExtension₂.exists_roots 𝔈 u).imp fun z' k => by rw [pw, root, k, hz, e, Units.val_one, PadicInt.coe_one, one_mul, mul_one_div]; rfl

variable [PComplete p O]

theorem exists_chars {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [PComplete p Λ] {ι : Λ →+* ℂ_[p]} (h : IsPoint ι) (χ : G →* Λˣ)
    (one : ∀ g, (χ g).val - 1 ∈ maximalIdeal Λ) : ∃ δ : Chars G ℂ_[p], ∀ g, ι (χ g) = δ g := by
  have : IsTopologicalGroup G := by cases ‹IsFiniteZpModule p G›; infer_instance
  have c : Continuous (ι.toMonoidHom.comp ((Units.coeHom _).comp χ)) := continuous_of_continuousAt_one _ <| Metric.tendsto_nhds.2 fun ε pos => by
    obtain ⟨M, ρ, a, b, h⟩ := h
    obtain ⟨k, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one a b).const_mul M).eventually_lt_const (u := ε) (by simpa)).exists
    obtain ⟨U, m⟩ := Iwasawa.AdicCont.of_sub_one_mem (PComplete.mem_maximalIdeal p Λ) one k
    filter_upwards [U.mem_nhds_one] with g i
    simpa [dist_eq_norm] using (h k _ (m g i)).trans_lt l
  exact ⟨⟨(Units.map ι.toMonoidHom).comp χ, Units.isEmbedding_val₀.continuous_iff.2 c⟩, fun _ => rfl⟩

theorem onePow_one : (onePow (p := p) O (.ofAdd 1)).val = 1 + .X := by
  change PowerSeries.map _ (PowerSeries.binomialSeries ℤ_[p] (1 : ℤ_[p])) = _
  rw [← Nat.cast_one (R := ℤ_[p]), PowerSeries.binomialSeries_nat]; simp

theorem onePow_mem (a : Multiplicative ℤ_[p]) : (onePow O a).val - 1 ∈ maximalIdeal O⟦X⟧ := by
  change PowerSeries.map _ (PowerSeries.binomialSeries ℤ_[p] a.toAdd) - 1 ∈ _
  rw [mem_max, map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]; simp

namespace GroupOverPadicInt
variable (O) in
def sp₀ : Iwasawa O G →+* O⟦X⟧ := Iwasawa.eval PowerSeries.C (maximalIdeal O⟦X⟧) ((onePow O).comp D.l.toMonoidHom)
  (.of_sub_one_mem (PComplete.mem_maximalIdeal p _) fun _ => onePow_mem _)

theorem sp₀_of (g) : D.sp₀ O (Iwasawa.of O g) = onePow O (D.l g) := by apply Iwasawa.eval_of
theorem sp₀_alg (a : O) : D.sp₀ O (algebraMap _ _ a) = .C a := by apply Iwasawa.eval_algebraMap
theorem sp₀_T : D.sp₀ O (D.E.T O) = .X := by
  rw [Edge.T, map_sub, sp₀_of, map_one, show D.E.γ = D.γ from rfl, D.l_γ, onePow_one, add_sub_cancel_left]

theorem sp₀_le : D.E.I O ≤ (PowerSeriesMaxIdealExtension O).comap (D.sp₀ O) := D.E.I_le (fun a m => by rw [Ideal.mem_comap, sp₀_alg]; exact Ideal.mem_map_of_mem _ m)
  fun d _ z => by simp [sp₀_of, show D.l d = 1 from Subtype.ext z]

variable (O) in
def sp : D.E.𝔸 O →+* BB O := Bdry.lift (Bdry.ideal (PowerSeriesMaxIdealExtension O) .X) ((algebraMap _ _).comp (D.sp₀ O))
  (Ideal.map_le_iff_le_comap.2 fun _ m => Ideal.mem_map_of_mem (algebraMap O⟦X⟧ (BB O)) (D.sp₀_le m))
  (by rw [RingHom.comp_apply, sp₀_T]; exact Bdry.isUnit_T _ _)

theorem extends_specialization : Bdry.Extends (D.sp O) (D.sp₀ O) := ⟨Bdry.lift_algebraMap _ _ _ _, D.sp₀_le⟩
end GroupOverPadicInt

variable [Ints p O]

variable (p O) in
abbrev ee : O →+* ℂ_[p] := Ints.e
variable (p O) in
theorem isPoint_ee : IsPoint (ee p O) := Ints.point

theorem norm_le (a) : ‖ee p O a‖ ≤ 1 := (isPoint_ee p O).bdd.elim fun M h => le_of_pow_le_mul_pow (M := M) one_pos fun n => by simpa using h (a ^ n)

theorem norm_lt {a} (m : a ∈ maximalIdeal O) : ‖ee p O a‖ < 1 := by
  obtain ⟨M, r, r0, r1, h⟩ := (isPoint_ee p O).exists_forall
  obtain ⟨ρ, i, j⟩ := exists_between r1
  exact (le_of_pow_le_mul_pow (M := M) (r0.trans_lt i) fun n => by simpa using h ρ i.le n _ (Ideal.pow_mem_pow m n)).trans_lt j

theorem evalAtZetaSubOne_C (ζ : ℂ_[p]) (a : O) : evZ ζ (.C a) = ee p O a := by rw [evZ, tsum_eq_single 0] <;> simp +contextual [PowerSeries.coeff_C]
theorem evalAtZetaSubOne_X (ζ : ℂ_[p]) : evZ ζ (.X : O⟦X⟧) = ζ - 1 := by rw [evZ, tsum_eq_single 1] <;> simp +contextual [PowerSeries.coeff_X]

theorem term_le (a : O) (n : ℕ) : ‖ee p O a * (root ξ - 1) ^ n‖ ≤ ‖root ξ - 1‖ ^ n := by
  rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (norm_le a)

theorem summable_norm_coeff_mul_root_sub_one_pow (s : O⟦X⟧) : Summable fun n => ‖ee p O (s.coeff n) * (root ξ - 1) ^ n‖ :=
  (summable_geometric_of_lt_one (norm_nonneg _) (root_lt ξ)).of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => term_le ξ _ _

variable (O) in
def evH : O⟦X⟧ →+* ℂ_[p] where
  toFun := evZ (root ξ)
  map_one' := by simpa using evalAtZetaSubOne_C (root ξ) (1 : O)
  map_zero' := by simp [evZ]
  map_add' a b := by simp only [evZ, map_add, add_mul]; exact (summable_norm_coeff_mul_root_sub_one_pow ξ a).of_norm.tsum_add (summable_norm_coeff_mul_root_sub_one_pow ξ b).of_norm
  map_mul' a b := .trans (tsum_congr fun n => by
    rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x m => by rw [← (show x.1 + x.2 = n by simpa using m), map_mul, pow_add, mul_mul_mul_comm])
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_coeff_mul_root_sub_one_pow ξ a) (summable_norm_coeff_mul_root_sub_one_pow ξ b)).symm

theorem evalAtRoot_C (a : O) : evH O ξ (.C a) = ee p O a := evalAtZetaSubOne_C _ a
theorem evalAtRoot_X : evH O ξ .X = root ξ - 1 := evalAtZetaSubOne_X _

theorem norm_evalAtRoot_le_one (s) : ‖evH O ξ s‖ ≤ 1 :=
  IsUltrametricDist.norm_tsum_le_of_forall_le fun _ => (term_le ξ _ _).trans (pow_le_one₀ (norm_nonneg _) (root_lt ξ).le)

theorem norm_evalAtRoot_mul_le (f s) : ‖evH O ξ (f * s)‖ ≤ ‖evH O ξ s‖ := by rw [map_mul, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_evalAtRoot_le_one ξ f)

theorem isPoint_evalAtRoot : IsPoint (evH O ξ) := isPoint_of_norm (norm_evalAtRoot_le_one ξ) fun s m => by
  rw [s.eq_shift_mul_X_add_const, map_add, evalAtRoot_C]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((norm_evalAtRoot_mul_le ξ _ _).trans_lt (by rw [evalAtRoot_X]; exact root_lt ξ)) (norm_lt (mem_max.1 m)))

theorem GroupOverPadicInt.evalAtRoot_onePow (g) : evH O ξ (onePow O (D.l g)) = D.θ ξ g := by
  obtain ⟨δ, h⟩ := exists_chars (isPoint_evalAtRoot (O := O) ξ) (onePow (p := p) O) onePow_mem
  have one : δ (.ofAdd 1) = (ed₀ p).θ ξ (.ofAdd 1) := Units.ext (by rw [← h, onePow_one, map_add, map_one, evalAtRoot_X, add_sub_cancel]; rfl)
  have (a : ℤ_[p]) : δ (.ofAdd a) = (ed₀ p).θ ξ (.ofAdd a) := PadicInt.denseRange_natCast.induction_on a
    (isClosed_eq (δ.continuous.comp continuous_ofAdd) (((ed₀ p).θ ξ).continuous.comp continuous_ofAdd)) fun n => by
      rw [← nsmul_one n, ofAdd_nsmul, map_pow, map_pow, one]
  exact (h _).trans (congrArg Units.val (this (D.l g).toAdd))

theorem GroupOverPadicInt.evalAtRoot_specialization (a) : evH O ξ (D.sp₀ O a) = ArtinSoluble.L.ev (ee p O) a (D.θ ξ) := by
  have := IsLocalHom.of_surjective (PowerSeries.constantCoeff.comp (D.sp₀ O)) fun a => ⟨algebraMap _ _ a, by simp [sp₀_alg]⟩
  have := isLocalHom_of_comp (D.sp₀ O) PowerSeries.constantCoeff
  exact RingHom.congr_fun (IsPoint.ext (p := p) ((isPoint_evalAtRoot ξ).comp (D.sp₀ O)) ((isPoint_ee p O).isPoint_evHom (p := p) (D.θ ξ))
    (fun a => by rw [RingHom.comp_apply, sp₀_alg, evalAtRoot_C]; exact (ev_algebraMap (p := p) _ _ _).symm)
    fun g => by rw [RingHom.comp_apply, sp₀_of, evalAtRoot_onePow]; exact (ev_of (p := p) (ee p O) g (D.θ ξ)).symm) a

variable (O) {D} in
def ptsOf {χ : RootOfUnityPoint p → Chars G ℂ_[p]} (h : Tendsto χ (far p) (D.E.near ℂ_[p])) : Pts p (D.E.I O) (D.E.T O) (far p) :=
  ⟨fun ξ a => ArtinSoluble.L.ev (ee p O) a (χ ξ), fun ξ => D.E.t (χ ξ), fun c => h.eventually (D.E.eventually_conv (isPoint_ee p O) c)⟩

variable (p O) in
def pts : Pts p (PowerSeriesMaxIdealExtension O) .X (far p) := ⟨fun ξ => evH O ξ, fun ξ => root ξ - 1, fun c => ((ptsOf O (ed₀ p).near_one).conv c).mono fun ξ h => by
  obtain ⟨M, ρ, a, b, k⟩ := h.small
  refine ⟨⟨_, rfl⟩, evalAtRoot_X ξ, h.ne_zero, root_lt ξ, M, ρ, a, b, fun n => induction_on_mem_II_pow (fun _ _ a b => ?_) fun f a m => (norm_evalAtRoot_mul_le ξ _ _).trans ?_⟩
  · rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  · rw [← (ed₀ p).sp₀_alg, GroupOverPadicInt.evalAtRoot_specialization]
    exact k n _ (Ideal.le_comap_pow (algebraMap O _) n (Ideal.pow_right_mono (fun _ => (ed₀ p).E.algebraMap_mem_I) n m))⟩

variable (p O) in
include p in
theorem isDomain : IsDomain O := (Ints.inj (p := p)).isDomain _

variable (p) in
theorem exists_prim {Y : Type} {f : Y → O} (ne : f ≠ 0) : ∃ (g : Y → O) (y : Y) (c : ℂ_[p]), g y = 1 ∧ ee p O ∘ g = c • ee p O ∘ f := by
  have := isDomain p O
  have := Ints.pid (p := p) (O := O)
  obtain ⟨y₀, ne⟩ := Function.ne_iff.1 ne
  have := Nonempty.intro y₀
  obtain ⟨_, ⟨y, rfl⟩, mx⟩ := wellFounded_gt.has_min (Set.range fun y => Ideal.span {f y}) (Set.range_nonempty _)
  have d (x) : f y ∣ f x := by_contra fun n => mx _ ⟨x, rfl⟩ (lt_of_le_not_ge
    (Ideal.span_singleton_le_span_singleton.2 ((ValuationRing.dvd_total _ _).resolve_left n)) (mt Ideal.span_singleton_le_span_singleton.1 n))
  choose g e using d
  have n : f y ≠ 0 := fun z => ne (by rw [e, z, zero_mul]; rfl)
  refine ⟨g, y, (ee p O (f y))⁻¹, (mul_eq_left₀ n).1 (e y).symm, funext fun x => ?_⟩
  simp [e x, (map_ne_zero_iff (ee p O) Ints.inj).2 n]

theorem near_of_cont {Y : Type} [TopologicalSpace Y] {f : Y → O} (c : Continuous fun y => ee p O (f y)) (e : ℕ) (x) :
    ∀ᶠ y in 𝓝 x, f y - f x ∈ maximalIdeal O ^ e := by
  have := isDomain p O
  have := Ints.pid (p := p) (O := O)
  filter_upwards [Metric.tendsto_nhds.1 (c.tendsto x) ‖ee p O (p ^ e)‖ (norm_pos_iff.2 (by simp [NeZero.ne p]))] with y l
  obtain d | ⟨a, d⟩ := ValuationRing.dvd_total ((p : O) ^ e) (f y - f x)
  · exact Ideal.mem_of_dvd _ d (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p O) e)
  · rw [d, map_mul, norm_mul, dist_eq_norm, map_sub] at l
    exact (l.not_ge (mul_le_of_le_one_right (norm_nonneg _) (norm_le a))).elim

end ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
