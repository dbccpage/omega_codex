import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Defs
open Filter Topology
noncomputable section
namespace ArtinSoluble.L
open Iwasawa
variable {α G H Λ C A : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] [CommRing Λ]
  [NormedField C] [NormedCommRing A] [NormedAlgebra C A] (ι : Λ →+* A)

def integ (x : Iwasawa Λ G) (f : G → C) : A :=
  limUnder atBot fun U : OpenSubgroup G => (proj U x).coeff.sum fun g a => f g.out • ι a

theorem ev_eq_integ (x : Iwasawa Λ G) (χ : Chars G C) : ev ι x χ = integ ι x fun g => (χ g : C) := rfl

namespace Integ
open MonoidAlgebra (single mapDomain)

def S (f : α → C) : MonoidAlgebra Λ α →+ A :=
  .mk' (fun y => y.coeff.sum fun g a => f g • ι a) fun _ _ => Finsupp.sum_add_index' (by simp) (by simp)

@[simp] theorem S_single (f : α → C) (g : α) (a : Λ) : S ι f (single g a) = f g • ι a :=
  Finsupp.sum_single_index (h := fun g a => f g • ι a) (by simp)

theorem S_mapDomain {β : Type} (f : α → C) (φ : β → α) (y : MonoidAlgebra Λ β) :
    S ι f (mapDomain φ y) = S ι (fun b => f (φ b)) y := by
  induction y using MonoidAlgebra.induction_linear <;> simp_all [MonoidAlgebra.mapDomain_add]

theorem S_lin (c : C) (f g : α → C) (y : MonoidAlgebra Λ α) : S ι (fun a => f a + c * g a) y = S ι f y + c • S ι g y := by
  simp [S, Finsupp.sum, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

def Lifts (y : α → MonoidAlgebra Λ G) (l : Filter α) (x : Iwasawa Λ G) : Prop :=
  ∀ U : OpenSubgroup G, ∀ᶠ i in l, mapDomain (QuotientGroup.mk : G → G ⧸ U.toSubgroup) (y i) = proj U x

def riemannSum₃ (x : Iwasawa Λ G) (U : OpenSubgroup G) : MonoidAlgebra Λ G := mapDomain Quotient.out (proj U x)

theorem lifts_riem_atBot (x : Iwasawa Λ G) : Lifts (riemannSum₃ x) atBot x := fun U => (eventually_le_atBot U).mono fun V h => by
  rw [riemannSum₃, ← transition_proj h]
  induction proj V x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, ha, hb, map_add]
  | single g a => simpa using (transition_single Λ h g.out a).symm

def OscillationLe (f : G → C) (U : OpenSubgroup G) (ε : ℝ) : Prop := ∀ g, ∀ u ∈ U, ‖f (g * u) - f g‖ ≤ ε

theorem exists_oscillationLe {p : ℕ} [IsFiniteZpModule p G] {f : G → C} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) : ∃ U, OscillationLe f U ε := by
  have : ∀ᶠ u in 𝓝 (1 : G), ∀ g ∈ (Set.univ : Set G), ‖f (g * u) - f g‖ ≤ ε :=
    isCompact_univ.eventually_forall_of_forall_eventually fun g _ =>
      ((show Continuous fun z : G × G => ‖f (z.2 * z.1) - f z.2‖ by fun_prop).tendsto (1, g)).eventually_le_const (by simpa)
  exact (IsFiniteZpModule.exists_openSubgroup (p := p) this).imp fun U h g u hu => h hu g trivial

variable [IsUltrametricDist A] {ι} {M : ℝ} (hM : ∀ a, ‖ι a‖ ≤ M)
include hM

theorem norm_S [Nonempty α] {f : α → C} {B : ℝ} (h : ∀ g, ‖f g‖ ≤ B) (y) : ‖S ι f y‖ ≤ M * B := by
  have key g a : ‖f g • ι a‖ ≤ M * B := by
    rw [norm_smul, mul_comm]; exact mul_le_mul (hM a) (h g) (norm_nonneg _) ((norm_nonneg _).trans (hM 0))
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (key (Classical.arbitrary _) 0))
    fun _ _ => key _ _

theorem Lifts.dist_le {y : α → MonoidAlgebra Λ G} {l : Filter α} {x : Iwasawa Λ G} (h : Lifts y l x) {f : G → C} {U ε}
    (hf : OscillationLe f U ε) : ∀ᶠ i in l, dist (S ι f (y i)) (S ι f (riemannSum₃ x U)) ≤ M * ε := (h U).mono fun i e => by
  rw [riemannSum₃, ← e, S_mapDomain, S_mapDomain, dist_eq_norm', sub_eq_add_neg, ← neg_one_smul C, ← S_lin]
  refine norm_S hM (fun g => ?_) _
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
  simpa [hu, sub_eq_add_neg] using hf g u u.2

variable [CompleteSpace A] {p : ℕ} [IsFiniteZpModule p G] {f : G → C} (hf : Continuous f)
include p hf

theorem tendsto_riemannSum_integral (x : Iwasawa Λ G) : Tendsto (fun U => S ι f (riemannSum₃ x U)) atBot (𝓝 (integ ι x f)) := by
  suffices ∃ v, Tendsto (fun U => S ι f (riemannSum₃ x U)) atBot (𝓝 v) by
    simp only [riemannSum₃, S_mapDomain] at this ⊢; exact tendsto_nhds_limUnder this
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨d, hd, h⟩ := exists_pos_mul_lt (half_pos hε) M
  obtain ⟨U, hU⟩ := exists_oscillationLe (p := p) hf hd
  refine ⟨Metric.closedBall _ _, (lifts_riem_atBot x).dist_le hM hU, fun a ha b hb => ?_⟩
  rw [Metric.mem_closedBall] at ha hb
  linarith [dist_triangle_right a b (S ι f (riemannSum₃ x U))]

theorem dist_integral_riemannSum_le (x : Iwasawa Λ G) {U ε} (h : OscillationLe f U ε) : dist (integ ι x f) (S ι f (riemannSum₃ x U)) ≤ M * ε :=
  le_of_tendsto ((tendsto_riemannSum_integral hM hf x).dist tendsto_const_nhds) ((lifts_riem_atBot x).dist_le hM h)

theorem Lifts.tendsto {y : α → MonoidAlgebra Λ G} {l : Filter α} {x : Iwasawa Λ G} (h : Lifts y l x) :
    Tendsto (fun i => S ι f (y i)) l (𝓝 (integ ι x f)) := Metric.tendsto_nhds.2 fun ε hε => by
  obtain ⟨d, hd, k⟩ := exists_pos_mul_lt (half_pos hε) M
  obtain ⟨U, hU⟩ := exists_oscillationLe (p := p) hf hd
  filter_upwards [h.dist_le hM hU] with i hi
  linarith [dist_triangle_right (S ι f (y i)) (integ ι x f) (S ι f (riemannSum₃ x U)), dist_integral_riemannSum_le hM hf x hU]

end Integ
open Integ

variable [IsUltrametricDist A] [CompleteSpace A] {ι} {M : ℝ} (hM : ∀ a, ‖ι a‖ ≤ M) {p : ℕ} [IsFiniteZpModule p G] {f g : G → C}
include hM p

theorem norm_integ_le (hf : Continuous f) {B : ℝ} (h : ∀ g, ‖f g‖ ≤ B) (x) : ‖integ ι x f‖ ≤ M * B :=
  le_of_tendsto' (tendsto_riemannSum_integral hM hf x).norm fun _ => norm_S hM h _

theorem integ_add (hf : Continuous f) (x y) : integ ι (x + y) f = integ ι x f + integ ι y f := by
  have : Lifts (fun U => riemannSum₃ x U + riemannSum₃ y U) atBot (x + y) := fun U => by
    filter_upwards [lifts_riem_atBot x U, lifts_riem_atBot y U] with V a b
    rw [MonoidAlgebra.mapDomain_add, a, b, map_add]
  exact tendsto_nhds_unique (this.tendsto hM hf) (by simpa using (tendsto_riemannSum_integral hM hf x).add (tendsto_riemannSum_integral hM hf y))

theorem integ_lin (hf : Continuous f) (hg : Continuous g) (c : C) (x) :
    integ ι x (fun a => f a + c * g a) = integ ι x f + c • integ ι x g :=
  tendsto_nhds_unique (tendsto_riemannSum_integral hM (by fun_prop) x)
    (by simpa only [S_lin] using (tendsto_riemannSum_integral hM hf x).add ((tendsto_riemannSum_integral hM hg x).const_smul c))

theorem integ_integral (x : Iwasawa Λ G) (ψ : LocallyConstant G ℤ) : integ ι x (fun g => (ψ g : C)) = ι (integral x ψ) := by
  obtain ⟨U, hU⟩ := Integral.exists_inv ψ
  have := dist_integral_riemannSum_le hM (f := fun g => (ψ g : C)) (ψ.map Int.cast).continuous x (U := U) (ε := 0)
    fun g u hu => by simp [hU (g * u) g (QuotientGroup.mk_mul_of_mem g hu)]
  rw [mul_zero, dist_le_zero] at this
  rw [this, integral_eq hU, riemannSum₃, S_mapDomain]
  clear this
  induction proj U x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [ha, hb, map_add]
  | single g a => simp [Integral.lev_single', Algebra.smul_def]

theorem integ_push_mul [IsFiniteZpModule p H] (hf : Continuous f) (φ : H →ₜ* G) (χ : Chars H C)
    (h : ∀ k g, f (φ k * g) = χ k * f g) (a : Iwasawa Λ H) (x : Iwasawa Λ G) :
    integ ι (push Λ φ a * x) f = ev ι a χ * integ ι x f := by
  have : Lifts (fun U : _ × _ => .mapDomain φ (riemannSum₃ a U.1) * riemannSum₃ x U.2) (atBot ×ˢ atBot) (push Λ φ a * x) := fun U => by
    obtain ⟨V, hV⟩ := exists_level φ U
    filter_upwards [(lifts_riem_atBot a V).prod_mk (lifts_riem_atBot x U)] with W ⟨e, e'⟩
    rw [map_mul, proj_push φ V U hV, ← e, ← e']
    refine (MonoidAlgebra.mapDomain_mul (QuotientGroup.mk' U.toSubgroup) _ _).trans (congrArg (· * _) ?_)
    induction riemannSum₃ a W.1 using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, ha, hb, map_add]
    | single g a => simp
  refine tendsto_nhds_unique (this.tendsto hM hf) ((((tendsto_riemannSum_integral hM (f := fun k => (χ k : C)) (by fun_prop) a).comp
    tendsto_fst).mul ((tendsto_riemannSum_integral hM hf x).comp tendsto_snd)).congr fun W => ?_)
  simp only [Function.comp]
  induction riemannSum₃ a W.1 using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, ha, hb, map_add, add_mul]
  | single k a => induction riemannSum₃ x W.2 using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [ha, hb, map_add, mul_add]
    | single g b => simp [h, smul_smul, mul_comm (f g)]

end ArtinSoluble.L
