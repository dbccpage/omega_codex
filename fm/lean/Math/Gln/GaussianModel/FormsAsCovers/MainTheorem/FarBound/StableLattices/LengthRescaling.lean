import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.ArrowSequences

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Words
open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Orders
open scoped NNReal

variable {K Φ G Arr B J I E : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {Λ : Degrees K Φ} {A : Subring Φ} {Q : Set Site} {t e : ℝ≥0}

namespace Lat
variable (P : Lat Λ)

variable (t) in
abbrev scale : Lat Λ := { P with V := Words.unit P.V t, finite n := ENNReal.mul_ne_top ENNReal.coe_ne_top (P.finite n), onto n := mul_eq_zero_of_right _ (P.onto n) }

theorem len_scale : (P.scale t).base.space.len = t * P.base.space.len := ENNReal.toReal_mul (a := t) (b := length P.V P.hi P.lo)

variable {P} (pos : 0 < t)
include pos

theorem span_scale (Z) : (P.scale t).span A Z = P.span A Z := le_antisymm
  ((length P.V).closed_closure _ ((Gauge.closure_right ..).trans ((mul_eq_zero_iff_left (ENNReal.coe_ne_zero.2 pos.ne')).1 ((length (Words.unit P.V t)).closure_self _))))
  ((length (Words.unit P.V t)).closed_closure _ ((Gauge.closure_right ..).trans (mul_eq_zero_of_right _ ((length P.V).closure_self _))))

theorem type_scale (tame : Λ.IsTame A) (ω : G → Module.End P.V.R P.N) : (((P.scale t).pair tame).ops ω).type = (t : ℝ) • ((P.pair tame).ops ω).type := by
  rw [show (P.scale t).pair tame = ⟨(P.pair tame).hi, (P.pair tame).lo, ENNReal.mul_ne_top ENNReal.coe_ne_top (P.pair tame).finite⟩ by
    unfold pair; congr 1 <;> exact span_scale pos _]
  exact Ops.type_unit ((P.pair tame).ops ω)

theorem Tight.scale {η} (h : P.Tight A η) : (P.scale t).Tight A (t * η) := by
  refine ⟨mul_nonneg t.2 h.nonneg, ?_, fun Z z => ?_⟩ <;> simp only [span_scale pos, ENNReal.ofReal_mul t.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exacts [mul_le_mul_right h.ker t, mul_le_mul_right (h.coker ⟨z.1, z.2, z.3⟩) t]

theorem _root_.FormsAsCovers.Summit.Far.Wide.Fills.scale (h : Wide.Fills A P e) : Wide.Fills A (P.scale t) (t * e) := by
  refine ⟨fun Z z => ?_, ?_⟩ <;> rw [span_scale pos]
  exacts [mul_le_mul_right (h.row ⟨z.1, z.2, z.3⟩) t, mul_le_mul_right h.pure t]

end Lat

theorem dim_scale {G' V V' T} {X : Ops G V} {Y : Ops G V'} {U : Formula G'} (e : X.type = (t : ℝ) • Y.type) (j : G' → G) (m : Made T U) :
    (X.comap j).space.dim (U (X.comap j).tuple) = t * (Y.comap j).space.dim (U (Y.comap j).tuple) := by
  obtain ⟨s, eq⟩ := Words.Ops.exists_system m
  rw [eq, eq]
  change (X.comap j).type s = t * (Y.comap j).type s
  rw [X.comap_type j, Y.comap_type j, e]; simp only [renamed, Pi.smul_apply, smul_eq_mul]

theorem sup_scale {G' V V' T} {X : Ops G V} {Y : Ops G V'} {U : Formula G'} (e : X.type = (t : ℝ) • Y.type) (j : G' → G) (m : Made T U) (y) :
    (X.comap j).space.dim (((X.comap j).act y).range ⊔ U (X.comap j).tuple) = t * (Y.comap j).space.dim (((Y.comap j).act y).range ⊔ U (Y.comap j).tuple) :=
  dim_scale e j ((made_side (mem_polys y) true).sup (made_univ m))

namespace Case
variable (X : Case K Φ Arr B J I E Q) (part : Fin 3 → Option B)

variable (t) in
abbrev scale : Case K Φ Arr B J I E Q := ⟨X.Λ, X.F, X.R, X.P.scale t, X.w, X.keeps, X.comm⟩

theorem single_commutes : X.single.Commutes (B := B) .inl (Sum.elim 0 (Sum.elim 1 fun i => (part i.1).elim 0 .of)) := by
  rintro (_ | j | i) n a
  exacts [(n rfl).elim, Pair.commute (X.comm j _ ((lies_move _ (Nominal.lies (X.F.arrow a))).mono
    ((Set.image_subset_range ..).trans X.F.aside.subset_compl_left))), Pair.commute ((X.F.comm _ a).map _)]

theorem lift_type (p) : (X.lift part).type p = ((X.R.nonempty fun _ : Unit => X.single.comap .inl).choose.word () X.single.op
    (Sum.elim 0 (Sum.elim 1 fun i => (part i.1).elim 0 .of))).type (p.subst (FreeRing.map .inr)) := by
  refine .trans ?_ (congrFun (Ops.comap_type _ _) p); exact congrArg (Ops.type · p) rfl

set_option maxHeartbeats 800000 in
theorem type_scale (pos : 0 < t) : ((X.scale t).lift part).type = (t : ℝ) • (X.lift part).type := funext fun p => by
  have same := X.R.unique (X.R.nonempty fun _ : Unit => (X.scale t).single.comap .inl).choose_spec (X.R.nonempty fun _ : Unit => X.single.comap .inl).choose_spec .inl _ (i := ()) (i' := ())
    (X.scale t).single.op X.single.op rfl rfl ((X.scale t).single_commutes part) (X.single_commutes part) (NNReal.coe_pos.2 pos) (Lat.type_scale pos ..)
  rw [Pi.smul_apply, lift_type, lift_type]; exact congrFun same _

theorem excess_scale (pos : 0 < t) {T U} (m : Made T U) (o p) : (X.scale t).excess part o U p = t * X.excess part o U p := by
  have e := X.type_scale part pos
  unfold excess
  with_reducible exact (congrArg₂ HSub.hSub (sup_scale e (onPart p) m (.of (.inr (.inl o)))) (dim_scale e (onPart p) m)).trans (mul_sub ..).symm

end Case
end FormsAsCovers.Summit.Far.Words

namespace FormsAsCovers.Summit.Far.Cone
open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent Grand.Variety Words
open scoped NNReal

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Boxes.Surface K F P} {r : ℕ} {D₀ : S.Excess} {Λ : Degrees K (Ser F)} {Y : Lat Λ} {t : ℝ≥0} (pos : 0 < t)

abbrev Graded.scale (B : Graded S r D₀ Y.φ) : Graded S r D₀ (V := (Y.scale t).V) (Y.scale t).φ := ⟨(rescale B.sheet pos).rows, B.out, B.eq⟩

theorem Inside.scale {f n a η} {X : Boxes.Cross S f} {B : Graded S r D₀ Y.φ} (h : Inside n a X η Y B) : Inside n a X (t * η) (Y.scale t) (B.scale pos) :=
  ⟨mul_eq_zero_of_right _ h.1, by rw [ENNReal.ofReal_mul t.coe_nonneg, ENNReal.ofReal_coe_nnreal]; exact mul_le_mul_right h.2 t⟩

end FormsAsCovers.Summit.Far.Cone
