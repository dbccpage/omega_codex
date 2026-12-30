import Gln.GaussianModel.AllRanks.Line.Shear
import Gln.GaussianModel.AllRanks.AmbientModel.FrameIndependence

noncomputable section
namespace Grand.Line
open GaussianFoundations Maass Filter Polynomial
open RankTwoForms.Planes hiding Frame
open GaussianFoundations.Motives (Qbar)
open scoped TensorProduct Kronecker

variable {σ : Scale} {R : (σ → Qbar) → Prop} {f g : σ → Poly₂ Qbar} {T S : σ → Poly₂ Qbar →ₗ[Qbar] Poly₂ Qbar} {e e' : σ → Qbar[X] →ₗ[Qbar] Qbar[X]}
  {Q Q' : Width σ} {n n' : σ → ℕ} {H H' : σ → Qbar[X]} {a : Qbar} {t t' v v' : ℝ}

theorem ratio_min (h : Q.Ratio n v) (h' : Q.Ratio n' v') : Q.Ratio (fun i => min (n i) (n' i)) (min v v') :=
  (h.min h').congr fun i => by simp [← min_div_div_right]

variable (R) in
inductive IsPoly₂ : (σ → Poly₂ Qbar) → Prop
  | tmul {p q} : IsPoly R p → IsPoly R q → IsPoly₂ fun i => p i ⊗ₜ q i
  | sum {f : σ → ℕ → Poly₂ Qbar} {n : σ → ℕ} : Short n → (∀ j, Short j → IsPoly₂ fun i => f i (j i)) → IsPoly₂ fun i => ∑ j ∈ .range (n i + 1), f i j

variable (R) in
def IsOper₂ (T : σ → Poly₂ Qbar →ₗ[Qbar] Poly₂ Qbar) : Prop := ∀ ⦃p q⦄, IsPoly R p → IsPoly R q → IsPoly₂ R fun i => T i (p i ⊗ₜ q i)

def matrix₂ (Q Q' : Width σ) (T : σ → Poly₂ Qbar →ₗ[Qbar] Poly₂ Qbar) (i : σ) : Matrix (Fin (Q i) × Fin (Q' i)) (Fin (Q i) × Fin (Q' i)) Qbar :=
  .of fun u v => coeff₂ u.1 u.2 (T i ((X ^ v.1.1) ⊗ₜ (X ^ v.2.1)))

namespace IsOper₂

theorem poly (h : IsOper₂ R T) (p : IsPoly₂ R f) : IsPoly₂ R fun i => T i (f i) := by
  induction p with
  | tmul a b => exact h a b
  | sum s _ ih => simp only [map_sum]; exact .sum s ih

theorem id : IsOper₂ R fun _ => .id := fun _ _ => .tmul
theorem comp (h : IsOper₂ R T) (h' : IsOper₂ R S) : IsOper₂ R fun i => T i ∘ₗ S i := fun _ _ a b => h.poly (h' a b)
theorem map (h : IsOper R (e ·)) (h' : IsOper R (e' ·)) : IsOper₂ R fun i => TensorProduct.map (e i) (e' i) := fun _ _ a b => .tmul (h.poly a) (h'.poly b)

variable [PolyClosed R]

theorem cut (n n' : σ → ℕ) : IsOper₂ R fun i => rem₂ (X ^ n i) (X ^ n' i) := map (IsOper.cut n) (IsOper.cut n')
theorem rem (h : IsMonic R Q H t) (h' : IsMonic R Q' H' t') : IsOper₂ R fun i => rem₂ (H i) (H' i) := map h.rem h'.rem

protected theorem shear (h : Powers R a) : IsOper₂ R fun _ => (shear a).toLinearMap := fun p q b c => by
  simp only [AlgHom.toLinearMap_apply, shear_eq_sum]
  exact .sum b.short fun n s => .sum s fun j s' => .tmul ((RankTwoForms.Planes.IsPoly.const (RingClosed.mul (b.coeffs n) (PolyClosed.choose s j))).mul (.X_pow s'))
    ((IsPoly.pow (mul_mem h.mem X_mem_powerRing) (s.mono (.of_forall fun _ => Nat.sub_le ..))).mul c)

theorem mul (h : Powers R a) (p : IsPoly R H) : IsOper₂ R fun i => .mulLeft Qbar (shear a (H i ⊗ₜ 1)) := fun _ _ b c => by
  have e (H : Qbar[X]) : TensorProduct.map (.mulLeft Qbar H) (.mulLeft Qbar (1 : Qbar[X])) = .mulLeft Qbar (H ⊗ₜ 1) := TensorProduct.ext' (by simp)
  simpa only [e, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul, shear_shear_neg] using
    (IsOper₂.shear h).comp ((map (e := fun i => .mulLeft Qbar (H i)) (e' := fun _ => .mulLeft Qbar 1) (.mul p) (.mul .one)).comp (.shear h.neg)) b c

theorem _root_.Grand.Line.IsPoly₂.coeffs (h : IsPoly₂ R f) (u v : σ → ℕ) : R fun i => coeff₂ (u i) (v i) (f i) := by
  induction h with
  | tmul a b => exact RingClosed.mul (a.coeffs u) (b.coeffs v)
  | @sum f n s _ ih => simpa using Coeffs.sum (f := fun i j => C (coeff₂ (u i) (v i) (f i j))) s (fun j l => .const (ih j (s.mono l))) 0

theorem entries [Q.Linear] [Q'.Linear] (h : IsOper₂ R T) : Entries R (matrix₂ Q Q' T) :=
  .of_fun (fun i (u : ℕ × ℕ × ℕ × ℕ) => coeff₂ u.1 u.2.1 (T i ((X ^ u.2.2.1) ⊗ₜ (X ^ u.2.2.2)))) (fun i u => u.2.2.1 ≤ Q i ∧ u.2.2.2 ≤ Q' i)
    (.of_forall fun _ u v => ⟨(u.1, u.2, v.1, v.2), ⟨v.1.2.le, v.2.2.le⟩, rfl⟩) fun _ l =>
      (h (.X_pow (Width.Linear.short.mono (l.mono fun _ => And.left))) (.X_pow (Width.Linear.short.mono (l.mono fun _ => And.right)))).coeffs _ _

end IsOper₂

variable {k : Lin} [Tensor k] {𝓜 : Ordinary R k}

structure Pair (F : 𝓜.Frame Q) (F' : 𝓜.Frame Q') : Prop where
  disjoint : Disjoint F.sites F'.sites

namespace Pair
variable [PolyClosed R] {F : 𝓜.Frame Q} {F' : 𝓜.Frame Q'} (P : Pair F F') {x : Unit → k.M} {M M' : σ → Submodule Qbar (Poly₂ Qbar)}

def oper (T : σ → Poly₂ Qbar →ₗ[Qbar] Poly₂ Qbar) : k.Map Unit Unit :=
  (F.exists_tens F' P.disjoint).choose.op (Ordinary.pairs Q Q') (Ordinary.pairs Q Q') (matrix₂ Q Q' T)

@[simp] theorem oper_zero : P.oper (fun _ => 0) = 0 := RankTwoForms.Planes.Acts.op_zero ..

def Within (M : σ → Submodule Qbar (Poly₂ Qbar)) (x : Unit → k.M) : Prop :=
  ∃ π, IsOper₂ R π ∧ P.oper π x = x ∧ ∀ᶠ i in σ.𝒰, ∀ g, rem₂ (X ^ Q i) (X ^ Q' i) (π i g) ∈ M i

variable {P} in
theorem Within.mono (h : P.Within M x) (l : ∀ᶠ i in σ.𝒰, M i ≤ M' i) : P.Within M' x :=
  h.imp fun _ h => ⟨h.1, h.2.1, (h.2.2.and l).mono fun _ h g => h.2 (h.1 g)⟩

variable [Q.Linear] [Q'.Linear]

theorem on_oper (h : IsOper₂ R T) : (On (F.sites ∪ F'.sites)).HasMap (P.oper T) :=
  (F.exists_tens F' P.disjoint).choose_spec.1 ▸ RankTwoForms.Planes.Acts.hasMap_op _ _ _ fun _ _ => Ordinary.Frame.on_act _ (h.entries.part ..)

theorem oper_congr_on (h : IsOper₂ R T) (e : ∀ᶠ i in σ.𝒰, ∀ g ∈ rect 1 1 (Q i) (Q' i), T i g = S i g) : P.oper T = P.oper S :=
  RankTwoForms.Planes.Acts.op_congr _ _ _ h.entries <| e.mono fun _ e => Matrix.ext fun _ _ => congrArg _ (e _ (tmul_mem_rect (one_dvd _) (one_dvd _) (by simp) (by simp)))

theorem oper_congr (h : IsOper₂ R T) (e : ∀ᶠ i in σ.𝒰, ∀ g, T i g = S i g) : P.oper T = P.oper S := P.oper_congr_on h (e.mono fun _ e g _ => e g)

theorem oper_map (h : IsOper R (e ·)) (h' : IsOper R (e' ·)) (x) :
    P.oper (fun i => TensorProduct.map (e i) (e' i)) x = F.oper Unit Unit (e ·) (F'.oper Unit Unit (e' ·) x) := by
  rw [F.oper_eq_act, F'.oper_eq_act]
  exact congr($((F.exists_tens F' P.disjoint).choose_spec.2 _ _ (h.entries Width.Linear.short) (h'.entries Width.Linear.short)) x)

theorem oper_rem {U U' : Width σ} (h : IsMonic R U H t) (h' : IsMonic R U' H' t') (x) : P.oper (fun i => rem₂ (H i) (H' i)) x = F.rem Unit H (F'.rem Unit H' x) :=
  P.oper_map h.rem h'.rem x

theorem oper_left (h : IsOper R (e ·)) (x) : P.oper (fun i => TensorProduct.map (e i) .id) x = F.oper Unit Unit (e ·) x :=
  (P.oper_map h .id x).trans congr(F.oper Unit Unit (e ·) ($(F'.oper_id) x))

theorem oper_right (h : IsOper R (e ·)) (x) : P.oper (fun i => TensorProduct.map .id (e i)) x = F'.oper Unit Unit (e ·) x :=
  (P.oper_map .id h x).trans congr($(F.oper_id) _)

theorem oper_oper_cut (h : IsOper₂ R T) (h' : IsOper₂ R S) (x) : P.oper T (P.oper S x) = P.oper (fun i => T i ∘ₗ rem₂ (X ^ Q i) (X ^ Q' i) ∘ₗ S i) x := by
  rw [oper, oper, RankTwoForms.Planes.Acts.op_op _ _ _ _ h.entries h'.entries, oper]
  congr 2; ext i u v
  simp only [matrix₂, Matrix.mul_apply, Matrix.of_apply, LinearMap.comp_apply, ← sum_coeff₂, map_sum, map_smul, smul_eq_mul, mul_comm]

namespace Within
variable {P} (w : P.Within M x)
include w

theorem congr (h : IsOper₂ R T) (h' : IsOper₂ R S) (e : ∀ᶠ i in σ.𝒰, M i ≤ (T i).eqLocus (S i)) : P.oper T x = P.oper S x := by
  obtain ⟨π, o, f, m⟩ := w
  rw [← f, P.oper_oper_cut h o, P.oper_oper_cut h' o]
  exact congr($(P.oper_congr (S := fun i => S i ∘ₗ rem₂ (X ^ Q i) (X ^ Q' i) ∘ₗ π i) (h.comp ((IsOper₂.cut Q Q').comp o)) ((m.and e).mono fun _ h g => h.2 (h.1 g))) x)

theorem eq_zero (h : IsOper₂ R T) (e : ∀ᶠ i in σ.𝒰, M i ≤ LinearMap.ker (T i)) : P.oper T x = 0 :=
  (w.congr (S := fun _ => 0) h (fun _ _ _ q => by simpa using IsPoly₂.tmul .zero q) e).trans congr($P.oper_zero x)

theorem oper_oper (h : IsOper₂ R T) (h' : IsOper₂ R S) (l : ∀ᶠ i in σ.𝒰, M i ≤ (rect 1 1 (Q i) (Q' i)).comap (S i)) :
    P.oper T (P.oper S x) = P.oper (fun i => T i ∘ₗ S i) x :=
  (P.oper_oper_cut h h' x).trans (w.congr (h.comp ((IsOper₂.cut _ _).comp h')) (h.comp h') (l.mono fun i l _ m => congrArg (T i) (rem₂_of_mem (l m))))

end Within

omit [Q'.Linear] in
theorem exists_projection (q : IsMonic R Q H t) (r : Q.Ratio n v) (m : x ∈ F.multiples Unit v H) :
    ∃ e : σ → Qbar[X] →ₗ[Qbar] Qbar[X], IsOper R (e ·) ∧ F.oper Unit Unit (e ·) x = x ∧ ∀ i p, H i ∣ e i p %ₘ X ^ Q i ∧ (e i p %ₘ X ^ Q i).degree < n i := by
  have o := IsOper.id.sub q.rem
  have c := o.comp (.cut fun i => min (n i) (Q i))
  have e := F.oper_rem_X_pow (κ' := Unit) o (fun i => min (n i) (Q i)) x
  rw [F.mem_multiples_iff, ← F.polys_min_one, F.mem_polys] at m
  rw [F.rem_X_pow (ratio_min r Q.ratio_self), m.1, F.oper_sub .id q.rem, F.oper_id] at e
  refine ⟨fun i => (c.linear i).mk', c, e.symm.trans (by simpa using! m.2), fun i p => ?_⟩
  have l := ((degree_sub_le _ _).trans (max_le le_rfl (degree_modByMonic_le_left (q := H i)))).trans_lt (degree_cut_lt p (min (n i) (Q i)))
  rw [IsLinearMap.mk'_apply, cut_eq_self (l.trans_le (Nat.cast_le.2 (min_le_right ..)))]
  exact ⟨dvd_sub_comm.1 (dvd_modByMonic_sub ..), l.trans_le (Nat.cast_le.2 (min_le_left ..))⟩

theorem within_rect (q : IsMonic R Q H t) (q' : IsMonic R Q' H' t') (r : Q.Ratio n v) (r' : Q'.Ratio n' v') (m : x ∈ F.multiples Unit v H)
    (m' : x ∈ F'.multiples Unit v' H') : P.Within (fun i => rect (H i) (H' i) (n i) (n' i)) x := by
  obtain ⟨e, o, f, h⟩ := exists_projection q r m
  obtain ⟨e', o', f', h'⟩ := exists_projection q' r' m'
  refine ⟨_, .map o o', by rw [P.oper_map o o', f', f], .of_forall fun i g => ?_⟩
  induction g using TensorProduct.inductionOn with
  | add f g a b => simpa only [map_add] using add_mem a b
  | tmul p q => exact tmul_mem_rect (h i p).1 (h' i q).1 (h i p).2 (h' i q).2

omit [Q'.Linear] in
theorem multiples_one : F.multiples Unit v (fun _ => 1) = F.polys Unit v := F.model_zero (S := (∅ : Finset Unit)) (s := 0)

theorem within_polys (r : Q.Ratio n v) (r' : Q'.Ratio n' v') (m : x ∈ F.polys Unit v ⊓ F'.polys Unit v') : P.Within (fun i => rect 1 1 (n i) (n' i)) x :=
  P.within_rect .one .one r r' (multiples_one (F := F) ▸ m.1) (multiples_one (F := F') ▸ m.2)

theorem within_top (x) : P.Within (fun i => rect 1 1 (Q i) (Q' i)) x :=
  P.within_polys Q.ratio_self Q'.ratio_self (by simp [F.polys_eq_top, F'.polys_eq_top])

namespace Within
variable {P} (w : P.Within M x) (o : IsOper₂ R S) (fit : ∀ᶠ i in σ.𝒰, M i ≤ (rect 1 1 (Q i) (Q' i)).comap (S i))
include w o fit

theorem oper_eq_zero (h : IsOper₂ R T) (e : ∀ᶠ i in σ.𝒰, M i ≤ LinearMap.ker (T i ∘ₗ S i)) : P.oper T (P.oper S x) = 0 :=
  (w.oper_oper h o fit).trans (w.eq_zero (h.comp o) e)

theorem mem_multiples (q : IsMonic R Q H t) (r : Q.Ratio n v) (r' : Q'.Ratio n' v') (l : ∀ᶠ i in σ.𝒰, M i ≤ (rect (H i) 1 (n i) (n' i)).comap (S i)) :
    P.oper S x ∈ F.multiples Unit v H ⊓ F'.polys Unit v' := by
  have key {T} (h : IsOper₂ R T) (e : ∀ i (p q : Qbar[X]), H i ∣ p → p.degree < n i → q.degree < n' i → T i (p ⊗ₜ q) = 0) : P.oper T (P.oper S x) = 0 :=
    w.oper_eq_zero o fit h (l.mono fun i l _ m => rect_le (M := LinearMap.ker (T i)) (fun p q a _ => e i p q a) (l m))
  have c (n : σ → ℕ) : IsOper R fun i => ⇑(.id - modByMonicHom (X ^ n i) : Qbar[X] →ₗ[Qbar] Qbar[X]) := IsOper.id.sub (.cut n)
  have mem {Q : Width σ} [Q.Linear] (F : 𝓜.Frame Q) {n v y} (r : Q.Ratio n v) (h : F.oper Unit Unit (fun i p => p - p %ₘ X ^ n i) y = 0) : y ∈ F.polys Unit v := by
    rw [F.oper_sub .id (.cut n), F.oper_id] at h
    rw [F.mem_polys, ← F.rem_X_pow r]; exact (sub_eq_zero.1 h).symm
  refine ⟨F.mem_multiples_iff.2 ⟨mem F r ((P.oper_left (c n) _).symm.trans (key (.map (c n) .id) fun i p _ _ d _ => ?_)),
    (P.oper_left (e := fun i => modByMonicHom (H i)) q.rem _).symm.trans (key (.map q.rem .id) fun i p _ d _ _ => ?_)⟩,
    mem F' r' ((P.oper_right (c n') _).symm.trans (key (.map .id (c n')) fun i _ p _ _ d => ?_))⟩
  · simp [cut_eq_self d]
  · simp [(modByMonic_eq_zero_iff_dvd (q.monic i)).2 d]
  · simp [cut_eq_self d]

theorem mem_polys (r : Q.Ratio n v) (r' : Q'.Ratio n' v') (l : ∀ᶠ i in σ.𝒰, M i ≤ (rect 1 1 (n i) (n' i)).comap (S i)) :
    P.oper S x ∈ F.polys Unit v ⊓ F'.polys Unit v' := multiples_one (F := F) ▸ w.mem_multiples o fit .one r r' l

end Within
end Pair
end Grand.Line
