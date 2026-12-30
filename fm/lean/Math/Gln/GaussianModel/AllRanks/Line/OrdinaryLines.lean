import Gln.GaussianModel.AllRanks.Line.PointAtInfinity
import Gln.GaussianModel.AllRanks.Line.PolynomialLine
import Gln.GaussianModel.AllRanks.Line.Division
import Gln.GaussianModel.AllRanks.AmbientModel.LucasCongruence

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Line
open RankTwoForms.Planes hiding Frame
open GaussianFoundations.Motives (Qbar)

variable {σ : Scale} {R : (σ → Qbar) → Prop} [PolyClosed R] {k : Lin} [Tensor k] {𝓜 : Ordinary R k} {Q : Width σ} [Q.Linear] {S α : Type} [AddCommGroup S]

variable (𝓜 S) in
structure Ordinary.Sites where
  dom : AddSubgroup Qbar
  res : dom →+ S
  surjective : Function.Surjective res
  powers (c : dom) : Powers R c
  distinct (c : dom) : res c ≠ 0 → Powers R (c : Qbar)⁻¹
  kills {Q : Width σ} [Q.Linear] (F : 𝓜.Frame Q) (c : dom) {θ : ℝ} : res c = 0 → 0 < Q.scale → 0 < θ → F.Kills fun i => (c : Qbar) ^ Q.len θ i

@[simps] def Ordinary.allSites (𝓜 : Ordinary (Adm (τ := σ)) k) : 𝓜.Sites Qbar := ⟨⊤, AddSubgroup.subtype _, fun x => ⟨⟨x, trivial⟩, rfl⟩, by simp, by simp,
  fun {Q} _ F c θ (e : c.1 = 0) _ p => ⟨Powers.adm _ (Q.short_of_ratio (Q.ratio_len p.le)), (F.act_congr .zero <| ((Q.ratio_len p.le).eventually_const_lt p).mono fun i h => by
    simp [e, zero_pow (n := Q.len θ i) fun z => by simp [z] at h]).symm.trans F.act_zero⟩⟩

variable [Countable S]

open Classical in
def pointDiv (x : S) (ε : ℝ) : Divisor (Steps S) S := ⟨Pi.single x (max ε 0), fun y => by rw [Pi.single_apply]; positivity,
  fun _ => continuous_of_discreteTopology, {1}, {x}, isCompact_singleton, by simp, fun y h => ⟨1, rfl, x, rfl, by_contra fun n => h (Pi.single_eq_of_ne' (by simpa using n) _)⟩⟩

@[simp] theorem pointDiv_apply [DecidableEq S] (x y : S) (ε) : pointDiv x ε y = if y = x then max ε 0 else 0 := by
  obtain rfl := Subsingleton.elim ‹DecidableEq S› fun _ _ => Classical.propDecidable _
  classical exact Pi.single_apply x (max ε 0) y

@[simp] theorem mass_pointDiv (x : S) (ε) : (pointDiv x ε).mass = max ε 0 := by classical rw [mass_step (s := {x}) _ (by simp +contextual)]; simp

namespace Ordinary.Sites
variable (Λ : 𝓜.Sites S) (F : 𝓜.Frame Q) (p : 0 < Q.scale)

def lift (x : S) : Λ.dom := Function.surjInv Λ.surjective x
def supp (E : Divisor (Steps S) S) : Finset S := (finite_support_step E).toFinset

@[simp] theorem res_lift (x) : Λ.res (Λ.lift x) = x := Function.surjInv_eq ..
@[simp] theorem mem_supp {E : Divisor (Steps S) S} {x} : x ∈ supp E ↔ 0 < E x := by simp [supp, Divisor.apply_pos]

theorem powers_lift {s : Finset S} : ∀ x ∈ s, Powers R (Λ.lift x) := fun _ _ => Λ.powers _

theorem distinct_lift {s : Set S} : s.Pairwise fun x y => Distinct R (Λ.lift x) (Λ.lift y) := fun x _ y _ n =>
  ⟨fun e => n (by simpa using congrArg Λ.res (Subtype.ext e)), Λ.distinct (Λ.lift x - Λ.lift y) (by simpa [sub_eq_zero])⟩

include p in
theorem model_eq_of_res (s : Finset α) (c c' : α → Λ.dom) (h : ∀ t, Λ.res (c t) = Λ.res (c' t)) (ψ) : F.model 1 s (c ·) ψ = F.model 1 s (c' ·) ψ :=
  eq_of_forall_dist_le fun ε z => have q : 0 < ε / (2 * (s.card + 1)) := by positivity
    (F.motion (fun _ _ => Λ.powers _) (fun _ _ => Λ.powers _) q.le fun t _ => Λ.kills F (c t - c' t) (by simp [h]) p q).trans (by field_simp; simp)

theorem model_one (c : Λ.dom) (ε) : F.model 1 {()} (fun _ => c) (fun _ => ε) = F.kernel Unit 1 c ε := by
  simp [F.model_eq_finsetInf (S := {()}) (fun _ _ => Λ.powers c) (by simp), F.polys_eq_top]

include p in
theorem kernel_eq_of_res (c c' : Λ.dom) (h : Λ.res c = Λ.res c') (ε) : F.kernel Unit 1 c ε = F.kernel Unit 1 c' ε := by
  rw [← model_one, ← model_one, Λ.model_eq_of_res F p _ _ _ fun _ => h]

@[simps width unit sites] def frame : Maass.Frame k (Steps S) S where
  K E := F.model 1 (supp E) (Λ.lift ·) (E · / Q.scale)
  width := Q.scale
  unit := Q.scale⁻¹
  sites := F.sites
  unit_pos := inv_pos.2 p
  countable := F.finite.countable
  on_K _ := F.on_model Λ.powers_lift
  rk_K E := by
    rw [F.rk_model Λ.powers_lift le_rfl fun x _ => div_nonneg (E.nonneg x) p.le, ← Finset.sum_div, ← mass_step E (by simp [Divisor.apply_pos]), inv_mul_eq_div,
      ← max_div_div_right p.le, sub_div, div_self p.ne', zero_div]
  K_sup E E' := by
    rw [F.model_support (S := supp E) (S' := supp (E ⊔ E')) (by simp +contextual [p]), F.model_support (S := supp E') (S' := supp (E ⊔ E')) (by simp +contextual [p]),
      ← F.model_sup Λ.powers_lift Λ.distinct_lift]
    exact F.model_congr (fun _ _ => rfl) fun _ _ => (max_div_div_right p.le ..).symm

theorem frame_K (s : Finset α) (c : α → Λ.dom) (ψ : α → ℝ) : (Λ.frame F p).K (∑ t ∈ s, pointDiv (Λ.res (c t)) (ψ t)) = F.model 1 s (c ·) (ψ · / Q.scale) := by
  classical
  rw [Λ.model_eq_of_res F p s c (fun t => Λ.lift (Λ.res (c t))) (by simp), ← F.model_max,
    ← F.model_merge (S := supp (∑ t ∈ s, pointDiv (Λ.res (c t)) (ψ t)) ∪ s.image (Λ.res ∘ c)) (f := fun t => Λ.res (c t)) Λ.powers_lift (by grind) (by simp)]
  refine (F.model_subset Finset.subset_union_left fun x _ n => div_nonpos_of_nonpos_of_nonneg (not_lt.1 (mt mem_supp.2 n)) p.le).trans (F.model_congr (fun _ _ => rfl) fun x _ => ?_)
  simp only [Divisor.sum_apply, Finset.sum_div, Finset.sum_filter, pointDiv_apply, eq_comm (a := x), ite_div, ← max_div_div_right p.le, zero_div]

theorem frame_K_point (c : Λ.dom) (ε) : (Λ.frame F p).K (pointDiv (Λ.res c) ε) = F.kernel Unit 1 c (ε / Q.scale) := by
  simpa [model_one] using Λ.frame_K F p {()} (fun _ => c) fun _ => ε

@[simp] theorem frame_K_zero : (Λ.frame F p).K 0 = ⊤ := (F.model_of_nonpos (by simp)).trans (F.polys_eq_top (by simp))

variable [Infinite S]

def polys : Polys k (Steps S) S where
  toFrame := Λ.frame F p
  deg v := F.polys Unit (v / Q.scale)
  mono _ _ _ := F.polys_mono (by gcongr)
  K_zero := Λ.frame_K_zero F p
  deg_width := F.polys_eq_top (by simp [p.ne'])
  on_deg _ := F.on_polys
  rk_deg E v l := by
    change rk (F.model .. ⊓ _) = Q.scale⁻¹ * _
    rw [inf_comm, ← F.model_eq_inf, F.rk_model Λ.powers_lift ((div_le_one p).2 l) fun x _ => div_nonneg (E.nonneg x) p.le, ← Finset.sum_div,
      ← mass_step E (by simp [Divisor.apply_pos]), inv_mul_eq_div, ← max_div_div_right p.le, sub_div, zero_div]
  divide E := ⟨_, fun A => (image_quo_model F.toActs (S₁ := supp E) (S₂ := supp A) Λ.powers_lift (fun x => div_nonneg (E.nonneg x) p.le)
    (fun x => div_nonneg (A.nonneg x) p.le) (fun _ => add_div ..) (by simp [p]) (by simp [p]) (by simp [p])).trans <| by
      rw [F.model_eq_inf, inf_comm, ← Finset.sum_div, ← mass_step E (by simp [Divisor.apply_pos]), one_sub_div p.ne']; rfl⟩

theorem exists_diagonals {Q' : Width σ} [Q'.Linear] {F' : 𝓜.Frame Q'} (p' : 0 < Q'.scale) (P : Pair F F') : ∃ D, (Λ.polys F p).Diagonals (Λ.polys F' p') 0 D := by
  have sum (E : Divisor (Steps S) S) : ∑ x ∈ supp E, E x = E.mass := (mass_step E (by simp [Divisor.apply_pos])).symm
  have q (ψ : Profile (Steps S)) : IsMonic R (.N σ) ((Width.N σ).equation (supp (ψ.about 0)) (Λ.lift ·) (ψ.about 0)) ψ.mass := by
    rw [← Divisor.mass_about ψ (0 : S), ← sum]; exact .equation Λ.powers_lift fun _ _ => Divisor.nonneg ..
  have one : Powers R 1 := by simpa using Powers.nat (R := R) 1
  refine ⟨fun ψ => P.diag 1 _ ψ.mass, P.disjoint, fun ψ l l' => P.diag_le p p' l l' one (q ψ), fun ψ l l' => (P.rk_diag p p' l l' one (q ψ)).trans ?_,
    fun {v v' ψ A B} l l' b => P.le_model_sup Λ.powers_lift Λ.powers_lift Λ.distinct_lift Λ.distinct_lift fun y m x n => ?_, fun {v v' α A E} l l' m a b => ?_,
    P.diag_le_polys p p' le_rfl le_rfl one (q _), P.oper fun _ => (shear (-1)).toLinearMap, fun ψ => ?_⟩
  · rw [div_eq_inv_mul, mul_inv]; rfl
  · have le := le_of_isBox b (mem_supp.1 m) (mem_supp.1 n)
    rw [Λ.kernel_eq_of_res F p _ (Λ.lift (y - x) + Λ.lift x) (by simp)]
    refine P.diag_le_kernel p p' l l' one (q ψ) (Λ.powers _) (Λ.powers _) (A.nonneg y) (B.nonneg x) le fun i => ?_
    rw [one_mul, AddSubgroup.coe_add, add_sub_cancel_right]
    exact Finset.dvd_prod_of_mem _ (mem_supp.2 ((add_pos (mem_supp.1 m) (mem_supp.1 n)).trans_le le))
  · have := P.rk_diag_sup (Y := (Λ.frame F p).K E) (S := supp (α.about 0)) (S' := supp A) p p' l l' one Λ.powers_lift Λ.powers_lift (fun x _ => (α.about 0).nonneg x)
      (fun x _ => A.nonneg x) Λ.distinct_lift Λ.distinct_lift (by rwa [sum, Divisor.mass_about]) (by rwa [sum]) fun y i x j => by
        have le := le_of_margin m (mem_supp.1 i) (mem_supp.1 j)
        have z := add_pos (mem_supp.1 i) (mem_supp.1 j)
        rw [one_mul, ← AddSubgroup.coe_add, Λ.kernel_eq_of_res F p _ (Λ.lift (y + x)) (by simp)]
        exact model_le_kernel _ Λ.powers_lift (mem_supp.2 (z.trans_le le)) (by positivity) (by gcongr)
    rwa [sum, sum, Divisor.mass_about, div_eq_inv_mul _ (_ * _), mul_inv] at this
  · rw [show (Λ.polys F p).K (ψ.about 0) = F.multiples Unit (Q.scale / Q.scale) _ from
      (model_eq p Λ.powers_lift fun x _ => (ψ.about 0).nonneg x).trans (by rw [div_self p.ne'])]
    exact ⟨P.diag_le_shear p p' le_rfl le_rfl one (q ψ), P.shear_le_diag p p' le_rfl le_rfl one (q ψ)⟩

variable [Complete k] [IsRich k]

theorem exists_line : ∃ C : Maass.Curve k (Steps S) S, C.IsAdditive ∧ C.IsFull ∧ ∀ {Q : Width σ} [Q.Linear] (F : 𝓜.Frame Q) (p : 0 < Q.scale),
    Λ.frame F p ∈ C.frames ∧ ∀ e, C.KernelAtInfinity (Λ.frame F p) e = F.polys Unit (1 - e / Q.scale) := by
  refine (exists_additive {T | ∃ (Q : Width σ) (_ : Q.Linear) (F : 𝓜.Frame Q) (p : _), (Λ.polys F p).polynomialFlaggedFrame = T} (Translates.comm S) ?_ (fun w p => ?_) ?_).imp
    fun C h => ⟨h.1, h.2.1, fun F p => by simpa only [one_sub_div p.ne'] using! h.2.2 _ ⟨_, ‹_›, F, p, rfl⟩⟩
  · rintro _ ⟨Q, _, F, p, rfl⟩ g
    exact ⟨Q, ‹_›, F.move g, p, Flagged.ext (funext fun _ => F.map_model _) rfl rfl (F.sites_move g) (funext fun _ => polys_move F g _)⟩
  · obtain ⟨Q, _, rfl⟩ := exists_width σ p
    exact ⟨_, ⟨Q, ‹_›, (Ordinary.Frame.exists_fresh Q 𝓜 Set.countable_empty).choose, p, rfl⟩, rfl⟩
  · rintro _ ⟨Q, _, F, p, rfl⟩ _ ⟨Q', _, F', p', rfl⟩ d
    obtain ⟨D, h⟩ := Λ.exists_diagonals F p p' ⟨d⟩
    exact ⟨h.meet, h.cross, h.bezout (Translates.smul_injective 0)⟩

def line : Maass.Curve k (Steps S) S := Λ.exists_line.choose

instance : Λ.line.IsAdditive := Λ.exists_line.choose_spec.1
theorem isFull : Λ.line.IsFull := Λ.exists_line.choose_spec.2.1
theorem frame_mem : Λ.frame F p ∈ Λ.line.frames := (Λ.exists_line.choose_spec.2.2 F p).1
theorem kernelAtInfty_frame (e) : Λ.line.KernelAtInfinity (Λ.frame F p) e = F.polys Unit (1 - e / Q.scale) := (Λ.exists_line.choose_spec.2.2 F p).2 e

end Ordinary.Sites
end Grand
