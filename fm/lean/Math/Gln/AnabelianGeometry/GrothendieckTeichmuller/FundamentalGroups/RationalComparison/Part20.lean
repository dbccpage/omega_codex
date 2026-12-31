import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
import Mathlib.Analysis.Normed.Module.Connected
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory
namespace R

private theorem v0k (k : Fin 2) : v0 k = 2 / 3 := by
  fin_cases k <;> simp [v0, dg]

private theorem exists_int_inverse_of_ne_zero {q : ℚ} (h : RationalScalarCondition q) (h0 : q ≠ 0) : ∃ m : ℤ, (m : ℝ) * (q : ℝ) = 1 := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have : (m : ℚ) * q = 1 := by rw [← hm]; exact inv_mul_cancel₀ h0
  exact_mod_cast this

private theorem ok {K : Type} (ρ : K ↪ ℚ) (h : Adm ρ) (w : V) (hw : ¬ Lat 1 w) :
    IsAdmissibleTuple fun i => v0 + (ρ i : ℝ) • w := by
  refine ⟨fun i hl => hw fun k => ?_, fun i j hij => ⟨fun hl => hw fun k => ?_, fun hl => hw fun k => ?_⟩⟩
  · obtain ⟨m, hm⟩ := exists_int_inverse_of_ne_zero (h.1 i).2 (mul_ne_zero (by norm_num) (h.1 i).1)
    obtain ⟨a, ha⟩ := hl k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v0k] at ha
    refine ⟨3 * m * a - 2 * m, ?_⟩
    push_cast at hm ha ⊢
    linear_combination (-(w k)) * hm + 3 * m * ha
  · obtain ⟨m, hm⟩ := exists_int_inverse_of_ne_zero (h.2 i j).1 (sub_ne_zero.2 fun e => hij (ρ.injective e))
    obtain ⟨a, ha⟩ := hl k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v0k] at ha
    refine ⟨2 * m * a, ?_⟩
    push_cast at hm ha ⊢
    linear_combination (-(w k)) * hm + m * ha
  · obtain ⟨a, ha⟩ := hl k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v0k] at ha
    by_cases h0 : ρ i + ρ j = 0
    · exfalso
      have h1 : (ρ i : ℝ) + ρ j = 0 := by exact_mod_cast h0
      have h2 : (2 : ℝ) = 3 * a := by
        push_cast at ha
        linear_combination (3 / 2) * ha - (3 / 2) * w k * h1
      have h3 : (2 : ℤ) = 3 * a := by exact_mod_cast h2
      omega
    · obtain ⟨m, hm⟩ := exists_int_inverse_of_ne_zero (h.2 i j).2 (mul_ne_zero (by norm_num) h0)
      refine ⟨6 * m * a - 4 * m, ?_⟩
      push_cast at hm ha ⊢
      linear_combination (-(w k)) * hm + 3 * m * ha

private theorem den {K : Type} [Finite K] (ρ : K → ℚ) : ∃ n, Den n ρ := by
  have := Fintype.ofFinite K
  refine ⟨∏ i, (ρ i).den, Finset.prod_pos fun i _ => (ρ i).den_pos, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (ρ i).den) (Finset.mem_univ i)
  refine ⟨(ρ i).num * c, ?_⟩
  rw [hc]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

private theorem admissible_affine_combination {K J : Type} {ρ : Option K ↪ ℚ} {α β : J → ℚ} {η : J ↪ ℚ} (h : Two ρ α β η)
    (u w : V) (hw : ¬ Lat 1 w) (hu : ∀ i, ¬ Lat 2 (u - (v0 + (ρ (some i) : ℝ) • w))) :
    IsAdmissibleTuple fun j => v0 + (α j : ℝ) • (u - v0) + (β j : ℝ) • w := by
  refine ⟨fun j hl => ?_, fun j l hjl => ⟨fun hl => ?_, fun hl => ?_⟩⟩
  · obtain ⟨h0, i, hi⟩ := h.pos j
    obtain ⟨m, hm⟩ := exists_int_inverse_of_ne_zero (h.two j j).1 (by positivity)
    have hi' : (α j : ℝ) * ρ (some i) + β j = 0 := by exact_mod_cast hi
    refine hu i fun k => ?_
    obtain ⟨a, ha⟩ := hl k
    refine ⟨3 * m * a - 2 * m, ?_⟩
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v0k] at ha ⊢
    push_cast at hm ha ⊢
    linear_combination (-(u k - (2 / 3 + ρ (some i) * w k))) * hm + 6 * m * ha - 6 * m * w k * hi'
  · by_cases e : α j = α l
    · obtain ⟨m, hm⟩ := exists_int_inverse_of_ne_zero (h.adm.2.2 j l).1 (sub_ne_zero.2 fun e => hjl (η.injective e))
      rw [h.val, h.val, e] at hm
      refine hw fun k => ?_
      obtain ⟨a, ha⟩ := hl k
      refine ⟨2 * m * a, ?_⟩
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v0k, e] at ha
      push_cast at hm ha ⊢
      linear_combination (-(w k)) * hm + m * ha
    · obtain ⟨i, hi⟩ := (h.two j l).2.2.2 e
      obtain ⟨m, hm⟩ := exists_int_inverse_of_ne_zero (h.two j l).2.1 (sub_ne_zero.2 e)
      have hi' : ((α j : ℝ) - α l) * ρ (some i) + (β j - β l) = 0 := by exact_mod_cast hi
      refine hu i fun k => ?_
      obtain ⟨a, ha⟩ := hl k
      refine ⟨m * a, ?_⟩
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v0k] at ha ⊢
      push_cast at hm ha ⊢
      linear_combination (-(u k - (2 / 3 + ρ (some i) * w k))) * hm + m * ha - m * w k * hi'
  · obtain ⟨i, hi⟩ := (h.two j l).2.2.1
    have h0 := (h.pos j).1
    have h1 := (h.pos l).1
    obtain ⟨m, hm⟩ := exists_int_inverse_of_ne_zero (h.two j l).1 (by positivity)
    have hi' : ((α j : ℝ) + α l) * ρ (some i) + (β j + β l) = 0 := by exact_mod_cast hi
    refine hu i fun k => ?_
    obtain ⟨a, ha⟩ := hl k
    refine ⟨3 * m * a - 2 * m, ?_⟩
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v0k] at ha ⊢
    push_cast at hm ha ⊢
    linear_combination (-(u k - (2 / 3 + ρ (some i) * w k))) * hm + 3 * m * ha - 3 * m * w k * hi'

private theorem countable_scaledLattice (n : ℤ) : {v : V | Lat n v}.Countable :=
  (Set.countable_range fun (m : Fin 2 → ℤ) => (fun k => ((n * m k : ℤ) : ℝ) : V)).mono fun v hv => by
    choose m hm using hv
    exact ⟨m, funext fun k => (hm k).symm⟩

private theorem pc {S : Set V} (h : S.Countable) : PathConnectedSpace (Sᶜ : Set V) :=
  isPathConnected_iff_pathConnectedSpace.1 (h.isPathConnected_compl_of_one_lt_rank (by simp))

private theorem pcU : PathConnectedSpace (X Unit) := by
  have := pc (countable_scaledLattice 1)
  exact Function.Surjective.pathConnectedSpace
    (f := fun x : ℍ × ({v : V | Lat 1 v}ᶜ : Set V) =>
      (⟨(x.1, fun _ => x.2.1), fun _ => x.2.2, fun _ _ h => (h rfl).elim⟩ : X Unit))
    (fun x => ⟨(x.1.1, ⟨x.1.2 (), x.2.1 ()⟩), rfl⟩) (by fun_prop)

private theorem pcF {K : Type} [Finite K] (x : X (Option K)) : PathConnectedSpace (MovingPointFibre x none) := by
  let S : Set V := {v | Lat 1 v} ∪ ⋃ i, ((fun v => v - x.1.2 (some i)) ⁻¹' {v | Lat 2 v} ∪
    (fun v => x.1.2 (some i) - v) ⁻¹' {v | Lat 2 v} ∪ (fun v => v + x.1.2 (some i)) ⁻¹' {v | Lat 2 v})
  have hS : S.Countable := (countable_scaledLattice 1).union (Set.countable_iUnion fun i =>
    (((countable_scaledLattice 2).preimage sub_left_injective).union ((countable_scaledLattice 2).preimage sub_right_injective)).union
      ((countable_scaledLattice 2).preimage (add_left_injective _)))
  have hm : ∀ v, v ∈ Sᶜ ↔ ¬ Lat 1 v ∧ ∀ i, (¬ Lat 2 (v - x.1.2 (some i)) ∧ ¬ Lat 2 (x.1.2 (some i) - v)) ∧
      ¬ Lat 2 (v + x.1.2 (some i)) := fun v => by
    simp only [S, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Set.mem_setOf_eq,
      not_or, not_exists]
  have := pc hS
  have hok : ∀ v ∈ Sᶜ, IsAdmissibleTuple fun o : Option K => o.elim v fun i => x.1.2 (some i) := by
    intro v hv
    obtain ⟨h1, h2⟩ := (hm v).1 hv
    refine ⟨?_, ?_⟩
    · rintro (_ | i)
      exacts [h1, x.2.1 _]
    · rintro (_ | i) (_ | j) h
      · exact (h rfl).elim
      · exact ⟨(h2 j).1.1, (h2 j).2⟩
      · exact ⟨(h2 i).1.2, by rw [add_comm]; exact (h2 i).2⟩
      · exact x.2.2 _ _ h
  refine Function.Surjective.pathConnectedSpace
    (f := fun v : (Sᶜ : Set V) => (⟨⟨(x.1.1, _), hok v.1 v.2⟩, rfl, by
      rintro (_ | i) h
      exacts [(h rfl).elim, rfl]⟩ : MovingPointFibre x none)) (fun y => ⟨⟨y.1.1.2 none, (hm _).2 ⟨y.1.2.1 _, fun i => ?_⟩⟩, ?_⟩) ?_
  · rw [← y.2.2 (some i) (by simp)]
    exact ⟨⟨(y.1.2.2 _ _ (by simp)).1, (y.1.2.2 _ _ (by simp)).1⟩, (y.1.2.2 _ _ (by simp)).2⟩
  · refine Subtype.ext (Subtype.ext (Prod.ext y.2.1.symm (funext ?_)))
    rintro (_ | i)
    exacts [rfl, (y.2.2 (some i) (by simp)).symm]
  · refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_const.prodMk (continuous_pi ?_)) _) _
    rintro (_ | i)
    exacts [continuous_subtype_val, continuous_const]

private def kk {K : Type} {ρ : Option K ↪ ℚ} (z : RationalTupleSpace ρ) : C(MovingPointFibre z.1.2 none, RationalTupleSpace ρ) :=
  ⟨fun y => ⟨(z.1.1, y.1), y.2.1.trans z.2.1, fun i => (y.2.2 (some i) (by simp)).trans (z.2.2 i)⟩,
    Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _⟩

private theorem pcO {K : Type} [Finite K] (ρ : Option K ↪ ℚ) (h : Adm ρ) : PathConnectedSpace (RationalTupleSpace ρ) := by
  have hU := pcU
  let σ : X Unit → RationalTupleSpace ρ := fun z =>
    ⟨(z, ⟨(z.1.1, fun i => v0 + (ρ i : ℝ) • z.1.2 ()), ok ρ h _ (z.2.1 ())⟩), rfl, fun _ => rfl⟩
  have hσ : Continuous σ :=
    Continuous.subtype_mk (continuous_id.prodMk (Continuous.subtype_mk (by fun_prop) _)) _
  have hj : ∀ z : RationalTupleSpace ρ, Joined z (σ z.1.1) := fun z => by
    have := pcF z.1.2
    obtain ⟨p⟩ := PathConnectedSpace.joined (fb0 z.1.2 none) ⟨(σ z.1.1).1.2, z.2.1.symm, by
      rintro (_ | i) h
      exacts [(h rfl).elim, (z.2.2 i).symm]⟩
    exact ⟨p.map (kk z).continuous⟩
  refine ⟨hU.nonempty.map σ, fun z z' => ?_⟩
  obtain ⟨p⟩ := PathConnectedSpace.joined z.1.1 z'.1.1
  exact ((hj z).trans ⟨p.map hσ⟩).trans (hj z').symm

theorem rc_y0 (l : BaseFacts) (hp : UniformizationBaseFact) : Y0 := by
  intro K J _ _ ρ α β η h
  refine ⟨pcO ρ h.adm.1, ?_⟩
  obtain ⟨n, h0, hn⟩ := den (K := Option K ⊕ J ⊕ J) (Sum.elim ρ (Sum.elim α β))
  let Ψ : C(RationalTupleSpace ρ, X J) := ⟨fun z => ⟨(z.1.2.1.1, _), admissible_affine_combination h (z.1.2.1.2 none) (z.1.1.1.2 ()) (z.1.1.2.1 ())
    fun i => by rw [← z.2.2 i]; exact (z.1.2.2.2 _ _ (by simp)).1⟩, Continuous.subtype_mk (by fun_prop) _⟩
  exact ⟨⟨ρ, α, β, η, ⟨fun z => z.1.1, by fun_prop⟩, ⟨fun z => z.1.2, by fun_prop⟩, Ψ, fun z => Ψ.comp (kk z), n, h,
    ⟨⟨h0, fun i => hn (.inl i)⟩, ⟨h0, fun i => hn (.inr (.inl i))⟩, ⟨h0, fun i => hn (.inr (.inr i))⟩⟩,
    fun z => ⟨rfl, rfl, fun y => ⟨y.2.1, fun _ => rfl⟩, rfl⟩⟩, rfl, rfl, rfl, rfl⟩
end R
end PadicSections.GrothendieckTeichmullerTheory
