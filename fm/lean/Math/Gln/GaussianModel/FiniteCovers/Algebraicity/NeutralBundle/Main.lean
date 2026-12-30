import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.MaximalDegreeFlag
import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.SlopeAdditivity
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av
open GaussianFoundations GaussianFoundations.Motives Host NeutralBundleDegrees FiniteCoverTheory.Flags MeasureTheory
open GaussianFoundations.Integers (placesOver)
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {D : PrimeDivisors W Nat.Primes} {G : Type} [Nonempty G]

namespace Build
variable [Fintype G] {K : Cells D G} [uses : Uses W K] {φ ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {X Y : W.Sub Unit}
  {S : Finset ℕ}

theorem exists_both (h : IsProd φ ψ) : ∃ χ, IsEmb χ ∧ (∀ X, χ (left X) = φ X) ∧ (∀ X, χ (right X) = ψ X) ∧
    ∀ y z, (GaussianFoundations.Flag.map y φ + GaussianFoundations.Flag.map z ψ) = GaussianFoundations.Flag.map (both y z) χ :=
  let ⟨χ, e, a, b⟩ := h.exists_emb
  ⟨χ, e, a, b, fun y z => by
    simp only [both, e.embed.map_add, GaussianFoundations.Flag.map_map, FiniteCoverTheory.Flags.map_congr (f := χ.comp left) a, FiniteCoverTheory.Flags.map_congr (f := χ.comp right) b]⟩

theorem response_submodular_of_pole {v : W.Place} {a Δ : ℝ} (r : RegularPlace v) (p : 0 < a) (q : 0 < Δ) {E : Set W.Place} (h : v ∈ E → ReductionLE v (Δ * a) Y X) :
    response v a ((Δ : ℝ) • GaussianFoundations.Flag.ind Y) (GaussianFoundations.Flag.ind (X ⊓ Y)) + response v a ((Δ : ℝ) • GaussianFoundations.Flag.ind Y) (GaussianFoundations.Flag.ind (X ⊔ Y)) + E.indicator (fun _ => Δ * GaussianFoundations.exc Y X) v ≤
      response v a ((Δ : ℝ) • GaussianFoundations.Flag.ind Y) (GaussianFoundations.Flag.ind X) + response v a ((Δ : ℝ) • GaussianFoundations.Flag.ind Y) (GaussianFoundations.Flag.ind Y) := by
  have d := mul_pos q p
  have lo {A B} (l : A ≤ B) := response_sub_mono₂ v (Δ * a) l (Iff.rfl.1 (inCap_indic Y).1)
  have b := lo (le_top (a := X ⊔ Y))
  have c := lo (inf_le_left (a := X) (b := Y))
  have e := response_sub_mono₂ v (Δ * a) (bot_le (a := X ⊓ Y)) (Iff.rfl.1 (inCap_indic Y).2)
  simp -failIfUnchanged only [const_eq_shift, rampPairing_shift_left, rampPairing_zero_left, RampLaws.rampPairing_top, Flag.mean_ind, rk_bot,
    show Flag.ind (⊥ : W.Sub Unit) = 0 from congrArg id indic_bot, rampPairing_zero_right, Flag.shift_zero, Flag.mean_zero] at b c e
  simp -failIfUnchanged only [rampPairing_smul_left v _ _ p q.le]
  have f : rk Y ≤ response v (Δ * a) (.ind Y) (.ind Y) := by simpa only [Flag.pair_ind, Flag.meanOn_ind, inf_idem] using pair_le_rampPairing v (Δ * a) (.ind Y) (.ind Y)
  by_cases m : v ∈ E
  · have := Values.le_rampPairing_of_small_defect_centred (v := v) d le_rfl Y X
    rw [Values.centred, rampPairing_shift_left, Flag.mean_ind, inf_eq_left.2 ((h m).le r d), Spec.rk_eq] at this
    rw [Set.indicator_of_mem m, excess_eq_rank_sub_rank_inf₂, inf_comm Y]; nlinarith
  · rw [Set.indicator_of_notMem m]; nlinarith

include uses

theorem average_map_embedding_of_markedAt_prime (e : IsEmb φ) (h : MarkedAt K.Split Nat.Prime S C) : av (fun v => GaussianFoundations.Flag.map (C v) φ) = GaussianFoundations.Flag.map (av C) φ := by
  choose T c o using fun y : GaussianFoundations.Flag (W.Sub Unit) => Flag.exists_sites y
  obtain ⟨τ, g, k⟩ := e.exists_perm ((c (av C)).union (Set.countable_iUnion fun v => c (C v)))
  have p (y) (l : T y ⊆ T (av C) ∪ ⋃ v, T (C v)) : (GaussianFoundations.Flag.map y φ) = τ • y.map (.ofEmb (perm g)) :=
    GaussianFoundations.Flag.ext fun t => (GaussianFoundations.Flag.map_apply y φ t).trans (k _ (On.mono (o y t) l))
  have a := avg_marks h.isMarking S
  rw [p _ Set.subset_union_left, average_eq_motives_average (h.map (GaussianFoundations.Flag.map · φ) (GaussianFoundations.Flag.map_zero φ)), average_eq_motives_average h, ← average_perm a,
    ← average_aut (a.map (·.map _))]
  exact congrArg _ (funext fun ω => p _ (Set.subset_union_of_subset_right (Set.subset_iUnion (fun v => T (C v)) _) _))

theorem J_sum (v : ℕ × G) (y m y' m' : GaussianFoundations.Flag (W.Sub Unit)) (h : IsProd φ ψ) :
    J v (GaussianFoundations.Flag.map y φ + GaussianFoundations.Flag.map y' ψ) (GaussianFoundations.Flag.map m φ + GaussianFoundations.Flag.map m' ψ) = J v y m + J v y' m' + GaussianFoundations.Flag.mean y * GaussianFoundations.Flag.mean m' + GaussianFoundations.Flag.mean y' * GaussianFoundations.Flag.mean m := by
  obtain ⟨χ, e, -, -, b⟩ := exists_both h
  rw [b, b]; exact ((isTerm K v).emb _ _ e).trans ((isTerm K v).prod ..)

theorem isSum (h : IsProd φ ψ) : IsSum K.Split fun y y' => (GaussianFoundations.Flag.map y φ + GaussianFoundations.Flag.map y' ψ) :=
  have z := GaussianFoundations.Flag.map_zero φ
  have z' := GaussianFoundations.Flag.map_zero ψ
  have H {φ} (e : IsEmb φ) (x : GaussianFoundations.Flag (W.Sub Unit)) : height (GaussianFoundations.Flag.map x φ) = height x :=
    lintegral_congr fun t => (congrArg _ (GaussianFoundations.Flag.map_apply x φ t)).trans (ht_emb e _)
  have d : Dense {y : GaussianFoundations.Flag (W.Sub Unit) | height y ≠ ∞} := (dense_simple W).mono fun _ => Flag.Simple.height_ne_top
  { prime := K.prime
    dense := d
    dense' := d
    zero := by simp [z, z']
    map_dil t x x' := by rw [flag_smul_add, GaussianFoundations.Flag.map_smul, GaussianFoundations.Flag.map_smul]
    addLeftRightEq x x' := by simp [z, z']
    pair_eq x z x' z' := (NeutralBundleDegrees.indep h).pair_sum ..
    height_left x := by rw [z', FiniteCoverTheory.Flags.coneAdd_zero₂, H h.left]
    height_right x := by rw [z, FiniteCoverTheory.Flags.flag_zero_add, H h.right]
    left v x m m' := by simpa using J_sum v x m 0 m' h
    right v x m' m := by simpa using J_sum v 0 m x m' h
    base {S C C'} k k' := by
      obtain ⟨χ, e, -, -, b⟩ := exists_both h
      have l := k.map (GaussianFoundations.Flag.map · left) (GaussianFoundations.Flag.map_zero _)
      have r := k'.map (GaussianFoundations.Flag.map · right) (GaussianFoundations.Flag.map_zero _)
      simp only [b, both]
      rw [average_map_embedding_of_markedAt_prime e (l.map₂ r (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd)), ← average_map_embedding_of_markedAt_prime isEmb_left k, ← average_map_embedding_of_markedAt_prime isEmb_right k']
      refine congrArg (GaussianFoundations.Flag.map · χ) ?_
      rw [average_eq_motives_average l, average_eq_motives_average r, average_eq_motives_average (l.map₂ r (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd))]
      exact average_add_apart (avg_marks l.isMarking S) (avg_marks r.isMarking S).marks (fun _ => in_left _) fun _ => in_right _ }

theorem lies {d : ℝ} (h : IsMarking K.Split C) (z : ∀ v : ℕ × G, v.1 ∉ S → C v = 0) (x : Bdl X) (y : Bdl Y) (l : Lies D S Y X d) :
    deg C (GaussianFoundations.Flag.ind X) + deg C (GaussianFoundations.Flag.ind Y) + d * GaussianFoundations.exc Y X ≤ deg C (GaussianFoundations.Flag.ind (X ⊓ Y)) + deg C (GaussianFoundations.Flag.ind (X ⊔ Y)) := by
  classical
  obtain ⟨s, Δ, E, le, k⟩ := l
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right le (GaussianFoundations.exc_nonneg _ _))).trans ?_
  clear le
  induction s using Finset.induction_on generalizing S C with
  | empty =>
    have e {X : W.Sub Unit} (x : Bdl X) : deg C (GaussianFoundations.Flag.ind X) = (mass fun v => term K v (.ind X) (C v)) - ht X / 1 :=
      congrArg (_ - ·) (show (Flag.ind X).height.toReal = _ by simp [Flag.eht_eq_ofReal_of_finiteHeight x, ht_nonneg x])
    rw [e x, e y, e (Bdl.inf x y), e (Bdl.sup x y), Finset.sum_empty]; linarith [(isLoc h).gain.supermodular x y]
  | insert p s n ih =>
    obtain ⟨⟨out, q, m, ae⟩, k⟩ := (Finset.forall_mem_insert ..).1 k
    have a := ih (S := insert p.val S) (isMarking_put_of_isMarking h p ((Δ p : ℝ) • GaussianFoundations.Flag.ind Y)) (by grind [put]) fun r i =>
      ⟨by simpa using ⟨fun e => n (Nat.Primes.coe_nat_injective e ▸ i), (k r i).1⟩, (k r i).2⟩
    have i (y) := integrable_rampPairing D p y ((Δ p : ℝ) • GaussianFoundations.Flag.ind Y) (placesOver D p)
    have d (y) : deg (put C p ((Δ p : ℝ) • GaussianFoundations.Flag.ind Y)) y = deg C y + ∫ ω, response ω (D.ord p ω) ((Δ p : ℝ) • GaussianFoundations.Flag.ind Y) y ∂placesOver D p := by
      rw [deg, deg, loc_put_eq_add_sum h, add_sub_right_comm, ← sum_chance K (fun _ => i y) fun _ _ _ => rfl]
      congr 3 with γ
      rw [z (p, γ) out, J_zero, sub_zero]
      exact term_prime ..
    have j := (integrable_const (μ := placesOver D p) (Δ p * GaussianFoundations.exc Y X)).indicator m
    have b := integral_mono_ae (((i _).fun_add (i _)).fun_add j) ((i _).fun_add (i _))
      (ae.mp ((ae_liesOver D p).mono fun _ o => response_submodular_of_pole o.regular o.pos q))
    rw [integral_add ((i _).fun_add (i _)) j, integral_add (i _) (i _), integral_add (i _) (i _), integral_indicator_const _ m, smul_eq_mul] at b
    simp only [d] at a
    rw [Finset.sum_insert n]
    linarith

@[instance_reducible] def terms : Terms W K where
  averages := averages
  height_eq _ := rfl
  neutral_iff := Flag.height_eq_zero.trans (forall_congr' fun _ => Flag.eheight_eq_zero.symm)
  J_layers v y m := ⟨(term_layers v y m).1, (term_layers v y m).2.symm⟩
  J_mono v := (isTerm K v).mono
  J_full _ := term_full K
  J_le {v} y m _ p _ := term_le K ⟨v.1, p⟩ v.2 y m
  J_emb v := (isTerm K v).emb
  J_cylinder v Z m m' h l := by
    obtain ⟨χ, e, a, b, c⟩ := exists_both h
    rw [c, ← a, ← a, ← b, ← e.embed.inf, ← e.embed.sup, ← GaussianFoundations.Flag.map_ind χ]
    exact ((isTerm K v).emb _ _ e).trans ((isTerm K v).cyl Z m m' l)
  J_prod := J_sum
  averageProd h := (isSum h).av_apply_apply
  deg_lies h z x y := lies h z (Flag.eheight_ne_top.1 x) (Flag.eheight_ne_top.1 y)
  deg_step {C} t h := by
    have b := (isLoc h).gain.bundle_flag t
    have e := (isLoc h).gain.meanOn_step t
    rw [← av_eq_gain_flag h] at b e
    refine ⟨Flag.eheight_ne_top.2 b, (congrArg (· - (Flag.ind ((av C) t)).height.toReal) e).trans ?_⟩
    simp -failIfUnchanged [pair_indic_val, Flag.eht_eq_ofReal_of_finiteHeight b, ht_nonneg b]
  average_eq_average {C w s m} h z a e := by
    obtain ⟨S, k⟩ := h.supp
    have c : MarkedAt K.Split Nat.Prime (S.filter Nat.Prime) C := ⟨by simp, by grind, h.unsplit⟩
    rw [average_eq_motives_average c, ← Flag.one_smul (Motives.average ..)]
    refine Motives.average_congr (avg_marks h _) a fun p => (e p).mono fun v e => ?_
    rw [← e]
    by_cases m : p.val ∈ S
    · simp [load, marks, m, p.2]
    · simp [marks, k (p.val, _) m]

end Build

theorem Cells.nonempty_terms [Finite G] (K : Cells D G) : Nonempty (Terms W K) :=
  let := Fintype.ofFinite G
  let : Build.Uses W K := {}
  ⟨Build.terms⟩

end FiniteCoverTheory.DivisibilityMarkings.Av
