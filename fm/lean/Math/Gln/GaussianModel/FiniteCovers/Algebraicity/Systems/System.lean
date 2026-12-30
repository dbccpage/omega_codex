import Gln.GaussianModel.FiniteCovers.Algebraicity.Systems.EquivariantFamilies
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Chart.ReadingsPartitions
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.Systems
open GaussianFoundations (Lin World Sited Complete Constants)
open Entropy (Gauss Model Lens)
open Shtuka₂ FiniteCoverTheory.Flags Function

variable {L K : Lin} [World L] [Sited K] [Complete K] (R : Frame L K) {C : Constants L} {G : Gauss C} {Ω A B ι κ : Type}
  [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] [Finite B] [Nonempty B]

theorem ent_eq_bits [Fintype Ω] {k : Ω → κ} {q : Setoid Ω} (h : ∀ x y, k y = k x ↔ q x y) : ent q = √(Real.log 2) ^ 2 * Entropy.ent k := by
  classical
  have p := Real.log_pos one_lt_two
  rw [Real.sq_sqrt p.le, ent, Entropy.ent, Finset.mul_expect, Finset.expect_eq_sum_div_card, finsum_eq_sum_of_fintype]
  simp only [Entropy.pr, h, Real.logb, ← neg_div, ← Real.log_inv, mul_div_cancel₀ _ p.ne', Finset.expect_eq_sum_div_card]
  simp [Fintype.card_subtype]

theorem ent_eq_mk [Fintype Ω] (q : Setoid Ω) : ent q = √(Real.log 2) ^ 2 * Entropy.ent (Quotient.mk q) :=
  ent_eq_bits fun _ _ => eq_comm.trans Quotient.eq

namespace Frame

theorem grade_of {α : Type} [CompleteLattice α] [GaussianFoundations.RankLattice α] [CompleteSpace α] {f : GaussianFoundations.Flag.Map α (R.Space G Ω)} {g : GaussianFoundations.Flag.Map α (K.Sub Unit)}
    (M : Model G Ω) (h : g.IsSpec) (e : ∀ X, R.ev M (f X) = g X) : f.IsSpec :=
  ⟨fun X => by rw [← (R.isEmb_ev M).rk_eq, e, h.rk_eq]⟩

theorem embed_push (l : Lens Ω A) : GaussianFoundations.Flag.Map.IsEmb (R.push (G := G) l) :=
  have M := fresh G Ω 0
  ⟨R.grade_of M (R.isEmb_ev _).toIsSpec (R.ev_push M l), fun X Y => R.ev_injective M (by simp [(R.isEmb_ev _).inf])⟩

theorem grade_down : GaussianFoundations.Flag.Map.IsSpec (R.down : GaussianFoundations.Flag.Map _ (R.Space G Ω)) :=
  R.grade_of (fresh G Ω 0) (R.isSpec.comp ((generic L).isEmb_ev (fresh G Ω 0)).toIsSpec) fun X => R.ev_down _ X

theorem push_push (l : Lens Ω A) (k : Lens A B) (X : R.Space G B) : R.push l (R.push k X) = R.push (l.trans k) X :=
  R.ev_injective (fresh G Ω 0) (by simp [restrict_restrict])

theorem push_id (X : R.Space G Ω) : R.push .id X = X := R.ev_injective (fresh G Ω 0) (R.ev_push ..)

theorem down_push (l : Lens Ω A) (X : (generic L).Space G A) : R.down ((generic L).push l X) = R.push l (R.down X) :=
  R.ev_injective (fresh G Ω 0) (by simp)

theorem map_push_map_ev (M : Model G Ω) (l : Lens Ω A) (y) : GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y (R.push l)) (R.ev M) = GaussianFoundations.Flag.map y (R.ev (M.restrict l)) :=
  GaussianFoundations.Flag.ext fun _ => R.ev_push M l _

section
variable [Finite ι] [Finite κ] {q : ι → Setoid Ω} (h : IsChart q)
include h

theorem push_chart (l : Lens Ω A) {p : κ → Setoid A} (k : IsChart p) {j : κ → ι} (inj : Injective j)
    (get : ∀ k x y, q (j k) x y ↔ p k (l.get x) (l.get y)) (rest : ∀ x y, (∀ k ∉ Set.range j, q k x y) ↔ l.rest x = l.rest y) (c) :
    GaussianFoundations.Flag.map (R.chart G p c) (R.push l) = (R.chart G q (extend j c 0)) := by
  have M := fresh G Ω 0
  refine (R.isEmb_ev M).map_inj.1 ?_
  rw [map_push_map_ev]
  simp only [R.ev_chart _ h, R.ev_chart _ k, ((isLinear M h).restrict l inj get rest).eq, ← extend_smul, smul_zero]

theorem chart_add (c c') : ((R.chart G q c) + (R.chart G q c') : GaussianFoundations.Flag _) = (R.chart G q (c + c')) := by
  have M := fresh G Ω 0
  refine (R.isEmb_ev M).map_inj.1 ?_
  simp only [(R.isEmb_ev M).map_add, R.ev_chart M h, smul_add, (isLinear M h).add]
  exact (R.isSpec.scales.map_add fun _ _ => R.red_inf (neutral_bits M h _ _) (neutral_bits M h _ _)).symm

end

theorem ev_read (M : Model G Ω) {q : Setoid Ω} (h : IsEquipartitionReading q) :
    (R.chart G (complete q) ![1, 0]).map (R.ev M) = (√(Real.log 2) • M.flag (Quotient.mk q)).map R.red := by
  have k := isLinear M h.isChart
  rw [R.ev_chart M h.isChart, k.smul _ (by positivity), show ![(1 : ℝ), 0] = Set.indicator {0} 1 by simp [funext_iff, Fin.forall_fin_two],
    k.flag, M.flag_congr (k' := Quotient.mk q) (by simp [funext_iff, Quotient.eq, complete])]

variable (G)

@[reducible] def spaces : Spaces where
  L := R.Space G
  map e := R.push (.ofEquiv e.symm)
  inl _ := R.push .fst
  chart q c := (R.chart G q c)

theorem inr_eq : (R.spaces G).inr Ω = ⇑(R.push (G := G) (.snd : Lens (Ω × A) A)) := funext fun X => R.push_push (.ofEquiv (Equiv.prodComm A Ω).symm) .fst X

theorem exact : (R.spaces G).Exact := fun X Y => by rw [inr_eq]; exact R.rk_push_inf X Y

def system : System where
  toSpaces := R.spaces G
  total_eq _ := show GaussianFoundations.rk (⊤ : K.Sub Unit) = 1 by simp
  exists_map e := have := Finite.of_equiv _ e; have := e.symm.nonempty; ⟨_, R.embed_push (.ofEquiv e.symm), rfl⟩
  map_refl := R.push_id
  map_trans e f X := by
    have := Finite.of_equiv _ e; have := e.symm.nonempty; have := Finite.of_equiv _ f; have := f.symm.nonempty
    exact (R.push_push (.ofEquiv f.symm) (.ofEquiv e.symm) X).symm
  exists_inl _ _ _ _ _ _ := ⟨_, R.embed_push .fst, rfl⟩
  map_inl e f X := by
    have := Finite.of_equiv _ e; have := e.symm.nonempty; have := Finite.of_equiv _ f; have := f.symm.nonempty
    simp only [push_push]
    exact congrArg (R.push · X) (lens_ext (fun _ => rfl) (by simp))
  assoc X := by simp only [push_push]; rfl
  unit X := (R.push_push ..).trans (R.push_id X)
  pair_chart' {Ω _} _ _ _ q c c' h := by
    have M := fresh G Ω 0
    have := Fintype.ofFinite Ω
    simp -failIfUnchanged only [← (R.isEmb_ev M).pair, R.ev_chart M h]
    rw [R.isSpec.pair_eq fun _ _ => R.red_inf (neutral_bits M h _ _) (neutral_bits M h _ _), (bits_spec M h).2.2]
    exact Finset.sum_congr rfl fun k _ => by simp only [ent_eq_mk, Pi.smul_apply, smul_eq_mul]; ring
  law_chart {Ω _} _ _ _ q c h := by
    have M := fresh G Ω 0
    have := Fintype.ofFinite Ω
    simp only [← (R.isEmb_ev M).law, R.ev_chart M h, R.isSpec.law, (bits_spec M h).2.1, ent_eq_mk, Pi.smul_apply, smul_eq_mul]
    congr 3; ext; ring
  chart_congr {Ω _ _} _ _ _ _ q q' c c' h k e := by
    have M := fresh G Ω 0
    refine ((R.isEmb_ev M).map_inj.1 ?_)
    simp only [R.ev_chart M h, R.ev_chart M k, (isLinear M h).smul _ (Real.sqrt_nonneg _), (isLinear M k).smul _ (Real.sqrt_nonneg _),
      (isLinear M h).congr (isLinear M k) e]
  dist_read {Ω} _ _ q q' h k := by
    have M := fresh G Ω 0
    have := Fintype.ofFinite Ω
    have e : 2 * ent (q ⊓ q') - ent q - ent q' = √(Real.log 2) ^ 2 * Entropy.gap (Quotient.mk q) (Quotient.mk q') := by
      have a := ent_eq_bits (q := q ⊓ q') (k := fun x => (Quotient.mk q x, Quotient.mk q' x)) fun x y => by
        rw [eq_comm]; simp only [Prod.mk.injEq, Quotient.eq]; rfl
      have b := ent_eq_bits (q := q ⊓ q') (k := fun x => (Quotient.mk q' x, Quotient.mk q x)) fun x y => by
        rw [eq_comm]; simp only [Prod.mk.injEq, Quotient.eq]; exact and_comm
      simp only [Entropy.gap, Entropy.given]
      linarith [ent_eq_mk q, ent_eq_mk q']
    simp only [FiniteCoverTheory.Flags.dist_eq_d2, Spaces.read, ← (R.isEmb_ev M).d2, R.ev_read M h, R.ev_read M k]
    refine (R.isSpec.d2_le ..).trans ((dist_dil (Real.sqrt_nonneg _) ((M.flag (Quotient.mk q)) : GaussianFoundations.Flag (L.Sub Unit)) (M.flag (Quotient.mk q'))).trans_le ?_)
    grw [FiniteCoverTheory.Flags.dist_eq_d2, M.d2_flag_le_gap, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_mul zero_le_two,
      show √2 ≤ 10000 from Real.sqrt_le_iff.2 (by norm_num), mul_left_comm]
  move_chart e q c h := by
    have := Finite.of_equiv _ e; have := e.symm.nonempty
    exact (flagImage_eq_map _ (R.push (.ofEquiv e.symm))).trans <| (R.push_chart (h.comap e.symm) (.ofEquiv e.symm) h injective_id (fun _ _ _ => .rfl)
      (fun _ _ => iff_of_true (by simp) rfl) c).trans (by rw [extend_id])
  oplus_chart c c' h k := by
    simp only [Spaces.oplus, inr_eq, flagImage_eq_map]
    rw [R.push_chart (h.sum k) .fst h Sum.inl_injective (fun _ _ _ => .rfl), R.push_chart (h.sum k) .snd k Sum.inr_injective fun _ _ _ => .rfl]
    · refine (R.chart_add (h.sum k) ..).trans ((congrArg (R.chart G _) ?_))
      ext (i | i) <;> simp [Sum.inl_injective.extend_apply, Sum.inr_injective.extend_apply]
    · intro x y; rw [Lens.rest_snd_eq_iff, ← h.1.eq_iff]; simp [Setoid.comap_rel, funext_iff, Quotient.eq]
    · intro x y; rw [Lens.rest_fst_eq_iff, ← k.1.eq_iff]; simp [Setoid.comap_rel, funext_iff, Quotient.eq]

def hom : ((generic L).system G).Hom (R.system G) where
  sub := R.down
  exists_sub _ _ _ := ⟨_, R.grade_down, rfl⟩
  sub_map e X := have := Finite.of_equiv _ e; have := e.symm.nonempty; R.down_push _ X
  sub_inl := R.down_push _
  indep X Y := (R.exact G _ Y).trans (congrArg (· * GaussianFoundations.rk Y) ((R.grade_down.scales.rk_eq X).trans (one_mul _)))
  push_chart {Ω _} _ _ _ q c h := (flagImage_eq_map _ R.down).trans <| GaussianFoundations.Flag.ext fun t => (GaussianFoundations.Flag.map_apply ..).trans <| R.ev_injective (fresh G Ω 0) <|
    (R.ev_down ..).trans ((congrArg (fun y => R.red (y t)) ((generic L).ev_chart _ h c)).trans (congrArg (· t) (R.ev_chart _ h c)).symm)

end Frame
end FiniteCoverTheory.Systems
