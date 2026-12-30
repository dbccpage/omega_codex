import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedLatticeStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.AtPrimes

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open Gr ValLat MeasureTheory

theorem joinProperty_holds : JoinProperty.{u, v} := by
  intro L L' _ _ x y x' y' _ hx hy h
  rw [Fil.dist_def, Fil.dist_def]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((Fil.integrableOn_ell _ _).add (Fil.integrableOn_ell _ _)) ((Fil.integrableOn_ell _ _).add (Fil.integrableOn_ell _ _))
    measurableSet_Ioi fun r hr => add_le_add ?_ ?_) zero_le_two) <;>
  refine integral_mono (Fil.integrable_rel _ _ r (le_of_lt hr)) (Fil.integrable_rel _ _ r (le_of_lt hr)) fun a => ?_
  · simp only [rel_eq_sup, hy]; linarith [h a (a - r)]
  · simp only [rel_eq_sup, hx]; rw [sup_comm, sup_comm (y'.step a)]; linarith [h (a - r) a]

namespace Gd
section
variable {L : Type u} {L' : Type v} [RkLat L] [RkLat L']
theorem mass_eq (e : LengthPreservingMonotoneMap L L') : mass L' = mass L := by rw [AbcFoundations.mass, ← e.ht, e.hv]; rfl
theorem sup_of_inf {e : LengthPreservingMonotoneMap L L'} (h : e.Inf) (x y) : e.f (x ⊔ y) = e.f x ⊔ e.f y :=
  (eq_of_le_of_val_le (sup_le (e.f.monotone le_sup_left) (e.f.monotone le_sup_right)) (by
    have a := modular (e.f x) (e.f y)
    rw [← h, e.hv, e.hv, e.hv] at a
    rw [e.hv]; linarith [modular x y])).symm
theorem graded_join_term_map {e : LengthPreservingMonotoneMap L L'} (h : e.Inf) (c : ℕ → L) (n x y) : jt (fun b => e.f (c b)) n (e.f x) (e.f y) = jt c n x y := by
  simp only [jt, ← h _ _, ← sup_of_inf h, e.hv]
theorem chain_map_valuation_map (e : LengthPreservingMonotoneMap L L') {c : ℕ → L} {n} (h : Chn c n) : Chn (fun b => e.f (c b)) n :=
  ⟨fun _ _ l => e.f.monotone (h.1 l), (congrArg _ h.2.1).trans e.ht,
    (congrArg _ h.2.2).trans (RkLat.eq_bot_of_val (by rw [e.hv, RkLat.val_bot]))⟩
theorem sum_graded_pieces_telescope {c : ℕ → L} {n} (h : Chn c n) (x : L) :
    ∑ b ∈ Finset.range n, (val (x ⊓ c b ⊔ c (b + 1)) - val (c (b + 1))) = val x := by
  have := Finset.sum_range_sub' (fun b => val (x ⊓ c b)) n
  simp only [h.2.1, h.2.2, inf_top_eq, inf_bot_eq, RkLat.val_bot, sub_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun b _ => ?_
  have a := modular (x ⊓ c b) (c (b + 1))
  rw [inf_assoc, inf_eq_right.2 (h.1 b.le_succ)] at a
  linarith
theorem gradedJoinVal_of_comparable {c : ℕ → L} {n} (h : Chn c n) (x : L) {s : L} (hs : ∀ b, s ≤ c b ∨ c b ≤ s) : jt c n x s = val (x ⊔ s) := by
  rw [← sum_graded_pieces_telescope h]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 3
  rcases hs b with l | l
  · rw [inf_eq_left.2 l, sup_comm x, sup_inf_assoc_of_le _ l, sup_comm]
  · rw [inf_eq_right.2 l, inf_eq_right.2 (l.trans le_sup_right), sup_eq_right.2 inf_le_right]
theorem dist_le_of_join {G : Type*} {G' : Type*} [RkLat G] [RkLat G'] (e : LengthPreservingMonotoneMap L G) (e' : LengthPreservingMonotoneMap L G') {x y : Fil L}
    (h : ∀ a b, val (e.f (x.step a) ⊔ e.f (y.step b)) ≤ val (e'.f (x.step a) ⊔ e'.f (y.step b))) :
    dist (e.fil x) (e.fil y) ≤ dist (e'.fil x) (e'.fil y) :=
  joinProperty_holds _ _ _ _ ((mass_eq e).trans (mass_eq e').symm) (fun _ => (e.hv _).trans (e'.hv _).symm)
    (fun _ => (e.hv _).trans (e'.hv _).symm) h
theorem gradedDist_eq_dist {c : ℕ → L} {n} (G : Grd c n) (x y) : dG c n x y = dist (G.e.fil x) (G.e.fil y) := by
  rw [dG, dif_pos ⟨G⟩]
  exact le_antisymm (dist_le_of_join _ _ fun _ _ => by rw [Grd.joint, Grd.joint])
    (dist_le_of_join _ _ fun _ _ => by rw [Grd.joint, Grd.joint])
theorem chainDist_nonneg₂ (c : ℕ → L) (n x y) : 0 ≤ dG c n x y := by unfold dG; split_ifs; exacts [dist_nonneg, le_rfl]
theorem gradedDist_self (c : ℕ → L) (n x) : dG c n x x = 0 := by unfold dG; split_ifs; exacts [dist_self _, rfl]
theorem gradedDist_le_dist (c : ℕ → L) (n x y) : dG c n x y ≤ dist x y := by
  unfold dG; split_ifs with h; exacts [by simpa using h.some.e.lip.dist_le_mul x y, dist_nonneg]
theorem abs_join (e : LengthPreservingMonotoneMap L L') (x y x' y') : |val (e.f x ⊔ e.f y) - val (e.f x' ⊔ e.f y')| ≤ d1 x x' + d1 y y' := by
  refine (abs_val_sub_le _ _).trans ((d1_triangle _ (e.f x' ⊔ e.f y) _).trans (add_le_add
    ((d1_sup_le _ _ _).trans (d1_map_le e.f.monotone e.hv _ _)) ?_))
  rw [sup_comm, sup_comm (e.f x')]
  exact (d1_sup_le _ _ _).trans (d1_map_le e.f.monotone e.hv _ _)
theorem dist_le_cl {G : Type*} {G' : Type*} [RkLat G] [RkLat G'] (e : LengthPreservingMonotoneMap L G) (e' : LengthPreservingMonotoneMap L G') {K K' : Set L}
    (h : ∀ a ∈ K, ∀ b ∈ K', val (e.f a ⊔ e.f b) ≤ val (e'.f a ⊔ e'.f b)) {x y : Fil L} (hx : ∀ a, x.step a ∈ cl K)
    (hy : ∀ a, y.step a ∈ cl K') : dist (e.fil x) (e.fil y) ≤ dist (e'.fil x) (e'.fil y) :=
  dist_le_of_join e e' fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨s, hs, d⟩ := hx a (ε / 4) (by positivity)
    obtain ⟨t, ht, d'⟩ := hy b (ε / 4) (by positivity)
    linarith [h s hs t ht, abs_le.1 (abs_join e (x.step a) (y.step b) s t), abs_le.1 (abs_join e' (x.step a) (y.step b) s t)]
end

variable {L L' : Type} [RkLat L] [RkLat L']
instance {c : ℕ → L} {n} [h : Fact (Chn c n)] (b : Fin n) : Fact (c (b + 1) ≤ c b) := ⟨h.out.1 (Nat.le_succ _)⟩
def grd (c : ℕ → L) (n : ℕ) [h : Fact (Chn c n)] : Grd c n where
  G := FamD ⟨1, one_pos⟩ (Fin n) fun b => Set.Icc (c (b + 1)) (c b)
  e :=
    have hv : ∀ x, val (show FamD ⟨1, one_pos⟩ (Fin n) fun b => Set.Icc (c (b + 1)) (c b) from
        fun b => Fil.resMap _ _ x) = val x := fun x => by
      rw [FamD.val_def, ← sum_graded_pieces_telescope h.out x, Finset.sum_range]; exact one_mul _
    ⟨⟨fun x b => Fil.resMap _ _ x, fun _ _ l _ => (Fil.resMap _ _).monotone l⟩, hv, funext fun b => Subtype.ext (by
      change ⊤ ⊓ c b ⊔ c (b + 1) = c b
      rw [top_inf_eq, sup_eq_left.2 (h.out.1 (Nat.le_succ _))])⟩
  joint x y := by
    rw [FamD.val_def, jt, Finset.sum_range]
    refine (one_mul _).trans (Finset.sum_congr rfl fun b _ => ?_)
    change val ((x ⊓ c b ⊔ c (b + 1)) ⊔ (y ⊓ c b ⊔ c (b + 1))) - _ = _
    rw [← sup_sup_distrib_right]
theorem ex (c : ℕ → L) (n) (h : Chn c n) : Nonempty (Grd c n) := haveI := Fact.mk h; ⟨grd c n⟩
theorem gradedDist_map {e : LengthPreservingMonotoneMap L L'} (h : e.Inf) {c : ℕ → L} {n} (hc : Chn c n) (x y) :
    dG (fun b => e.f (c b)) n (e.fil x) (e.fil y) = dG c n x y := by
  obtain ⟨G⟩ := ex _ _ (chain_map_valuation_map e hc)
  exact (gradedDist_eq_dist G _ _).trans (gradedDist_eq_dist ⟨G.G, G.e.comp e, fun x y => (G.joint _ _).trans (graded_join_term_map h c n x y)⟩ x y).symm
section
variable {w : {c : ℝ // 0 < c}} {P : Type} [Fintype P]
theorem gradedJoinVal_dependentFamily {T : P → Type} [∀ p, RkLat (T p)] (c : ℕ → FamD w P T) (n x y) :
    jt c n x y = w.1 * ∑ p, jt (fun b => c b p) n (x p) (y p) := by
  simp only [jt, FamD.val_sub]
  rw [← Finset.mul_sum, Finset.sum_comm]; rfl
def dependentFamilyValuedMap (w : {c : ℝ // 0 < c}) {T T' : P → Type} [∀ p, RkLat (T p)] [∀ p, RkLat (T' p)] (e : ∀ p, LengthPreservingMonotoneMap (T p) (T' p)) :
    LengthPreservingMonotoneMap (FamD w P T) (FamD w P T') where
  f := ⟨fun x p => (e p).f (x p), fun _ _ l p => (e p).f.monotone (l p)⟩
  hv _ := congrArg (w.1 * ·) (Finset.sum_congr rfl fun p _ => (e p).hv _)
  ht := funext fun p => (e p).ht
theorem gradedDist_sq_dependentFamily {T : P → Type} [∀ p, RkLat (T p)] {c : ℕ → FamD w P T} {n} (hc : ∀ p, Chn (fun b => c b p) n) (x y) :
    dG c n (FamD.toFil w x) (FamD.toFil w y) ^ 2 = w.1 * ∑ p, dG (fun b => c b p) n (x p) (y p) ^ 2 := by
  have G := fun p => (ex _ _ (hc p)).some
  simp only [fun p => gradedDist_eq_dist (G p)]
  have j : ∀ x y, val ((dependentFamilyValuedMap w fun p => (G p).e).f x ⊔ (dependentFamilyValuedMap w fun p => (G p).e).f y) = jt c n x y := fun x y =>
    (congrArg (w.1 * ·) (Finset.sum_congr rfl fun p _ => (G p).joint _ _)).trans (gradedJoinVal_dependentFamily c n x y).symm
  rw [← FamD.dist_toFil, gradedDist_eq_dist ⟨_, _, j⟩]
  rfl
def tD (w : {c : ℝ // 0 < c}) (P L : Type) [Fintype P] [RkLat L] : LengthPreservingMonotoneMap (FamT w P L) (FamD w P fun _ => L) :=
  ⟨⟨fun x => x, fun _ _ l => l⟩, fun _ => rfl, rfl⟩
theorem gradedJoinVal_weightedFamily (c : ℕ → FamT w P L) (n x y) : jt c n x y = w.1 * ∑ p, jt (fun b => c b p) n (x p) (y p) :=
  (graded_join_term_map (e := tD w P L) (fun _ _ => rfl) c n x y).symm.trans (gradedJoinVal_dependentFamily _ n _ _)
theorem gradedDist_sq_weightedFamily {c : ℕ → FamT w P L} {n} (hc : ∀ p, Chn (fun b => c b p) n) (x y) :
    dG c n (FamT.toFil w x) (FamT.toFil w y) ^ 2 = w.1 * ∑ p, dG (fun b => c b p) n (x p) (y p) ^ 2 := by
  rw [← gradedDist_map (e := tD w P L) (fun _ _ => rfl)
    ⟨fun _ _ l p => (hc p).1 l, funext fun p => (hc p).2.1, funext fun p => (hc p).2.2⟩]
  exact gradedDist_sq_dependentFamily hc x y
end

theorem ultra {𝒰 : Ultrafilter ℕ} {T : ℕ → Type} [∀ j, RkLat (T j)] {N : Type} [RkLat N] (U : RkLat.IsUltra 𝒰 T N)
    (c : ∀ j, ℕ → T j) (n : ℕ → ℕ) (h : ∀ j, Chn (c j) (n j)) : ∃ (N' : Type) (_ : RkLat N') (g : LengthPreservingMonotoneMap N N'),
    (∀ x y, Tendsto (fun j => jt (c j) (n j) (x j) (y j)) 𝒰 (𝓝 (val (g.f (U.cls x) ⊔ g.f (U.cls y))))) ∧
    ∀ x y, Fil.UniformlySquareIntegrable 𝒰 x → Fil.UniformlySquareIntegrable 𝒰 y →
      Tendsto (fun j => dG (c j) (n j) (x j) (y j)) 𝒰 (𝓝 (dist (g.fil (U.lim x)) (g.fil (U.lim y)))) := by
  have G := fun j => (ex _ _ (h j)).some
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨N', _, ⟨U'⟩⟩ := RkLat.exists_ultra' 𝒰 (fun j => (G j).G) C (hC.mono fun j a => (mass_eq (G j).e).trans_le a)
  refine ⟨N', inferInstance, um U U' fun j => (G j).e, fun x y => ?_, fun x y hx hy => ?_⟩
  · rw [ultraproductMap_class, ultraproductMap_class, ← SupHomClass.map_sup]
    exact (U'.tendsto_val _).congr fun j => (G j).joint _ _
  · rw [(ultraproductMap_lim U U' _ hx).2, (ultraproductMap_lim U U' _ hy).2]
    exact (U'.tendsto_dist (ultraproductMap_lim U U' _ hx).1 (ultraproductMap_lim U U' _ hy).1).congr fun j => (gradedDist_eq_dist (G j) _ _).symm
theorem isChain_filtrationChain (T : Fil L) (n) (h : 0 < n) : Chn (chn T n) (2 * n) := by
  refine ⟨fun a b l => ?_, if_pos rfl, by rw [chn, if_neg (by omega), if_neg (by omega)]⟩
  unfold chn
  split_ifs <;> first | exact le_top | exact bot_le | omega | exact T.anti (sub_le_sub_right (Nat.cast_le.2 l) _)
end Gd

end PeriodBoundGradedLattices
