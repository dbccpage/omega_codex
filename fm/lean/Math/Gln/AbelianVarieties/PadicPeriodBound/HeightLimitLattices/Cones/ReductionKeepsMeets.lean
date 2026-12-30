import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.TightFamilies
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Heights.Laws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open FiniteLengthSystem
namespace Gr
variable {A : Arith} {dg : Degree A} {C : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem cast_add (F : Type) [CommRing F] : intCastMatrix₂ F (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
  ext a (b | b) <;> by_cases e : a = b <;> simp [intCastMatrix₂, one_apply, e]
theorem tau_add_le (T : TauLaws dg) (H : HtLaws dg C) {S S' : A.M.Sub ι} (hS : A.Word S) (hS' : A.Word S') :
    A.tau (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) (S.oplus S' : A.M.Sub (ι ⊕ ι)) ≤
      -dg.deg S - dg.deg S' + 30 * C * mu (card ι) := by
  have w := Arith.word_osum_of_word hS hS'
  have h1 := H.gate (intCastMatrix₂ ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ))) _ _ _ 1 w euclideanForm_posDef euclideanForm_posDef fun x => by
    have : re (intCastMatrix₂ ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ))) *ᵥ x =
        (fun i => x (.inl i)) + fun i => x (.inr i) := by
      rw [cast_add]
      ext a
      simp [re, mulVec, dotProduct, one_apply, apply_ite (fun q : ℚ => (q : ℝ))]
    rw [this, euclideanForm_sum_type]
    nlinarith [add_le_two (Q := euc ι) euclideanForm_nonneg (fun i => x (.inl i)) (fun i => x (.inr i)), four_le_exp,
      euclideanForm_nonneg (fun i => x (.inl i)), euclideanForm_nonneg (fun i => x (.inr i))]
  rw [(T.int _ _ w).1] at h1
  have wm := Arith.word_map (intCastMatrix₂ ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ))) w
  have wk : A.Word (kerQ (intCastMatrix₂ ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ))) (Arith.subDirectSum S S')) :=
    Arith.word_inf w (Arith.word_comap _ Arith.word_bot)
  have a1 := (H.plain _ wm).1
  have a2 := (H.plain _ wk).1
  have a3 := (H.plain _ w).2
  have a4 := dg.nonpos _ wm
  have a5 := dg.nonpos _ wk
  have a6 := dg.oplus _ _ hS hS'
  have a7 := Wa.subobject_length_le_card₂ (A := A) ((Arith.subDirectSum S S').map (intCastMatrix₂ ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ))))
  have a8 := le_mu (card ι)
  have C1 := H.one_le
  have m0 := mu_nonneg (card ι)
  have m1 : mu (card (ι ⊕ ι)) ≤ 4 * mu (card ι) := by rw [card_sum, ← two_mul]; exact mu_two_mul _
  have m2 : mu (card (ι ⊕ ι) + card ι) ≤ 20 * mu (card ι) := by linarith [mu_add_le (card (ι ⊕ ι)) (card ι)]
  have b1 := mul_le_mul_of_nonneg_left m1 (zero_le_one.trans C1)
  have b2 := mul_le_mul_of_nonneg_left m2 (zero_le_one.trans C1)
  have b3 := mul_le_mul_of_nonneg_right C1 m0
  change A.tau _ (Arith.subDirectSum S S') ≤ _
  linarith
theorem defect_le (T : TauLaws dg) (H : HtLaws dg C) {S S' : A.M.Sub ι} (hS : A.Word S) (hS' : A.Word S')
    (Pm : Finset Nat.Primes) : ∑ P : Pm, ValLat.d1 (A.red P.1 (S ⊓ S')) (A.red P.1 S ⊓ A.red P.1 S') ≤
      4 * (-dg.deg S - dg.deg S' + 30 * C * mu (card ι)) := by
  have w := Arith.word_osum_of_word hS hS'
  have sm := dg.summable (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) _ w
  have nn : ∀ P, 0 ≤ A.tauAt P (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) (Arith.subDirectSum S S') :=
    fun _ => ENNReal.toReal_nonneg
  have h := (Arith.summable_tau sm).sum_le_tsum Pm fun P _ => mul_nonneg (Real.log_natCast_nonneg _) (nn P)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans (tau_add_le T H hS hS')) (by norm_num))
  rw [Finset.sum_coe_sort Pm fun P => ValLat.d1 (A.red P (S ⊓ S')) (A.red P S ⊓ A.red P S'), Finset.mul_sum]
  refine Finset.sum_le_sum fun P _ => ?_
  have a := Arith.red_step P _ _ (A.red P (Arith.subDirectSum S S')) (Arith.tauAtE_ne_top P sm)
  have a' := (le_add_of_nonneg_right (ValLat.d1_nonneg _ _)).trans a
  rw [ValLat.d1_self, Arith.img, cast_add, cast_add, A.red_oplus, PP.Sub.map_fromCols, PP.Sub.map_fromCols] at a'
  simp only [PP.Sub.map_one] at a'
  have l : (1 : ℝ) / 2 ≤ Real.log P := le_trans (by linarith [Real.log_two_gt_d9])
    (Real.log_le_log two_pos (by exact_mod_cast P.2.two_le))
  have v := (abs_le.1 (ValLat.abs_val_sub_le (A.red P (S ⊔ S')) (A.red P S ⊔ A.red P S'))).2
  have m1 := ValLat.modular (A.red P S) (A.red P S')
  have m2 := ValLat.modular S S'
  rw [ValLat.d1_of_le ((A.red P).monotone.map_inf_le S S')]
  simp only [val_eq_length, A.reduction_length] at v m1 m2 ⊢
  nlinarith [nn P]
theorem unit_of_cast {F : Type} [Field F] {t : Matrix ι ι ℤ} (h : IsUnit (intCastMatrix₂ F t)) : IsUnit (intCastMatrix₂ ℚ t) := by
  have e : ∀ (F : Type) [Field F], (intCastMatrix₂ F t).det = (t.det : F) := fun F _ => ((Int.castRingHom F).map_det t).symm
  rw [Matrix.isUnit_iff_isUnit_det, e, isUnit_iff_ne_zero] at h ⊢
  exact Int.cast_ne_zero.2 fun z => h (by rw [z, Int.cast_zero])
theorem red_mv [Nonempty ι] (P : Nat.Primes) (g) {t : Matrix ι ι ℤ} (h : IsUnit (intCastMatrix₂ (Kbar P) t)) (x : Tm A.toLeveledPartitionPartyModel ι) :
    (mvV (A.res P) g (intCastMatrix₂ _ t)).f (fun _ => A.red P (x ())) () = A.red P ((mvV A.toLeveledPartitionPartyModel g (intCastMatrix₂ ℚ t)).f x ()) := by
  change (((A.res P).act.hom g).app ι _).map (un _) = A.red P (((A.act.hom g).app ι _).map (un _))
  rw [invertibleReplacement_eq_of_isUnit h, invertibleReplacement_eq_of_isUnit (unit_of_cast h), ← A.red_act]
  refine ValLat.eq_of_le_of_val_le (L := (A.res P).M.Sub ι) (A.red_map P t _).1 (le_of_eq ?_)
  rw [val_eq_length, val_eq_length, A.reduction_length, length_map_of_isUnit h, A.reduction_length]
  exact length_map_of_isUnit (W := A.toLeveledPartitionPartyModel) (unit_of_cast h) _
theorem valDist_eq_inv_card_mul {F : Type} [Field F] {W : LeveledPartitionPartyModel F} {σ : Type} [Fintype σ] [Nonempty σ] (x y : Tm W σ) :
    ValLat.d1 x y = (card σ : ℝ)⁻¹ * ValLat.d1 (x ()) (y ()) := by
  rw [ValLat.d1, val_eq_inv_card_mul_length, val_eq_inv_card_mul_length, ← mul_sub]; rfl
theorem isoOn_b {N W : Type} [RkLat N] [RkLat W] {K : Sublattice N} (r : LengthPreservingMonotoneMap N W)
    (h : ∀ x ∈ K, ∀ y ∈ K, r.f (x ⊓ y) = r.f x ⊓ r.f y) : IsoOn (WF.St K) r.fil := by
  have k : ∀ x ∈ ValLat.cl (K : Set N), ∀ y ∈ ValLat.cl (K : Set N), r.f (x ⊓ y) = r.f x ⊓ r.f y := fun x hx y hy => by
    refine ValLat.eq_of_d1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ValLat.d1_nonneg _ _))
    obtain ⟨a, ha, da⟩ := hx (ε / 4) (by positivity)
    obtain ⟨b, hb, db⟩ := hy (ε / 4) (by positivity)
    have h₁ := (ValLat.d1_map_le r.f.monotone r.hv _ _).trans (WF.valDist_inf_inf_le x y a b)
    have h₂ := WF.valDist_inf_inf_le (r.f a) (r.f b) (r.f x) (r.f y)
    have h₃ := ValLat.d1_map_le r.f.monotone r.hv a x
    have h₄ := ValLat.d1_map_le r.f.monotone r.hv b y
    rw [h a ha b hb] at h₁
    rw [ValLat.d1_comm a x] at h₃
    rw [ValLat.d1_comm b y] at h₄
    linarith [ValLat.d1_triangle (r.f (x ⊓ y)) (r.f a ⊓ r.f b) (r.f x ⊓ r.f y)]
  refine ⟨fun c x _ => r.smul c x, fun x hx y hy => ?_⟩
  have e : dist (r.fil x) (r.fil y) = dist x y := by
    simp only [Fil.dist_def, Fil.ell, ValLat.rel, LengthPreservingMonotoneMap.fil_step, ← k _ (hx _) _ (hy _), ← k _ (hy _) _ (hx _), r.hv]
  exact ⟨e, map_box r.lip r.smul e⟩
def constSys {X Y : Type} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y] {Sel : Type}
    (p₀ : Sel) {K : Set X} (hK : IsClosedUnderAddSmul K) {f : X → Y} (hf : IsoOn K f) : FamSys Sel K Y where
  In y := ∀ p, y p ∈ K
  fam y := f (y p₀)
  const _ h _ := h
  mem _ h := h
  box _ _ a b := ⟨fun p => hK.2.2 _ (a p) _ (b p), (hf.2 _ (a _) _ (b _)).2⟩
  smul c _ a := ⟨fun p => hK.2.1 c _ (a p), hf.1 c _ (a _)⟩
  dist_le _ _ _ a b h := (hf.2 _ (a _) _ (b _)).1 ▸ h p₀
  le_dist _ _ _ a b h := (hf.2 _ (a _) _ (b _)).1 ▸ h p₀
  ip_eq y z _ a b h := by
    have z0 : f 0 = 0 := by simpa using hf.1 0 0 hK.1
    rw [← h p₀]
    simp only [ip, nrm]
    rw [← z0, (hf.2 _ (a _) _ (b _)).1, (hf.2 _ (a _) _ hK.1).1, (hf.2 _ (b _) _ hK.1).1]

end Gr
end HeightLimitLattices
