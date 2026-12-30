import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {ι : ℕ → T.KK →ₐ[Qb p] Ω} {k : ℕ} {d σ : Y.Q} {V V' : ValuationSubring T.KK} {C : Subfield L.K}
variable (t t' e α L k)
def uu (V : ValuationSubring T.KK) : L.K := L.lm fun a => algebraMap _ _ (us t t' e α k V a)
def ww (V : ValuationSubring T.KK) : L.K := L.lm fun a => algebraMap _ _ (ws t t' e α k V a)
def XX (ι : ℕ → T.KK →ₐ[Qb p] Ω) : L.K := L.lm fun a => ι a (xs t t' e α k a)
def LimitCoordinate (ι : ℕ → T.KK →ₐ[Qb p] Ω) : L.K := L.lm fun a => ι a (ys t t' e α k a)
def ff : Cubic L.K := ⟨1, -uu t t' e α L k (e.E 1) - uu t t' e α L k (e.E 2), uu t t' e α L k (e.E 1) * uu t t' e α L k (e.E 2), 0⟩
structure Fa (C : Subfield L.K) : Prop where
  ab : IsUnramifiedClassBasis T t t'
  ok : e.EllipticSubgroupCondition (t.ker ⊓ t'.ker)
  a0 : ∀ a, α a ≠ 0
  mem : ∀ x, x ∈ C ↔ ∃ a, L.Lc a x
  cl : IsClosed (C : Set L.K)
  alg : ∀ x, IsAlgebraic C x → x ∈ C
  cm : ∀ k V, AreApartOnHighLevels t t' k e.O V → IsCompatibleSequence (us t t' e α k V) ∧ IsCompatibleSequence (ws t t' e α k V)
  lc : ∀ a, IsCompatibleSequence a → ∃ x, L.Lc a x ∧ (∀ s, L.Lc (fun n => a (n - s)) (x ^ p ^ s)) ∧ (x ≠ 0 → ∀ᶠ n in atTop, ‖a n‖ ^ p ^ n = ‖x‖)
  ne : ∀ k V V', AreApartOnHighLevels t t' k e.O V → AreApartOnHighLevels t t' k e.O V' → AreApartOnHighLevels t t' k V V' → uu t t' e α L k V = uu t t' e α L k V' → ww t t' e α L k V ≠ ww t t' e α L k V'
  ge : ∃ ι, IsGenericPointOfLimitCurve t t' e α L ι 0
  up : ∀ ι k, IsGenericPointOfLimitCurve t t' e α L ι 0 → IsGenericPointOfLimitCurve t t' e α L ι k
variable {t t' e α L k}
theorem isNonarchimedean_comp_and_apply_algebraMap (na : IsNonarchimedean v) (hv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (ι : T.KK →ₐ[Qb p] Ω) : IsNonarchimedean (v.comp ι.injective) ∧ ∀ c : Qb p, v.comp ι.injective (algebraMap _ _ c) = ‖c‖ :=
  ⟨fun a b => (congrArg v (map_add ι a b)).trans_le (na _ _), fun c => (congrArg v (ι.commutes c)).trans (hv c)⟩
theorem exists_limitFieldProperties_of (l1 : W.L1) (uc : N.ConstantsAndShiftsAreRoots) (l2 : L2) : ForAllTowersWithLimitField fun _ _ _ _ t t' e _ α _ _ _ _ L => ∃ C, Fa t t' e α L C := by
  intro p _ Ω _ _ _ v p2 na hv Y T t t' e ζ α L ι ab ok hζ hα
  obtain ⟨⟨C, c1, c2, c3⟩, u⟩ := uc p Ω v p2 na hv L
  have l1 := fun k => (l1 p Y T t t' e ab ok (v.comp ι.injective) ζ (isNonarchimedean_comp_and_apply_algebraMap na hv ι).1 (isNonarchimedean_comp_and_apply_algebraMap na hv ι).2 hζ α k _ _ hα rfl rfl).1
  have l2 := l2 p Ω v p2 na hv Y T t t' e ζ α L ι ab ok hζ hα
  refine ⟨C, ab, ok, fun a => norm_ne_zero_iff.1 (by rw [(hα.2.2 a).1]; exact mul_ne_zero (norm_ne_zero_iff.2 hα.2.1) (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))), c1, c2, c3,
    fun k V h => ⟨(l1 k V h).1, (l1 k V h).2.1⟩, fun a h => (u a h).imp fun x o => ⟨o.1, o.2.1, fun n => (o.2.2.1 n).elim fun _ q => q.2⟩, fun k V V' h h' n e1 e2 => ?_, ⟨_, l2.1 ι hα⟩, fun ι k h => (l2.2 ι k h).1⟩
  obtain ⟨δ, d0, hδ⟩ := (l1 k V h).2.2 V' h' n
  obtain ⟨x, hx, -⟩ := u _ (l1 k V h).1
  obtain ⟨x', hx', -⟩ := u _ (l1 k V' h').1
  obtain ⟨y, hy, -⟩ := u _ (l1 k V h).2.1
  obtain ⟨y', hy', -⟩ := u _ (l1 k V' h').2.1
  rw [uu, uu, LimitField₂.HasLimitInField.lm hx, LimitField₂.HasLimitInField.lm hx'] at e1
  rw [ww, ww, LimitField₂.HasLimitInField.lm hy, LimitField₂.HasLimitInField.lm hy'] at e2
  have n1 := (LimitField₂.HasLimitInField.sub hx hx').nrm
  have n2 := (LimitField₂.HasLimitInField.sub hy hy').nrm
  simp only [e1, e2, sub_self, norm_zero, Pi.sub_apply, ← map_sub, hv] at n1 n2
  obtain ⟨a, o, o1, o2⟩ := ((hδ.filter_mono L.le).and ((n1.eventually (gt_mem_nhds d0)).and (n2.eventually (gt_mem_nhds d0)))).exists
  rcases max_choice ‖us t t' e α k V a - us t t' e α k V' a‖ ‖ws t t' e α k V a - ws t t' e α k V' a‖ with q | q <;> rw [q] at o <;> linarith
namespace Fa
variable (F : Fa t t' e α L C)
include F
theorem w2 (a k : ℕ) : type_of% (w2_holds p Y T t t' e F.ab F.ok (lvO F.ab a k) (ker_inf_ker_le_level a k)) := w2_holds p Y T t t' e F.ab F.ok (lvO F.ab a k) (ker_inf_ker_le_level a k)
theorem pt (h : AreApartOnHighLevels t t' k e.O V) : L.Lc (us t t' e α k V) (uu t t' e α L k V) ∧ L.Lc (ws t t' e α k V) (ww t t' e α L k V) :=
  (F.cm k V h).imp (fun o => (F.lc _ o).elim fun _ q => by rw [uu, LimitField₂.HasLimitInField.lm q.1]; exact q.1) fun o => (F.lc _ o).elim fun _ q => by rw [ww, LimitField₂.HasLimitInField.lm q.1]; exact q.1
theorem ptC (h : AreApartOnHighLevels t t' k e.O V) : uu t t' e α L k V ∈ C ∧ ww t t' e α L k V ∈ C := (F.pt h).imp (fun o => (F.mem _).2 ⟨_, o⟩) fun o => (F.mem _).2 ⟨_, o⟩
theorem apE (k : ℕ) (i) : AreApartOnHighLevels t t' k e.O (e.E i) := ⟨F.ok.1, ((F.ok.2.2 ⊤ le_top).2.2.2.2.1 i).1, .of_forall fun a => ((F.ok.2.2 (lvO F.ab a k) (ker_inf_ker_le_level a k)).2.2.2.2.1 i).2⟩
theorem apart_move_of_eventually_not_mem (h : IsPlaceTrivialOnConstants (Qb p) V) (hd : ∀ᶠ a in atTop, d ∉ TowerLevelSubgroup t t' a k) : AreApartOnHighLevels t t' k V (mv T d V) := ⟨h, translate_isPlace h d, hd.mono fun a o q => o ((w2_st F.ab (ker_inf_ker_le_level a k) h).1 q)⟩
theorem on0 (h : AreApartOnHighLevels t t' k e.O V) : ∀ᶠ a in atTop, LiesOnCubicCurve (e.f (TowerLevelSubgroup t t' a k)) (e.u (TowerLevelSubgroup t t' a k) V) (e.w (TowerLevelSubgroup t t' a k) V) := h.2.2.mono fun a o => w2_pt F.ok (U := lvO F.ab a k) (ker_inf_ker_le_level a k) h.2.1 o
theorem eE (k : ℕ) : uu t t' e α L k (e.E 0) = 0 ∧ (∀ i, ww t t' e α L k (e.E i) = 0) ∧ ∀ i j, uu t t' e α L k (e.E i) = uu t t' e α L k (e.E j) → i = j := by
  have w0 : ∀ i, ww t t' e α L k (e.E i) = 0 := fun i => LimitField₂.HasLimitInField.uq (F.pt (F.apE k i)).2 (LimitField₂.hasLimitInField_zero.cg (((F.on0 (F.apE k i)).filter_mono L.le).mono fun a o => by
    simp [ws, (eq_zero_iff_exists_root_of_on F.ok (lvO F.ab a k).isOpen (ker_inf_ker_le_level a k) o).2 ⟨i, rfl⟩]))
  refine ⟨LimitField₂.HasLimitInField.uq (F.pt (F.apE k 0)).1 (LimitField₂.hasLimitInField_zero.cg (.of_forall fun a => by simp [us, show e.u (TowerLevelSubgroup t t' a k) (e.E 0) = 0 from (F.ok.2.2 (lvO F.ab a k) (ker_inf_ker_le_level a k)).2.2.2.1])), w0, fun i j h => by_contra fun n => ?_⟩
  refine F.ne k _ _ (F.apE k i) (F.apE k j) ⟨(F.apE k i).2.1, (F.apE k j).2.1, (((F.on0 (F.apE k i)).and (F.apE k i).2.2).and (F.apE k j).2.2).mono fun a o q => n ?_⟩ h (by rw [w0, w0])
  exact index_eq_of_coordinate_eq F.ok (lvO F.ab a k).isOpen (ker_inf_ker_le_level a k) o.1.1 i j (((F.w2 a k).2.1 _ _ (F.apE k i).2.1 (F.apE k j).2.1 o.1.2 o.2).1 q).1
theorem on {x y : L.K} {a b : ℕ → Ω} (hx : L.HasLimitInField a x) (h : ∀ᶠ n in L.F, b n ^ 2 = a n * (a n - algebraMap _ _ (us t t' e α k (e.E 1) n)) * (a n - algebraMap _ _ (us t t' e α k (e.E 2) n))) (hy : y = L.lm b) :
    L.HasLimitInField b y ∧ LiesOnCubicCurve (ff t t' e α L k) x y := by
  have o : L.HasLimitInField (b ^ 2) _ := ((hx.mul (hx.sub (F.pt (F.apE k 1)).1)).mul (hx.sub (F.pt (F.apE k 2)).1)).cg (h.mono fun n q => q.symm)
  obtain ⟨l, hl⟩ := o.sq
  rw [hl.lm] at hy
  subst hy
  obtain ⟨e0, -, e1⟩ := F.eE k
  refine ⟨hl, w2_on.2 ⟨rfl, ?_, by rw [(hl.pow 2).uq o, ff]; ring⟩⟩
  rw [show (ff t t' e α L k).discr = (uu t t' e α L k (e.E 1) * uu t t' e α L k (e.E 2) * (uu t t' e α L k (e.E 1) - uu t t' e α L k (e.E 2))) ^ 2 by simp only [ff, Cubic.discr]; ring]
  exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (fun q => by simpa using e1 1 0 (q.trans e0.symm)) fun q => by simpa using e1 2 0 (q.trans e0.symm)) fun q => by simpa using e1 1 2 (sub_eq_zero.1 q))
theorem onp (h : AreApartOnHighLevels t t' k e.O V) : LiesOnCubicCurve (ff t t' e α L k) (uu t t' e α L k V) (ww t t' e α L k V) :=
  (F.on (F.pt h).1 (((F.on0 h).filter_mono L.le).mono fun a o => by
    have := F.a0 a
    simp only [← map_pow, ← map_sub, ← map_mul, us, ws]; congr 1; rw [div_pow, (w2_on.1 o).2.2, El.f]; field_simp; ring) rfl).2
theorem a1 (a : ℕ) : algebraMap (Qb p) T.KK (α a) ≠ 0 := by simpa using F.a0 a
variable (G : IsGenericPointOfLimitCurve t t' e α L ι 0)
include G
theorem xy (k : ℕ) : IsTowerLimit L ι (xs t t' e α k) (XX t t' e α L k ι) ∧ IsTowerLimit L ι (ys t t' e α k) (LimitCoordinate t t' e α L k ι) ∧ LiesOnCubicCurve (ff t t' e α L k) (XX t t' e α L k ι) (LimitCoordinate t t' e α L k ι) ∧ XX t t' e α L k ι ∉ C := by
  obtain ⟨x, hx, n⟩ := (F.up ι k G).1
  rw [XX, LimitField₂.HasLimitInField.lm hx]
  have := F.on (k := k) (b := fun a => ι a (ys t t' e α k a)) hx (.of_forall fun a => by
    have := F.a1 a
    have o := (w2_on (k := T.KK)).1 (F.ok.2.2 (lvO F.ab a k) (ker_inf_ker_le_level a k)).2.1
    simp only [← (ι a).commutes, ← map_pow, ← map_sub, ← map_mul]; congr 1
    simp only [xs, ys, us, Algebra.smul_def, map_inv₀, map_pow, map_div₀, mul_pow]
    rw [show e.y (TowerLevelSubgroup t t' a k) ^ 2 = _ from o.2.2]
    simp only [El.f, Cubic.map, map_sub, map_neg, map_mul, map_zero, lvO]; field_simp; ring) rfl
  exact ⟨hx, this.1, this.2, fun o => ((F.mem _).1 o).elim n⟩
theorem xne (h : AreApartOnHighLevels t t' k e.O V) : XX t t' e α L k ι ≠ uu t t' e α L k V := fun o => (F.xy G k).2.2.2 (o ▸ (F.ptC h).1)
theorem fs (h : AreApartOnHighLevels t t' k e.O V) : IsTowerLimit L ι (fs t t' e α k V) (ph (XX t t' e α L k ι) (LimitCoordinate t t' e α L k ι) (uu t t' e α L k V) (ww t t' e α L k V)) :=
  (((F.xy G k).2.1.add (isTowerLimit_algebraMap_iff.2 (F.pt h).2)).div ((F.xy G k).1.sub (isTowerLimit_algebraMap_iff.2 (F.pt h).1)) (sub_ne_zero.2 (F.xne G h))).cg ((h.2.2.filter_mono L.le).mono fun a o => by
    have := F.a1 a
    have n : e.x (TowerLevelSubgroup t t' a k) - _ ≠ 0 := w2_ne F.ok (U := lvO F.ab a k) (ker_inf_ker_le_level a k) (e.u (TowerLevelSubgroup t t' a k) V)
    simp only [M.fs, El.φ, if_neg o, ph, xs, ys, us, ws, Algebra.smul_def, map_inv₀, map_pow, map_div₀, Pi.div_apply, Pi.add_apply, Pi.sub_apply]; field_simp)
theorem point_function_not_mem_of_apart (h : AreApartOnHighLevels t t' k e.O V) : ph (XX t t' e α L k ι) (LimitCoordinate t t' e α L k ι) (uu t t' e α L k V) (ww t t' e α L k V) ∉ C := fun o => by
  have n := sub_ne_zero.2 (F.xne G h)
  have q := (w2_on.1 (F.xy G k).2.2.1).2.2
  have r : LimitCoordinate t t' e α L k ι = _ * _ - ww t t' e α L k V := eq_sub_of_add_eq (div_mul_cancel₀ _ n).symm
  refine (F.xy G k).2.2.2 (F.alg _ (IsIntegral.isAlgebraic ⟨Polynomial.X * (Polynomial.X - Polynomial.C ⟨_, (F.ptC (F.apE k 1)).1⟩) * (Polynomial.X - Polynomial.C ⟨_, (F.ptC (F.apE k 2)).1⟩) -
    (Polynomial.C ⟨_, o⟩ * (Polynomial.X - Polynomial.C ⟨_, (F.ptC h).1⟩) - Polynomial.C ⟨_, (F.ptC h).2⟩) ^ 2, by monicity!, ?_⟩))
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  change _ * (_ - uu t t' e α L k (e.E 1)) * (_ - uu t t' e α L k (e.E 2)) - (_ / _ * (_ - uu t t' e α L k V) - ww t t' e α L k V) ^ 2 = 0
  rw [← r, q, ff]; ring
theorem tr (hd : t d = 1) (n : ∀ a, d ∉ TowerLevelSubgroup t t' a k) {φ} (hφ : φ = ph (XX t t' e α L k ι) (LimitCoordinate t t' e α L k ι) (uu t t' e α L k (mv T d e.O)) (ww t t' e α L k (mv T d e.O))) :
    XX t t' e α L k (tl ι d) = φ ^ 2 - XX t t' e α L k ι - (uu t t' e α L k (mv T d e.O) + (ff t t' e α L k).b) ∧ LimitCoordinate t t' e α L k (tl ι d) = -LimitCoordinate t t' e α L k ι - φ * (XX t t' e α L k (tl ι d) - XX t t' e α L k ι) := by
  have h := F.apart_move_of_eventually_not_mem F.ok.1 (.of_forall n)
  have o := hφ ▸ F.fs G h
  have q := F.xy (G.tl F.ab F.ok hd) k
  have r := F.xy G k
  have w := fun a => (((F.w2 a k).2.2 d).2 (n a) _ rfl).2.2
  refine ⟨(li_tl_iff_li_af_comp.1 q.1).uq ((((o.pow 2).sub r.1).sub ((isTowerLimit_algebraMap_iff.2 (F.pt h).1).add ((isTowerLimit_algebraMap_iff.2 (F.pt (F.apE k 1)).1).neg.sub (isTowerLimit_algebraMap_iff.2 (F.pt (F.apE k 2)).1)))).cg (.of_forall fun a => ?_)),
    (li_tl_iff_li_af_comp.1 q.2.1).uq ((r.2.1.neg.sub (o.mul ((li_tl_iff_li_af_comp.1 q.1).sub r.1))).cg (.of_forall fun a => ?_))⟩
  · have := F.a1 a
    simp only [Function.comp, xs, tower_action_smul₂]; rw [show T.af d (e.x (TowerLevelSubgroup t t' a k)) = _ from (w a).1]
    simp only [M.fs, xs, us, El.f, lvO, Algebra.smul_def, map_inv₀, map_pow, map_div₀, map_add, map_sub, map_neg, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]; field_simp
  · have := F.a1 a
    simp only [Function.comp, xs, ys, tower_action_smul₂, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]; rw [show T.af d (e.y (TowerLevelSubgroup t t' a k)) = _ from (w a).2]
    simp only [M.fs, lvO, Algebra.smul_def, map_inv₀, map_pow]; field_simp
omit G in
theorem per (hd : ∀ a, d ∈ TowerLevelSubgroup t t' a k) : XX t t' e α L k (tl ι d) = XX t t' e α L k ι ∧ LimitCoordinate t t' e α L k (tl ι d) = LimitCoordinate t t' e α L k ι :=
  ⟨congrArg L.lm (funext fun a => congrArg (ι a) (tower_mem_fixedField_iff₂.1 (coordinates_mem_fixedField_level F.ab F.ok a k).1 d (hd a))), congrArg L.lm (funext fun a => congrArg (ι a) (tower_mem_fixedField_iff₂.1 (coordinates_mem_fixedField_level F.ab F.ok a k).2 d (hd a)))⟩
end Fa
end ProPGrothendieck.CurveTowers.U.M
