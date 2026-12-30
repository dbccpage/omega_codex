import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.RankOneScalars
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CauchySeries
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity.BoundaryValueLift
open Ch _root_.ArtinAllFields.Cx Lc Filter Function
open ArtinAllFields.EF.Op
open Sh (Oper HasCen)
open Sh.Oper (twistBy)
open DualOperator (BdSer)
variable {p n n' : ℕ} [Fact p.Prime] {K R J G : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S M : Set (Pl K)} {χ : (Af K)ˣ →* Rˣ}

section
open DualOperator Sh.Face
variable {W W₁ W₂ : Type} [AddCommGroup W] [Module R W] [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] {b : Bool} {T : Oper (n + n') R X S}
  {𝓈 : ℕ → Finset J} {r : J → J → R} {T₁ : J → Oper n R X S} {T₂ : J → Oper n' R X S} {ω₁ ω₂ : (Af K)ˣ →* Rˣ}

theorem std_twist {σ : Submodule R (LeviGroup n n' (Af K) → W)} {μ : W₁ →ₗ[R] W₂ →ₗ[R] W} {π₁ π₂} (s : IsStdProd X S σ μ π₁ π₂) (cl : IsClassFn S χ) :
    IsStdProd X S (lsub X S χ σ) μ (tsub X S χ π₁) (tsub X S χ π₂) := by
  have ch {N} {δ : Fin N → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) : IsChar p S fun i => χ⁻¹ * δ i := ⟨c.lev, c.nil, fun i => by
    have := (cl.smooth.comp_continuous (f := part S) (Lc.continuous_part S)).comp₂ (c.smooth i) fun a b => a⁻¹ * b
    simpa only [Function.comp_def, MonoidHom.mul_apply, MonoidHom.inv_apply] using this⟩
  have pr (a : Submodule R (GA K n → W)) (b : Submodule R (GA K n' → W)) : lsub X S χ (pair a b) = pair (tsub X S χ a) (tsub X S χ b) := by
    refine Submodule.ext fun f => and_congr (forall_congr' fun y => ?_) (forall_congr' fun y => ?_) <;>
    · rw [mem_tsub, ← Submodule.smul_mem_iff' _ (χ (X.cls (part S y)))]
      refine iff_of_eq (congrArg _ (funext fun x => ?_))
      simp [scale_apply, cls_part, smul_smul, Sh.Face.cls_levi]
  cases s with
  | left _ c => simp only [pr, tsub_flagged_eq_flagged_inv_mul]; exact .left _ (ch c)
  | right c _ => simp only [pr, tsub_flagged_eq_flagged_inv_mul]; exact .right (ch c) _

variable (S n χ) in
def onCen : (Af K)ˣ →* Rˣ := .mk' (fun z => χ (part S z ^ n)) (by simp only [MonoidHom.map_mul, mul_pow, implies_true])

theorem smooth_onCen (h : IsLocallyConstant χ) : IsLocallyConstant (onCen n S χ) := h.comp_continuous ((continuous_part S).pow n)

theorem ser_twist (c : IsClassFn S χ) (H : BdSer b T 𝓈 r T₁ T₂ false (centralCharacterGraph p (ω₁ * onCen n S χ⁻¹)) (centralCharacterGraph p (ω₂ * onCen n' S χ⁻¹))) :
    BdSer b (twistBy χ T) 𝓈 r (fun i => twistBy χ (T₁ i)) (fun i => twistBy χ (T₂ i)) false (centralCharacterGraph p ω₁) (centralCharacterGraph p ω₂) := by
  rintro A _ _ φ @⟨W, W₁, W₂, _, _, _, _, _, _, π, σ, μ, π₁, π₂, h, k⟩ std π₀ ⟨bij, z₁, z₂⟩
  dsimp only at π₀ bij z₁ z₂ ⊢
  obtain ⟨ψ, c', e⟩ : ∃ ψ : (Af K)ˣ →* Aˣ, IsClassFn S ψ ∧ ∀ x, φ (χ x) = ψ x := ⟨(Units.map φ.toMonoidHom).comp χ, ArtinAllFields.Pat.cls_comp c (Units.map φ.toMonoidHom), fun _ => rfl⟩
  have cen {N} {V : Type} [AddCommGroup V] [Module A V] {π : Submodule A (GA K N → V)} {ω} (cen : HasCen X S π (Prod.map id φ '' centralCharacterGraph p ω)) :
      HasCen X S (tsub X S ψ π) (Prod.map id φ '' centralCharacterGraph p (ω * onCen N S χ⁻¹)) := by
    rintro _ ⟨_, ⟨z, k, rfl⟩, rfl⟩ f m a
    refine MulAction.injective (ψ (X.cls (part S a)))⁻¹ (.trans ?_ (cen _ ⟨_, ⟨z, k, rfl⟩, rfl⟩ _ (mem_tsub.1 m) a))
    simp only [Prod.map, id, onCen, MonoidHom.mul_apply, MonoidHom.mk'_apply, MonoidHom.inv_apply, ← χ.map_inv, Units.val_mul, RingHom.map_mul, e, Units.smul_def, smul_smul]
    congr 1
    simp [cls_part, cls_nat, det_diag, part_part]; ring
  have push {N} (Z : Oper N R X S) : (twistBy χ Z).push φ S = twistBy ψ (Z.push φ S) :=
    Oper.push_eq φ le_rfl _ ((Oper.over_iff_chainMap_over ..).1 (((Oper.over_iff_chainMap_over ..).2 (Z.ov_ch_push_ch φ le_rfl)).twistBy c c' e))
  rw [show Sh.Face.tw n' A X = _ from (tf_ep_natCast_eq n').symm] at bij
  have u : IsCoeffTwist X S (ep p K A n') π₁ π₀ := ⟨isClassFn_epsPow X h.lev h.nil _, fun f => (Set.ext_iff.1 bij.image_eq _).symm.trans (LeftInverse.injective twistFun_inv_twistFun).mem_set_image⟩
  have t := tw_tsub X π c'
  have t₀ := tw_tsub X π₀ c'
  have t₁ := tw_tsub X π₁ c'
  have t₂ := tw_tsub X π₂ c'
  have v := t₁.symm.trans (u.trans t₀)
  rw [show ψ * ep p K A n' * ψ⁻¹ = ep p K A n' from MonoidHom.ext fun _ => mul_inv_cancel_comm ..] at v
  have r := H A φ ⟨isStep_tw h t, isProd_tw t₁ t₂ k⟩ (std_twist std c') (tsub X S ψ π₀)
    ⟨by rw [show Sh.Face.tw n' A X = _ from (tf_ep_natCast_eq n').symm]; exact ⟨fun f => (v.mem f).2, (LeftInverse.injective twistFun_inv_twistFun).injOn, fun f m => ⟨_, (v.symm.mem f).2 m, tf_tf_inv_cancel f⟩⟩, cen z₁, cen z₂⟩
  dsimp only at r
  have m := (map_then X.valid_sys (t₁.sys ∅) (v.sys ∅) (tf X (ep p K A n' * ψ)) fun _ _ f _ => by rw [twistFun_twistFun]).2
  have m' := (map_then X.valid_sys (u.sys ∅) (t₀.sys ∅) (tf X (ep p K A n' * ψ)) fun _ _ f _ => by
    rw [twistFun_twistFun, show ψ * ep p K A n' = ep p K A n' * ψ from MonoidHom.ext fun _ => mul_comm (G := Aˣ) ..]).2
  simp only [← LinearMap.comp_apply, ← LinearMap.ext_iff] at m m'
  replace r := r.pre h.lev t
  rw [LinearMap.comp_assoc, endMap_twist h k t t₁ t₂, ← LinearMap.comp_assoc, LinearMap.rTensor_comp_map, m, ← m', ← LinearMap.map_comp_rTensor, LinearMap.comp_assoc] at r
  simp only [push]
  exact r.back t₀ t₂

theorem flipCen_image_cens (ω : (Af K)ˣ →* Rˣ) : flipCen p n S '' centralCharacterGraph p ω = centralCharacterGraph p (ω * onCen n S (ep p K R (1 - n)))⁻¹ := by
  have inv {z} (h : z ∈ wildUnits p K) : z⁻¹ ∈ wildUnits p K := ⟨by rw [map_inv, h.1, inv_one], fun v m => by
    simpa only [map_mul, h.2 v m, mul_one, map_one] using congrArg (ArtinSoluble.Z.K.Ad.val v) z.inv_mul⟩
  have e (z) : flipCen p n S (z, (ω z).1) = (z⁻¹, ((ω * onCen n S (ep p K R (1 - n)))⁻¹ z⁻¹).1) := by
    rw [MonoidHom.inv_apply, MonoidHom.map_inv, inv_inv, flipCen, map_zpow]; rfl
  simp only [centralCharacterGraph, Set.image_image, e]
  exact Set.ext fun _ => ⟨fun ⟨z, m, e⟩ => ⟨_, inv m, e⟩, fun ⟨z, m, e⟩ => ⟨_, inv m, by simpa only [inv_inv] using e⟩⟩

variable (lev : IsLev p S) (nil : IsNilpotent (p : R)) (c : IsClassFn S χ)
include lev nil c

theorem conv_move {𝔉 : Filter J} {P} {Z : Oper n R X S} (h : Conv 𝔉 P Z) (s) : Conv 𝔉 (fun t => CompressionRigidity.move s χ (P t)) (CompressionRigidity.move s χ Z) := by
  have tw {χ : (Af K)ˣ →* Rˣ} {P} {Z : Oper n R X S} (c : IsClassFn S χ) (h : Conv 𝔉 P Z) : Conv 𝔉 (fun t => twistBy χ (P t)) (twistBy χ Z) := fun C x => by
    simp only [Oper.ch_twistBy_eq_tt _ c, tt_apply]; exact (h _ _).mono fun _ => congrArg _
  cases s
  · exact tw c h
  refine tw (P := fun t => (P t).flip) (Z := Z.flip) c fun C x => ?_
  simp only [Oper.flip_eq, Oper.ch_dual_eq_dualTransport, dualTransport_apply]
  exact (tw (isClassFn_epsPow X lev nil _) h _ _).mono fun _ => congrArg _

theorem sc_move {T : Oper 1 R X S} (h : ∀ v, (T * Oper.hecke X S v 1 - Oper.hecke X S v 1 * T).Null) (s) : ∃ r, IsSc (CompressionRigidity.move s χ T) r := by
  have tw {χ : (Af K)ˣ →* Rˣ} (c : IsClassFn S χ) : ∃ r, IsSc (twistBy χ T) r := exists_sc lev nil fun v => by
    rw [← Oper.twistBy_hecke lev c v 1, ← map_mul, ← map_mul, ← map_sub, mul_smul_comm, smul_mul_assoc, ← smul_sub, Algebra.smul_def]
    exact .twistBy (by simpa only [mul_one] using (h v).sandwich _ 1)
  cases s
  · exact tw c
  have e (Z : Oper 1 R X S) : Z.flip = Z.dual := by rw [Oper.flip_eq, show ep p K R (1 - (1 : ℕ)) = 1 from MonoidHom.ext fun _ => zpow_zero _, Oper.twistBy_one]
  rw [CompressionRigidity.move, AlgHom.comp_apply, CompressionRigidity.fl, e, Oper.twistBy_dual _ c, ← e]
  exact (tw (χ := χ⁻¹) (ArtinAllFields.Pat.cls_comp c (·⁻¹))).imp fun _ h => h.flip lev nil
end

open BoundaryOperators
open MC (LaurentRing₃)
open MC.Th (stageThetaOperator)
open scoped ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
variable [CommGroup G] [Finite G] {u u' : Bool → R} {T₁ : G × ℤ → Oper n R X S}

def Coeffs (T : G × ℤ → Oper n R X S) : Prop := ∃ Z : (LaurentMonoidAlgebra R G →+ R) →ₗ[R] Oper n R X S, (∀ x, Z (cf x).toAddMonoidHom = T x) ∧
  ∀ (J : Type) (𝔉 : Filter J) (ℓ : J → LaurentMonoidAlgebra R G →+ R) (l : LaurentMonoidAlgebra R G →+ R), (∀ y, ∀ᶠ t in 𝔉, ℓ t y = l y) → Conv 𝔉 (fun t => Z (ℓ t)) (Z l)

variable (u T₁) in
def Joins (all : Bool) (T₂ : G × ℤ → Oper n' R X S) : Prop := ∀ ω₁ ω₂ : (Af K)ˣ →* Rˣ, IsLocallyConstant ω₁ → IsLocallyConstant ω₂ → ∀ x, ∃ T, ∀ b,
  BdSer b T (win G) (fun i j => u b * cf (rest x i j) (1 : LaurentMonoidAlgebra R G)) T₁ T₂ all (centralCharacterGraph p ω₁) (centralCharacterGraph p ω₂)

theorem rest_comm (x i j : G × ℤ) : rest x i j = rest x j i := by rw [rest, rest, mul_comm, add_comm]

theorem Joins.move [NeZero n] [NeZero n'] {T₂ : _ → Oper n' R X S} (h : Joins u T₁ true T₂) (h' : Joins u' T₂ true T₁) (lev : IsLev p S) (nil : IsNilpotent (p : R)) (c : IsClassFn S χ) (s) :
    Joins (cond s u' u) (fun i => CompressionRigidity.move s χ (T₁ i)) false fun i => CompressionRigidity.move s χ (T₂ i) := by
  have k : Joins (cond s u' u) (fun i => fl s (T₁ i)) false fun i => fl s (T₂ i) := fun ω₁ ω₂ l₁ l₂ x => by
    cases s
    · exact (h _ _ l₁ l₂ x).imp fun _ h b => (h b).std
    have e (n) := smooth_onCen (n := n) (S := S) (DualOperator.isClassFn_epsPow X lev nil (1 - n)).1
    obtain ⟨T', H⟩ := h' (ω₂ * onCen n' S (DualOperator.ep p K R (1 - n')))⁻¹ (ω₁ * onCen n S (DualOperator.ep p K R (1 - n)))⁻¹ (l₂.mul (e _)).inv (l₁.mul (e _)).inv x
    obtain ⟨T, eq⟩ : ∃ T : Oper (n + n') R X S, HEq T T' := by rw [add_comm n]; exact ⟨_, .rfl⟩
    refine ⟨T.flip, fun b => BdSer.flip (T₁ := T₁) (T₂ := T₂) ?_ nil eq⟩
    simpa only [flipCen_image_cens, cond_true, rest_comm x] using H b
  intro ω₁ ω₂ l₁ l₂ x
  have e (n) := smooth_onCen (n := n) (S := S) (χ := χ⁻¹) c.1.inv
  obtain ⟨T, H⟩ := k (ω₁ * onCen n S χ⁻¹) (ω₂ * onCen n' S χ⁻¹) (l₁.mul (e _)) (l₂.mul (e _)) x
  exact ⟨_, fun b => ser_twist c (H b)⟩

theorem lifts [NeZero n] {T₂ : _ → Oper 1 R X S} (h : Joins u T₁ true T₂) (h' : Joins u' T₂ true T₁) (c₁ : Coeffs T₁) (c₂ : Coeffs T₂) (lev : IsLev p S) (nil : IsNilpotent (p : R))
    (c : IsClassFn S χ) (s) {σ : G × ℤ → R} (sc : ∀ x, IsSc (move s χ (T₂ x)) (σ x)) (x : G × ℤ) :
    ∃ Z, Conv atTop (fun M => ∑ i ∈ win G M, σ (x.1 / i.1, x.2 - i.2) • T₁ i) Z ∧ ∀ ω : (Af K)ˣ →* Rˣ, IsLocallyConstant ω → Lifts ω fun b => cond s u' u b • move s χ Z := by
  have low (g) : ∀ᶠ k in atBot, σ (g, k) = 0 := by
    obtain ⟨Z, e, cv⟩ := c₂
    obtain ⟨y, one⟩ : ∃ y, ArtinAllFields.Zeta.mass R X S y = 1 := ⟨_, (ArtinAllFields.Zeta.Lat.mass_ind 1 [default]).trans (if_pos rfl)⟩
    have su : X.IsSupp S .univ := fun _ _ _ _ => trivial
    filter_upwards [conv_move lev nil c (cv ℤ atBot (fun k => (cf (g, k)).toAddMonoidHom) 0 fun y =>
      (MC.MainConjecturePropagation.ThetaPropagation.eventually_atBot_lau_coeff_eq_zero (y.coeff g)).exists.elim fun k => (eventually_lt_atBot k).mono) s ⟨R, X.principalSeriesAt R S fun _ => 1, _, su⟩ y] with k z
    have := sc (g, k) y
    rw [e, Z.map_zero, map_zero, map_zero, ← DualOperator.lin_eq _ su] at z
    rw [one, mul_one] at this
    exact this.symm.trans ((congrArg (ArtinAllFields.Zeta.mass R X S) z).trans (map_zero _))
  obtain ⟨a, rfl⟩ : ∃ a : LaurentMonoidAlgebra R G, (cf · a) = σ := ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm fun g => HahnSeries.ofSuppBddBelow (fun k => σ (g, k))
    ((eventually_atBot.1 (low g)).imp fun _ h k ne => (not_le.1 (mt (h k) ne)).le)), rfl⟩
  obtain ⟨Z, e, cv⟩ := c₁
  refine ⟨Z ((cf x).toAddMonoidHom.comp (.mulLeft a)), ?_, fun ω l => ?_⟩
  · simp only [← e, ← Z.map_smul, ← map_sum Z]
    refine cv _ _ _ _ fun y => (cauchy a y 1 x).mono fun N h => ?_
    have one (j) : cf j (1 : LaurentMonoidAlgebra R G) = if j = (1, 0) then 1 else 0 := by
      change MC.LaurentRing₃.coeff j.2 (Finsupp.single 1 1 j.1) = _
      have : MC.LaurentRing₃.coeff j.2 (1 : LaurentRing₃ R) = if j.2 = 0 then 1 else 0 := HahnSeries.coeff_single.trans (by congr)
      by_cases h : j.1 = 1 <;> simp [h, this, Prod.ext_iff]
    simpa [one, show (1, 0) ∈ win G N by simp [win], rest] using h.symm
  obtain ⟨T, H⟩ := h.move h' lev nil c s ω 1 l (.const 1) x
  generalize cond s u' u = v at H
  refine ⟨T, fun b => ⟨_, fun N k => cf ((win G N ×ˢ win G N).toList.getD k 1).2 a, hasBdLoc (H b) (win G) id (fun _ => Set.bijOn_id _) 1, fun _ _ _ => sc _, ?_⟩⟩
  have := conv_move lev nil c (cv ℕ atTop (fun N => ∑ i ∈ win G N ×ˢ win G N, cf i.2 a • (v b * cf (rest x i.1 i.2) 1) • (cf i.1).toAddMonoidHom)
    (v b • (cf x).toAddMonoidHom.comp (.mulLeft a)) fun y => (cauchy 1 y a x).mono fun N h => by
      rw [one_mul, mul_comm] at h
      simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, AddMonoidHom.coe_mulLeft, h, Finset.sum_product, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [smul_eq_mul]; ring) s
  simp only [map_sum, map_smul, e, ← sum_getD (win G _ ×ˢ win G _) 1] at this
  exact this

variable [NeZero n] [NeZero n'] {ξ : Kˣ →* LaurentRing₃ R} {t : (Af K)ˣ → LaurentRing₃ R} {cl : (Af K)ˣ →* G} (hc : IsClassFn M cl) (le : S ⊆ M) {c₁ : Ker n n K (LaurentRing₃ R)} (z₁ : IsZeta X M ξ c₁ t)
include hc le z₁

theorem coeffs_letter : Coeffs (letter X S M t cl c₁) := by
  have z := zeta_taut hc z₁
  refine ⟨(MC.Th.isLinearMap_zop z le).mk', coeffOp_cf_eq_letter hc le z₁, fun J 𝔉 ℓ l h C x => ?_⟩
  obtain ⟨_, a, y, e⟩ := z.finite (Sh.ExactFreeChains.isOrd le z.lev C) x
  filter_upwards [eventually_all.2 fun i => h (a i)] with j k
  simp only [IsLinearMap.mk'_apply, MC.Th.ch_zop_eq_coeff z le]
  exact (e _).trans ((Finset.sum_congr rfl fun i _ => by rw [k]).trans (e _).symm)

theorem joins_letter {c} {c₂ : Ker n' n' K (LaurentRing₃ R)} (z : IsZeta X M ξ c t) (z₂ : IsZeta X M ξ c₂ t)
    (H : ∀ ω₁ ω₂ : (Af K)ˣ →* Rˣ, IsLocallyConstant ω₁ → IsLocallyConstant ω₂ → ∃ v : LaurentMonoidAlgebra R G, IsUnit v ∧ ∀ b, (whole (n := n + n') X S M t cl c).HasBd b
      (Prod.map id (algebraMap R _) '' centralCharacterGraph p ω₁) (Prod.map id (algebraMap R _) '' centralCharacterGraph p ω₂) 1 (fun _ => (algebraMap R _ (u b) * v) • whole X S M t cl c₁) fun _ => whole X S M t cl c₂) :
    Joins u (letter X S M t cl c₁) true (letter X S M t cl c₂) := fun ω₁ ω₂ l₁ l₂ x => by
  obtain ⟨_, ⟨v, rfl⟩, H⟩ := H ω₁ ω₂ l₁ l₂
  have k (b) := ser_coeff (J := Option (G × ℤ)) le (none, none) (zeta_taut hc z) (zeta_taut hc z₁) (zeta_taut hc z₂) (H b) (·.elim (cf x ∘ₗ .mulLeft R v⁻¹.1) cf) none
    (s := fun N => (win G N).map .some) (r := fun i j => u b * cf (rest x (i.getD 1) (j.getD 1)) 1) fun y y' => (cauchy 1 y y' x).mono fun N h => by
      simp only [Finset.sum_map, Embedding.some_apply, Option.elim, Option.getD_some, mul_assoc (u b), ← Finset.mul_sum, ← h, LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [mul_comm _ v.1, mul_assoc, Units.inv_mul_cancel_left, ← Algebra.smul_def, map_smul, one_mul, smul_eq_mul]
  simp only [BdSer, DualOperator.IsLinearBoundaryValue, DualOperator.Stops, DualOperator.psum, Finset.sum_map, Embedding.some_apply, Option.elim, Option.getD_some, coeffOp_cf_eq_letter hc le z₁, coeffOp_cf_eq_letter hc le z₂] at k ⊢
  exact ⟨_, k⟩

end ArtinAllFields.EF.Rat.CompressionRigidity.BoundaryValueLift
