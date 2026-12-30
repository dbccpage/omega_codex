import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.PeriodChart
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler.KuhnTriangulation
noncomputable section
namespace ArtinAllFields.Cx.BruhatCochains
open Kron (IsTest kuhn)
variable (p f : ℕ) [Fact p.Prime]

structure IsPeriod {F : Type} [NormedField F] (n : ℕ) (tr : List (F × Fˣ) → Set F → ℤ_[p]) (U : Subgroup Fˣ) (t : Fin f → Fˣ) : Prop where
  isOpen : IsOpen (U : Set Fˣ)
  norm : ∀ u ∈ U, ‖(u : F)‖ = 1
  mem : ∀ i, t i ∈ U
  unit : IsUnit (kuhn (tr · (Units.val '' (U : Set Fˣ))) fun T => (0, ∏ i ∈ T, t i))
  count : (QuotientGroup.mk '' {x : Fˣ | ‖(p : F)‖ < ‖(x : F)‖ ∧ ‖(x : F)‖ ≤ 1} : Set (Fˣ ⧸ U)).ncard ≤ n

namespace BruhatPeriod
variable {p f}

theorem pull_trace {Q Q' H H' : Type} [AddCommGroup Q] [AddCommGroup Q'] [TopologicalSpace Q] [TopologicalSpace Q'] [Group H] [Group H']
    [TopologicalSpace H] [TopologicalSpace H'] [DistribMulAction H Q] [DistribMulAction H' Q'] {χ : H' →* ℤ_[p]} {tr : List (Q' × H') → _}
    (h : IsAffTrace f χ tr) (e : Q ≃ₜ+ Q') (ρ : H →* H') (c : Continuous ρ) (k : ∀ a x, ρ a • e x = e (a • x)) :
    IsAffTrace f (χ.comp ρ) fun s U => tr (s.map (Prod.map e ρ)) (e '' U) := by
  have t {U} (h : IsTest .univ U) : IsTest .univ (e '' U) := h.image e.toHomeomorph (Set.mapsTo_univ _ _)
  refine ⟨⟨⟨funext fun _ => congrFun h.1.nil _, fun s _ U V a b d => ?_, fun s U _ a d => ?_, ?_⟩,
    fun s n => funext fun _ => congrFun (h.1.deg _ (by simpa using n)) _, fun s U _ a => ?_⟩, fun U a => ?_, ?_⟩
  · exact (congrArg _ (Set.image_union _ _ _)).trans (h.1.dist _ trivial _ _ (t a) (t b) (Set.disjoint_image_of_injective e.injective d))
  · exact h.1.supp _ _ trivial (t a) (by simp [Set.disjoint_univ.1 d])
  · rintro _ ⟨γ, rfl⟩ s U - a
    rw [← h.1.sym _ ⟨(e γ.1, ρ γ.2), rfl⟩ (s.map (Prod.map e ρ)) _ trivial (t a)]
    simp [Set.image_image, Function.comp_def, k]
  · simpa only [ArtinSoluble.Z.K.cob_map] using h.1.closed (s.map (Prod.map e ρ)) _ trivial (t a)
  · simp only [List.map_ofFn]
    exact (h.2 _ (t a)).comp (continuous_pi fun i => (e.continuous.prodMap c).comp (continuous_apply i))
  · obtain ⟨b, U, a, i, u⟩ := h.3
    refine ⟨fun j => e.symm (b j), e.symm '' U, a.image e.symm.toHomeomorph (Set.mapsTo_univ _ _), fun j => ?_, (Kron.kuhn_map _ _ (tr · _)).trans ?_⟩
    · simpa only [Set.image_image, map_add] using congrArg (e.symm '' ·) (i j)
    · simpa [Set.image_image] using u

variable {F : Type} [NormedField F] [IsUltrametricDist F] {π : Fˣ}

theorem add_le {x y : F} {r} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)

variable (lt : ‖π.1‖ < 1)
include lt

theorem norm_eq {x : F} (h : ‖x - 1‖ ≤ ‖π.1‖) : ‖x‖ = 1 := by
  simpa [h.trans lt.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by simpa using (h.trans_lt lt).ne)

theorem isUnit {x : F} (h : ‖x - 1‖ ≤ ‖π.1‖) : IsUnit x := .mk0 _ fun e => by simpa [e] using norm_eq lt h

def units : Subgroup Fˣ := .ofDiv {u | ‖u.1 - 1‖ ≤ ‖π.1‖} ⟨1, by simp⟩ fun x a y b => by
  rw [Set.mem_setOf, show (x * y⁻¹).1 - 1 = (x - 1 + -(y - 1)) / y by simp [field], norm_div, norm_eq lt b, div_one]
  exact add_le a (by rwa [norm_neg])

theorem count_le {ι : Type} {s : Set ι} (fin : s.Finite) {y : ι → F} {a : F} (h : ∀ x : F, ‖x‖ ≤ 1 → ∃ i ∈ s, ‖y i - x‖ ≤ ‖π.1 * a‖) :
    (QuotientGroup.mk '' {x : Fˣ | ‖a‖ < ‖(x : F)‖ ∧ ‖(x : F)‖ ≤ 1} : Set (Fˣ ⧸ units lt)).ncard ≤ s.ncard := by
  refine (Set.ncard_le_ncard ?_ (fin.image fun i => (QuotientGroup.mk (Function.invFun Units.val (y i)) : Fˣ ⧸ units lt))).trans (Set.ncard_image_le fin)
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨i, hi, k⟩ := h x m.2
  have n : ‖x.1⁻¹ * y i - 1‖ ≤ ‖π.1‖ := by
    rw [inv_mul_eq_div, div_sub_one x.ne_zero, norm_div, div_le_iff₀ x.norm_pos]; grw [k, norm_mul, m.1]
  refine ⟨i, hi, (QuotientGroup.eq.2 (show ‖_ - (1 : F)‖ ≤ _ from ?_)).symm⟩
  rwa [Units.val_mul, Function.invFun_eq (isUnit_of_mul_isUnit_right (isUnit lt n)), Units.val_inv_eq_inv_val]

theorem exists_unit {χ : Fˣ →* ℤ_[p]} {tr : List (F × Fˣ) → _} (h : IsAffTrace f χ tr) (c : IsCompact {x : F | ‖x‖ ≤ 1}) {b : Fin f → F} (hb : ∀ i, ‖b i‖ ≤ 1)
    (H : ∀ w : Finset (Fin f) → F × Fˣ, (∀ T, ‖(w T).1 - ∑ i ∈ T, b i‖ ≤ ‖π.1‖) → (∀ T, (w T).2 ∈ units lt) →
      PadicInt.toZMod (kuhn (tr · {x | ‖x‖ ≤ 1}) w) = 1) :
    IsOpen (units lt : Set Fˣ) ∧ ∃ t : Fin f → Fˣ, (∀ i, t i ∈ units lt) ∧ IsUnit (kuhn (tr · (Units.val '' (units lt : Set Fˣ))) fun T => (0, ∏ i ∈ T, t i)) := by
  have le (x : F) {y : F} (h : ‖y‖ ≤ 1) : ‖x * y‖ ≤ ‖x‖ := by grw [norm_mul, h, mul_one]
  have tO : IsTest .univ {x : F | ‖x‖ ≤ 1} := ⟨c, by simpa [Metric.closedBall] using IsUltrametricDist.isOpen_closedBall (0 : F) one_ne_zero, Set.subset_univ _⟩
  have im : (1 + π.1 * ·) '' {x : F | ‖x‖ ≤ 1} = Units.val '' (units lt : Set Fˣ) := by
    refine subset_antisymm (Set.image_subset_iff.2 fun x m => ?_) (Set.image_subset_iff.2 fun u m => ⟨(u - 1) / π, ?_, by simp [field]⟩)
    · have k : ‖1 + π * x - 1‖ ≤ ‖π.1‖ := by rw [add_sub_cancel_left]; exact le _ m
      exact ⟨(isUnit lt k).unit, k, rfl⟩
    · rwa [Set.mem_setOf, norm_div, div_le_one π.norm_pos]
  have tU : IsTest .univ (Units.val '' (units lt : Set Fˣ)) := im ▸ tO.image ((Homeomorph.smul π).trans (.addLeft 1)) (Set.mapsTo_univ _ _)
  have sym (x : F) (g : Fˣ) {U} (t : IsTest .univ U) (s : List (F × Fˣ)) : χ g * tr (s.map fun v => (x + g * v.1, g * v.2)) ((x + g.1 * ·) '' U) = tr s U :=
    h.1.sym _ ⟨(x, g), rfl⟩ s U trivial t
  have mv (x : F) (g : Fˣ) (w : Finset (Fin f) → F × Fˣ) : kuhn (tr · {x | ‖x‖ ≤ 1}) w =
      χ g * kuhn (tr · ((x + g.1 * ·) '' {x | ‖x‖ ≤ 1})) fun T => (x + g * (w T).1, g * (w T).2) := by
    rw [← funext (sym x g tO), Kron.kuhn_const_mul]; exact congrArg _ (Kron.kuhn_map _ _ (tr · _))
  have one {g} (m : g ∈ units lt) : PadicInt.toZMod (χ g) = 1 := by
    have e : (0 + g.1 * ·) '' {x : F | ‖x‖ ≤ 1} = {x | ‖x‖ ≤ 1} := by ext x; simp [← eq_inv_mul_iff_mul_eq₀ g.ne_zero, norm_eq lt m]
    rw [← H (fun T => (∑ i ∈ T, b i, 1)) (by simp) fun _ => one_mem _, mv 0 g, e, map_mul, H, mul_one]
    · intro T
      simp only [zero_add, ← sub_one_mul]
      exact (le _ (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => hb i)).trans m
    · simpa using m
  choose t m e using fun i => im.le ⟨b i, hb i, rfl⟩
  have mT (T : Finset (Fin f)) : ∏ i ∈ T, t i ∈ units lt := prod_mem fun i _ => m i
  have k := H (fun T => (((∏ i ∈ T, t i).1 - 1) / π, ∏ i ∈ T, t i)) (fun T => by
    induction T using Finset.induction with
    | empty => simp
    | insert i T n ih =>
      refine le_of_eq_of_le (congrArg _ ?_) (add_le ih ((le _ (hb i)).trans (mT T)))
      have := π.ne_zero
      simp only [Finset.prod_insert n, Finset.sum_insert n, Units.val_mul, e]; field) mT
  refine ⟨by simpa only [Units.val_injective.preimage_image] using tU.2.preimage Units.continuous_val, t, m, by_contra fun n => ?_⟩
  have z : (fun s => PadicInt.toZMod (tr s (Units.val '' (units lt : Set Fˣ)))) ∈ Kron.EulerLocalisation.Z (F × Fˣ) (ZMod p) (units lt).toAddSubgroup := by
    refine ⟨funext fun s => ?_, Additive.forall.2 fun g (m : g ∈ units lt) => funext fun s => ?_⟩
    · exact (ArtinSoluble.Z.K.map_cob PadicInt.toZMod.toAddMonoidHom (tr · _) s).symm.trans ((congrArg _ (h.1.closed s _ trivial tU)).trans (map_zero _))
    · rw [← sym 0 g tU s, map_mul, one m, one_mul]
      simp only [zero_add]
      rw [Set.image_comm (f := (g.1 * ·)) (g := Units.val) (g' := Units.val) (f' := (g * ·)) fun _ => rfl, show (g * ·) '' (units lt : Set Fˣ) = units lt from smul_coe_set m]; rfl
  have base := Kron.EulerLocalisation.ω_base (ts := .ofFn fun i => Additive.ofMul (t i)) ((1 : F), π) z (List.forall_mem_ofFn_iff.2 m) (0, 1)
  simp only [← Kron.EulerLocalisation.kuhn_eq, ← Kron.map_kuhn, ← ofMul_prod, ofMul_vadd, Prod.smul_mk, Prod.vadd_mk, Units.smul_def, smul_eq_mul, mul_one, mul_zero] at base
  simp only [mv 1 π, im, map_mul, mul_div_cancel₀ _ π.ne_zero, add_sub_cancel, mul_comm π] at k
  exact right_ne_zero_of_mul_eq_one k (base.trans (PadicInt.ker_toZMod.ge n))

omit lt in
theorem norm_le_iff [CharZero F] {e : F ≃ₜ+ (Fin f → ℚ_[p])} (h : ∀ x, ‖e x‖ ≤ 1 ↔ ‖x‖ ≤ 1) (r : ℕ) (x) : ‖e x‖ ≤ ‖(p : ℚ_[p]) ^ r‖ ↔ ‖x‖ ≤ ‖(p : F) ^ r‖ := by
  obtain ⟨x, rfl⟩ := (IsUnit.mk0 _ (NeZero.ne ((p : F) ^ r))).dvd (a := x)
  have := map_natCast_smul e F ℚ_[p] (p ^ r) x
  simp only [Nat.cast_pow, smul_eq_mul] at this
  rw [this, norm_smul, norm_mul, mul_le_iff_le_one_right, mul_le_iff_le_one_right, h] <;> exact norm_pos_iff.2 (NeZero.ne _)

omit lt in
variable (p f) in
theorem main : ∃ n : ℕ, ∀ {F : Type} [NormedField F] [IsUltrametricDist F] [CharZero F], IsCompact {x : F | ‖x‖ ≤ 1} → ‖(p : F)‖ < 1 →
    ∀ (e : F ≃ₜ+ (Fin f → ℚ_[p])) (ρ : Fˣ →* DeterminantNormKernel p f), (∀ x, ‖e x‖ ≤ 1 ↔ ‖x‖ ≤ 1) → Continuous ρ → (∀ a x, ρ a • e x = e (a * x)) →
    ∃ tr U t, IsAffTrace f ((orientationCharacter p f).comp ρ) tr ∧ IsPeriod p f n tr U t := by
  obtain ⟨tr, b, h, hb, r, H⟩ := exists_std p f
  obtain ⟨s, -, fin, cov⟩ := (isCompact_closedBall (0 : Fin f → ℚ_[p]) 1).finite_cover_balls (norm_pos_iff.2 (NeZero.ne ((p : ℚ_[p]) ^ (r + 1 + 1))))
  refine ⟨s.ncard, fun {F} _ _ _ c lt e ρ n cρ k => ?_⟩
  obtain ⟨π, hπ⟩ := IsUnit.mk0 _ (NeZero.ne ((p : F) ^ (r + 1)))
  replace lt : ‖π.1‖ < 1 := by rw [hπ, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) lt r.succ_ne_zero
  have h' := pull_trace h e ρ cρ k
  have im : e '' {x | ‖x‖ ≤ 1} = {x | ‖x‖ ≤ 1} := Set.ext ((EquivLike.surjective e).forall.2 (by simp [n]))
  obtain ⟨o, t, m, u⟩ := exists_unit lt h' c (b := fun i => e.symm (b i)) (by simpa [← n] using hb) fun w a m => by
    rw [im, Kron.kuhn_map w (Prod.map e ρ) (tr · {x | ‖x‖ ≤ 1})]
    refine H _ (fun T => ?_) fun T => (EquivLike.surjective e).forall.2 fun x l => ?_
    · simpa only [hπ, ← norm_le_iff n, map_sub, map_sum, e.apply_symm_apply, Prod.map_fst] using a T
    · rw [Prod.map_snd, k, ← map_sub, norm_le_iff n, ← hπ, ← sub_one_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((n x).1 l)).trans (m T)
  refine ⟨_, _, t, h', o, fun _ => norm_eq lt, m, u, count_le lt fin (y := e.symm) fun x l => ?_⟩
  obtain ⟨y, m, d⟩ := Set.mem_iUnion₂.1 (cov (mem_closedBall_zero_iff.2 ((n x).2 l)))
  exact ⟨y, m, by rw [hπ, ← pow_succ, ← norm_le_iff n, map_sub, e.apply_symm_apply]; exact (mem_ball_iff_norm'.1 d).le⟩
end BruhatPeriod

theorem exists_period : ∃ n : ℕ, ∀ {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K] {v : Pl K}, v ∈ wild p K → locDeg p v = f →
    ∃ (χ : (v.adicCompletion K)ˣ →* ℤ_[p]) (tr : _) (U : _) (t : _), (∀ x, χ (Units.map (ev v).toMonoidHom x) = eps p {v} ℤ_[p] x⁻¹) ∧
      IsAffTrace f χ tr ∧ IsPeriod p f n tr U t := (BruhatPeriod.main p f).imp fun n H K _ _ _ v w d => by
  have := charZero_of_injective_ringHom (algebraMap K (v.adicCompletion K)).injective
  have c : IsCompact {x : v.adicCompletion K | ‖x‖ ≤ 1} := by
    simp only [Valued.toNormedField.norm_le_one_iff]
    exact (isCompact_iff_compactSpace (s := (v.adicCompletionIntegers K : Set (v.adicCompletion K)))).2 inferInstance
  obtain ⟨e, h⟩ := BruhatPeriod.exists_coords w d
  obtain ⟨e, ρ, a, b, k, o⟩ := BruhatPeriod.exists_rep c BruhatPeriod.exists_idele e h
  obtain ⟨tr, U, t, h⟩ := H c (by simpa only [map_natCast] using (NumberField.FinitePlace.norm_lt_one_iff_mem (K := K) v p).2 w) e ρ a b k
  exact ⟨_, tr, U, t, fun x => o x (Units.map (ev v).toMonoidHom x) rfl, h⟩

end ArtinAllFields.Cx.BruhatCochains
