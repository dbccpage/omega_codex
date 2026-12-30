import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Cocycles.GeneralizedEigenspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.ClassTwoFunction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.ExtendedJets

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Finset.HasAntidiagonal
open MvPowerSeries (coeff coeff_mul pderiv coeff_pderiv)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.M (mkL mk_cm mk_cl)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ : Type} {V : Subgroup X.Q} {ch : V →* PS p σ} {d : X.Q → PS p σ}
def extendSeriesByZero₂ (d : V → PS p σ) (q : X.Q) : PS p σ := fun I => ex V (d · I) q
theorem extendSeriesByZero_coe (d : V → PS p σ) (v : V) : extendSeriesByZero₂ d v = d v := funext fun _ => dif_pos v.2
theorem extendSeriesByZero_of_not_mem (d : V → PS p σ) {q} (n : q ∉ V) : extendSeriesByZero₂ d q = 0 := funext fun _ => dif_neg n
theorem continuous_extendSeriesByZero_coeff (o : IsOpen (V : Set X.Q)) {d : V → PS p σ} {I} (h : Continuous (d · I)) : Continuous (extendSeriesByZero₂ d · I) :=
  continuous_of_zero_off_open o (fun _ n => dif_neg n) (by simpa only [extendSeriesByZero_coe] using h)
theorem funext_of_subgroup_and_compl {A : Type} {f h : X.Q → A} (a : ∀ v : V, f v = h v) (b : ∀ q ∉ V, f q = h q) : f = h := funext fun q => if n : q ∈ V then a ⟨q, n⟩ else b q n
theorem smul_extendSeriesByZero_one_coeff (r : PS p σ) (I) : (fun q => (r • extendSeriesByZero₂ (1 : V → PS p σ)) q I) = r I • subgroupIndicator V :=
  funext_of_subgroup_and_compl (V := V) (fun v => by simp [extendSeriesByZero_coe, subgroupIndicator_of_mem₂ v.2]) fun q n => by simp [extendSeriesByZero_of_not_mem _ n, subgroupIndicator_of_not_mem n]; rfl
theorem coeff_smul_seriesFun_eq_sum_antidiagonal (r : PS p σ) (d : X.Q → PS p σ) (I) : (fun q => (r • d) q I) = ∑ J ∈ antidiagonal I, r J.1 • (d · J.2) := funext fun q => by
  rw [Finset.sum_apply]; exact coeff_mul I r (d q)
variable (ch) in
def seriesCocycles : Submodule (PS p σ) (X.Q → PS p σ) where
  carrier := {d | (∀ I, Continuous (d · I)) ∧ (∀ x ∉ V, d x = 0) ∧ ∀ x y : V, d (x * y) = d x + ch x * d y}
  zero_mem' := ⟨fun _ => continuous_const, fun _ _ => rfl, by simp⟩
  add_mem' a b := ⟨fun I => (a.1 I).add (b.1 I), fun x n => by simp [a.2.1 x n, b.2.1 x n], fun x y => by simp only [Pi.add_apply, a.2.2, b.2.2]; ring⟩
  smul_mem' r _ a := ⟨mk_cm (a := fun _ => r) (fun _ => continuous_const) a.1, fun x n => by simp [a.2.1 x n], fun x y => by simp only [Pi.smul_apply, smul_eq_mul, a.2.2]; ring⟩
theorem seriesCocycle_left_translate (h : d ∈ seriesCocycles ch) (x : V) : (fun q => d (x * q)) = d x • extendSeriesByZero₂ (1 : V → PS p σ) + ch x • d :=
  funext_of_subgroup_and_compl (V := V) (fun v => by simp [extendSeriesByZero_coe, h.2.2]) fun q n => by simp [extendSeriesByZero_of_not_mem _ n, h.2.1 q n, h.2.1 _ (_root_.mt (V.mul_mem_cancel_left x.2).1 n)]
theorem seriesCocycle_right_translate (h : d ∈ seriesCocycles ch) (x : V) : (fun q => d (q * x)) = d + d x • extendSeriesByZero₂ ch :=
  funext_of_subgroup_and_compl (V := V) (fun v => by simp [extendSeriesByZero_coe, h.2.2, mul_comm]) fun q n => by simp [extendSeriesByZero_of_not_mem _ n, h.2.1 q n, h.2.1 _ (_root_.mt (V.mul_mem_cancel_right x.2).1 n)]
theorem extendSeriesByZero_mem_seriesCocycles (o : IsOpen (V : Set X.Q)) {d : V → PS p σ} (h : ∀ I, Continuous (d · I)) (e : ∀ v w, d (v * w) = d v + ch v * d w) : extendSeriesByZero₂ d ∈ seriesCocycles ch :=
  ⟨fun I => continuous_extendSeriesByZero_coeff o (h I), fun _ => extendSeriesByZero_of_not_mem d, fun x y => by rw [← Subgroup.coe_mul]; simp only [extendSeriesByZero_coe, e]⟩
theorem coboundary_mem_seriesCocycles (o : IsOpen (V : Set X.Q)) (h : ∀ I, Continuous (ch · I)) : extendSeriesByZero₂ ch - extendSeriesByZero₂ (1 : V → PS p σ) ∈ seriesCocycles ch := by
  convert extendSeriesByZero_mem_seriesCocycles (ch := ch) (d := fun v => ch v - 1) o (fun I => (h I).sub continuous_const) fun v w => by rw [map_mul]; ring
  exact funext_of_subgroup_and_compl (V := V) (fun v => by simp [extendSeriesByZero_coe]) fun q n => by simp [extendSeriesByZero_of_not_mem _ n]
variable (X) in
def locallyPolynomialFunctions : Submodule ℂ_[p] X.F where
  carrier := {f | ∃ (O : Subgroup X.Q) (c : ℕ), IsOpen (O : Set X.Q) ∧ IsKilledByIteratedDifferences O c f}
  zero_mem' := ⟨⊤, 0, isOpen_univ, (evP ⊤ 0).zero_mem⟩
  add_mem' := fun ⟨O, c, a, b⟩ ⟨N, e, f, g⟩ => ⟨O ⊓ N, c + e, a.inter f, (evP _ _).add_mem (unipotent_mono b inf_le_left (by omega)) (unipotent_mono g inf_le_right (by omega))⟩
  smul_mem' r _ := fun ⟨O, c, a, b⟩ => ⟨O, c, a, (evP _ _).smul_mem r b⟩
theorem seriesCocycle_coeff_locallyPolynomial (o : IsOpen (V : Set X.Q)) (l : IsLocallyConstant (ch · 0)) (h : d ∈ seriesCocycles ch) (I) : (d · I) ∈ locallyPolynomialFunctions X := by
  let N := ((MvPowerSeries.constantCoeff : PS p σ →+* ℂ_[p]).toMonoidHom.comp ch).ker
  have k (n : ℕ) : ∀ I : σ →₀ ℕ, I.degree < n → IsKilledByIteratedDifferences (N.map V.subtype) (n + 1) (d · I) := by
    induction n with
    | zero => simp
    | succ n i =>
      refine fun I g => unipotent_succ_of_differences (h.1 I) ?_
      rintro _ ⟨x, m, rfl⟩
      have e : (fun y => d (V.subtype x * y) I) - (d · I) = (fun q => (d x • extendSeriesByZero₂ (1 : V → PS p σ)) q I) + fun q => ((ch x - 1) • d) q I := funext fun q => by
        have := congrFun (seriesCocycle_left_translate h x) q
        exact congrFun (show d (x * q) - d q = (d x • extendSeriesByZero₂ (1 : V → PS p σ) + (ch x - 1) • d) q by rw [this]; simp; ring) I
      rw [e, smul_extendSeriesByZero_one_coeff, coeff_smul_seriesFun_eq_sum_antidiagonal]
      refine (evP _ _).add_mem ((evP _ _).smul_mem _ (unipotent_mono (subgroupIndicator_locallyConstant o).2 (Subgroup.map_subtype_le _) (by omega))) ((evP _ _).sum_mem fun J u => ?_)
      by_cases z : J.1 = 0
      · rw [z, show (ch x - 1) 0 = 0 from (map_sub MvPowerSeries.constantCoeff _ _).trans (sub_eq_zero.2 (m.trans (map_one _).symm)), zero_smul]; exact zero_mem _
      · have := congrArg Finsupp.degree (mem_antidiagonal.1 u)
        rw [map_add] at this
        have := _root_.mt (Finsupp.degree_eq_zero_iff _).1 z
        exact (evP _ _).smul_mem _ (i _ (by omega))
  exact ⟨_, _, o.isOpenMap_subtype_val _ (l.isOpen_fiber 1), k _ I (Nat.lt_succ_self _)⟩
theorem subgroupIndicator_locallyPolynomial (o : IsOpen (V : Set X.Q)) : subgroupIndicator V ∈ locallyPolynomialFunctions X := ⟨V, 1, o, (subgroupIndicator_locallyConstant o).2⟩
theorem extendCharacter_coeff_locallyPolynomial (o : IsOpen (V : Set X.Q)) (l : IsLocallyConstant (ch · 0)) (h : ∀ I, Continuous (ch · I)) (I) : (extendSeriesByZero₂ ch · I) ∈ locallyPolynomialFunctions X := by
  have := add_mem (seriesCocycle_coeff_locallyPolynomial o l (coboundary_mem_seriesCocycles o h) I) (smul_extendSeriesByZero_one_coeff (V := V) 1 I ▸ (locallyPolynomialFunctions X).smul_mem _ (subgroupIndicator_locallyPolynomial o))
  convert this using 1
  exact funext fun q => congrFun (show extendSeriesByZero₂ ch q = (extendSeriesByZero₂ ch - extendSeriesByZero₂ (1 : V → PS p σ) + (1 : PS p σ) • extendSeriesByZero₂ (1 : V → PS p σ)) q by simp) I
theorem isLocallyConstant_extend_of_isOpen (o : IsOpen (V : Set X.Q)) {f : V → ℂ_[p]} (l : IsLocallyConstant f) : IsLocallyConstant (ex V f) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
  by_cases m : x ∈ V
  · refine ⟨_, o.isOpenMap_subtype_val _ (l.isOpen_fiber (f ⟨x, m⟩)), ⟨⟨x, m⟩, rfl, rfl⟩, ?_⟩
    rintro _ ⟨y, n, rfl⟩
    simpa [ex, m] using n
  · exact ⟨(V : Set X.Q)ᶜ, (V.isClosed_of_isOpen o).isOpen_compl, m, fun y n => by simp [ex, m, show y ∉ V from n]⟩
theorem extendCharacter_coeff_mem_induction (o : IsOpen (V : Set X.Q)) (h : ∀ I, Continuous (ch · I)) (A : Submodule ℂ_[p] X.F) (a : (extendSeriesByZero₂ ch · 0) ∈ A)
    (b : ∀ J f, IsZeroExtendedHom V f → (extendSeriesByZero₂ ch · J) ∈ A → (extendSeriesByZero₂ ch · J) * f ∈ A) (I) : (extendSeriesByZero₂ ch · I) ∈ A := by
  induction I using WellFoundedLT.induction with | ind I j =>
  by_cases z : I = 0
  · exact z ▸ a
  obtain ⟨i, z⟩ := Finsupp.ne_iff.1 z
  obtain ⟨K, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 z))
  have u (v : V) : ch v * ch v⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  let H (v : V) := pderiv (R := ℂ_[p]) i (ch v) * ch v⁻¹
  have e : (extendSeriesByZero₂ ch · (.single i 1 + K)) = ((K i : ℂ_[p]) + 1)⁻¹ • ∑ J ∈ antidiagonal K, (extendSeriesByZero₂ ch · J.1) * (extendSeriesByZero₂ H · J.2) := funext_of_subgroup_and_compl (V := V) (fun v => by
    have := coeff_mul K (ch v) (H v)
    rw [mul_left_comm, u, mul_one, coeff_pderiv, add_comm K] at this
    simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, extendSeriesByZero_coe, smul_eq_mul]
    exact (eq_inv_mul_iff_mul_eq₀ (Nat.cast_add_one_ne_zero _)).2 ((mul_comm _ _).trans this)) fun q n => by simp [extendSeriesByZero₂, ex, n]
  refine e ▸ A.smul_mem _ (A.sum_mem fun J m => b _ _ ⟨continuous_extendSeriesByZero_coeff o (mk_cm (fun I => (h _).mul continuous_const) (fun I => (h I).comp continuous_inv) _), fun _ n => dif_neg n, fun x s y t => ?_⟩ (j _ ?_))
  · lift x to V using s
    lift y to V using t
    simp only [← Subgroup.coe_mul, extendSeriesByZero_coe]
    refine congrFun (show H (x * y) = H x + H y from ?_) _
    simp only [H, _root_.mul_inv_rev, map_mul, Derivation.leibniz, smul_eq_mul]
    linear_combination pderiv (R := ℂ_[p]) i (ch y) * ch y⁻¹ * u x + pderiv (R := ℂ_[p]) i (ch x) * ch x⁻¹ * u y
  · exact (le_self_add.trans_eq (mem_antidiagonal.1 m)).trans_lt (lt_add_of_pos_left _ (pos_of_ne_zero (by simp)))
variable [Fintype σ] {y : σ → V} {c : σ → V → PS p σ}
omit [Fintype σ] in
theorem extend_universal_mem_seriesCocycles (u : IsUniversalCharacterData y ch c) (k) : extendSeriesByZero₂ (c k) ∈ seriesCocycles ch := extendSeriesByZero_mem_seriesCocycles u.1 (fun I => (u.2.2.2.1 I).2 k) (u.2.2.2.2.2 k).1
theorem seriesCocycle_eq_sum_dual_cocycles (u : IsUniversalCharacterData y ch c) (h : d ∈ seriesCocycles ch) : d = ∑ k, d (y k) • extendSeriesByZero₂ (c k) := by
  obtain ⟨a, b, e⟩ := sub_mem h (sum_mem fun k (_ : k ∈ Finset.univ) => (seriesCocycles ch).smul_mem (d (y k)) (extend_universal_mem_seriesCocycles u k))
  generalize s : d - _ = g at a b e
  have := OpenImageReduction.compactSpace_open_subgroup u.1
  refine sub_eq_zero.1 (s.trans (funext_of_subgroup_and_compl (V := V) (mem_closed_submonoid_of_generators₂ (isFreeProPOn_open_subgroup X V u.1).1 u.2.1 ⟨⟨{v | g v = 0}, fun {x y} s t => (e x y).trans (by rw [s, t]; simp)⟩, by simpa using e 1 1⟩
    (mk_cl (fun I => (a I).comp continuous_subtype_val) fun _ => continuous_const) fun i => ?_) b))
  show g _ = 0
  simp [← s, extendSeriesByZero_coe, (u.2.2.2.2.2 _).2]
theorem mkL_apply_eq_sum_mt_mul (u : IsUniversalCharacterData y ch c) (h : d ∈ seriesCocycles ch) (T : X.F →ₗ[ℂ_[p]] X.F) (l) : mkL T d (y l) = ∑ k, mt y c T l k * d (y k) := by
  conv_lhs => rw [seriesCocycle_eq_sum_dual_cocycles u h, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; exact mul_comm _ _
end ProPGrothendieck.SurfaceGroupOuterActions.K
