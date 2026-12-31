import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Cocycles.OperatorMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Decomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.DerivationOperators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.ExtendedHomomorphisms

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Finset.HasAntidiagonal
open MvPowerSeries (coeff coeff_mul constantCoeff)
open Module (End)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.M (mkL)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ : Type} {V : Subgroup X.Q} {ch : V →* PS p σ} {d : X.Q → PS p σ} {T P : End ℂ_[p] X.F}
def isLocPolyBiderivation (T : End ℂ_[p] X.F) : Prop := ∀ (O : Subgroup X.Q) c f, IsOpen (O : Set X.Q) → IsKilledByIteratedDifferences O c f → IsKilledByIteratedDifferences O c (T f) ∧ (∀ h, IsKilledByIteratedDifferences O c h → T (f * h) = T f * h + f * T h) ∧
  (IsLocallyConstant f → T f = 0) ∧ ∀ x y, T f (x * y) = T (fun v => f (v * y)) x + T (fun v => f (x * v)) y
theorem exists_biderivation_eq_word_eval (an : LogarithmConvergenceBounds₂) (w : WordCombination X) : ∃ E, isLocPolyBiderivation E ∧ ∀ f ∈ locallyPolynomialFunctions X, ev w f = E f := by
  obtain ⟨E, e⟩ := (ev_ev an w).lin
  refine ⟨E, fun O c f o h => ?_, fun f ⟨_, _, o, h⟩ => e f (mem_evS_of_unipotent an o h)⟩
  have m := mem_evS_of_unipotent an o h
  refine ⟨e f m ▸ (ev_ev an w).pl O c f o h, fun g b => ?_, fun l => e f m ▸ ((k0_go_ev an w).2.2.1 f m).2.2.1 l, fun x y => ?_⟩
  · have n := mem_evS_of_unipotent an o b
    rw [← e f m, ← e g n, ← e _ (k0_ac_mul m n), (ev_ev an w).mul m n (k0_ac_mul m n)]
  obtain ⟨N, le, n, -, -, -, k⟩ := dc_of_an an p X O o
  obtain ⟨-, -, d, u, v, a, s⟩ := k c f (unipotent_mono h le le_rfl)
  have b := fun k => And.intro (mem_evS_of_unipotent an n (a k).1) (mem_evS_of_unipotent an n (a k).2)
  rw [← e f m, (ev_ev an w).co b m s, show (fun q => f (q * y)) = ∑ k, v k y • u k from funext fun q => by simp [s, mul_comm],
    show (fun q => f (x * q)) = ∑ k, u k x • v k from funext fun q => by simp [s]]
  simp [Finset.sum_add_distrib, mul_comm, e _ (b _).1, e _ (b _).2]
section
variable (t : isLocPolyBiderivation T)
include t
theorem map_mem_locallyPolynomialFunctions (f) : f ∈ locallyPolynomialFunctions X → T f ∈ locallyPolynomialFunctions X := fun ⟨O, c, o, h⟩ => ⟨O, c, o, (t O c f o h).1⟩
theorem leibniz_locallyPolynomialFunctions (f) : f ∈ locallyPolynomialFunctions X → ∀ h ∈ locallyPolynomialFunctions X, T (f * h) = T f * h + f * T h := fun ⟨O, c, a, b⟩ h ⟨N, e, k, g⟩ =>
  (t (O ⊓ N) (c + e) f (a.inter k) (unipotent_mono b inf_le_left (by omega))).2.1 h (unipotent_mono g inf_le_right (by omega))
theorem apply_eq_zero_of_isLocallyConstant {f} : f ∈ locallyPolynomialFunctions X → IsLocallyConstant f → T f = 0 := fun ⟨O, c, o, h⟩ => (t O c f o h).2.2.1
theorem apply_mul_locallyPolynomial_coderivation {f} : f ∈ locallyPolynomialFunctions X → ∀ x y, T f (x * y) = T (fun v => f (v * y)) x + T (fun v => f (x * v)) y := fun ⟨O, c, o, h⟩ => (t O c f o h).2.2.2
variable (o : IsOpen (V : Set X.Q))
include o
theorem locallyPolynomial_map_eq_zero_of_notMem {f} (m : f ∈ locallyPolynomialFunctions X) (s : ∀ x ∉ V, f x = 0) (x) (n : x ∉ V) : T f x = 0 := by
  rw [show f = f * subgroupIndicator V from funext_of_subgroup_and_compl (V := V) (fun v => by simp [subgroupIndicator_of_mem₂ v.2]) fun q n => by simp [s q n], leibniz_locallyPolynomialFunctions t f m _ (subgroupIndicator_locallyPolynomial o)]
  simp [subgroupIndicator_of_not_mem n, s x n]
variable (l : IsLocallyConstant (ch · 0)) (k : ∀ I, Continuous (ch · I))
include l k
theorem mkL_mem_seriesCocycles (z : ∀ f, IsZeroExtendedHom V f → T f = 0) (h : d ∈ seriesCocycles ch) : mkL T d ∈ seriesCocycles ch := by
  have a : mkL T (extendSeriesByZero₂ ch) = 0 := funext fun q => funext fun I => congrFun (extendCharacter_coeff_mem_induction o k T.ker (apply_eq_zero_of_isLocallyConstant t (extendCharacter_coeff_locallyPolynomial o l k 0) (isLocallyConstant_extend_of_isOpen o l)) (fun J f a b =>
    (leibniz_locallyPolynomialFunctions t _ (extendCharacter_coeff_locallyPolynomial o l k J) f ⟨V, 2, o, extendedHom_unipotent_two a⟩).trans (by rw [z f a, show T _ = 0 from b]; simp)) I) q
  have b (r : PS p σ) : mkL T (r • extendSeriesByZero₂ (1 : V → PS p σ)) = 0 := funext fun q => funext fun I => show T _ q = 0 by
    rw [smul_extendSeriesByZero_one_coeff, map_smul, apply_eq_zero_of_isLocallyConstant t (subgroupIndicator_locallyPolynomial o) (subgroupIndicator_locallyConstant o).1]; simp
  refine ⟨fun I => let ⟨_, _, _, e⟩ := map_mem_locallyPolynomialFunctions t _ (seriesCocycle_coeff_locallyPolynomial o l h I); e.1, fun x n => funext fun I => locallyPolynomial_map_eq_zero_of_notMem t o (seriesCocycle_coeff_locallyPolynomial o l h I) (fun q m => congrFun (h.2.1 q m) I) x n, fun x y => ?_⟩
  rw [show mkL T d (x * y) = mkL T (fun v => d (v * y)) x + mkL T (fun v => d (x * v)) y from funext fun I => apply_mul_locallyPolynomial_coderivation t (seriesCocycle_coeff_locallyPolynomial o l h I) x y, seriesCocycle_left_translate h, seriesCocycle_right_translate h, map_add, map_add, b]
  simp [a]
end
variable (V) in
def supportedPolyFunctions (O : Subgroup X.Q) (c : ℕ) : Submodule ℂ_[p] X.F := evP O c ⊓ ⨅ x ∉ V, (LinearMap.proj x).ker
theorem finiteDimensional_of_le_evP (an : LogarithmConvergenceBounds₂) {O : Subgroup X.Q} (o : IsOpen (O : Set X.Q)) {c} {S : Submodule ℂ_[p] X.F} (s : S ≤ evP O c) : FiniteDimensional ℂ_[p] S := by
  obtain ⟨d, ρ, φ, -, -, h, -⟩ := ((an p X).2 O c o).2.2
  exact Submodule.finiteDimensional_of_le (S₂ := (functionCombinationMap φ).range) fun f m => let ⟨x, e⟩ := h f (s m); ⟨x, e.symm⟩
abbrev intCastSet (p : ℕ) [Fact p.Prime] : Set ℂ_[p] := {z | ∃ m : ℤ, z = m}
theorem intCastSet_add_mem : ∀ a ∈ intCastSet p, ∀ b ∈ intCastSet p, a + b ∈ intCastSet p := fun _ ⟨m, a⟩ _ ⟨n, b⟩ => ⟨m + n, by simp [a, b]⟩
theorem intCastSet_add_compl_mem : ∀ a ∈ intCastSet p, ∀ b ∈ (intCastSet p)ᶜ, a + b ∈ (intCastSet p)ᶜ := fun _ ⟨m, a⟩ _ b ⟨n, c⟩ => b ⟨n - m, by simp [← a, ← c]⟩
def twoVariableOperatorSum (T : End ℂ_[p] X.F) : End ℂ_[p] (X.Q → X.F) where
  toFun g x y := T (g · y) x + T (g x) y
  map_add' a b := funext fun x => funext fun y => by rw [show ((a + b) · y) = (a · y) + (b · y) from rfl]; simp; ring
  map_smul' r a := funext fun x => funext fun y => by rw [show ((r • a) · y) = r • (a · y) from rfl]; simp; ring
def twistedProductBilin (m : X.Q → X.Q → X.Q) : X.F →ₗ[ℂ_[p]] X.F →ₗ[ℂ_[p]] X.Q → X.F := .mk₂ _ (fun u v x y => u x * v (m x y)) (fun _ _ _ => by ext; simp [add_mul]) (fun _ _ _ => by ext; simp [mul_assoc])
  (fun _ _ _ => by ext; simp [mul_add]) fun _ _ _ => by ext; simp [mul_left_comm]
section
variable (an : LogarithmConvergenceBounds₂) (t : isLocPolyBiderivation T) (r : ∀ f ∈ locallyPolynomialFunctions X, ∀ z, f ∈ T.maxGenEigenspace z → P f = if z ∈ intCastSet p then f else 0) (o : IsOpen (V : Set X.Q))
include an t r o
theorem integerWeight_projection_spec {f} (m : f ∈ locallyPolynomialFunctions X) (s : ∀ x ∉ V, f x = 0) : P f ∈ weightPartOfSubmodule T (locallyPolynomialFunctions X) (intCastSet p) ∧ f - P f ∈ weightPartOfSubmodule T (locallyPolynomialFunctions X) (intCastSet p)ᶜ ∧ (∀ x ∉ V, P f x = 0) ∧
    (f ∈ weightPartOfSubmodule T ⊤ (intCastSet p) → P f = f) := by
  obtain ⟨O, c, a, b⟩ := m
  have := finiteDimensional_of_le_evP an a (S := supportedPolyFunctions V O c) inf_le_left
  have e : supportedPolyFunctions V O c ≤ locallyPolynomialFunctions X := fun g m => ⟨O, c, a, m.1⟩
  obtain ⟨u, v⟩ := projection_mem_weightPart_and_compl (S := supportedPolyFunctions V O c) (fun g m => ⟨(t O c g a m.1).1, by simpa using locallyPolynomial_map_eq_zero_of_notMem t o (e m) (by simpa using m.2)⟩) (fun g m => r g (e m)) (f := f) ⟨b, by simpa using s⟩
  exact ⟨weightPartOfSubmodule_mono e u, weightPartOfSubmodule_mono e v, by simpa using (weightPartOfSubmodule_le u).2, fun w => (sub_eq_zero.1 (eq_zero_of_mem_weightPart_compl (sub_mem w (weightPartOfSubmodule_mono le_top u)) v)).symm⟩
variable (l : IsLocallyConstant (ch · 0)) (k : ∀ I, Continuous (ch · I)) (z : HasIntegerEigenvalues T {f | IsZeroExtendedHom V f})
include l k z
theorem mkL_idempotent_on_seriesCocycles : mkL P (extendSeriesByZero₂ ch - extendSeriesByZero₂ (1 : V → PS p σ)) = extendSeriesByZero₂ ch - extendSeriesByZero₂ (1 : V → PS p σ) ∧ ∀ d ∈ seriesCocycles ch, mkL P d ∈ seriesCocycles ch ∧ mkL P (mkL P d) = mkL P d := by
  have g {f} (m : f ∈ locallyPolynomialFunctions X) (c : IsLocallyConstant f) : f ∈ weightPartOfSubmodule T (locallyPolynomialFunctions X) (intCastSet p) :=
    mem_weightPartOfSubmodule_of_genEigenspace m ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp [apply_eq_zero_of_isLocallyConstant t m c]⟩) ⟨0, Int.cast_zero.symm⟩
  have u := g (subgroupIndicator_locallyPolynomial o) (subgroupIndicator_locallyConstant o).1
  have s (J) := integerWeight_projection_spec an t r o (extendCharacter_coeff_locallyPolynomial o l k J) fun _ n => dif_neg n
  have := finiteDimensional_of_le_evP an o (S := zeroExtendedHomsPadicComplex V) fun f => extendedHom_unipotent_two
  have a := extendCharacter_coeff_mem_induction o k (weightPartOfSubmodule T ⊤ (intCastSet p)) (weightPartOfSubmodule_mono le_top (g (extendCharacter_coeff_locallyPolynomial o l k 0) (isLocallyConstant_extend_of_isOpen o l))) fun J f a b =>
    bilinear_mem_weightPartOfSubmodule (.mul _ _) (map_mem_locallyPolynomialFunctions t) (leibniz_locallyPolynomialFunctions t) intCastSet_add_mem ((s J).2.2.2 b ▸ (s J).1) (weightPartOfSubmodule_mono (S := zeroExtendedHomsPadicComplex V) (S' := locallyPolynomialFunctions X) (fun f m => ⟨V, 2, o, extendedHom_unipotent_two m⟩) (le_weightPartOfSubmodule_of_eigenvalues (S := zeroExtendedHomsPadicComplex V) (fun f => extendedHom_compatibleOperator o
      ⟨apply_eq_zero_of_isLocallyConstant t (subgroupIndicator_locallyPolynomial o) (subgroupIndicator_locallyConstant o).1, fun c f h => ⟨(t V c f o h).1, locallyPolynomial_map_eq_zero_of_notMem t o ⟨V, c, o, h⟩, (t V c f o h).2.2.2⟩⟩) z a))
  have w (d) (h : d ∈ seriesCocycles ch) (I) := integerWeight_projection_spec an t r o (seriesCocycle_coeff_locallyPolynomial o l h I) fun q m => congrFun (h.2.1 q m) I
  refine ⟨funext fun q => funext fun I => congrFun ((w _ (coboundary_mem_seriesCocycles o k) I).2.2.2 (sub_mem (a I) ?_)) q, fun d h => ?_⟩
  · simpa only [← smul_extendSeriesByZero_one_coeff, one_smul] using Submodule.smul_mem _ ((1 : PS p σ) I) (weightPartOfSubmodule_mono le_top u)
  suffices e : mkL P d ∈ seriesCocycles ch from ⟨e, funext fun q => funext fun I => congrFun ((w _ e I).2.2.2 (weightPartOfSubmodule_mono le_top (w d h I).1)) q⟩
  refine ⟨fun I => let ⟨_, _, _, e⟩ := weightPartOfSubmodule_le (w d h I).1; e.1, fun x n => funext fun I => (w d h I).2.2.1 x n, fun x y => funext fun I => ?_⟩
  let Φ (e : X.Q → PS p σ) := twistedProductBilin (· * ·) (subgroupIndicator V) (e · I) - twistedProductBilin (fun _ y => y) (e · I) (subgroupIndicator V) - ∑ J ∈ antidiagonal I, twistedProductBilin (fun _ y => y) (extendSeriesByZero₂ ch · J.1) (e · J.2)
  have b1 : ∀ u ∈ locallyPolynomialFunctions X, ∀ v ∈ locallyPolynomialFunctions X, twoVariableOperatorSum T (twistedProductBilin (fun _ y => y) u v) = twistedProductBilin (fun _ y => y) (T u) v + twistedProductBilin (fun _ y => y) u (T v) := fun u _ v _ => funext fun x => funext fun y => by
    show T (fun x => u x * v y) x + T (u x • v) y = T u x * v y + u x * T v y
    rw [show (fun x => u x * v y) = v y • u from funext fun _ => mul_comm _ _]; simp [mul_comm]
  have b2 : ∀ u ∈ locallyPolynomialFunctions X, ∀ v ∈ locallyPolynomialFunctions X, twoVariableOperatorSum T (twistedProductBilin (· * ·) u v) = twistedProductBilin (· * ·) (T u) v + twistedProductBilin (· * ·) u (T v) := fun u a v b => funext fun x => funext fun y => by
    show T (u * fun x => v (x * y)) x + T (u x • fun y => v (x * y)) y = T u x * v (x * y) + u x * T v (x * y)
    rw [apply_mul_locallyPolynomial_coderivation t b, leibniz_locallyPolynomialFunctions t u a (fun x => v (x * y)) (let ⟨O, c, e, f⟩ := b; ⟨O, c, e, f.1.comp (continuous_mul_const y), fun l i j => by rw [B.iteratedDifference_mul_right₃, f.2 l i j]; rfl⟩)]
    simp; ring
  have f (A : Set ℂ_[p]) (i : ∀ a ∈ intCastSet p, ∀ b ∈ A, a + b ∈ A) (e : X.Q → PS p σ) (j : ∀ I, (e · I) ∈ weightPartOfSubmodule T (locallyPolynomialFunctions X) A) : Φ e ∈ weightPartOfSubmodule (twoVariableOperatorSum T) ⊤ A :=
    sub_mem (sub_mem (bilinear_mem_weightPartOfSubmodule _ (map_mem_locallyPolynomialFunctions t) b2 i u (j I)) (bilinear_mem_weightPartOfSubmodule _ (map_mem_locallyPolynomialFunctions t) b1 (fun a m b n => add_comm a b ▸ i b n a m) (j I) u))
      (sum_mem fun J _ => bilinear_mem_weightPartOfSubmodule _ (map_mem_locallyPolynomialFunctions t) b1 i ((s _).2.2.2 (a _) ▸ (s _).1) (j _))
  have v (e : X.Q → PS p σ) (x y) : Φ e x y = subgroupIndicator V x * coeff I (e (x * y)) - coeff I (e x) * subgroupIndicator V y - coeff I (extendSeriesByZero₂ ch x * e y) := by
    simp only [coeff_mul, Φ, Pi.sub_apply, Finset.sum_apply]; rfl
  have q : Φ (mkL P d - d) = Φ (mkL P d) := funext fun x => funext fun y => by
    have : Φ d x y = 0 := by
      rw [v]
      by_cases m : x ∈ V
      · lift x to V using m
        by_cases n : y ∈ V
        · lift y to V using n
          simp [extendSeriesByZero_coe, subgroupIndicator_of_mem₂, h.2.2]
        · simp [subgroupIndicator_of_not_mem n, h.2.1 y n, h.2.1 _ (_root_.mt (V.mul_mem_cancel_left x.2).1 n)]
      · simp [subgroupIndicator_of_not_mem m, h.2.1 x m, extendSeriesByZero_of_not_mem _ m]
    rw [← sub_zero (Φ (mkL P d) x y), ← this, v, v, v]
    simp only [Pi.sub_apply, mul_sub, map_sub]; ring
  have := congrFun (congrFun (eq_zero_of_mem_weightPart_compl (f _ intCastSet_add_mem (mkL P d) fun I => (w d h I).1) (q ▸ f _ intCastSet_add_compl_mem _ fun I => sub_mem_comm_iff.1 (w d h I).2.1)) x) y
  rw [v, subgroupIndicator_of_mem₂ x.2, subgroupIndicator_of_mem₂ y.2, extendSeriesByZero_coe, one_mul, mul_one, sub_sub] at this
  exact sub_eq_zero.1 this
end
variable [Fintype σ] {y : σ → V} {c : σ → V → PS p σ} (u : IsUniversalCharacterData y ch c)
include u
theorem exists_map_eq_smul_coboundary_on_span (k : ∀ d ∈ seriesCocycles ch, mkL P d ∈ seriesCocycles ch) (b : ColumnsAreCoboundaryMultiples y ch (mt y c P)) {l} (n : constantCoeff (ch (y l) - 1) ≠ 0) :
    ∀ f ∈ Submodule.span ℂ_[p] (Set.range fun k => ex V (c k · 0)), ∃ a : ℂ_[p], P f = a • ex V (ch · 0 - 1) := by
  suffices Submodule.span _ _ ≤ (ℂ_[p] ∙ ex V (ch · 0 - 1)).comap P from fun f m => (Submodule.mem_span_singleton.1 (this m)).imp fun _ => .symm
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => Submodule.mem_span_singleton.2 ⟨constantCoeff (mt y c P l i) / constantCoeff (ch (y l) - 1), ?_⟩)
  have h := k _ (extend_universal_mem_seriesCocycles u i)
  have e : (ch (y l) - 1) • mkL P (extendSeriesByZero₂ (c i)) = mt y c P l i • (extendSeriesByZero₂ ch - extendSeriesByZero₂ (1 : V → PS p σ)) := by
    rw [seriesCocycle_eq_sum_dual_cocycles u h, seriesCocycle_eq_sum_dual_cocycles u (coboundary_mem_seriesCocycles u.1 fun I => (u.2.2.2.1 I).1), Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [smul_smul, smul_smul, Pi.sub_apply, extendSeriesByZero_coe, extendSeriesByZero_coe, Pi.one_apply, ← b m l i, mul_comm]; rfl
  refine funext_of_subgroup_and_compl (V := V) (fun v => ?_) fun q m => (by simp [ex, m] : _ = (0 : ℂ_[p])).trans (congrFun (h.2.1 q m) 0).symm
  have := congrArg constantCoeff (congrFun e v)
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Pi.sub_apply, extendSeriesByZero_coe, Pi.one_apply, map_sub _ (ch v), map_one] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff n, ex, dif_pos v.2]
  exact this.symm.trans (mul_comm _ _)
theorem mt_mul_mt_apply (k : ∀ d ∈ seriesCocycles ch, mkL P d ∈ seriesCocycles ch) (l i) : (mt y c T * mt y c P) l i = mkL T (mkL P (extendSeriesByZero₂ (c i))) (y l) := (mkL_apply_eq_sum_mt_mul u (k _ (extend_universal_mem_seriesCocycles u i)) T l).symm
omit u in
theorem Bo_of_mul_eq_smul {A : Matrix σ σ (PS p σ)} (B C : Matrix σ σ (PS p σ)) {r : PS p σ} (b : ColumnsAreCoboundaryMultiples y ch A) (n : r ≠ 0) (e : A * B = r • C) : ColumnsAreCoboundaryMultiples y ch C := fun k l m => by
  have := NoZeroDivisors.to_isCancelMulZero (PS p σ)
  refine mul_left_cancel₀ n ?_
  rw [← mul_assoc, ← mul_assoc, show r * C k m = _ from (congrFun₂ e k m).symm, show r * C l m = _ from (congrFun₂ e l m).symm, mul_apply, mul_apply, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_right_comm, b k l j, mul_right_comm]
omit u in
theorem locallyPolynomialDerivation_of_AN_OP_CM_ZS : LogarithmConvergenceBounds₂ → FamilyOperatorExists → OperatorGroupLawCompatibility → IntegralWeightProjector → IZ := by
  intro an op cm zs p _ X Θ T0 σ _ V y ch c cen nt rg o0 u cs zi W hW
  obtain ⟨T, oT, hT, -⟩ := op p X 1 Θ nt
  obtain ⟨P, hP⟩ := zs p X Θ T cen nt rg oT
  have ag (f) : f ∈ locallyPolynomialFunctions X → T0 f = T f := fun ⟨O, n, o, h⟩ => by
    obtain ⟨d, ρ, φ, t, -, e, -⟩ := ((an p X).2 O n o).2.2
    obtain ⟨x, rfl⟩ := e f h
    rw [o0 _ ρ φ t, oT _ ρ φ t]
  have t : isLocPolyBiderivation T := fun O n f o h => ⟨(hT O n f f o h h).1, fun g b => (hT O n f g o h b).2.1, (hT O n f f o h h).2.2, (cm p X 1 Θ T O n f nt oT o h).2⟩
  have r : ∀ f ∈ locallyPolynomialFunctions X, ∀ z, f ∈ End.maxGenEigenspace T z → P f = if z ∈ intCastSet p then f else 0 := fun f ⟨O, n, o, h⟩ z m => by
    obtain ⟨k, e⟩ := (End.mem_maxGenEigenspace _ _ _).1 m
    convert (hP O n f o h).1 z k (by rw [End.pow_apply] at e; exact e)
    rfl
  have o := u.1
  have l := u.2.2.2.2.1
  have k := fun I => (u.2.2.2.1 I).1
  have wl : W ≤ locallyPolynomialFunctions X := hW ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun i => seriesCocycle_coeff_locallyPolynomial o l (extend_universal_mem_seriesCocycles u i) 0)
  by_cases n : ∀ i, constantCoeff (ch (y i) - 1) = 0
  · refine .inl fun f m => zi f ((show W ≤ zeroExtendedHomsPadicComplex V from hW ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ⟨(extend_universal_mem_seriesCocycles u i).1 0, fun _ n => dif_neg n, fun a s b s' => ?_⟩)) m)
    have := congrArg constantCoeff (congrFun (seriesCocycle_eq_sum_dual_cocycles u (coboundary_mem_seriesCocycles o k)) (⟨a, s⟩ : V))
    simp only [Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul, Pi.sub_apply, extendSeriesByZero_coe, Pi.one_apply, n, zero_mul, Finset.sum_const_zero] at this
    have e := congrArg constantCoeff ((extend_universal_mem_seriesCocycles u i).2.2 ⟨a, s⟩ ⟨b, s'⟩)
    rw [show extendSeriesByZero₂ ch a = _ from extendSeriesByZero_coe _ ⟨a, s⟩, show extendSeriesByZero₂ 1 a = 1 from extendSeriesByZero_coe _ ⟨a, s⟩, map_sub, map_one, sub_eq_zero] at this
    rwa [map_add, map_mul, this, one_mul] at e
  obtain ⟨i, n⟩ := not_forall.1 n
  obtain ⟨a, b⟩ := mkL_idempotent_on_seriesCocycles an t r o l k fun f m s z e => zi f m s z ((ag f ⟨V, 2, o, extendedHom_unipotent_two m⟩).trans e)
  obtain ⟨s, j, s0, e⟩ := cs (mt y c P) (fun i j _ => by
    have : ∀ i, (mt y c P *ᵥ fun l => ch (y l) - 1) i = ch (y i) - 1 := fun i => by simpa [a, extendSeriesByZero_coe, mulVec, dotProduct] using (mkL_apply_eq_sum_mt_mul u (coboundary_mem_seriesCocycles o k) P i).symm
    simp only [of_apply, this, mul_comm]) fun w z => by
      obtain ⟨E, g, h⟩ := exists_biderivation_eq_word_eval an w
      have q i I := seriesCocycle_coeff_locallyPolynomial o l (extend_universal_mem_seriesCocycles u i) I
      rw [show mt y c (ev w) = mt y c E from Matrix.ext fun i j => funext fun I => congrFun (h _ (q j I)) _, show mt y c P * mt y c E = mt y c E * mt y c P from Matrix.ext fun i j => by
        rw [mt_mul_mt_apply u (fun d => mkL_mem_seriesCocycles g o l k fun f m => (h f ⟨V, 2, o, extendedHom_unipotent_two m⟩).symm.trans (z f m)), mt_mul_mt_apply u fun d m => (b d m).1]
        refine funext fun I => congrFun (show P (E _) = E (P _) from ?_) _
        obtain ⟨O, n, v, x⟩ := q j I
        rw [← h _ (q j I), ← (hP O n _ v x).2]
        exact h _ (seriesCocycle_coeff_locallyPolynomial o l (b _ (extend_universal_mem_seriesCocycles u j)).1 I), sub_self]
      exact fun _ _ _ => by simp
  have zz : mt y c P * mt y c P = mt y c P := Matrix.ext fun i j => by rw [mt_mul_mt_apply u fun d m => (b d m).1, (b _ (extend_universal_mem_seriesCocycles u j)).2]; rfl
  by_cases j0 : j = 0
  · refine .inr fun f m z N v => ?_
    have it (N : ℕ) : ∀ f ∈ locallyPolynomialFunctions X, (fun h => T0 h - (z : ℂ_[p]) • h)^[N] f = ((T - (z : ℂ_[p]) • 1 : End _ _) ^ N) f := by
      induction N with
      | zero => exact fun _ _ => rfl
      | succ N i => exact fun f m => by rw [Function.iterate_succ_apply, ag f m, i _ (sub_mem (map_mem_locallyPolynomialFunctions t f m) ((locallyPolynomialFunctions X).smul_mem _ m))]; rfl
    rw [← (r f (wl m) z ((End.mem_maxGenEigenspace _ _ _).2 ⟨N, it N f (wl m) ▸ v⟩)).trans (if_pos ⟨z, rfl⟩)]
    exact exists_map_eq_smul_coboundary_on_span u (fun d m => (b d m).1) (Bo_of_mul_eq_smul 1 _ (r := s) e (fun w => s0 (by simpa using congrArg constantCoeff w)) (by simp [j0, Nat.cast_smul_eq_nsmul])) n f (hW ▸ m)
  refine .inl fun f m v z x => by_contra fun w => ?_
  rw [ag f (wl m)] at x
  have g : mt y c (1 - P : End _ _) = 1 - mt y c P := Matrix.ext fun i j => show extendSeriesByZero₂ (c j) (y i) - mt y c P i j = _ by simp [extendSeriesByZero_coe, (u.2.2.2.2.2 _).2, one_apply, eq_comm]
  obtain ⟨a, h⟩ := exists_map_eq_smul_coboundary_on_span u (P := 1 - P) (fun d m => (show d - mkL P d = mkL (1 - P : End _ _) d from funext fun _ => funext fun _ => rfl) ▸ sub_mem m (b d m).1) (Bo_of_mul_eq_smul (mt y c P - 1) _ e j0 (by
    rw [g, sub_mul, smul_mul_assoc, mul_sub (mt y c P), zz, scalar_apply, ← smul_eq_diagonal_mul]; simp [smul_sub])) n f (hW ▸ m)
  rw [LinearMap.sub_apply, (r f (wl m) z ((End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp [x]⟩)).trans (if_neg w), sub_zero, End.one_apply] at h
  rw [apply_eq_zero_of_isLocallyConstant t (wl m) (h ▸ (isLocallyConstant_extend_of_isOpen o (l.comp (· - 1))).comp (a • ·))] at x
  exact w ⟨0, by simpa [v] using x.symm⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
