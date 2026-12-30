import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.WeightEigenfunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.InnerDerivations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.ProductDecomposition

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {V : Subgroup X.Q}
theorem dif_translate_eq_iteratedDifference (L : List V) : ∀ (F : X.F) (y : X.Q), SenOperatorTraceBound.dif L (fun z : V => F (z * y)) = IteratedDifference₂ (L.map Subtype.val).reverse F y := by
  induction L with
  | nil => intro F y; simp [SenOperatorTraceBound.dif, IteratedDifference₂]
  | cons v L i =>
    intro F y
    rw [List.map_cons, List.reverse_cons, iteratedDifference_concat_eq_sub, ← i, SenOperatorTraceBound.dif]
    simp [mul_assoc]
theorem iteratedDifference_eq_zero_of_notMem {F : X.F} (h : ∀ x ∉ V, F x = 0) (l : List X.Q) (m : ∀ x ∈ l, x ∈ V) : ∀ y ∉ V, IteratedDifference₂ l F y = 0 := by
  induction l with
  | nil => exact h
  | cons x l i =>
    intro y n
    have i := i fun z w => m z (by simp [w])
    simp only [IteratedDifference₂]
    rw [i y n, i _ fun a => n ((V.mul_mem_cancel_left (m x (by simp))).1 a), sub_zero]
theorem difference_translate_eq_iteratedDifference (L : List V) (F : X.F) (y : V) : SenOperatorTraceBound.dif L (fun z : V => F (z * y : V) - F z) = IteratedDifference₂ ((y : X.Q) :: (L.map Subtype.val).reverse) F 1 := by
  have := dif_translate_eq_iteratedDifference L ((fun z => F (z * y)) - F) 1
  rw [B.iteratedDifference_sub₅, B.iteratedDifference_mul_right₃] at this
  simpa [IteratedDifference₂] using this
theorem polynomial_succ_iff_dif_eq_zero {F : X.F} {j} (c : Continuous F) (h : ∀ x ∉ V, F x = 0) :
    IsKilledByAugmentationPower V (j + 1) F ↔ ∀ l : List V, l.length = j → ∀ y : V, SenOperatorTraceBound.dif l (fun z : V => F (z * y : V) - F z) = 0 := by
  simp only [difference_translate_eq_iteratedDifference]
  refine ⟨fun a l u y => congrFun (a.2 _ (by simp [u]) ?_) 1, fun a => ⟨c, ?_⟩⟩
  · simp +contextual
  · rintro (_ | ⟨x, l⟩) u m
    · simp at u
    funext y
    by_cases n : y ∈ V
    · have m' : ∀ z ∈ l.reverse, z ∈ V := fun z w => m z (by simp [List.mem_reverse.1 w])
      have b := a (l.reverse.attachWith _ m') (by simpa using u)
      rw [List.attachWith_map_subtype_val, List.reverse_reverse] at b
      have b1 := b ⟨y, n⟩
      have b2 := b ⟨x * y, V.mul_mem (m x (by simp)) n⟩
      simp only [IteratedDifference₂, mul_one] at b1 b2 ⊢
      show _ = (0 : ℂ_[p])
      linear_combination b2 - b1
    · exact iteratedDifference_eq_zero_of_notMem h _ m y n
theorem continuous_of_zero_off_open_subgroup (o : IsOpen (V : Set X.Q)) {F : X.F} (h : ∀ x ∉ V, F x = 0) (c : Continuous fun v : V => F v) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases n : q ∈ V
  · exact (continuousOn_iff_continuous_domRestrict.2 c).continuousAt (o.mem_nhds n)
  · exact continuousAt_const.congr (eventually_of_mem ((V.isClosed_of_isOpen o).isOpen_compl.mem_nhds n) fun x a => (h x a).symm)
theorem exists_extension_by_zero (f : V → ℂ_[p]) : ∃ F : X.F, (∀ x ∉ V, F x = 0) ∧ (fun v : V => F v) = f := by
  classical
  exact ⟨fun q => if h : q ∈ V then f ⟨q, h⟩ else 0, fun x a => dif_neg a, funext fun v => dif_pos v.2⟩
theorem eq_of_zero_off_of_restrict_eq {F G : X.F} (a : ∀ x ∉ V, F x = 0) (b : ∀ x ∉ V, G x = 0) (h : (fun v : V => F v) = fun v : V => G v) : F = G := by
  funext q
  by_cases n : q ∈ V
  exacts [congrFun h ⟨q, n⟩, (a q n).trans (b q n).symm]
theorem isLocallyConstant_and_polynomial_one_of_const (o : IsOpen (V : Set X.Q)) {F : X.F} (h : ∀ x ∉ V, F x = 0) {r} (c : ∀ x ∈ V, F x = r) : IsLocallyConstant F ∧ IsKilledByAugmentationPower V 1 F := by
  have l : IsLocallyConstant F := by
    refine (IsLocallyConstant.iff_eventually_eq F).2 fun q => ?_
    by_cases n : q ∈ V
    · exact eventually_of_mem (o.mem_nhds n) fun x a => (c x a).trans (c q n).symm
    · exact eventually_of_mem ((V.isClosed_of_isOpen o).isOpen_compl.mem_nhds n) fun x a => (h x a).trans (h q n).symm
  refine ⟨l, (polynomial_succ_iff_dif_eq_zero l.continuous h).2 fun l u y => ?_⟩
  obtain rfl := List.length_eq_zero_iff.1 u
  simp [SenOperatorTraceBound.dif, c]
theorem polynomial_two_of_isZeroExtendedHom₂ {F : X.F} (h : IsZeroExtendedHom V F) : IsKilledByAugmentationPower V 2 F := by
  refine (polynomial_succ_iff_dif_eq_zero h.1 h.2.1).2 fun l u y => ?_
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 u
  have : F 1 = 0 := by simpa using h.2.2 1 V.one_mem 1 V.one_mem
  simp [SenOperatorTraceBound.dif, h.2.2, this]
variable (V) in
def zeroExtendedJets {m : ℕ} (φ : Fin m → X.F) (c : ℕ) : Submodule ℂ_[p] X.F where
  carrier := {F | (∀ x ∉ V, F x = 0) ∧ IsKilledByAugmentationPower V c F ∧ ∀ y ∈ V, IsPolynomialInFunctions₂ V φ fun v => F (v * y) - F v}
  zero_mem' := ⟨fun _ _ => rfl, (evP V c).zero_mem, fun y _ => by simp only [IsPolynomialInFunctions₂, Pi.zero_apply, sub_zero]; exact Subalgebra.zero_mem _⟩
  add_mem' a b := ⟨fun x n => by simp [a.1 x n, b.1 x n], (evP V c).add_mem a.2.1 b.2.1, fun y m => by
    unfold IsPolynomialInFunctions₂
    convert Subalgebra.add_mem _ (a.2.2 y m) (b.2.2 y m) using 1
    funext v; simp; ring⟩
  smul_mem' r _ a := ⟨fun x n => by simp [a.1 x n], (evP V c).smul_mem r a.2.1, fun y m => by
    unfold IsPolynomialInFunctions₂
    convert Subalgebra.smul_mem _ (a.2.2 y m) r using 1
    funext v; simp; ring⟩
theorem mem_zeroExtendedJets_succ_iff (o : IsOpen (V : Set X.Q)) {m : ℕ} (φ : Fin m → X.F) (j : ℕ) {F : X.F} (h : ∀ x ∉ V, F x = 0) :
    F ∈ zeroExtendedJets V φ (j + 1) ↔ UniformWeights.IsLeafJetFunctional p (fun i (v : V) => φ i v) j fun v : V => F v :=
  ⟨fun a => ⟨a.2.1.1.comp continuous_subtype_val, fun y => a.2.2 y y.2, (polynomial_succ_iff_dif_eq_zero a.2.1.1 h).1 a.2.1⟩,
    fun a => ⟨h, (polynomial_succ_iff_dif_eq_zero (continuous_of_zero_off_open_subgroup o h a.1) h).2 a.2.2, fun y n => a.2.1 ⟨y, n⟩⟩⟩
section
variable (o : IsOpen (V : Set X.Q)) {T : X.F →ₗ[ℂ_[p]] X.F} {m : ℕ} {φ : Fin m → X.F}
  (d : ∀ c f h, IsKilledByAugmentationPower V c f → IsKilledByAugmentationPower V c h → IsKilledByAugmentationPower V c (T f) ∧ T (f * h) = T f * h + f * T h ∧ (IsLocallyConstant f → T f = 0))
  (e : ∀ i, IsZeroExtendedHom V (φ i) ∧ ∃ z : ℂ_[p], z ≠ 0 ∧ T (φ i) = z • φ i)
include o d e in
theorem isPolynomialInFunctions_operator_apply {F : X.F} (h : ∀ x ∉ V, F x = 0) (a : IsPolynomialInFunctions₂ V φ F) : IsPolynomialInFunctions₂ V φ (T F) := by
  suffices ∀ g ∈ UniformWeights.PolynomialFunctionAlgebra p fun i (v : V) => φ i v, ∃ G : X.F, (∀ x ∉ V, G x = 0) ∧ (fun v : V => G v) = g ∧ G ∈ kfS V ∧ IsPolynomialInFunctions₂ V φ (T G) by
    obtain ⟨G, u, v, -, w⟩ := this _ a
    exact eq_of_zero_off_of_restrict_eq u h v ▸ w
  intro g a
  induction a using Algebra.adjoin_induction with
  | mem x a =>
    obtain ⟨i, rfl⟩ := a
    obtain ⟨u, z, -, w⟩ := e i
    exact ⟨φ i, u.2.1, rfl, ⟨2, polynomial_two_of_isZeroExtendedHom₂ u⟩, w ▸ Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := fun i (v : V) => φ i v) i)) z⟩
  | algebraMap r =>
    obtain ⟨G, u, v⟩ := exists_extension_by_zero (V := V) (algebraMap _ _ r)
    have w := isLocallyConstant_and_polynomial_one_of_const o u (r := r) fun x n => congrFun v ⟨x, n⟩
    exact ⟨G, u, v, ⟨1, w.2⟩, (d 1 G G w.2 w.2).2.2 w.1 ▸ Subalgebra.zero_mem _⟩
  | add x y _ _ a b =>
    obtain ⟨G, u, rfl, v, w⟩ := a
    obtain ⟨G', u', rfl, v', w'⟩ := b
    exact ⟨G + G', fun x n => by simp [u x n, u' x n], rfl, add_mem v v', map_add T G G' ▸ Subalgebra.add_mem _ w w'⟩
  | mul x y s t a b =>
    obtain ⟨G, u, rfl, ⟨c, v⟩, w⟩ := a
    obtain ⟨G', u', rfl, ⟨c', v'⟩, w'⟩ := b
    exact ⟨G * G', fun x n => by simp [u x n], rfl, ⟨_, polynomial_mul_of_add_eq _ c c' _ _ rfl v v'⟩,
      (d (c + c') G G' (polynomialOnSubgroup_mono v le_rfl (by omega)) (polynomialOnSubgroup_mono v' le_rfl (by omega))).2.1 ▸ Subalgebra.add_mem _ (Subalgebra.mul_mem _ w t) (Subalgebra.mul_mem _ s w')⟩
include o d e in
theorem operator_apply_mem_zeroExtendedJets {c : ℕ} [FiniteDimensional ℂ_[p] (evP V (c + 1))]
    (k : ∀ f, IsKilledByAugmentationPower V (c + 1) f → ∀ x y, T f (x * y) = T (fun v => f (v * y)) x + T (fun v => f (x * v)) y) {F : X.F} (a : F ∈ zeroExtendedJets V φ (c + 1)) : T F ∈ zeroExtendedJets V φ (c + 1) := by
  obtain ⟨E, u, v⟩ := exists_extension_by_zero (V := V) (1 : V → ℂ_[p])
  have v : ∀ x ∈ V, E x = 1 := fun x n => congrFun v ⟨x, n⟩
  have w := isLocallyConstant_and_polynomial_one_of_const o u v
  have z : ∀ f, IsKilledByAugmentationPower V (c + 1) f → T (E * f) = E * T f := fun f h => by
    rw [(d _ E f (polynomialOnSubgroup_mono w.2 le_rfl (by omega)) h).2.1, (d 1 E E w.2 w.2).2.2 w.1, zero_mul, zero_add]
  refine ⟨fun x n => ?_, (d _ F F a.2.1 a.2.1).1, fun y n => ?_⟩
  · rw [← eq_of_zero_off_of_restrict_eq (F := E * F) (fun x n => by simp [u x n]) a.1 (funext fun x => by simp [v]), z F a.2.1, Pi.mul_apply, u x n, zero_mul]
  let L : V → evP V (c + 1) →ₗ[ℂ_[p]] ℂ_[p] := fun x => ((LinearMap.proj x.1 : X.F →ₗ[ℂ_[p]] ℂ_[p]) - (LinearMap.proj 1 : X.F →ₗ[ℂ_[p]] ℂ_[p])) ∘ₗ Submodule.subtype _
  have s : (LinearMap.proj y : X.F →ₗ[ℂ_[p]] ℂ_[p]) ∘ₗ T ∘ₗ Submodule.subtype _ ∈ Submodule.span ℂ_[p] (Set.range L) := by
    refine FiniteDimensional.mem_span_of_iInf_ker_le_ker fun f h => ?_
    have h : ∀ x ∈ V, (E * f.1) x = f.1 1 := fun x n => by simpa [L, v x n, sub_eq_zero] using (Submodule.mem_iInf _).1 h ⟨x, n⟩
    have t := isLocallyConstant_and_polynomial_one_of_const o (F := E * f.1) (fun x n => by simp [u x n]) h
    have := congrFun ((z _ f.2).symm.trans ((d 1 _ _ t.2 t.2).2.2 t.1)) y
    simpa [v y n] using this
  have b : ∀ x : V, (fun q => F (x * q)) ∈ evP V (c + 1) := fun x => by
    simpa using (evP V (c + 1)).add_mem (polynomialOnSubgroup_mono (kf_df a.2.1 x.2) le_rfl c.le_succ) a.2.1
  have t : ∀ μ ∈ Submodule.span ℂ_[p] (Set.range L), (fun x : V => μ ⟨_, b x⟩) ∈ UniformWeights.PolynomialFunctionAlgebra p fun i (v : V) => φ i v := fun μ h => by
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨x, rfl⟩ := h; simpa [L, IsPolynomialInFunctions₂] using a.2.2 x x.2
    | zero => exact Subalgebra.zero_mem _
    | add _ _ _ _ i j => exact Subalgebra.add_mem _ i j
    | smul r _ _ i => exact Subalgebra.smul_mem _ i r
  have g := isPolynomialInFunctions_operator_apply o d e (F := (fun v => F (v * y)) - F) (fun x q => by simp [a.1 x q, a.1 (x * y) fun a => q ((V.mul_mem_cancel_right n).1 a)]) (a.2.2 y n)
  unfold IsPolynomialInFunctions₂
  convert Subalgebra.add_mem _ g (t _ s) using 1
  funext x
  simp [k F a.2.1]
  ring
end
theorem iteratedDifference_section_action {H : Subgroup (padicInertiaSubgroup p)} (s : H →* X.E) (t : H) (F : X.F) (l : List X.Q) : IteratedDifference₂ l (sa s t F) = sa s t (IteratedDifference₂ (l.map (X.κ (s t)⁻¹)) F) := by
  induction l with
  | nil => rfl
  | cons x l i => funext y; simp only [IteratedDifference₂, i, List.map_cons]; simp only [sa, map_mul]; exact (_root_.smul_sub t.1.1 _ _).symm
theorem section_action_mem_zeroExtendedJets {H : Subgroup (padicInertiaSubgroup p)} (s : H →* X.E) (t : H) (k : ∀ q, X.κ (s t)⁻¹ q ∈ V ↔ q ∈ V) {m : ℕ} {φ : Fin m → X.F} (e : ∀ i, ∃ z : ℂ_[p], sa s t (φ i) = z • φ i) {c : ℕ}
    {F : X.F} (a : F ∈ zeroExtendedJets V φ c) : sa s t F ∈ zeroExtendedJets V φ c := by
  have b : ∀ g ∈ UniformWeights.PolynomialFunctionAlgebra p fun i (v : V) => φ i v, (fun v : V => t.1 • g ⟨X.κ (s t)⁻¹ v, (k v).2 v.2⟩) ∈ UniformWeights.PolynomialFunctionAlgebra p fun i (v : V) => φ i v := fun g h => by
    induction h using Algebra.adjoin_induction with
    | mem x a =>
      obtain ⟨i, rfl⟩ := a
      obtain ⟨z, w⟩ := e i
      have h : (fun v : V => φ i v) ∈ UniformWeights.PolynomialFunctionAlgebra p fun i (v : V) => φ i v := Algebra.subset_adjoin ⟨i, rfl⟩
      convert Subalgebra.smul_mem _ h z using 1
      exact funext fun v => congrFun w v
    | algebraMap r => exact Subalgebra.algebraMap_mem _ (t.1 • r)
    | add x y _ _ a b => convert Subalgebra.add_mem _ a b using 1; exact funext fun v => smul_add _ _ _
    | mul x y _ _ a b => convert Subalgebra.mul_mem _ a b using 1; exact funext fun v => smul_mul' _ _ _
  refine ⟨fun x n => ?_, ⟨?_, fun l u w => ?_⟩, fun y n => ?_⟩
  · exact (congrArg (t.1 • ·) (a.1 _ fun h => n ((k x).1 h))).trans (smul_zero _)
  · exact (galoisExtendCompletion_continuous t.1.1).comp (a.2.1.1.comp (X.con.2.2.comp (Continuous.prodMk_right (s t)⁻¹)))
  · rw [iteratedDifference_section_action, a.2.1.2 _ (by simpa using u) (by simpa using fun x h => (k x).2 (w x h))]
    exact funext fun _ => smul_zero _
  · unfold IsPolynomialInFunctions₂
    convert b _ (a.2.2 _ ((k y).2 n)) using 1
    funext v
    simp only [sa, map_mul]; exact (_root_.smul_sub t.1.1 _ _).symm
theorem finiteDimensional_polynomial_functions₂ (an : LogarithmConvergenceBounds) (o : IsOpen (V : Set X.Q)) (c : ℕ) : FiniteDimensional ℂ_[p] (evP V c) := by
  obtain ⟨d, -, φ, -, -, e, -⟩ := ((an p X).2 V c o).2.2
  have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range fun i => (fun q => φ i q • 1 : X.F))
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ_[p] (Set.range fun i => (fun q => φ i q • 1 : X.F))) fun f h => ?_
  obtain ⟨x, rfl⟩ := e f h
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨x, funext fun q => by simp [cb]⟩
theorem jj_of_an_of_op_of_sf_of_cm_of_zw_of_jn : LogarithmConvergenceBounds → InducedOperatorExists → StableFunctionSpaceDescent₂ → InducedOperatorGroupLaw → IntegralWeightsOnJets₂ → LeftMulVanishesOnNonzeroWeights → UniformWeightsOfMetabelian := by
  intro an op sf cm zw jn p _ X H s Θ pt ν T' np nt o' mb iw V o m ψ w _ hw j
  obtain ⟨T, oT, d, -⟩ := op p X 1 Θ pt.2.2.2.1
  have d := fun c f h => d V c f h o
  choose φ z r using fun i => exists_extension_by_zero (ψ i)
  obtain rfl : ψ = fun i (v : V) => φ i v := (funext r).symm
  obtain ⟨K, k⟩ := exists_openSubgroup_section_stabilizing s pt.2.1 V o
  have k' : ∀ U : OpenSubgroup H, U ≤ K → FreeProPHodgeTateWeights.actionPreservesSubgroup p (X.κ.comp s) (U.toSubgroup.map H.subtype) V := fun U l t ⟨x, a, b⟩ => k t (l (Subtype.ext b ▸ a))
  have ho : ∀ i, IsZeroExtendedHom V (φ i) := fun i => let ⟨_, _, _, a, _⟩ := (hw i).2; ⟨continuous_of_zero_off_open_subgroup o (z i) a.1, z i, fun x u y v => a.2 ⟨x, u⟩ ⟨y, v⟩⟩
  have ei : ∀ i, ∀ᶠ t in nhds 1, sa s t (φ i) = zC p (cH t) ^ (-w i) • φ i := fun i => by
    obtain ⟨H', a, -, b⟩ := (hw i).2
    let U : OpenSubgroup H := K ⊓ (⟨H', a⟩ : OpenSubgroup _).comap H.subtype continuous_subtype_val
    exact eventually_of_mem U.mem_nhds_one fun t u => (weight_eigenfunction_eq_character_zpow_smul s V _ (w i) _ (ho i) (k' U inf_le_left)).1
      ⟨b.1, fun σ ⟨x, a, e⟩ => b.2 σ (e ▸ a.2)⟩ t ⟨t, u, rfl⟩
  have e : ∀ i, IsZeroExtendedHom V (φ i) ∧ ∃ z : ℂ_[p], z ≠ 0 ∧ T (φ i) = z • φ i := fun i =>
    ⟨ho i, _, by simpa using (hw i).1, (sf p X H s Θ pt T V 2 oT o).1 _ _ (polynomial_two_of_isZeroExtendedHom₂ (ho i)) (ei i)⟩
  have := finiteDimensional_polynomial_functions₂ an o (j + 1)
  obtain ⟨U, u⟩ := (sf p X H s Θ pt T V (j + 1) oT o).2 ν T' (zeroExtendedJets V φ (j + 1)) np o'
    (fun f h => ⟨h.2.1, operator_apply_mem_zeroExtendedJets o d e (fun f h => (cm p X 1 Θ T V _ f pt.2.2.2.1 oT o h).2) h⟩)
    (by filter_upwards [eventually_all.2 ei, K.mem_nhds_one] with t a b f h using section_action_mem_zeroExtendedJets s t (map_inv s t ▸ k _ (K.inv_mem b)) (fun i => ⟨_, a i⟩) h)
    fun f h n z a => zw p X Θ T V _ f z pt.2.2.2.1 iw oT o h.2.1 h.1 n a
  refine ⟨(K ⊓ U).toSubgroup.map H.subtype, pt.1.isOpenMap_subtype_val _ (K ⊓ U).isOpen, Subgroup.map_subtype_le _, k' _ inf_le_left, fun f h => ?_⟩
  obtain ⟨F, a, rfl⟩ := exists_extension_by_zero f
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : V → X.Q)) (u ((mem_zeroExtendedJets_succ_iff o φ j a).2 h))
  rw [Submodule.map_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨G, ⟨b, n, c⟩, rfl⟩
  refine ⟨(mem_zeroExtendedJets_succ_iff o φ j b.1).1 b, -n, ?_⟩
  rintro t ⟨x, q, y⟩
  obtain rfl : x = t := Subtype.ext y
  obtain ⟨g, i, l⟩ := c x⁻¹ (U.inv_mem q.2)
  have := jn p X Θ ν T T' V m φ _ g pt.2.2.2.1 nt np oT o' mb o e i.2.1 i.1 i.2.2
  rw [← l] at this
  unfold IsPolynomialInFunctions₂ at this
  convert this using 1
  funext v
  have : zC p (cH x⁻¹) ^ n = FreeProPHodgeTateWeights.cyclotomicCharPow p x (-n) := by
    rw [FreeProPHodgeTateWeights.cyclotomicCharPow, rankOneBaseCp_iota_eq_zC, ← zC_units_zpow, _root_.zpow_neg, ← _root_.inv_zpow, ← map_inv]; rfl
  simp [sa, this]
end ProPGrothendieck.SurfaceGroupOuterActions.C
