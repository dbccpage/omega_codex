import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.RegularPart.LogarithmicDerivativePoles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.GaussNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {s : X.Au}
theorem fx_le_fx_insert_of_mem {M : IntermediateField (Qb p) X.Ω} (h : t ∈ M) : X.PointwiseFixingSubgroup M ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) :=
  Fx_le_Fx_of_subset (Set.insert_subset h (by rintro _ ⟨a, rfl⟩; exact M.algebraMap_mem a))
theorem sub_const_ne_zero_of_transcendental (ht : Transcendental (Qb p) t) (a : Qb p) : t - X.c a ≠ 0 := fun e => ht (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
theorem exists_un_isUniformizerOn (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (ht : Transcendental (Qb p) t) {M : IntermediateField (Qb p) X.Ω} (h : t ∈ M) (o : AutomorphismCondition X (· ∈ X.PointwiseFixingSubgroup M)) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) :
    ∃ u, IsUniformiserIn X M V u ∧ isUniformizerOn M V u := by
  obtain ⟨T, fT, hT⟩ := o
  obtain ⟨T', f', e, -⟩ := exists_finite_eq_Fx_union ev hp ht (A := insert t X.ConstantField₃) (.inl rfl) fT (U := X.PointwiseFixingSubgroup M)
    (fun s m => hT s (Fx_le_Fx_of_subset (by rintro x (a | a); exacts [.inr a, .inl (.inr a)]) m)) (fx_le_fx_insert_of_mem h)
  obtain rfl : M = adjoin (Qb p) (insert t T') := by
    ext f
    rw [mem_adjoin_Qb_iff_mem_adjoin_union_Cs, ← forall_Fx_apply_eq_iff_mem_adjoin ev hp ht (.inl (.inl rfl)), Set.insert_union, Set.union_comm, ← Set.insert_union, ← e]
    exact (forall_Fx_apply_eq_iff_mem_field ev hp ht (F := M.restrictScalars ℚ_[p]) h f).symm
  obtain ⟨w, a, b, c⟩ : ∃ w : X.Ω, w ≠ 0 ∧ V.valuation w < 1 ∧ w ∈ adjoin (Qb p) (insert t T') := by
    by_cases m : t ∈ V
    · exact ⟨_, sub_const_ne_zero_of_transcendental ht _, valuation_sub_placeValue_lt_one v m, sub_mem h (IntermediateField.algebraMap_mem _ _)⟩
    · exact ⟨t⁻¹, by simpa using sub_const_ne_zero_of_transcendental ht 0, Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.2 (.inr (by simpa)), inv_mem h⟩
  obtain ⟨u, k⟩ := exists_isUniformizerOn_adjoin_of_finite (isRationalPlace_of_place v) a b (f'.insert t) c
  exact ⟨u, ⟨k.1, k.2.2⟩, k⟩
theorem ev_smul_apply (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (V : X.ValuationRings) (f : X.Ω) : X.ev (s • V) (s f) = X.ev V f := by
  unfold ClosedCurveField.ev; congr 1; ext a
  rw [← (mem_Fx_insert_Cs_iff.1 hs).2 a, ← map_sub, valuation_smul_apply_lt_one_iff, (mem_Fx_insert_Cs_iff.1 hs).2 a]
theorem ev_smul_parameter (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (V : X.ValuationRings) : X.ev (s • V) t = X.ev V t := by simpa [(mem_Fx_insert_Cs_iff.1 hs).1] using ev_smul_apply hs V t
theorem smul_mem_pp_iff₂ (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) {V : X.ValuationRings} {Z : Set (Qb p)} : s • V ∈ X.PP t Z ↔ V ∈ X.PP t Z :=
  ⟨fun h => by simpa using smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem hs) h, smul_mem_PP_of_mem_Fx_insert_Cs hs⟩
theorem mem_sp_inv_smul_iff (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) {V W : X.ValuationRings} {ρ : Qb p} {b : X.Ω} : W ∈ SheetPlacesOverDisc X t (s⁻¹ • V) ρ (s⁻¹ b) ↔ s • W ∈ SheetPlacesOverDisc X t V ρ b := by
  have := ev_smul_apply hs W (s⁻¹ b)
  simp only [SheetPlacesOverDisc, Set.mem_sep_iff, ev_smul_parameter (inv_mem hs), smul_mem_pp_iff₂ hs, ← this]
  simp
theorem sh_inv_smul_of_normalizes (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) {J : Set X.Au} (n : ∀ g, s * g * s⁻¹ ∈ J ↔ g ∈ J) {V : X.ValuationRings} {ρ : Qb p} {b : X.Ω} (h : IsSheetOverDisc X t B J V ρ b) : IsSheetOverDisc X t B J (s⁻¹ • V) ρ (s⁻¹ b) := by
  obtain ⟨a, c, d, e, f⟩ := h
  refine ⟨a, (mem_sp_inv_smul_iff hs).2 (by simpa), fun g m => ?_, fun z m => ?_, fun g m W k l => (n g).1 (f _ (mul_mem (mul_mem hs m) (inv_mem hs)) _ ((mem_sp_inv_smul_iff hs).1 k) ?_)⟩
  · simpa using congrArg (s⁻¹ ·) (d _ ((n g).2 m))
  · rw [ev_smul_parameter (inv_mem hs)] at m
    obtain ⟨e1, ⟨W, e2, e3⟩, e4⟩ := e z m
    refine ⟨e1, ⟨s⁻¹ • W, (mem_sp_inv_smul_iff hs).2 (by simpa), by rwa [ev_smul_parameter (inv_mem hs)]⟩, fun W k => ?_⟩
    have := e4 _ (smul_mem_PP_of_mem_Fx_insert_Cs hs k)
    rw [← ev_smul_apply hs W, ← mem_smul_valuationSubring_iff_inv_apply_mem]
    simpa using this
  · simpa [mul_smul] using (mem_sp_inv_smul_iff hs).1 l
theorem mem_pp_compl_of_sh {J : Set X.Au} {V : X.ValuationRings} {ρ : Qb p} {b : X.Ω} (h : IsSheetOverDisc X t B J V ρ b) : V ∈ X.PP t Bᶜ := ⟨h.2.1.1.1, h.2.1.1.2.1, (h.2.2.2.1 _ h.2.1.1.2.2).1⟩
theorem pl_of_pm_component {V : X.ValuationRings} {w w' : X.Ω} (h : IsParameterWithDlog t B V w w') : IsPlaceTrivialOnConstants ℚ_[p] V := h.elim (·.1.1) (·.1)
theorem corner_eq_zC_mul_residue (ev : PlaceValuesAndConjugacy) (hv : CornerIsLogarithmicForm) (hp : p ≠ 2) {J : Subgroup X.Au} {l : X.Au → ℂ_[p]} {G : X.Ω} (R : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1]) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) (hB : B.Nonempty)
    (lg : ChartFunctionCondition t B J G) (fo : ∀ V ∈ X.PP t Bᶜ, cr X t 1 l V = X.ev V G) {V : X.ValuationRings} {r : ℕ → X.Ω} {w' : X.Ω} (pm : IsParameterWithDlog t B V (r 0) w') (hr : ∀ m, r (m + 1) ^ p = r m)
    (hs : s ∈ J) {x : ℤ_[p]} (e : s • V = V) (km : X.Km r s x) : l s = zC p x * X.ev V (w' * G) := by
  obtain ⟨n, a, H, h1, h2, h3⟩ := hv p X hp t B J l R hJ hB
  rw [h3 V r w' pm hr s hs x e km]
  congr 1
  have K : ∀ (φ : Module.Dual (Qb p) ℂ_[p]) (V : X.ValuationRings) (w : X.Ω), IsPlaceTrivialOnConstants ℚ_[p] V → (∀ i, w * H i ∈ V) → w * G ∈ V →
      φ (∑ i, a i * X.ev V (w * H i) - X.ev V (w * G)) = X.ev V (w * (∑ i, X.c (φ (a i)) * H i - X.c (φ 1) * G)) := fun φ V w v k m => by
    have f : ∀ (a : ℂ_[p]) (b : Qb p), φ (a * b) = φ a * b := fun a b => by rw [mul_comm, coe_Qb_eq_algebraMap, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    simp only [mul_sub, Finset.mul_sum, mul_left_comm w]
    rw [place_ev_sub v (sum_mem fun i _ => mul_mem (c_mem_valuationSubring v _) (k i)) (mul_mem (c_mem_valuationSubring v _) m), place_ev_sum v _ _ fun i _ => mul_mem (c_mem_valuationSubring v _) (k i), place_ev_c_mul v _ m, ← f, one_mul, map_sub, map_sum]
    simp only [f, place_ev_c_mul v _ (k _)]
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun φ => ?_)
  rw [K φ V w' (pl_of_pm_component pm) (fun i => (h1 i).2.2 _ _ _ pm) (lg.2.2 _ _ _ pm)]
  by_cases z : ∑ i, X.c (φ (a i)) * H i - X.c (φ 1) * G = 0
  · rw [z, mul_zero, place_ev_zero (pl_of_pm_component pm)]
  obtain ⟨y, y1, y2⟩ := ((((ev p X hp).2 t R.1).2.2 _ z).and R.2.1.compl_mem_cofinite).exists
  obtain ⟨W, m⟩ := (((ev p X hp).2 t R.1).2.1 y).1
  have m' : W ∈ X.PP t Bᶜ := PP_mono (by simpa using y2) m
  have := K φ W 1 m.1 (fun i => by simpa using (h1 i).2.1 W m') (by simpa using lg.2.1 W m')
  simp only [one_mul] at this
  rw [← h2 W m', fo W m', sub_self, map_zero] at this
  exact absurd this.symm ((valuation_eq_one_iff_mem_and_ev_ne_zero m.1).1 (y1 W m)).2
theorem norm_sub_le_on_one_component (b3' : B3) (hp : p ≠ 2) {J : Subgroup X.Au} {l c c' : X.Au → ℂ_[p]} {G : X.Ω} {η δ : ℝ} {ι : Type} [Finite ι] (V : ι → X.ValuationRings) (ρ : ι → Qb p) (b : ι → X.Ω) (h : H3 t B J l c c' G)
    (h1 : 0 < η) (h2 : 0 < δ) (h3 : ∀ j, IsSimpleZeroWithSmallJets t B J l c c' G η δ (V j) (ρ j) (b j)) (h4 : Pairwise fun j m => Disjoint (SheetPlacesOverDisc X t (V j) (ρ j) (b j)) (SheetPlacesOverDisc X t (V m) (ρ m) (b m)))
    (h5 : ∀ W, PoleOrUnramifiedAt t B J c c' G W) (h6 : ∀ W ∈ X.PP t Bᶜ, X.ev W G = 0 → ∃ j, ∃ s ∈ J, s • W = V j) :
    ∃ μ, (∀ W ∈ X.PP t Bᶜ, (∀ j, ‖ρ j‖ < ‖X.ev W t - X.ev (V j) t‖) → ‖b3 t l c c' 1 W / X.ev W G - μ‖ ≤ p ^ 6 * δ / η) ∧
    ∀ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W → ∀ s ∈ J, s • W = W → l s ≠ 0 → ‖nv l c c' s 1 - μ‖ ≤ p ^ 6 * δ / η := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨μ, a, d⟩ := b3' p X hp t B J l c c' G η δ n (V ∘ e.symm) (ρ ∘ e.symm) (b ∘ e.symm) h h1 h2 (fun j => h3 _) (fun j m o => h4 (e.symm.injective.ne o)) h5
    (fun W m z => by obtain ⟨j, k⟩ := h6 W m z; exact ⟨e j, by simpa using k⟩) 1 (by decide)
  exact ⟨μ, fun W m k => a W m fun j => k _, d⟩
theorem exists_place_outside_discs (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (hB : B.Finite) {n : ℕ} (ρ z : Fin n → Qb p) : ∃ W ∈ X.PP t Bᶜ, ∀ j, ‖ρ j‖ < ‖X.ev W t - z j‖ := by
  obtain ⟨b, hb⟩ := NormedField.exists_lt_norm (Qb p) ‖ρ‖
  obtain ⟨y, y1, -, y2⟩ := exists_generic_point_on_circle_of_eventually (Set.finite_range z) 0 (b := b) (norm_pos_iff.1 ((norm_nonneg _).trans_lt hb)) (Q := (· ∈ Bᶜ)) hB.compl_mem_cofinite
  obtain ⟨W, m⟩ := (((ev p X hp).2 t ht).2.1 y).1
  refine ⟨W, PP_mono (by simpa using y1) m, fun j => ?_⟩
  rw [m.2.2, y2 _ ⟨j, rfl⟩]
  exact ((norm_le_pi_norm ρ j).trans_lt hb).trans_le (le_max_left _ _)
end
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g h : ℕ} (S : NodalCurveWithGroup p Q g)
def conjugatedPullback (φ : Q → ℂ_[p]) (f : Q) (v : Fin (S.r + 1)) (s : S.X.Au) : ℂ_[p] := φ (f * S.π v s * f⁻¹)
def conjugatedThirdColumn (l c c' : Q → ℂ_[p]) (f : Q) (v : Fin (S.r + 1)) := b3 S.t (conjugatedPullback S l f v) (conjugatedPullback S c f v) (conjugatedPullback S c' f v)
def unipotentCocycleMatrix (l c c' : Q → ℂ_[p]) (a : Q) : Matrix (Fin 3) (Fin 3) ℂ_[p] := !![1, 0, c a; l a, 1, c' a; 0, 0, 1]
variable {S} {v : Fin (S.r + 1)} {s s' : S.X.Au} {O : Subgroup Q} {l c c' : Q → ℂ_[p]}
theorem vertex_map_one : S.π v 1 = 1 := by simpa using S.mul v 1 (one_mem _) 1 (one_mem _)
theorem component_pi_inv (hs : s ∈ S.X.PointwiseFixingSubgroup (S.M v)) : S.π v s⁻¹ = (S.π v s)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← S.mul v _ (inv_mem hs) _ hs, inv_mul_cancel, vertex_map_one])
theorem component_pi_conj (hs : s ∈ S.X.PointwiseFixingSubgroup (S.M v)) (hs' : s' ∈ S.X.PointwiseFixingSubgroup (S.M v)) : S.π v (s * s' * s⁻¹) = S.π v s * S.π v s' * (S.π v s)⁻¹ := by
  rw [S.mul v _ (mul_mem hs hs') _ (inv_mem hs), S.mul v _ hs _ hs', component_pi_inv hs]
theorem mem_fixing_insert_coordinate (hs : s ∈ S.X.PointwiseFixingSubgroup (S.M v)) : s ∈ S.X.PointwiseFixingSubgroup (insert S.t S.X.ConstantField₃) := fx_le_fx_insert_of_mem (S.curveCondition v).1 hs
theorem map_one_eq_zero_of_zc (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) : l 1 = 0 := by simpa using (z.2.2.2 1 (one_mem _) 1 (one_mem _)).2
theorem map_one_eq_zero_of_z2 (z : Z2 O l c c') : c' 1 = 0 := by simpa [map_one_eq_zero_of_zc z.1] using z.2.2.2 1 (one_mem _) 1 (one_mem _)
theorem unipotentCocycleMatrix_one_mul (z : Z2 O l c c') : ContinuousOn (unipotentCocycleMatrix l c c') O ∧ unipotentCocycleMatrix l c c' 1 = 1 ∧ ∀ a ∈ O, ∀ b ∈ O, unipotentCocycleMatrix l c c' (a * b) = unipotentCocycleMatrix l c c' a * unipotentCocycleMatrix l c c' b := by
  refine ⟨continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_, ?_, fun a ha b hb => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | exact continuousOn_const | exact z.1.2.1 | exact z.2.1.2.1 | exact z.2.2.1
  · ext i j; fin_cases i <;> fin_cases j <;> simp [unipotentCocycleMatrix, map_one_eq_zero_of_zc z.1, map_one_eq_zero_of_zc z.2.1, map_one_eq_zero_of_z2 z]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [unipotentCocycleMatrix, (z.1.2.2.2 a ha b hb).2, (z.2.1.2.2.2 a ha b hb).2, z.2.2.2 a ha b hb, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
theorem unipotent_two_continuousOn_one_mul (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) : ContinuousOn (fun a => !![1, l a; 0, 1]) O ∧ !![1, l 1; 0, 1] = 1 ∧ ∀ a ∈ O, ∀ b ∈ O, !![1, l (a * b); 0, 1] = !![1, l a; 0, 1] * !![1, l b; 0, 1] := by
  refine ⟨continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_, ?_, fun a ha b hb => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | exact continuousOn_const | exact z.2.1
  · ext i j; fin_cases i <;> fin_cases j <;> simp [map_one_eq_zero_of_zc z]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [(z.2.2.2 a ha b hb).2, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
variable [O.Normal]
theorem conj_mem_J_iff_component (hs : s ∈ S.X.PointwiseFixingSubgroup (S.M v)) (a : S.X.Au) : s * a * s⁻¹ ∈ S.J O v ↔ a ∈ S.J O v := by
  have : s * a * s⁻¹ ∈ S.X.PointwiseFixingSubgroup (S.M v) ↔ a ∈ S.X.PointwiseFixingSubgroup (S.M v) := by rw [mul_mem_cancel_right (inv_mem hs), mul_mem_cancel_left hs]
  simp only [NodalCurveWithGroup.J, Set.mem_ofPred_eq, this]
  refine and_congr_right fun m => ?_
  rw [component_pi_conj hs m, Subgroup.Normal.mem_comm_iff inferInstance]; simp
variable (hf : FieldNaturality) (cr' : CornerRules) (hp : p ≠ 2) {J : Subgroup S.X.Au} (hJ : (J : Set _) = S.J O v) (R : ∀ f, IsUnramifiedContinuousRep S.X S.t S.B J fun s => unipotentCocycleMatrix l c c' (f * S.π v s * f⁻¹)) {W : S.X.ValuationRings}
omit [O.Normal] in
include hJ R in
theorem gm_mem_J : AutomorphismCondition S.X (· ∈ S.J O v) := ((R 1).2.2.2.2.2.1 1 one_pos).imp fun _ k => ⟨k.1, fun s m => hJ ▸ (k.2 s m).1⟩
include hf cr' hp hJ R
omit [O.Normal] in
theorem conjugatedThirdColumn_mul_right (m : W ∈ S.X.PP S.t S.Bᶜ) (hs : s ∈ S.X.PointwiseFixingSubgroup (S.M v)) (f : Q) (i : Fin 3) : conjugatedThirdColumn S l c c' (f * S.π v s) v i W = conjugatedThirdColumn S l c c' f v i (s • W) := by
  have a := (hf p S.X hp _ _ _ _ _ (R (f * S.π v s)) W m).2.1 s
  have k := mem_Fx_insert_iff.1 (mem_fixing_insert_coordinate hs)
  have o : ∀ x : ℂ_[p], S.X.res s • x = x := fun x => by rw [res_eq_one_iff_fixes_Cs.2 k.2]; exact one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) x
  simp only [chi_eq_one_of_mem_Fx_Cs k.2, k.1, o, Units.val_one, map_one, one_smul, Matrix.map_id'] at a
  have b := ((cr' p S.X hp S.t S.B J _ (smul_mem_PP_of_mem_Fx_insert_Cs (mem_fixing_insert_coordinate hs) m)).1 3 (fun g => unipotentCocycleMatrix l c c' (f * S.π v s * S.π v (s⁻¹ * g * s) * (f * S.π v s)⁻¹))
    fun g => unipotentCocycleMatrix l c c' (f * S.π v g * f⁻¹)).1 ((gm_mem_J hJ R).imp fun _ k => ⟨k.1, fun g m => by
      have := component_pi_conj (inv_mem hs) (k.2 g m).1
      rw [inv_inv] at this
      beta_reduce
      rw [this, component_pi_inv hs]; congr 1; group⟩)
  exact congrFun (congrFun (a.symm.trans b) i) 2
theorem conjugatedThirdColumn_mul_left (z : Z2 O l c c') (m : W ∈ S.X.PP S.t S.Bᶜ) {o : Q} (ho : o ∈ O) (f : Q) : conjugatedThirdColumn S l c c' (o * f) v 0 W = conjugatedThirdColumn S l c c' f v 0 W ∧
    conjugatedThirdColumn S l c c' (o * f) v 1 W = conjugatedThirdColumn S l c c' f v 1 W + l o * conjugatedThirdColumn S l c c' f v 0 W - c o * S.cv 1 l f v W := by
  have a := (hf p S.X hp _ _ _ _ _ (R f) W m).1 J 3 _ (unipotentCocycleMatrix l c c' o) (R (o * f)) ((gm_mem_J hJ R).imp fun _ k => ⟨k.1, fun g m => by
    have n : O.Normal := inferInstance
    beta_reduce
    rw [← (unipotentCocycleMatrix_one_mul z).2.2 _ ho _ (n.conj_mem _ (k.2 g m).2 _), ← (unipotentCocycleMatrix_one_mul z).2.2 _ (n.conj_mem _ (k.2 g m).2 _) _ ho]; congr 1; group⟩)
  have K := fun f => ((cr' p S.X hp S.t S.B J _ m).2 (conjugatedPullback S l f v) (conjugatedPullback S c f v) (conjugatedPullback S c' f v)).2.1 (R f)
  obtain ⟨b, e⟩ := K f
  obtain ⟨b', e'⟩ := K (o * f)
  erw [e, e'] at a
  have a1 := congrFun (congrFun a 0) 2
  have a2 := congrFun (congrFun a 1) 2
  have a3 := congrFun (congrFun a 1) 0
  simp [unipotentCocycleMatrix, Matrix.mul_apply, Fin.sum_univ_three] at a1 a2 a3
  simp only [conjugatedThirdColumn, b3, e, e']
  change _ ∧ _ = _ - _ * cr S.X S.t 1 (conjugatedPullback S l f v) W
  simp [a1.symm]
  rw [a3]; linear_combination -a2
end
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g h n : ℕ} {S : NodalCurveWithGroup p Q g} {v : Fin (S.r + 1)} {O : Subgroup Q} {x : Ix h → Q} {U : Fin n → S.SheetDatum O}
  {G : Q → Fin (S.r + 1) → S.X.Ω} {α : Ix h → ℂ_[p]} {η δ : ℝ} {W : S.X.ValuationRings} (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (gz : NodalCurveWithGroup.HasSimpleZerosInSheets x U G α η) (gm : AutomorphismCondition S.X (· ∈ S.J O v)) (f : Q)
theorem mem_pp_and_ev_eq_of_eq {U : S.SheetDatum O} {f : Q} (e : U.IsPointOfComponent f v W U.V) : W ∈ S.X.PP S.t S.Bᶜ ∧ S.X.ev W S.t = S.X.ev U.V S.t := by
  obtain ⟨-, o, -, s, hs, -, e⟩ := e
  exact ⟨(smul_mem_pp_iff₂ (mem_fixing_insert_coordinate hs)).1 (e ▸ mem_pp_compl_of_sh U.ok), by rw [← e, ev_smul_parameter (mem_fixing_insert_coordinate hs)]⟩
include ev hp gz gm
theorem valuation_mul_family_eq_of_pm {w w' : S.X.Ω} (pm : IsParameterWithDlog S.t S.B W w w') : (S.IsMarkedPlaceAtVertex v W → W.valuation (w' * G f v) = 1) ∧
    (¬ S.IsMarkedPlaceAtVertex v W → ∃ u, IsUniformiserIn S.X (S.M v) W u ∧ u ≠ 0 ∧ W.valuation (w' * G f v) = W.valuation u) := by
  have pl := pl_of_pm_component pm
  have := charZero_ambientField (X := S.X)
  obtain ⟨u, un, par⟩ := exists_un_isUniformizerOn ev hp S.tr (S.curveCondition v).1 (gm.imp fun _ k => ⟨k.1, fun s m => (k.2 s m).1⟩) pl
  obtain ⟨D, hD⟩ := exists_derivation_parameter_eq_one ev hp S.tr
  obtain ⟨a1, a2, a3, a4⟩ : w' ∈ S.M v ∧ W.valuation (D w') = 1 ∧ W.valuation w' ≠ 1 ∧ W ∉ S.X.PP S.t S.Bᶜ := by
    rcases pm with ⟨m, rfl, rfl⟩ | ⟨-, m, -, rfl⟩
    · exact ⟨sub_mem (S.curveCondition v).1 (IntermediateField.algebraMap_mem _ _), by simp [c_eq_algebraMap₂, hD], (valuation_sub_placeValue_lt_one pl m.2.1).ne, fun k => k.2.2 m.2.2⟩
    · exact ⟨neg_mem (S.curveCondition v).1, by simp [hD], fun e => m ((W.valuation_le_one_iff _).1 (by simpa using e.le)), fun k => m k.2.1⟩
  obtain ⟨-, e⟩ := logDeriv_simple_pole (isRationalPlace_of_place pl) D par a1 (fun z => by simp [z] at a2) a3
  rw [a2, mul_one] at e
  obtain ⟨b1, b2⟩ := gz.2.2.2.2.2.2 f v W u D pl hD un
  refine ⟨fun m => ?_, fun m => ⟨u, un, par.2.1, ?_⟩⟩
  · rw [← b1 m, map_mul, mul_left_comm, ← map_mul] at e
    exact (mul_eq_left₀ (by simpa using par.2.1)).1 e
  · rw [map_mul, (b2.resolve_left m).resolve_right fun ⟨j, k⟩ => a4 (mem_pp_and_ev_eq_of_eq k).1, e]
theorem exists_eq_of_ev_family_eq_zero (m : W ∈ S.X.PP S.t S.Bᶜ) (z : S.X.ev W (G f v) = 0) : ∃ j, (U j).IsPointOfComponent f v W (U j).V := by
  have := charZero_ambientField (X := S.X)
  obtain ⟨u, un, par⟩ := exists_un_isUniformizerOn ev hp S.tr (S.curveCondition v).1 (gm.imp fun _ k => ⟨k.1, fun s m => (k.2 s m).1⟩) m.1
  obtain ⟨D, hD⟩ := exists_derivation_parameter_eq_one ev hp S.tr
  rcases (gz.2.2.2.2.2.2 f v W u D m.1 hD un).2 with ⟨b, -, s, hs, rfl⟩ | e | e
  · exact absurd (smul_mem_PP_of_mem_Fx_insert_Cs (mem_fixing_insert_coordinate hs) (S.marking₂ b).1).2.2 m.2.2
  · have := valuation_derivation_le_uniformizer (isRationalPlace_of_place m.1) D par (S.curveCondition v).1 m.2.1
    rw [hD, map_one, ← e] at this
    exact absurd ((ev_eq_zero_iff_valuation_lt_one m.1 ((gz.2.2.1.1 f v).2.2.1 W m)).1 z) this.not_gt
  · exact e
theorem component_family_ne_zero : G f v ≠ 0 := fun z => by
  obtain ⟨b, hb⟩ := S.fin.2
  obtain ⟨W, m⟩ := (((ev p S.X hp).2 _ S.tr).2.1 b).1
  have := valuation_mul_family_eq_of_pm ev hp gz gm f (W := W) (.inl ⟨PP_mono (by simpa) m, rfl, rfl⟩)
  by_cases k : S.IsMarkedPlaceAtVertex v W
  · simpa [z] using this.1 k
  · obtain ⟨u, -, a, b⟩ := this.2 k
    exact a (by simpa [z] using b.symm)
omit ev hp gm
variable [O.Normal]
theorem lg_component_family {J : Subgroup S.X.Au} (hJ : (J : Set _) = S.J O v) : ChartFunctionCondition S.t S.B J (G f v) := by
  obtain ⟨a, b, c, d, e⟩ := gz.2.2.1.1 f v
  refine ⟨fun s m => ?_, c, ?_⟩
  · have k : s ∈ S.J O v := hJ ▸ m
    conv_lhs => rw [← a _ ((inferInstance : O.Normal).conj_mem _ k.2 f), inv_mul_cancel_right, b s k.1]
  · rintro V w w' (⟨m, rfl, rfl⟩ | ⟨k, m, -, rfl⟩)
    · exact (d V m _ rfl).1
    · rw [neg_mul]; exact neg_mem ((V.valuation_le_one_iff _).1 (e V k m).le)
omit [O.Normal] in
theorem ev_family_mul_pi {s : S.X.Au} (hs : s ∈ S.X.PointwiseFixingSubgroup (S.M v)) (W : S.X.ValuationRings) : S.X.ev W (G (f * S.π v s) v) = S.X.ev (s • W) (G f v) := by
  rw [← (gz.2.2.1.1 f v).2.1 s hs, ev_smul_apply (mem_fixing_insert_coordinate hs)]
variable (hf : FieldNaturality) (cr' : CornerRules) {J : Subgroup S.X.Au} (hJ : (J : Set _) = S.J O v) {c c' : Q → ℂ_[p]} (z : Z2 O (NodalCurveWithGroup.hm O x α) c c')
  (R : ∀ f, IsUnramifiedContinuousRep S.X S.t S.B J fun s => unipotentCocycleMatrix (NodalCurveWithGroup.hm O x α) c c' (f * S.π v s * f⁻¹)) (nl : ∀ a ∈ O, ‖NodalCurveWithGroup.hm O x α a‖ ≤ 1)
include hp hf cr' hJ z R nl
theorem conjugatedPullback_inv_smul_sheet (j : Fin n) (hb : ∀ i, i ≠ 2 → ‖jb (U j) (NodalCurveWithGroup.hm O x α) c c' i‖ ≤ δ) {o : Q} {s : S.X.Au} (e : v = (U j).v) (ho : o ∈ O) (hs : s ∈ S.X.PointwiseFixingSubgroup (S.M v)) (ef : f = o * (U j).f * S.π v s) :
    IsSimpleZeroWithSmallJets S.t S.B J (conjugatedPullback S (NodalCurveWithGroup.hm O x α) f v) (conjugatedPullback S c f v) (conjugatedPullback S c' f v) (G f v) η δ (s⁻¹ • (U j).V) (U j).ρ (s⁻¹ (U j).b) := by
  subst e ef
  have k := mem_fixing_insert_coordinate hs
  have E : ∀ W, S.X.ev W (G (o * (U j).f * S.π (U j).v s) (U j).v) = S.X.ev (s • W) (G (U j).f (U j).v) := fun W => by rw [ev_family_mul_pi gz _ hs, (gz.2.2.1.1 _ _).1 o ho]
  have m := mem_pp_compl_of_sh (U j).ok
  refine ⟨hJ ▸ sh_inv_smul_of_normalizes k (conj_mem_J_iff_component hs) (U j).ok, by rw [E, smul_inv_smul, (gz.2.2.2.2.1 j).1], fun W a => ?_, fun i hi => ?_⟩
  · rw [E, ev_smul_parameter (inv_mem k), ← ev_smul_parameter k W]
    exact (gz.2.2.2.2.1 j).2 _ ((mem_sp_inv_smul_iff k).1 a)
  · change ‖_ * conjugatedThirdColumn S _ _ _ _ _ _ _‖ ≤ δ
    obtain ⟨t0, t1⟩ := conjugatedThirdColumn_mul_left hf cr' hp hJ R z m ho (U j).f
    rw [conjugatedThirdColumn_mul_right hf cr' hp hJ R (smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem k) m) hs, smul_inv_smul]
    have b0 : ‖(U j).ρ * conjugatedThirdColumn S (NodalCurveWithGroup.hm O x α) c c' (U j).f (U j).v 0 (U j).V‖ ≤ δ := hb 0 (by decide)
    have b1 : ‖(U j).ρ * conjugatedThirdColumn S (NodalCurveWithGroup.hm O x α) c c' (U j).f (U j).v 1 (U j).V‖ ≤ δ := hb 1 (by decide)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rwa [t0]
    · rw [t1, gz.2.2.2.1 _ _ _ m, (gz.2.2.2.2.1 j).1, coe_Qb_eq_algebraMap 0, map_zero, mul_zero, sub_zero, mul_add, mul_left_comm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le b1 (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (nl o ho)).trans b0))
include ev
theorem norm_bound_on_one_component (b3' : B3) (d0 : 0 < δ) (hb : ∀ j i, i ≠ 2 → ‖jb (U j) (NodalCurveWithGroup.hm O x α) c c' i‖ ≤ δ) (hu : ∀ W u, IsPlaceTrivialOnConstants ℚ_[p] W → ¬ S.IsMarkedPlaceAtVertex v W → IsUniformiserIn S.X (S.M v) W u → IsUniformiserIn S.X {y | ∀ s ∈ J, s y = y} W u)
    (hi : ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → ¬ S.IsMarkedPlaceAtVertex v W → ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M v), s • W = W → S.π v s = 1) :
    ∃ μ, (∀ W ∈ S.X.PP S.t S.Bᶜ, (∀ j, ‖(U j).ρ‖ < ‖S.X.ev W S.t - S.X.ev (U j).V S.t‖) → ‖conjugatedThirdColumn S (NodalCurveWithGroup.hm O x α) c c' f v 1 W / S.X.ev W (G f v) - μ‖ ≤ p ^ 6 * δ / η) ∧
    ∀ W : S.X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W → ∀ s ∈ J, s • W = W → ∀ a, a = f * S.π v s * f⁻¹ → NodalCurveWithGroup.hm O x α a ≠ 0 → ‖c' a / NodalCurveWithGroup.hm O x α a - c a / 2 - μ‖ ≤ p ^ 6 * δ / η := by
  have gm := gm_mem_J hJ R
  have N : O.Normal := inferInstance
  have mJ : ∀ s, s ∈ J ↔ s ∈ S.X.PointwiseFixingSubgroup (S.M v) ∧ S.π v s ∈ O := fun s => Set.ext_iff.1 hJ s
  have lg := lg_component_family gz f hJ
  let ι := {j // v = (U j).v ∧ ∃ o ∈ O, ∃ s ∈ S.X.PointwiseFixingSubgroup (S.M v), f = o * (U j).f * S.π v s}
  choose o ho s hs e using fun j : ι => j.2.2
  refine Exists.imp (fun μ ⟨a, b⟩ => ?_) <| norm_sub_le_on_one_component b3' hp (J := J) (l := conjugatedPullback S (NodalCurveWithGroup.hm O x α) f v) (c := conjugatedPullback S c f v) (c' := conjugatedPullback S c' f v) (G := G f v) (fun j : ι => (s j)⁻¹ • (U j).V) (fun j => (U j).ρ) (fun j => (s j)⁻¹ (U j).b)
    ⟨R f, fun s m => mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 (mem_fixing_insert_coordinate ((mJ s).1 m).1)).1, S.fin.2, fun s m => nl _ (N.conj_mem _ ((mJ s).1 m).2 f), component_family_ne_zero ev hp gz gm f, lg, gz.2.2.2.1 f v⟩
    gz.2.1 d0 (fun j => conjugatedPullback_inv_smul_sheet hp gz f hf cr' hJ z R nl j (hb j) j.2.1 (ho j) (hs j) (e j)) (fun j m ne => Set.disjoint_left.2 fun W a b => ne (Subtype.ext ?_)) (fun W w w' pm => ?_) fun W m k => ?_
  rotate_right
  · exact ⟨fun W m k => a W m fun j => by rw [ev_smul_parameter (inv_mem (mem_fixing_insert_coordinate (hs j)))]; exact k j, fun W m s k l a r u => by subst r; exact b W m s k l u⟩
  · refine gz.2.2.2.2.2.1 _ _ _ ((mem_sp_inv_smul_iff (mem_fixing_insert_coordinate (hs j))).1 a) _ ((mem_sp_inv_smul_iff (mem_fixing_insert_coordinate (hs m))).1 b) ?_
    rw [← j.2.1]
    refine ⟨m.2.1, (o j)⁻¹ * o m, mul_mem (inv_mem (ho j)) (ho m), s m * (s j)⁻¹, mul_mem (hs m) (inv_mem (hs j)), ?_, by simp [mul_smul]⟩
    rw [S.mul v _ (hs m) _ (inv_mem (hs j)), component_pi_inv (hs j), ← mul_assoc, mul_assoc (o j)⁻¹, mul_assoc (o j)⁻¹, ← e m, eq_mul_inv_iff_mul_eq, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← e j]
  · have pl := pl_of_pm_component pm
    have := valuation_mul_family_eq_of_pm ev hp gz gm f pm
    by_cases k : S.IsMarkedPlaceAtVertex v W
    · exact .inl ((valuation_eq_one_iff_mem_and_ev_ne_zero pl).1 (this.1 k)).2
    obtain ⟨u, u1, -, u2⟩ := this.2 k
    have u3 := hu W u pl k u1
    refine .inr ⟨⟨fun s m => ?_, u2 ▸ u3.2⟩, fun s m r => ?_⟩
    · have q := mem_Fx_insert_Cs_iff.1 (mem_fixing_insert_coordinate ((mJ s).1 m).1)
      rcases pm with ⟨-, rfl, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp [lg.1 s m, q]
    · simp [conjugatedPullback, hi W pl k s ((mJ s).1 m).1 r, map_one_eq_zero_of_zc z.2.1, map_one_eq_zero_of_z2 z]
  · obtain ⟨j, e0, o', ho', s', hs', e1, e2⟩ := exists_eq_of_ev_family_eq_zero ev hp gz gm f m k
    let j' : ι := ⟨j, e0, o', ho', s', hs', e1⟩
    refine ⟨j', (s j')⁻¹ * s', (mJ _).2 ⟨mul_mem (inv_mem (hs j')) hs', ?_⟩, by rw [mul_smul, e2]⟩
    have := N.conj_mem _ (mul_mem (ho j') (inv_mem ho')) f⁻¹
    rw [S.mul v _ (inv_mem (hs j')) _ hs', component_pi_inv (hs j')]
    convert this using 1
    rw [inv_inv]
    nth_rw 2 [e1]
    nth_rw 1 [show f = o j' * (U j).f * S.π v (s j') from e j']
    group
end
theorem exists_compatible_p_power_roots₂ {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (w : X.Ω) : ∃ r : ℕ → X.Ω, r 0 = w ∧ ∀ m, r (m + 1) ^ p = r m := by
  choose ρ hρ using fun y : X.Ω => IsAlgClosed.exists_pow_nat_eq y (Fact.out : p.Prime).pos
  exact ⟨fun m => ρ^[m] w, rfl, fun m => by simp only [Function.iterate_succ_apply', hρ]⟩
theorem norm_sub_le_of_norm_sub_le_padicComplex {p : ℕ} [Fact p.Prime] {a b c : ℂ_[p]} {K : ℝ} (h : ‖a - c‖ ≤ K) (k : ‖b - c‖ ≤ K) : ‖a - b‖ ≤ K := by
  rw [← dist_eq_norm] at *
  exact (dist_triangle_max a c b).trans (max_le h (dist_comm b c ▸ k))
theorem norm_sub_le_of_vertex_edge_bounds {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (S : NodalCurveWithGroup p Q g) (μ : Fin (S.r + 1) → Q → ℂ_[p]) {K : ℝ} (k : 0 < K) (a : ∀ v, Continuous (μ v))
    (b : ∀ v f, ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M v), ‖μ v (f * S.π v s) - μ v f‖ ≤ K) (c : ∀ i f, ‖μ (S.vx (i, false)) (f * S.τ i) - μ (S.vx (i, true)) f‖ ≤ K) (f : Q) : ‖μ 0 f - μ 0 1‖ ≤ K := by
  classical
  have I : ∀ {x y : ℂ_[p]}, ‖x - y‖ ≤ K → (if ‖x - μ 0 1‖ ≤ K then (1 : ZMod p) else 0) = if ‖y - μ 0 1‖ ≤ K then 1 else 0 := fun {x y} l =>
    if_congr ⟨fun m => norm_sub_le_of_norm_sub_le_padicComplex (norm_sub_rev x y ▸ l) (norm_sub_rev x _ ▸ m), fun m => norm_sub_le_of_norm_sub_le_padicComplex l (norm_sub_rev y _ ▸ m)⟩ rfl rfl
  have := S.conn (fun v f => if ‖μ v f - μ 0 1‖ ≤ K then 1 else 0) (fun v => (IsLocallyConstant.iff_eventually_eq _).2 fun f => ?_) (fun v f s m => I (b v f s m)) (fun i f => I (c i f)) 0 0 f 1
  · by_contra n
    simp [n, k.le] at this
  · filter_upwards [Metric.continuousAt_iff'.1 (a v).continuousAt K k] with y m
    exact I (by rw [← dist_eq_norm]; exact m.le)
theorem lp_bn' : W0 → InertiaAtMarkedPoints → HomomorphismsWithGivenValues → CocyclesWithGivenValues → LayerRepresentations → FieldNaturality → CornerRules → CornerIsLogarithmicForm → B3 → SmallJetsAtZeros := by
  intro w iy hm _ sb hf cr' hv b3' p _ _ hp
  obtain ⟨_, iy⟩ := iy p hp
  obtain ⟨_, hm⟩ := hm p hp
  obtain ⟨_, sb⟩ := sb p hp
  refine ⟨p ^ 6, fun Q _ _ _ _ _ g h S O x h1 h2 h3 n U G α η c c' δ gz z d0 hb => ?_⟩
  replace iy := iy Q g h S O x h1 h2 h3
  have nl := fun a m => ((((hm Q g h S O x h1 h2 h3).1 α).2.2 a m).1).trans gz.1
  choose L l1 l2 l3 l4 l5 using fun v => sb Q g h S O x h1 h2 h3 v O le_rfl
  have N : O.toSubgroup.Normal := inferInstance
  have ev := w.ev
  have R := fun v f => l5 v 3 _ f (unipotentCocycleMatrix_one_mul z).1 (unipotentCocycleMatrix_one_mul z).2.1 (unipotentCocycleMatrix_one_mul z).2.2
  have R' := fun v f => (R v f).1
  have gm := fun v => gm_mem_J (l2 v) (R' v)
  have mJ : ∀ v s, s ∈ S.X.PointwiseFixingSubgroup (L v) ↔ s ∈ S.X.PointwiseFixingSubgroup (S.M v) ∧ S.π v s ∈ O.toSubgroup := fun v s => Set.ext_iff.1 (l2 v) s
  obtain ⟨W, mW, far⟩ := exists_place_outside_discs ev hp S.tr S.fin.1 (fun j => (U j).ρ) fun j => S.X.ev (U j).V S.t
  set l := NodalCurveWithGroup.hm O.toSubgroup (fun i => (x i : Q)) α with hl
  have g0 : ∀ f v, (S.X.ev W (G f v) : ℂ_[p]) ≠ 0 := fun f v e => by
    obtain ⟨j, k⟩ := exists_eq_of_ev_family_eq_zero ev hp gz (gm v) f mW ((map_eq_zero (algebraMap (Qb p) ℂ_[p])).1 e)
    simpa [(mem_pp_and_ev_eq_of_eq k).2, (norm_nonneg _).not_gt] using far j
  let μ := fun i v f => conjugatedThirdColumn S l c c' f v i W / S.X.ev W (G f v)
  have T : ∀ v f, ∀ o ∈ O.toSubgroup, μ 1 v (o * f) = μ 1 v f + l o * μ 0 v f - c o := fun v f o m => by
    simp only [μ]
    rw [(conjugatedThirdColumn_mul_left hf cr' hp (l2 v) (R' v) z mW m f).2, gz.2.2.2.1 f v W mW, (gz.2.2.1.1 f v).1 o m]
    field_simp [g0 f v]
  have ct : ∀ v, Continuous (μ 1 v) := fun v => continuous_iff_continuousAt.2 fun f => by
    have o : (O.toSubgroup : Set Q) ∈ nhds (f * f⁻¹) := O.isOpen.mem_nhds (by simp)
    have q : ContinuousAt (· * f⁻¹) f := by fun_prop
    have : ContinuousAt (fun y => μ 1 v f + l (y * f⁻¹) * μ 0 v f - c (y * f⁻¹)) f :=
      (continuousAt_const.add ((ContinuousAt.comp (f := (· * f⁻¹)) (z.1.2.1.continuousAt o) q).mul continuousAt_const)).sub (ContinuousAt.comp (f := (· * f⁻¹)) (z.2.1.2.1.continuousAt o) q)
    refine this.congr ?_
    filter_upwards [q o] with y m
    rw [← T v f _ m, inv_mul_cancel_right]
  have mk : ∀ b f a, a ≠ 1 → S.y b a ∈ O.toSubgroup → l (f * S.y b a * f⁻¹) ≠ 0 ∧ ∃ s ∈ S.X.PointwiseFixingSubgroup (L (S.vx b)), s • S.P b = S.P b ∧ S.π (S.vx b) s = S.y b a := fun b f a a1 m => by
    obtain ⟨i1, i2, i3⟩ := iy b
    obtain ⟨s, s1, s2, s3⟩ := i2 a
    have sJ := (mJ _ s).2 ⟨s1, s3 ▸ m⟩
    refine ⟨?_, s, sJ, s2, s3⟩
    obtain ⟨a', e, km⟩ := i3 s s1 s2
    obtain ⟨r, r0, r1⟩ := exists_compatible_p_power_roots₂ (S.t - S.X.c (S.X.ev (S.P b) S.t))
    have pm : IsParameterWithDlog S.t S.B (S.P b) (r 0) (r 0) := .inl ⟨(S.marking₂ b).1, r0, rfl⟩
    have := corner_eq_zC_mul_residue ev hv hp (l5 _ 2 _ f (unipotent_two_continuousOn_one_mul z.1).1 (unipotent_two_continuousOn_one_mul z.1).2.1 (unipotent_two_continuousOn_one_mul z.1).2.2).1 (fun s m => mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 (mem_fixing_insert_coordinate ((mJ _ s).1 m).1)).1) S.fin.2
      (lg_component_family gz f (l2 _)) (gz.2.2.2.1 f _) pm r1 sJ s2 (km r r0 r1)
    rw [← s3, this]
    have a0 : a' ≠ 0 := by rintro rfl; exact a1 ((S.marking₂ b).2.2.1 (by simpa [s3] using e))
    refine mul_ne_zero ((map_ne_zero (algebraMap ℚ_[p] ℂ_[p])).2 (PadicInt.coe_ne_zero.2 (mul_ne_zero (Nat.cast_ne_zero.2 i1) a0))) ((map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 ((valuation_eq_one_iff_mem_and_ev_ne_zero (pl_of_pm_component pm)).1 ((valuation_mul_family_eq_of_pm ev hp gz (gm _) f pm).1 ⟨b, rfl, 1, one_mem _, one_smul _ _⟩)).2)
  have p0 : (0 : ℝ) < p ^ 6 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) 6
  have main : ∀ δ' > δ, ∀ f, ‖μ 1 0 f - μ 1 0 1‖ ≤ p ^ 6 * δ' / η := fun δ' hδ => by
    have d1 := d0.trans_lt hδ
    choose ν n1 n2 using fun v f => norm_bound_on_one_component ev hp gz f hf cr' (l2 v) z (R' v) nl b3' d1 (fun j i k => (hb j i k).trans hδ.le)
      (fun W u a b c => by rw [← Set.ext (l3 v)]; exact l4 v W u a b c) (R v 1).2
    refine norm_sub_le_of_vertex_edge_bounds S (μ 1) (div_pos (mul_pos p0 d1) gz.2.1) ct (fun v f s m => norm_sub_le_of_norm_sub_le_padicComplex ?_ (n1 v f W mW far)) fun i f => ?_
    · simp only [μ]
      rw [conjugatedThirdColumn_mul_right hf cr' hp (l2 v) (R' v) mW m, ev_family_mul_pi gz f m]
      exact n1 v f _ (smul_mem_PP_of_mem_Fx_insert_Cs (mem_fixing_insert_coordinate m) mW) fun j => by rw [ev_smul_parameter (mem_fixing_insert_coordinate m)]; exact far j
    · obtain ⟨e, he⟩ := h1 O.toOpenSubgroup
      have a1 : ∀ a : ℤ_[p], a ≠ 0 → Multiplicative.ofAdd a ^ O.toSubgroup.index ≠ 1 := fun a k => by
        rw [← ofAdd_nsmul, he]; simp [k, (Fact.out : p.Prime).ne_zero]
      obtain ⟨k1, s, s1, s2, s3⟩ := mk (i, true) f _ (a1 (-1) (by simp)) (by rw [map_pow]; exact Subgroup.pow_index_mem _ _)
      obtain ⟨-, t, t1, t2, t3⟩ := mk (i, false) f _ (a1 1 one_ne_zero) (by rw [map_pow]; exact Subgroup.pow_index_mem _ _)
      have q1 := n2 _ f _ (S.marking₂ _).1.1 s s1 s2 _ (by rw [s3]) k1
      have q2 := n2 _ (f * S.τ i) _ (S.marking₂ _).1.1 t t1 t2 _ (by
        rw [t3, ofAdd_neg, inv_pow, map_inv, ← eq_inv_of_mul_eq_one_left (S.edge i _)]; group) k1
      exact norm_sub_le_of_norm_sub_le_padicComplex (norm_sub_le_of_norm_sub_le_padicComplex (n1 _ _ W mW far) q2) (norm_sub_le_of_norm_sub_le_padicComplex (n1 _ _ W mW far) q1)
  refine ⟨μ 0 0 1, fun a m => le_of_forall_pos_le_add fun ε e => ?_⟩
  have := main (δ + ε * η / p ^ 6) (lt_add_of_pos_right _ (div_pos (mul_pos e gz.2.1) p0)) (a * 1)
  rw [T 0 1 a m, ← norm_neg] at this
  have η0 := gz.2.1.ne'
  have p1 := p0.ne'
  refine (le_of_eq (congrArg _ (by ring))).trans (this.trans_eq ?_)
  generalize (p : ℝ) ^ 6 = q at p1
  field_simp
end ProPGrothendieck.PadicSimpsonCocycles
