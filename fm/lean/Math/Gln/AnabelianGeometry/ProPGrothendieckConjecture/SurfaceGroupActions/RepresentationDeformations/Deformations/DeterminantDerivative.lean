import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.FreeAlgebraNaturality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Arcs.KernelRank

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
section
variable {C n : Type} [Fintype n] [DecidableEq n] {g : ℕ}
def momentMapDerivative [CommRing C] (Y : Fin g ⊕ Fin g → Matrix n n C) : (Fin g ⊕ Fin g → Matrix n n C) →ₗ[C] Matrix n n C where
  toFun ξ := mu Y ξ + mu ξ Y
  map_add' a b := by simp only [mu, ← Finset.sum_add_distrib, Pi.add_apply]; exact Finset.sum_congr rfl fun _ _ => by noncomm_ring
  map_smul' c a := by simp [mu, Finset.smul_sum, smul_sub]
theorem det_ne_zero_of_scaled_of_map_det_ne_zero {A N : Type} [CommRing A] [IsDomain A] [CommRing C] [Fintype N] [DecidableEq N] (φ : A →+* C) {M U : Matrix N N A} {V : Matrix N N C} {a b : N → A} (ha : ∀ k, a k ≠ 0) (hb : ∀ k, b k ≠ 0)
    (h : ∀ k j, M k j = a k * (b j * U k j) ∧ φ (U k j) = V k j) (d : V.det ≠ 0) : M.det ≠ 0 := by
  rw [show M = of fun k j => a k * (of fun k j => b j * U k j) k j from Matrix.ext fun k j => (h k j).1, det_mul_column, det_mul_row]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => ha k) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hb k) fun e => d ?_)
  rw [← show φ.mapMatrix U = V from Matrix.ext fun k j => (h k j).2, ← RingHom.map_det, e, map_zero]
variable [Field C] (Y : Fin g ⊕ Fin g → Matrix n n C)
theorem exists_momentMapDerivative_eq_of_trace_eq_zero (h : ∀ Z, (∀ i, Z * Y (.inl i) = Y (.inl i) * Z) → ∃ s, Z = scalar n s) (W : Matrix n n C) (w : W.trace = 0) : ∃ ξ, momentMapDerivative Y ξ = W := by
  by_contra c
  obtain ⟨φ, a, b⟩ := (LinearMap.range (momentMapDerivative Y)).exists_dual_map_eq_bot_of_notMem c inferInstance
  have e : ∀ x, φ x = ((of fun k l => φ (single l k 1)) * x).trace := fun x => by
    conv_lhs => rw [matrix_eq_sum_single x, Finset.sum_comm]
    simp only [map_sum, trace, diag, mul_apply, of_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  generalize (of fun k l => φ (single l k 1)) = Z at e
  obtain ⟨s, rfl⟩ := h Z fun i => ext_iff_trace_mul_right.2 fun x => by
    have : φ (momentMapDerivative Y (Pi.single (.inr i) x)) = 0 := by rw [← Submodule.mem_bot C, ← b]; exact ⟨_, ⟨_, rfl⟩, rfl⟩
    rw [show momentMapDerivative Y (Pi.single (.inr i) x) = Y (.inl i) * x - x * Y (.inl i) by simp [momentMapDerivative, mu, Pi.single_apply, sub_eq_add_neg], e, mul_sub, trace_sub, sub_eq_zero] at this
    rw [mul_assoc, this, ← mul_assoc, trace_mul_comm, mul_assoc]
  exact a (by rw [e, scalar_apply, ← smul_eq_diagonal_mul, trace_smul, w, smul_zero])
theorem le_finrank_ker_momentMapDerivative [Nonempty n] : 2 * g * Fintype.card n ^ 2 + 1 ≤ Module.finrank C (LinearMap.ker (momentMapDerivative Y)) + Fintype.card n ^ 2 := by
  have a := (momentMapDerivative Y).finrank_range_add_finrank_ker
  have b := Submodule.finrank_mono (show LinearMap.range (momentMapDerivative Y) ≤ LinearMap.ker (traceLinearMap n C C) by
    rintro _ ⟨ξ, rfl⟩
    simp [momentMapDerivative, mu, trace_sum, trace_mul_comm (ξ _)])
  rw [Module.finrank_eq_of_rank_eq gc_tr] at b
  have c : 0 < Fintype.card n ^ 2 := Nat.pow_pos Fintype.card_pos
  have d : Module.finrank C (Fin g ⊕ Fin g → Matrix n n C) = 2 * g * Fintype.card n ^ 2 := by simp [Module.finrank_pi_fintype, Module.finrank_matrix]; ring
  omega
end
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {i : ℕ} {Y : X.I → Matrix n n ℂ_[p]} (h : IsGenericConePoint X i Y)
include h
theorem exists_trace_snd_matrix_det_ne_zero : ∃ (ξ : Fin ((2 * X.g - 2) * Fintype.card n ^ 2 + 2) → X.I → Matrix n n ℂ_[p]) (m m' : _ → ℕ) (δ δ' : _ → X.I → GeneratorFreeAlgebra X), (∀ j, momentMapDerivative Y (ξ j) = 0 ∧ IsHomogeneousLeadingTerm (m j) (δ j) ∧ IsHomogeneousLeadingTerm (m' j) (δ' j)) ∧
    (of fun k j => (mu (FreeAlgebra.lift ℚ_[p] (du Y (ξ j)) ∘ δ k) (FreeAlgebra.lift ℚ_[p] (du Y (ξ j)) ∘ δ' k)).trace.snd).det ≠ 0 := by
  choose F hF using exists_linear_trace_snd_lift (K := ℚ_[p]) (g := X.g) Y
  let Φ : LinearMap.ker (momentMapDerivative Y) →ₗ[ℂ_[p]] {x : (ℕ × (X.I → GeneratorFreeAlgebra X)) × ℕ × (X.I → GeneratorFreeAlgebra X) // IsHomogeneousLeadingTerm x.1.1 x.1.2 ∧ IsHomogeneousLeadingTerm x.2.1 x.2.2} → ℂ_[p] := .pi fun x => F x.1.1.2 x.1.2.2 ∘ₗ Submodule.subtype _
  let f : Matrix n n ℂ_[p] →ₗ[ℂ_[p]] X.I → Matrix n n ℂ_[p] := .pi fun k => .mulRight _ (Y k) - .mulLeft _ (Y k)
  have a := Φ.finrank_range_add_finrank_ker
  have b := Submodule.finrank_mono (show (LinearMap.ker Φ).map (Submodule.subtype _) ≤ LinearMap.range f by
    rintro _ ⟨ξ, e, rfl⟩
    obtain ⟨Z, z⟩ := (h.2 ξ.1 ξ.2).1 fun m m' δ δ' u v => (hF _ _ _).trans (congrFun e ⟨((m, δ), m', δ'), u, v⟩)
    exact ⟨Z, funext fun k => (z k).symm⟩)
  rw [Module.finrank_eq_of_rank_eq (gc_cm f fun Z => ⟨fun e => h.1.2 Z fun k => sub_eq_zero.1 (congrFun e (.inl k)), by
    rintro ⟨s, rfl⟩; funext k; exact sub_eq_zero.2 (scalar_commute s (fun _ => .all _ _) _).eq⟩), Submodule.finrank_map_subtype_eq] at b
  have c := le_finrank_ker_momentMapDerivative Y
  have d : 0 < Fintype.card n ^ 2 := Nat.pow_pos Fintype.card_pos
  have e : (2 * X.g - 2) * Fintype.card n ^ 2 + 2 * Fintype.card n ^ 2 = 2 * X.g * Fintype.card n ^ 2 := by
    rw [← add_mul, Nat.sub_add_cancel (by have := X.sf.1; omega)]
  obtain ⟨v, v1, v2⟩ := gc_pick (A := ℂ_[p]) (N := (2 * X.g - 2) * Fintype.card n ^ 2 + 2) (S := SetLike.coe (LinearMap.range Φ)) (by
    rw [Submodule.span_eq, ← Module.finrank_eq_rank]; exact Nat.cast_le.2 (by omega))
  choose ξ v1 using v1
  obtain ⟨s, t⟩ := gc_minor_of v2
  exact ⟨fun j => ξ j, _, _, _, _, fun j => ⟨(ξ j).2, (s j).2⟩, by simp only [hF, ← v1] at t ⊢; exact t⟩
theorem determinantDerivative_m2 : ∃ (v : Fin ((2 * X.g - 1) * Fintype.card n ^ 2 + 1) → X.I → Matrix n n ℂ_[p]) (s : _ → X.I × n × n), (of fun k j => v j (s k).1 (s k).2.1 (s k).2.2).det ≠ 0 ∧
    ∀ j, (∃ k l, ∀ m, v j m = single k l 1 * Y m - Y m * single k l 1) ∨ (∃ k, v j = Pi.single k 1) ∨ ∃ m > i, ∃ δ, IsHomogeneousLeadingTerm m δ ∧ v j = FreeAlgebra.lift ℚ_[p] Y ∘ δ := by
  let S : Set (X.I → Matrix n n ℂ_[p]) := {v | (∃ k l, ∀ m, v m = single k l 1 * Y m - Y m * single k l 1) ∨ (∃ k, v = Pi.single k 1) ∨ ∃ m > i, ∃ δ, IsHomogeneousLeadingTerm m δ ∧ v = FreeAlgebra.lift ℚ_[p] Y ∘ δ}
  let f : Matrix n n ℂ_[p] →ₗ[ℂ_[p]] X.I → Matrix n n ℂ_[p] := .pi fun k => .mulRight _ (Y k) - .mulLeft _ (Y k)
  have b := Submodule.finrank_mono (show LinearMap.ker (momentMapDerivative Y) ≤ Submodule.span ℂ_[p] S from fun ξ e => Submodule.span_le.2 (by
    rintro ζ (⟨Z, z⟩ | z | z)
    · rw [show ζ = f Z from funext z, matrix_eq_sum_single Z]
      simp only [map_sum]
      refine sum_mem fun k _ => sum_mem fun l _ => ?_
      rw [← mul_one (Z k l), ← smul_eq_mul, ← smul_single, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨k, l, fun _ => rfl⟩))
    · choose s z using z
      rw [← Finset.univ_sum_single ζ]
      refine sum_mem fun k _ => ?_
      rw [z, scalar_apply, ← smul_one_eq_diagonal, Pi.single_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (.inr (.inl ⟨k, rfl⟩)))
    · exact Submodule.subset_span (.inr (.inr z))) (h.2 ξ e).2)
  have c := le_finrank_ker_momentMapDerivative Y
  have e : (2 * X.g - 1) * Fintype.card n ^ 2 + 1 * Fintype.card n ^ 2 = 2 * X.g * Fintype.card n ^ 2 := by
    rw [← add_mul, Nat.sub_add_cancel (by have := X.sf.1; omega)]
  obtain ⟨v, v1, v2⟩ := gc_pick (A := ℂ_[p]) (N := (2 * X.g - 1) * Fintype.card n ^ 2 + 1) (S := S) (by rw [← Module.finrank_eq_rank]; exact Nat.cast_le.2 (le_trans (by omega) b))
  let Φ : (X.I → Matrix n n ℂ_[p]) →ₗ[ℂ_[p]] X.I × n × n → ℂ_[p] := ⟨⟨fun u x => u x.1 x.2.1 x.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨s, t⟩ := gc_minor_of (v2.map' Φ (LinearMap.ker_eq_bot.2 fun a b e => funext fun k => Matrix.ext fun l m => congrFun e (k, l, m)))
  exact ⟨v, s, t, v1⟩
end
theorem commutant_scalar_of_constantCoeff {C n I : Type} [Field C] [Fintype n] [DecidableEq n] [Nonempty n] {Y : I → Matrix n n (PowerSeries C)}
    (h : ∀ Z, (∀ i, Z * (Y i).map PowerSeries.constantCoeff = (Y i).map PowerSeries.constantCoeff * Z) → ∃ s, Z = scalar n s) (Z) (z : ∀ i, Z * Y i = Y i * Z) : ∃ s, Z = scalar n s := by
  obtain ⟨o⟩ : Nonempty n := inferInstance
  have a : ∀ (j : ℕ) (Z : Matrix n n (PowerSeries C)), Z o o = 0 → (∀ i, Z * Y i = Y i * Z) → ∀ k l, PowerSeries.X ^ j ∣ Z k l := fun j => by
    induction j with
    | zero => simp
    | succ j u =>
      intro Z e z k l
      obtain ⟨s, b⟩ := h (Z.map PowerSeries.constantCoeff) fun i => by rw [← Matrix.map_mul, ← Matrix.map_mul, z]
      obtain rfl : s = 0 := by simpa [e] using (congrFun (congrFun b o) o).symm
      choose W w using fun k l => PowerSeries.X_dvd_iff.2 (show PowerSeries.constantCoeff (Z k l) = 0 by simpa using congrFun (congrFun b k) l)
      obtain rfl : Z = (PowerSeries.X : PowerSeries C) • of W := Matrix.ext w
      rw [w, pow_succ']
      refine mul_dvd_mul_left _ (u (of W) ((mul_eq_zero.1 e).resolve_left PowerSeries.X_ne_zero) (fun i => smul_right_injective _ (PowerSeries.X_ne_zero (R := C)) ?_) k l)
      simpa only [smul_mul_assoc, mul_smul_comm] using z i
  refine ⟨Z o o, sub_eq_zero.1 (Matrix.ext fun k l => PowerSeries.ext fun j => PowerSeries.X_pow_dvd_iff.1 (a (j + 1) _ (by simp) (fun i => ?_) k l) j j.lt_succ_self)⟩
  rw [sub_mul, mul_sub, z, (scalar_commute _ (fun _ => .all _ _) _).eq]
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {n : Type} [Fintype n] [DecidableEq n]
variable (p) in
def constantCoeffAlgHom : PS p Unit →ₐ[ℚ_[p]] ℂ_[p] := { (PowerSeries.constantCoeff : PowerSeries ℂ_[p] →+* ℂ_[p]) with commutes' := fun _ => by simp [PowerSeries.algebraMap_apply] }
variable (p) in
abbrev powerSeriesVariable : PS p Unit := PowerSeries.X
variable {α : X.Q →* Matrix n n (PS p Unit)} (f : IsIntegralResiduallyTrivial α) {y : X.Q → Matrix n n (PS p Unit)} (hy : ∀ q, α q = 1 + powerSeriesVariable p • y q)
include f hy
theorem leading_term_dualNumber_eq_lift {D E : X.Q → Matrix n n (PS p Unit)} (hD : De α D) (e : D = powerSeriesVariable p • E) {w : GeometricWordSpace X} {m δ} (h : HasLeadingTerm₃ w m δ) (d : IsHomogeneousLeadingTerm m δ) :
    ∃ U : X.I → Matrix n n (DualNumber (PS p Unit)), du (cw (ev w) α ∘ X.z) (cw (ev w) D ∘ X.z) = (TrivSqZeroExt.inl (powerSeriesVariable p ^ (m + 1)) : DualNumber (PS p Unit)) • U ∧
      (fun i => (U i).map (dualNumberMapAlgHom (constantCoeffAlgHom p))) = FreeAlgebra.lift ℚ_[p] (du (fun k => (y (X.z k)).map (constantCoeffAlgHom p)) fun k => (E (X.z k)).map (constantCoeffAlgHom p)) ∘ δ := by
  let r : X.Q →* Matrix n n (DualNumber (PS p Unit)) :=
    { toFun := fun q => matrixOfDualParts (α q) (D q)
      map_one' := by rw [map_one, show D 1 = 0 by simpa using hD.2 1 1, matrixOfDualParts_one_zero]
      map_mul' := fun a b => by rw [matrixOfDualParts_mul, map_mul, hD.2] }
  have hr : ∀ q, r q = 1 + (TrivSqZeroExt.inl (powerSeriesVariable p) : DualNumber (PS p Unit)) • matrixOfDualParts (y q) (E q) := fun q => by rw [← matrixOfDualParts_one_add_smul, ← hy, ← Pi.smul_apply, ← e]; rfl
  obtain ⟨U, u⟩ := exists_X_pow_mul_constantCoeff_eq_lift r (fun q => ⟨_, hr q⟩) (fun i => hr _) h d.2 (TrivSqZeroExt.fstHom ℚ_[p] _ _).toLinearMap (fun j a => by simp) (D := α) (fun _ _ _ => rfl) fun k l I => (f k l I).1
  obtain ⟨V, v⟩ := exists_X_pow_mul_constantCoeff_eq_lift r (fun q => ⟨_, hr q⟩) (fun i => hr _) h d.2 ((TrivSqZeroExt.sndHom _ _).restrictScalars ℚ_[p]) (fun j a => by simp [TrivSqZeroExt.inl_pow]) (D := D) (fun _ _ _ => rfl) hD.1
  refine ⟨fun i => matrixOfDualParts (U i) (V i), funext fun i => Matrix.ext fun k l => TrivSqZeroExt.ext ((u i k l).1.trans (by simp [fst_matrixOfDualParts])) ((v i k l).1.trans (by simp [fst_matrixOfDualParts, snd_matrixOfDualParts])), funext fun i => ?_⟩
  rw [show du (fun k => (y (X.z k)).map (constantCoeffAlgHom p)) (fun k => (E (X.z k)).map (constantCoeffAlgHom p)) = fun k => (matrixOfDualParts (y (X.z k)) (E (X.z k))).map (dualNumberMapAlgHom (constantCoeffAlgHom p)) from
    funext fun i => Matrix.ext fun k l => TrivSqZeroExt.ext (fst_dualNumberMapAlgHom (constantCoeffAlgHom p) (matrixOfDualParts _ _ k l)).symm (snd_dualNumberMapAlgHom (constantCoeffAlgHom p) (matrixOfDualParts _ _ k l)).symm, Function.comp_apply, ← map_freeAlgebra_lift_matrix]
  refine Matrix.ext fun k l => TrivSqZeroExt.ext ?_ ?_
  · simp only [map_apply, fst_dualNumberMapAlgHom]; exact (u i k l).2
  · simp only [map_apply, snd_dualNumberMapAlgHom]; exact (v i k l).2
theorem leading_term_eq_trace_snd_lift (ck : CupProductAlgebra) {D E : X.Q → Matrix n n (PS p Unit)} (hD : De α D) (e : D = powerSeriesVariable p • E) {w w' : GeometricWordSpace X} {m m' δ δ'} (h : HasLeadingTerm₃ w m δ) (d : IsHomogeneousLeadingTerm m δ) (h' : HasLeadingTerm₃ w' m' δ') (d' : IsHomogeneousLeadingTerm m' δ') :
    ∃ u, dF α w w' D = powerSeriesVariable p ^ (m + 1) * powerSeriesVariable p ^ (m' + 1) * (1 * u) ∧ constantCoeffAlgHom p u = (mu (FreeAlgebra.lift ℚ_[p] (du (fun k => (y (X.z k)).map (constantCoeffAlgHom p)) fun k => (E (X.z k)).map (constantCoeffAlgHom p)) ∘ δ)
      (FreeAlgebra.lift ℚ_[p] (du (fun k => (y (X.z k)).map (constantCoeffAlgHom p)) fun k => (E (X.z k)).map (constantCoeffAlgHom p)) ∘ δ')).trace.snd := by
  obtain ⟨U, u1, u2⟩ := leading_term_dualNumber_eq_lift f hy hD e h d
  obtain ⟨V, v1, v2⟩ := leading_term_dualNumber_eq_lift f hy hD e h' d'
  have un := fun i => ((ck _ n X.g).2.1 (α ∘ X.z) 0 0 fun i => (Group.isUnit _).map α).2.2.2.2.1 i (D ∘ X.z)
  have k := fun x z => (ck _ n X.g).2.1 _ x z un
  refine ⟨(cup (du (α ∘ X.z) (D ∘ X.z)) U V).snd, ?_, ?_⟩
  · rw [dF, u1, v1, (k _ 0).1.map_smul, (k 0 V).2.1.map_smul]
    simp only [smul_eq_mul, TrivSqZeroExt.inl_mul_eq_smul, TrivSqZeroExt.snd_smul]; ring
  · rw [← u2, ← v2, ← (ck _ n X.g).1, ← snd_dualNumberMapAlgHom]
    refine congrArg TrivSqZeroExt.snd (((k U V).2.2.1 _ (dualNumberMapAlgHom (constantCoeffAlgHom p)).toRingHom).symm.trans ?_)
    congr 1
    funext i
    have t0 : constantCoeffAlgHom p (powerSeriesVariable p) = 0 := PowerSeries.constantCoeff_X
    rw [Pi.one_apply, ← matrixOfDualParts_one_zero]
    refine Matrix.ext fun k l => TrivSqZeroExt.ext ((fst_dualNumberMapAlgHom _ _).trans ?_) ((snd_dualNumberMapAlgHom _ _).trans ?_)
    · change constantCoeffAlgHom p (α (X.z i) k l) = (1 : Matrix n n ℂ_[p]) k l
      simp [hy, t0, one_apply, apply_ite (constantCoeffAlgHom p)]
    · change constantCoeffAlgHom p (D (X.z i) k l) = 0
      simp [e, t0]
theorem exists_derivation_of_momentMapDerivative_eq_zero [Nonempty n] (rp : FamiliesDerivationsFromGenerators) (lk : LinearisedRelationProperties) (mo : MemOpenCone X fun k => (y (X.z k)).map (constantCoeffAlgHom p)) (ξ) (h : momentMapDerivative (fun k => (y (X.z k)).map (constantCoeffAlgHom p)) ξ = 0) :
    ∃ E, De α (powerSeriesVariable p • E) ∧ (fun k => (E (X.z k)).map (constantCoeffAlgHom p)) = ξ := by
  obtain ⟨l1, l2, -, -, l3, l4⟩ := lk _ n X.g (α.toHomUnits ∘ X.a) (α.toHomUnits ∘ X.b)
  have e : vl (α.toHomUnits ∘ X.a) (α.toHomUnits ∘ X.b) = α ∘ X.z := funext fun i => by cases i <;> rfl
  have e1 : α ∘ X.z - 1 = powerSeriesVariable p • (y ∘ X.z) := funext fun i => by simp [hy]
  have t0 : constantCoeffAlgHom p (powerSeriesVariable p) = 0 := PowerSeries.constantCoeff_X
  have inj : Function.Injective fun x : Matrix n n (PS p Unit) => powerSeriesVariable p • x := smul_right_injective _ PowerSeries.X_ne_zero
  rw [e] at l3 l4
  generalize RelationDerivative (α.toHomUnits ∘ X.a) (α.toHomUnits ∘ X.b) = L at *
  choose W hW using fun ξ k l => Ideal.mem_span_singleton'.1 ((Ideal.span_singleton_pow (powerSeriesVariable p) 2).le (l3 (Ideal.span {powerSeriesVariable p}) ξ (fun i k l =>
    Ideal.mem_span_singleton.2 ⟨y (X.z i) k l, by simp [hy]⟩) k l).1)
  have a : ∀ ξ, powerSeriesVariable p • (momentMapDerivative (y ∘ X.z) ξ + powerSeriesVariable p • of (W ξ)) = L ξ := fun ξ => by
    have b : mu (α ∘ X.z - 1) ξ + mu ξ (α ∘ X.z - 1) = powerSeriesVariable p • momentMapDerivative (y ∘ X.z) ξ := by rw [e1]; simp [momentMapDerivative, mu, Finset.smul_sum, smul_sub]
    ext1 k l
    have := hW ξ k l
    rw [b] at this
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, of_apply] at this ⊢
    linear_combination this
  obtain ⟨ζ, z1, z2⟩ := gc_lift (constantCoeffAlgHom p).toRingHom (fun c => ⟨PowerSeries.C c, PowerSeries.constantCoeff_C c⟩)
    ⟨⟨fun ξ => momentMapDerivative (y ∘ X.z) ξ + powerSeriesVariable p • of (W ξ), fun b c => inj (by simp only [smul_add (powerSeriesVariable p) (_ + _), a, l1.1])⟩, fun b c => inj (by simp only [RingHom.id_apply, smul_comm (powerSeriesVariable p) b, a, l1.2])⟩
    (momentMapDerivative fun k => (y (X.z k)).map (constantCoeffAlgHom p)) (fun ξ => (mul_eq_zero.1 (show powerSeriesVariable p * _ = 0 by rw [← l2 ξ, ← a, trace_smul]; rfl)).resolve_left PowerSeries.X_ne_zero)
    (fun ξ => by ext1 k l; simp [momentMapDerivative, mu, Matrix.sum_apply, mul_apply, t0]) (exists_momentMapDerivative_eq_of_trace_eq_zero _ mo.2) ξ h
  obtain ⟨E, ⟨b, rfl⟩, -⟩ := ((rp.2 p X Unit n α f).2.2.2.2 ζ).2 (((l4 (by rw [← ProSigmaSurfaceGroups.map_surfaceRel, X.sf.2.1, map_one])).1 ζ).1 (by rw [← a]; exact (congrArg _ z1).trans (smul_zero _)))
  refine ⟨E, ⟨fun k l I => ?_, fun u v => by simp only [Pi.smul_apply, b.2, smul_add, smul_mul_assoc, mul_smul_comm]⟩, z2⟩
  obtain ⟨_, _, _, c⟩ := (evM X Unit n (evS X)).smul_mem (powerSeriesVariable p) ((rep_and_derivation_mem_evM rp f).2 E b) k l I
  exact c.1
end
theorem ld : LogarithmConvergenceBounds → FamiliesDerivationsFromGenerators → LinearisedRelationProperties → CupProductAlgebra → GoodnessMinorCriterion → FamilyLeadingTerms := by
  intro _ rp lk ck gc p _ X n _ _ α i f h0 cg
  obtain e | _ := isEmpty_or_nonempty n
  · have a : ∀ D, IsInnerUpToScalar α D := fun D => ⟨1, 0, one_ne_zero, fun _ => Subsingleton.elim _ _⟩
    exact ⟨fun Z _ => ⟨0, Subsingleton.elim _ _⟩, fun D _ => ⟨fun _ => a _, 1, 0, 0, one_ne_zero, by simp, a _⟩⟩
  choose y0 hy0 using fun q k l => (PowerSeries.X_dvd_iff (φ := (α q - 1) k l)).2 (h0 q k l)
  obtain ⟨y, hy⟩ : ∃ y : X.Q → Matrix n n (PS p Unit), ∀ q, α q = 1 + powerSeriesVariable p • y q := ⟨fun q => of (y0 q), fun q => sub_eq_iff_eq_add'.1 (Matrix.ext (hy0 q))⟩
  have t0 : constantCoeffAlgHom p (powerSeriesVariable p) = 0 := PowerSeries.constantCoeff_X
  have t1 : powerSeriesVariable p ≠ 0 := PowerSeries.X_ne_zero
  rw [show (fun k => of fun l m => α (X.z k) l m (.single () 1)) = fun k => (y (X.z k)).map (constantCoeffAlgHom p) from funext fun k => Matrix.ext fun l m => by
    change PowerSeries.coeff 1 (α (X.z k) l m) = PowerSeries.constantCoeff (y (X.z k) l m)
    by_cases a : l = m <;> simp [hy, one_apply, a, PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul]] at cg
  refine (gc p X Unit n α f i).2 ⟨fun Z z => commutant_scalar_of_constantCoeff (Y := fun k => y (X.a k)) cg.1.2 Z fun k => smul_right_injective _ t1 ?_, ?_, ?_⟩
  · simpa [hy, mul_add, add_mul] using z (X.a k)
  · obtain ⟨ξ, m, m', δ, δ', a, b⟩ := exists_trace_snd_matrix_det_ne_zero cg
    choose E e1 e2 using fun j => exists_derivation_of_momentMapDerivative_eq_zero f hy rp lk cg.1 (ξ j) (a j).1
    choose w hw using fun j => (a j).2.1.1
    choose w' hw' using fun j => (a j).2.2.1
    choose U u using fun k j => leading_term_eq_trace_snd_lift f hy ck (e1 j) rfl (hw k) (a k).2.1 (hw' k) (a k).2.2
    simp only [e2] at u
    exact ⟨_, w, w', fun j => ⟨e1 j, False.elim⟩, det_ne_zero_of_scaled_of_map_det_ne_zero (constantCoeffAlgHom p).toRingHom (U := of U) (fun k => mul_ne_zero (pow_ne_zero _ t1) (pow_ne_zero _ t1)) (fun _ => one_ne_zero) u b⟩
  · obtain ⟨v, s, a, b⟩ := determinantDerivative_m2 cg
    have : ∀ j, ∃ (x U : X.I → Matrix n n (PS p Unit)) (c : ℕ), (∀ m k l, x m k l = 1 * (powerSeriesVariable p ^ c * U m k l) ∧ constantCoeffAlgHom p (U m k l) = v j m k l) ∧
        ((∃ k l, ∀ m, x m = single k l 1 * α (X.z m) - α (X.z m) * single k l 1) ∨ (∃ k, x = Pi.single k (α (X.z k))) ∨ ∃ w, HasLeadingTerm₃ w i 0 ∧ x = cw (ev w) α ∘ X.z) := fun j => by
      obtain ⟨k, l, c⟩ | ⟨k, c⟩ | ⟨m, c, δ, ⟨⟨w, d⟩, d'⟩, e⟩ := b j
      · refine ⟨_, fun m => single k l 1 * y (X.z m) - y (X.z m) * single k l 1, 1, fun m r t => ⟨?_, ?_⟩, .inl ⟨k, l, fun _ => rfl⟩⟩
        · simp [hy, mul_add, add_mul, mul_sub]
        · simp [c, mul_apply, single_apply, apply_ite (constantCoeffAlgHom p)]
      · refine ⟨_, Pi.single k (α (X.z k)), 0, fun m r t => ⟨by simp, ?_⟩, .inr (.inl ⟨k, rfl⟩)⟩
        by_cases e : m = k <;> simp [c, e, hy, t0, one_apply, apply_ite (constantCoeffAlgHom p)]
      · obtain ⟨U, u⟩ := exists_X_pow_mul_constantCoeff_eq_lift α (fun q => ⟨_, hy q⟩) (fun i => hy _) d d' .id (fun _ _ => rfl) (D := α) (fun _ _ _ => rfl) fun k l I => (f k l I).1
        refine ⟨_, U, m + 1, fun r k l => ⟨(u r k l).1.trans (one_mul _).symm, (u r k l).2.trans ?_⟩, .inr (.inr ⟨w, sy_zero_of_lt d d' c, rfl⟩)⟩
        rw [e, Function.comp_apply, ← map_freeAlgebra_lift_matrix]; rfl
    choose x U c u1 u2 using this
    exact ⟨x, s, det_ne_zero_of_scaled_of_map_det_ne_zero (constantCoeffAlgHom p).toRingHom (U := of fun k j => U j (s k).1 (s k).2.1 (s k).2.2) (fun _ => one_ne_zero) (fun j => pow_ne_zero (c j) t1) (fun k j => u1 j _ _ _) a, u2⟩
end ProPGrothendieck.SurfaceGroupOuterActions.B
