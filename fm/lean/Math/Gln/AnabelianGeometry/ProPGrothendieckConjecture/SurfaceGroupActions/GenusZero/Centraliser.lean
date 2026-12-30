import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.ConjugationInvariance

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix ProPGrothendieck.SurfaceGroupOuterActions.B TrivSqZeroExt
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : ℕ}
def loopProductFamily {G : Type} [Group G] (M : Fin k ⊕ Fin k → G) : Option (Fin k) → G
  | none => (List.ofFn fun c => M (.inl c)).prod⁻¹
  | some c => (M (.inr c))⁻¹ * M (.inl c) * M (.inr c)
theorem loopProductFamily_map {G H : Type} [Group G] [Group H] (φ : G →* H) (M : Fin k ⊕ Fin k → G) (c) : loopProductFamily (fun i => φ (M i)) c = φ (loopProductFamily M c) := by
  cases c <;> simp [loopProductFamily, map_list_prod, Function.comp_def]
theorem loopProductFamily_conj {G : Type} [Group G] (P : G) (Q M : Fin k ⊕ Fin k → G) (h : ∀ c, Q (.inl c) = P) (c) :
    loopProductFamily (fun i => P * M i * (Q i)⁻¹) c = c.elim P (Q ∘ .inr) * loopProductFamily M c * (c.elim P (Q ∘ .inr))⁻¹ := by
  cases c with
  | none => simpa [loopProductFamily, h] using loopProductFamily_map (MulAut.conj P).toMonoidHom M none
  | some c => simp [loopProductFamily, h, mul_assoc]
theorem loopProductFamily_units_val {R : Type} [MonoidWithZero R] (M : Fin k ⊕ Fin k → Rˣ) (c) : lp (fun i => (M i : R)) c = (loopProductFamily M c).1 := by
  cases c with
  | none => simp only [lp, loopProductFamily, ← Ring.inverse_unit]; congr 1; exact .symm ((map_list_prod (Units.coeHom R) _).trans (by rw [List.map_ofFn]; rfl))
  | some c => simp [lp, loopProductFamily]
variable {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] (r x y : Fin k ⊕ Fin k → Matrix n n A) (hr : ∀ i, IsUnit (r i))
def blockMatrixUnit (i : Fin k ⊕ Fin k) : (Matrix (Fin 3) (Fin 3) (Matrix n n A))ˣ := (upperTriangularThree_isUnit_and_inverse (hr i) (x i) (y i) 0).1.unit
theorem cz_eq_sum_trace_loopProductFamily {T : _ → (Matrix (Fin 3) (Fin 3) (Matrix n n A))ˣ} {s : _ → (Matrix n n A)ˣ} (h : ∀ i, T i = upperTriangularThree (r i) (x i) (y i) 0) (h' : ∀ i, s i = r i) :
    cz r x y = ∑ c, ((loopProductFamily T c).1 0 2 * (loopProductFamily s c)⁻¹.1).trace := by
  simp only [← Ring.inverse_unit, ← loopProductFamily_units_val, h, h']; rfl
include hr
theorem exists_bilinear_eq_cz : ∃ W : _ →ₗ[A] _ →ₗ[A] A, ∀ x y, cz r x y = W x y := by
  let S : Subgroup ((Fin k ⊕ Fin k → Matrix n n A) × (Fin k ⊕ Fin k → Matrix n n A) → (Matrix (Fin 3) (Fin 3) (Matrix n n A))ˣ) :=
    ⟨⟨⟨{Q | IsCupProductMatrixForm (fun x y => Q (x, y)) ∧ IsCupProductMatrixForm fun x y => Q⁻¹ (x, y)}, fun a b => ⟨triangular_bilinear_mul a.1 b.1, triangular_bilinear_mul b.2 a.2⟩⟩,
      triangular_bilinear_list_prod _ (triangular_bilinear_commutatorFactor r hr) [], triangular_bilinear_list_prod _ (triangular_bilinear_commutatorFactor r hr) []⟩, fun a => ⟨a.2, a.1⟩⟩
  let T : _ → S := fun i => ⟨fun t => blockMatrixUnit r t.1 t.2 hr i, triangular_bilinear_generator r i, by simp only [Pi.inv_apply, ← Ring.inverse_unit]; exact triangular_bilinear_inverse r i (hr i)⟩
  choose _ _ _ W e using fun c => (loopProductFamily T c).2.1
  refine ⟨∑ c, (W c).compr₂ (traceLinearMap n A A ∘ₗ .mulRight A (loopProductFamily (fun i => (hr i).unit) c)⁻¹.1), fun x y => ?_⟩
  rw [cz_eq_sum_trace_loopProductFamily r x y (T := fun i => ((Pi.evalMonoidHom _ (x, y)).comp S.subtype) (T i)) (fun _ => rfl) fun i => (hr i).unit_spec]
  simp only [loopProductFamily_map, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun c _ => congrArg (fun M : Matrix (Fin 3) (Fin 3) (Matrix n n A) => trace (M 0 2 * (loopProductFamily (fun i => (hr i).unit) c)⁻¹.1)) (e c x y)
theorem cz_map₃ {B : Type} [CommRing B] (f : A →+* B) : cz (fun i => (r i).map f) (fun i => (x i).map f) (fun i => (y i).map f) = f (cz r x y) := by
  rw [cz_eq_sum_trace_loopProductFamily r x y (T := blockMatrixUnit r x y hr) (fun _ => rfl) fun i => (hr i).unit_spec]
  refine .trans (cz_eq_sum_trace_loopProductFamily _ _ _ (T := fun i => Units.map f.mapMatrix.mapMatrix.toMonoidHom (blockMatrixUnit r x y hr i))
    (s := fun i => Units.map f.mapMatrix.toMonoidHom (hr i).unit) (fun _ => by
      ext i j : 1; fin_cases i <;> fin_cases j <;> first | rfl | exact Matrix.map_zero f (map_zero f)) fun _ => rfl) ?_
  simp only [loopProductFamily_map, map_sum, ← map_inv]
  exact Finset.sum_congr rfl fun c _ => .symm ((AddMonoidHom.map_trace f _).trans (congrArg trace (map_mul f.mapMatrix _ _)))
theorem cz_conj₂ (P : (Matrix n n A)ˣ) (Q : _ → (Matrix n n A)ˣ) (h : ∀ c, Q (.inl c) = P) :
    cz (fun i => P.1 * r i * (Q i)⁻¹.1) (fun i => P.1 * x i * (Q i)⁻¹.1) (fun i => P.1 * y i * (Q i)⁻¹.1) = cz r x y := by
  let d := Units.map (scalar (Fin 3) : Matrix n n A →+* _).toMonoidHom
  have e : ∀ (u v : (Matrix n n A)ˣ) M i j, (d u * M * (d v)⁻¹).1 i j = u.1 * M.1 i j * v⁻¹.1 := fun u v M i j => by simp [d, ← map_inv, -coe_units_inv]
  rw [cz_eq_sum_trace_loopProductFamily r x y (T := blockMatrixUnit r x y hr) (fun _ => rfl) fun i => (hr i).unit_spec]
  refine .trans (cz_eq_sum_trace_loopProductFamily _ _ _ (T := fun i => d P * blockMatrixUnit r x y hr i * (d (Q i))⁻¹)
    (s := fun i => P * (hr i).unit * (Q i)⁻¹) (fun _ => by
      ext i j : 1; rw [e]; fin_cases i <;> fin_cases j <;> first | rfl | exact (congrArg (· * _) (mul_zero _)).trans (zero_mul _)) fun _ => rfl) (Finset.sum_congr rfl fun c _ => ?_)
  rw [loopProductFamily_conj _ _ _ h, loopProductFamily_conj _ (fun i => d (Q i)) _ (fun c => congrArg d (h c)), show c.elim (d P) _ = d (c.elim P (Q ∘ .inr)) by cases c <;> rfl, e]
  simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  rw [trace_mul_comm]; simp only [mul_assoc, Units.inv_mul, mul_one]
theorem isLinearMap_snd_cz_dualNumber : IsLinearMap A fun t : Fin 3 → Fin k ⊕ Fin k → Matrix n n A => (cz (du r (t 0)) (du x (t 1)) (du y (t 2))).snd := by
  have g : ∀ t t' : Fin 3 → Fin k ⊕ Fin k → Matrix n n A, ∃ z : A × A, ∀ a b : A, (fun t : Fin 3 → _ => (cz (du r (t 0)) (du x (t 1)) (du y (t 2))).snd) (a • t + b • t') = a * z.1 + b * z.2 := fun t t' => by
    let P : Fin 3 → Fin k ⊕ Fin k → Matrix n n (A × A) := fun j i => .of fun k l => (t j i k l, t' j i k l)
    refine ⟨(cz (trivSqZeroExtMatrixFamily _ r (P 0)) (trivSqZeroExtMatrixFamily _ x (P 1)) (trivSqZeroExtMatrixFamily _ y (P 2))).snd, fun a b => ?_⟩
    have e : ∀ s j, du s ((a • t + b • t') j) = fun i => (trivSqZeroExtMatrixFamily _ s (P j) i).map (TrivSqZeroExt.map (a • LinearMap.fst A A A + b • LinearMap.snd A A A)).toRingHom := fun s j => by
      funext i; ext <;> simp [trivSqZeroExtMatrixFamily, du, P] <;> rfl
    simp only [e]
    rw [cz_map₃ (trivSqZeroExtMatrixFamily _ r (P 0)) _ _ fun i => isUnit_of_isUnit_map_fst _ (hr i)]; simp
  refine ⟨fun t t' => ?_, fun c t => ?_⟩
  · obtain ⟨z, e⟩ := g t t'
    simpa only [one_smul, zero_smul, add_zero, zero_add] using (e 1 1).trans (.trans (by ring) (congrArg₂ (· + ·) (e 1 0) (e 0 1)).symm)
  · obtain ⟨z, e⟩ := g t t
    simpa only [one_smul, zero_smul, add_zero, smul_eq_mul] using (e c 0).trans (.trans (by ring) (congrArg (c * ·) (e 1 0)).symm)
theorem snd_eq_zero_of_inner_derivation (Z) (W : Fin k ⊕ Fin k → _) (h : ∀ c, W (.inl c) = Z) :
    (cz (du r fun i => Z * r i - r i * W i) (du x fun i => Z * x i - x i * W i) (du y fun i => Z * y i - y i * W i)).snd = 0 := by
  have ee : (DualNumber.eps : DualNumber A) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  let f : Matrix n n A →+* Matrix n n (DualNumber A) := (inlHom A A).mapMatrix
  let P : Matrix n n A → (Matrix n n (DualNumber A))ˣ := fun Z => ⟨1 + (DualNumber.eps : DualNumber A) • f Z, 1 - (DualNumber.eps : DualNumber A) • f Z,
    by simp only [mul_sub, add_mul, one_mul, mul_one, smul_mul_smul_comm, ee, zero_smul]; abel, by simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, ee, zero_smul]; abel⟩
  have hc : ∀ s : Fin k ⊕ Fin k → Matrix n n A, (du s fun i => Z * s i - s i * W i) = fun i => (P Z).1 * f (s i) * (P (W i))⁻¹.1 := fun s => by
    rw [du_eq_map_inlHom_add_eps_smul]; funext i
    show f _ + _ • f _ = _
    simp only [P, Units.inv_mk, map_sub, map_mul, add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, ee, zero_smul, add_zero]
    abel
  rw [hc, hc, hc, cz_conj₂ _ _ _ (fun i => (hr i).map f) _ (fun i => P (W i)) fun c => congrArg P (h c)]
  exact congrArg snd (cz_map₃ r x y hr (inlHom A A))
omit hr in
theorem genusZero_CZ_holds : CornerAlgebra := by
  intro A n _ _ _ k r x y hr
  obtain ⟨W, e⟩ := exists_bilinear_eq_cz r hr
  refine ⟨⟨by simp [e], by simp [e]⟩, ⟨by simp [e], by simp [e]⟩, fun _ _ => cz_map₃ r x y hr, isLinearMap_snd_cz_dualNumber r x y hr, snd_eq_zero_of_inner_derivation r x y hr, fun h => ?_⟩
  have : ∀ (x y : _ → Matrix n n A), cz r x y = ∑ c, (lp (fun i => upperTriangularThree (r i) (x i) (y i) 0) c 0 2 * Ring.inverse (lp r c)).trace := fun _ _ => rfl
  simp only [this, Fintype.sum_option, lp, (h _).1, (upperTriangularThree_isUnit_and_inverse isUnit_one _ _ _).2, upperTriangularThree_mul, Ring.inverse_one, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  rw [add_left_comm, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  rw [← trace_add, one_mul, mul_one, ← add_mul]
  congr 2
  simp only [upperTriangularThree, (h c).2.2, Ring.lie_def, Pi.zero_apply, of_apply, cons_val', cons_val, cons_val_zero, cons_val_fin_one]
  noncomm_ring
end ProPGrothendieck.SurfaceGroupOuterActions.K
