import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.EndDefs
noncomputable section
open scoped Classical
open Matrix
namespace ArtinAllFields.Cx.Lc
open Ch
variable {p n : ℕ} {K A A' : Type} [Field K] [NumberField K] [CommRing A] [CommRing A'] (X : Side p K) (T : Set (Pl K)) (v : Pl K) (b : Bool)

section ring
variable (w w' : Fin n → A) (m : GL (Fin n) A × GL (Fin 1) A) (i j : Fin n)

@[simp] theorem levi_cc : (levi m).val i.castSucc j.castSucc = m.1.val i j := by simp [levi, blocks]
@[simp] theorem levi_cl : (levi m).val i.castSucc (.last n) = 0 := by simp [levi, blocks]
@[simp] theorem levi_lc : (levi m).val (.last n) j.castSucc = 0 := by simp [levi, blocks]
@[simp] theorem levi_last_last : (levi m).val (.last n) (.last n) = m.2.val 0 0 := by simp [levi, blocks]
@[simp] theorem rad_cc : (rad b w).val i.castSucc j.castSucc = if i = j then 1 else 0 := by cases b <;> simp [rad, radMat, blocks, one_apply]
@[simp] theorem rad_cl : (rad b w).val i.castSucc (.last n) = if b then w i else 0 := by cases b <;> simp [rad, radMat, blocks]
@[simp] theorem rad_lc : (rad b w).val (.last n) j.castSucc = if b then 0 else w j := by cases b <;> simp [rad, radMat, blocks]
@[simp] theorem rad_last_last : (rad b w).val (.last n) (.last n) = 1 := by cases b <;> simp [rad, radMat, blocks]

theorem block_ext {g h : GL (Fin (n + 1)) A} (cc : ∀ i j : Fin n, g.val i.castSucc j.castSucc = h.val i.castSucc j.castSucc)
    (cl : ∀ i : Fin n, g.val i.castSucc (.last n) = h.val i.castSucc (.last n)) (lc : ∀ j : Fin n, g.val (.last n) j.castSucc = h.val (.last n) j.castSucc)
    (ll : g.val (.last n) (.last n) = h.val (.last n) (.last n)) : g = h :=
  Units.ext (Matrix.ext (Fin.lastCases (Fin.lastCases ll lc) fun i => Fin.lastCases (cl i) (cc i)))

theorem rad_add : rad b (w + w') = rad b w * rad b w' := Units.ext (radMat_mul b w w').symm
@[simp] theorem rad_zero : rad b (0 : Fin n → A) = 1 := Units.ext (radMat_zero b)
theorem rad_neg : rad b (-w) = (rad b w)⁻¹ := Units.ext rfl
theorem map_levi (f : A →+* A') : (levi m).map f = levi (m.1.map f, m.2.map f) := by apply block_ext <;> simp
theorem map_rad (f : A →+* A') : (rad b w).map f = rad b (f ∘ w) := by cases b <;> apply block_ext <;> simp

theorem inverseTranspose_levi₂ : inverseTranspose₇ (levi m) = levi (inverseTranspose₇ m.1, inverseTranspose₇ m.2) := by
  apply block_ext <;> simp [val_inverseTranspose, -coe_units_inv, ← map_inv]

theorem inverseTranspose_rad : inverseTranspose₇ (rad b w) = rad (!b) (-w) := by cases b <;> apply block_ext <;> simp [val_inverseTranspose, ← rad_neg, eq_comm]
theorem det_levi : (levi m).det = m.1.det * m.2.det := Units.ext (by simp [levi, blocks])
@[simp] theorem det_rad : (rad b w).det = 1 := Units.ext (by cases b <;> simp [rad, radMat, blocks])

theorem inv_mul_one (g : GL (Fin 1) A) : g⁻¹.val 0 0 * g.val 0 0 = 1 := by
  simpa only [mul_apply, Fin.sum_univ_one, one_apply_eq] using congrFun₂ g.inv_mul 0 0

def radAct : Matrix (Fin n) (Fin n) A := if b then m.2⁻¹.val 0 0 • m.1.val else m.2.val 0 0 • m.1⁻¹.valᵀ

theorem levi_mul_rad : levi m * rad b w = rad b (radAct b m *ᵥ w) * levi m := by
  cases b
  · have : (radAct false m *ᵥ w) ᵥ* m.1.val = m.2.val 0 0 • w := by simp [radAct, smul_mulVec, smul_vecMul, mulVec_transpose]
    apply block_ext <;> simp [mul_apply, Fin.sum_univ_castSucc]
    exact congrFun this.symm
  · have e (i) : (m.1.val *ᵥ w) i = (radAct true m *ᵥ w) i * m.2.val 0 0 := by
      rw [radAct, if_pos rfl, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_right_comm, inv_mul_one, one_mul]
    apply block_ext <;> simp [mul_apply, Fin.sum_univ_castSucc]
    exact e

theorem rad_injective : Function.Injective (rad b : (Fin n → A) → _) := fun w w' h => by
  cases b <;> simpa [GeneralLinearGroup.ext_iff, Fin.forall_fin_succ', funext_iff] using h

@[simp] theorem split_eq : split b (rad b w * levi m) = (w, m) := by
  have h : _ = rad b (split b (rad b w * levi m)).1 * levi (split b (rad b w * levi m)).2 :=
    Classical.epsilon_spec (p := fun x : _ × _ => rad b w * levi m = rad b x.1 * levi x.2) ⟨(w, m), rfl⟩
  generalize split b (rad b w * levi m) = x at h
  have e := (GeneralLinearGroup.ext_iff _ _).1 h
  obtain rfl : m = x.2 := by
    ext i j
    · cases b <;> simpa [mul_apply, Fin.sum_univ_castSucc] using e i.castSucc j.castSucc
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      cases b <;> simpa [mul_apply, Fin.sum_univ_castSucc] using e (.last n) (.last n)
  rw [rad_injective b (mul_right_cancel h)]

@[simp] theorem split_rad : split b (rad b w) = (w, 1) := by rw [← split_eq b, map_one, mul_one]
@[simp] theorem split_levi : split b (levi m) = (0, m) := by rw [← split_eq b, rad_zero, one_mul]

theorem rad_levi_mul (m') : rad b w * levi m * (rad b w' * levi m') = rad b (w + radAct b m *ᵥ w') * levi (m * m') := by
  rw [mul_assoc, ← mul_assoc (levi m), levi_mul_rad, rad_add, map_mul]; simp only [mul_assoc]

theorem split_mul_rad : split b (rad b w * levi m * rad b w') = (w + radAct b m *ᵥ w', m) := by
  rw [mul_assoc, levi_mul_rad, ← mul_assoc, ← rad_add, split_eq]

theorem exists_rad_levi_iff {g : GL (Fin (n + 1)) A} :
    (∃ w m, g = rad b w * levi m) ↔ ∀ i : Fin n, (if b then g.val (.last n) i.castSucc else g.val i.castSucc (.last n)) = 0 := by
  refine ⟨by rintro ⟨w, m, rfl⟩; cases b <;> simp [mul_apply, Fin.sum_univ_castSucc], fun h => ?_⟩
  have : g.val.det = g.val (.last n) (.last n) * (g.val.submatrix Fin.castSucc Fin.castSucc).det := by
    cases b <;> simp at h
    · simp [det_succ_column g.val (.last n), Fin.sum_univ_castSucc, h]
    · simp [det_succ_row g.val (.last n), Fin.sum_univ_castSucc, h]
  obtain ⟨⟨u, hu⟩, ha⟩ := IsUnit.mul_iff.1 (this ▸ isUnits_det_units g)
  obtain ⟨a, ha⟩ := (isUnit_iff_isUnit_det _).2 ha
  cases b <;> simp at h
  · refine ⟨_, (a, GeneralLinearGroup.scalar _ u), .trans ?_ (levi_mul_rad _ (fun i => u⁻¹.val * g.val (.last n) i.castSucc) _)⟩
    apply block_ext <;> simp [mul_apply, Fin.sum_univ_castSucc, h, ha, ← hu]
  · refine ⟨fun i => g.val i.castSucc (.last n) * u⁻¹.val, (a, GeneralLinearGroup.scalar _ u), ?_⟩
    apply block_ext <;> simp [mul_apply, Fin.sum_univ_castSucc, h, ha, ← hu]

variable [TopologicalSpace A] [IsTopologicalRing A]

@[fun_prop] theorem continuous_levi : Continuous (levi : _ → GL (Fin (n + 1)) A) :=
  continuous_of_val (((Units.continuous_val.comp continuous_fst).matrix_fromBlocks continuous_const continuous_const
    (Units.continuous_val.comp continuous_snd)).matrix_reindex finSumFinEquiv finSumFinEquiv)

@[fun_prop] theorem continuous_rad : Continuous (rad b : _ → GL (Fin (n + 1)) A) := by
  have : Continuous fun w : Fin n → A => (rad b w).val := continuous_matrix (by
    cases b <;> simp [Fin.forall_fin_succ', continuous_const, continuous_apply])
  exact Units.continuous_iff.2 ⟨this, this.comp continuous_neg⟩
end ring

section adelic
variable (w : Fin n → Af K) (m : GA K n × GA K 1)

@[simp] theorem evalGL_levi : evG v (levi m) = levi (evG v m.1, evG v m.2) := map_levi ..
@[simp] theorem evalGL_rad : evG v (rad b w) = rad b (ev v ∘ w) := map_rad ..

theorem ev_idem_smul : ev v ∘ (idem T • w) = if v ∈ T then ev v ∘ w else 0 := by
  split_ifs with h <;> funext i <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, h]

theorem part_levi : part T (levi m) = levi (part T m.1, part T m.2) := ga_ext fun v => by by_cases v ∈ T <;> simp [*, Prod.mk_one_one]
theorem part_rad : part T (rad b w) = rad b (idem T • w) := ga_ext fun v => by by_cases v ∈ T <;> simp [*, ev_idem_smul]
theorem nat_levi : X.nat (levi m) = levi (X.nat m.1, X.nat m.2) := ga_ext fun v => by by_cases v ∈ X.P <;> simp [*, inverseTranspose_levi₂]

theorem nat_rad : X.nat (rad b w) = part X.P (rad (!b) (-w)) * part X.Pᶜ (rad b w) :=
  ga_ext fun v => by by_cases v ∈ X.P <;> simp [*, inverseTranspose_rad, rad_neg]

theorem rat_levi (m : GeneralLinearOver K n × GeneralLinearOver K 1) : rat (levi m) = levi (rat m.1, rat m.2) := map_levi ..
theorem rat_rad (w : Fin n → K) : rat (rad b w) = rad b (algebraMap K (Af K) ∘ w) := map_rad ..
theorem emb_levi (m : GeneralLinearOver K n × GeneralLinearOver K 1) : X.emb (levi m) = levi (X.emb m.1, X.emb m.2) := by simp [Side.emb, rat_levi, nat_levi]
theorem emb_rad (w : Fin n → K) : X.emb (rad b w) = X.nat (rad b (algebraMap K (Af K) ∘ w)) := congrArg X.nat (rat_rad b w)
theorem cls_levi : X.cls (levi m) = X.cls m.1 * X.cls m.2 := by simp [Side.cls, nat_levi, det_levi]
@[simp] theorem cls_rad : X.cls (rad b w) = 1 := idele_ext fun v => by simp
end adelic

theorem mem_par {F : CoordSubspace K n} {γ : GeneralLinearOver K n} : γ ∈ par F ↔ ∀ x ∈ F, γ.val *ᵥ x ∈ F :=
  ⟨fun h => Submodule.map_le_iff_le_comap.1 (le_of_eq h), fun h => Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 h)
    (Submodule.equivMapOfInjective γ.val.mulVecLin (mulVec_injective_of_isUnit γ.isUnit) F).finrank_eq.symm⟩

theorem mem_endSub {x : Fin (n + 1) → K} : x ∈ endSub n K b ↔ if b then x (.last n) = 0 else ∀ i : Fin n, x i.castSucc = 0 := by
  change (∀ i : Fin (n + 1), i.1 ∉ endType n b → x i = 0) ↔ _
  rw [Fin.forall_fin_succ']
  have h (i : Fin n) : i.1 ≠ n ∧ ¬ n ≤ i.1 := by omega
  cases b <;> simp [endType, h]

theorem mem_par_end {γ : GeneralLinearOver K (n + 1)} : γ ∈ par (endSub n K b) ↔ ∃ w m, γ = rad b w * levi m := by
  simp only [exists_rad_levi_iff, mem_par, mem_endSub]
  cases b <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
    refine ⟨fun h i => ?_, fun h x hx => by simp [mulVec, dotProduct, Fin.sum_univ_castSucc, h, hx]⟩
  · simpa using h (Pi.single (.last n) 1) (by simp) i
  · simpa using h (Pi.single i.castSucc 1) (by simp)

theorem rad_mem_par (w : Fin n → K) : rad b w ∈ par (endSub n K b) := (mem_par_end b).2 ⟨w, 1, by simp⟩
theorem levi_mem_par (m : GeneralLinearOver K n × GeneralLinearOver K 1) : levi m ∈ par (endSub n K b) := (mem_par_end b).2 ⟨0, m, by simp⟩

theorem split_spec {b} {γ : GeneralLinearOver K (n + 1)} (h : γ ∈ par (endSub n K b)) : rad b (split b γ).1 * levi (split b γ).2 = γ := by
  obtain ⟨w, m, rfl⟩ := (mem_par_end b).1 h; simp

theorem split_mul_snd {b} {γ δ : GeneralLinearOver K (n + 1)} (h : γ ∈ par (endSub n K b)) (h' : δ ∈ par (endSub n K b)) :
    (split b (γ * δ)).2 = (split b γ).2 * (split b δ).2 := by
  obtain ⟨w, m, rfl⟩ := (mem_par_end b).1 h
  obtain ⟨w', m', rfl⟩ := (mem_par_end b).1 h'
  simp only [rad_levi_mul, split_eq]

theorem toPar_mem (F : CoordSubspace K n) (g : GeneralLinearOver K n) : toPar F g ∈ par F := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (par F) g⁻¹
  simp [toPar, e]

theorem toPar_mul {F : CoordSubspace K n} {γ : GeneralLinearOver K n} (h : γ ∈ par F) (g : GeneralLinearOver K n) : toPar F (γ * g) = γ * toPar F g := by
  rw [toPar, toPar, mul_assoc, (QuotientGroup.eq (a := (γ * g)⁻¹) (b := g⁻¹)).2 (by simpa using h)]

end ArtinAllFields.Cx.Lc
