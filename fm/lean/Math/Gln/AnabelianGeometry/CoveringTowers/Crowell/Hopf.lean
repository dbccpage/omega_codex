import Gln.AnabelianGeometry.CoveringTowers.Crowell.Fibre
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Scalar

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Crowell

open Matrix

variable {R : Type*} [CommRing R]

private theorem trace_det_of_split {d n : ℕ} (hd : d = n + 2) {Z Y₀ : Matrix (Fin d) Unit R}
    {X U₀ : Matrix Unit (Fin d) R} {W : Matrix (Fin d) (Fin n) R} {Q : Matrix (Fin n) (Fin d) R}
    {D : Matrix (Fin d) (Fin d) R} {t b : R} (hXZ : X * Z = 0) (hXW : X * W = 0) (hQZ : Q * Z = 0)
    (hQW : Q * W = 1) (hU : U₀ * Z = 1) (hY : X * Y₀ = 1) (ht : D * Z = t • Z) (hb : X * D = b • X) :
    D.trace = t + ((Q * (D * W)).trace + b) ∧ D.det = t * ((Q * (D * W)).det * b) := by
  obtain ⟨Y, hXY, hQY⟩ : ∃ Y : Matrix (Fin d) Unit R, X * Y = 1 ∧ Q * Y = 0 :=
    ⟨Y₀ - W * Q * Y₀, by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hXW, hQW, hY]⟩
  obtain ⟨U, hUZ, hUW, hUY⟩ : ∃ U : Matrix Unit (Fin d) R, U * Z = 1 ∧ U * W = 0 ∧ U * Y = 0 :=
    ⟨U₀ - U₀ * W * Q - U₀ * Y * X, by simp [Matrix.sub_mul, Matrix.mul_assoc, hXZ, hXW, hQZ, hQW, hU, hXY, hQY]⟩
  have h₁ : fromRows U (fromRows Q X) * fromCols Z (fromCols W Y) = 1 := by
    rw [fromRows_mul_fromCols, fromRows_mul_fromCols]
    simp [hXZ, hXW, hQZ, hQW, hXY, hQY, hUZ, hUW, hUY]
  have h₂ := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp; omega))).1 h₁
  have h : fromRows U (fromRows Q X) * D * fromCols Z (fromCols W Y) =
      fromBlocks (t • 1) (U * D * fromCols W Y) 0 (fromBlocks (Q * (D * W)) (Q * D * Y) 0 (b • 1)) := by
    rw [fromRows_mul U, fromRows_mul Q, hb, fromRows_mul_fromCols, fromRows_mul_fromCols]
    simp [Matrix.mul_assoc, ht, hXZ, hXW, hQZ, hXY, hUZ]
  constructor
  · have := congrArg Matrix.trace h
    rw [trace_mul_cycle, h₂, one_mul] at this
    rw [this]
    simp [Matrix.trace]
  · rw [← det_conj_of_mul_eq_one h₁ h₂, h]
    simp

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T] {K : Crowell p T}
  {φ : Iwasawa p T →+* R}

theorem Fibre.exists_dotProduct_eq_one (F : K.Fibre φ) {x : Fin K.rank → Iwasawa p T}
    (hx : Ideal.span (Set.range x) = Iwasawa.augmentationIdeal p T) : ∃ y, y ⬝ᵥ (φ ∘ x) = 1 := by
  obtain ⟨a, ha, hu⟩ := F.exists_isUnit
  obtain ⟨y, hy : y ⬝ᵥ x = a⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hx.ge ha)
  exact ⟨hu.unit⁻¹.val • (φ ∘ y), by simp [← φ.map_dotProduct, hy]⟩

variable [IsLocalRing R]

theorem Fibre.exists_mkQ (F : K.Fibre φ) :
    ∃ Q : Matrix (Fin (K.rank - 2)) (Fin K.rank) R, ∀ v : K.cycles, Q *ᵥ (φ ∘ v.1) = F.map (K.mkQ v) := by
  obtain ⟨s, D, P, -, hP⟩ := F.exists_frame
  choose w _ hw using fun i => K.exists_dotProduct (LinearMap.proj i ∘ₗ D.toFree)
  refine ⟨P.val * (Matrix.of w).map φ, fun v => ?_⟩
  rw [hP, ← mulVec_mulVec]
  congr 1
  ext i
  rw [← φ.map_mulVec]
  exact congrArg φ ((hw i v).trans (dotProduct_comm ..)).symm

namespace ChainMap

variable {j : T →ₜ* T} (c : ChainMap K K j) {B : Matrix (Fin (K.rank - 2)) (Fin (K.rank - 2)) R}

private theorem trace_det_fibre (F : K.Fibre φ) (hφ : ∀ a, φ (Iwasawa.map p j a) = φ a)
    (hB : ∀ v, F.map (c.hom v) = B *ᵥ F.map v) :
    (c.middle.map φ).trace = φ c.top + (B.trace + φ c.bottom) ∧
      (c.middle.map φ).det = φ c.top * (B.det * φ c.bottom) := by
  obtain ⟨Q, hQ⟩ := F.exists_mkQ
  obtain ⟨y, hy⟩ := F.exists_dotProduct_eq_one K.span_param
  obtain ⟨u, hu⟩ := F.exists_dotProduct_eq_one K.span_relation
  have hx (v : K.cycles) : (φ ∘ K.param) ⬝ᵥ (φ ∘ v.1) = 0 := by
    rw [← φ.map_dotProduct, dotProduct_comm, K.mem_cycles.1 v.2, map_zero]
  have hD (v : Fin K.rank → Iwasawa p T) :
      c.middle.map φ *ᵥ (φ ∘ v) = φ ∘ (c.middle *ᵥ fun i => Iwasawa.map p j (v i)) := by
    simp only [Function.comp_def, φ.map_mulVec, hφ]
  have lift (e) (he : e ∈ Submodule.span R (Set.range F.map)) :
      ∃ w, (φ ∘ K.param) ⬝ᵥ w = 0 ∧ Q *ᵥ w = e ∧ Q *ᵥ c.middle.map φ *ᵥ w = B *ᵥ e := by
    induction he using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, rfl⟩ := K.mkQ_surjective.exists.1 h
      exact ⟨_, hx v, hQ v, by rw [← hB, c.hom_mkQ, ← hQ, hD]; rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h h' =>
      obtain ⟨⟨w, h⟩, w', h'⟩ := h, h'
      exact ⟨w + w', by simp only [dotProduct_add, mulVec_add, h, h', add_zero, and_self]⟩
    | smul r _ _ h =>
      obtain ⟨w, h⟩ := h
      exact ⟨r • w, by simp only [dotProduct_smul, mulVec_smul, h, smul_zero, and_self]⟩
  choose w hxw hQw hBw using fun k => lift (Pi.single k 1) (F.span_eq_top.ge trivial)
  obtain rfl : Q * (c.middle.map φ * (Matrix.of w)ᵀ) = B :=
    Matrix.ext fun i k => congrFun ((hBw k).trans (mulVec_single_one ..)) i
  have hz := hQ ⟨K.relation, K.sum_relation⟩
  rw [(K.mkQ_eq_zero_iff _).2 ⟨1, (one_smul ..).symm⟩, map_zero] at hz
  refine trace_det_of_split (by have := K.four_le; omega) (Z := replicateCol Unit (φ ∘ K.relation))
    (X := replicateRow Unit (φ ∘ K.param)) (Y₀ := replicateCol Unit y) (U₀ := replicateRow Unit u)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ext i k
  · exact hx ⟨K.relation, K.sum_relation⟩
  · exact hxw k
  · exact congrFun hz i
  · exact (congrFun (hQw k) i).trans (Pi.single_apply ..)
  · exact hu
  · exact (dotProduct_comm ..).trans hy
  · exact (congrFun (hD K.relation) i).trans (by simp [c.mulVec_relation])
  · exact (φ.map_vecMul c.middle K.param k).symm.trans (by simp [c.param_vecMul, hφ])

theorem trace_fibre (F : K.Fibre φ) (hφ : ∀ a, φ (Iwasawa.map p j a) = φ a)
    (hB : ∀ v, F.map (c.hom v) = B *ᵥ F.map v) : B.trace = φ (c.middle.trace - c.bottom - c.top) := by
  rw [map_sub, map_sub, AddMonoidHom.map_trace, (c.trace_det_fibre F hφ hB).1]
  ring

theorem det_fibre (F : K.Fibre φ) (hφ : ∀ a, φ (Iwasawa.map p j a) = φ a)
    (hB : ∀ v, F.map (c.hom v) = B *ᵥ F.map v) : B.det * φ (c.bottom * c.top) = φ c.middle.det := by
  rw [map_mul, φ.map_det, φ.mapMatrix_apply, (c.trace_det_fibre F hφ hB).2]
  ring

theorem trace_eq (hj : ∀ x, j x = x) {f : Module.End (Iwasawa p T) K.module} (hf : ∀ v, c.hom v = f v) :
    K.trace f = c.middle.trace - c.bottom - c.top := by
  have := K.isFree
  have hi := IsFractionRing.injective (Iwasawa p T) (FractionRing (Iwasawa p T))
  obtain ⟨F⟩ := K.nonempty_fibre_of_injective hi
  apply hi
  rw [← F.trace_matrix]
  exact c.trace_fibre F (fun a => by rw [Iwasawa.map_eq_self hj]) fun v => by rw [hf, F.map_apply]

theorem det_mul (hj : ∀ x, j x = x) {f : Module.End (Iwasawa p T) K.module} (hf : ∀ v, c.hom v = f v) :
    K.det f * (c.bottom * c.top) = c.middle.det := by
  have := K.isFree
  have hi := IsFractionRing.injective (Iwasawa p T) (FractionRing (Iwasawa p T))
  obtain ⟨F⟩ := K.nonempty_fibre_of_injective hi
  apply hi
  rw [map_mul, ← F.det_matrix]
  exact c.det_fibre F (fun a => by rw [Iwasawa.map_eq_self hj]) fun v => by rw [hf, F.map_apply]

end ChainMap

theorem exists_chainMap_augmentation (f : Module.End (Iwasawa p T) K.module) :
    ∃ c : ChainMap K K (.id T), (∀ v, c.hom v = f v) ∧ Iwasawa.augmentation p T c.bottom = K.scalarHom f ∧
      c.middle.map (Iwasawa.augmentation p T) = K.scalarHom f • 1 ∧
      Iwasawa.augmentation p T c.top = K.scalarHom f := by
  have ho := isOpen_range_of_surjective (j := .id T) Function.surjective_id
  obtain ⟨c, hc⟩ := (isSemilinear_linearMap f).exists_chainMap ho
  have hb : Iwasawa.augmentation p T c.bottom = K.scalarHom f := by rw [← c.scalar_hom ho, hc]; rfl
  refine ⟨c, congrFun hc, hb, by rw [c.map_augmentation_middle, hb, toMatrix_id], ?_⟩
  simpa [toMatrix_id, hb, mul_nonsing_inv _ K.isUnit_det_form] using
    congrArg (fun A => (A * K.form⁻¹ : Matrix (Fin K.rank) _ _) ⟨3, K.four_le⟩ ⟨3, K.four_le⟩)
      c.augmentation_top_smul

theorem augmentation_trace (f : Module.End (Iwasawa p T) K.module) :
    Iwasawa.augmentation p T (K.trace f) = (K.rank - 2 : ℕ) * K.scalarHom f := by
  obtain ⟨c, hc, hb, hm, ht⟩ := exists_chainMap_augmentation f
  rw [c.trace_eq (fun _ => rfl) hc, map_sub, map_sub, AddMonoidHom.map_trace, hb, hm, ht,
    Nat.cast_sub (le_trans (by decide) K.four_le), trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  ring

end MainClauses.AnabelianReciprocity.Tower.Crowell
