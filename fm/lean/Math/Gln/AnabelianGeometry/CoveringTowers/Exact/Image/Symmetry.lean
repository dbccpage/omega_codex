import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Adjoint
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Averaging
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Symplectic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open Matrix PowerSeries First.ScalarLevel

namespace Symmetry

variable {ι R F L H : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Field L] [Group H]

variable (ι R) in
theorem exists_trace_mul_eq_one [Nontrivial ι] :
    ∃ x y : Matrix ι ι R, x.trace = 0 ∧ y.trace = 0 ∧ (x * y).trace = 1 := by
  obtain ⟨i, j, h⟩ := exists_pair_ne ι
  exact ⟨single i j 1, single j i 1, by simp [h], by simp [h.symm], by simp⟩

def tracelessPart (hι : (Fintype.card ι : L) ≠ 0) : Matrix ι ι L →ₗ[L] traceless ι L :=
  (LinearMap.id - ((Fintype.card ι : L)⁻¹ • traceLinearMap ι L L).smulRight 1).codRestrict _ fun x => by
    simp [mul_right_comm _ x.trace, hι]

theorem coe_tracelessPart (hι : (Fintype.card ι : L) ≠ 0) (x : Matrix ι ι L) :
    (tracelessPart hι x).1 = x - ((Fintype.card ι : L)⁻¹ * x.trace) • 1 := rfl

theorem tracelessPart_eq (hι : (Fintype.card ι : L) ≠ 0) {x : Matrix ι ι L} (hx : x.trace = 0) :
    tracelessPart hι x = ⟨x, hx⟩ :=
  Subtype.ext (by simp [coe_tracelessPart, hx])

theorem eq_zero_of_trace_mul (hι : (Fintype.card ι : L) ≠ 0) {x : Matrix ι ι L} (hx : x.trace = 0)
    (h : ∀ y : Matrix ι ι L, y.trace = 0 → (x * y).trace = 0) : x = 0 :=
  ext_iff_trace_mul_right.2 fun y => by
    simpa [coe_tracelessPart, mul_sub, hx] using h _ (tracelessPart hι y).2

variable (ι R) in
def traceForm : LinearMap.BilinForm R (traceless ι R) :=
  LinearMap.BilinForm.restrict ((LinearMap.mul R _).compr₂ (traceLinearMap ι R R)) _

theorem traceForm_apply (x y : traceless ι R) : traceForm ι R x y = (x.1 * y.1).trace := rfl

theorem traceForm_adjoint (σ : H →* Matrix ι ι R) (e : H) (x y : traceless ι R) :
    traceForm ι R (adjoint σ e x) (adjoint σ e y) = traceForm ι R x y := by
  rw [traceForm_apply, traceForm_apply, ← trace_conj σ e (x.1 * y.1)]
  simp only [coe_adjoint, mul_assoc]
  rw [← mul_assoc (σ e⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]

section Schur

variable {V : Type} [AddCommGroup V] [Module L V] {r r' : H →* Module.End L V} {D : Subgroup H}
  (h : Submodule.span L (r '' D) = ⊤)
include h

theorem exists_form_eq_mul [FiniteDimensional L V] {B B' : LinearMap.BilinForm L V} (hn : B.Nondegenerate)
    (hB : ∀ e x y, B (r e x) (r e y) = B x y) (hB' : ∀ e ∈ D, ∀ x y, B' (r e x) (r e y) = B' x y) :
    ∃ c, ∀ x y, B' x y = c * B x y := by
  obtain ⟨c, hc⟩ := Burnside.exists_eq_smul_one h (a := B'.symmCompOfNondegenerate B hn) <|
    Set.forall_mem_image.2 fun e he => LinearMap.ext fun x => sub_eq_zero.1 <| hn.1 _ <|
      (Representation.apply_bijective r e).2.forall.2 fun y => by simp [hB, hB' e he]
  exact ⟨c, fun x y => by rw [← B'.symmCompOfNondegenerate_left_apply hn, hc]; simp⟩

theorem exists_apply_eq_smul [hD : D.Normal] (θ : V ≃ₗ[L] V) (hθ : ∀ e ∈ D, ∀ x, θ (r e x) = r' e (θ x))
    (e : H) : ∃ c : L, ∀ x, θ (r e x) = c • r' e (θ x) := by
  have key (r : H →* Module.End L V) (d : H) (x : V) : r (e * d * e⁻¹) (r e x) = r e (r d x) := by
    rw [← Module.End.mul_apply, ← r.map_mul, inv_mul_cancel_right, r.map_mul, Module.End.mul_apply]
  rw [Set.image_eq_range] at h
  refine (Burnside.exists_eq_smul_of_intertwines h (y := fun d => r' (e * d.1 * e⁻¹))
    (u := r' e ∘ₗ θ.toLinearMap) (a := θ.toLinearMap ∘ₗ r e) ?_ (fun d => ?_) fun d => ?_).imp
      fun c hc x => LinearMap.congr_fun hc x
  · exact (Module.End.isUnit_iff _).2 ((Representation.apply_bijective r' e).comp θ.bijective)
  all_goals
    ext x
    simp only [Module.End.mul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  · rw [hθ d.1 d.2, key]
  · rw [← hθ _ (hD.conj_mem d.1 d.2 e), key]

end Schur

structure IsSimilitude (σ σ' : H →* Matrix ι ι R) (θ : Module.End R (Matrix ι ι R)) : Prop where
  apply_one : θ 1 = 0
  form : ∃ c, ∀ x y : Matrix ι ι R, x.trace = 0 → y.trace = 0 → (θ x * θ y).trace = c * (x * y).trace
  conj : ∀ e, ∃ ε : ℤˣ, ∀ x, θ (σ e * x * σ e⁻¹) = (ε : ℤ) • (σ' e * θ x * σ' e⁻¹)

theorem exists_isSimilitude [Nontrivial ι] (hι : (Fintype.card ι : L) ≠ 0) {σ σ' : H →* Matrix ι ι L}
    {D : Subgroup H} [D.Normal] (h : Submodule.span L (adjoint σ '' D) = ⊤)
    (hD : ∀ e ∈ D, (σ' e).trace * (σ' e⁻¹).trace = (σ e).trace * (σ e⁻¹).trace) :
    ∃ θ ≠ 0, IsSimilitude σ σ' θ := by
  obtain ⟨θ, hθ⟩ := Burnside.exists_linearEquiv_of_trace_eq ((adjoint σ).comp D.subtype)
    ((adjoint σ').comp D.subtype) (by rwa [Set.image_eq_range] at h) rfl fun e => by
      simp only [MonoidHom.comp_apply, trace_adjoint hι, Subgroup.coe_subtype, hD e e.2]
  replace hθ (e) (he : e ∈ D) (x) : θ (adjoint σ e x) = adjoint σ' e (θ x) := hθ ⟨e, he⟩ x
  obtain ⟨c, hc⟩ := exists_form_eq_mul h (B := traceForm ι L) (B' := (traceForm ι L).comp θ θ)
    (.ofSeparatingLeft fun x hx => Subtype.ext (eq_zero_of_trace_mul hι x.2 fun y hy => hx ⟨y, hy⟩))
    (traceForm_adjoint σ) fun e he x y => by simp [hθ e he, traceForm_adjoint]
  simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe] at hc
  obtain ⟨z, w, hzw⟩ : ∃ z w, traceForm ι L (θ z) (θ w) = 1 :=
    let ⟨z, w, hz, hw, h⟩ := exists_trace_mul_eq_one ι L
    ⟨θ.symm ⟨z, hz⟩, θ.symm ⟨w, hw⟩, by simpa [traceForm_apply]⟩
  refine ⟨Submodule.subtype _ ∘ₗ θ.toLinearMap ∘ₗ tracelessPart hι, fun h0 => ?_, ?_,
    ⟨c, fun x y hx hy => ?_⟩, fun e => ?_⟩
  · obtain rfl : z = 0 := by simpa [tracelessPart_eq hι z.2] using LinearMap.congr_fun h0 z
    simp at hzw
  · have : tracelessPart hι 1 = 0 := Subtype.ext (by simp [coe_tracelessPart, hι])
    simp [this]
  · simpa [tracelessPart_eq hι hx, tracelessPart_eq hι hy, traceForm_apply] using hc ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨a, ha⟩ := exists_apply_eq_smul h θ hθ e
  have hπ (x) : tracelessPart hι (σ e * x * σ e⁻¹) = adjoint σ e (tracelessPart hι x) :=
    Subtype.ext (by simp [coe_tracelessPart, trace_conj, mul_sub, sub_mul, ← map_mul])
  have : a * a = 1 := by
    have := hc (adjoint σ e z) (adjoint σ e w)
    rw [traceForm_adjoint, ← hc] at this
    simpa [ha, traceForm_adjoint, hzw] using this
  obtain rfl | rfl := mul_self_eq_one_iff.1 this
  · exact ⟨1, fun x => by simp [hπ, ha]⟩
  · exact ⟨-1, fun x => by simp [hπ, ha]⟩

theorem exists_integral [Algebra F⟦X⟧ L] [IsFractionRing F⟦X⟧ L] {f : Module.End L (Matrix ι ι L)}
    (hf : f ≠ 0) : ∃ (s : L) (θ : Module.End F⟦X⟧ (Matrix ι ι F⟦X⟧)), (∃ x, reduce (θ x) ≠ 0) ∧
      ∀ x, (algebraMap F⟦X⟧ L).mapMatrix (θ x) = s • f ((algebraMap F⟦X⟧ L).mapMatrix x) := by
  let a (k : (ι × ι) × ι × ι) : L := f (stdBasis L ι ι k.1) k.2.1 k.2.2
  obtain ⟨k₁, hk₁⟩ : ∃ k, a k ≠ 0 := by
    contrapose! hf
    exact (stdBasis L ι ι).ext fun k => Matrix.ext fun i j => hf (k, i, j)
  have : Nonempty ((ι × ι) × ι × ι) := ⟨k₁⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max fun k => ValuationRing.valuation F⟦X⟧ L (a k)
  have h0 : a k₀ ≠ 0 := fun h => hk₁ (by simpa [h] using hk₀ k₁)
  have hb (k) : ∃ b, algebraMap F⟦X⟧ L b = (a k₀)⁻¹ * a k := by
    rw [← ValuationRing.mem_integer_iff, Valuation.mem_integer_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hk₀ k) zero_le
  choose b hb using hb
  let θ := (stdBasis F⟦X⟧ ι ι).constr F⟦X⟧ fun k => of fun i j => b (k, i, j)
  have hθ (k i j) : θ (stdBasis F⟦X⟧ ι ι k) i j = b (k, i, j) := by rw [Module.Basis.constr_basis]; rfl
  refine ⟨(a k₀)⁻¹, θ, ⟨stdBasis F⟦X⟧ ι ι k₀.1, fun h => ?_⟩, LinearMap.congr_fun
    (f := (Algebra.linearMap F⟦X⟧ L).mapMatrix ∘ₗ θ)
    (g := ((a k₀)⁻¹ • f).restrictScalars F⟦X⟧ ∘ₗ (Algebra.linearMap F⟦X⟧ L).mapMatrix)
    ((stdBasis F⟦X⟧ ι ι).ext fun ⟨m, n⟩ => Matrix.ext fun i j => ?_)⟩
  · have h1 : b k₀ = 1 := IsFractionRing.injective F⟦X⟧ L (by simp [hb, h0])
    simpa [reduce, hθ, h1] using congr_fun₂ h k₀.2.1 k₀.2.2
  · refine ((congrArg _ (hθ _ i j)).trans (hb _)).trans ?_
    simp [a, stdBasis_eq_single]

theorem trace_mapMatrix {S : Type} [CommRing S] (φ : R →+* S) (x : Matrix ι ι R) :
    (φ.mapMatrix x).trace = φ x.trace :=
  (AddMonoidHom.map_trace φ x).symm

theorem IsSimilitude.of_baseChange [Nontrivial ι] [Algebra R L] [IsFractionRing R L]
    {σ σ' : H →* Matrix ι ι R} {f : Module.End L (Matrix ι ι L)}
    (hf : IsSimilitude (baseChange L σ) (baseChange L σ') f) {s : L} {θ : Module.End R (Matrix ι ι R)}
    (hθ : ∀ x, (algebraMap R L).mapMatrix (θ x) = s • f ((algebraMap R L).mapMatrix x)) :
    IsSimilitude σ σ' θ := by
  have hi : Function.Injective ((algebraMap R L).mapMatrix (m := ι)) :=
    Matrix.map_injective (IsFractionRing.injective R L)
  refine ⟨hi (by rw [hθ, map_one, hf.apply_one, smul_zero, map_zero]), ?_,
    fun e => (hf.conj e).imp fun ε hε x => hi ?_⟩
  · obtain ⟨c, hc⟩ := hf.form
    have key (x y : Matrix ι ι R) (hx : x.trace = 0) (hy : y.trace = 0) :
        algebraMap R L (θ x * θ y).trace = s * s * c * algebraMap R L (x * y).trace := by
      rw [← trace_mapMatrix, map_mul, hθ, hθ, smul_mul_smul_comm, trace_smul,
        hc _ _ (by rw [trace_mapMatrix, hx, map_zero]) (by rw [trace_mapMatrix, hy, map_zero]), ← map_mul,
        trace_mapMatrix, smul_eq_mul, ← mul_assoc]
    obtain ⟨z, w, hz, hw, h⟩ := exists_trace_mul_eq_one ι R
    exact ⟨(θ z * θ w).trace, fun x y hx hy => IsFractionRing.injective R L <| by
      rw [map_mul, key x y hx hy, key z w hz hw, h, map_one, mul_one]⟩
  · simp only [map_zsmul, map_mul, hθ, mul_smul_comm, smul_mul_assoc]
    exact (congrArg (s • ·) (hε _)).trans (smul_comm _ _ _)

theorem reduce_mapMatrix_C (x : Matrix ι ι F) : reduce (C.mapMatrix x) = x := by
  ext
  simp [reduce]

theorem trace_reduce (x : Matrix ι ι F⟦X⟧) : (reduce x).trace = constantCoeff x.trace :=
  trace_mapMatrix _ x

theorem exists_reduction (θ : Module.End F⟦X⟧ (Matrix ι ι F⟦X⟧)) :
    ∃ f : Module.End F (Matrix ι ι F), ∀ x, reduce (θ x) = f (reduce x) := by
  have key {x y} (h : reduce x = reduce y) : reduce (θ x) = reduce (θ y) := by
    obtain ⟨B, rfl⟩ := exists_of_reduce_eq h
    simp
  refine ⟨⟨⟨fun x => reduce (θ (C.mapMatrix x)), by simp only [map_add, implies_true]⟩, fun c x => ?_⟩,
    fun x => key (reduce_mapMatrix_C _).symm⟩
  exact (key (y := C c • C.mapMatrix x) (by
    rw [reduce_smul, reduce_mapMatrix_C, reduce_mapMatrix_C, constantCoeff_C])).trans (by simp)

theorem reduce_conj {σ : H →* Matrix ι ι F⟦X⟧} {e : H} {c : F} {t t' : Matrix ι ι F}
    (he : reduce (σ e) = c • t) (ht : t' * t = 1) (x : Matrix ι ι F⟦X⟧) :
    reduce (σ e * x * σ e⁻¹) = t * reduce x * t' := by
  have : t' = c • reduce (σ e⁻¹) := left_inv_eq_right_inv ht <| by
    rw [mul_smul_comm, ← smul_mul_assoc, ← he, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  simp [he, this]

theorem eq_smul_or_eq_smul_adjoint (hl : (Fintype.card (ι ⊕ ι) : F) ≠ 0) (h2 : (2 : F) ≠ 0)
    {f : Module.End F (Matrix (ι ⊕ ι) (ι ⊕ ι) F)}
    (hf : ∀ v a x, f (Symplectic.transvection v a * x * Symplectic.transvection v (-a)) =
      Symplectic.transvection v a * f x * Symplectic.transvection v (-a)) {c : F}
    (hc : ∀ x y, trace x = 0 → trace y = 0 → (f x * f y).trace = c * (x * y).trace) :
    ∃ a : F, (∀ x, trace x = 0 → f x = a • x) ∨ ∀ x, trace x = 0 → f x = a • symplecticAdjoint x := by
  obtain ⟨a, b, h⟩ := exists_eq_of_equivariant hl f hf
  obtain rfl | ha := eq_or_ne a 0
  · exact ⟨b, .inr fun x hx => by rw [h x hx, zero_smul, zero_add]⟩
  have h₁ (x y : Matrix (ι ⊕ ι) (ι ⊕ ι) F) :
      (x * symplecticAdjoint y).trace = (symplecticAdjoint x * y).trace := by
    rw [← trace_transpose]
    simpa [symplecticAdjoint, J_transpose, mul_assoc] using trace_mul_comm (J ι F * y) (J ι F * xᵀ)
  have h₂ (x : Matrix (ι ⊕ ι) (ι ⊕ ι) F) : symplecticAdjoint (symplecticAdjoint x) = x := by
    simp [symplecticAdjoint, J_transpose, ← mul_assoc (J ι F) (J ι F), mul_assoc, J_squared]
  have h₃ (x : Matrix (ι ⊕ ι) (ι ⊕ ι) F) : (symplecticAdjoint x).trace = x.trace := by
    simpa [symplecticAdjoint, J_squared] using h₁ 1 x
  refine ⟨(c + a ^ 2 - b ^ 2) / (2 * a), .inl fun x hx => sub_eq_zero.1 <|
    eq_zero_of_trace_mul hl ?_ fun y hy => ?_⟩
  · simp only [h x hx, trace_sub, trace_add, trace_smul, h₃, hx, smul_zero, add_zero, sub_zero]
  · have := hc x y hx hy
    simp only [h x hx, h y hy, add_mul, mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, trace_add,
      trace_sub, trace_smul, h₁, h₂, smul_eq_mul] at this ⊢
    field_simp
    linear_combination this

theorem exists_lift (hι : (Fintype.card ι : F) ≠ 0) {σ σ' : H →* Matrix ι ι F⟦X⟧}
    {θ : Module.End F⟦X⟧ (Matrix ι ι F⟦X⟧)} (hθ : ∀ e x, θ (σ e * x * σ e⁻¹) = σ' e * θ x * σ' e⁻¹)
    {f : Module.End F (Matrix ι ι F)} (hf : ∀ x, reduce (θ x) = f (reduce x)) (h₀ : ∃ x, f x ≠ 0)
    (h₁ : θ 1 = 0) (u : Module.End F (Matrix ι ι F)) (hu : u 1 = 1) {a : F}
    (ha : ∀ x, trace x = 0 → f x = a • u x) : ∃ θ' : Module.End F⟦X⟧ (Matrix ι ι F⟦X⟧),
      (∀ x, reduce (θ' x) = u (reduce x)) ∧ ∀ e x, θ' (σ e * x * σ e⁻¹) = σ' e * θ' x * σ' e⁻¹ := by
  have hf₁ : f 1 = 0 := by simpa [h₁] using (hf 1).symm
  have key (x) : f x = a • (u x - ((Fintype.card ι : F)⁻¹ * x.trace) • 1) := by
    simpa [coe_tracelessPart, hf₁, hu] using ha _ (tracelessPart hι x).2
  have ha₀ : a ≠ 0 := by rintro rfl; simp [key] at h₀
  refine ⟨C a⁻¹ • θ + (C (Fintype.card ι : F)⁻¹ • traceLinearMap ι F⟦X⟧ F⟦X⟧).smulRight 1,
    fun x => ?_, fun e x => ?_⟩
  · simp [hf, key, ha₀, trace_reduce]
  · simp [hθ, trace_conj, mul_add, add_mul, ← map_mul]

end Symmetry

open Symmetry

variable {l F H : Type} [Fintype l] [DecidableEq l] [Field F] [Group H] {L : Type} [Field L]
  [Algebra F⟦X⟧ L] [IsFractionRing F⟦X⟧ L] {σ : H →* Matrix (l ⊕ l) (l ⊕ l) F⟦X⟧}

theorem trace_eq_or_eq_inv (hl : (Fintype.card (l ⊕ l) : F) ≠ 0)
    (hfull : ∀ v a, ∃ (e : H) (c : F), reduce (σ e) = c • Symplectic.transvection v a)
    {σ' : H →* Matrix (l ⊕ l) (l ⊕ l) F⟦X⟧} (hσ' : ∀ e, ∃ c : F, reduce (σ' e) = c • reduce (σ e))
    {D : Subgroup H} [D.Normal] (h : Submodule.span L (adjoint (baseChange L σ) '' D) = ⊤)
    (hD : ∀ e ∈ D, (σ' e).trace * (σ' e⁻¹).trace = (σ e).trace * (σ e⁻¹).trace) :
    (∀ e ∈ ⁅level σ 1, level σ 1⁆, (σ' e).trace = (σ e).trace) ∨
      ∀ e ∈ ⁅level σ 1, level σ 1⁆, (σ' e).trace = (σ e⁻¹).trace := by
  obtain ⟨h2, hn⟩ : (2 : F) ≠ 0 ∧ (Fintype.card l : F) ≠ 0 := by simpa [← two_mul] using hl
  obtain ⟨i⟩ : Nonempty l := by contrapose! hn; simp
  have : Nontrivial (l ⊕ l) := ⟨.inl i, .inr i, Sum.inl_ne_inr⟩
  obtain ⟨θ₀, h₀, hθ₀⟩ := exists_isSimilitude (σ' := baseChange L σ')
    (by rwa [← map_natCast ((algebraMap F⟦X⟧ L).comp C), map_ne_zero]) h fun e he => by
      simp only [baseChange_apply, ← AddMonoidHom.map_trace, ← map_mul, hD e he]
  obtain ⟨s, θ, ⟨x₀, hx₀⟩, hs⟩ := exists_integral (F := F) h₀
  obtain ⟨h₁, ⟨c, hc⟩, hθ⟩ := hθ₀.of_baseChange hs
  choose ε hε using hθ
  obtain ⟨f, hf⟩ := exists_reduction θ
  rw [hf] at hx₀
  have hred {e} {c : F} {t t'} (he : reduce (σ e) = c • t) (ht : t' * t = 1) (x) :
      f (t * x * t') = (ε e : ℤ) • (t * f x * t') := by
    obtain ⟨d, hd⟩ := hσ' e
    rw [he, smul_smul] at hd
    simpa only [hf, map_zsmul, reduce_conj he ht, reduce_conj hd ht, reduce_mapMatrix_C]
      using congrArg reduce (hε e (C.mapMatrix x))
  have hlevel (e : level σ 1) (x) : θ (σ e * x * σ (e : H)⁻¹) = σ' e * θ x * σ' (e : H)⁻¹ := by
    obtain ⟨d, B, he⟩ := e.2
    obtain h | h := Int.units_eq_one_or (ε e)
    · rw [hε, h, Units.val_one, one_smul]
    have := hred (e := e) (c := constantCoeff d) (by simp [he]) (one_mul 1) (reduce x₀)
    simp [h, eq_neg_iff_add_eq_zero, ← two_smul F, h2, hx₀] at this
  obtain ⟨a, ha⟩ := eq_smul_or_eq_smul_adjoint hl h2 (f := f) (c := constantCoeff c) (fun v a x => by
      obtain ⟨b, rfl⟩ : ∃ b, a = b + b := ⟨a / 2, by field_simp; ring⟩
      obtain ⟨e, d, he⟩ := hfull v b
      have key := hred he (t' := Symplectic.transvection v (-b))
        (by rw [Symplectic.transvection_mul]; simp [Symplectic.transvection])
      have := key (Symplectic.transvection v b * x * Symplectic.transvection v (-b))
      rw [key x, mul_smul_comm, smul_mul_assoc, smul_smul, Int.units_coe_mul_self, one_smul] at this
      simpa only [neg_add, ← Symplectic.transvection_mul, mul_assoc] using this)
    fun x y hx hy => by
      simpa only [map_mul, ← trace_reduce, hf, reduce_mapMatrix_C] using congrArg constantCoeff
        (hc (C.mapMatrix x) (C.mapMatrix y) (by rw [trace_mapMatrix, hx, map_zero])
          (by rw [trace_mapMatrix, hy, map_zero]))
  have lift := exists_lift hl (σ := σ.comp (level σ 1).subtype) (σ' := σ'.comp (level σ 1).subtype) hlevel
    hf ⟨_, hx₀⟩ h₁
  rw [← Subgroup.map_subtype_commutator]
  refine ha.imp ?_ ?_ <;> rintro ha _ ⟨e, he, rfl⟩
  · obtain ⟨θ', h₁, h₂⟩ := lift .id rfl ha
    exact trace_eq_of_intertwines hl θ' h₁ h₂ he
  · obtain ⟨θ', h₁, h₂⟩ := lift (-(LinearMap.mulLeftRight F (J l F, J l F) ∘ₗ
      (transposeLinearEquiv _ _ F F).toLinearMap)) (by simp [J_squared]) ha
    exact trace_eq_inv_of_intertwines hl θ' h₁ h₂ he

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
