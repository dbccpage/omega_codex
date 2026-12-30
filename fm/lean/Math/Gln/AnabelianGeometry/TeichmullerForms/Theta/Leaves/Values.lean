import Gln.AnabelianGeometry.TeichmullerForms.Theta.Leaves.Series
import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Limits
import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Density

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
open Filter MeasureTheory Nil Topology

section matrix
variable {U R : Type} [AddCommGroup U] [CommRing R] {r : ℕ} (F : U → R)

def pairMatrix (z : Fin r → U × U) : Matrix (Fin r) (Fin r) R :=
  .of fun i j => F ((z i).1 + (z j).2) * F ((z i).1 - (z j).2)

def cofactor (u : U) (z : U × (Fin r → U × U)) : R := F (z.1 - (u - z.1)) * (pairMatrix F z.2).det

def remainder (u : U) (z : U × (Fin r → U × U)) : R :=
  Matrix.det (.of fun i j => if i = 0 ∧ j = 0 then 0 else pairMatrix F (Matrix.vecCons (z.1, u - z.1) z.2) i j)

theorem det_pairMatrix_cons (u : U) (z : U × (Fin r → U × U)) :
    (pairMatrix F (Matrix.vecCons (z.1, u - z.1) z.2)).det = F u * cofactor F u z + remainder F u z := by
  simp [remainder, cofactor, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, pairMatrix, mul_assoc]

theorem HasAdditionFormula.exists_det_eq_zero {F : U → ℂ} (h : HasAdditionFormula F F) :
    ∃ r, ∀ z : Fin r → U × U, (pairMatrix F z).det = 0 := by
  obtain ⟨I, _, A, B, h⟩ := h
  refine ⟨Fintype.card I + 1, fun z => by_contra fun h0 => ?_⟩
  have e : pairMatrix F z = Matrix.of (fun i k => A k (z i).1) * Matrix.of fun k j => B k (z j).2 :=
    Matrix.ext fun _ _ => h _ _
  have : (pairMatrix F z).rank ≤ Fintype.card I := e ▸ (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  simp [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit h0))] at this

end matrix

variable {p : ℕ} [Fact p.Prime] {U Z : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [NormedAddCommGroup Z] [NormedSpace ℚ_[p] Z] {f g : U → Qbar} {F G : Embedding → U → ℂ}

variable (p) in
def IsAffineOnto (φ : Z → U) : Prop := IsLinearMap ℚ_[p] (φ · - φ 0) ∧ ∀ y, ∃ z, φ z - φ 0 = y

theorem IsAffineOnto.tendsto {φ : Z → U} (h : IsAffineOnto p φ) : Tendsto φ (conull Z) (conull U) :=
  ((tendsto_add_conull (φ 0)).comp (map_conull h.1.mk'.toAddMonoidHom h.2).le).congr fun _ => sub_add_cancel _ _

theorem isAffineOnto_reflect (u : U) : IsAffineOnto p fun z : U × Z => z.1 - (u - z.1) :=
  ⟨⟨fun _ _ => by dsimp; module, fun _ _ => by dsimp; module⟩, fun y => ⟨((2⁻¹ : ℚ_[p]) • y, 0), by dsimp; module⟩⟩

theorem isAffineOnto_linear (φ : Z →ₗ[ℚ_[p]] U) (h : Function.Surjective φ) : IsAffineOnto p φ := by
  simp only [IsAffineOnto, map_zero, sub_zero]
  exact ⟨φ.isLinear, h⟩

variable (p f F) in
structure HasLimits : Prop where
  isFraction : IsFraction p f
  limit : ∀ᵐ σ, HasNilLimit p σ f (F σ)

namespace HasLimits

theorem add (hf : HasLimits p f F) (hg : HasLimits p g G) : HasLimits p (fun y => f y + g y) fun σ y => F σ y + G σ y :=
  ⟨hf.1.add hg.1, (hf.2.and hg.2).mono fun _ h => h.1.add h.2⟩

theorem mul (hf : HasLimits p f F) (hg : HasLimits p g G) : HasLimits p (fun y => f y * g y) fun σ y => F σ y * G σ y :=
  ⟨hf.1.mul hg.1, (hf.2.and hg.2).mono fun _ h => h.1.mul h.2⟩

variable (p U) in
theorem const (c : Qbar) : HasLimits p (fun _ : U => c) fun σ _ => σ c :=
  ⟨isFraction_const p c, .of_forall fun σ => .const p σ c⟩

theorem sum {I : Type} [Fintype I] {f : I → U → Qbar} {F : I → Embedding → U → ℂ} (h : ∀ i, HasLimits p (f i) (F i)) :
    HasLimits p (fun y => ∑ i, f i y) fun σ y => ∑ i, F i σ y :=
  ⟨.sum fun i _ => (h i).1, (eventually_all.2 fun i => (h i).2).mono fun _ => .sum _⟩

theorem prod {I : Type} [Fintype I] {f : I → U → Qbar} {F : I → Embedding → U → ℂ} (h : ∀ i, HasLimits p (f i) (F i)) :
    HasLimits p (fun y => ∏ i, f i y) fun σ y => ∏ i, F i σ y :=
  ⟨.prod fun i _ => (h i).1, (eventually_all.2 fun i => (h i).2).mono fun _ => .prod _⟩

theorem det {r : ℕ} {a : U → Matrix (Fin r) (Fin r) Qbar} {A : Embedding → U → Matrix (Fin r) (Fin r) ℂ}
    (h : ∀ i j, HasLimits p (a · i j) (A · · i j)) : HasLimits p (fun y => (a y).det) fun σ y => (A σ y).det := by
  simpa only [Matrix.det_apply', map_intCast] using
    sum fun s : Equiv.Perm (Fin r) => (const p U (s.sign : ℤ)).mul (prod fun i => h (s i) i)

theorem translate (hf : HasLimits p f F) (a : U) : HasLimits p (fun y => f (y + a)) fun σ y => F σ (y + a) :=
  ⟨hf.1.translate a, hf.2.mono fun _ h => h.translate a⟩

theorem comp [FiniteDimensional ℚ_[p] Z] (hf : HasLimits p f F) {φ : Z → U} (h : IsAffineOnto p φ) :
    HasLimits p (fun z => f (φ z)) fun σ z => F σ (φ z) :=
  ⟨by simpa using (hf.1.translate (φ 0)).comp h.1.mk',
    hf.2.mono fun _ H => by simpa using (H.translate (φ 0)).comp h.1.mk' h.2⟩

variable [FiniteDimensional ℚ_[p] U]

theorem ae_exists_ne_zero (hf : HasLimits p f F) (h : ∃ᶠ y in conull U, f y ≠ 0) : ∀ᵐ σ, ∃ y, F σ y ≠ 0 :=
  ((hf.1.ae_limit_ne_zero h).and hf.2).mono fun _ h => (h.1 _ h.2.hasLimit).exists

theorem eventually_eq (hf : HasLimits p f F) (hg : HasLimits p g G) (h : ∀ᵐ σ, ∀ y, F σ y = G σ y) :
    ∀ᶠ y in conull U, f y = g y := by
  by_contra H
  obtain ⟨σ, h, y, hy⟩ := (h.and ((hf.add ((const p U (-1)).mul hg)).ae_exists_ne_zero
    (by simpa [add_neg_eq_zero] using H))).exists
  simp [h] at hy

theorem exists_eq_const (hf : HasLimits p f F) (hg : HasLimits p g G) (h0 : ∀ᶠ y in conull U, f y ≠ 0)
    {C : Embedding → ℂ} (h : ∀ᵐ σ, ∀ y, C σ * F σ y + G σ y = 0) :
    ∃ c, (∀ᶠ y in conull U, c * f y + g y = 0) ∧ ∀ᵐ σ : Embedding, σ c = C σ := by
  obtain ⟨q, hq, e⟩ := IsFraction.exists_relation_of_complex (p := p) (f := ![f, g]) (by simp [hf.1, hg.1]) <|
    Eventually.frequently <| by
      filter_upwards [h, hf.2, hg.2] with σ h hf hg
      refine ⟨![C σ, 1], fun y => C σ * (σ (f y) - F σ y) + (σ (g y) - G σ y), by simp,
        by simpa using (Tendsto.const_mul (C σ) hf.hasLimit).add hg.hasLimit, .of_forall fun y => ?_⟩
      simp only [Fin.sum_univ_two, Matrix.cons_val]
      linear_combination h y
  simp only [Fin.sum_univ_two, Matrix.cons_val] at e
  have h1 : q 1 ≠ 0 := fun h1 => by
    obtain ⟨y, hy, e⟩ := (h0.and e).exists
    exact hq (funext (Fin.forall_fin_two.2 ⟨by simpa [h1, hy] using e, h1⟩))
  have e : ∀ᶠ y in conull U, q 0 / q 1 * f y + g y = 0 := e.mono fun y e => by field_simp; linear_combination e
  refine ⟨_, e, ?_⟩
  filter_upwards [h, (((const p U (q 0 / q 1)).mul hf).add hg).2, hf.ae_exists_ne_zero h0.frequently] with σ h H ⟨y, hy⟩
  exact mul_right_cancel₀ hy (add_right_cancel ((H.eq_zero e y).trans (h y).symm))

theorem det_pairMatrix (hf : HasLimits p f F) (r : ℕ) :
    HasLimits p (fun z : Fin r → U × U => (pairMatrix f z).det) fun σ z => (pairMatrix (F σ) z).det := by
  refine det fun i j => .mul (hf.comp ?_) (hf.comp ?_) <;>
    exact ⟨⟨fun _ _ => by dsimp; module, fun _ _ => by dsimp; module⟩, fun y => ⟨fun _ => (y, 0), by simp⟩⟩

theorem remainder (hf : HasLimits p f F) (r : ℕ) (u : U) :
    HasLimits p (remainder (r := r) f u) fun σ => remainder (F σ) u := by
  refine det fun i j => ?_
  cases j using Fin.cases with
  | succ j =>
    cases i using Fin.cases <;>
      simp only [pairMatrix, Matrix.of_apply, Fin.succ_ne_zero, and_false, ite_false, Matrix.cons_val_succ,
        Matrix.cons_val_zero] <;> refine .mul (hf.comp ?_) (hf.comp ?_) <;>
      exact ⟨⟨fun _ _ => by dsimp; module, fun _ _ => by dsimp; module⟩, fun y => ⟨(y, fun _ => (y, 0)), by simp⟩⟩
  | zero =>
    cases i using Fin.cases
    · simpa using const p (U × (Fin r → U × U)) 0
    simp only [pairMatrix, Matrix.of_apply, Fin.succ_ne_zero, false_and, ite_false, Matrix.cons_val_succ,
      Matrix.cons_val_zero]
    refine .mul (hf.comp ?_) (hf.comp ?_) <;>
      exact ⟨⟨fun _ _ => by dsimp; module, fun _ _ => by dsimp; module⟩, fun y => ⟨(0, fun _ => (y, 0)), by simp⟩⟩

theorem ae_forall (hf : HasLimits p f F) (h : ∀ u, ∀ᵐ σ : Embedding, σ (g u) = F σ u) :
    ∀ᵐ σ : Embedding, ∀ u, σ (g u) = F σ u := by
  have := FiniteDimensional.proper ℚ_[p] U
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq U
  filter_upwards [ae_all_iff.2 fun k => h (s k), hf.2] with σ hσ hl u
  obtain ⟨k, hk⟩ := hs.mem_nhds ((tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 u))).eventually hf.1.periodic)
  have e {σ} (h : HasNilLimit p σ f (F σ)) : F σ (s k) = F σ u := by
    simpa using congrFun ((h.translate (s k - u)).eq h (.of_forall hk)) u
  obtain ⟨σ', h1, h2, h3⟩ := ((h u).and ((h (s k)).and hf.2)).exists
  rw [← e hl, ← hσ, σ'.hom.injective (h2.trans ((e h3).trans h1.symm))]

theorem exists_algebraic (hf : HasLimits p f F) (h0 : ∀ᶠ y in conull U, f y ≠ 0)
    (h : ∀ᵐ σ, HasAdditionFormula (F σ) (F σ)) : ∃ g, f =ᶠ[conull U] g ∧ ∀ᵐ σ : Embedding, ∀ u, σ (g u) = F σ u := by
  obtain ⟨r, hr, hr'⟩ : ∃ r, (∀ᶠ z in conull (Fin r → U × U), (pairMatrix f z).det ≠ 0) ∧
      ∀ᶠ z in conull (Fin (r + 1) → U × U), (pairMatrix f z).det = 0 := by
    by_contra H
    have (r : _) : ∀ᶠ z in conull (Fin r → U × U), (pairMatrix f z).det ≠ 0 := by
      induction r with
      | zero => simp
      | succ r ih => exact (hf.det_pairMatrix _).1.eq_zero_or_ne_zero.resolve_left fun h => H ⟨r, ih, h⟩
    obtain ⟨σ, h, H⟩ := (h.and (ae_all_iff.2 fun r => (hf.det_pairMatrix r).ae_exists_ne_zero (this r).frequently)).exists
    obtain ⟨r, hr⟩ := h.exists_det_eq_zero
    simpa [hr] using H r
  have hsnd := isAffineOnto_linear (.snd ℚ_[p] U (Fin r → U × U)) Prod.snd_surjective
  have hD (u) : ∀ᶠ z in conull _, cofactor (r := r) f u z ≠ 0 := by
    filter_upwards [(isAffineOnto_reflect (p := p) u).tendsto.eventually h0, hsnd.tendsto.eventually hr]
      with z using mul_ne_zero
  have hL (u) : HasLimits p (cofactor (r := r) f u) fun σ => cofactor (F σ) u :=
    (hf.comp (isAffineOnto_reflect u)).mul ((hf.det_pairMatrix r).comp hsnd)
  choose g hg hσ using fun u => (hL u).exists_eq_const (hf.remainder r u) (hD u) (C := (F · u))
    ((hf.det_pairMatrix (r + 1)).2.mono fun σ h z => by rw [← det_pairMatrix_cons, h.eq_zero hr'])
  refine ⟨g, ?_, hf.ae_forall hσ⟩
  filter_upwards [eventually_frequently_of_prod (eventually_comp_conull hr'
    (.mk' (fun z : (U × (Fin r → U × U)) × U => Matrix.vecCons (z.1.1, z.2 - z.1.1) z.1.2)
      fun _ _ => by simp [add_sub_add_comm])
    fun z => ⟨(((z 0).1, Matrix.vecTail z), (z 0).1 + (z 0).2), .trans (by simp [Matrix.vecHead, -Matrix.cons_head_tail])
      (Matrix.cons_head_tail z)⟩)] with u hu
  obtain ⟨z, h1, h2, h3⟩ := (hu.and_eventually ((hg u).and (hD u))).exists
  exact mul_right_cancel₀ h3 (add_right_cancel ((det_pairMatrix_cons f u z).symm.trans (h1.trans h2.symm)))

end HasLimits

end MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
