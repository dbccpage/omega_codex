import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Chart.Presentation
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Chart.Unramified

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Charts
open Matrix MvPolynomial

variable {g D : ℕ} {R S k : Type} [CommRing R] [CommRing S] [Field k]

@[simps] def mapFrame (f : R →+* S) (F : Frame g R) : Frame g S where
  e := f ∘ F.e
  o j := f ∘ F.o j
  t j := MvPolynomial.map f (F.t j)
  e_neg a := by simp [F.e_neg]
  o_neg j a := by simp [F.o_neg]

theorem mapFrame_mapFrame (f : R →+* S) (π : S →+* k) (F : Frame g R) :
    mapFrame π (mapFrame f F) = mapFrame (π.comp f) F := by
  simp [mapFrame, MvPolynomial.map_map, Function.comp_assoc]

theorem isUnramifiedAt_of_mapFrame {f : R →+* S} {π : S →+* k} {F : Frame g R}
    {θ : Level g 16 → k} (h : (mapFrame f F).IsUnramifiedAt π θ) : F.IsUnramifiedAt (π.comp f) θ :=
  ⟨h.nondegenerate, h.tangent, by
    simpa [mapFrame, pderiv_map, eval₂_map, Function.comp_assoc] using h.deformation⟩

def IsProjection (F : Frame g k) : Prop :=
  ∀ θ, IsNull θ → θ ≠ 0 → (∀ j, eval θ (F.t j) = 0) →
    F.e ⬝ᵥ θ ≠ 0 ∧ F.IsUnramifiedAt (RingHom.id k) θ

def fibreIdeal (F : Frame g S) (y : Fin (siegelDim g) → S) : Ideal (MvPolynomial (Level g 16) S) :=
  (nullIdeal g 16).map (MvPolynomial.map (algebraMap ℤ S)) ⊔
    Ideal.span (insert (∑ i, C (F.e i) * X i - C 1) (Set.range fun j => F.t j - C (y j)))

theorem fibreIdeal_le {F : Frame g S} {y : Fin (siegelDim g) → S}
    {J : Ideal (MvPolynomial (Level g 16) S)} : fibreIdeal F y ≤ J ↔
      (∀ P ∈ nullIdeal g 16, MvPolynomial.map (algebraMap ℤ S) P ∈ J) ∧
      ∑ i, C (F.e i) * X i - C 1 ∈ J ∧ ∀ j, F.t j - C (y j) ∈ J := by
  rw [fibreIdeal, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le, Set.insert_subset_iff,
    Set.range_subset_iff]
  rfl

theorem map_fibreIdeal (f : R →+* S) (F : Frame g R) (y : Fin (siegelDim g) → R) :
    (fibreIdeal F y).map (MvPolynomial.map f) = fibreIdeal (mapFrame f F) (f ∘ y) :=
  eq_of_forall_ge_iff fun J => by
    simp [Ideal.map_le_iff_le_comap, fibreIdeal_le, MvPolynomial.map_map,
      RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

theorem eval₂_map_int {σ : Type} (f : S →+* k) (θ : σ → k) (P : MvPolynomial σ ℤ) :
    eval₂ f θ (MvPolynomial.map (algebraMap ℤ S) P) = aeval θ P := by
  rw [eval₂_map, aeval_def, RingHom.ext_int (f.comp _) (algebraMap ℤ k)]

theorem forall_mem_fibreIdeal {F : Frame g S} {y : Fin (siegelDim g) → S} (f : S →+* k)
    (θ : Level g 16 → k) : (∀ P ∈ fibreIdeal F y, eval₂ f θ P = 0) ↔
      IsNull θ ∧ (f ∘ F.e) ⬝ᵥ θ = 1 ∧ ∀ j, eval₂ f θ (F.t j) = f (y j) := by
  refine (fibreIdeal_le (J := RingHom.ker (eval₂Hom f θ))).trans (and_congr ?_ ?_)
  · simp only [RingHom.mem_ker, coe_eval₂Hom, eval₂_map_int, isNull_iff]
  · simp [sub_eq_zero, dotProduct]

variable [IsAlgClosed k]

theorem IsProjection.exists_finset {F : Frame g k} (h : IsProjection F) :
    ∃ Z : Finset (Level g 16 → k), ∀ f, f ∈ fibreIdeal F 0 ↔ ∀ x ∈ Z, eval x f = 0 := by
  refine exists_finset_of_tangent fun θ hθ q hq => ?_
  obtain ⟨hθ, he, ht⟩ := (forall_mem_fibreIdeal (RingHom.id k) θ).1 hθ
  obtain ⟨h₁, h₂, h₃⟩ := fibreIdeal_le.1 (le_refl (fibreIdeal F 0))
  refine (h θ hθ (by rintro rfl; simp at he) ht).2.deformation q
    (isDeformation_of_pderiv hθ fun P hP => ?_) ?_ fun j => by simpa using hq _ (h₃ j)
  · simpa only [pderiv_map, eval_map, aeval_def] using hq _ (h₁ P hP)
  · simpa [Pi.single_apply, dotProduct] using hq _ h₂

variable {π : S →+* k} {y : Fin (siegelDim g) → S}

theorem IsProjection.isFiniteAt {F : Frame g S} (h : IsProjection (mapFrame π F)) (hD : D ≠ 0)
    (ht : ∀ j, (F.t j).IsHomogeneous D) : IsFiniteAt π ((fibreIdeal F y).restrictScalars S) := by
  obtain ⟨h₁, h₂, h₃⟩ := fibreIdeal_le.1 (le_refl (fibreIdeal F y))
  refine isFiniteAt_of_forms fun θ hθ => by_contra fun h0 =>
    (h θ (isNull_iff.2 fun P hP => ?_) h0 fun j => ?_).1 ?_
  · rw [← sum_homogeneousComponent P, map_sum]
    refine Finset.sum_eq_zero fun n _ => (eval₂_map_int π ..).symm.trans ?_
    exact hθ _ n 0 ((homogeneousComponent_isHomogeneous n P).map _) (fun _ => rfl)
      (by simpa using h₁ _ (homogeneousComponent_mem_nullIdeal hP n))
  · exact (eval_map ..).trans (hθ _ D _ (ht j) (by simp [hD]) (h₃ j))
  · simpa [dotProduct] using
      hθ _ 1 1 (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i) (by simp) h₂

theorem IsProjection.exists_unramified {F : Frame g S} (h : IsProjection (mapFrame π F))
    (hy : π ∘ y = 0) (hI : IsFiniteAt π ((fibreIdeal F y).restrictScalars S)) :
    ∃ d, π d ≠ 0 ∧ ∀ (k : Type) [Field k] (f : S →+* k) θ,
      (∀ P ∈ fibreIdeal F y, eval₂ f θ P = 0) → f d ≠ 0 → F.IsUnramifiedAt f θ := by
  obtain ⟨J, hJ⟩ : ∃ J : Ideal (MvPolynomial (Level g 16) S), ∀ d, d ∈ J ↔
      ∀ (k : Type) [Field k] (f : S →+* k) θ, (∀ P ∈ fibreIdeal F y, eval₂ f θ P = 0) →
        eval₂ f θ d ≠ 0 → F.IsUnramifiedAt f θ :=
    ⟨⨅ (k : Type) (_ : Field k) (f : S →+* k) (θ) (_ : ∀ P ∈ fibreIdeal F y, eval₂ f θ P = 0)
      (_ : ¬F.IsUnramifiedAt f θ), RingHom.ker (eval₂Hom f θ), fun d => by
        simp only [Ideal.mem_iInf]
        exact forall₅_congr fun _ _ _ _ _ => not_imp_comm⟩
  have hle : fibreIdeal F y ≤ J := fun P hP => (hJ P).2 fun _ _ _ _ h hne => (hne (h P hP)).elim
  obtain ⟨d, hd, h⟩ := IsFiniteAt.exists_C_mem (I := J) (hI.mono hle) fun θ => by
    by_contra! h0
    obtain ⟨hθ, he, ht⟩ := (forall_mem_fibreIdeal π θ).1 fun P hP => h0 P (hle hP)
    obtain ⟨d, hd, h⟩ := exists_open_unramified <| isUnramifiedAt_of_mapFrame
      (h θ hθ (by rintro rfl; simp at he) fun j =>
        (eval_map ..).trans ((ht j).trans (congrFun hy j))).2
    exact hd (h0 d ((hJ d).2 fun k _ f θ _ => h k f θ))
  exact ⟨d, hd, by simpa only [eval₂_C] using (hJ _).1 h⟩

theorem IsProjection.exists_chart {ρ : R →+* k} {F : Frame g R} (h : IsProjection (mapFrame ρ F))
    (hD : D ≠ 0) (ht : ∀ j, (F.t j).IsHomogeneous D) {Z : Finset (Level g 16 → k)}
    (hZ : ∀ f, f ∈ fibreIdeal (mapFrame ρ F) 0 ↔ ∀ x ∈ Z, eval x f = 0)
    {a : MvPolynomial (Level g 16) R} (ha : Set.InjOn (eval₂ ρ · a) Z) :
    ∃ U : Chart g R, U.toFrame = F ∧ eval₂ ρ 0 U.d ≠ 0 := by
  let π : MvPolynomial (Fin (siegelDim g)) R →+* k := eval₂Hom ρ 0
  have hπ : π.comp C = ρ := eval₂Hom_comp_C ..
  have hy : π ∘ X = 0 := by ext; simp [π]
  rw [← hπ, ← mapFrame_mapFrame] at h hZ
  rw [← hy, ← map_fibreIdeal] at hZ
  have hI := h.isFiniteAt (y := X) hD fun j => (ht j).map C
  obtain ⟨d₁, hd₁, h₁⟩ := h.exists_unramified hy hI
  obtain ⟨b, d₂, A, hb, hd₂, hA, hsep, h₂⟩ := hI.exists_monic hZ (a := MvPolynomial.map C a)
    (by simpa only [eval₂_map, hπ] using ha)
  obtain ⟨d₃, hd₃, u, w, h₃⟩ := exists_eq_C_of_separable hA hsep
  obtain ⟨d₄, hd₄, h₄⟩ := hI.exists_polynomial hZ hb X
  choose P _ h₄ using h₄
  refine ⟨⟨F, eval₂ (eval₂Hom C F.t) X b, d₁ * d₂ * d₃ * d₄, A,
    fun i => Polynomial.C (d₁ * d₂ * d₃) * P i, hA,
    ⟨Polynomial.C (d₁ * d₂ * d₄) * u, Polynomial.C (d₁ * d₂ * d₄) * w, ?_⟩, ?_⟩, rfl,
    (by simp [hd₁, hd₂, hd₃, hd₄] : π (d₁ * d₂ * d₃ * d₄) ≠ 0)⟩
  · simp only [map_mul, ← h₃]
    ring
  intro k _ f θ hθ he
  set y := eval₂Hom f fun j => eval₂ f θ (F.t j)
  have hf : y.comp C = f := eval₂Hom_comp_C ..
  have hzero := (forall_mem_fibreIdeal (F := mapFrame C F) (y := X) y θ).2
    ⟨hθ, by rwa [← hf] at he, fun j => by simp [y, eval₂_map]⟩
  have eb : eval₂ f θ (eval₂ (eval₂Hom C F.t) X b) = eval₂ y θ b := by
    rw [← coe_eval₂Hom f, eval₂_comp_left]
    congr 1 <;> ext <;> simp [y]
  simp only [eb, y.map_mul, mul_ne_zero_iff]
  rintro ⟨⟨⟨hd₁, hd₂⟩, -⟩, -⟩
  refine ⟨hf ▸ isUnramifiedAt_of_mapFrame (h₁ k y θ hzero hd₁), ?_, fun i => ?_⟩
  · simpa [eval₂_polynomial_aeval, hd₂] using hzero _ h₂
  · have : y d₄ * θ i = (P i).eval₂ y (eval₂ y θ b) := by
      simpa [eval₂_polynomial_aeval, sub_eq_zero] using hzero _ (h₄ i)
    simp [← this, mul_assoc]

omit [IsAlgClosed k] in
theorem exists_lift_frame (F : Frame g k) (h2 : (2 : k) ≠ 0) (ht : ∀ j, (F.t j).IsHomogeneous D) :
    ∃ T : Set k, T.Finite ∧ ∀ (R : Type) [CommRing R] (ρ : R →+* k), T ⊆ Set.range ρ →
      ∃ G : Frame g R, mapFrame ρ G = F ∧ ∀ j, (G.t j).IsHomogeneous D := by
  refine ⟨Set.range F.e ∪ (⋃ j, Set.range (F.o j · / 2)) ∪ ⋃ j, (F.t j).coeffs, Set.toFinite _,
    fun R _ ρ h => ?_⟩
  simp only [Set.union_subset_iff, Set.iUnion_subset_iff, Set.range_subset_iff,
    ← mem_range_map_iff_coeffs_subset] at h
  obtain ⟨⟨he, ho⟩, h⟩ := h
  choose o ho using ho
  choose t h using h
  refine ⟨⟨fun a => Function.invFun ρ (F.e a), fun j a => o j a - o j (-a),
    fun j => homogeneousComponent D (t j), by simp [F.e_neg], by simp⟩, ?_,
    fun j => homogeneousComponent_isHomogeneous ..⟩
  change Frame.mk .. = Frame.mk F.e F.o F.t F.e_neg F.o_neg
  rw [Frame.mk.injEq]
  refine ⟨funext fun a => Function.invFun_eq (he a), funext₂ fun j a => ?_, funext fun j => ?_⟩
  · simp only [Function.comp_apply, map_sub, ho, F.o_neg]
    field
  · ext u
    simp only [coeff_map, coeff_homogeneousComponent]
    split_ifs with hu
    · rw [← h, coeff_map]
    · rw [(ht j).coeff_eq_zero hu, map_zero]

theorem IsProjection.exists_lift_chart {F : Frame g k} (h : IsProjection F) (h2 : (2 : k) ≠ 0)
    (hD : D ≠ 0) (ht : ∀ j, (F.t j).IsHomogeneous D) :
    ∃ T : Set k, T.Finite ∧ ∀ (R : Type) [CommRing R] (ρ : R →+* k), T ⊆ Set.range ρ →
      ∃ U : Chart g R, mapFrame ρ U.toFrame = F ∧ eval₂ ρ 0 U.d ≠ 0 := by
  obtain ⟨Z, hZ⟩ := h.exists_finset
  obtain ⟨a, ha⟩ := exists_injOn_eval Z
  obtain ⟨T, hT, hlift⟩ := exists_lift_frame F h2 ht
  refine ⟨T ∪ a.coeffs, hT.union (Set.toFinite _), fun R _ ρ hρ => ?_⟩
  rw [Set.union_subset_iff, ← mem_range_map_iff_coeffs_subset] at hρ
  obtain ⟨hρ, a, rfl⟩ := hρ
  obtain ⟨G, rfl, hG⟩ := hlift R ρ hρ
  obtain ⟨U, rfl, hU⟩ := h.exists_chart hD hG hZ (a := a) (by simpa only [eval_map] using ha)
  exact ⟨U, rfl, hU⟩

end MainClauses.AnabelianReciprocity.ProP.Family.Charts
