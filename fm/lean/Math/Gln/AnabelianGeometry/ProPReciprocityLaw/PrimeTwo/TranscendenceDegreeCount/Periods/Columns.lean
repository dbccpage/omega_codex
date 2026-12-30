import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Tate
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ProductsAndHeckeTranslates
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Periods.LagrangeInterpolation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Periods
open Filter Matrix Module ProP.Family ProP.Family.Varieties ProP.Count
open ProP.Count.Periods (HasExponent tensor sandwich sandwich_tensor tensor_mem)
open ProP.Index (Specialisations decompositionSet)

variable {ι : ℂ ≃+* ℂ_[2]} {S : Set ℂ} {Ψ : Specialisations ι S} {G : Set ℂ} {g g' l d d' : ℕ} [Fact l.Prime]
  {I J E : Type} {Ω : Mat g ℂ}

abbrev Column (g : ℕ) (R : Type) := Matrix (Fin (g + g) ⊕ Fin (g + g)) (Fin (g + g)) R

variable (Ψ G Ω) in
def HasColumnBound (U : J → (ℂ ≃+* ℂ) → Column g ℤ_[l]) (γ : J → (ℂ ≃+* ℂ) → Mat (g + g) ℤ_[l])
    (P : J → Column g ℂ) (f : J → Mat (g + g) ℂ) (d : ℕ) : Prop :=
  ∀ Θ : ℕ, ∃ C : ℕ, ∀ (δ t : ℕ) (e : Fin δ → J) (φ : Fin t → Fin δ → Mat (g + g) ℤ),
    (∀ b a, IsHom Ω Ω (φ b a)) → ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ (ρ : ℕ) (s : Fin ρ → _),
      (∀ᶠ j in Ψ.filter, HasExponent (Ψ.scale j ^ (Θ * (δ + 1)))
        ((fun σ => tensor (fun b a => U (e a) σ * (φ b a).map (Int.cast : ℤ → ℤ_[l]) * (γ (e a) σ)⁻¹) ∘ s) ''
          {σ ∈ decompositionSet G (Ψ.map j) | ∀ c ∈ K, σ c = c})) →
      ρ ≤ C * (δ + 1) ^ d * finrank ℚ (Submodule.span ℚ (Set.range
        (tensor fun b a => P (e a) * (φ b a).map (Int.cast : ℤ → ℂ) * (f (e a))⁻¹)))

theorem HasColumnBound.comp {U γ P f} (H : HasColumnBound (l := l) Ψ G Ω U γ P f d) (x : E → J) :
    HasColumnBound Ψ G Ω (U ∘ x) (γ ∘ x) (P ∘ x) (f ∘ x) d :=
  fun Θ => (H Θ).imp fun _ h δ t e => h δ t (x ∘ e)

theorem eventually_hasExponent {ρ Θ Θ' δ : ℕ} {X Y : ℕ → Set (Fin ρ → ℤ_[l])} {a : ℤ_[l]} (ha : a ≠ 0)
    (hX : ∀ᶠ j in Ψ.filter, HasExponent (Ψ.scale j ^ (Θ * (δ + 1))) (X j))
    (hY : ∀ᶠ j in Ψ.filter, ∃ c : ℕ, l ^ c ≤ Ψ.scale j ^ Θ' ∧
      ∀ w ∈ X j, (a * l ^ (c * δ)) • w ∈ Submodule.span ℤ_[l] (Y j)) :
    ∀ᶠ j in Ψ.filter, HasExponent (Ψ.scale j ^ ((Θ + Θ' + 1) * (δ + 1))) (Y j) := by
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha (PadicInt.irreducible_p (p := l))
  filter_upwards [hX, hY, Ψ.tendsto_scale.eventually_gt_atTop (l ^ e)] with j ⟨b, hb, all⟩ ⟨c, hc, mem⟩ large
  refine ⟨e + c * δ + b, ?_, fun v => ?_⟩
  · rw [pow_add, pow_add, pow_mul]
    grw [hb, hc, large.le, ← pow_mul, ← pow_succ', ← pow_add]
    exact Nat.pow_le_pow_right large.bot_lt (by nlinarith)
  have := (Submodule.span_le (p := (Submodule.span ℤ_[l] (Y j)).comap (LinearMap.lsmul _ _ _))).2 mem (all (u.val • v))
  rw [Submodule.mem_comap, LinearMap.lsmul_apply] at this
  convert this using 1
  rw [pow_add, pow_add, ← hu]
  module

variable (G Ω) in
def GivesColumn (Y Y' : Mat g' ℂ) (π π' : (ℂ ≃+* ℂ) → Mat (g' + g') ℤ_[l]) (F F' : Mat (g' + g') ℂ)
    (U : (ℂ ≃+* ℂ) → Column g ℤ_[l]) (γ : (ℂ ≃+* ℂ) → Mat (g + g) ℤ_[l]) (P : Column g ℂ) (f : Mat (g + g) ℂ) :
    Prop :=
  ∃ (c : ℤ_[l]) (L : Matrix (Fin (g + g) ⊕ Fin (g + g)) (Fin (g' + g')) ℤ_[l])
    (R : Matrix (Fin (g' + g')) (Fin (g + g)) ℤ_[l]) (L' : Matrix (Fin (g' + g')) (Fin (g + g) ⊕ Fin (g + g)) ℤ)
    (R' : Matrix (Fin (g + g)) (Fin (g' + g')) ℤ), c ≠ 0 ∧ ∀ φ, IsHom Ω Ω φ → ∃ ψ, IsHom Y Y' ψ ∧
      (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ G, σ z = z) → L * (π' σ * ψ.map (Int.cast : ℤ → ℤ_[l]) * (π σ)⁻¹) * R =
        c • (U σ * φ.map (Int.cast : ℤ → ℤ_[l]) * (γ σ)⁻¹)) ∧
      F' * ψ.map (Int.cast : ℤ → ℂ) * F⁻¹ =
        L'.map (Int.cast : ℤ → ℂ) * (P * φ.map (Int.cast : ℤ → ℂ) * f⁻¹) * R'.map (Int.cast : ℤ → ℂ)

theorem hasColumnBound_of_hasHomBound {Y : I → Mat g' ℂ} {π F U γ P f} (H : HasHomBound (l := l) Ψ G Y π F d)
    (le : d ≤ d') (i k : J → I) (h : ∀ e, GivesColumn G Ω (Y (i e)) (Y (k e)) (π (i e)) (π (k e)) (F (i e)) (F (k e))
      (U e) (γ e) (P e) (f e)) : HasColumnBound Ψ G Ω U γ P f d' := fun Θ => by
  choose c L R L' R' nonzero h using h
  obtain ⟨C, hC⟩ := H (Θ + 0 + 1)
  refine ⟨C, fun δ t e φ hφ => ?_⟩
  choose ψ hψ adic deRham using fun b a => h (e a) _ (hφ b a)
  obtain ⟨K, finite, hK⟩ := hC δ t (i <| e ·) (k <| e ·) ψ hψ
  have coords {k' : Type} [CommRing k'] (x : I → Mat (g' + g') k') : tensorCoord (i <| e ·) (k <| e ·) ψ x =
      tensor fun b a => x (k (e a)) * (ψ b a).map (Int.cast : ℤ → k') * (x (i (e a)))⁻¹ := rfl
  refine ⟨K, finite, fun ρ s orbit => (hK ρ (LinearMap.funLeft _ _ s ∘ₗ sandwich (L <| e ·) (R <| e ·)) ?_).trans ?_⟩
  · refine eventually_hasExponent (Θ' := 0) (a := ∏ a, c (e a)) (Finset.prod_ne_zero_iff.2 fun _ _ => nonzero _) orbit
      (.of_forall fun j => ⟨0, le_rfl, ?_⟩)
    rintro _ ⟨σ, hσ, rfl⟩
    refine Submodule.subset_span ⟨σ, hσ, ?_⟩
    simp only [coords, LinearMap.comp_apply, sandwich_tensor, adic _ _ σ hσ.1.choose_spec.1, tensor_smul, zero_mul,
      pow_zero, mul_one]
    rfl
  have := FiniteDimensional.span_of_finite ℚ (Set.finite_range
    (tensor fun b a => P (e a) * (φ b a).map (Int.cast : ℤ → ℂ) * (f (e a))⁻¹))
  refine Nat.mul_le_mul (by gcongr) (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 ?_)))
  simp only [coords, deRham]
  exact tensor_mem (X := fun b a => P (e a) * (φ b a).map (Int.cast : ℤ → ℂ) * (f (e a))⁻¹)
    (fun a => (L' (e a)).map (Int.cast : ℤ → ℂ)) (fun a => (R' (e a)).map Int.cast)
    (fun _ _ _ => intCast_mem _ _) (fun _ _ _ => intCast_mem _ _) (Submodule.span ℚ _).toAddSubgroup
    fun u => Submodule.subset_span ⟨u, rfl⟩

section blocks
variable {R : Type} [CommRing R] (A B : Mat g ℂ)

theorem inv_prodMatrix {x y : Mat (g + g) R} (hx : IsUnit x) (hy : IsUnit y) :
    (prodMatrix x y)⁻¹ = prodMatrix x⁻¹ y⁻¹ := by
  rw [isUnit_iff_isUnit_det] at hx hy
  exact inv_eq_left_inv (by rw [prodMatrix_mul, nonsing_inv_mul _ hx, nonsing_inv_mul _ hy, prodMatrix_one])

theorem transport_column {x y : Mat (g + g + (g + g)) R} {a₀ a w U V φ : Mat (g + g) R} (hx : IsUnit x)
    (hy : IsUnit y) (h₀ : IsUnit a₀) (ha : IsUnit a) (hw : IsUnit w) {ψ : Matrix _ (Fin (g + g)) ℤ}
    (h : ψ.map (Int.cast : ℤ → R) * w = y * ((product A B).inl.map (Int.cast : ℤ → R) * U +
      (product A B).inr.map (Int.cast : ℤ → R) * V) * φ) (b₁ b₂ z : Mat (g + g) R) :
    prodMatrix b₁ b₂ * prodMatrix z (1 : Mat (g + g) R) * y⁻¹ * (ψ * (product A B).snd).map (Int.cast : ℤ → R) *
      (prodMatrix a₀ a * x * x⁻¹)⁻¹ = (fromCols (product A B).inl (product A B).inr).map (Int.cast : ℤ → R) *
        (fromRows (b₁ * z * U) (b₂ * V) * φ * (a * w)⁻¹) * (product A B).snd.map (Int.cast : ℤ → R) := by
  rw [isUnit_iff_isUnit_det] at hx hy hw
  rw [mul_nonsing_inv_cancel_right _ _ hx, inv_prodMatrix h₀ ha, prodMatrix_mul, mul_one, map_intCast_mul,
    ← mul_nonsing_inv_cancel_right _ (ψ.map (Int.cast : ℤ → R)) hw, h, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc, snd_mul_prodMatrix, nonsing_inv_mul_cancel_left _ _ hy]
  simp only [← Matrix.mul_assoc, Matrix.mul_add, prodMatrix_mul_inl, prodMatrix_mul_inr, fromCols_map,
    fromCols_mul_fromRows]

theorem projections_mul_inclusions : fromRows (product A B).fst (product A B).snd *
    fromCols (product A B).inl (product A B).inr = 1 := by
  ext (i | i) (j | j) <;> simp [product, mul_apply, one_apply]

end blocks

variable (ι Ω) in
def IsTranslate {ε : ℝ} {A B : Mat g ℂ} {Y} (y : Transport ι ε (prod A B) Y) (t t' : Mat (g + g) ℤ_[l])
    (w P Q : Mat (g + g) ℂ) : Prop :=
  letI X := product A B
  ∃ c s : ℤ, c ≠ 0 ∧ s ≠ 0 ∧ ∀ φ, IsHom Ω Ω φ → ∃ ψ, IsHom A Y ψ ∧
    ψ.map (Int.cast : ℤ → ℤ_[l]) * t = y.tate l * (c • (X.inl.map (Int.cast : ℤ → ℤ_[l]) * t) +
      s • (X.inr.map (Int.cast : ℤ → ℤ_[l]) * t')) * φ.map (Int.cast : ℤ → ℤ_[l]) ∧
    ψ.map (Int.cast : ℤ → ℂ) * w = y.deRham * s • (X.inl.map (Int.cast : ℤ → ℂ) * P +
      X.inr.map (Int.cast : ℤ → ℂ) * Q) * φ.map (Int.cast : ℤ → ℂ)

theorem tate_prod (hl : l ≠ 2) {A B : Mat g ℂ} (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) {σ}
    (kA : IsConjugate σ A A) (kB : IsConjugate σ B B) :
    tate l (prod A B) σ = prodMatrix (tate l A σ) (tate l B σ) :=
  tate_eq hl (isPeriodMatrix_prod hA hB)
    (isTateMatrix_prod hA hA hB hB (isTateMatrix_tate l hA kA) (isTateMatrix_tate l hB kB))

variable (G) in
def IsRational (A : Mat g ℂ) : Prop := IsPeriodMatrix A ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ G, σ z = z) → IsConjugate σ A A

theorem IsTranslate.givesColumn (hl : l ≠ 2) {ε : ℝ} {A B Z₀ Z : Mat g ℂ} {Y} {y : Transport ι ε (prod A B) Y}
    {t t' z : Mat (g + g) ℤ_[l]} {w P Q F₀ F F₁ F₂ z' : Mat (g + g) ℂ} (H : IsTranslate ι Ω y t t' w P Q)
    (hA : IsRational G A) (hB : IsRational G B) (hZ₀ : IsRational G Z₀) (hZ : IsRational G Z)
    {x : Mat (g + g + (g + g)) ℤ_[l]} {x' : Mat (g + g + (g + g)) ℂ} (hx : IsUnit x ∧ IsUnit x')
    (hy : IsUnit (y.tate l) ∧ IsUnit y.deRham) (ht : IsUnit t) (ht' : IsUnit t') (hF₀ : IsUnit F₀)
    (hf : IsUnit (F * w)) {γ γ' : (ℂ ≃+* ℂ) → Mat (g + g) ℤ_[l]}
    (hγ : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ G, σ z = z) → tate l A σ * t = t * γ σ)
    (hγ' : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ G, σ z = z) → tate l B σ * t' = t' * γ' σ) :
    GivesColumn G Ω (prod Z₀ A) Y (fun σ => tate l (prod Z₀ A) σ * x * x⁻¹)
      (fun σ => tate l (prod Z B) σ * prodMatrix z (1 : Mat (g + g) ℤ_[l]) * (y.tate l)⁻¹)
      (prodMatrix F₀ F * x' * x'⁻¹) (prodMatrix F₁ F₂ * prodMatrix z' (1 : Mat (g + g) ℂ) * y.deRham⁻¹)
      (fun σ => fromRows (tate l Z σ * (z * t)) (γ' σ)) γ (fromRows (F₁ * z' * P) (F₂ * Q)) (F * w) := by
  obtain ⟨c, s, hc, hs, H⟩ := H
  refine ⟨(c * s : ℤ), fromBlocks (s • 1 : Mat (g + g) ℤ_[l]) 0 0 (c • t'⁻¹) *
    (fromRows (product A B).fst (product A B).snd).map (Int.cast : ℤ → ℤ_[l]),
    (product A B).inr.map (Int.cast : ℤ → ℤ_[l]) * t, fromCols (product A B).inl (product A B).inr,
    s • (product A B).snd, by simp [hc, hs], fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, adic, deRham⟩ := H φ hφ
  refine ⟨ψ * (product A B).snd, Varieties.isHom_mul hψ (product Z₀ A).isHom_snd, fun σ k => ?_, ?_⟩
  · have unit {X : Mat g ℂ} (h : IsRational G X) :=
      isUnit_of_isTateMatrix hl h.1 h.1 (isTateMatrix_tate l h.1 (h.2 σ k))
    have cancel {m n o : Type} [Fintype m] [Fintype n] [DecidableEq m] {p : Matrix m n ℤ} {i : Matrix n m ℤ}
        (h : p * i = 1) (X : Matrix m o ℤ_[l]) :
        p.map (Int.cast : ℤ → ℤ_[l]) * (i.map (Int.cast : ℤ → ℤ_[l]) * X) = X := by
      rw [← Matrix.mul_assoc, ← map_intCast_mul, h]
      simp
    simp only [← Matrix.mul_smul] at adic
    beta_reduce
    rw [tate_prod hl hZ₀.1 hA.1 (hZ₀.2 σ k) (hA.2 σ k), tate_prod hl hZ.1 hB.1 (hZ.2 σ k) (hB.2 σ k),
      transport_column A B hx.1 hy.1 (unit hZ₀) (unit hA) ht adic, hγ σ k, Matrix.mul_inv_rev,
      Int.cast_smul_eq_zsmul]
    rw [isUnit_iff_isUnit_det] at ht ht'
    simp only [Matrix.mul_assoc, cancel (projections_mul_inclusions A B), cancel (product A B).snd_mul_inr,
      nonsing_inv_mul _ ht, Matrix.mul_one, Matrix.mul_smul, hγ' σ k]
    rw [← Matrix.mul_assoc, ← Matrix.smul_mul (c * s), fromBlocks_mul_fromRows]
    simp only [Matrix.smul_mul _ (_ : Mat _ _), Matrix.mul_smul, Matrix.zero_mul, Matrix.one_mul, smul_zero, add_zero,
      zero_add, nonsing_inv_mul_cancel_left _ _ ht', smul_smul, mul_comm s c]
    congr 1
    ext (i | i) j <;> rfl
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_smul] at deRham
  rw [transport_column A B hx.2 hy.2 hF₀ (isUnit_of_mul_isUnit_left hf) (isUnit_of_mul_isUnit_right hf) deRham,
    Matrix.map_smul _ s (by simp)]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Periods
