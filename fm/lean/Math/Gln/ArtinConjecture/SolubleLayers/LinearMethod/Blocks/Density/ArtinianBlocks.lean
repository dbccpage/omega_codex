import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.InductionOnPlaces
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.ArtinianPolynomials
open Filter Topology Function
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Blk.Red
open Chars
variable {p : ℕ} [Fact p.Prime] {C A G V X : Type} [Fintype V]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
variable [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedAlgebra C A] [IsScalarTower (PadicAlgCl p) C A] [IsLocalRing A] [FiniteDimensional C A]
open IsLocalRing
set_option maxHeartbeats 1000000
variable (hp : p ≠ 2) {f : A →ₐ[C] C} (hf : ∀ a, IsUnit a ↔ f a ≠ 0)

variable (p f) in
theorem lin : IsLin p (f : A →+* C) := (f.restrictScalars (PadicAlgCl p)).commutes

theorem spec_twist {K : PField p} {η : Kˣ →ₜ* Aˣ} {η'} (h : Spec (f : A →+* C) η η') {G : Type} [CommGroup G] [TopologicalSpace G] (φ) (χ : Chars G C) :
    Spec (f : A →+* C) (twist η φ χ) (twist η' φ χ) := ⟨h.hom, fun u => by simp [← h.eq]⟩

include p in
theorem large (χ : Chars G C) : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r ∧ r < 1 ∧ χ ∈ ball C .univ r :=
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  let ⟨_, a, b, c⟩ := exists_ball χ
  mem_of_superset (Ioo_mem_nhdsLT b) fun _ l => ⟨a.trans l.1, l.2, ball_mono l.1.le c⟩

include hp hf

theorem exists_pres {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {η : Kˣ →ₜ* Aˣ} {η'} (h : Spec (f : A →+* C) η η') (φ : Kˣ →ₜ* G)
    {U : Set (Chars G C)} (hU : Affinoid U) : ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module C Y) (T : ∀ χ : Chars G C, Y → H (twist η φ χ))
      (S : ∀ χ : Chars Kˣ C, Y →ₗ[C] H (twist η' (.id _) χ)), (∀ χ y, (spec_twist h φ χ).map (T χ y) = S (χ.comp φ) y) ∧
      (∀ y, IsSec (monomials G C) U fun χ => S (χ.comp φ) y) ∧ (∀ χ ∈ U, AvoidsH2Collisions (twist η φ χ) → Surjective (T χ)) ∧
      (∀ χ ∈ U, AvoidsH2Collisions (twist η' φ χ) → Surjective (S (χ.comp φ))) ∧
      ∀ (Y' : Type) [AddCommGroup Y'] [Module C Y'] (m : Y' →ₗ[C] Y) (L), IsForm (δ := twist η φ) (monomials G C) U L → Pol U fun χ y => L χ (T χ (m y)) := by
  have fam := isFam_twist (hU.comp φ) η (.id _)
  obtain ⟨n, s, hs, sp⟩ := fam.exists_span hp
  obtain ⟨T, sec, onto⟩ : ∃ T : ∀ χ : Chars Kˣ C, (Fin n → A) →ₗ[A] H (twist η (.id _) χ), (∀ y, IsSec (monomials _ C) ((·.comp φ) '' U) (T · y)) ∧
      ∀ χ ∈ U, AvoidsH2Collisions (twist η φ χ) → Surjective (T (χ.comp φ)) := by
    refine ⟨fun χ => Fintype.linearCombination A (s · χ), fun y => ?_, fun χ m o v =>
      (Submodule.mem_span_range_iff_exists_fun A).1 ((sp _ ⟨χ, m, rfl⟩ o).ge trivial)⟩
    exact (Finset.sum_induction (s := .univ) (fun i χ => y i • s i χ) (IsSec _ _) (fun _ _ => .add) fam.isSec_zero
      fun i _ => (hs i).smul (.const (y i))).congr fun _ _ => Finset.sum_apply ..
  replace sec y := (sec y).comp hU.unif (·.comp φ) (Set.mapsTo_image _ _) (by rintro _ ⟨u, rfl⟩; exact (Approx.apply (φ u)).unif)
  have sm χ (c : C) (y : Fin n → A) : T χ (c • y) = algebraMap C A c • T χ y := by rw [← map_smul, algebraMap_smul]
  let S χ : (Fin n → A) →ₗ[C] H (twist η' (.id _) χ) := ⟨⟨fun y => (spec_twist h _ χ).map (T χ y), by simp⟩, fun c y => by
    simp only [sm, map_smulₛₗ]; simp⟩
  refine ⟨_, _, _, fun χ => T (χ.comp φ), S, fun _ _ => rfl, fun y => (sec y).map f fun χ => spec_twist h _ (χ.comp φ), onto, fun χ m o => ?_,
    fun Y _ _ m L hL => ?_⟩
  · refine LinearMap.range_eq_top.1 (top_unique (((spec_twist h (.id _) (χ.comp φ)).span_eq_top hp (lin p f) o).ge.trans (Submodule.span_le.2 ?_)))
    exact Set.range_subset_iff.2 ((onto χ m fun k l => avoids_of hf (lin p f) (spec_twist h φ χ) (o k l)).forall.2 fun y => ⟨y, rfl⟩)
  have b := Module.finBasis C (Fin n → A)
  change ∀ χ : Chars G C, Module.Dual A (H (twist η (.id _) (χ.comp φ))) at L
  have e χ y : L χ (T (χ.comp φ) (m y)) = ∑ j, b.repr (m y) j • L χ (T (χ.comp φ) (b j)) := by
    conv_lhs => rw [← b.sum_repr (m y)]; simp only [map_sum, sm, map_smul]
    simp only [algebraMap_smul]
  refine (congrArg (Pol U) (funext₂ e)).mpr ?_
  induction (Finset.univ : Finset (Fin (Module.finrank C (Fin n → A)))) using Finset.cons_induction with
  | empty => exact .const (.const 0)
  | cons j _ _ k =>
    have := ((Pol.const (hL _ (sec (b j))).approx).smul (b.coord j ∘ₗ m) 0).add k
    simp only [Finset.sum_cons, add_zero] at this ⊢; exact this

variable {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)] {ι : V → Type} [∀ v, Fintype (ι v)]
  {φ : ∀ v, (K v)ˣ →ₜ* G} (hφ : Full φ)
include hφ

theorem reduce (F : ∀ v, Frame (K v)) {η : ∀ v, ι v → (K v)ˣ →ₜ* Aˣ} {η' : ∀ v, ι v → Chars (K v)ˣ C} (sp : ∀ v i, Spec (f : A →+* C) (η v i) (η' v i))
    (inj : ∀ v, Injective (η' v)) (we : ∀ v i j (σ : Emb p (K v)), wt (η' v i) σ = wt (η' v j) σ)
    (χ₀ : Chars G C) (w : ∀ v i (σ : Emb p (K v)), ∃ k : ℤ, wt (twist (η' v i) (φ v) χ₀) σ = k) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ (Z : Set (Chars G C)) P χ, IsPolyAt (fun a : Σ v, ι v × Emb p (K v) => twist (η a.1 a.2.1) (φ a.1)) P (ball C .univ r) Z χ →
      χ ∈ ball C .univ r → (∀ χ ∈ Z, χ / χ₀ ∈ ball C .univ ε → (∀ v i (σ : Emb p (K v)), ∃ k > N, wt (twist (η' v i) (φ v) χ) σ = k) →
        ∀ c : (Σ v, ι v × Emb p (K v)) → C, ∃ x, P χ x = 0 ∧ ∀ a : Σ v, ι v × Emb p (K v),
          (spec_twist (sp a.1 a.2.1) (φ a.1) χ).map (x a) = c a • (F a.1).exp (twist (η' a.1 a.2.1) (φ a.1) χ) a.2.2) →
      (∀ v i, AvoidsH2Collisions (twist (η v i) (φ v) χ)) → ∀ x, P χ x = 0 := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) C := .of_algebraMap_eq' rfl
  obtain ⟨t, t0, tε, t1⟩ := ((ge_mem_nhds hε).and (gt_mem_nhds one_pos)).exists_gt
  obtain ⟨ν, mν, unr, gen⟩ := exists_unr hφ (fun v i => twist (η' v i) (φ v) χ₀ primeUnit₂) t0
  have tw v i : twist (η' v i) (φ v) (χ₀ * ν) = twist (η' v i) (φ v) χ₀ * ν.comp (φ v) := ext_val (by simp [mul_assoc])
  filter_upwards [large (χ₀ * ν), places hp N hφ F η' inj we (χ₀ * ν)
    (fun v i σ => by rw [tw, wt_mul, wt_of_unramified (δ := ν.comp (φ v)) (unr v), add_zero]; exact w v i σ) fun v i => by rw [tw]; exact gen v i]
    with r ⟨r0, r1, m₀⟩ pl Z P χ hP mχ h o x
  have aff := affinoid_ball (C := C) (G := G) r1
  obtain ⟨g, Q, hg, g0, hQ, e⟩ := hP
  choose Y _ _ T S TS sec sT sS fm using fun v i => exists_pres hp hf (sp v i) (φ v) aff
  have pol {Q} (hQ : IsPoly (monomials G C) (ball C .univ r) (fun a : Σ v, ι v × Emb p (K v) => twist (η a.1 a.2.1) (φ a.1)) Q) :
      Pol (ball C .univ r) fun χ (y : ∀ v (a : ι v × Emb p (K v)), Y v a.1) => Q χ fun a => T a.1 a.2.1 χ (y a.1 a.2) := by
    induction hQ with
    | const h => exact .const h.approx
    | form a h => exact fm a.1 a.2.1 (∀ v (a : ι v × Emb p (K v)), Y v a.1) ⟨⟨(· a.1 a.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩ _ h
    | add _ _ a b => exact a.add b
    | mul _ _ a b => exact a.mul aff b
  replace hQ := poly_smul hg.unif hQ
  let I := Ideal.span {z | ∃ y : ∀ v (a : ι v × Emb p (K v)), Y v a.1, ∃ χ ∈ ball C .univ r, (g χ • Q χ fun a => T a.1 a.2.1 χ (y a.1 a.2)) = z}
  have mem {χ} (m : χ ∈ ball C .univ r) (o : ∀ v i, AvoidsH2Collisions (twist (η v i) (φ v) χ)) x : g χ • Q χ x ∈ I := by
    choose y e using fun v (a : ι v × Emb p (K v)) => sT v a.1 χ m (o v a.1) (x ⟨v, a⟩)
    exact Ideal.subset_span ⟨y, χ, m, by simp only [e]⟩
  suffices I = ⊥ by simpa [this, ← (e χ mχ g0).2, g0] using mem mχ o x
  have := IsNoetherianRing.of_finite C A
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ I (IsNoetherian.noetherian _) (Ideal.span_le.2 ?_) (maximalIdeal_le_jacobson _)
  rintro _ ⟨y, χ, m, rfl⟩
  by_contra o
  obtain ⟨l, ne, le⟩ := Submodule.exists_le_ker_of_notMem (p := (maximalIdeal A * I).restrictScalars C) o
  refine ne (pl Y S sec sS _ ((pol hQ).map ⟨l, cont p l⟩) ?_ y χ m)
  filter_upwards [tiny_basis.mem_of_mem t0, tiny_basis.mem_of_mem r0] with ψ m1 m2
  replace m1 : χ₀ * ν * ψ / χ₀ ∈ ball C .univ ε := by rw [mul_assoc, mul_div_cancel_left]; exact ball_mono tε (mul_mem_ball t1 mν m1)
  replace m2 := mul_mem_ball r1 m₀ m2
  generalize χ₀ * ν * ψ = χ at m1 m2 ⊢
  refine fun y good => le ?_
  by_cases g0 : g χ = 0
  · simp [g0]
  choose off pos c hc using good
  have off v i : Off (twist (η v i) (φ v) χ) := have a {κ} := avoids_of (κ := κ) hf (lin p f) (spec_twist (sp v i) (φ v) χ)
    ⟨fun k l => a ((off v (i, (K v).val)).1 k l), fun k l => a ((off v (i, (K v).val)).2 k l)⟩
  obtain ⟨x, x0, hx⟩ := h χ (e χ m2 g0).1 m1 (fun v i σ => pos v (i, σ)) fun a => c a.1 a.2
  have := poly_sub_mem hp hQ (fun a => off a.1 a.2.1) (mem m2 fun v i => (off v i).2) (lin p f) (fun a => spec_twist (sp a.1 a.2.1) (φ a.1) χ)
    fun a => ((TS a.1 a.2.1 χ (y a.1 a.2)).trans (hc a.1 a.2)).trans (hx a).symm
  rwa [← (e χ m2 g0).2 x, x0, smul_zero, smul_zero, sub_zero] at this

end ArtinSoluble.L.Blk.Red
