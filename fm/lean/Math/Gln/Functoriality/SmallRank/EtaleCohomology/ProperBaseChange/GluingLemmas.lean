import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.FiniteDomainIsLocal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.SmoothSectionLift
section
open PrimeSpectrum Topology
noncomputable section
namespace EtaleCohomologyTheory
section loc
variable {R P P' P'' C : Type} [CommRing R] [CommRing P] [CommRing P'] [CommRing P''] [CommRing C]
  [Algebra R P] [Algebra R P'] [Algebra R P''] [Algebra R C]

def LocAway (f : R) (β : P →ₐ[R] P') : Prop :=
  IsUnit (algebraMap R P' f) ∧ (∀ s, ∃ (n : ℕ) (a : P), f ^ n • s = β a) ∧
    ∀ a, β a = 0 → ∃ n : ℕ, f ^ n • a = 0

theorem LocAway.isLoc {f : R} {β : P →ₐ[R] P'} (h : LocAway f β) :
    letI := β.toAlgebra; IsLocalization.Away (algebraMap R P f) P' := by
  let := β.toAlgebra
  have hβ : ∀ x, algebraMap P P' x = β x := fun _ => rfl
  refine IsLocalization.Away.mk _ (by simpa [hβ] using h.1) (fun s => ?_) fun a b hab => ?_
  · obtain ⟨n, a, ha⟩ := h.2.1 s
    exact ⟨n, a, by simpa [hβ, Algebra.smul_def, mul_comm] using ha⟩
  · obtain ⟨n, hn⟩ := h.2.2 (a - b) (by simpa [hβ, sub_eq_zero] using hab)
    exact ⟨n, by simpa [Algebra.smul_def, mul_sub, sub_eq_zero] using hn⟩

theorem LocAway.exists_comap {f : R} {β : P →ₐ[R] P'} (h : LocAway f β) (y : PrimeSpectrum P)
    (hy : algebraMap R P f ∉ y.asIdeal) : ∃ z, comap β.toRingHom z = y := by
  let := β.toAlgebra
  have := h.isLoc
  have h2 : y ∈ Set.range (comap (algebraMap P P')) := by
    rw [localization_away_comap_range P' (algebraMap R P f)]; exact hy
  exact h2

theorem LocAway.exists_lift {f : R} {β : P →ₐ[R] P'} (h : LocAway f β) {X : Type}
    [TopologicalSpace X] (t : X → PrimeSpectrum P) (ht : Continuous t)
    (hy : ∀ x, algebraMap R P f ∉ (t x).asIdeal) :
    ∃ z : X → PrimeSpectrum P', Continuous z ∧ ∀ x, comap β.toRingHom (z x) = t x := by
  choose z hz using fun x => h.exists_comap (t x) (hy x)
  refine ⟨z, ?_, hz⟩
  let := β.toAlgebra
  have := h.isLoc
  rw [(localization_comap_isInducing P' (Submonoid.powers (algebraMap R P f))).continuous_iff]
  convert ht using 1
  exact funext hz

theorem LocAway.smul_cancel {g : R} (hg : IsUnit (algebraMap R P g)) (n : ℕ) {x y : P}
    (h : g ^ n • x = g ^ n • y) : x = y := by
  simp only [Algebra.smul_def, map_pow] at h
  exact (hg.pow n).mul_left_cancel h

theorem LocAway.of_mul (f g : R) [IsLocalization.Away g P] [IsLocalization.Away (f * g) P']
    (β : P →ₐ[R] P') : LocAway f β := by
  have hu : IsUnit (algebraMap R P' (f * g)) := IsLocalization.Away.algebraMap_isUnit _
  have hg : IsUnit (algebraMap R P g) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, IsUnit.mul_iff] at hu
  refine ⟨hu.1, fun s => ?_, fun a ha => ?_⟩
  · obtain ⟨n, r, h⟩ := IsLocalization.Away.surj (S := P') (f * g) s
    obtain ⟨w, hw⟩ := (hg.pow n).exists_right_inv
    refine ⟨n, w * algebraMap R P r, LocAway.smul_cancel hu.2 n ?_⟩
    rw [← map_smul, Algebra.smul_def _ (w * _), map_pow, ← mul_assoc, hw, one_mul, β.commutes, ← h]
    simp only [Algebra.smul_def, map_pow, map_mul]; ring
  · obtain ⟨n, r, h⟩ := IsLocalization.Away.surj (S := P) g a
    have h0 : algebraMap R P' r = algebraMap R P' 0 := by
      rw [← β.commutes, ← h]; simp [ha]
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (S := P') (f * g) h0
    refine ⟨k, LocAway.smul_cancel hg (k + n) ?_⟩
    have := congrArg (algebraMap R P) hk
    simp only [Algebra.smul_def, map_pow, map_mul, ← h, mul_zero, map_zero] at this ⊢
    rw [← this]; ring

theorem LocAway.pi {f : R} {β : P →ₐ[R] P'} (h : LocAway f β) (M : Type) [Finite M] :
    LocAway f (β.compLeft M) := by
  have := Fintype.ofFinite M
  refine ⟨h.1.map (algebraMap P' (M → P')), fun s => ?_, fun a ha => ?_⟩
  · choose n a ha using fun m => h.2.1 (s m)
    refine ⟨Finset.univ.sup n, fun m => f ^ (Finset.univ.sup n - n m) • a m, funext fun m => ?_⟩
    have : n m ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ m)
    simp [← ha, smul_smul, ← pow_add, Nat.sub_add_cancel this]
  · choose n hn using fun m => h.2.2 (a m) (congrFun ha m)
    refine ⟨Finset.univ.sup n, funext fun m => ?_⟩
    have : n m ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ m)
    rw [← Nat.sub_add_cancel this, pow_add, mul_smul]
    simp [hn]

theorem LocAway.comp_bij {f : R} {β : P →ₐ[R] P'} (h : LocAway f β) (θ : P' →ₐ[R] P'')
    (hθ : Function.Bijective θ) : LocAway f (θ.comp β) := by
  refine ⟨by simpa using h.1.map θ, fun s => ?_, fun a ha => ?_⟩
  · obtain ⟨s, rfl⟩ := hθ.2 s
    obtain ⟨n, a, ha⟩ := h.2.1 s
    exact ⟨n, a, by simp [← ha]⟩
  · exact h.2.2 a (hθ.1 (by simpa using ha))

theorem LocAway.glue {f : R} {α : P →ₐ[R] P''} {β : P' →ₐ[R] P''} (h : LocAway f β)
    (hf : IsUnit (algebraMap R P f)) (p : C →ₐ[R] P) (p' : C →ₐ[R] P')
    (hc : ∀ c, α (p c) = β (p' c)) (hex : ∀ u v, α u = β v → ∃ c, p c = u ∧ p' c = v)
    (hi : ∀ c, p c = 0 → p' c = 0 → c = 0) : LocAway f p := by
  refine ⟨hf, fun s => ?_, fun a ha => ?_⟩
  · obtain ⟨n, v, hv⟩ := h.2.1 (α s)
    obtain ⟨c, hc, -⟩ := hex (f ^ n • s) v (by simpa using hv)
    exact ⟨n, c, hc.symm⟩
  · obtain ⟨n, hn⟩ := h.2.2 (p' a) (by simp [← hc, ha])
    exact ⟨n, hi _ (by simp [ha]) (by simpa using hn)⟩

theorem label {M : Type} [Fintype M] (ε : M → P) (hε : CompleteOrthogonalIdempotents ε) :
    ∃ l : PrimeSpectrum P → M, IsLocallyConstant l ∧ ∀ z, ε (l z) ∉ z.asIdeal := by
  have h (z : PrimeSpectrum P) : ∃ m, ε m ∉ z.asIdeal := by
    by_contra! h
    exact z.2.ne_top ((Ideal.eq_top_iff_one _).mpr (hε.complete ▸ Ideal.sum_mem _ fun m _ => h m))
  choose l hl using h
  refine ⟨l, (IsLocallyConstant.iff_isOpen_fiber_apply).mpr fun z => ?_, hl⟩
  convert (basicOpen (ε (l z))).isOpen using 1
  ext w
  refine ⟨fun hw => (show l w = l z from hw) ▸ hl w, fun hw => ?_⟩
  by_contra hne
  have := z.2
  exact (w.2.mem_or_mem (hε.ortho (show l w ≠ l z from hne) ▸ w.asIdeal.zero_mem)).elim (hl w) hw

theorem unlabel {M : Type} [Fintype M] (l : PrimeSpectrum P → M) (hl : IsLocallyConstant l) :
    ∃ ε : M → P, CompleteOrthogonalIdempotents ε ∧ ∀ z m, ε m ∉ z.asIdeal ↔ l z = m := by
  classical
  choose ε h1 h2 using fun m => PrimeSpectrum.isClopen_iff.mp (hl.isClopen_fiber m)
  have h3 : ∀ z m, ε m ∉ z.asIdeal ↔ l z = m := fun z m => (Set.ext_iff.mp (h2 m) z).symm
  have h0 : ∀ x : P, IsIdempotentElem x → (∀ z : PrimeSpectrum P, x ∈ z.asIdeal) → x = 0 :=
    fun x hx h => hx.eq_zero_of_isNilpotent
      (nilpotent_iff_mem_prime.mpr fun J hJ => h ⟨J, hJ⟩)
  have ho : OrthogonalIdempotents ε := ⟨h1, fun i j hij => h0 _ ((h1 i).mul (h1 j)) fun z => by
    by_contra hz
    exact hij (((h3 z i).mp fun h => hz (z.asIdeal.mul_mem_right _ h)).symm.trans
      ((h3 z j).mp fun h => hz (z.asIdeal.mul_mem_left _ h)))⟩
  refine ⟨ε, ⟨ho, ?_⟩, h3⟩
  rw [eq_comm, ← sub_eq_zero]
  refine h0 _ ho.isIdempotentElem_sum.one_sub fun z => ?_
  refine (z.2.mem_or_mem (x := ε (l z)) ?_).resolve_left ((h3 z _).mpr rfl)
  rw [mul_sub, ho.mul_sum_of_mem (Finset.mem_univ _)]; simp
end loc

theorem exists_section {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] [Finite ι]
    (π : Y → X) (W : ι → Type) [∀ i, TopologicalSpace (W i)] (k : ∀ i, W i → Y)
    (hk : ∀ i, Continuous (k i)) (ho : ∀ i, IsOpenEmbedding (π ∘ k i))
    (hcl : ∀ i, IsClosed (Set.range (π ∘ k i))) (hs : ∀ x, ∃ i, x ∈ Set.range (π ∘ k i)) :
    ∃ s : X → Y, Continuous s ∧ ∀ x, π (s x) = x := by
  classical
  let S : X → Set ι := fun x => {i | x ∈ Set.range (π ∘ k i)}
  have hS : ∀ x, ∀ᶠ y in nhds x, S y = S x := by
    intro x
    have : ∀ i, ∀ᶠ y in nhds x, (y ∈ Set.range (π ∘ k i) ↔ x ∈ Set.range (π ∘ k i)) := by
      intro i
      by_cases hx : x ∈ Set.range (π ∘ k i)
      · filter_upwards [(ho i).isOpen_range.mem_nhds hx] with y hy using iff_of_true hy hx
      · filter_upwards [(hcl i).isOpen_compl.mem_nhds hx] with y hy using iff_of_false hy hx
    filter_upwards [Filter.eventually_all.mpr this] with y hy using Set.ext hy
  let idx : X → ι := fun x => (show (S x).Nonempty from hs x).some
  have hidx : ∀ x, x ∈ Set.range (π ∘ k (idx x)) := fun x => (show (S x).Nonempty from hs x).some_mem
  have hloc : ∀ x, ∀ᶠ y in nhds x, idx y = idx x := fun x => by
    filter_upwards [hS x] with y hy
    simp only [idx]
    congr 1
  choose w hw using hidx
  refine ⟨fun x => k _ (w x), continuous_iff_continuousAt.mpr fun x => ?_, hw⟩
  rw [← hw x, ← (ho (idx x)).continuousAt_iff]
  refine (hk (idx x)).continuousAt.congr ?_
  have h1 := (ho (idx x)).continuous.continuousAt (x := w x) (by rw [hw x]; exact hloc x)
  filter_upwards [h1] with v hv
  have key : ∀ i (u : W i), i = idx x → (π ∘ k i) u = (π ∘ k (idx x)) v → k (idx x) v = k i u := by
    rintro _ u rfl h
    rw [(ho _).injective h]
  exact key _ _ hv (hw _)

end EtaleCohomologyTheory
end
end
section
open Polynomial
noncomputable section
namespace EtaleCohomologyTheory
section charts
variable (A : Type) [CommRing A] [IsLocalRing A] {L : Type} [Field L] [Algebra A L]
def AdjoinIntegralClosure₂ (s : Set L) : Subalgebra A L := (integralClosure (Algebra.adjoin A s) L).restrictScalars A
def Fib (s : Set L) : Type :=
  {p : PrimeSpectrum (AdjoinIntegralClosure₂ A s) // (IsLocalRing.maximalIdeal A).map (algebraMap A (AdjoinIntegralClosure₂ A s)) ≤ p.asIdeal}
instance (s : Set L) : TopologicalSpace (Fib A s) := inferInstanceAs (TopologicalSpace (Subtype _))
def Fib.FibrePointLiesOver {s t : Set L} (q : Fib A t) (p : Fib A s) : Prop :=
  ∀ (b : L) (hs : b ∈ AdjoinIntegralClosure₂ A s) (ht : b ∈ AdjoinIntegralClosure₂ A t), (⟨b, hs⟩ : AdjoinIntegralClosure₂ A s) ∈ p.1.asIdeal ↔ (⟨b, ht⟩ : AdjoinIntegralClosure₂ A t) ∈ q.1.asIdeal
end charts
def NormalizationSpecialFibreConnected : Prop := ∀ (A : Type) [CommRing A] [HenselianLocalRing A] (L : Type) [Field L] [IsAlgClosed L]
  [Algebra A L] (x : L), x ≠ 0 → (Nonempty (Fib A {x}) ∨ Nonempty (Fib A {x⁻¹})) ∧
  ∀ (M : Type) (a : Fib A {x} → M) (a' : Fib A {x⁻¹} → M), IsLocallyConstant a → IsLocallyConstant a' →
    (∀ (q : Fib A {x, x⁻¹}) p p', q.FibrePointLiesOver A p → q.FibrePointLiesOver A p' → a p = a' p') → ∃ m, (∀ p, a p = m) ∧ ∀ p', a' p' = m
def StH1 : Prop := ∀ (A : Type) [CommRing A] [HenselianLocalRing A] (L : Type) [Field L] [IsAlgClosed L]
  [Algebra A L] (x : L) (n : ℕ), x ≠ 0 → IsUnit (n : A) →
  ∀ (M : Type) [AddCommGroup M], (∀ m : M, n • m = 0) → ∀ φ : Fib A {x, x⁻¹} → M, IsLocallyConstant φ →
    ∃ (a : Fib A {x} → M) (a' : Fib A {x⁻¹} → M), IsLocallyConstant a ∧ IsLocallyConstant a' ∧
      ∀ (q : Fib A {x, x⁻¹}) p p', q.FibrePointLiesOver A p → q.FibrePointLiesOver A p' → φ q = a p - a' p'
def HenselianImplicitFunction : Prop := ∀ (A : Type) [CommRing A] [HenselianLocalRing A] (N : ℕ) (R : Type) [CommRing R]
  [Algebra A R] [Algebra (MvPolynomial (Fin N) A) R] [IsScalarTower A (MvPolynomial (Fin N) A) R]
  [Algebra.Etale (MvPolynomial (Fin N) A) R] (p : R →ₐ[A] IsLocalRing.ResidueField A),
  (∀ i, p (algebraMap (MvPolynomial (Fin N) A) R (MvPolynomial.X i)) = 0) →
  ∀ (Q : Type) [AddCommGroup Q] [Module R Q] [Module.Finite R Q] (q : Q) (e : Fin N → Q),
  q - ∑ i, algebraMap (MvPolynomial (Fin N) A) R (MvPolynomial.X i) • e i ∈
    (IsLocalRing.maximalIdeal A).map (algebraMap A R) • (⊤ : Submodule R Q) →
  Submodule.span R (Set.range e) ⊔ RingHom.ker p • ⊤ = ⊤ →
  ∃ ε : R →ₐ[A] A, (∀ r, IsLocalRing.residue A (ε r) = p r) ∧ q ∈ RingHom.ker ε • (⊤ : Submodule R Q)
def IsAbsIntClosedQuotient (R : Type) [CommRing R] : Prop := ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (B : Subring L)
  (π : B →+* R), Function.Surjective π ∧ ∀ y : L, IsIntegral B y → y ∈ B
def AbsIntClosedQuotientLocalization : Prop := ∀ (R : Type) [CommRing R], IsAbsIntClosedQuotient R → ∀ f : R, IsAbsIntClosedQuotient (Localization.Away f)
def AbsIntClosedEtaleSplitting : Prop := ∀ (R : Type) [CommRing R], IsAbsIntClosedQuotient R → ∀ (C : Type) [CommRing C] [Algebra R C]
  [Algebra.Etale R C], ∃ (n : ℕ) (e : Fin n → C), CompleteOrthogonalIdempotents e ∧ ∀ i,
    AlgebraicGeometry.IsOpenImmersion (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap R (Localization.Away (e i)))))
def AbsIntClosedMayerVietorisH1Vanishing : Prop := ∀ (R : Type) [CommRing R], IsAbsIntClosedQuotient R → ∀ f g : R, f + g = 1 → ∀ (n : ℕ), n ≠ 0 →
  ∀ (M : Type) [AddCommGroup M], (∀ m : M, n • m = 0) →
  ∀ φ : {p : PrimeSpectrum R // f ∉ p.asIdeal ∧ g ∉ p.asIdeal} → M, IsLocallyConstant φ →
    ∃ (a : {p : PrimeSpectrum R // f ∉ p.asIdeal} → M) (a' : {p : PrimeSpectrum R // g ∉ p.asIdeal} → M),
      IsLocallyConstant a ∧ IsLocallyConstant a' ∧ ∀ p, φ p = a ⟨p.1, p.2.1⟩ - a' ⟨p.1, p.2.2⟩
def TsenNormSurjective : Prop := ∀ (k K L : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Field L] [Algebra K L]
  [FiniteDimensional K L], Algebra.trdeg k K ≤ 1 → Function.Surjective (Algebra.norm K : L → K)
end EtaleCohomologyTheory
end
end
section
open Polynomial TensorProduct
noncomputable section
namespace EtaleCohomologyTheory

theorem etale_lift (B R C : Type) [CommRing B] [CommRing R] [CommRing C] [Algebra B R]
    [Algebra R C] [Algebra B C] [IsScalarTower B R C] [Algebra.Etale R C]
    (h : Function.Surjective (algebraMap B R)) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra B D) (_ : Algebra.Etale B D) (ψ : D →ₐ[B] C),
      Function.Surjective ψ := by
  classical
  have := Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp ‹Algebra.Etale R C›
  obtain ⟨ι, σ, _, _, P, hP⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := 0) (R := R) (S := C)
  have : P.HasCoeffs B := ⟨fun x _ => h x⟩
  let P0 := P.toPreSubmersivePresentation.ofHasCoeffs B
  let D0 := P.ModelOfHasCoeffs B
  let Δ : D0 := P0.jacobian
  have hΔ : IsUnit (algebraMap D0 (Localization.Away Δ) Δ) :=
    IsLocalization.Away.algebraMap_isUnit _
  let Q : Algebra.SubmersivePresentation B (Localization.Away Δ) _ _ :=
    { toPreSubmersivePresentation := .comp (.localizationAway (Localization.Away Δ) Δ) P0,
      jacobian_isUnit := by simpa [Algebra.smul_def, -isUnit_map_iff, hΔ] }
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 B (Localization.Away Δ) :=
    Q.isStandardSmoothOfRelativeDimension (by
      simp only [Algebra.PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension, Q]
      simpa [Algebra.Presentation.dimension] using hP)
  let ψ0 : D0 →ₐ[B] C := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval P.val) (by
    intro a ha
    refine (show _ ≤ RingHom.ker (MvPolynomial.aeval (R := B) P.val) from ?_) ha
    rw [Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    exact P.aeval_val_relationOfHasCoeffs B r)
  have hψ0 : ∀ x, ψ0 (Ideal.Quotient.mk _ x) = MvPolynomial.aeval P.val x := fun _ => rfl
  have hu : IsUnit (ψ0 Δ) := by
    let : Fintype σ := Fintype.ofFinite _
    have : Δ = Ideal.Quotient.mk _ (P.jacobianOfHasCoeffs B) := by
      simp only [Δ]
      rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
      rfl
    rw [this, hψ0, P.aeval_jacobianOfHasCoeffs]
    exact P.jacobian_isUnit
  refine ⟨Localization.Away Δ, inferInstance, inferInstance, inferInstance,
    IsLocalization.liftAlgHom (M := Submonoid.powers Δ) (f := ψ0) ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    simpa using hu.pow n
  · intro c
    obtain ⟨p, rfl⟩ := P.aeval_val_surjective c
    obtain ⟨q, rfl⟩ := MvPolynomial.map_surjective _ h p
    refine ⟨algebraMap D0 _ (Ideal.Quotient.mk _ q), ?_⟩
    simp [hψ0, MvPolynomial.aeval_map_algebraMap]

theorem isAlgClosed_frac (L : Type) [Field L] [IsAlgClosed L] (B : Subring L)
    (hB : ∀ y : L, IsIntegral B y → y ∈ B) :
    IsAlgClosed (FractionRing B) ∧ IsIntegrallyClosed B := by
  let K := FractionRing B
  let : Algebra K L := (IsFractionRing.lift (A := B) (g := B.subtype) Subtype.val_injective).toAlgebra
  have : IsScalarTower B K L := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (A := B) (g := B.subtype) Subtype.val_injective x).symm
  constructor
  · refine IsAlgClosed.of_exists_root _ fun p hp hi => ?_
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero L p (degree_pos_of_irreducible hi).ne'
    have h1 : IsAlgebraic K y := ⟨p, hp.ne_zero, hy⟩
    have h2 : IsAlgebraic B y := (IsFractionRing.isAlgebraic_iff B K L).mpr h1
    obtain ⟨b, hb, hi⟩ := h2.exists_integral_multiple
    have hb' : (b : L) ≠ 0 := by simpa using hb
    refine ⟨algebraMap B K ⟨_, hB _ hi⟩ / algebraMap B K b, (algebraMap K L).injective ?_⟩
    rw [map_zero, ← hy, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    congr 2
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    change ((b : L) * y) / (b : L) = y
    field_simp
  · refine (isIntegrallyClosed_iff K).mpr fun {x} hx => ?_
    refine ⟨⟨_, hB _ hx.algebraMap⟩, (algebraMap K L).injective ?_⟩
    rw [← IsScalarTower.algebraMap_apply]; rfl

theorem isAbsIntClosedQuotient_of_surjective (B R : Type) [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [CommRing R]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra B K] [IsFractionRing B K]
    (π : B →+* R) (hπ : Function.Surjective π) : IsAbsIntClosedQuotient R := by
  let e := (algebraMap B K).rangeRestrict
  have he : Function.Bijective e :=
    ⟨fun a b h => IsFractionRing.injective B K (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
  let e' := RingEquiv.ofBijective e he
  refine ⟨K, inferInstance, inferInstance, (algebraMap B K).range, π.comp e'.symm.toRingHom,
    hπ.comp e'.symm.surjective, fun y hy => ?_⟩
  have : IsIntegral B y := by
    refine (RingEquiv.isIntegral_iff e' ?_ y).mpr hy
    ext; rfl
  exact IsIntegrallyClosed.algebraMap_eq_of_integral this

theorem stAicLoc : AbsIntClosedQuotientLocalization := by
  rintro R _ ⟨L, _, _, B, π, hπ, hB⟩ f
  obtain ⟨b, rfl⟩ := hπ f
  by_cases hb : b = 0
  · have : Subsingleton (Localization.Away (π b)) := by
      apply IsLocalization.subsingleton (M := Submonoid.powers (π b))
      exact ⟨1, by simp [hb]⟩
    exact ⟨L, inferInstance, inferInstance, B, (algebraMap R _).comp π,
      fun x => ⟨0, Subsingleton.elim _ _⟩, hB⟩
  obtain ⟨h1, h2⟩ := isAlgClosed_frac L B hB
  have hle : Submonoid.powers b ≤ nonZeroDivisors B :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hb
  have : IsDomain (Localization.Away b) := IsLocalization.isDomain_localization hle
  have : IsIntegrallyClosed (Localization.Away b) :=
    isIntegrallyClosed_of_isLocalization _ (Submonoid.powers b) hle
  let := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away b) (FractionRing B)
    _ _ hle
  have := IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.Away b)
    (FractionRing B) _ _ hle
  have : IsFractionRing (Localization.Away b) (FractionRing B) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers b) _ _
  have : IsLocalization (Submonoid.map π (Submonoid.powers b)) (Localization.Away (π b)) := by
    simp only [Submonoid.map_powers]
    infer_instance
  exact isAbsIntClosedQuotient_of_surjective (Localization.Away b) _ (FractionRing B) _
    (IsLocalization.map_surjective_of_surjective (Submonoid.powers b) (Localization.Away b) _ hπ)

end EtaleCohomologyTheory
end
end
section
open Polynomial TensorProduct
noncomputable section
namespace EtaleCohomologyTheory

theorem split_domain (B K D : Type) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Field K] [IsAlgClosed K] [Algebra B K] [IsFractionRing B K]
    [CommRing D] [Algebra B D] [Algebra.Etale B D] :
    ∃ (n : ℕ) (e : Fin n → D), CompleteOrthogonalIdempotents e ∧
      ∀ i d, ∃ b b' : B, b ≠ 0 ∧ b • (d * e i) = b' • e i := by
  classical
  let ι := PrimeSpectrum (K ⊗[B] D)
  have : Module.Finite K (K ⊗[B] D) := Algebra.FormallyUnramified.finite_of_free K _
  have : IsArtinianRing (K ⊗[B] D) := isArtinian_of_tower K inferInstance
  have : Fintype ι := Fintype.ofFinite _
  let Φ : D ⊗[B] K ≃ₐ[B] (ι → K) := (Algebra.TensorProduct.comm B D K).trans
    ((Algebra.FormallyEtale.equivPiOfIsSepClosed K (K ⊗[B] D)).restrictScalars B)
  let j : D →ₐ[B] (ι → K) := Φ.toAlgHom.comp Algebra.TensorProduct.includeLeft
  have hj : Function.Injective j := Φ.injective.comp
    (Algebra.TensorProduct.includeLeft_injective (S := B) (IsFractionRing.injective B K))
  have h1 : ∀ z : D ⊗[B] integralClosure B K, ∃ d : D,
      (toIntegralClosure B D K z : D ⊗[B] K) = d ⊗ₜ 1 := by
    intro z
    induction z with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by simp [ha, hb, add_tmul]⟩
    | tmul x y =>
      obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (K := K) y.2
      refine ⟨b • x, ?_⟩
      change x ⊗ₜ (y : K) = _
      rw [← hb, smul_tmul, Algebra.algebraMap_eq_smul_one]
  have h2 : ∀ i : ι, ∃ d, j d = Pi.single i 1 := by
    intro i
    have hi : IsIdempotentElem (Φ.symm (Pi.single i 1)) := by
      refine IsIdempotentElem.map (f := Φ.symm) ?_
      simp [IsIdempotentElem, ← Pi.single_mul]
    have : IsIntegral D (Φ.symm (Pi.single i 1)) := by
      refine ⟨X ^ 2 - X, by monicity!, ?_⟩
      simp [sq, hi.eq]
    obtain ⟨z, hz⟩ := (toIntegralClosure_bijective_of_smooth (R := B) (S := D) (B := K)).2 ⟨_, this⟩
    obtain ⟨d, hd⟩ := h1 z
    refine ⟨d, ?_⟩
    rw [hz] at hd
    change Φ (d ⊗ₜ 1) = _
    rw [← hd]; simp
  choose e he using h2
  have hc : CompleteOrthogonalIdempotents e := by
    rw [← CompleteOrthogonalIdempotents.map_injective_iff j.toRingHom hj]
    convert CompleteOrthogonalIdempotents.single (fun _ : ι => K)
    exact he _
  refine ⟨_, e ∘ (Fintype.equivFin ι).symm, (CompleteOrthogonalIdempotents.equiv _).mpr hc, ?_⟩
  intro i d
  simp only [Function.comp]
  generalize (Fintype.equivFin ι).symm i = i
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective B (j d i)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb1 : algebraMap B K b ≠ 0 := by simpa using hb0
  refine ⟨b, a, hb0, hj ?_⟩
  rw [map_smul, map_smul, map_mul, he]
  ext k
  by_cases hk : k = i
  · subst hk
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.single_eq_same, ← hab, Algebra.smul_def]
    field_simp
  · simp [hk]

theorem hom_ext_of_flat {B D T : Type} [CommRing B] [IsDomain B] [CommRing D] [Algebra B D]
    [Module.Flat B D] [CommRing T] [Algebra B T] (e : D)
    (h : ∀ d, ∃ b b' : B, b ≠ 0 ∧ b • (d * e) = b' • e) (u v : D →ₐ[B] T)
    (hu : u e = 1) (hv : v e = 1) (d : D) : u d = v d := by
  obtain ⟨b, b', hb, h⟩ := h d
  have h1 : b • ((d * e) ⊗ₜ[B] e) = b • (e ⊗ₜ[B] (d * e) : D ⊗[B] D) := by
    rw [smul_tmul', h, ← tmul_smul, h, smul_tmul]
  have h2 := (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := D ⊗[B] D)
    (mem_nonZeroDivisors_of_ne_zero hb)) h1
  have := congrArg (Algebra.TensorProduct.lift u v fun _ _ => .all _ _) h2
  simpa [hu, hv] using this

open AlgebraicGeometry CategoryTheory in
theorem stAicSplit : AbsIntClosedEtaleSplitting := by
  rintro R _ ⟨L, _, _, B, π, hπ, hB⟩ C _ _ _
  obtain ⟨h1, h2⟩ := isAlgClosed_frac L B hB
  let := π.toAlgebra
  let : Algebra B C := ((algebraMap R C).comp π).toAlgebra
  have : IsScalarTower B R C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨D, _, _, _, ψ, hψ⟩ := etale_lift B R C hπ
  obtain ⟨n, e, he, h⟩ := split_domain B (FractionRing B) D
  refine ⟨n, ψ ∘ e, he.map ψ.toRingHom, fun i => ?_⟩
  let A := Localization.Away ((ψ ∘ e) i)
  have hA : algebraMap C A (ψ (e i)) = 1 :=
    (IsIdempotentElem.iff_eq_one_of_isUnit
      (IsLocalization.Away.algebraMap_isUnit (S := A) ((ψ ∘ e) i))).mp
      ((he.idem i).map ((algebraMap C A).comp ψ.toRingHom))
  have hE : Algebra.Etale R A :=
    have : Algebra.Etale C A := Algebra.Etale.of_isLocalizationAway ((ψ ∘ e) i)
    Algebra.Etale.comp R C A
  have hepi : Algebra.IsEpi R A := by
    rw [Algebra.isEpi_iff_forall_one_tmul_eq]
    let w : D →ₐ[B] A := (IsScalarTower.toAlgHom B C A).comp ψ
    have key := hom_ext_of_flat (e i) (h i)
      (((Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).restrictScalars B).comp w)
      (((Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).restrictScalars B).comp w)
      (by simp [w, hA, Algebra.TensorProduct.one_def]) (by simp [w, hA, Algebra.TensorProduct.one_def])
    have : (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toRingHom =
        (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers ((ψ ∘ e) i))
      ext c
      obtain ⟨d, rfl⟩ := hψ c
      exact key d
    intro a
    exact congr($this a)
  have : Epi (CommRingCat.ofHom (algebraMap R A)) := CommRingCat.epi_iff_epi.mpr hepi
  have : Mono (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
    have : Mono (CommRingCat.ofHom (algebraMap R A)).op := inferInstance
    exact Scheme.Spec.map_mono (CommRingCat.ofHom (algebraMap R A)).op
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr hE)
  exact IsOpenImmersion.of_flat_of_mono _

end EtaleCohomologyTheory
end
end
section
open Polynomial Submodule
noncomputable section
namespace EtaleCohomologyTheory
variable {R : Type} [CommRing R] {L : Type} [Field L] [Algebra R L]

theorem isInt_iff (D : Subalgebra R L) (z : L) :
    IsIntegral D z ↔ ∃ p : L[X], p.Monic ∧ (∀ n, p.coeff n ∈ D) ∧ p.eval z = 0 := by
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨p.map (algebraMap D L), hp.map _, fun n => ?_, by rwa [eval_map]⟩
    rw [coeff_map]; exact (p.coeff n).2
  · rintro ⟨p, hp, hc, h⟩
    have : p ∈ Polynomial.lifts (algebraMap D L) := by
      rw [lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hc n⟩, rfl⟩
    obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic this hp
    exact ⟨q, hq, by rwa [eval_map] at h⟩

theorem mem_adjoinIntegralClosure {s : Set L} {z : L} : z ∈ AdjoinIntegralClosure₂ R s ↔ IsIntegral (Algebra.adjoin R s) z := Iff.rfl

theorem isInt_mono {D E : Subalgebra R L} (h : D ≤ E) {z : L} (hz : IsIntegral D z) :
    IsIntegral E z := by
  obtain ⟨p, h1, h2, h3⟩ := (isInt_iff D z).1 hz
  exact (isInt_iff E z).2 ⟨p, h1, fun n => h (h2 n), h3⟩

theorem Bc_le_Bc_of_subset {s t : Set L} (h : s ⊆ t) : AdjoinIntegralClosure₂ R s ≤ AdjoinIntegralClosure₂ R t :=
  fun _ hz => isInt_mono (Algebra.adjoin_mono h) hz

theorem adjoin_le_adjoinIntegralClosure (s : Set L) : Algebra.adjoin R s ≤ AdjoinIntegralClosure₂ R s :=
  fun z hz => isIntegral_algebraMap (x := (⟨z, hz⟩ : Algebra.adjoin R s))

theorem adj_shift {x y : L} (hxy : x * y = 1) {z : L} (hz : z ∈ Algebra.adjoin R {x, y}) :
    ∀ᶠ n : ℕ in Filter.atTop, x ^ n * z ∈ Algebra.adjoin R {x} := by
  have hx : x ∈ Algebra.adjoin R {x} := Algebra.subset_adjoin rfl
  induction hz using Algebra.adjoin_induction with
  | mem z h =>
    rcases h with rfl | rfl
    · exact .of_forall fun n => mul_mem (pow_mem hx n) hx
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [pow_succ, mul_assoc, hxy, mul_one]; exact pow_mem hx k
  | algebraMap r => exact .of_forall fun n => mul_mem (pow_mem hx n) (Subalgebra.algebraMap_mem _ r)
  | add a b _ _ ha hb => filter_upwards [ha, hb] with n h1 h2; rw [mul_add]; exact add_mem h1 h2
  | mul a b _ _ ha hb =>
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ha.and hb)
    filter_upwards [Filter.eventually_ge_atTop (N + N)] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have : x ^ (N + N + k) * (a * b) = x ^ k * ((x ^ N * a) * (x ^ N * b)) := by ring
    rw [this]
    exact mul_mem (pow_mem hx k) (mul_mem (hN N le_rfl).1 (hN N le_rfl).2)

theorem exists_pow_mul_mem_Bc_singleton {x y : L} (hxy : x * y = 1) {z : L} (hz : z ∈ AdjoinIntegralClosure₂ R {x, y}) :
    ∃ N : ℕ, ∀ n ≥ N, x ^ n * z ∈ AdjoinIntegralClosure₂ R {x} := by
  have hx : x ∈ Algebra.adjoin R {x} := Algebra.subset_adjoin rfl
  obtain ⟨p, h1, h2, h3⟩ := (isInt_iff _ z).1 hz
  have : ∀ᶠ n : ℕ in Filter.atTop, ∀ i ∈ Finset.range p.natDegree,
      x ^ n * p.coeff i ∈ Algebra.adjoin R {x} :=
    (Filter.eventually_all_finset _).2 fun i _ => adj_shift hxy (h2 i)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 this
  refine ⟨N, fun n hn => (isInt_iff _ _).2 ⟨p.scaleRoots (x ^ n), (monic_scaleRoots_iff _).2 h1,
    fun i => ?_, ?_⟩⟩
  · rw [coeff_scaleRoots]
    rcases lt_trichotomy i p.natDegree with h | rfl | h
    · rw [← pow_mul, mul_comm]
      exact hN _ (hn.trans (Nat.le_mul_of_pos_right _ (by omega))) i (Finset.mem_range.2 h)
    · simp [h1.coeff_natDegree, one_mem]
    · simp [coeff_eq_zero_of_natDegree_lt h, zero_mem]
  · rw [scaleRoots_eval_mul, h3, mul_zero]

theorem fin_one {x y : L} (hxy : x * y = 1) {g : L} (hg : g ∈ AdjoinIntegralClosure₂ R {x, y}) :
    ∃ N : Submodule R L, N.FG ∧ ∀ d ∈ Algebra.adjoin R {x, y},
      d * g ∈ (AdjoinIntegralClosure₂ R {x}).toSubmodule ⊔ (AdjoinIntegralClosure₂ R {y}).toSubmodule ⊔ N := by
  obtain ⟨n1, h1⟩ := exists_pow_mul_mem_Bc_singleton hxy hg
  obtain ⟨n2, h2⟩ := exists_pow_mul_mem_Bc_singleton (R := R) (x := y) (y := x) (by rw [mul_comm, hxy]) (z := g)
    (by rwa [Set.pair_comm])
  let F : Set L := (fun k => x ^ k * g) '' Set.Iio n1 ∪ (fun k => y ^ k * g) '' Set.Iio n2
  refine ⟨span R F, fg_span (((Set.finite_Iio _).image _).union ((Set.finite_Iio _).image _)), ?_⟩
  set W := (AdjoinIntegralClosure₂ R {x}).toSubmodule ⊔ (AdjoinIntegralClosure₂ R {y}).toSubmodule ⊔ span R F
  have hx : ∀ k, x ^ k * g ∈ W := fun k => by
    rcases lt_or_ge k n1 with h | h
    · exact mem_sup_right (subset_span (Or.inl ⟨k, h, rfl⟩))
    · exact mem_sup_left (mem_sup_left (h1 k h))
  have hy : ∀ k, y ^ k * g ∈ W := fun k => by
    rcases lt_or_ge k n2 with h | h
    · exact mem_sup_right (subset_span (Or.inr ⟨k, h, rfl⟩))
    · exact mem_sup_left (mem_sup_right (h2 k h))
  intro d hd
  have hd' : d ∈ span R (Submonoid.closure ({x, y} : Set L) : Set L) := by
    rw [← Algebra.adjoin_eq_span]; exact hd
  clear hd
  induction hd' using span_induction with
  | mem z h =>
    obtain ⟨a, b, rfl⟩ := (Submonoid.mem_closure_pair _ _ _).1 h
    rcases le_total a b with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add, ← mul_assoc, ← mul_pow, hxy, one_pow, one_mul]; exact hy k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add, mul_right_comm (x ^ b), ← mul_pow, hxy, one_pow, one_mul]; exact hx k
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact smul_mem _ r ha

theorem fin_all {x y : L} (hxy : x * y = 1) {F : Set L} (hF : F.Finite) (h : F ⊆ AdjoinIntegralClosure₂ R {x, y}) :
    ∃ (T : Subalgebra R L) (N : Submodule R L), F ⊆ T ∧ N.FG ∧
      T.toSubmodule ≤ (AdjoinIntegralClosure₂ R {x}).toSubmodule ⊔ (AdjoinIntegralClosure₂ R {y}).toSubmodule ⊔ N := by
  classical
  set D := Algebra.adjoin R ({x, y} : Set L)
  obtain ⟨G, hG⟩ := fg_adjoin_of_finite (R := D) hF (fun z hz => h hz)
  have hG' : ∀ g ∈ G, g ∈ AdjoinIntegralClosure₂ R {x, y} := fun g hg => by
    have : g ∈ Algebra.adjoin D F := by
      change g ∈ (Algebra.adjoin D F).toSubmodule
      rw [← hG]; exact subset_span hg
    exact Algebra.adjoin_le (S := integralClosure D L) (fun z hz => h hz) this
  choose! N hN1 hN2 using fun g hg => fin_one hxy (hG' g hg)
  refine ⟨(Algebra.adjoin D F).restrictScalars R, G.sup N, Algebra.subset_adjoin,
    fg_finset_sup _ _ hN1, fun z hz => ?_⟩
  have hz' : z ∈ span D (G : Set L) := by rw [hG]; exact hz
  obtain ⟨c, -, rfl⟩ := (mem_span_finset).1 hz'
  refine sum_mem fun g hg => ?_
  have hle := sup_le_sup_left (Finset.le_sup (f := N) hg)
    ((AdjoinIntegralClosure₂ R {x}).toSubmodule ⊔ (AdjoinIntegralClosure₂ R {y}).toSubmodule)
  exact hle (hN2 g hg _ (c g).2)

theorem mul_mem_smul_of_forall_mul_mem {I : Ideal R} {P N : Submodule R L} {w z : L} (h : ∀ p ∈ P, p * w ∈ N)
    (hz : z ∈ I • P) : z * w ∈ I • N := by
  refine smul_induction_on hz (fun a ha n hn => ?_) (fun a b ha hb => ?_)
  · rw [smul_mul_assoc]; exact smul_mem_smul ha (h n hn)
  · rw [add_mul]; exact add_mem ha hb

theorem mul_mem_smul_toSubmodule₂ {I : Ideal R} {T : Subalgebra R L} {w z : L} (hz : z ∈ I • T.toSubmodule)
    (h : w ∈ T) : z * w ∈ I • T.toSubmodule := mul_mem_smul_of_forall_mul_mem (fun _ hp => T.mul_mem hp h) hz

theorem smul_fin {I : Ideal R} {P : Submodule R L} {z : L} (hz : z ∈ I • P) :
    ∃ F : Set L, F.Finite ∧ F ⊆ P ∧ z ∈ I • span R F := by
  refine smul_induction_on hz (fun a ha n hn => ?_) ?_
  · exact ⟨{n}, Set.finite_singleton _, by simpa, smul_mem_smul ha (subset_span rfl)⟩
  · rintro a b ⟨F, h1, h2, h3⟩ ⟨G, g1, g2, g3⟩
    exact ⟨F ∪ G, h1.union g1, Set.union_subset h2 g2,
      add_mem (smul_mono_right _ (span_mono Set.subset_union_left) h3)
        (smul_mono_right _ (span_mono Set.subset_union_right) g3)⟩
end EtaleCohomologyTheory
end
end
section
open Polynomial Submodule
noncomputable section
namespace EtaleCohomologyTheory
variable {R : Type} [CommRing R] {L : Type} [Field L] [Algebra R L]

theorem idempotent_iteration_step {I : Ideal R} {C : Subalgebra R L} {a : L} (ha : a ∈ C)
    (h : a * a - a ∈ I • C.toSubmodule) :
    3 * a ^ 2 - 2 * a ^ 3 ∈ C ∧ (3 * a ^ 2 - 2 * a ^ 3) - a ∈ I • C.toSubmodule ∧
    (3 * a ^ 2 - 2 * a ^ 3) * (3 * a ^ 2 - 2 * a ^ 3) - (3 * a ^ 2 - 2 * a ^ 3)
      ∈ I • C.toSubmodule := by
  have h2 : (2 : L) ∈ C := ofNat_mem C 2
  have h3 : (3 : L) ∈ C := ofNat_mem C 3
  have h4 : (4 : L) ∈ C := ofNat_mem C 4
  refine ⟨sub_mem (mul_mem h3 (pow_mem ha 2)) (mul_mem h2 (pow_mem ha 3)), ?_, ?_⟩
  · convert mul_mem_smul_toSubmodule₂ h (sub_mem (one_mem C) (mul_mem h2 ha)) using 1; ring
  · have hb : a * a - a ∈ C := sub_mem (mul_mem ha ha) ha
    convert mul_mem_smul_toSubmodule₂ h (mul_mem hb (sub_mem (mul_mem h4 hb) h3)) using 1; ring

theorem h0_core [IsNoetherianRing R] (I : Ideal R) {x y : L} (hxy : x * y = 1) {a b : L}
    (ha : a ∈ AdjoinIntegralClosure₂ R {x}) (hb : b ∈ AdjoinIntegralClosure₂ R {y}) (ha2 : a * a - a ∈ I • (AdjoinIntegralClosure₂ R {x}).toSubmodule)
    (hb2 : b * b - b ∈ I • (AdjoinIntegralClosure₂ R {y}).toSubmodule) (hab : a - b ∈ I • (AdjoinIntegralClosure₂ R {x, y}).toSubmodule) :
    ∃ ε, ε ∈ AdjoinIntegralClosure₂ R {x} ∧ ε ∈ AdjoinIntegralClosure₂ R {y} ∧ ε - a ∈ I • (AdjoinIntegralClosure₂ R {x}).toSubmodule ∧
      ε - b ∈ I • (AdjoinIntegralClosure₂ R {y}).toSubmodule := by
  have lx : AdjoinIntegralClosure₂ R {x} ≤ AdjoinIntegralClosure₂ R {x, y} := Bc_le_Bc_of_subset (by simp)
  have ly : AdjoinIntegralClosure₂ R {y} ≤ AdjoinIntegralClosure₂ R {x, y} := Bc_le_Bc_of_subset (by simp)
  obtain ⟨F1, f1, g1, h1⟩ := smul_fin hab
  obtain ⟨F2, f2, g2, h2⟩ := smul_fin ha2
  obtain ⟨T, N, hT, hN, hTN⟩ := fin_all (R := R) hxy (F := F1 ∪ F2 ∪ {a, b})
    ((f1.union f2).union (Set.toFinite _))
    (Set.union_subset (Set.union_subset g1 (fun z hz => lx (g2 hz)))
      (by rintro z (rfl | rfl); exacts [lx ha, ly hb]))
  have t1 : a - b ∈ I • T.toSubmodule := smul_mono_right _
    (span_le.2 fun z hz => hT (Or.inl (Or.inl hz))) h1
  have t2 : a * a - a ∈ I • T.toSubmodule := smul_mono_right _
    (span_le.2 fun z hz => hT (Or.inl (Or.inr hz))) h2
  set C0 := AdjoinIntegralClosure₂ R {x}
  set C1 := AdjoinIntegralClosure₂ R {y}
  have iter : ∀ j : ℕ, ∃ a' b', a' ∈ C0 ∧ b' ∈ C1 ∧ a' ∈ T ∧ b' ∈ T ∧
      a' - a ∈ I • C0.toSubmodule ∧ b' - b ∈ I • C1.toSubmodule ∧
      a' * a' - a' ∈ I • C0.toSubmodule ∧ b' * b' - b' ∈ I • C1.toSubmodule ∧
      a' * a' - a' ∈ I • T.toSubmodule ∧ a' - b' ∈ I • T.toSubmodule ∧
      a' - b' ∈ I ^ j • I • T.toSubmodule := by
    intro j
    induction j with
    | zero => exact ⟨a, b, ha, hb, hT (Or.inr (by simp)), hT (Or.inr (by simp)), by simp, by simp,
        ha2, hb2, t2, t1, by simpa using t1⟩
    | succ j ih =>
      obtain ⟨u, v, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := ih
      obtain ⟨q1, q2, q3⟩ := idempotent_iteration_step p1 p7
      obtain ⟨r1, r2, r3⟩ := idempotent_iteration_step p2 p8
      obtain ⟨s1, -, s3⟩ := idempotent_iteration_step p3 p9
      have hw : (u * u - u) * (-6) + (u - v) * (6 * u - 3 - 2 * (u - v)) ∈ I • T.toSubmodule :=
        add_mem (mul_mem_smul_toSubmodule₂ p9 (neg_mem (ofNat_mem T 6))) (mul_mem_smul_toSubmodule₂ p10 (sub_mem (sub_mem
          (mul_mem (ofNat_mem T 6) p3) (ofNat_mem T 3)) (mul_mem (ofNat_mem T 2) (sub_mem p3 p4))))
      have e : (3 * u ^ 2 - 2 * u ^ 3) - (3 * v ^ 2 - 2 * v ^ 3) =
        ((u * u - u) * (-6) + (u - v) * (6 * u - 3 - 2 * (u - v))) * (u - v) := by ring
      refine ⟨_, _, q1, r1, s1, sub_mem (mul_mem (ofNat_mem T 3) (pow_mem p4 2))
        (mul_mem (ofNat_mem T 2) (pow_mem p4 3)), ?_, ?_, q3, r3, s3, ?_, ?_⟩
      · convert add_mem q2 p5 using 1; ring
      · convert add_mem r2 p6 using 1; ring
      · rw [e]; exact mul_mem_smul_toSubmodule₂ hw (sub_mem p3 p4)
      · rw [e, pow_succ', mul_smul]
        refine mul_mem_smul_of_forall_mul_mem (fun p hp => ?_) hw
        rw [mul_comm]
        exact mul_mem_smul_of_forall_mul_mem (fun q hq => mul_mem_smul_toSubmodule₂ hq hp) p11
  let K : Submodule R L := I • C0.toSubmodule ⊔ I • C1.toSubmodule
  let M : Submodule R (L ⧸ K) := (I • T.toSubmodule).map K.mkQ
  have hM : M ≤ N.map K.mkQ := by
    rw [map_le_iff_le_comap, comap_map_mkQ]
    refine (smul_mono_right _ hTN).trans ?_
    rw [smul_sup, smul_sup]
    exact sup_le_sup_left smul_le_right _
  have : Module.Finite R M := by
    have := isNoetherian_of_fg_of_noetherian _ (hN.map K.mkQ)
    have := isNoetherian_of_le hM
    infer_instance
  let c : M := ⟨K.mkQ (a - b), mem_map_of_mem t1⟩
  have hc : c ∈ (⨅ i : ℕ, I ^ i • ⊤ : Submodule R M) := by
    rw [mem_iInf]
    intro j
    obtain ⟨u, v, -, -, -, -, p5, p6, -, -, -, -, p11⟩ := iter j
    rw [mem_smul_top_iff, ← map_smul'']
    refine ⟨u - v, p11, ?_⟩
    change K.mkQ (u - v) = K.mkQ (a - b)
    rw [mkQ_apply, mkQ_apply, Submodule.Quotient.eq]
    convert sub_mem (mem_sup_left p5 : _ ∈ K) (mem_sup_right p6 : _ ∈ K) using 1; ring
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff I c).1 hc
  have hr' : (r : R) • (a - b) - (a - b) ∈ K := by
    rw [← Submodule.Quotient.eq]
    exact congrArg Subtype.val hr
  obtain ⟨u, hu, v, hv, huv⟩ := mem_sup.1 hr'
  have e1 : u - (r : R) • a ∈ I • C0.toSubmodule := sub_mem hu (smul_mem_smul r.2 ha)
  have e2 : -v - (r : R) • b ∈ I • C1.toSubmodule := sub_mem (neg_mem hv) (smul_mem_smul r.2 hb)
  have e3 : u - (r : R) • a + a = -v - (r : R) • b + b := by
    rw [smul_sub] at huv; linear_combination huv
  refine ⟨u - (r : R) • a + a, add_mem (smul_le_right e1) ha, ?_, by simpa using e1, ?_⟩
  · rw [e3]; exact add_mem (smul_le_right e2) hb
  · rw [e3]; simpa using e2

section descent
variable {A : Type} [CommRing A] [Algebra A L]
open Filter

theorem ev_adj {s : Set L} {z : L} (hz : z ∈ Algebra.adjoin A s) :
    ∀ᶠ S : Finset A in atTop, z ∈ Algebra.adjoin (Algebra.adjoin ℤ (S : Set A)) s := by
  induction hz using Algebra.adjoin_induction with
  | mem z h => exact .of_forall fun S => Algebra.subset_adjoin h
  | algebraMap r =>
    filter_upwards [eventually_ge_atTop {r}] with S hS
    exact Subalgebra.algebraMap_mem _
      (⟨r, Algebra.subset_adjoin (hS (Finset.mem_singleton_self r))⟩ : Algebra.adjoin ℤ (S : Set A))
  | add a b _ _ ha hb => filter_upwards [ha, hb] with n h1 h2 using add_mem h1 h2
  | mul a b _ _ ha hb => filter_upwards [ha, hb] with n h1 h2 using mul_mem h1 h2

theorem eventually_mem_adjoinIntegralClosure {s : Set L} {z : L} (hz : z ∈ AdjoinIntegralClosure₂ A s) :
    ∀ᶠ S : Finset A in atTop, z ∈ AdjoinIntegralClosure₂ (Algebra.adjoin ℤ (S : Set A)) s := by
  obtain ⟨p, h1, h2, h3⟩ := (isInt_iff _ z).1 hz
  filter_upwards [(eventually_all_finset p.support).2 fun i _ => ev_adj (h2 i)] with S hS
  refine (isInt_iff _ z).2 ⟨p, h1, fun n => ?_, h3⟩
  by_cases h : n ∈ p.support
  · exact hS n h
  · rw [notMem_support_iff.1 h]; exact zero_mem _

theorem ev_smul {I : Ideal A} {s : Set L} {z : L} (hz : z ∈ I • (AdjoinIntegralClosure₂ A s).toSubmodule) :
    ∀ᶠ S : Finset A in atTop, z ∈ (I.comap (algebraMap (Algebra.adjoin ℤ (S : Set A)) A)) •
      (AdjoinIntegralClosure₂ (Algebra.adjoin ℤ (S : Set A)) s).toSubmodule := by
  refine smul_induction_on hz (fun r hr n hn => ?_) (fun a b ha hb => ?_)
  · filter_upwards [eventually_ge_atTop {r}, eventually_mem_adjoinIntegralClosure hn] with S hS h
    exact smul_mem_smul (r := (⟨r, Algebra.subset_adjoin (hS (Finset.mem_singleton_self r))⟩ :
      Algebra.adjoin ℤ (S : Set A))) hr h
  · filter_upwards [ha, hb] with n h1 h2 using add_mem h1 h2

theorem mem_adjoinIntegralClosure_of_subalgebra (D : Subalgebra ℤ A) {s : Set L} {z : L} (hz : z ∈ AdjoinIntegralClosure₂ D s) : z ∈ AdjoinIntegralClosure₂ A s := by
  obtain ⟨p, h1, h2, h3⟩ := (isInt_iff _ z).1 hz
  refine (isInt_iff _ z).2 ⟨p, h1, fun n => ?_, h3⟩
  have := h2 n
  generalize p.coeff n = w at this
  induction this using Algebra.adjoin_induction with
  | mem z h => exact Algebra.subset_adjoin h
  | algebraMap r => exact Subalgebra.algebraMap_mem _ (r : A)
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

theorem up_smul (D : Subalgebra ℤ A) {I : Ideal A} {s : Set L} {z : L}
    (hz : z ∈ (I.comap (algebraMap D A)) • (AdjoinIntegralClosure₂ D s).toSubmodule) :
    z ∈ I • (AdjoinIntegralClosure₂ A s).toSubmodule := by
  refine smul_induction_on hz (fun r hr n hn => ?_) (fun a b ha hb => add_mem ha hb)
  exact smul_mem_smul (r := (r : A)) hr (mem_adjoinIntegralClosure_of_subalgebra D hn)

theorem exists_mem_adjoinIntegralClosure_sub_mem_smul (I : Ideal A) {x y : L} (hxy : x * y = 1) {a b : L}
    (ha : a ∈ AdjoinIntegralClosure₂ A {x}) (hb : b ∈ AdjoinIntegralClosure₂ A {y}) (ha2 : a * a - a ∈ I • (AdjoinIntegralClosure₂ A {x}).toSubmodule)
    (hb2 : b * b - b ∈ I • (AdjoinIntegralClosure₂ A {y}).toSubmodule) (hab : a - b ∈ I • (AdjoinIntegralClosure₂ A {x, y}).toSubmodule) :
    ∃ ε, ε ∈ AdjoinIntegralClosure₂ A {x} ∧ ε ∈ AdjoinIntegralClosure₂ A {y} ∧ ε - a ∈ I • (AdjoinIntegralClosure₂ A {x}).toSubmodule ∧
      ε - b ∈ I • (AdjoinIntegralClosure₂ A {y}).toSubmodule := by
  obtain ⟨S, h1, h2, h3, h4, h5⟩ :=
    ((eventually_mem_adjoinIntegralClosure ha).and ((eventually_mem_adjoinIntegralClosure hb).and ((ev_smul ha2).and ((ev_smul hb2).and (ev_smul hab))))).exists
  have : IsNoetherianRing (Algebra.adjoin ℤ (S : Set A)) :=
    isNoetherianRing_of_fg (Subalgebra.fg_adjoin_finset S)
  obtain ⟨ε, g1, g2, g3, g4⟩ := h0_core _ hxy h1 h2 h3 h4 h5
  exact ⟨ε, mem_adjoinIntegralClosure_of_subalgebra _ g1, mem_adjoinIntegralClosure_of_subalgebra _ g2, up_smul _ g3, up_smul _ g4⟩
end descent
end EtaleCohomologyTheory
end
end
section
open Polynomial Submodule
noncomputable section
namespace EtaleCohomologyTheory
variable {A : Type} [CommRing A] {L : Type} [Field L] [Algebra A L]

theorem mem_map_iff_smul (I : Ideal A) (C : Subalgebra A L) (z : C) :
    z ∈ I.map (algebraMap A C) ↔ (z : L) ∈ I • C.toSubmodule := by
  rw [← mem_smul_top_iff I C.toSubmodule z]
  change _ ↔ z ∈ I • (⊤ : Submodule A C)
  rw [Ideal.smul_top_eq_map]; rfl

theorem mem_valuationSubring_of_mem_Bc (V : ValuationSubring L) (hV : ∀ a, algebraMap A L a ∈ V) {s : Set L}
    (hs : s ⊆ V) {z : L} (hz : z ∈ AdjoinIntegralClosure₂ A s) : z ∈ V := by
  obtain ⟨p, h1, h2, h3⟩ := (isInt_iff _ z).1 hz
  let V' : Subalgebra A L := { V.toSubring with algebraMap_mem' := hV }
  have hle : Algebra.adjoin A s ≤ V' := Algebra.adjoin_le hs
  have hl : p ∈ Polynomial.lifts (algebraMap V L) := by
    rw [lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hle (h2 n)⟩, rfl⟩
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl h1
  have : IsIntegral V z := ⟨q, hq, by rwa [eval_map] at h3⟩
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact w.2

theorem int_of_both {x z : L} (h1 : z ∈ AdjoinIntegralClosure₂ A {x}) (h2 : z ∈ AdjoinIntegralClosure₂ A {x⁻¹}) : IsIntegral A z := by
  have : z ∈ (integralClosure (Subring.closure (Set.range (algebraMap A L))) L).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    rcases V.mem_or_inv_mem x with h | h
    · exact mem_valuationSubring_of_mem_Bc V (fun a => hV ⟨a, rfl⟩) (by simpa using h) h1
    · exact mem_valuationSubring_of_mem_Bc V (fun a => hV ⟨a, rfl⟩) (by simpa using h) h2
  obtain ⟨p, hp, h⟩ : IsIntegral (Subring.closure (Set.range (algebraMap A L))) z := this
  have hl : p.map (algebraMap _ L) ∈ Polynomial.lifts (algebraMap A L) := by
    rw [lifts_iff_coeff_lifts]; intro n
    rw [coeff_map]
    exact (Subring.closure_le (t := (algebraMap A L).range)).2 (fun _ h => h) (p.coeff n).2
  obtain ⟨q, hq1, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl (hp.map _)
  exact ⟨q, hq, by rw [← eval_map, hq1, eval_map]; exact h⟩

theorem clopen_idem {B : Type} [CommRing B] (J : Ideal B) (U : Set {p : PrimeSpectrum B // J ≤ p.asIdeal})
    (hU : IsClopen U) : ∃ e : B, e * e - e ∈ J ∧ ∀ p, p ∈ U ↔ e ∉ p.1.asIdeal := by
  let f : PrimeSpectrum (B ⧸ J) → {p : PrimeSpectrum B // J ≤ p.asIdeal} := fun q =>
    ⟨PrimeSpectrum.comap (Ideal.Quotient.mk J) q, fun z hz => by
      change Ideal.Quotient.mk J z ∈ q.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hz]; exact zero_mem _⟩
  have hf : Continuous f := (PrimeSpectrum.continuous_comap _).subtype_mk _
  obtain ⟨e, he, h⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (hU.preimage hf)
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e
  refine ⟨e, Ideal.Quotient.eq.1 he, fun p => ?_⟩
  have : p.1 ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk J)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact p.2
  obtain ⟨q, hq⟩ := this
  obtain rfl : f q = p := Subtype.ext hq
  exact Set.ext_iff.1 h q

theorem idem_eq {B : Type} [CommRing B] (J : Ideal B) {a b : B} (ha : a * a - a ∈ J)
    (hb : b * b - b ∈ J) (h : ∀ q : PrimeSpectrum B, J ≤ q.asIdeal → (a ∈ q.asIdeal ↔ b ∈ q.asIdeal)) :
    a - b ∈ J := by
  rw [← Ideal.Quotient.eq]
  refine PrimeSpectrum.basicOpen_injOn_isIdempotentElem (Ideal.Quotient.eq.2 ha)
    (Ideal.Quotient.eq.2 hb) ?_
  ext q
  exact not_congr (h (PrimeSpectrum.comap (Ideal.Quotient.mk J) q) fun z hz => by
      change Ideal.Quotient.mk J z ∈ q.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hz]; exact zero_mem _)

theorem exists_prime_le_mem_iff (I : Ideal A) {C D : Subalgebra A L} (h : C ≤ D) (q : PrimeSpectrum D)
    (hq : I.map (algebraMap A D) ≤ q.asIdeal) : ∃ p : PrimeSpectrum C,
      I.map (algebraMap A C) ≤ p.asIdeal ∧ ∀ (b : L) (hs : b ∈ C) (ht : b ∈ D),
        (⟨b, hs⟩ : C) ∈ p.asIdeal ↔ (⟨b, ht⟩ : D) ∈ q.asIdeal := by
  refine ⟨PrimeSpectrum.comap (Subalgebra.inclusion h).toRingHom q, ?_, fun b hs ht => Iff.rfl⟩
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  exact hq (Ideal.mem_map_of_mem _ ha)

theorem smul_adjoinIntegralClosure_mono (I : Ideal A) {s t : Set L} (h : s ⊆ t) {z : L}
    (hz : z ∈ I • (AdjoinIntegralClosure₂ A s).toSubmodule) : z ∈ I • (AdjoinIntegralClosure₂ A t).toSubmodule :=
  smul_mono_right I (show (AdjoinIntegralClosure₂ A s).toSubmodule ≤ (AdjoinIntegralClosure₂ A t).toSubmodule from Bc_le_Bc_of_subset h) hz

variable [IsLocalRing A]

theorem Fib.exists_ov_of_subset {s t : Set L} (h : s ⊆ t) (q : Fib A t) : ∃ p : Fib A s, q.FibrePointLiesOver A p := by
  obtain ⟨p, h1, h2⟩ := exists_prime_le_mem_iff _ (Bc_le_Bc_of_subset h) q.1 q.2
  exact ⟨⟨p, h1⟩, h2⟩

theorem fib_nonempty (x : L) : Nonempty (Fib A {x}) ∨ Nonempty (Fib A {x⁻¹}) := by
  obtain ⟨V, hV, hl⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap A L)
  have key : ∀ y ∈ V, Nonempty (Fib A {y}) := fun y hy => by
    let g : AdjoinIntegralClosure₂ A {y} →+* V := (AdjoinIntegralClosure₂ A {y}).val.toRingHom.codRestrict V.toSubring
      (fun z => mem_valuationSubring_of_mem_Bc V hV (by simpa using hy) z.2)
    refine ⟨⟨PrimeSpectrum.comap g (IsLocalRing.closedPoint V), ?_⟩⟩
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact fun hu => ha (hl.map_nonunit a hu)
  exact (V.mem_or_inv_mem x).imp (key _) (key _)

omit [IsLocalRing A] in
theorem g_idem (I : Ideal A) (C : Subalgebra A L)
    (U : Set {p : PrimeSpectrum C // I.map (algebraMap A C) ≤ p.asIdeal}) (hU : IsClopen U) :
    ∃ (a : L) (ha : a ∈ C), a * a - a ∈ I • C.toSubmodule ∧
      ∀ p, p ∈ U ↔ (⟨a, ha⟩ : C) ∉ p.1.asIdeal := by
  obtain ⟨a, ha, h⟩ := clopen_idem _ U hU
  exact ⟨a, a.2, (mem_map_iff_smul _ _ _).1 ha, h⟩

omit [IsLocalRing A] in
theorem g_eq (I : Ideal A) (C : Subalgebra A L) {a b : L} (ha : a ∈ C) (hb : b ∈ C)
    (ha2 : a * a - a ∈ I • C.toSubmodule) (hb2 : b * b - b ∈ I • C.toSubmodule)
    (h : ∀ q : PrimeSpectrum C, I.map (algebraMap A C) ≤ q.asIdeal →
      ((⟨a, ha⟩ : C) ∈ q.asIdeal ↔ (⟨b, hb⟩ : C) ∈ q.asIdeal)) : a - b ∈ I • C.toSubmodule :=
  (mem_map_iff_smul I C (⟨a, ha⟩ - ⟨b, hb⟩)).1 (idem_eq _ ((mem_map_iff_smul _ _ _).2 ha2)
    ((mem_map_iff_smul _ _ _).2 hb2) h)

omit [IsLocalRing A] in
theorem g_const (I : Ideal A) (C : Subalgebra A L) {e ε w : L} (hw : IsIntegral A w)
    (hC : ∀ z, IsIntegral A z → z ∈ C) (he0 : e ∈ C) (he : e * e - e ∈ I • C.toSubmodule)
    (h : ε - e ∈ I • C.toSubmodule) (hε : ε ∈ C) (p : PrimeSpectrum C)
    (hp0 : I.map (algebraMap A C) ≤ p.asIdeal) :
    (ε * w = 1 → (⟨e, he0⟩ : C) ∉ p.asIdeal) ∧ ((1 - ε) * w = 1 → (⟨e, he0⟩ : C) ∈ p.asIdeal) := by
  have hw' := hC w hw
  have h' : (⟨ε, hε⟩ - ⟨e, he0⟩ : C) ∈ p.asIdeal := hp0 ((mem_map_iff_smul _ _ _).2 h)
  refine ⟨fun h1 hp => ?_, fun h1 => ?_⟩
  · have := p.asIdeal.mul_mem_right ⟨w, hw'⟩ (add_mem h' hp)
    apply p.2.ne_top
    rw [Ideal.eq_top_iff_one]
    convert this using 1
    ext; simp [h1]
  · have h2 : (⟨e, he0⟩ : C) * (⟨e, he0⟩ - 1) ∈ p.asIdeal := by
      rw [mul_sub, mul_one]; exact hp0 ((mem_map_iff_smul _ _ _).2 he)
    refine (p.2.mem_or_mem h2).resolve_right fun hp => ?_
    have := p.asIdeal.mul_mem_right ⟨w, hw'⟩ (neg_mem (add_mem h' hp))
    apply p.2.ne_top
    rw [Ideal.eq_top_iff_one]
    convert this using 1
    ext; push_cast; linear_combination -h1

omit [IsLocalRing A] in
theorem mem_adjoinIntegralClosure_of_isIntegral (s : Set L) (z : L) (hz : IsIntegral A z) : z ∈ AdjoinIntegralClosure₂ A s :=
  mem_adjoinIntegralClosure.2 hz.tower_top

theorem hens_unit {A : Type} [CommRing A] [HenselianLocalRing A] [Algebra A L] {ε : L}
    (hi : IsIntegral A ε) : ∃ w, IsIntegral A w ∧ (ε * w = 1 ∨ (1 - ε) * w = 1) := by
  have : Module.Finite A (Algebra.adjoin A {ε}) := Module.Finite.iff_fg.2 hi.fg_adjoin_singleton
  have : IsLocalRing (Algebra.adjoin A {ε}) :=
    HenselianLocalRing.isLocalRing_of_isDomain_of_moduleFinite (R := A)
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self
    (⟨ε, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin A {ε}) with hu | hu
  · obtain ⟨w, hw⟩ := hu.exists_right_inv
    exact ⟨w, .of_mem_of_fg _ hi.fg_adjoin_singleton _ w.2, Or.inl (congrArg Subtype.val hw)⟩
  · obtain ⟨w, hw⟩ := hu.exists_right_inv
    exact ⟨w, .of_mem_of_fg _ hi.fg_adjoin_singleton _ w.2, Or.inr (congrArg Subtype.val hw)⟩

theorem h0_clopen {A : Type} [CommRing A] [HenselianLocalRing A] [Algebra A L] {x : L} (hx : x ≠ 0)
    (U : Set (Fib A {x})) (U' : Set (Fib A {x⁻¹})) (hU : IsClopen U) (hU' : IsClopen U')
    (h : ∀ (q : Fib A {x, x⁻¹}) p p', q.FibrePointLiesOver A p → q.FibrePointLiesOver A p' → (p ∈ U ↔ p' ∈ U')) :
    ((∀ p, p ∈ U) ∧ ∀ p, p ∈ U') ∨ ((∀ p, p ∉ U) ∧ ∀ p, p ∉ U') := by
  obtain ⟨a, ha, ha', hUa⟩ := g_idem _ _ U hU
  obtain ⟨b, hb, hb', hUb⟩ := g_idem _ _ U' hU'
  have sx : ({x} : Set L) ⊆ {x, x⁻¹} := by simp
  have sy : ({x⁻¹} : Set L) ⊆ {x, x⁻¹} := by simp
  have hab := g_eq (IsLocalRing.maximalIdeal A) (AdjoinIntegralClosure₂ A {x, x⁻¹}) (Bc_le_Bc_of_subset sx ha) (Bc_le_Bc_of_subset sy hb)
    (smul_adjoinIntegralClosure_mono _ sx ha') (smul_adjoinIntegralClosure_mono _ sy hb') (fun q hq => by
      obtain ⟨p, hp⟩ := Fib.exists_ov_of_subset sx ⟨q, hq⟩
      obtain ⟨p', hp'⟩ := Fib.exists_ov_of_subset sy ⟨q, hq⟩
      have := h _ p p' hp hp'
      have := not_iff_not.1 ((hUa p).symm.trans (this.trans (hUb p')))
      exact (hp a ha _).symm.trans (this.trans (hp' b hb _)))
  obtain ⟨ε, g1, g2, g3, g4⟩ := exists_mem_adjoinIntegralClosure_sub_mem_smul _ (mul_inv_cancel₀ hx) ha hb ha' hb' hab
  obtain ⟨w, hw, hw' | hw'⟩ := hens_unit (int_of_both g1 g2)
  · exact Or.inl ⟨fun p => (hUa p).2 ((g_const _ _ hw (mem_adjoinIntegralClosure_of_isIntegral _) ha ha' g3 g1 p.1 p.2).1 hw'),
      fun p => (hUb p).2 ((g_const _ _ hw (mem_adjoinIntegralClosure_of_isIntegral _) hb hb' g4 g2 p.1 p.2).1 hw')⟩
  · exact Or.inr
      ⟨fun p hp => (hUa p).1 hp ((g_const _ _ hw (mem_adjoinIntegralClosure_of_isIntegral _) ha ha' g3 g1 p.1 p.2).2 hw'),
      fun p hp => (hUb p).1 hp ((g_const _ _ hw (mem_adjoinIntegralClosure_of_isIntegral _) hb hb' g4 g2 p.1 p.2).2 hw')⟩

theorem normalizationSpecialFibreConnected₂ : NormalizationSpecialFibreConnected := by
  intro A _ _ L _ _ _ x hx
  refine ⟨fib_nonempty x, fun M a a' ha ha' h => ?_⟩
  have key := fun m : M => h0_clopen hx {p | a p = m} {p | a' p = m} (ha.isClopen_fiber m)
    (ha'.isClopen_fiber m) (fun q p p' h1 h2 => by
      change a p = m ↔ a' p' = m
      rw [h q p p' h1 h2])
  rcases fib_nonempty (A := A) x with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩
  · exact ⟨a p, (key _).resolve_right fun h => h.1 p rfl⟩
  · exact ⟨a' p, (key _).resolve_right fun h => h.2 p rfl⟩
end EtaleCohomologyTheory
end
end
section
open TensorProduct KaehlerDifferential
noncomputable section
namespace EtaleCohomologyTheory

theorem exists_basis_kaehlerDifferential_X (A : Type) [CommRing A] (N : ℕ) (R : Type) [CommRing R]
    [Algebra A R] [Algebra (MvPolynomial (Fin N) A) R] [IsScalarTower A (MvPolynomial (Fin N) A) R]
    [Algebra.FormallyEtale (MvPolynomial (Fin N) A) R] :
    ∃ b : Module.Basis (Fin N) R Ω[R⁄A],
      ∀ i, b i = D A R (algebraMap (MvPolynomial (Fin N) A) R (MvPolynomial.X i)) := by
  refine ⟨((KaehlerDifferential.mvPolynomialBasis A (Fin N)).baseChange R).map
    (tensorKaehlerEquivOfFormallyEtale A (MvPolynomial (Fin N) A) R), fun i => ?_⟩
  simp [mapBaseChange_tmul, map_D]

theorem formallySmooth_quotient_of_basis_kaehlerDifferential (A : Type) [CommRing A] (N : ℕ) (P : Type) [CommRing P] [Algebra A P]
    [Algebra.FormallySmooth A P] (f : Fin N → P) (b : Module.Basis (Fin N) P Ω[P⁄A])
    (hb : ∀ i, b i = D A P (f i)) :
    Algebra.FormallySmooth A (P ⧸ Ideal.span (Set.range f)) := by
  set S := P ⧸ Ideal.span (Set.range f)
  have hk : RingHom.ker (algebraMap P S) = Ideal.span (Set.range f) := Ideal.mk_ker
  have hf : ∀ i, f i ∈ RingHom.ker (algebraMap P S) := fun i => by
    rw [hk]; exact Ideal.subset_span ⟨i, rfl⟩
  rw [Algebra.FormallySmooth.iff_split_injection (P := P) Ideal.Quotient.mk_surjective]
  let K := RingHom.ker (algebraMap P S)
  let l0 : Ω[P⁄A] →ₗ[P] K.Cotangent := b.constr P (fun i => K.toCotangent ⟨f i, hf i⟩)
  have h0 : (Ideal.span (Set.range f)) • (⊤ : Submodule P Ω[P⁄A]) ≤ LinearMap.ker l0 := by
    rw [Submodule.smul_le]
    intro r hr n _
    rw [LinearMap.mem_ker, map_smul]
    obtain ⟨y, hy⟩ := K.toCotangent_surjective (l0 n)
    rw [← hy, ← map_smul, Ideal.toCotangent_eq_zero, pow_two]
    exact Ideal.mul_mem_mul (hk.ge hr) y.2
  refine ⟨(Submodule.liftQ _ l0 h0) ∘ₗ (quotTensorEquivQuotSMul Ω[P⁄A] _).toLinearMap, ?_⟩
  have key : ∀ x (hx : x ∈ Ideal.span (Set.range f)),
      l0 (D A P x) = K.toCotangent ⟨x, hk.ge hx⟩ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨i, rfl⟩ := h; rw [← hb]; simp [l0]
    | zero => simp; exact (map_zero _).symm
    | add x y hx hy ihx ihy => rw [map_add, map_add, ihx, ihy, ← map_add]; rfl
    | smul r x hx ih =>
      have : l0 (x • D A P r) = 0 := h0 (Submodule.smul_mem_smul hx Submodule.mem_top)
      change l0 (D A P (r * x)) = _
      rw [Derivation.leibniz, map_add, this, map_smul, ih, add_zero, ← map_smul]; rfl
  ext x
  obtain ⟨⟨x, hx⟩, rfl⟩ := K.toCotangent_surjective x
  rw [LinearMap.comp_apply, kerCotangentToTensor_toCotangent, LinearMap.comp_apply]
  erw [quotTensorEquivQuotSMul_mk_one_tmul]
  exact key x (hk.le hx)

theorem exists_algHom_lift_residue_eq_zero (A : Type) [CommRing A] [HenselianLocalRing A] (N : ℕ) (P : Type) [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (f : Fin N → P) (b : Module.Basis (Fin N) P Ω[P⁄A])
    (hb : ∀ i, b i = D A P (f i)) (p : P →ₐ[A] IsLocalRing.ResidueField A) (hp : ∀ i, p (f i) = 0) :
    ∃ ε : P →ₐ[A] A, (∀ r, IsLocalRing.residue A (ε r) = p r) ∧ ∀ i, ε (f i) = 0 := by
  have := formallySmooth_quotient_of_basis_kaehlerDifferential A N P f b hb
  have : Algebra.FinitePresentation A (P ⧸ Ideal.span (Set.range f)) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range f))
  let φ : (P ⧸ Ideal.span (Set.range f)) →ₐ[A] IsLocalRing.ResidueField A :=
    Ideal.Quotient.liftₐ _ p (fun a ha => by
      have : Ideal.span (Set.range f) ≤ RingHom.ker p := by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hp i
      exact this ha)
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨ψ, hψ⟩ := HenselianLocalRing.exists_algHom_lift_of_isSmoothAt _ φ
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ A _), fun r => hψ _, fun i => ?_⟩
  have : Ideal.Quotient.mkₐ A (Ideal.span (Set.range f)) (f i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
  rw [AlgHom.comp_apply, this, map_zero]

theorem exists_algHom_lift_residue_mul_X_add_eq_zero (A : Type) [CommRing A] [HenselianLocalRing A] (N : ℕ) (R : Type) [CommRing R]
    [Algebra A R] [Algebra (MvPolynomial (Fin N) A) R] [IsScalarTower A (MvPolynomial (Fin N) A) R]
    [Algebra.Etale (MvPolynomial (Fin N) A) R] (p : R →ₐ[A] IsLocalRing.ResidueField A)
    (hp : ∀ i, p (algebraMap (MvPolynomial (Fin N) A) R (MvPolynomial.X i)) = 0)
    (r : R) (hr : p r = 1) (μ : Fin N → R)
    (hμ : ∀ i, μ i ∈ (IsLocalRing.maximalIdeal A).map (algebraMap A R)) :
    ∃ ε : R →ₐ[A] A, (∀ r, IsLocalRing.residue A (ε r) = p r) ∧
      ∀ i, ε (r * algebraMap (MvPolynomial (Fin N) A) R (MvPolynomial.X i) + μ i) = 0 := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_kaehlerDifferential_X A N R
  set f : Fin N → R := fun i => r * algebraMap (MvPolynomial (Fin N) A) R (MvPolynomial.X i) + μ i
    with hf
  have h1 : ∀ z ∈ (IsLocalRing.maximalIdeal A).map (algebraMap A R),
      p z = 0 ∧ ∀ j, p (b.repr (D A R z) j) = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x h =>
      obtain ⟨a, ha, rfl⟩ := h
      refine ⟨?_, by simp⟩
      rw [AlgHom.commutes]; exact (IsLocalRing.residue_eq_zero_iff a).2 ha
    | zero => simp
    | add x y hx hy ihx ihy => simp [ihx.1, ihy.1, ihx.2, ihy.2]
    | smul r x hx ih => simp [ih.1, ih.2]
  let J : Matrix (Fin N) (Fin N) R := b.toMatrix (fun i => D A R (f i))
  have hJ : p J.det = 1 := by
    have : p.toRingHom.mapMatrix J = 1 := by
      ext i j
      change p (b.repr (D A R (r * _ + μ j)) i) = _
      rw [map_add, Derivation.leibniz, ← hb]
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, map_mul,
        (h1 _ (hμ j)).2, hp, hr, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h]
    have h2 := p.toRingHom.map_det J
    rw [this, Matrix.det_one] at h2
    exact h2
  let R' := Localization.Away J.det
  have : Algebra.Etale (MvPolynomial (Fin N) A) R' := inferInstance
  have : Algebra.Smooth A (MvPolynomial (Fin N) A) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth A R' := Algebra.Smooth.comp A (MvPolynomial (Fin N) A) R'
  obtain ⟨b', hb'⟩ := exists_basis_kaehlerDifferential_X A N R'
  have hm : ∀ i, KaehlerDifferential.map A A R R' (b i) = b' i := fun i => by
    rw [hb, hb', map_D, ← IsScalarTower.algebraMap_apply]
  have hdet : IsUnit (b'.det (fun i => D A R' (algebraMap R R' (f i)))) := by
    have : b'.toMatrix (fun i => D A R' (algebraMap R R' (f i))) = (algebraMap R R').mapMatrix J := by
      ext i j
      rw [Module.Basis.toMatrix_apply, ← map_D A A R R', ← b.sum_repr (D A R (f j)), map_sum]
      simp only [map_smul, hm, ← algebraMap_smul R' (_ : R) (b' _)]
      rw [Module.Basis.repr_sum_self]
      rfl
    rw [Module.Basis.det_apply, this, ← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨hli, hsp⟩ := b'.is_basis_iff_det.2 hdet
  let p' : R' →ₐ[A] IsLocalRing.ResidueField A :=
    IsLocalization.liftAlgHom (M := Submonoid.powers J.det) (f := p) (fun ⟨_, n, rfl⟩ => by
      simp [hJ])
  have hp' : ∀ z, p' (algebraMap R R' z) = p z := fun z => by
    simp [p']
  obtain ⟨ε, h2, h3⟩ := exists_algHom_lift_residue_eq_zero A N R' (fun i => algebraMap R R' (f i)) (Module.Basis.mk hli hsp.ge)
    (fun i => by simp) p' (fun i => by simp [hp', hf, hp, (h1 _ (hμ i)).1])
  exact ⟨ε.comp (IsScalarTower.toAlgHom A R R'), fun z => (h2 _).trans (hp' z), h3⟩

theorem henselianImplicitFunction_holds : HenselianImplicitFunction := by
  intro A _ _ N R _ _ _ _ _ p hp Q _ _ _ q e hq he
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := RingHom.ker p) (N := Submodule.span R (Set.range e)) (N' := ⊤) (P := ⊤)
    Module.Finite.fg_top le_rfl he.ge
  have hr1' : p r = 1 := by
    have := RingHom.mem_ker.1 hr1
    rwa [map_sub, map_one, sub_eq_zero] at this
  have h1 : ∀ z ∈ (IsLocalRing.maximalIdeal A).map (algebraMap A R) • (⊤ : Submodule R Q),
      r • z ∈ (IsLocalRing.maximalIdeal A).map (algebraMap A R) • Submodule.span R (Set.range e) := by
    intro z hz
    refine Submodule.smul_induction_on hz (fun a ha n _ => ?_) (fun x y hx hy => ?_)
    · rw [smul_comm]
      exact Submodule.smul_mem_smul ha (hr (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
    · rw [smul_add]; exact add_mem hx hy
  obtain ⟨μ, hμ, hs⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 (h1 _ hq)
  obtain ⟨ε, h2, h3⟩ := exists_algHom_lift_residue_mul_X_add_eq_zero A N R p hp r hr1' μ hμ
  refine ⟨ε, h2, ?_⟩
  have h4 : r • q ∈ RingHom.ker ε • (⊤ : Submodule R Q) := by
    have : r • q = ∑ i, (r * algebraMap (MvPolynomial (Fin N) A) R (MvPolynomial.X i) + μ i) • e i := by
      rw [Finsupp.sum_fintype _ _ (by simp), smul_sub, eq_sub_iff_add_eq] at hs
      rw [← hs, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_smul, mul_smul, add_comm]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h3 i) Submodule.mem_top
  have hu : IsUnit (ε r) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, h2, hr1']; exact one_ne_zero
  obtain ⟨u, hu⟩ := hu.exists_left_inv
  have : q = algebraMap A R u • r • q + (1 - algebraMap A R u * r) • q := by
    rw [sub_smul, mul_smul, one_smul]; abel
  rw [this]
  refine add_mem (Submodule.smul_mem _ _ h4) (Submodule.smul_mem_smul ?_ Submodule.mem_top)
  simp [RingHom.mem_ker, hu]
end EtaleCohomologyTheory
end
end
section
open MvPolynomial IsLocalRing
noncomputable section
namespace EtaleCohomologyTheory
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem exists_sub_pow_eq_mul_sq_of_henselian (hIFT : HenselianImplicitFunction) {A U : Type} [CommRing A] [HenselianLocalRing A] [CommRing U] [Algebra A U]
    (n : ℕ) (hn : IsUnit (n : A)) (N : ℕ) (f b : U) (γ c β : Fin N → U)
    (hfb : f - b ^ n ∈ (maximalIdeal A).map (algebraMap A U))
    (hspan : ∀ u : U, ∃ (a : Fin N → A) (h : U), u = ∑ i, algebraMap A U (a i) * β i + h * f ^ 2)
    (hβ : ∀ i, β i - γ i - b ^ (n - 1) * c i ∈ (maximalIdeal A).map (algebraMap A U))
    (hfin : Module.Finite (MvPolynomial (Fin N) A) (MvPolynomial (Fin N) U ⧸
      Ideal.span {(C f + ∑ i, X i * C (γ i)) ^ 2})) :
    ∃ (l : Fin N → A) (b' e : U), (∀ i, l i ∈ maximalIdeal A) ∧
      b' - b ∈ (maximalIdeal A).map (algebraMap A U) ∧
      (f + ∑ i, algebraMap A U (l i) * γ i) - b' ^ n = e * (f + ∑ i, algebraMap A U (l i) * γ i) ^ 2 := by
  obtain ⟨ν, hν⟩ := hn.exists_left_inv
  have hν' : algebraMap A U ν * (n : U) = 1 := by
    rw [← map_natCast (algebraMap A U), ← map_mul, hν, map_one]
  let d : Fin N → U := fun i => - algebraMap A U ν * c i
  set F : MvPolynomial (Fin N) U := C f + ∑ i, X i * C (γ i) with hF
  let B : MvPolynomial (Fin N) U := C b + ∑ i, X i * C (d i)
  let G : MvPolynomial (Fin N) U := ∑ i ∈ Finset.range n, B ^ i * (C b) ^ (n - 1 - i)
  have hG : G * (B - C b) = B ^ n - C b ^ n := geom_sum₂_mul _ _ _
  have key : ∀ (T : Type) [CommRing T] (τ : MvPolynomial (Fin N) U →+* T), (∀ i, τ (X i) = 0) →
      (∀ j ∈ (maximalIdeal A).map (algebraMap A U), τ (C j) = 0) → τ (F ^ 2) = 0 →
      ∀ (u : U) (a : Fin N → A) (h : U), u = ∑ i, algebraMap A U (a i) * β i + h * f ^ 2 →
      τ (C u - ∑ i, C (algebraMap A U (a i)) * (C (γ i) - C (d i) * G)) = 0 := by
    intro T _ τ t1 t2 t0 u a h hu
    have t3 : τ (C f) ^ 2 = 0 := by
      have : τ F = τ (C f) := by simp [hF, t1]
      rw [← this, ← map_pow, t0]
    have t4 : τ G = n * τ (C b) ^ (n - 1) := by
      have : τ B = τ (C b) := by simp [B, t1]
      simp only [G, map_sum, map_mul, map_pow, this]
      exact geom_sum₂_self _ _
    have t5 : ∀ i, τ (C (γ i) - C (d i) * G) = τ (C (β i)) := fun i => by
      have h1 := t2 _ (hβ i)
      have h2 := congrArg (fun z => τ (C z)) hν'
      simp only [map_sub, map_mul, map_pow, map_natCast, map_one, map_neg, d, t4] at h1 h2 ⊢
      linear_combination (-1) * h1 + τ (C b) ^ (n - 1) * τ (C (c i)) * h2
    rw [map_sub, map_sum]
    simp only [map_mul τ, t5]
    rw [hu]
    simp [t3]
  let π := Ideal.Quotient.mkₐ (MvPolynomial (Fin N) A) (Ideal.span {F ^ 2})
  let p : MvPolynomial (Fin N) A →ₐ[A] ResidueField A := aeval 0
  have hπ : ∀ r : MvPolynomial (Fin N) A, algebraMap _ (MvPolynomial (Fin N) U ⧸ Ideal.span {F ^ 2}) r
      = π (map (algebraMap A U) r) := fun r => (π.commutes r).symm
  have hs : ∀ (r : MvPolynomial (Fin N) A) z, r • π z = π (map (algebraMap A U) r * z) := fun r z => by
    rw [← map_smul, Algebra.smul_def]; rfl
  have hm : ∀ I : Ideal (MvPolynomial (Fin N) A), (maximalIdeal A).map (algebraMap A _) ≤ I →
      ∀ j ∈ (maximalIdeal A).map (algebraMap A U),
      π (C j) ∈ I.map (algebraMap _ (MvPolynomial (Fin N) U ⧸ Ideal.span {F ^ 2})) := by
    intro I hI j hj
    have : (maximalIdeal A).map (algebraMap A U) ≤ (I.map (algebraMap _
        (MvPolynomial (Fin N) U ⧸ Ideal.span {F ^ 2}))).comap (π.toRingHom.comp C) := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      have := Ideal.mem_map_of_mem (algebraMap _ (MvPolynomial (Fin N) U ⧸ Ideal.span {F ^ 2}))
        (hI (Ideal.mem_map_of_mem _ ha))
      rw [hπ] at this
      simpa using this
    exact this hj
  obtain ⟨ε, hε, hq⟩ := hIFT A N (MvPolynomial (Fin N) A) p (by simp [p])
    (MvPolynomial (Fin N) U ⧸ Ideal.span {F ^ 2}) (π (F - B ^ n)) (fun i => π (C (γ i) - C (d i) * G))
    (by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
      convert hm _ le_rfl _ hfb using 1
      simp only [hs, Algebra.algebraMap_self, RingHom.id_apply, map_X, ← map_sum π, ← map_sub π]
      congr 1
      have : ∑ i, X i * (C (γ i) - C (d i) * G) = ∑ i, X i * C (γ i) - G * (B - C b) := by
        simp only [B, add_sub_cancel_left, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hG, hF, map_sub, map_pow]; ring)
    (by
      rw [eq_top_iff]
      rintro z -
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Ideal.smul_top_eq_map]
      set I := (RingHom.ker p).map (algebraMap _ (MvPolynomial (Fin N) U ⧸ Ideal.span {F ^ 2})) with hI
      have hX : ∀ i, π (X i) ∈ I := fun i => by
        have := Ideal.mem_map_of_mem (algebraMap _ (MvPolynomial (Fin N) U ⧸ Ideal.span {F ^ 2}))
          (show X i ∈ RingHom.ker p by simp [p, RingHom.mem_ker])
        rwa [hπ, map_X] at this
      induction s using MvPolynomial.induction_on with
      | add p q h1 h2 => rw [map_add]; exact add_mem h1 h2
      | mul_X p i h1 => rw [map_mul]; exact Submodule.mem_sup_right (I.mul_mem_left _ (hX i))
      | C u =>
        obtain ⟨a, h, hu⟩ := hspan u
        refine Submodule.mem_sup.2 ⟨∑ i, (C (a i) : MvPolynomial (Fin N) A) • π (C (γ i) - C (d i) * G),
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
          _, ?_, add_sub_cancel _ _⟩
        rw [Submodule.restrictScalars_mem, ← Ideal.Quotient.eq_zero_iff_mem]
        simp only [hs, map_C, ← map_sum π]
        change Ideal.Quotient.mk I (π _ - _) = 0
        rw [← map_sub π]
        refine @key (_ ⧸ I) (Ideal.Quotient.commRing I) ((Ideal.Quotient.mk I).comp π.toRingHom)
          ?_ ?_ ?_ u a h hu
        · exact fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hX i)
        · have : (maximalIdeal A).map (algebraMap A _) ≤ RingHom.ker p := by
            rw [Ideal.map_le_iff_le_comap]; intro a ha
            simpa [p, RingHom.mem_ker] using (residue_eq_zero_iff a).2 ha
          exact fun j hj => Ideal.Quotient.eq_zero_iff_mem.2 (hm _ this j hj)
        have h0 : π (F ^ 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
        change Ideal.Quotient.mk I (π (F ^ 2)) = 0
        rw [h0, map_zero])
  let l : Fin N → A := fun i => ε (X i)
  have hl : ∀ i, l i ∈ maximalIdeal A := fun i => (residue_eq_zero_iff _).1 (by rw [hε]; simp [p])
  let E : MvPolynomial (Fin N) U →+* U := eval₂Hom (RingHom.id U) fun i => algebraMap A U (l i)
  have hEF : E F = f + ∑ i, algebraMap A U (l i) * γ i := by simp [E, hF]
  let E' : (MvPolynomial (Fin N) U ⧸ Ideal.span {F ^ 2}) →+* U ⧸ Ideal.span {E F ^ 2} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp E) (by
      intro z hz
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hz
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  have hE : E.comp (map (algebraMap A U)) = (algebraMap A U).comp ε.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
    · have : ε (C a) = a := ε.commutes a
      simp [E, this]
    · simp [E, l]
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at hq
  have : (RingHom.ker ε).map (algebraMap _ (MvPolynomial (Fin N) U ⧸ Ideal.span {F ^ 2})) ≤ RingHom.ker E' := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, RingHom.mem_ker, hπ]
    change Ideal.Quotient.mk _ (E.comp (map (algebraMap A U)) r) = 0
    rw [hE]
    have : ε r = 0 := hr
    simp [this]
  have h2 : Ideal.Quotient.mk (Ideal.span {E F ^ 2}) (E (F - B ^ n)) = 0 := this hq
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2)
  refine ⟨l, E B, e, hl, ?_, by rw [← hEF, he, map_sub, map_pow]⟩
  have : E B - b = ∑ i, algebraMap A U (l i) * d i := by simp [E, B]
  rw [this]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hl i))
end EtaleCohomologyTheory
end
end
section
open PrimeSpectrum Topology
noncomputable section
namespace EtaleCohomologyTheory

theorem IsAbsIntClosedQuotient.exists_section {R C : Type} [CommRing R] [CommRing C] [Algebra R C] (hR : IsAbsIntClosedQuotient R)
    [Algebra.Etale R C] (hi : (algebraMap R C).IsIntegral)
    (hs : Function.Surjective (comap (algebraMap R C))) :
    ∃ s : PrimeSpectrum R → PrimeSpectrum C, Continuous s ∧
      ∀ x, comap (algebraMap R C) (s x) = x := by
  obtain ⟨n, e, he, ho⟩ := stAicSplit R hR C
  have hr : ∀ i, Set.range (comap (algebraMap C (Localization.Away (e i)))) = basicOpen (e i) :=
    fun i => localization_away_comap_range _ _
  refine EtaleCohomologyTheory.exists_section _ (fun i => PrimeSpectrum (Localization.Away (e i)))
    (fun i => comap (algebraMap C _)) (fun i => continuous_comap _) (fun i => ?_) (fun i => ?_) ?_
  · have := (ho i).base_open
    rw [IsScalarTower.algebraMap_eq R C] at this
    exact this
  · rw [Set.range_comp, hr]
    exact isClosedMap_comap_of_isIntegral _ hi _
      (PrimeSpectrum.isClopen_iff.mpr ⟨e i, he.idem i, rfl⟩).isClosed
  · intro x
    obtain ⟨y, rfl⟩ := hs x
    obtain ⟨l, -, hl⟩ := label e he
    refine ⟨l y, ?_⟩
    rw [Set.range_comp, hr]
    exact ⟨y, hl y, rfl⟩

section tw
variable (R : Type) {A M : Type} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M]
  [Fintype M] {e : M → A} (he : CompleteOrthogonalIdempotents e)
include he
omit [AddCommGroup M] in
theorem idem_ext {x y : A} (h : ∀ j, e j * x = e j * y) : x = y := by
  rw [← one_mul x, ← one_mul y, ← he.complete, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => h j

omit [AddCommGroup M] in
theorem idem_mul_sum (v : M → A) (j : M) : e j * ∑ k, e k * v k = e j * v j := by
  rw [Finset.mul_sum, Finset.sum_eq_single j]
  · rw [← mul_assoc, (he.idem j).eq]
  · intro k _ hk
    rw [← mul_assoc, he.ortho hk.symm, zero_mul]
  · simp

theorem exists_twist : ∃ θ : (M → A) →ₐ[R] (M → A), Function.Bijective θ ∧
    ∀ v m j, e j * θ v m = e j * v (m - j) := by
  let T : (M → A) → M → A := fun v m => ∑ k, e k * v (m - k)
  have hT : ∀ v m j, e j * T v m = e j * v (m - j) := fun v m j =>
    idem_mul_sum he (fun k => v (m - k)) j
  let θ : (M → A) →ₐ[R] (M → A) :=
    { toFun := T
      map_one' := funext fun m => idem_ext he fun j => by rw [hT]; rfl
      map_mul' := fun v w => funext fun m => idem_ext he fun j => by
        rw [hT, Pi.mul_apply, Pi.mul_apply, ← mul_assoc _ (T v m), hT, mul_right_comm _ _ (T w m),
          hT]; ring
      map_zero' := funext fun m => idem_ext he fun j => by rw [hT]; rfl
      map_add' := fun v w => funext fun m => idem_ext he fun j => by
        rw [hT, Pi.add_apply, Pi.add_apply, mul_add, mul_add, hT, hT]
      commutes' := fun r => funext fun m => idem_ext he fun j => by rw [hT]; rfl }
  refine ⟨θ, ⟨fun v w h => funext fun m => idem_ext he fun j => ?_, fun v => ?_⟩, hT⟩
  · have h1 := hT v (m + j) j
    have h2 := hT w (m + j) j
    rw [add_sub_cancel_right] at h1 h2
    rw [← h1, ← h2]; exact congrArg (fun u => e j * u (m + j)) h
  · refine ⟨fun m => ∑ k, e k * v (m + k), funext fun m => idem_ext he fun j => ?_⟩
    refine (hT (fun m => ∑ k, e k * v (m + k)) m j).trans ?_
    rw [idem_mul_sum he (fun k => v (m - j + k)), sub_add_cancel]
end tw

theorem absIntClosed_mayerVietoris_splitting {R M : Type} [CommRing R] (hR : IsAbsIntClosedQuotient R) {f g : R} (hfg : f + g = 1)
    [AddCommGroup M] [Fintype M] (e : M → Localization.Away (f * g))
    (he : CompleteOrthogonalIdempotents e) :
    ∃ (a : {p : PrimeSpectrum R // f ∉ p.asIdeal} → M)
      (a' : {p : PrimeSpectrum R // g ∉ p.asIdeal} → M), IsLocallyConstant a ∧
      IsLocallyConstant a' ∧ ∀ p hf hg, ∃ q : PrimeSpectrum (Localization.Away (f * g)),
        comap (algebraMap R _) q = p ∧ e (a ⟨p, hf⟩ - a' ⟨p, hg⟩) ∉ q.asIdeal := by
  classical
  let A := Localization.Away f
  let A' := Localization.Away g
  let A'' := Localization.Away (f * g)
  have hu : IsUnit (algebraMap R A'' (f * g)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, IsUnit.mul_iff] at hu
  let α0 : A →ₐ[R] A'' := IsLocalization.liftAlgHom (M := Submonoid.powers f)
    (f := Algebra.ofId R A'') (by rintro ⟨_, n, rfl⟩; simpa using hu.1.pow n)
  let β0 : A' →ₐ[R] A'' := IsLocalization.liftAlgHom (M := Submonoid.powers g)
    (f := Algebra.ofId R A'') (by rintro ⟨_, n, rfl⟩; simpa using hu.2.pow n)
  obtain ⟨θ, hθ, hθe⟩ := exists_twist R he
  let α := α0.compLeft M
  let β := θ.comp (β0.compLeft M)
  have hβ : LocAway f β := ((LocAway.of_mul f g β0).pi M).comp_bij θ hθ
  have hα : LocAway g α := by
    have : IsLocalization.Away (g * f) A'' := by rw [mul_comm]; infer_instance
    exact (LocAway.of_mul g f α0).pi M
  let C := AlgHom.equalizer (α.comp (AlgHom.fst R (M → A) (M → A')))
    (β.comp (AlgHom.snd R (M → A) (M → A')))
  let p : C →ₐ[R] (M → A) := (AlgHom.fst R (M → A) (M → A')).comp C.val
  let p' : C →ₐ[R] (M → A') := (AlgHom.snd R (M → A) (M → A')).comp C.val
  have hc : ∀ c, α (p c) = β (p' c) := fun c => c.2
  have hp : LocAway f p := hβ.glue
    ((IsLocalization.Away.algebraMap_isUnit (S := A) f).map (algebraMap A (M → A))) p p' hc
    (fun u v h => ⟨⟨(u, v), h⟩, rfl, rfl⟩) fun c h h' => Subtype.ext (Prod.ext h h')
  have hp' : LocAway g p' := hα.glue
    ((IsLocalization.Away.algebraMap_isUnit (S := A') g).map (algebraMap A' (M → A'))) p' p
    (fun c => (hc c).symm)
    (fun u v h => ⟨⟨(v, u), h.symm⟩, rfl, rfl⟩) fun c h h' => Subtype.ext (Prod.ext h' h)
  have loc : ∀ Q : ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → Prop,
      RingHom.OfLocalizationSpan Q → RingHom.RespectsIso Q →
      (∀ (T : Type) [CommRing T], Q (algebraMap T (M → T))) → Q (algebraMap R C) := by
    intro Q h1 h2 h3
    refine h1.ofIsLocalization h2 _ {f, g} ?_ ?_
    · rw [Ideal.eq_top_iff_one, ← hfg]
      exact add_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    · rintro ⟨_, rfl | rfl⟩
      · exact ⟨A, M → A, _, _, _, p.toAlgebra, inferInstance, hp.isLoc, algebraMap _ _,
          RingHom.ext fun r => (p.commutes r).symm, h3 A⟩
      · exact ⟨A', M → A', _, _, _, p'.toAlgebra, inferInstance, hp'.isLoc, algebraMap _ _,
          RingHom.ext fun r => (p'.commutes r).symm, h3 A'⟩
  have hE : Algebra.Etale R C := RingHom.etale_algebraMap.mp <|
    loc @RingHom.Etale RingHom.Etale.ofLocalizationSpan RingHom.Etale.respectsIso
      fun T _ => RingHom.etale_algebraMap.mpr inferInstance
  have hF : (algebraMap R C).Finite :=
    loc @RingHom.Finite RingHom.finite_ofLocalizationSpan RingHom.finite_respectsIso
      fun T _ => RingHom.finite_algebraMap.mpr inferInstance
  have hs : Function.Surjective (comap (algebraMap R C)) := by
    intro x
    have aux : ∀ (r : R) (ψ : C →ₐ[R] Localization.Away r), r ∉ x.asIdeal →
        ∃ y, comap (algebraMap R C) y = x := by
      intro r ψ hr
      obtain ⟨z, hz⟩ : x ∈ Set.range (comap (algebraMap R (Localization.Away r))) := by
        rw [localization_away_comap_range _ r]; exact hr
      refine ⟨comap ψ.toRingHom z, ?_⟩
      rw [← hz]; ext t; simp
    by_cases hx : f ∈ x.asIdeal
    · refine aux g ((Pi.evalAlgHom R _ 0).comp p') fun h => x.2.ne_top ?_
      rw [Ideal.eq_top_iff_one, ← hfg]; exact add_mem hx h
    · exact aux f ((Pi.evalAlgHom R _ 0).comp p) hx
  obtain ⟨s, hs1, hs2⟩ := hR.exists_section hF.to_isIntegral hs
  have hs3 : ∀ r x, algebraMap R C r ∈ (s x).asIdeal ↔ r ∈ x.asIdeal := fun r x => by
    conv_rhs => rw [← hs2 x]
    rfl
  obtain ⟨z, hz1, hz2⟩ := hp.exists_lift (fun x : {p : PrimeSpectrum R // f ∉ p.asIdeal} => s x.1)
    (hs1.comp continuous_subtype_val) fun x h => x.2 ((hs3 _ _).mp h)
  obtain ⟨z', hz1', hz2'⟩ := hp'.exists_lift
    (fun x : {p : PrimeSpectrum R // g ∉ p.asIdeal} => s x.1)
    (hs1.comp continuous_subtype_val) fun x h => x.2 ((hs3 _ _).mp h)
  obtain ⟨l, hl1, hl2⟩ := label _ (CompleteOrthogonalIdempotents.single fun _ : M => A)
  obtain ⟨l', hl1', hl2'⟩ := label _ (CompleteOrthogonalIdempotents.single fun _ : M => A')
  refine ⟨l ∘ z, l' ∘ z', hl1.comp_continuous hz1, hl1'.comp_continuous hz1', fun x hf hg => ?_⟩
  have hmem : ∀ c, p c ∈ (z ⟨x, hf⟩).asIdeal ↔ c ∈ (s x).asIdeal := fun c => by
    rw [← hz2 ⟨x, hf⟩]; rfl
  obtain ⟨w, hw⟩ := hα.exists_comap (z ⟨x, hf⟩) (by
    rw [← p.commutes, hmem, hs3]; exact hg)
  have hw1 : ∀ u, α u ∈ w.asIdeal ↔ u ∈ (z ⟨x, hf⟩).asIdeal := fun u => by rw [← hw]; rfl
  have hw' : comap β.toRingHom w = z' ⟨x, hg⟩ := by
    let := p'.toAlgebra
    have := hp'.isLoc
    apply localization_comap_injective (M → A') (Submonoid.powers (algebraMap R C g))
    refine Eq.trans ?_ (hz2' ⟨x, hg⟩).symm
    ext c
    change β (p' c) ∈ w.asIdeal ↔ _
    rw [← hc, hw1, hmem]
  refine ⟨comap (algebraMap A'' (M → A'')) w, ?_, fun hk => ?_⟩
  · ext r
    change algebraMap R (M → A'') r ∈ w.asIdeal ↔ _
    rw [← α.commutes, hw1, ← p.commutes, hmem, hs3]
  · have h1 := mt (hw1 _).mp (hl2 (z ⟨x, hf⟩))
    have h2 : β (Pi.single (l' (z' ⟨x, hg⟩)) 1) ∉ w.asIdeal := by
      have := hl2' (z' ⟨x, hg⟩)
      rw [← hw'] at this ⊢; exact this
    simp only [Function.comp] at hk
    generalize l (z ⟨x, hf⟩) = m at *
    generalize l' (z' ⟨x, hg⟩) = m' at *
    have : α (Pi.single m 1) * β (Pi.single m' 1) =
        α (Pi.single m 1) * algebraMap A'' (M → A'') (e (m - m')) := by
      funext k
      by_cases hkm : k = m
      · subst hkm
        simp only [Pi.mul_apply]
        congr 1
        refine idem_ext he fun j => (hθe _ _ _).trans ?_
        by_cases hj : j = k - m'
        · subst hj; simp [(he.idem _).eq]
        · have : k - j ≠ m' := fun h => hj (by rw [← h]; simp)
          simp [this, he.ortho hj]
      · simp [α, hkm]
    exact (w.2.mem_or_mem (this ▸ w.asIdeal.mul_mem_left _ hk)).elim h1 h2

theorem absIntClosedH1Vanishing_holds : AbsIntClosedMayerVietorisH1Vanishing := by
  intro R _ hR f g hfg n hn M _ hM φ hφ
  let A'' := Localization.Away (f * g)
  have hu : IsUnit (algebraMap R A'' (f * g)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, IsUnit.mul_iff] at hu
  let ρ : PrimeSpectrum A'' → {p : PrimeSpectrum R // f ∉ p.asIdeal ∧ g ∉ p.asIdeal} := fun q =>
    ⟨comap (algebraMap R A'') q, fun h => q.2.ne_top (q.asIdeal.eq_top_of_isUnit_mem h hu.1),
      fun h => q.2.ne_top (q.asIdeal.eq_top_of_isUnit_mem h hu.2)⟩
  have hψ : IsLocallyConstant (φ ∘ ρ) := hφ.comp_continuous ((continuous_comap _).subtype_mk _)
  let N := AddSubgroup.closure (Set.range (φ ∘ ρ))
  have : AddGroup.FG N := (AddGroup.fg_iff_addSubgroup_fg N).mpr
    ((AddSubgroup.fg_iff N).mpr ⟨_, rfl, hψ.range_finite⟩)
  have : Finite N := AddCommGroup.finite_of_fg_isAddTorsion N fun m =>
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, Subtype.ext (hM m)⟩
  have := Fintype.ofFinite N
  let ψ : PrimeSpectrum A'' → N := fun q => ⟨(φ ∘ ρ) q, AddSubgroup.subset_closure ⟨q, rfl⟩⟩
  obtain ⟨e, he, hel⟩ := unlabel ψ (IsLocallyConstant.desc ψ Subtype.val hψ Subtype.val_injective)
  obtain ⟨a, a', ha, ha', h⟩ := absIntClosed_mayerVietoris_splitting hR hfg e he
  refine ⟨Subtype.val ∘ a, Subtype.val ∘ a', ha.comp _, ha'.comp _, fun p => ?_⟩
  obtain ⟨q, hq, hk⟩ := h p.1 p.2.1 p.2.2
  have hρ : ρ q = p := Subtype.ext hq
  have := congrArg Subtype.val ((hel _ _).mp hk)
  simpa [ψ, hρ] using this

end EtaleCohomologyTheory
end
end
