import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.FiniteTypeRing
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.LocalStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TriangularMinors
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E} {R : CompleteNoetherianLocalAlgebra E}
  {Φ σ : Matrix (Fin a) (Fin a) R.R}

theorem hle {T : Type} [CommRing T] [Algebra (OE E) T] (𝔞 : Ideal T) (g : TameRelationRing q z a →ₐ[OE E] T)
    (hg : mA q z a ≤ 𝔞.comap g) (n : ℕ) : mA q z a ^ (n + 1) ≤ (𝔞 ^ n).comap g :=
  (Ideal.pow_le_pow_right n.le_succ).trans ((Ideal.pow_right_mono hg n).trans (Ideal.le_comap_pow _ n))
noncomputable def qm (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) {T : Type} [CommRing T]
    [Algebra (OE E) T] (𝔞 : Ideal T) (g : TameRelationRing q z a →ₐ[OE E] T) (hg : mA q z a ≤ 𝔞.comap g) (n : ℕ) :
    R.R →ₐ[OE E] T ⧸ 𝔞 ^ n :=
  (Ideal.quotientMapₐ (𝔞 ^ n) g (hle 𝔞 g hg n)).comp (fq hU fd n)
section maps
variable (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) {T : Type} [CommRing T]
  [Algebra (OE E) T] (𝔞 : Ideal T) (g : TameRelationRing q z a →ₐ[OE E] T) (hg : mA q z a ≤ 𝔞.comap g)
theorem qm_phi_eq_mk (n : ℕ) (p) : qm hU fd 𝔞 g hg n (phi hU p) = Ideal.Quotient.mk _ (g p) := by
  rw [qm, AlgHom.comp_apply, ← AlgHom.comp_apply (fq hU fd n), fq_comp_phi_eq_mk]; rfl
theorem factor_comp_qm {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right h)).comp (qm hU fd 𝔞 g hg n) =
      qm hU fd 𝔞 g hg m := by
  ext x
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (fq hU fd n x)
  have e : fq hU fd m x = Ideal.Quotient.mk _ p := by
    rw [← factor_comp_fq hU fd h, AlgHom.comp_apply, ← hp]; rfl
  simp only [qm, AlgHom.comp_apply, e, ← hp]; rfl
end maps

theorem lift (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) {T : Type} [CommRing T]
    [Algebra (OE E) T] (𝔞 : Ideal T) [IsAdicComplete 𝔞 T] (g : TameRelationRing q z a →ₐ[OE E] T)
    (hg : mA q z a ≤ 𝔞.comap g) : ∃ θ : R.R →ₐ[OE E] T, θ.comp (phi hU) = g ∧
      ∀ r ∈ maximalIdeal R.R, θ r ∈ 𝔞 := by
  refine ⟨IsAdicComplete.liftAlgHom 𝔞 (qm hU fd 𝔞 g hg) (factor_comp_qm hU fd 𝔞 g hg), ?_, fun r hr => ?_⟩
  · refine IsAdicComplete.algHom_ext 𝔞 fun n => AlgHom.ext fun p => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      IsAdicComplete.mk_liftAlgHom, qm_phi_eq_mk]
  · have h1 := IsAdicComplete.mk_liftAlgHom 𝔞 (qm hU fd 𝔞 g hg) (factor_comp_qm hU fd 𝔞 g hg) 1 r
    obtain ⟨p, hp, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1
      (fq_mem_map_mA_of_mem_maximalIdeal hU fd 1 hr)
    rw [qm, AlgHom.comp_apply, ← e] at h1
    have h2 : Ideal.Quotient.mk (𝔞 ^ 1) (IsAdicComplete.liftAlgHom 𝔞 (qm hU fd 𝔞 g hg)
        (factor_comp_qm hU fd 𝔞 g hg) r) = Ideal.Quotient.mk (𝔞 ^ 1) (g p) := h1
    rw [Ideal.Quotient.eq, pow_one] at h2
    simpa using add_mem h2 (hg hp)

theorem dens (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (n : ℕ) (r : R.R) :
    ∃ p, r - phi hU p ∈ maximalIdeal R.R ^ (n + 1) := by
  have : Nontrivial (R.R ⧸ maximalIdeal R.R ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (Ideal.pow_le_self n.succ_ne_zero))
  have hl : mA q z a ^ (n + 1) ≤ (maximalIdeal R.R ^ (n + 1)).comap (phi hU) :=
    (Ideal.pow_right_mono (fun _ hp => toLiftingRing_mem_maximalIdeal hU hp) _).trans (Ideal.le_comap_pow _ _)
  let h := Ideal.quotientMapₐ (maximalIdeal R.R ^ (n + 1)) (phi hU) hl
  have u := upNil hU (B := R.R ⧸ maximalIdeal R.R ^ (n + 1)) (map_mk_pow _ (n + 1))
    (fun o ho => Ideal.mem_map_of_mem _ (R.lam o ho)) (fun r => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨o, ho⟩ := R.res r
      exact ⟨o, by simpa using Ideal.mem_map_of_mem (Ideal.Quotient.mk (maximalIdeal R.R ^ (n + 1))) ho⟩)
    (Φ.map (Ideal.Quotient.mk _)) (σ.map (Ideal.Quotient.mk _)) (fun i j => by
      have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (maximalIdeal R.R ^ (n + 1))) (hU.1.hΦ i j)
      by_cases hij : i = j <;> simpa [scalar_apply, diagonal_apply, hij] using this) (fun i j => by
      have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (maximalIdeal R.R ^ (n + 1))) (hU.1.hσ i j)
      by_cases hij : i = j <;> simpa [one_apply, hij] using this) (by
      have := congrArg (Ideal.Quotient.mk (maximalIdeal R.R ^ (n + 1))).mapMatrix hU.1.rel
      simpa only [map_mul, map_pow, RingHom.mapMatrix_apply] using this)
  have hh : ∀ p, h (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (phi hU p) := fun p => rfl
  have key : h.comp (fq hU fd n) = Ideal.Quotient.mkₐ (OE E) _ := by
    obtain ⟨h1, h2⟩ := phi_spec hU
    obtain ⟨h3, h4⟩ := map_fq_eq_map_mk hU fd n
    refine u.unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · rw [AlgHom.coe_comp, ← Matrix.map_map, h3, Matrix.map_map, ← h1, Matrix.map_map]
      congr 1
    · rw [AlgHom.coe_comp, ← Matrix.map_map, h4, Matrix.map_map, ← h2, Matrix.map_map]
      congr 1
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (fq hU fd n r)
  refine ⟨p, Ideal.Quotient.eq.1 ?_⟩
  have := congrArg (fun f : R.R →ₐ[OE E] R.R ⧸ maximalIdeal R.R ^ (n + 1) => f r) key
  simp only [AlgHom.comp_apply, ← hp, hh, Ideal.Quotient.mkₐ_eq_mk] at this
  exact this.symm
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open scoped Matrix Classical
open Polynomial

namespace TameTaylorWilesSystems
noncomputable section
namespace TypeIdealGenerators
variable {a s : ℕ} {A B : Type} [CommRing A] [CommRing B]

def charpolyGenerator (n : Fin s → ℕ) (c : Fin s → A) (σ : Matrix (Fin a) (Fin a) A) (i : ℕ) : A :=
  (σ.charpoly - ∏ j, (X - C (c j)) ^ n j).coeff i
def minorGenerator (n : Fin s → ℕ) (c : Fin s → A) (σ : Matrix (Fin a) (Fin a) A) (I : Finset (Fin s))
    (f g : Fin (a - ∑ j ∈ I, n j + 1) → Fin a) : A :=
  ((aeval σ (∏ j ∈ I, (X - C (c j)))).submatrix f g).det

theorem typeIdeal_eq_span (n : Fin s → ℕ) (c : Fin s → A) (σ : Matrix (Fin a) (Fin a) A) :
    tyI n c σ = Ideal.span ({r | ∃ i, r = charpolyGenerator n c σ i} ∪ {r | ∃ I f g, r = minorGenerator n c σ I f g}) := rfl

theorem map_aeval (φ : A →+* B) (σ : Matrix (Fin a) (Fin a) A) (p : A[X]) :
    (aeval σ p).map φ = aeval (σ.map φ) (p.map φ) := by
  have h1 : (aeval σ p).map φ = φ.mapMatrix (p.eval₂ (algebraMap A _) σ) := rfl
  rw [h1, Polynomial.hom_eval₂, aeval_def, Polynomial.eval₂_map]
  congr 1
  ext r u v
  simp [Matrix.algebraMap_matrix_apply, apply_ite φ]

theorem map_charpolyGenerator (φ : A →+* B) (n : Fin s → ℕ) (c : Fin s → A) (σ : Matrix (Fin a) (Fin a) A) (i : ℕ) :
    φ (charpolyGenerator n c σ i) = charpolyGenerator n (fun j => φ (c j)) (σ.map φ) i := by
  simp only [charpolyGenerator, ← Polynomial.coeff_map, Polynomial.map_sub, Matrix.charpoly_map, Polynomial.map_prod,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]

theorem map_minorGenerator (φ : A →+* B) (n : Fin s → ℕ) (c : Fin s → A) (σ : Matrix (Fin a) (Fin a) A)
    (I : Finset (Fin s)) (f g : Fin (a - ∑ j ∈ I, n j + 1) → Fin a) :
    φ (minorGenerator n c σ I f g) = minorGenerator n (fun j => φ (c j)) (σ.map φ) I f g := by
  simp only [minorGenerator, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, map_aeval,
    Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

theorem map_typeIdeal_eq (φ : A →+* B) (n : Fin s → ℕ) (c : Fin s → A) (σ : Matrix (Fin a) (Fin a) A) :
    Ideal.map φ (tyI n c σ) = tyI n (fun j => φ (c j)) (σ.map φ) := by
  rw [typeIdeal_eq_span, typeIdeal_eq_span, Ideal.map_span]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨r, (⟨i, rfl⟩ | ⟨I, f, g, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, map_charpolyGenerator φ n c σ i⟩
    · exact Or.inr ⟨I, f, g, map_minorGenerator φ n c σ I f g⟩
  · rintro (⟨i, rfl⟩ | ⟨I, f, g, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, rfl⟩, map_charpolyGenerator φ n c σ i⟩
    · exact ⟨_, Or.inr ⟨I, f, g, rfl⟩, map_minorGenerator φ n c σ I f g⟩

theorem minor_right {m : ℕ} (N Y : Matrix (Fin a) (Fin a) A) (f g : Fin m → Fin a) :
    ((N * Y).submatrix f g).det ∈ Ideal.span {r | ∃ f' g' : Fin m → Fin a, r = (N.submatrix f' g').det} := by
  rw [Matrix.submatrix_mul N Y f id g Function.bijective_id, PadicHodge.TriangularMinors.cb]
  exact Ideal.sum_mem _ fun h _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f, h, rfl⟩)

theorem minor_left {m : ℕ} (N Y : Matrix (Fin a) (Fin a) A) (f g : Fin m → Fin a) :
    ((Y * N).submatrix f g).det ∈ Ideal.span {r | ∃ f' g' : Fin m → Fin a, r = (N.submatrix f' g').det} := by
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_mul]
  have := minor_right Nᵀ Yᵀ g f
  refine Ideal.span_le.2 (fun r hr => ?_) this
  obtain ⟨f', g', rfl⟩ := hr
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
  exact Ideal.subset_span ⟨g', f', rfl⟩

theorem minor_conj {m : ℕ} (N : Matrix (Fin a) (Fin a) A) (Y Z : Matrix (Fin a) (Fin a) A) (f g : Fin m → Fin a) :
    ((Y * N * Z).submatrix f g).det ∈ Ideal.span {r | ∃ f' g' : Fin m → Fin a, r = (N.submatrix f' g').det} := by
  refine Ideal.span_le.2 (fun r hr => ?_) (minor_right (Y * N) Z f g)
  obtain ⟨f', g', rfl⟩ := hr
  exact minor_left N Y f' g'
end TypeIdealGenerators
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical
open Polynomial

namespace TameTaylorWilesSystems
noncomputable section
namespace TypeIdealGenerators
variable {a s : ℕ} {A : Type} [CommRing A]

def matrixConjAlgHom (X : (Matrix (Fin a) (Fin a) A)ˣ) : Matrix (Fin a) (Fin a) A →ₐ[A] Matrix (Fin a) (Fin a) A where
  toFun M := X.val * M * X⁻¹.val
  map_one' := by simp
  map_mul' M N := by simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp
  map_add' M N := by simp [mul_add, add_mul]
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul]

theorem typeIdeal_conj_le (n : Fin s → ℕ) (c : Fin s → A) (Y : (Matrix (Fin a) (Fin a) A)ˣ)
    (σ : Matrix (Fin a) (Fin a) A) : tyI n c (Y.val * σ * Y⁻¹.val) ≤ tyI n c σ := by
  rw [typeIdeal_eq_span n c (Y.val * σ * Y⁻¹.val)]
  refine Ideal.span_le.2 ?_
  rintro r (⟨i, rfl⟩ | ⟨I, f, g, rfl⟩)
  · have : charpolyGenerator n c (Y.val * σ * Y⁻¹.val) i = charpolyGenerator n c σ i := by
      simp only [charpolyGenerator]; rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj]
    rw [this]; exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
  · have e : aeval (Y.val * σ * Y⁻¹.val) (∏ j ∈ I, (X - C (c j))) =
        Y.val * aeval σ (∏ j ∈ I, (X - C (c j))) * Y⁻¹.val :=
      Polynomial.aeval_algHom_apply (matrixConjAlgHom Y) σ _
    have h := minor_conj (aeval σ (∏ j ∈ I, (X - C (c j)))) Y.val Y⁻¹.val f g
    simp only [minorGenerator, SetLike.mem_coe]
    rw [e]
    refine Ideal.span_le.2 (fun r hr => ?_) h
    obtain ⟨f', g', rfl⟩ := hr
    exact Ideal.subset_span (Or.inr ⟨I, f', g', rfl⟩)

theorem typeIdeal_diagonal_eq_bot (bb : Fin a → Fin s) (c : Fin s → A) (n : Fin s → ℕ)
    (hn : ∀ j, n j = (Finset.univ.filter fun i => bb i = j).card) :
    tyI n c (Matrix.diagonal fun i => c (bb i)) = ⊥ := by
  rw [typeIdeal_eq_span]
  refine Ideal.span_eq_bot.2 ?_
  rintro r (⟨i, rfl⟩ | ⟨I, f, g, rfl⟩)
  · have hp : (Matrix.diagonal fun i => c (bb i)).charpoly = ∏ j, (X - C (c j)) ^ n j := by
      rw [Matrix.charpoly_diagonal, ← Finset.prod_fiberwise Finset.univ bb]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hn j, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    simp [charpolyGenerator, hp]
  · simp only [minorGenerator]
    set e : Fin a → A := fun i => ∏ j ∈ I, (c (bb i) - c j)
    have hN : aeval (Matrix.diagonal fun i => c (bb i)) (∏ j ∈ I, (X - C (c j))) = Matrix.diagonal e := by
      have h1 := Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom A : (Fin a → A) →ₐ[A] _)
        (fun i => c (bb i)) (∏ j ∈ I, (X - C (c j)))
      simp only [Matrix.diagonalAlgHom_apply] at h1
      rw [h1]
      congr 1
      ext i
      simp [e, map_prod, Finset.prod_apply]
    rw [hN]
    have he : ∀ i, bb i ∈ I → e i = 0 := fun i hi =>
      Finset.prod_eq_zero hi (sub_self _)
    let S := Finset.univ.filter fun i => bb i ∉ I
    have hS : S.card + ∑ j ∈ I, n j = a := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a)))
        (fun i => bb i ∉ I)
      have h2 : (Finset.univ.filter fun i => ¬ bb i ∉ I).card = ∑ j ∈ I, n j := by
        rw [Finset.card_eq_sum_card_fiberwise (f := bb) (t := I) (fun i hi => by simpa using hi)]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hn j]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ hj, h⟩
      rw [h2, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    by_cases hinj : Function.Injective f
    · obtain ⟨k, hk⟩ : ∃ k, f k ∉ S := by
        by_contra h
        push Not at h
        have := Fintype.card_le_of_injective (fun k => (⟨f k, h k⟩ : S))
          (fun k k' e => hinj (congrArg Subtype.val e))
        simp only [Fintype.card_fin, Fintype.card_coe] at this
        omega
      refine Matrix.det_eq_zero_of_row_eq_zero k fun t => ?_
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
      split_ifs with h
      · exact he _ (by simpa [S] using hk)
      · rfl
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨k, k', hkk, hne⟩ := hinj
      exact Matrix.det_zero_of_row_eq hne (funext fun t => by simp [hkk])

theorem typeIdeal_eq_bot_of_conj_diagonal (bb : Fin a → Fin s) (c : Fin s → A) (n : Fin s → ℕ)
    (hn : ∀ j, n j = (Finset.univ.filter fun i => bb i = j).card) (M : Matrix (Fin a) (Fin a) A)
    (X : (Matrix (Fin a) (Fin a) A)ˣ) (hX : X.val * M * X⁻¹.val = Matrix.diagonal fun i => c (bb i)) :
    tyI n c M = ⊥ := by
  have hM : M = X⁻¹.val * (Matrix.diagonal fun i => c (bb i)) * X⁻¹⁻¹.val := by
    rw [← hX, inv_inv]; simp [mul_assoc]
  rw [eq_bot_iff, hM, ← typeIdeal_diagonal_eq_bot bb c n hn]
  exact typeIdeal_conj_le n c X⁻¹ _
end TypeIdealGenerators
end
end TameTaylorWilesSystems
end
