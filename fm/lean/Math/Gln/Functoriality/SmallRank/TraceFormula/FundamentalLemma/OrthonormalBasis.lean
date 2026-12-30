import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.CyclicVectors
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.BinaryQuadraticForms
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisInduction
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.LieAlgebraForm
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.WeightedCorrespondence
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.SelfDualLattices
section
open Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices OrthonormalBasisLattice

def OrthonormalBasisTheorem : Prop := ∀ (K : Type) [NormedField K] [StarRing K] (q : ℕ) (ϖ : K) (F : Subfield K) (a b : F) (ω : K),
  IsUnramifiedQuadratic₂ K q ϖ → IsStarFixedLocalField K F q ϖ → Gen K F a b ω →
  ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (H : V → V → K) (M : AddSubgroup V), Hy H M →
    ∃ φ : V ≃ₗ[K] (Fin (Module.finrank K V) → K), (∀ x y, star (φ x) ⬝ᵥ φ y = H x y) ∧ ∀ x, x ∈ M ↔ ∀ i, ‖φ x i‖ ≤ 1

namespace HermitianNormRepresentation

theorem rep {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F} (hF : LF F q ϖ) (hQ : IsUnramifiedQuadratic F a b) {u : F} (hu : ‖u‖ = 1) :
    ∃ x y : F, x * x + b * x * y - a * y * y = u := by
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  have h1 : spectralNorm F F u = 1 := by
    have := spectralNorm_extends (K := F) (L := F) u
    simpa [hu] using this
  obtain ⟨w, hw⟩ := UnitaryTraceFormula.Fl.QuadraticNormArithmetic.exists_norm_eq_of_spectralNorm (A := F) hF hQ h1
  refine ⟨w.re, w.im, ?_⟩
  rw [← hw, QuadraticAlgebra.norm_def]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]

theorem ns {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {F : Subfield K} {a b : F} {ω : K}
    (hF : IsStarFixedLocalField K F q ϖ) (hG : Gen K F a b ω) (u : K) (hs : star u = u) (hu : ‖u‖ = 1) : ∃ s, star s * s = u := by
  obtain ⟨hϖ, hL, -⟩ := hF.2
  have hm : u ∈ F := (hF.1 u).2 hs
  obtain ⟨x, y, e⟩ := rep (u := (⟨u, hm⟩ : F)) hL hG.1 hu
  have e' : (x : K) * x + b * x * y - a * y * y = u := congrArg Subtype.val e
  have hfix : ∀ z : F, star (z : K) = z := fun z => (hF.1 _).1 z.2
  refine ⟨(x : K) + y * ω, ?_⟩
  simp only [star_add, star_mul', hfix, hG.2.2.2.1]
  linear_combination e' - (y : K) * y * hG.2.2.1

end HermitianNormRepresentation

theorem orthonormalBasisTheorem_holds : OrthonormalBasisTheorem := by
  intro K _ _ q ϖ F a b ω hU hF hG V _ _ _ H M h
  obtain ⟨τ, h1, h2⟩ := by
    haveI := hU.ultra
    exact UnitaryTraceFormula.CayleyTransform.exists_tau hU
  exact exists_isometry_of_selfDual hU h1 h2 (HermitianNormRepresentation.ns hF hG) h

end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices IntegralMatrixLattice UnitaryTraceFormula.IntegralClosureIndex
namespace DotProductLattice
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {F : Subfield K} {a b : F} {ω : K}
  {A : Type} [CommRing A] [Algebra F A] {X : A} {l : A →ₗ[F] F} {N : ℕ} {P : F[X]}

theorem norm_sub_le_max_ultrametric₄ [IsUltrametricDist K] (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem nk (hU : IsUnramifiedQuadratic₂ K q ϖ) {ϖ' : F} (hL : LF F q ϖ') (hF : IsStarFixedLocalField K F q ϖ) (hG : Gen K F a b ω) (u v : F)
    (h : ‖(u : K) + (v : K) * ω‖ ≤ 1) : ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 := by
  have := hU.ultra
  obtain ⟨hq, hω1, hω2, hωs, -⟩ := hG
  have hfix : ∀ x : F, star (x : K) = x := fun x => (hF.1 _).1 x.2
  have hd : ‖(b : K) ^ 2 + 4 * a‖ = 1 := by
    have := disc_unit hL hq
    exact this
  have hsq : (2 * ω - b) ^ 2 = (b : K) ^ 2 + 4 * a := by
    linear_combination 4 * hω2
  have hn : ‖2 * ω - (b : K)‖ = 1 := by
    have h1 : ‖2 * ω - (b : K)‖ ^ 2 = 1 := by rw [← norm_pow, hsq, hd]
    have h2 : 0 ≤ ‖2 * ω - (b : K)‖ := norm_nonneg _
    nlinarith
  have hz : (u : K) + v * ω - star ((u : K) + v * ω) = v * (2 * ω - b) := by
    simp only [star_add, star_mul', hfix, hωs]; ring
  have hv : ‖v‖ ≤ 1 := by
    have h1 : ‖(v : K) * (2 * ω - b)‖ ≤ 1 := by
      rw [← hz]
      refine (norm_sub_le_max_ultrametric₄ _ _).trans (max_le h ?_)
      rw [hU.iso]; exact h
    rw [norm_mul, hn, mul_one] at h1
    exact h1
  refine ⟨?_, hv⟩
  have e : (u : K) = ((u : K) + v * ω) - v * ω := by ring
  show ‖(u : K)‖ ≤ 1
  rw [e]
  refine (norm_sub_le_max_ultrametric₄ _ _).trans (max_le h ?_)
  rw [norm_mul]
  exact mul_le_one₀ hv (norm_nonneg _) hω1

theorem norm_extendedForm_le_one_iff (hU : IsUnramifiedQuadratic₂ K q ϖ) {ϖ' : F} (hL : LF F q ϖ') (hF : IsStarFixedLocalField K F q ϖ) (hG : Gen K F a b ω) (z : QuadraticBaseChange₂ a b A) :
    ‖lamK ω l z‖ ≤ 1 ↔ IsIntegralQuadraticElement (baseChangeFunctional l z) := by
  have := hU.ultra
  constructor
  · intro h
    exact nk hU hL hF hG _ _ h
  · rintro ⟨h1, h2⟩
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
    rw [norm_mul]
    exact mul_le_one₀ h2 (norm_nonneg _) hG.2.1

theorem dot_int (hU : IsUnramifiedQuadratic₂ K q ϖ) {x y : Fin N → K} (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) : ‖star x ⬝ᵥ y‖ ≤ 1 := by
  have := hU.ultra
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (by simpa [hU.iso] using hx j) (norm_nonneg _) (hy j)

theorem lat_of {φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)} {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hU : IsUnramifiedQuadratic₂ K q ϖ) {ϖ' : F}
    (hϖ : (ϖ' : K) = ϖ) (hL : LF F q ϖ') (hF : IsStarFixedLocalField K F q ϖ) (hG : Gen K F a b ω) (hLat : IsLat φ L) : Lat (F := F) L := by
  have := hU.ultra
  have := hL.ultra
  have hsingle : ∀ i, ∀ r, ‖(Pi.single i 1 : Fin N → K) r‖ ≤ 1 := by
    intro i r
    by_cases h : r = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  let g₁ : Fin N → QuadraticBaseChange₂ a b A := fun i => φ.symm (Pi.single i 1)
  let g₂ : Fin N → QuadraticBaseChange₂ a b A := fun i => φ.symm (ω • Pi.single i 1)
  have hg₁ : ∀ i, g₁ i ∈ L := fun i => (hLat _).mpr (by simpa [g₁] using hsingle i)
  have hg₂ : ∀ i, g₂ i ∈ L := fun i => (hLat _).mpr fun r => by
    simp only [g₂, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_one₀ hG.2.1 (norm_nonneg _) (hsingle i r)
  refine ⟨⟨Finset.univ.image g₁ ∪ Finset.univ.image g₂, le_antisymm ?_ ?_⟩, ?_⟩
  · rw [Submodule.span_le]
    intro y hy
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_union, Set.mem_range] at hy
    rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hg₁ i
    · exact hg₂ i
  · intro y hy
    have hx := (hLat y).mp hy
    have hsum : y = ∑ i, φ.symm (Pi.single i (φ y i)) := by
      rw [← map_sum, Finset.univ_sum_single, LinearEquiv.symm_apply_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨u, v, e⟩ := hG.2.2.2.2 (φ y i)
    obtain ⟨hu, hv⟩ := nk hU hL hF hG u v (e ▸ hx i)
    have e2 : (Pi.single i (φ y i) : Fin N → K) = u • Pi.single i 1 + v • (ω • Pi.single i 1) := by
      ext r
      by_cases h : r = i
      · subst h
        simpa [Subfield.smul_def] using e
      · simp [Pi.single_eq_of_ne h]
    rw [e2, map_add, map_smul, map_smul]
    have hu' : u ∈ oF F := (mem_integers_iff_norm_le_one₁₈ hL).2 hu
    have hv' : v ∈ oF F := (mem_integers_iff_norm_le_one₁₈ hL).2 hv
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_of_tower_mem _ (⟨u, hu'⟩ : oF F) (Submodule.subset_span (by simp [g₁]))
    · exact Submodule.smul_of_tower_mem _ (⟨v, hv'⟩ : oF F) (Submodule.subset_span (by simp [g₂]))
  · rw [eq_top_iff]
    intro y _
    have hlt : ‖ϖ‖ < 1 := hU.lt
    have hne : ϖ' ≠ 0 := hL.ne
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < (1 + ∑ i, ‖φ y i‖)⁻¹ by positivity) hlt
    have hmem : ϖ' ^ k • y ∈ L := (hLat _).mpr fun i => by
      rw [map_smul, Pi.smul_apply, Subfield.smul_def, smul_eq_mul, norm_mul]
      have h0 : ‖φ y i‖ ≤ 1 + ∑ i, ‖φ y i‖ := by
        have : ‖φ y i‖ ≤ ∑ i, ‖φ y i‖ :=
          Finset.single_le_sum (f := fun i => ‖φ y i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
        linarith
      have h1 : ‖((ϖ' ^ k : F) : K)‖ = ‖ϖ‖ ^ k := by simp [hϖ]
      rw [h1]
      calc ‖ϖ‖ ^ k * ‖φ y i‖ ≤ (1 + ∑ i, ‖φ y i‖)⁻¹ * (1 + ∑ i, ‖φ y i‖) :=
            mul_le_mul hk.le h0 (norm_nonneg _) (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have : y = (ϖ' ^ k)⁻¹ • (ϖ' ^ k • y) := by
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hne), one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

end DotProductLattice
open DotProductLattice

theorem cDual : FrameLatticeSelfDual := by
  intro K _ _ q ϖ F a b ω A _ _ X l N P hc X' hX h φ L hF hLat
  obtain ⟨hϖ, hLF, -⟩ := hc.fix.2
  have hU := hc.uq
  have := hU.ultra
  have hSt : IsStableQuadraticLattice a b X L := fun y hy => by
    have hy' := (hLat y).mp hy
    refine ⟨(hLat _).mpr fun i => ?_, (hLat _).mpr fun i => ?_⟩
    · rw [hF.mulX]; exact int_mulVec hU _ _ hX.2 hy' i
    · rw [hF.mulW, Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_one₀ hc.gen.2.1 (norm_nonneg _) (hy' i)
  have hSD : SDc l (h : A) L := fun y => by
    constructor
    · intro hy x hx
      refine (norm_extendedForm_le_one_iff hU hLF hc.fix hc.gen _).mp ?_
      rw [← hF.form]
      exact dot_int hU ((hLat x).mp hx) ((hLat y).mp hy)
    · intro hy
      refine (hLat y).mpr fun i => ?_
      have hs : φ.symm (Pi.single i 1) ∈ L := (hLat _).mpr fun r => by
        rw [LinearEquiv.apply_symm_apply]
        by_cases h : r = i
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      have := (norm_extendedForm_le_one_iff hU hLF hc.fix hc.gen _).mpr (hy _ hs)
      rw [← hF.form, LinearEquiv.apply_symm_apply] at this
      simpa using this
  exact ⟨lat_of hU rfl hLF hc.fix hc.gen hLat, hSt, perp_sd hLF hc.gen.1 hc.nd h hSt hSD⟩

end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices UnitaryTraceFormula.IntegralClosureIndex DotProductLattice
namespace BinaryHermitianForms
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {F : Subfield K} {a b : F} {ω : K}
  {A : Type} [CommRing A] [Algebra F A] {l : A →ₗ[F] F} {d : ℕ}

def latOf (hU : IsUnramifiedQuadratic₂ K q ϖ) {ϖ' : F} (hL : LF F q ϖ') (φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin d → K)) : Submodule (oF F) (QuadraticBaseChange₂ a b A) where
  carrier := {u | ∀ i, ‖φ u i‖ ≤ 1}
  add_mem' := fun {x y} hx hy i => by
    have := hU.ultra
    rw [map_add, Pi.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx i) (hy i))
  zero_mem' := fun i => by simp
  smul_mem' := fun r x hx i => by
    have e : φ (r • x) i = ((r : F) : K) * φ x i := by
      show φ ((r : F) • x) i = _
      rw [map_smul]; rfl
    rw [e, norm_mul]
    have h1 : ‖(r : F)‖ ≤ 1 := (mem_integers_iff_norm_le_one₁₈ hL).1 r.2
    exact mul_le_one₀ h1 (norm_nonneg _) (hx i)

theorem isLat_latOf (hU : IsUnramifiedQuadratic₂ K q ϖ) {ϖ' : F} (hL : LF F q ϖ') (φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin d → K)) : IsLat φ (latOf hU hL φ) :=
  fun _ => Iff.rfl

structure DD (ω : K) (l : A →ₗ[F] F) (c : A) (D : Fin d → K) (φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin d → K)) : Prop where
  mulW : ∀ u, φ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ω • φ u
  form : ∀ u v, ∑ i, star (φ u i) * D i * φ v i = lamK ω l ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * star u * v)

section
variable (hU : IsUnramifiedQuadratic₂ K q ϖ) {ϖ' : F} (hϖ : (ϖ' : K) = ϖ) (hL : LF F q ϖ') (hF : IsStarFixedLocalField K F q ϖ) (hG : Gen K F a b ω)
  (hnd : ∀ y : A, y ≠ 0 → ∃ x, l (x * y) ≠ 0) {c : Aˣ} {D : Fin d → K} {φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin d → K)}
include hU hL hF hG

theorem lat_ω (hD : DD ω l (c : A) D φ) : ∀ y ∈ latOf hU hL φ, (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ latOf hU hL φ := by
  intro y hy i
  rw [hD.mulW, Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_one₀ hG.2.1 (norm_nonneg _) (hy i)

include hnd in
theorem mem_perp_latticeOf_iff (hD : DD ω l (c : A) D φ) (y : QuadraticBaseChange₂ a b A) :
    y ∈ perp (bU l (c : A)) (latOf hU hL φ) ↔ ∀ i, ‖D i * φ y i‖ ≤ 1 := by
  have := hU.ultra
  haveI := hL.ultra
  rw [LatticeVolumeRatio.mem_perp (LatticeVolumeRatio.good_unitaryPairing hL hG.1 hnd c), ← forall_integral_form_iff_norm_le_one hL hG.1 (lat_ω hU hL hF hG hD)]
  constructor
  · intro h i
    have hs : φ.symm (Pi.single i 1) ∈ latOf hU hL φ := fun r => by
      rw [LinearEquiv.apply_symm_apply]
      by_cases e : r = i
      · subst e; simp
      · simp [Pi.single_eq_of_ne e]
    have h1 := (norm_extendedForm_le_one_iff hU hL hF hG _).mpr (h _ hs)
    rw [← hD.form, LinearEquiv.apply_symm_apply] at h1
    have e : ∑ j, star ((Pi.single i 1 : Fin d → K) j) * D j * φ y j = D i * φ y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    rwa [e] at h1
  · intro h x hx
    refine (norm_extendedForm_le_one_iff hU hL hF hG _).mp ?_
    rw [← hD.form]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    rw [mul_assoc, norm_mul, hU.iso]
    exact mul_le_one₀ (hx j) (norm_nonneg _) (h j)

include hnd hϖ in
theorem eps_of_one [FiniteDimensional F A] [IsReduced A] (hD : DD ω l (c : A) D φ) (h1 : ∀ i, D i = 1) :
    eps (a := a) (b := b) q l (c : A) = 1 := by
  refine eps_one hL hG.1 hnd c (L := latOf hU hL φ) (lat_of hU hϖ hL hF hG (isLat_latOf hU hL φ)) (lat_ω hU hL hF hG hD) ?_
  ext y
  rw [mem_perp_latticeOf_iff hU hL hF hG hnd hD]
  simp only [h1, one_mul]
  rfl

include hnd hϖ in
theorem eps_of_pi [FiniteDimensional F A] [IsReduced A] (hD : DD ω l (c : A) D φ) {i₀ : Fin d} (h0 : D i₀ = ϖ')
    (h1 : ∀ i, i ≠ i₀ → D i = 1) : eps (a := a) (b := b) q l (c : A) = -1 := by
  have := hU.ultra
  haveI := hL.ultra
  have hq := hG.1
  have hne : (ϖ' : K) ≠ 0 := by simpa using hL.ne
  have hlt : ‖(ϖ' : K)‖ < 1 := hL.lt
  have hgt : 1 < ‖(ϖ' : K)⁻¹‖ := by
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hne)).2 hlt
  set L := latOf hU hL φ with hLdef
  have hLat : Lat (F := F) L := lat_of hU hϖ hL hF hG (isLat_latOf hU hL φ)
  let vv : K → QuadraticBaseChange₂ a b A := fun z => φ.symm (Pi.single i₀ (z * (ϖ' : K)⁻¹))
  have cv : ∀ z i, φ (vv z) i = if i = i₀ then z * (ϖ' : K)⁻¹ else 0 := fun z i => by
    simp only [vv, LinearEquiv.apply_symm_apply, Pi.single_apply]
  set v₁ := vv 1 with hv₁d
  set v₂ := vv ω with hv₂d
  have ev₂ : (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * v₁ = v₂ := by
    apply φ.injective
    rw [hD.mulW]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, hv₁d, hv₂d, cv]
    split_ifs <;> simp
  have hpv : ∀ z, ‖z‖ ≤ 1 → ϖ' • vv z ∈ L := fun z hz i => by
    rw [map_smul, Pi.smul_apply, cv, Subfield.smul_def, smul_eq_mul]
    split_ifs
    · rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]; exact hz
    · simp
  have hv₁ : v₁ ∉ L := by
    intro h
    have h2 := h i₀
    rw [hv₁d, cv, if_pos rfl, one_mul] at h2
    exact absurd h2 (not_le.2 hgt)
  set D₁ := L ⊔ Submodule.span (oF F) {v₁} with hD₁d
  set D₂ := D₁ ⊔ Submodule.span (oF F) {v₂} with hD₂d
  have hD₁ : Lat (F := F) D₁ := LatticeVolumeRatio.lat_add_vec hLat v₁
  have hD₂ : Lat (F := F) D₂ := LatticeVolumeRatio.lat_add_vec hD₁ v₂
  have hv₂ : v₂ ∉ D₁ := by
    intro h
    obtain ⟨m, hm, w, hw, e⟩ := Submodule.mem_sup.1 h
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have e2 := congrFun (congrArg φ e) i₀
    have e3 : φ (r • v₁) i₀ = ((r : F) : K) * (ϖ' : K)⁻¹ := by
      show φ ((r : F) • v₁) i₀ = _
      rw [map_smul, Pi.smul_apply, hv₁d, cv, if_pos rfl, Subfield.smul_def, smul_eq_mul, one_mul]
    rw [map_add, Pi.add_apply, e3, hv₂d, cv, if_pos rfl] at e2
    have e4 : φ m i₀ = (((-(r : F) * ϖ'⁻¹ : F)) : K) + (((ϖ'⁻¹ : F)) : K) * ω := by
      push_cast
      linear_combination e2
    have h3 := hm i₀
    rw [e4] at h3
    have h4 := (nk hU hL hF hG _ _ h3).2
    have h5 : ‖(ϖ' : K)⁻¹‖ ≤ 1 := by
      have : ‖((ϖ'⁻¹ : F) : K)‖ ≤ 1 := h4
      simpa using this
    exact absurd h5 (not_le.2 hgt)
  have hq1 := one_lt_q hL
  have hlog : Nat.log q q = 1 := by simpa using Nat.log_pow hq1 1
  have x1 : chi q D₁ L = 1 := by
    rw [chi_le hL hD₁ hLat le_sup_left, latticeIndex_sup_span_singleton hL hv₁ (hpv 1 (by simp)), hlog]; rfl
  have x2 : chi q D₂ D₁ = 1 := by
    rw [chi_le hL hD₂ hD₁ le_sup_left, latticeIndex_sup_span_singleton hL hv₂ ((le_sup_left : L ≤ D₁) (hpv ω hG.2.1)), hlog]; rfl
  have x3 : chi q D₂ L = 2 := by
    rw [← chi_add hL hD₂ hD₁ hLat, x1, x2]; rfl
  have hDn : ∀ i, ‖D i‖ ≤ 1 := fun i => by
    by_cases e : i = i₀
    · rw [e, h0]; exact hlt.le
    · rw [h1 i e]; simp
  have hvp : ∀ z, ‖z‖ ≤ 1 → vv z ∈ perp (bU l (c : A)) L := fun z hz => by
    rw [hLdef, mem_perp_latticeOf_iff hU hL hF hG hnd hD]
    intro i
    rw [cv]
    split_ifs with e
    · rw [e, h0, mul_left_comm, mul_inv_cancel₀ hne, mul_one]; exact hz
    · simp
  have hP : perp (bU l (c : A)) L = D₂ := by
    apply le_antisymm
    · intro y hy
      rw [hLdef, mem_perp_latticeOf_iff hU hL hF hG hnd hD] at hy
      obtain ⟨s, t, e⟩ := hG.2.2.2.2 ((ϖ' : K) * φ y i₀)
      have h2 := hy i₀
      rw [h0, e] at h2
      obtain ⟨hs, ht⟩ := nk hU hL hF hG s t h2
      have ez : y = (y - s • v₁ - t • v₂) + s • v₁ + t • v₂ := by abel
      have hz : y - s • v₁ - t • v₂ ∈ L := fun i => by
        simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hv₁d, hv₂d, cv, Subfield.smul_def, smul_eq_mul]
        by_cases e' : i = i₀
        · subst e'
          simp only [if_true]
          have : φ y i - (s : K) * (1 * (ϖ' : K)⁻¹) - (t : K) * (ω * (ϖ' : K)⁻¹) = 0 := by
            have e2 : φ y i = ((s : K) + t * ω) * (ϖ' : K)⁻¹ := by
              rw [← e]; field_simp
            rw [e2]; ring
          rw [this]; simp
        · have h3 := hy i
          rw [h1 i e', one_mul] at h3
          simpa [e'] using h3
      rw [ez]
      refine D₂.add_mem (D₂.add_mem ((le_sup_left : D₁ ≤ D₂) ((le_sup_left : L ≤ D₁) hz)) ?_) ?_
      · exact (le_sup_left : D₁ ≤ D₂) ((le_sup_right : _ ≤ D₁) (Submodule.smul_of_tower_mem _ (⟨s, (mem_integers_iff_norm_le_one₁₈ hL).2 hs⟩ : oF F)
          (Submodule.mem_span_singleton_self v₁)))
      · exact (le_sup_right : _ ≤ D₂) (Submodule.smul_of_tower_mem _ (⟨t, (mem_integers_iff_norm_le_one₁₈ hL).2 ht⟩ : oF F)
          (Submodule.mem_span_singleton_self v₂))
    · refine sup_le (sup_le ?_ ?_) ?_
      · intro y hy
        rw [hLdef, mem_perp_latticeOf_iff hU hL hF hG hnd hD]
        intro i
        rw [norm_mul]
        exact mul_le_one₀ (hDn i) (norm_nonneg _) (hy i)
      · exact (Submodule.span_singleton_le_iff_mem _ _).2 (hvp 1 (by simp))
      · exact (Submodule.span_singleton_le_iff_mem _ _).2 (hvp ω hG.2.1)
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) hL hq
  have g := isNondegenerateSymmetricForm_of_good (LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hL hq hnd c)
  have hO := isLattice_integralClosureLattice (E := QuadraticBaseChange₂ a b A) hL
  have hOω : ∀ y ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A), (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A) := fun y hy =>
    (integralClosure (oF F) (QuadraticBaseChange₂ a b A)).mul_mem (isIntegral_omega₂ hL hq) hy
  have hPO := lat_perp hL g hO
  have hPL := lat_perp hL g hLat
  have e1 := chi_add hL hPO hLat hO
  have e2 := chi_perp (q := q) hL g hO hLat
  have e3 := chi_add hL hPO hPL hLat
  rw [hP, x3] at e3
  rw [hP] at e2
  have hev := chi_even hL hq hLat hO (lat_ω hU hL hF hG hD) hOω
  unfold eps QuadraticIntegralClosure
  show (-1 : ℤ) ^ (chi q (perp (bU l (c : A)) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) / 2).natAbs = -1
  rw [← e1, ← e3, e2]
  have : (chi q L (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) + 2 + chi q L (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))) / 2 = chi q L (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) + 1 := by omega
  rw [this]
  exact Odd.neg_one_pow (Int.natAbs_odd.2 hev.add_one)
end

end BinaryHermitianForms
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices IntegralMatrixLattice HermitianFormUniqueness NormOneScaling
namespace TorusStabiliserMap
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {F : Subfield K} {a b : F} {A : Type} [CommRing A] [Algebra F A]
  {N : ℕ} {ω : K} {X : A} {l : A →ₗ[F] F} {X' : Matrix (Fin N) (Fin N) K} {h : A} {φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)}

theorem rho_form (hG : Gen K F a b ω) (hF : Frm ω X l X' h φ) {t : QuadraticBaseChange₂ a b A} (ht : star t * t = 1) (x y : Fin N → K) :
    star (rB hG hF.mulW t *ᵥ x) ⬝ᵥ (rB hG hF.mulW t *ᵥ y) = star x ⬝ᵥ y := by
  obtain ⟨u, rfl⟩ := φ.surjective x
  obtain ⟨v, rfl⟩ := φ.surjective y
  rw [rB_mulVec_apply, rB_mulVec_apply, hF.form, hF.form]
  congr 1
  rw [star_mul']
  linear_combination ((⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * star u * v) * ht

theorem rho_comm (hG : Gen K F a b ω) (hF : Frm ω X l X' h φ) (t : QuadraticBaseChange₂ a b A) :
    rB hG hF.mulW t * X' = X' * rB hG hF.mulW t := mat_ext fun y => by
  obtain ⟨u, rfl⟩ := φ.surjective y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hF.mulX, rB_mulVec_apply, rB_mulVec_apply, ← hF.mulX, mul_left_comm]

theorem norm_charpoly_coeff_le_one_of_isIntegral (hU : IsUnramifiedQuadratic₂ K q ϖ) {ϖ' : F} (hL : LF F q ϖ') (hG : Gen K F a b ω)
    (hW : ∀ u, φ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ω • φ u) {t : QuadraticBaseChange₂ a b A} (ht : IsIntegral (oF F) t) (n : ℕ) :
    ‖(rB hG hW t).charpoly.coeff n‖ ≤ 1 := by
  have := hU.ultra
  have := hL.ultra
  obtain ⟨p, hpm, hp⟩ := ht
  let f : F[X] := p.map (oF F).subtype
  have hf : aeval t f = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hp
  have hfm : f.Monic := hpm.map _
  have h0 : aeval (rB hG hW t) (f.map F.subtype) = 0 := by
    rw [aeval_matrixRep, hf]; exact (rA hG hW).map_zero
  have hII : UnitaryTraceFormula.CayleyTransform.IsIntegralMatrixRoot (rB hG hW t) := by
    refine ⟨f.map F.subtype, hfm.map _, fun m => ?_, h0⟩
    simp only [f, Polynomial.coeff_map]
    exact (UnitaryTraceFormula.IntegralClosureIndex.mem_integers_iff_norm_le_one₁₈ hL).1 (p.coeff m).2
  exact hII.cp n

theorem isIntegral_of_norm_charpoly_coeff_le_one (hU : IsUnramifiedQuadratic₂ K q ϖ) {ϖ' : F} (hL : LF F q ϖ') (hfix : IsStarFixedLocalField K F q ϖ) (hG : Gen K F a b ω)
    (hW : ∀ u, φ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ω • φ u) {t : QuadraticBaseChange₂ a b A}
    (hc : ∀ n, ‖(rB hG hW t).charpoly.coeff n‖ ≤ 1) : IsIntegral (oF F) t := by
  have := hU.ultra
  have := hL.ultra
  set S := (rB hG hW t).charpoly with hS
  have hSm : S.Monic := Matrix.charpoly_monic _
  let Sb : K[X] := S.map (starRingEnd K)
  have hSbm : Sb.Monic := hSm.map _
  let R : K[X] := S * Sb
  have hRm : R.Monic := hSm.mul hSbm
  have hSbi : UnitaryTraceFormula.CayleyTransform.IsIntegralPolynomial Sb := fun n => by
    simp only [Sb, Polynomial.coeff_map, starRingEnd_apply, hU.iso]; exact hc n
  have hRi : UnitaryTraceFormula.CayleyTransform.IsIntegralPolynomial R := UnitaryTraceFormula.CayleyTransform.IsIntegralPolynomial.mul hc hSbi
  have hstar : R.map (starRingEnd K) = R := by
    have e : Sb.map (starRingEnd K) = S := by
      simp only [Sb, Polynomial.map_map]
      have : (starRingEnd K).comp (starRingEnd K) = RingHom.id K := by ext x; simp
      rw [this, Polynomial.map_id]
    simp only [R, Polynomial.map_mul, e]
    rw [mul_comm]
  have hlift : R ∈ Polynomial.lifts F.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have h1 : star (R.coeff n) = R.coeff n := by
      have := congrArg (fun p => Polynomial.coeff p n) hstar
      simp only [Polynomial.coeff_map] at this
      exact this
    exact ⟨⟨_, (hfix.1 _).2 h1⟩, rfl⟩
  obtain ⟨f, hf, -, hfm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hRm
  have hfi : HasIntegralCoefficients₂ f := fun n => by
    have := hRi n
    rw [← hf, Polynomial.coeff_map] at this
    exact this
  have h0 : rB hG hW (aeval t f) = rB hG hW 0 := by
    rw [← aeval_matrixRep, hf]
    have : rB hG hW (0 : QuadraticBaseChange₂ a b A) = 0 := (rA hG hW).map_zero
    rw [this]
    simp only [R, map_mul]
    rw [hS, Matrix.aeval_self_charpoly, zero_mul]
  have h1 : aeval t f = 0 := matrixRep_injective hG hW h0
  obtain ⟨Q', hQ, hQm⟩ := UnitaryTraceFormula.HermitianClassLattices.lift_monic hfm hfi
  refine ⟨Q', hQm, ?_⟩
  rw [← hQ, Polynomial.aeval_def, Polynomial.eval₂_map] at h1
  exact h1

theorem indep (hG : Gen K F a b ω) {r s : F} (h : (r : K) + s * ω = 0) : r = 0 ∧ s = 0 := by
  by_cases hs : s = 0
  · subst hs
    simp at h
    exact ⟨h, rfl⟩
  · exfalso
    obtain ⟨hq, hω1, hω2, -, -⟩ := hG
    have hsK : (s : K) ≠ 0 := by simpa using hs
    have hx : ω = ((-r / s : F) : K) := by
      push_cast
      field_simp
      linear_combination h
    have h1 : ‖(-r / s : F)‖ ≤ 1 := by
      show ‖((-r / s : F) : K)‖ ≤ 1
      rw [← hx]; exact hω1
    have h2 := hq.2.2 _ h1
    have h3 : ((-r / s : F) ^ 2 - b * (-r / s : F) - a : F) = 0 := by
      apply Subtype.coe_injective
      push_cast at hx ⊢
      rw [← hx, hω2]; ring
    rw [h3] at h2
    simp at h2

theorem eq_zero_of_extendedForm_mul_eq_zero (hG : Gen K F a b ω) (hnd : ∀ y : A, y ≠ 0 → ∃ x, l (x * y) ≠ 0) {z : QuadraticBaseChange₂ a b A}
    (hz : ∀ v, lamK ω l (z * v) = 0) : z = 0 := by
  have key : ∀ x : A, l (z.re * x) = 0 ∧ l (z.im * x) = 0 := fun x => by
    have := hz ⟨x, 0⟩
    simp only [lamK] at this
    have e1 : (z * (⟨x, 0⟩ : QuadraticBaseChange₂ a b A)).re = z.re * x := by simp
    have e2 : (z * (⟨x, 0⟩ : QuadraticBaseChange₂ a b A)).im = z.im * x := by simp
    rw [e1, e2] at this
    exact indep hG this
  ext
  · by_contra hne
    obtain ⟨x, hx⟩ := hnd z.re hne
    exact hx (by rw [mul_comm]; exact (key x).1)
  · by_contra hne
    obtain ⟨x, hx⟩ := hnd z.im hne
    exact hx (by rw [mul_comm]; exact (key x).2)

end TorusStabiliserMap
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices IntegralMatrixLattice HermitianFormUniqueness NormOneScaling TorusStabiliserMap
namespace TorusStabiliserMap
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {F : Subfield K} {a b : F} {A : Type} [CommRing A] [Algebra F A]
  {N : ℕ} {ω : K} {X : A} {l : A →ₗ[F] F} {X' : Matrix (Fin N) (Fin N) K} {h : Aˣ} {φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)}
  {P : F[X]}

theorem unitSmulLattice_mul (s t : (QuadraticBaseChange₂ a b A)ˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : smL (s * t) L = smL s (smL t L) := by
  ext y
  simp only [smL, Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨(t : QuadraticBaseChange₂ a b A) * z, ⟨z, hz, rfl⟩, by simp [mul_assoc]⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by simp [mul_assoc]⟩

theorem stab_char {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : t ∈ latticeStabiliser₂ L) : smL t L = L := by
  induction ht using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => ext y; simp [smL]
  | mul x y _ _ hx hy => rw [unitSmulLattice_mul, hy, hx]
  | inv x _ hx =>
    have := smulLattice_inv_smulLattice x L
    rwa [hx] at this

theorem surj_S (hc : Ctx q ϖ F a b ω X l N P) (hF : Frm ω X l X' (h : A) φ) {g : GL (Fin N) K}
    (h1 : g.valᴴ * g.val = 1) (h2 : g.val * X' = X' * g.val) (h3 : ∀ n, ‖g.val.charpoly.coeff n‖ ≤ 1) :
    ∃ t : (QuadraticBaseChange₂ a b A)ˣ, (star (t : QuadraticBaseChange₂ a b A) * t = 1 ∧ IsIntegral (oF F) (t : QuadraticBaseChange₂ a b A)) ∧ rho hc.gen hF.mulW t = g := by
  obtain ⟨hϖ, hL, -⟩ := hc.fix.2
  have hG := hc.gen
  have hXc : g.val * X' * (g⁻¹ : GL (Fin N) K).val = X' := by
    rw [h2, Matrix.mul_assoc, ← Units.val_mul]; simp
  have hF' : Frm ω X l X' (h : A) (φ.trans (kE g)) := by
    have := IntegralMatrixLattice.LatticeFrame.conj hF g h1
    rwa [hXc] at this
  obtain ⟨t, ht⟩ := frm_unit hc.adj hF hF'
  have hval : rB hG hF.mulW (t : QuadraticBaseChange₂ a b A) = g.val := mat_ext fun y => by
    obtain ⟨u, rfl⟩ := φ.surjective y
    rw [rB_mulVec_apply]
    exact (ht u).symm
  have hs : star (t : QuadraticBaseChange₂ a b A) * t = 1 := by
    have hz : (⟨(h : A), 0⟩ : QuadraticBaseChange₂ a b A) * (star (t : QuadraticBaseChange₂ a b A) * t - 1) = 0 := by
      refine eq_zero_of_extendedForm_mul_eq_zero hG hc.nd fun v => ?_
      have e1 := hF'.form 1 v
      have e2 := hF.form ((t : QuadraticBaseChange₂ a b A) * 1) ((t : QuadraticBaseChange₂ a b A) * v)
      rw [← ht, ← ht, e1] at e2
      have e3 : (⟨(h : A), 0⟩ : QuadraticBaseChange₂ a b A) * (star (t : QuadraticBaseChange₂ a b A) * t - 1) * v =
          (⟨(h : A), 0⟩ : QuadraticBaseChange₂ a b A) * star ((t : QuadraticBaseChange₂ a b A) * 1) * ((t : QuadraticBaseChange₂ a b A) * v) -
          (⟨(h : A), 0⟩ : QuadraticBaseChange₂ a b A) * star (1 : QuadraticBaseChange₂ a b A) * v := by
        rw [star_one, mul_one]; ring
      have hsub : ∀ z w : QuadraticBaseChange₂ a b A, lamK ω l (z - w) = lamK ω l z - lamK ω l w := fun z w => by
        simp only [lamK, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, map_sub, Subfield.coe_sub]
        ring
      rw [e3, hsub, e2, sub_self]
    have hu : IsUnit (⟨(h : A), 0⟩ : QuadraticBaseChange₂ a b A) := by
      refine ⟨⟨⟨(h : A), 0⟩, ⟨((h⁻¹ : Aˣ) : A), 0⟩, ?_, ?_⟩, rfl⟩
      · rw [← mk_mul]; simp; rfl
      · rw [← mk_mul]; simp; rfl
    have := (hu.mul_right_eq_zero).mp hz
    exact sub_eq_zero.mp this
  refine ⟨t, ⟨hs, ?_⟩, Units.ext hval⟩
  refine isIntegral_of_norm_charpoly_coeff_le_one hc.uq hL hc.fix hG hF.mulW ?_
  rw [hval]; exact h3

theorem map_T0 (hc : Ctx q ϖ F a b ω X l N P) (hF : Frm ω X l X' (h : A) φ) :
    (UnitaryTraceFormula.Fl.T0 a b A).map (rho hc.gen hF.mulW) = T0H X' := by
  obtain ⟨hϖ, hL, -⟩ := hc.fix.2
  rw [UnitaryTraceFormula.Fl.T0, T0H, MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨unit_of_form (rho_form hc.gen hF ht1), rho_comm hc.gen hF _, ?_⟩
    exact norm_charpoly_coeff_le_one_of_isIntegral hc.uq hL hc.gen hF.mulW ht2
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨t, ht, e⟩ := surj_S hc hF h1 h2 h3
    exact ⟨t, ht, e⟩

theorem inf_eq (hc : Ctx q ϖ F a b ω X l N P) (hF : Frm ω X l X' (h : A) φ) {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)}
    (hLat : IsLat φ L) :
    (IntegralUnitaryGroup₂ K N).comap (rho hc.gen hF.mulW) ⊓ UnitaryTraceFormula.Fl.T0 a b A = latticeStabiliser₂ L ⊓ UnitaryTraceFormula.Fl.T0 a b A := by
  have hU := hc.uq
  have hG := hc.gen
  ext t
  simp only [Subgroup.mem_inf, Subgroup.mem_comap]
  refine and_congr_left fun ht0 => ?_
  have htt : star (t : QuadraticBaseChange₂ a b A) * t = 1 := UnitaryTraceFormula.IntegralClosureIndex.mem_TT.1 (UnitaryTraceFormula.IntegralClosureIndex.T0_le_TT ht0)
  constructor
  · intro hk
    refine Subgroup.subset_closure ?_
    have hstab : ∀ s : (QuadraticBaseChange₂ a b A)ˣ, rho hG hF.mulW s ∈ IntegralUnitaryGroup₂ K N → ∀ y ∈ L, (s : QuadraticBaseChange₂ a b A) * y ∈ L := by
      intro s hs y hy
      refine (hLat _).mpr fun i => ?_
      rw [← rB_mulVec_apply hG hF.mulW]
      exact int_mulVec hU _ _ (unitary_and_integral_of_mem_integralUnitaryGroup hU hs).2 ((hLat y).mp hy) i
    have hinv : rho hG hF.mulW t⁻¹ ∈ IntegralUnitaryGroup₂ K N := by
      rw [map_inv]; exact Subgroup.inv_mem _ hk
    show smL t L = L
    ext w
    simp only [smL, Submodule.mem_map, LinearMap.mulLeft_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hstab t hk y hy
    · intro hw; exact ⟨_, hstab t⁻¹ hinv w hw, by simp⟩
  · intro hs
    have hsm := stab_char hs
    refine Subgroup.subset_closure ⟨unit_of_form (rho_form hG hF htt), fun i j => ?_⟩
    have hu : φ.symm (Pi.single j 1) ∈ L := (hLat _).mpr fun r => by
      rw [LinearEquiv.apply_symm_apply]
      by_cases h : r = j
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    have hm : (t : QuadraticBaseChange₂ a b A) * φ.symm (Pi.single j 1) ∈ L := by
      rw [← hsm]
      exact ⟨_, hu, rfl⟩
    have e : (rho hG hF.mulW t).val i j = φ ((t : QuadraticBaseChange₂ a b A) * φ.symm (Pi.single j 1)) i := by
      rw [rho_val, ← rB_mulVec hG hF.mulW]; simp
    rw [e]
    exact (hLat _).mp hm i

end TorusStabiliserMap
open TorusStabiliserMap

theorem cWt : CWt := by
  intro K _ _ q ϖ F a b ω A _ _ X l N P hc X' hX h φ L hF hLat
  rw [hermitianCentraliserIndex, ← map_T0 hc hF, ← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right, inf_eq hc hF hLat,
    Subgroup.inf_relIndex_right]

end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices IntegralMatrixLattice UnitaryTraceFormula.IntegralClosureIndex DotProductLattice OrthonormalBasisLattice
namespace HermitianFunctionalForm
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {F : Subfield K} {a b : F} {ω : K}
  {A : Type} [CommRing A] [Algebra F A] {X : A} {l : A →ₗ[F] F} {N : ℕ} {P : F[X]}

def TwistedHermitianForm (ω : K) (l : A →ₗ[F] F) (h : A) (u v : QuadraticBaseChange₂ a b A) : K := lamK ω l ((⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * star u * v)

theorem extendedForm_add (z w : QuadraticBaseChange₂ a b A) : lamK ω l (z + w) = lamK ω l z + lamK ω l w := by
  simp only [lamK, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
  push_cast
  ring

theorem extendedForm_smul (c : F) (z : QuadraticBaseChange₂ a b A) : lamK ω l (c • z) = (c : K) * lamK ω l z := by
  simp only [lamK, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, map_smul, smul_eq_mul]
  push_cast
  ring

theorem l_alg (l : A →ₗ[F] F) (c : F) (y : A) : l (algebraMap F A c * y) = c * l y := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem extendedForm_omega_mul (hG : Gen K F a b ω) (z : QuadraticBaseChange₂ a b A) : lamK ω l ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * z) = ω * lamK ω l z := by
  have h2 := hG.2.2.1
  simp only [lamK, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, mul_zero, zero_add, one_mul, mul_one, map_add,
    l_alg]
  push_cast
  linear_combination -((l z.im : F) : K) * h2

theorem extendedForm_star (hF : ∀ x : F, star (x : K) = x) (hG : Gen K F a b ω) (z : QuadraticBaseChange₂ a b A) :
    lamK ω l (star z) = star (lamK ω l z) := by
  have h2 := hG.2.2.2.1
  simp only [lamK, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, map_add, map_neg, l_alg, star_add, star_mul', hF, h2]
  push_cast
  ring

theorem star_mk (x : A) : star (⟨x, 0⟩ : QuadraticBaseChange₂ a b A) = ⟨x, 0⟩ := by
  ext <;> simp

theorem Hb_add_right (h : A) (u v w : QuadraticBaseChange₂ a b A) : TwistedHermitianForm ω l h u (v + w) = TwistedHermitianForm ω l h u v + TwistedHermitianForm ω l h u w := by
  simp only [TwistedHermitianForm, mul_add, extendedForm_add]

theorem Hb_smul_right (h : A) (c : F) (u v : QuadraticBaseChange₂ a b A) : TwistedHermitianForm ω l h u (c • v) = (c : K) * TwistedHermitianForm ω l h u v := by
  simp only [TwistedHermitianForm, mul_smul_comm, extendedForm_smul]

theorem Hb_omega_mul_right (hG : Gen K F a b ω) (h : A) (u v : QuadraticBaseChange₂ a b A) : TwistedHermitianForm ω l h u ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * v) = ω * TwistedHermitianForm ω l h u v := by
  simp only [TwistedHermitianForm]
  rw [← extendedForm_omega_mul hG, mul_left_comm]

theorem star_Hb (hF : ∀ x : F, star (x : K) = x) (hG : Gen K F a b ω) (h : A) (u v : QuadraticBaseChange₂ a b A) :
    star (TwistedHermitianForm ω l h u v) = TwistedHermitianForm ω l h v u := by
  simp only [TwistedHermitianForm]
  rw [← extendedForm_star hF hG, star_mul', star_mul', star_star, star_mk]
  congr 1
  ring

theorem Hb_mk_mul_right_eq_left (h x : A) (u v : QuadraticBaseChange₂ a b A) : TwistedHermitianForm ω l h u ((⟨x, 0⟩ : QuadraticBaseChange₂ a b A) * v) = TwistedHermitianForm ω l h ((⟨x, 0⟩ : QuadraticBaseChange₂ a b A) * u) v := by
  simp only [TwistedHermitianForm, star_mul', star_mk]
  congr 1
  ring

theorem Hb_zero_right (h : A) (u : QuadraticBaseChange₂ a b A) : TwistedHermitianForm ω l h u 0 = 0 := by
  simpa using Hb_smul_right (ω := ω) (l := l) h (0 : F) u 0

theorem dual_of_selfDual_lattice (hc : Ctx q ϖ F a b ω X l N P) {h : Aˣ} {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)}
    (hL : L ∈ SelfDualStableLattices (a := a) (b := b) l X (h : A)) (y : QuadraticBaseChange₂ a b A) : y ∈ L ↔ ∀ x ∈ L, ‖TwistedHermitianForm ω l (h : A) x y‖ ≤ 1 := by
  obtain ⟨hϖ, hLF, -⟩ := hc.fix.2
  have := hLF.ultra
  have hS : ∀ y ∈ L, (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ L := fun y hy => (hL.2.1 y hy).2
  have e1 : y ∈ L ↔ y ∈ perp (bU l (h : A)) L := by rw [hL.2.2]
  rw [e1, LatticeVolumeRatio.mem_perp (LatticeVolumeRatio.good_unitaryPairing hLF hc.gen.1 hc.nd h), ← forall_integral_form_iff_norm_le_one hLF hc.gen.1 hS]
  exact forall₂_congr fun x _ => (norm_extendedForm_le_one_iff hc.uq hLF hc.fix hc.gen _).symm

theorem indep (hG : Gen K F a b ω) {u v : F} (e : (u : K) + v * ω = 0) : u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · subst hv
    refine ⟨?_, rfl⟩
    simpa using e
  exfalso
  have hv' : (v : K) ≠ 0 := by simpa using hv
  have hx : (((-u / v : F)) : K) = ω := by
    push_cast
    field_simp
    linear_combination -e
  have h1 := hG.1.2.2 (-u / v) (by
    show ‖((-u / v : F) : K)‖ ≤ 1
    rw [hx]
    exact hG.2.1)
  have h2 : (-u / v : F) ^ 2 - b * (-u / v) - a = 0 := by
    apply Subtype.ext
    push_cast at hx ⊢
    rw [hx]
    linear_combination hG.2.2.1
  rw [h2, norm_zero] at h1
  exact zero_ne_one h1

theorem nondeg (hc : Ctx q ϖ F a b ω X l N P) (h : Aˣ) {y : QuadraticBaseChange₂ a b A} (hy : ∀ u, TwistedHermitianForm ω l (h : A) u y = 0) : y = 0 := by
  have key : ∀ x : A, l (x * y.re) = 0 ∧ l (x * y.im) = 0 := by
    intro x
    have e := hy ⟨x * ((h⁻¹ : Aˣ) : A), 0⟩
    have e0 : (⟨(h : A), 0⟩ : QuadraticBaseChange₂ a b A) * ⟨x * ((h⁻¹ : Aˣ) : A), 0⟩ = ⟨x, 0⟩ := by
      rw [← mk_mul, mul_left_comm, Units.mul_inv, mul_one]
    rw [TwistedHermitianForm, star_mk, e0] at e
    have e1 : (⟨x, 0⟩ * y : QuadraticBaseChange₂ a b A).re = x * y.re := by simp
    have e2 : (⟨x, 0⟩ * y : QuadraticBaseChange₂ a b A).im = x * y.im := by simp
    rw [lamK, e1, e2] at e
    have := indep hc.gen e
    exact ⟨this.1, this.2⟩
  have z1 : y.re = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := hc.nd _ hne
    exact hx (key x).1
  have z2 : y.im = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := hc.nd _ hne
    exact hx (key x).2
  ext
  · exact z1
  · exact z2

theorem no_line (hc : Ctx q ϖ F a b ω X l N P) {h : Aˣ} {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)}
    (hL : L ∈ SelfDualStableLattices (a := a) (b := b) l X (h : A)) {y : QuadraticBaseChange₂ a b A} (hy : ∀ c : F, c • y ∈ L) : y = 0 := by
  obtain ⟨hϖ, hLF, -⟩ := hc.fix.2
  have hfix : ∀ x : F, star (x : K) = x := fun x => (hc.fix.1 _).1 x.2
  have hyL : ∀ x ∈ L, TwistedHermitianForm ω l (h : A) x y = 0 := by
    intro x hx
    by_contra hz
    have hz' : 0 < ‖TwistedHermitianForm ω l (h : A) x y‖ := norm_pos_iff.2 hz
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hz' hc.uq.lt
    have h1 := (dual_of_selfDual_lattice hc hL _).1 (hy (((⟨ϖ, hϖ⟩ : F) ^ k)⁻¹)) x hx
    rw [Hb_smul_right, norm_mul] at h1
    have h2 : ‖((((⟨ϖ, hϖ⟩ : F) ^ k)⁻¹ : F) : K)‖ = (‖ϖ‖ ^ k)⁻¹ := by simp
    rw [h2] at h1
    have p : 0 < ‖ϖ‖ ^ k := pow_pos (norm_pos_iff.2 hc.uq.ne) k
    rw [inv_mul_le_iff₀ p, mul_one] at h1
    linarith
  refine nondeg hc h fun u => ?_
  have hu : u ∈ Submodule.span F (L : Set (QuadraticBaseChange₂ a b A)) := by rw [hL.1.2]; trivial
  suffices TwistedHermitianForm ω l (h : A) y u = 0 by
    rw [← star_Hb hfix hc.gen, this, star_zero]
  induction hu using Submodule.span_induction with
  | mem x hx => rw [← star_Hb hfix hc.gen, hyL x hx, star_zero]
  | zero => exact Hb_zero_right _ _
  | add x x' _ _ h1 h2 => rw [Hb_add_right, h1, h2, add_zero]
  | smul c x _ h1 => rw [Hb_smul_right, h1, mul_zero]

theorem ex_bas (hc : Ctx q ϖ F a b ω X l N P) : ∃ β : Module.Basis (Fin N) F A, ∀ k, β k = X ^ (k : ℕ) := by
  haveI := hc.fin
  have hspan : ⊤ ≤ Submodule.span F (Set.range fun k : Fin N => X ^ (k : ℕ)) := by
    intro y _
    have hy : y ∈ Algebra.adjoin F {X} := by rw [hc.adj]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨p, rfl⟩ := hy
    have e : aeval X p = aeval X (p %ₘ P) := by
      conv_lhs => rw [← modByMonic_add_div p P]
      simp [hc.root]
    show aeval X p ∈ _
    rw [e, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    refine Submodule.sum_mem _ fun i hi => ?_
    have h1 : (i : WithBot ℕ) ≤ (p %ₘ P).degree := le_degree_of_mem_supp _ hi
    have h2 := degree_modByMonic_lt p hc.mon
    rw [degree_eq_natDegree hc.mon.ne_zero, hc.deg] at h2
    have hi' : i < N := by exact_mod_cast lt_of_le_of_lt h1 h2
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi'⟩, rfl⟩)
  refine ⟨basisOfTopLeSpanOfCardEqFinrank _ hspan (by simp [hc.rank]), fun k => ?_⟩
  simp

def psiL (ω : K) (β : Module.Basis (Fin N) F A) : QuadraticBaseChange₂ a b A →ₗ[F] (Fin N → K) where
  toFun u i := (β.repr u.re i : K) + (β.repr u.im i : K) * ω
  map_add' u v := by
    ext i
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add, Finsupp.add_apply, Pi.add_apply]
    push_cast
    ring
  map_smul' c u := by
    ext i
    simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, map_smul, Finsupp.smul_apply, Pi.smul_apply,
      RingHom.id_apply, Subfield.smul_def, smul_eq_mul]
    push_cast
    ring

theorem basisCoordMap_apply (β : Module.Basis (Fin N) F A) (u : QuadraticBaseChange₂ a b A) (i : Fin N) :
    psiL ω β u i = (β.repr u.re i : K) + (β.repr u.im i : K) * ω := rfl

theorem basisCoordMap_injective (hG : Gen K F a b ω) (β : Module.Basis (Fin N) F A) : Function.Injective (psiL (a := a) (b := b) ω β) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h := fun i => indep hG (by simpa [basisCoordMap_apply] using congrFun hu i)
  have h1 : β.repr u.re = 0 := Finsupp.ext fun i => (h i).1
  have h2 : β.repr u.im = 0 := Finsupp.ext fun i => (h i).2
  ext
  · simpa using h1
  · simpa using h2

theorem basisCoordMap_surjective (hG : Gen K F a b ω) (β : Module.Basis (Fin N) F A) : Function.Surjective (psiL (a := a) (b := b) ω β) := by
  intro c
  choose fu fv hf using hG.2.2.2.2
  have hr : ∀ (f : Fin N → F) i, β.repr (β.equivFun.symm f) i = f i := fun f i => by
    rw [← β.equivFun_apply, LinearEquiv.apply_symm_apply]
  refine ⟨⟨β.equivFun.symm fun i => fu (c i), β.equivFun.symm fun i => fv (c i)⟩, ?_⟩
  ext i
  rw [basisCoordMap_apply]
  simp only [hr]
  exact (hf _).symm

def psi (hG : Gen K F a b ω) (β : Module.Basis (Fin N) F A) : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K) :=
  LinearEquiv.ofBijective (psiL ω β) ⟨basisCoordMap_injective hG β, basisCoordMap_surjective hG β⟩

theorem psi_apply (hG : Gen K F a b ω) (β : Module.Basis (Fin N) F A) (u : QuadraticBaseChange₂ a b A) : psi hG β u = psiL ω β u := rfl

theorem basisCoordEquiv_omega_mul (hG : Gen K F a b ω) (β : Module.Basis (Fin N) F A) (u : QuadraticBaseChange₂ a b A) :
    psi hG β ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ω • psi hG β u := by
  have h2 := hG.2.2.1
  ext i
  simp only [psi_apply, basisCoordMap_apply, Pi.smul_apply, smul_eq_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul,
    zero_add, one_mul, mul_one, ← Algebra.smul_def, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  linear_combination -((β.repr u.im i : F) : K) * h2

theorem psi_k (hG : Gen K F a b ω) (β : Module.Basis (Fin N) F A) (k : Fin N) :
    psi hG β (⟨β k, 0⟩ : QuadraticBaseChange₂ a b A) = Pi.single k 1 := by
  ext i
  rw [psi_apply, basisCoordMap_apply]
  by_cases h : i = k
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h, Finsupp.single_apply, Ne.symm h]

end HermitianFunctionalForm
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices IntegralMatrixLattice UnitaryTraceFormula.IntegralClosureIndex DotProductLattice OrthonormalBasisLattice HermitianFunctionalForm
namespace HermitianFrameExistence
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {F : Subfield K} {a b : F} {ω : K}
  {A : Type} [CommRing A] [Algebra F A] {X : A} {l : A →ₗ[F] F} {N : ℕ} {P : F[X]}

theorem basisCoordEquiv_symm_omega_smul (hG : Gen K F a b ω) (β : Module.Basis (Fin N) F A) (y : Fin N → K) :
    (psi hG β).symm (ω • y) = (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * (psi hG β).symm y := by
  rw [LinearEquiv.symm_apply_eq, basisCoordEquiv_omega_mul, LinearEquiv.apply_symm_apply]

def CoordinateLattice₂ (ψ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : AddSubgroup (Fin N → K) where
  carrier := {x | ψ.symm x ∈ L}
  add_mem' := by
    intro x y hx hy
    simpa using L.add_mem hx hy
  zero_mem' := by simp
  neg_mem' := by
    intro x hx
    simpa using hx

theorem mem_Mp {ψ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)} {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} {x : Fin N → K} :
    x ∈ CoordinateLattice₂ ψ L ↔ ψ.symm x ∈ L := Iff.rfl

theorem hy (hc : Ctx q ϖ F a b ω X l N P) {h : Aˣ} {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)}
    (hL : L ∈ SelfDualStableLattices (a := a) (b := b) l X (h : A)) (β : Module.Basis (Fin N) F A) :
    Hy (fun x y : Fin N → K => TwistedHermitianForm ω l (h : A) ((psi hc.gen β).symm x) ((psi hc.gen β).symm y)) (CoordinateLattice₂ (psi hc.gen β) L) := by
  obtain ⟨hϖ, hLF, -⟩ := hc.fix.2
  have := hLF.ultra
  have hfix : ∀ x : F, star (x : K) = x := fun x => (hc.fix.1 _).1 x.2
  have hG := hc.gen
  have hs : ∀ (c : F) (y : Fin N → K), (c : K) • y = c • y := fun c y => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    simp only [map_add, Hb_add_right]
  · intro c x y
    obtain ⟨u, v, rfl⟩ := hG.2.2.2.2 c
    simp only [add_smul, mul_smul, hs, map_add, map_smul, basisCoordEquiv_symm_omega_smul, Hb_add_right, Hb_smul_right, Hb_omega_mul_right hG]
    ring
  · intro x y
    exact star_Hb hfix hG _ _ _
  · intro c hc' x hx
    obtain ⟨u, v, rfl⟩ := hG.2.2.2.2 c
    obtain ⟨hu, hv⟩ := nk hc.uq hLF hc.fix hG u v hc'
    rw [mem_Mp] at hx ⊢
    simp only [add_smul, mul_smul, hs, map_add, map_smul, basisCoordEquiv_symm_omega_smul]
    have hu' : u ∈ oF F := (mem_integers_iff_norm_le_one₁₈ hLF).2 hu
    have hv' : v ∈ oF F := (mem_integers_iff_norm_le_one₁₈ hLF).2 hv
    exact L.add_mem (Submodule.smul_of_tower_mem _ (⟨u, hu'⟩ : oF F) hx)
      (Submodule.smul_of_tower_mem _ (⟨v, hv'⟩ : oF F) (hL.2.1 _ hx).2)
  · intro y
    rw [mem_Mp, dual_of_selfDual_lattice hc hL]
    constructor
    · intro h1 x hx
      exact h1 _ hx
    · intro h1 x hx
      have := h1 (psi hc.gen β x) (by simpa [mem_Mp] using hx)
      simpa using this
  · intro x hx
    by_contra hn
    push Not at hn
    have h1 : (psi hc.gen β).symm x = 0 := by
      refine no_line hc hL fun c => ?_
      have := hn (c : K)
      rw [mem_Mp, hs, map_smul] at this
      exact this
    exact hx (by simpa using h1)

theorem ex_frame (hc : Ctx q ϖ F a b ω X l N P) {h : Aˣ} {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)}
    (hL : L ∈ SelfDualStableLattices (a := a) (b := b) l X (h : A)) :
    ∃ (g : (Fin N → K) ≃ₗ[K] (Fin N → K)) (Φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)),
      (∀ k : Fin N, Φ (⟨X ^ (k : ℕ), 0⟩ : QuadraticBaseChange₂ a b A) = g (Pi.single k 1)) ∧ (∀ u, Φ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ω • Φ u) ∧
      (∀ u v, star (Φ u) ⬝ᵥ Φ v = TwistedHermitianForm ω l (h : A) u v) ∧ IsLat Φ L := by
  obtain ⟨β, hβ⟩ := ex_bas hc
  have h0 := orthonormalBasisTheorem_holds K q ϖ F a b ω hc.uq hc.fix hc.gen (Fin N → K) _ _ (hy hc hL β)
  rw [Module.finrank_fin_fun] at h0
  obtain ⟨g, g1, g2⟩ := h0
  refine ⟨g, (psi hc.gen β).trans (g.restrictScalars F), fun k => ?_, fun u => ?_, fun u v => ?_, fun u => ?_⟩
  · simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    rw [← hβ k, psi_k]
  · simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    rw [basisCoordEquiv_omega_mul, map_smul]
  · simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    rw [g1]
    simp
  · simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    rw [← g2, mem_Mp, LinearEquiv.symm_apply_apply]

end HermitianFrameExistence
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices IntegralMatrixLattice HermitianFormUniqueness NormOneScaling UnitaryTraceFormula.IntegralClosureIndex DotProductLattice OrthonormalBasisLattice HermitianFunctionalForm
namespace FrameCharpoly
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {F : Subfield K} {a b : F} {ω : K}
  {A : Type} [CommRing A] [Algebra F A] {X : A} {l : A →ₗ[F] F} {N : ℕ} {P : F[X]}
  {Φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)} {Y : Matrix (Fin N) (Fin N) K}

def CoordinateMultiplication (hG : Gen K F a b ω) (X : A) (Φ : QuadraticBaseChange₂ a b A ≃ₗ[F] (Fin N → K)) (w : ∀ u, Φ ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * u) = ω • Φ u) :
    (Fin N → K) →ₗ[K] (Fin N → K) where
  toFun y := Φ ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * Φ.symm y)
  map_add' x y := by simp only [map_add, mul_add]
  map_smul' z x := by
    obtain ⟨u, v, rfl⟩ := hG.2.2.2.2 z
    have hw : Φ.symm (ω • x) = (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * Φ.symm x := by
      rw [LinearEquiv.symm_apply_eq, w, LinearEquiv.apply_symm_apply]
    have hs : ∀ (c : F) (y : Fin N → K), (c : K) • y = c • y := fun c y => rfl
    have hm : ∀ y : QuadraticBaseChange₂ a b A, Φ ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * ((⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y)) = ω • Φ ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * y) := fun y => by
      rw [mul_left_comm, w]
    simp only [RingHom.id_apply, add_smul, mul_smul, hs, map_add, map_smul, hw, mul_add, mul_smul_comm, hm]

theorem ds (i : Fin N) (w : Fin N → K) : star (Pi.single i (1 : K) : Fin N → K) ⬝ᵥ w = w i := by
  have e : star (Pi.single i (1 : K) : Fin N → K) = Pi.single i 1 := by
    ext r
    by_cases h : r = i
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  rw [e]
  simp

theorem herm (hX : ∀ u, Φ ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * u) = Y *ᵥ Φ u) {h : A}
    (hf : ∀ u v, star (Φ u) ⬝ᵥ Φ v = TwistedHermitianForm ω l h u v) : Yᴴ = Y := by
  have key : ∀ x y : Fin N → K, star x ⬝ᵥ (Y *ᵥ y) = star (Y *ᵥ x) ⬝ᵥ y := by
    intro x y
    have e1 := hf (Φ.symm x) ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * Φ.symm y)
    have e2 := hf ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * Φ.symm x) (Φ.symm y)
    rw [Hb_mk_mul_right_eq_left, ← e2, hX, hX] at e1
    simpa using e1
  ext i j
  have e := key (Pi.single i 1) (Pi.single j 1)
  rw [ds] at e
  simpa [Matrix.conjTranspose_apply, dotProduct_single, Matrix.mulVec_single_one] using e.symm

theorem integ (hU : IsUnramifiedQuadratic₂ K q ϖ) {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hX : ∀ u, Φ ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * u) = Y *ᵥ Φ u)
    (hL : IsLat Φ L) (hS : ∀ y ∈ L, (⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * y ∈ L) (i j : Fin N) : ‖Y i j‖ ≤ 1 := by
  have h1 : Φ.symm (Pi.single j 1) ∈ L := (hL _).2 fun r => by
    rw [LinearEquiv.apply_symm_apply]
    by_cases h : r = j
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  have h2 := (hL _).1 (hS _ h1) i
  rw [hX, LinearEquiv.apply_symm_apply] at h2
  simpa using h2

theorem pow_mulVec_coordinates (hX : ∀ u, Φ ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * u) = Y *ᵥ Φ u) (n : ℕ) (u : QuadraticBaseChange₂ a b A) :
    (Y ^ n) *ᵥ Φ u = Φ ((⟨X ^ n, 0⟩ : QuadraticBaseChange₂ a b A) * u) := by
  induction n generalizing u with
  | zero =>
    have e : (⟨X ^ 0, 0⟩ : QuadraticBaseChange₂ a b A) = 1 := by rw [pow_zero]; rfl
    rw [e, pow_zero, Matrix.one_mulVec, one_mul]
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ← hX, ih, ← mul_assoc, ← mk_mul, ← pow_succ]

theorem poly (hX : ∀ u, Φ ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * u) = Y *ᵥ Φ u) (r : F[X]) (u : QuadraticBaseChange₂ a b A) :
    aeval Y (r.map F.subtype) *ᵥ Φ u = Φ ((⟨aeval X r, 0⟩ : QuadraticBaseChange₂ a b A) * u) := by
  induction r using Polynomial.induction_on' generalizing u with
  | add p r h1 h2 =>
    have e : ∀ x y : A, (⟨x + y, 0⟩ : QuadraticBaseChange₂ a b A) = ⟨x, 0⟩ + ⟨y, 0⟩ := fun x y => by ext <;> simp
    rw [Polynomial.map_add, map_add, map_add, Matrix.add_mulVec, h1, h2, ← map_add, e, add_mul]
  | monomial n c =>
    have e1 : aeval Y ((monomial n c).map F.subtype) = (c : K) • Y ^ n := by
      simp [Polynomial.map_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have e2 : aeval X (monomial n c) = algebraMap F A c * X ^ n := by
      simp [aeval_monomial]
    rw [e1, e2, Matrix.smul_mulVec, pow_mulVec_coordinates hX, mk_mul, mul_assoc, mk_smul, map_smul]
    rfl

theorem map_smul_sum_aux (g : (Fin N → K) ≃ₗ[K] (Fin N → K)) (c : Fin N → K) :
    g c = ∑ i, c i • g (Pi.single i 1) := by
  simp only [← map_smul, ← map_sum]
  congr 1
  ext r
  simp [Finset.sum_apply, Pi.single_apply]

theorem cp (hc : Ctx q ϖ F a b ω X l N P) (g : (Fin N → K) ≃ₗ[K] (Fin N → K))
    (hk : ∀ k : Fin N, Φ (⟨X ^ (k : ℕ), 0⟩ : QuadraticBaseChange₂ a b A) = g (Pi.single k 1))
    (hX : ∀ u, Φ ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * u) = Y *ᵥ Φ u) : Y.charpoly = P.map F.subtype := by
  have hQm : (P.map F.subtype).Monic := hc.mon.map _
  have hQd : (P.map F.subtype).natDegree = N := by rw [natDegree_map, hc.deg]
  have hQ : aeval Y (P.map F.subtype) = 0 := by
    refine mat_ext fun v => ?_
    have e := poly hX P (Φ.symm v)
    rw [LinearEquiv.apply_symm_apply, hc.root] at e
    rw [e]
    have e0 : (⟨0, 0⟩ : QuadraticBaseChange₂ a b A) = 0 := rfl
    simp [e0]
  have hCm := Matrix.charpoly_monic Y
  have hCd : Y.charpoly.natDegree = N := by simp [Matrix.charpoly_natDegree_eq_dim Y]
  have hd : aeval Y (Y.charpoly - P.map F.subtype) = 0 := by
    rw [map_sub, hQ, Matrix.aeval_self_charpoly, sub_zero]
  rw [← sub_eq_zero]
  by_contra hd0
  have hlt : (Y.charpoly - P.map F.subtype).natDegree < N := by
    rw [natDegree_lt_iff_degree_lt hd0]
    have h1 := degree_sub_lt_left (p := Y.charpoly) (q := P.map F.subtype)
      (by rw [degree_eq_natDegree hCm.ne_zero, degree_eq_natDegree hQm.ne_zero, hCd, hQd]) hCm.ne_zero
      (by rw [hCm.leadingCoeff, hQm.leadingCoeff])
    rwa [degree_eq_natDegree hCm.ne_zero, hCd] at h1
  have hv : ∀ i : Fin N, (Y ^ (i : ℕ)) *ᵥ Φ 1 = g (Pi.single i 1) := fun i => by
    rw [pow_mulVec_coordinates hX, mul_one, hk]
  have e1 : aeval Y (Y.charpoly - P.map F.subtype) *ᵥ Φ 1 = g fun i => (Y.charpoly - P.map F.subtype).coeff i := by
    rw [aeval_eq_sum_range' hlt, Finset.sum_range, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec, hv]
    rw [← map_smul_sum_aux]
  rw [hd, Matrix.zero_mulVec] at e1
  have e2 := g.map_eq_zero_iff.1 e1.symm
  refine hd0 (Polynomial.ext fun k => ?_)
  rw [coeff_zero]
  by_cases hkN : k < N
  · exact congrFun e2 ⟨k, hkN⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end FrameCharpoly
end UnitaryTraceFormula.HermitianWeightedCorrespondence
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.HermitianWeightedCorrespondence
open UnitaryTraceFormula.Fl UnitaryTraceFormula.HermitianClassLattices HermitianFunctionalForm HermitianFrameExistence FrameCharpoly

theorem cBack : SelfDualLatticeHasFrame := by
  intro K _ _ q ϖ F a b ω A _ _ X l N P hc h L hL
  obtain ⟨g, Φ, hk, hw, hf, hl⟩ := ex_frame hc hL
  have hX : ∀ u, Φ ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * u) = LinearMap.toMatrix' (CoordinateMultiplication hc.gen X Φ hw) *ᵥ Φ u := fun u => by
    rw [LinearMap.toMatrix'_mulVec]
    show _ = Φ ((⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * Φ.symm (Φ u))
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨LinearMap.toMatrix' (CoordinateMultiplication hc.gen X Φ hw), ⟨herm hX hf, integ hc.uq hX hl fun y hy => (hL.2.1 y hy).1⟩,
    cp hc g hk hX, Φ, ⟨hX, hw, hf⟩, hl⟩

end UnitaryTraceFormula.HermitianWeightedCorrespondence

end
end
