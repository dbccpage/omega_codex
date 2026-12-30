import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Levels
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (PicardTorsionBasis)

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n : Type} [Fintype n] [DecidableEq n]

theorem algebraMap_comp_aeval_mulVec (A : Matrix n n K) (g : K[X]) (y : n → K) :
    algebraMap K L ∘ (aeval A g *ᵥ y) =
      aeval (A.map (algebraMap K L)) (g.map (algebraMap K L)) *ᵥ (algebraMap K L ∘ y) := by
  have h1 : aeval (A.map (algebraMap K L)) (g.map (algebraMap K L)) = (aeval A g).map (algebraMap K L) := by
    rw [aeval_map_algebraMap]
    have := Polynomial.aeval_algHom_apply ((Algebra.ofId K L).mapMatrix (m := n)) A g
    exact this
  rw [h1]; ext i; simp [RingHom.map_mulVec]

theorem aeval_minpoly_mulVec_eq_zero_of_sq (A : Matrix n n K) (θ : L) (hθ : IsIntegral K θ)
    (hS : ∀ v : n → L, (A.map (algebraMap K L) - θ • 1) ^ 2 *ᵥ v = 0 → A.map (algebraMap K L) *ᵥ v = θ • v)
    (y : n → K) (hy : aeval A (minpoly K θ) *ᵥ (aeval A (minpoly K θ) *ᵥ y) = 0) :
    aeval A (minpoly K θ) *ᵥ y = 0 := by
  set p := minpoly K θ with hp
  set AL := A.map (algebraMap K L) with hAL
  set z := aeval A p *ᵥ y with hz
  have hpz : aeval A p *ᵥ z = 0 := hy
  by_contra hz0
  have hirr : Irreducible p := minpoly.irreducible hθ
  have hmon : p.Monic := minpoly.monic hθ
  set d := p.natDegree with hd
  have hd0 : 0 < d := minpoly.natDegree_pos hθ
  have hli : LinearIndependent K (fun i : Fin d => (A ^ (i : ℕ)) *ᵥ z) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne; push Not at hne
    obtain ⟨i0, hi0⟩ := hne
    set q : K[X] := ∑ i : Fin d, C (c i) * X ^ (i : ℕ) with hq
    have hqc : q.coeff i0 = c i0 := by
      rw [hq, finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single i0]
      · simp
      · intro b _ hb; have : (i0 : ℕ) ≠ b := fun h => hb (Fin.ext h).symm; simp [this]
      · simp
    have hq0 : q ≠ 0 := fun h => hi0 (by rw [← hqc, h, coeff_zero])
    have hqdeg : q.natDegree < d := by
      rw [natDegree_lt_iff_degree_lt hq0]; exact degree_sum_fin_lt _
    have hqz : aeval A q *ᵥ z = 0 := by
      rw [← hc, hq, map_sum]
      rw [show (∑ i : Fin d, aeval A (C (c i) * X ^ (i : ℕ))) *ᵥ z =
          ∑ i : Fin d, aeval A (C (c i) * X ^ (i : ℕ)) *ᵥ z from
        map_sum (Matrix.mulVec.addMonoidHomLeft z) _ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.smul_mulVec]
    have hcop : IsCoprime p q := by
      rw [Irreducible.coprime_iff_not_dvd hirr]
      intro hdv
      have := natDegree_le_of_dvd hdv hq0
      omega
    obtain ⟨u, v, huv⟩ := hcop
    apply hz0
    have e1 : aeval A (u * p + v * q) *ᵥ z = z := by rw [huv]; simp
    rw [← e1, map_add, map_mul, map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hpz, hqz]
    simp
  have hli' : LinearIndependent L (fun i : Fin d => algebraMap K L ∘ ((A ^ (i : ℕ)) *ᵥ z)) :=
    (linearIndependent_algebraMap_comp_iff (R := K) (S := L)).2 hli
  set h : L[X] := (p.map (algebraMap K L)) /ₘ (X - C θ) with hh
  have hroot : (p.map (algebraMap K L)).IsRoot θ := by
    rw [IsRoot, eval_map_algebraMap]; exact minpoly.aeval K θ
  have hfac : (X - C θ) * h = p.map (algebraMap K L) := mul_divByMonic_eq_iff_isRoot.2 hroot
  have hpm : (p.map (algebraMap K L)).Monic := hmon.map _
  have hh0 : h ≠ 0 := by intro h0; rw [h0, mul_zero] at hfac; exact hpm.ne_zero hfac.symm
  have hdeg : h.natDegree = d - 1 := by
    have := congrArg natDegree hfac
    rw [natDegree_mul (X_sub_C_ne_zero θ) hh0, natDegree_X_sub_C, natDegree_map] at this
    omega
  have hlc : h.leadingCoeff = 1 := by
    have := congrArg leadingCoeff hfac
    rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, hpm.leadingCoeff] at this
    exact this
  have hXs : aeval AL (X - C θ) = AL - θ • 1 := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have hmv := algebraMap_comp_aeval_mulVec (L := L) A (p ^ 2) y
  have h2 : (AL - θ • 1) ^ 2 *ᵥ (aeval AL (h ^ 2) *ᵥ (algebraMap K L ∘ y)) = 0 := by
    rw [← hXs, ← map_pow, Matrix.mulVec_mulVec, ← map_mul, ← mul_pow, hfac, ← Polynomial.map_pow, ← hmv,
      map_pow, sq, ← Matrix.mulVec_mulVec, hpz]
    ext i; simp
  have h3 := hS _ h2
  have h4 : aeval AL ((X - C θ) * h ^ 2) *ᵥ (algebraMap K L ∘ y) = 0 := by
    rw [map_mul, ← Matrix.mulVec_mulVec, hXs, Matrix.sub_mulVec, h3, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_self]
  have h5 : aeval AL h *ᵥ (algebraMap K L ∘ z) = 0 := by
    have e : algebraMap K L ∘ z = aeval AL (p.map (algebraMap K L)) *ᵥ (algebraMap K L ∘ y) :=
      algebraMap_comp_aeval_mulVec A p y
    rw [e, Matrix.mulVec_mulVec, ← map_mul, ← hfac,
      show h * ((X - C θ) * h) = (X - C θ) * h ^ 2 by ring]
    exact h4
  have h6 : ∑ i : Fin d, h.coeff i • (algebraMap K L ∘ ((A ^ (i : ℕ)) *ᵥ z)) = 0 := by
    rw [← h5, aeval_eq_sum_range, hdeg, Nat.sub_add_cancel hd0, ← Fin.sum_univ_eq_sum_range]
    rw [show (∑ i : Fin d, h.coeff i • AL ^ (i : ℕ)) *ᵥ (algebraMap K L ∘ z) =
        ∑ i : Fin d, (h.coeff i • AL ^ (i : ℕ)) *ᵥ (algebraMap K L ∘ z) from
      map_sum (Matrix.mulVec.addMonoidHomLeft _) _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec]
    congr 1
    have := algebraMap_comp_aeval_mulVec (L := L) A (X ^ (i : ℕ)) z
    simpa [AL] using this
  have hc := (Fintype.linearIndependent_iff.1 hli') (fun i => h.coeff i) h6 ⟨d - 1, by omega⟩
  have hz : h.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, hdeg]; exact hc
  rw [hlc] at hz; exact one_ne_zero hz

theorem disjoint_ker_range_aeval_minpoly (A : Matrix n n K) (θ : L) (hθ : IsIntegral K θ)
    (hS : ∀ v : n → L, (A.map (algebraMap K L) - θ • 1) ^ 2 *ᵥ v = 0 → A.map (algebraMap K L) *ᵥ v = θ • v) :
    Disjoint (LinearMap.ker (aeval (Matrix.toLin' A) (minpoly K θ)))
      (LinearMap.range (aeval (Matrix.toLin' A) (minpoly K θ))) := by
  have key : ∀ g : K[X], aeval (Matrix.toLin' A) g = Matrix.toLin' (aeval A g) := fun g =>
    (Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := K) (n := n)).toAlgHom A g)
  rw [Submodule.disjoint_def]
  rintro x hx ⟨y, rfl⟩
  rw [LinearMap.mem_ker] at hx
  rw [key, Matrix.toLin'_apply] at hx ⊢
  exact aeval_minpoly_mulVec_eq_zero_of_sq A θ hθ hS y hx
end

theorem disjoint_Vp_range_aeval_minpoly {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F)
    (a : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) {d : ℕ} (B : Fin d → ArtinSchreierPicard.PicardTorsionPairMatrix T) (hθ : IsIntegral ℚ_[l] θ)
    (hS : ArtinSchreierPicard.ColumnsSpanEigenspace T a θ B) : Disjoint (Vp T a θ) (LinearMap.range (aeval (mq T a) (minpoly ℚ_[l] θ))) :=
  disjoint_ker_range_aeval_minpoly _ θ hθ (fun v hv => hS.2.1 v hv)
end PadicSections.G.LocalCurveModels
