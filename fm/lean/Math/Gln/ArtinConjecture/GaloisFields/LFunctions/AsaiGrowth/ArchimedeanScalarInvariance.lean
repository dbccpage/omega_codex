import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.CentralExponent
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.InfinitesimalCentralCharacter
set_option autoImplicit false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_as

theorem dia_eq_scalar₂ {A : Type} [CommRing A] (n : ℕ) (t : Aˣ) : (RamanujanSelberg.blockScalarDiagonal n t : GL (Fin n) A) = Matrix.GeneralLinearGroup.scalar (Fin n) t := by
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.GeneralLinearGroup.scalar, Matrix.diagonal, Matrix.scalar_apply]

theorem list_prod_mulSingle {ι : Type} [DecidableEq ι] {M : ι → Type} [∀ i, Monoid (M i)] (L : List ι) (hL : L.Nodup)
    (x : ∀ i, M i) (j : ι) : (L.map fun i => Pi.mulSingle i (x i)).prod j = if j ∈ L then x j else 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih (List.nodup_cons.1 hL).2]
    by_cases hj : j = a
    · subst hj
      have : j ∉ L := (List.nodup_cons.1 hL).1
      simp [this]
    · simp [hj]

theorem sum_emb (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (F : (K →+* ℂ) → ℂ) :
    ∑ τ, F τ = ∑ w : InfinitePlace K, (F w.embedding + F (ComplexEmbedding.conjugate w.embedding)) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun τ : K →+* ℂ => InfinitePlace.mk τ) F]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hne : w.embedding ≠ ComplexEmbedding.conjugate w.embedding := by
    intro h
    have hr : w.IsReal := InfinitePlace.isReal_iff.2 h.symm
    exact (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w)) hr
  have hf : (Finset.univ.filter fun τ : K →+* ℂ => InfinitePlace.mk τ = w) =
      {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
    have cc : ∀ φ : K →+* ℂ, ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ := fun φ => star_star φ
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    conv_lhs => rw [← InfinitePlace.mk_embedding w]
    rw [InfinitePlace.mk_eq_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right; rw [← h, cc]
    · rintro (h | h)
      · exact Or.inl h
      · right; rw [h, cc]
  rw [hf, Finset.sum_pair hne]

variable (hC : ArtinGalois.BaseChangeLemmaOfInputs.CenInf)
include hC

theorem cen_list (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (f : RamanujanSelberg.Form K) (hsph : ArtinGalois.Aut.Sph f.φ)
    (t : ℝ) (L : List (InfinitePlace K)) (g : RamanujanSelberg.G K f.n) :
    f.φ (g * (L.map fun w => ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w (RamanujanSelberg.blockScalarDiagonal f.n (Units.mk0 (Complex.exp (t : ℂ)) (Complex.exp_ne_zero _)))).prod) =
      Complex.exp ((t : ℂ) * (L.map fun w : InfinitePlace K => (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f w.embedding).sum +
        (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f (ComplexEmbedding.conjugate w.embedding)).sum).sum) * f.φ g := by
  induction L generalizing g with
  | nil => simp
  | cons w L ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, ih, hC K f hsph w (t : ℂ) g, List.map_cons, List.sum_cons]
    have hs : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    rw [hs, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring

omit hC in
theorem archimedean_scalar_mul_comm (K : Type) [Field K] [NumberField K] {n : ℕ} (z : AutomorphicRepresentationsGL.IdeleGroup₃ K) (x : AutomorphicRepresentationsGL.GA K (Fin n)) :
    AutomorphicRepresentationsGL.scA z * x = x * AutomorphicRepresentationsGL.scA z := by
  have hs : ∀ {R : Type} [CommRing R] (c : Rˣ) (A : GL (Fin n) R),
      Matrix.GeneralLinearGroup.scalar (Fin n) c * A = A * Matrix.GeneralLinearGroup.scalar (Fin n) c := by
    intro R _ c A
    ext i j
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, mul_comm]
  unfold AutomorphicRepresentationsGL.scA
  refine Prod.ext (Prod.ext (funext fun w => hs _ _) (funext fun w => hs _ _)) (hs _ _)

theorem cen_triv (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (f : RamanujanSelberg.Form K) (hsph : ArtinGalois.Aut.Sph f.φ)
    (hsum : ∑ τ, (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ).sum = 0) (e : RamanujanSelberg.G K f.n ≃ₜ* RamanujanSelberg.GK K f.n) (he : RamanujanSelberg.IsAdelicModelComparison e) (t : ℝ)
    (g : RamanujanSelberg.G K f.n) : f.φ (e.symm (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) * g) = f.φ g := by
  set X : GL (Fin f.n) ℂ := RamanujanSelberg.blockScalarDiagonal f.n (Units.mk0 (Complex.exp (t : ℂ)) (Complex.exp_ne_zero _)) with hX
  set L := (Finset.univ : Finset (InfinitePlace K)).toList with hL
  set P := (L.map fun w => ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w X).prod with hPd
  obtain ⟨-, -, -, hjC, -⟩ := RamanujanSelberg.isoB K f.n e he
  have hP : e P = AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) := by
    set φ := (MonoidHom.inl ((AutomorphicRepresentationsGL.RP K → GL (Fin f.n) ℝ) × (AutomorphicRepresentationsGL.CP K → GL (Fin f.n) ℂ)) (GL (Fin f.n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))).comp
      (MonoidHom.inr (AutomorphicRepresentationsGL.RP K → GL (Fin f.n) ℝ) (AutomorphicRepresentationsGL.CP K → GL (Fin f.n) ℂ)) with hφ
    have h1 : ∀ w : InfinitePlace K, e (ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w X) =
        φ (Pi.mulSingle (⟨w, IsTotallyComplex.isComplex w⟩ : AutomorphicRepresentationsGL.CP K) X) :=
      fun w => hjC ⟨w, IsTotallyComplex.isComplex w⟩ X
    have hP1 : e P = φ ((L.map fun w => (Pi.mulSingle (⟨w, IsTotallyComplex.isComplex w⟩ : AutomorphicRepresentationsGL.CP K) X :
        AutomorphicRepresentationsGL.CP K → GL (Fin f.n) ℂ)).prod) := by
      rw [hPd, map_list_prod, map_list_prod, List.map_map, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun w _ => h1 w)
    rw [hP1]
    set L' : List (AutomorphicRepresentationsGL.CP K) := L.map fun w => ⟨w, IsTotallyComplex.isComplex w⟩ with hL'
    have hnd : L'.Nodup := (Finset.nodup_toList _).map fun a b h => congrArg Subtype.val h
    have hmem : ∀ c : AutomorphicRepresentationsGL.CP K, c ∈ L' := fun c => List.mem_map.2 ⟨c.1, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
    have hprod : (L.map fun w => (Pi.mulSingle (⟨w, IsTotallyComplex.isComplex w⟩ : AutomorphicRepresentationsGL.CP K) X :
        AutomorphicRepresentationsGL.CP K → GL (Fin f.n) ℂ)).prod = fun _ => X := by
      funext c
      have := list_prod_mulSingle L' hnd (fun _ => X) c
      rw [hL', List.map_map] at this
      exact this.trans (if_pos (hmem c))
    rw [hprod]
    unfold AutomorphicRepresentationsGL.scA AutomorphicRepresentationsGL.aI
    refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
    · exact absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))
    · show X = _
      rw [hX, dia_eq_scalar₂]
    · show (1 : GL (Fin f.n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) = Matrix.GeneralLinearGroup.scalar (Fin f.n) 1
      rw [map_one]
  have hPe : e.symm (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) = P := by rw [← hP, e.symm_apply_apply]
  have hcomm : P * g = g * P := by
    apply e.injective
    rw [map_mul, map_mul, hP, archimedean_scalar_mul_comm]
  rw [hPe, hcomm, hPd, cen_list hC K f hsph t L g]
  have hs : (L.map fun w : InfinitePlace K => (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f w.embedding).sum +
      (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f (ComplexEmbedding.conjugate w.embedding)).sum).sum = 0 := by
    rw [hL, Finset.sum_map_toList, ← sum_emb K (fun τ => (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ).sum)]
    exact hsum
  rw [hs, mul_zero, Complex.exp_zero, one_mul]

end ArtinGaloisProofs.a12_as
