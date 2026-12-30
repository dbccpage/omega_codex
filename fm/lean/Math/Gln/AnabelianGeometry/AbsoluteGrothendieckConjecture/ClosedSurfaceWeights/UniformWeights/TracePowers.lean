import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PadicAlgebra.CyclotomicIrreducibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.FreeProPHodgeTateWeights Module
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem trace_pow_eq_trace_of_coprime₂ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ_[p]) (n b : ℕ)
    (hA : (A.map (algebraMap ℚ_[p] ℂ_[p])) ^ p ^ n = 1) (hb : b.Coprime p) :
    ((A.map (algebraMap ℚ_[p] ℂ_[p])) ^ b).trace = (A.map (algebraMap ℚ_[p] ℂ_[p])).trace := by
  have hmap : ∀ k : ℕ, (A.map (algebraMap ℚ_[p] ℂ_[p])) ^ k =
      (A ^ k).map (algebraMap ℚ_[p] ℂ_[p]) := fun k => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow]
  have hApow : A ^ p ^ n = 1 := by
    have e : (A ^ p ^ n).map (algebraMap ℚ_[p] ℂ_[p]) = (1 : Matrix ι ι ℚ_[p]).map (algebraMap ℚ_[p] ℂ_[p]) := by
      rw [← hmap, hA, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.map_injective (algebraMap ℚ_[p] ℂ_[p]).injective e
  have hXk : ∀ k : ℕ, (Matrix.toLin' A) ^ k = Matrix.toLin' (A ^ k) := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
    | succ k ih => rw [pow_succ, pow_succ, Matrix.toLin'_mul, ih]; rfl
  have htr : ∀ B : Matrix ι ι ℚ_[p],
      LinearMap.trace ℚ_[p] (ι → ℚ_[p]) (Matrix.toLin' B) = B.trace := fun B => by
    rw [LinearMap.trace_eq_matrix_trace ℚ_[p] (Pi.basisFun ℚ_[p] ι), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
  have h := AbsoluteGrothendieck.SecondMomentModules.Pure.T3a_thm p (ι → ℚ_[p]) (Matrix.toLin' A) n b
    (by rw [hXk, hApow, Matrix.toLin'_one]; rfl) hb
  rw [hXk, htr, htr] at h
  rw [hmap, ← AddMonoidHom.map_trace (algebraMap ℚ_[p] ℂ_[p]),
    ← AddMonoidHom.map_trace (algebraMap ℚ_[p] ℂ_[p]), h]

theorem trace_pow_eq_trace_of_coprime {V : Type} [AddCommGroup V] [Module ℂ_[p] V] {ι : Type} [Fintype ι]
    [DecidableEq ι] (L : V ≃ₗ[ℂ_[p]] (ι → ℂ_[p])) (c : Module.End ℂ_[p] V)
    (hrat : ∀ i j, ∃ r : ℚ_[p], L (c (L.symm (Pi.single j 1))) i = algebraMap ℚ_[p] ℂ_[p] r)
    (n b : ℕ) (hc : c ^ p ^ n = 1) (hb : b.Coprime p) :
    LinearMap.trace ℂ_[p] V (c ^ b) = LinearMap.trace ℂ_[p] V c := by
  choose A hA using hrat
  let bs := Basis.ofEquivFun L
  have hM : LinearMap.toMatrixAlgEquiv bs c = (Matrix.of A).map (algebraMap ℚ_[p] ℂ_[p]) := by
    ext i j
    rw [LinearMap.toMatrixAlgEquiv_apply, Basis.ofEquivFun_repr_apply]
    simp only [Matrix.map_apply, Matrix.of_apply, bs, Basis.coe_ofEquivFun]
    exact hA i j
  have htr : ∀ k : ℕ, LinearMap.trace ℂ_[p] V (c ^ k) =
      ((Matrix.of A).map (algebraMap ℚ_[p] ℂ_[p]) ^ k).trace := by
    intro k
    rw [LinearMap.trace_eq_matrix_trace ℂ_[p] bs, ← hM, ← map_pow]
    congr 1
  have hpow : (Matrix.of A).map (algebraMap ℚ_[p] ℂ_[p]) ^ p ^ n = 1 := by
    rw [← hM, ← map_pow, hc, map_one]
  have h1 := htr 1
  rw [pow_one, pow_one] at h1
  rw [h1, htr b]
  exact trace_pow_eq_trace_of_coprime₂ p _ n b hpow hb

theorem trace_conj_pow_eq_trace_of_coprime {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] (N : Subgroup F) (hN : IsOpen (N : Set F)) {h : ℕ} (a b : Fin h → N)
    (hS : SurfSys p N h a b) (d : F) (hd : ∀ x ∈ N, d * x * d⁻¹ ∈ N)
    (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hc : CSpecC p N d c) (n k : ℕ) (hcn : c ^ p ^ n = 1)
    (hk : k.Coprime p) :
    LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (c ^ k) = LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) c := by
  classical
  let L : ContinuousPadicComplexHoms p N →ₗ[ℂ_[p]] (Fin h ⊕ Fin h → ℂ_[p]) :=
    { toFun := fun f i => (f : N → ℂ_[p]) (Sum.elim a b i)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    exact AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_zero_of_surf (p := p) N hN a b hS _ f.2 (fun i => congrFun hf (Sum.inl i))
      (fun i => congrFun hf (Sum.inr i))
  choose l hl hlv using fun j => AbsoluteGrothendieck.SecondMomentModules.Mod.exists_hom_dual_surfaceGenerators p hS (finSumFinEquiv j)
  let fj : Fin h ⊕ Fin h → ContinuousPadicComplexHoms p N := fun j => ⟨fun x => padicIntToPadicComplex₅ p (l j x), isHom_padicIntToPadicComplex_comp p N (l j) (hl j)⟩
  have hLf : ∀ j, L (fj j) = Pi.single j 1 := by
    intro j
    funext s
    have hs : ((Sum.elim a b s : N) : F) = AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b (finSumFinEquiv s) := by
      cases s with
      | inl i => rw [finSumFinEquiv_apply_left]; exact (Fin.append_left (fun i => (a i : F)) (fun i => (b i : F)) i).symm
      | inr i => rw [finSumFinEquiv_apply_right]; exact (Fin.append_right (fun i => (a i : F)) (fun i => (b i : F)) i).symm
    show padicIntToPadicComplex₅ p (l j ((Sum.elim a b s : N) : F)) = (Pi.single j (1 : ℂ_[p]) : Fin h ⊕ Fin h → ℂ_[p]) s
    rw [hs, hlv, Pi.single_apply]
    simp only [finSumFinEquiv.injective.eq_iff]
    split_ifs <;> simp
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℂ_[p] (Fin h ⊕ Fin h)).span_eq,
      Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨fj j, by rw [hLf j, Pi.basisFun_apply]⟩
  let Le := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  refine trace_pow_eq_trace_of_coprime p Le c (fun i j => ?_) n k hcn hk
  refine ⟨((l j (d * ((Sum.elim a b i : N) : F) * d⁻¹) : ℤ_[p]) : ℚ_[p]), ?_⟩
  have hfj : Le.symm (Pi.single j 1) = fj j := by
    rw [LinearEquiv.symm_apply_eq]
    exact (hLf j).symm
  rw [hfj]
  show (c (fj j) : N → ℂ_[p]) (Sum.elim a b i) = _
  rw [hc (fj j) (Sum.elim a b i) ⟨d * ((Sum.elim a b i : N) : F) * d⁻¹, hd _ (Sum.elim a b i).2⟩ rfl]
  rfl

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
