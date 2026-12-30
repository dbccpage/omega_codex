import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.AugmentationClosed
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.DeRhamAugmentation₂
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)
variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma realPart_lieComponent (Y : RealLieAlgebraCoordinates D j) : Y1 D j (fun ι => rl D j Y ι) = Y := by
  funext p a b
  obtain ⟨ι, h⟩ := p
  have h' : ¬ Phi D j (cj D ι) := fun h' => not_both D j ι h h'
  have hp : (⟨cj D (cj D ι), at_least D j (cj D ι) h'⟩ : EmbeddingsInPhi D j) = ⟨ι, h⟩ := Subtype.ext (conjEmbedding_involution D ι)
  simp only [Y1, lieComponent_of_mem D j Y ι h, rl_of_not_phi_eq_neg_conjTranspose D j Y (cj D ι) h', hp]
  simp

lemma imaginaryPart_lieComponent (Y : RealLieAlgebraCoordinates D j) : Y2 D j (fun ι => rl D j Y ι) = 0 := by
  funext p a b
  obtain ⟨ι, h⟩ := p
  have h' : ¬ Phi D j (cj D ι) := fun h' => not_both D j ι h h'
  have hp : (⟨cj D (cj D ι), at_least D j (cj D ι) h'⟩ : EmbeddingsInPhi D j) = ⟨ι, h⟩ := Subtype.ext (conjEmbedding_involution D ι)
  simp only [Y2, lieComponent_of_mem D j Y ι h, rl_of_not_phi_eq_neg_conjTranspose D j Y (cj D ι) h', hp]
  simp

def v0 {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} {U : Subgroup (FiniteAdelicGL₁₁ D)} (v : Om D j ρi U 0)
    (x : RamanujanSelberg.G D.K D.N) : V := (v : Alt D V 0) (fun i => i.elim0) x

lemma v0_eq {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} {U : Subgroup (FiniteAdelicGL₁₁ D)} (v : Om D j ρi U 0)
    (X : Fin 0 → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) : (v : Alt D V 0) X x = v0 D j v x := by
  rw [v0, Subsingleton.elim X (fun i => i.elim0)]

lemma kern_rel {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} {U : Subgroup (FiniteAdelicGL₁₁ D)}
    (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)) (hd : IsChevalleyEilenbergOnForms D j ρi U d) (v : Om D j ρi U 0)
    (h0 : d 0 v = 0) (Y : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) (ℓ : Module.Dual ℂ V) :
    rightDerivative₃ D j (fun y => ℓ (v0 D j v y)) Y x + dRho D ρi (fun ι => rl D j Y ι) (v0 D j v x) ℓ = 0 := by
  have := hd 0 v (fun _ => fun ι => rl D j Y ι) x ℓ
  rw [h0] at this
  simp only [diagonalChevalleyEilenbergValue, chevalleyEilenbergPairTerm, map_zero, add_zero, Submodule.coe_zero, AlternatingMap.zero_apply, Pi.zero_apply, v0_eq] at this
  simp only [dC, realPart_lieComponent, imaginaryPart_lieComponent, rightDerivative₃, map_zero, mul_zero, add_zero] at this
  simp only [rightDerivative₃]
  simpa [Fin.sum_univ_succ] using this.symm

lemma smooth_line (G : RealLieAlgebraCoordinates D j → ℂ) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (Y : RealLieAlgebraCoordinates D j) :
    HasDerivAt (fun s : ℝ => G (s • Y)) (fderiv ℝ G 0 Y) 0 := by
  have hd : DifferentiableAt ℝ G 0 := (hG.differentiable (by simp)) 0
  have h1 : HasDerivAt (fun t : ℝ => t • Y) Y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)

def ClosedZeroFormFunction {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} {U : Subgroup (FiniteAdelicGL₁₁ D)} (v : Om D j ρi U 0)
    (x : RamanujanSelberg.G D.K D.N) : V := ρi (fun ι => twistedInfiniteCoordinate D j ι x) (v0 D j v x)

lemma Fw_mul_ex_smul_eq {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} {U : Subgroup (FiniteAdelicGL₁₁ D)} (v : Om D j ρi U 0)
    (y : RamanujanSelberg.G D.K D.N) (s : ℝ) (Y : RealLieAlgebraCoordinates D j) :
    ClosedZeroFormFunction D j v (y * ex D j (s • Y)) = ρi (fun ι => twistedInfiniteCoordinate D j ι y)
      (ρi (fun ι => eU D ((s : ℂ) • rl D j Y ι)) (v0 D j v (y * ex D j (s • Y)))) := by
  unfold ClosedZeroFormFunction
  have e : (fun ι => twistedInfiniteCoordinate D j ι (y * ex D j (s • Y))) =
      (fun ι => twistedInfiniteCoordinate D j ι y) * (fun ι => eU D ((s : ℂ) • rl D j Y ι)) := by
    funext ι; rw [twistedCoord_mul, twistedCoord_eq_twistedCoordHom D j ι (ex D j _), twistedCoordHom_ex, lieComponent_smul]; rfl
  rw [e, map_mul, Module.End.mul_apply]

lemma hderiv {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} [FiniteDimensional ℂ V] (hE : IsArchimedeanExtension D j σ ρi)
    {U : Subgroup (FiniteAdelicGL₁₁ D)} (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)) (hd : IsChevalleyEilenbergOnForms D j ρi U d)
    (v : Om D j ρi U 0) (h0 : d 0 v = 0) (y : RamanujanSelberg.G D.K D.N) (Y : RealLieAlgebraCoordinates D j) (ℓ : Module.Dual ℂ V) :
    HasDerivAt (fun s : ℝ => ℓ (ClosedZeroFormFunction D j v (y * ex D j (s • Y)))) 0 0 := by
  let bas := Module.finBasis ℂ V
  let ℓ' : Module.Dual ℂ V := ℓ ∘ₗ ρi (fun ι => twistedInfiniteCoordinate D j ι y)
  let E : ℝ → (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun s ι => eU D ((s : ℂ) • rl D j Y ι)
  let A : _ → ℝ → ℂ := fun q s => bas.coord q (v0 D j v (y * ex D j (s • Y)))
  have hsplit : ∀ (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (w : V),
      ℓ' (ρi k w) = ∑ q, bas.coord q w * ℓ' (ρi k (bas q)) := by
    intro k w
    have hw := bas.sum_repr w
    calc ℓ' (ρi k w) = ℓ' (ρi k (∑ q, bas.repr w q • bas q)) := by rw [hw]
      _ = ∑ q, bas.coord q w * ℓ' (ρi k (bas q)) := by
        simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  have hfun : (fun s : ℝ => ℓ (ClosedZeroFormFunction D j v (y * ex D j (s • Y)))) =
      fun s => ∑ q, A q s * ℓ' (ρi (E s) (bas q)) := by
    funext s
    rw [Fw_mul_ex_smul_eq]
    exact hsplit _ _
  choose L hL using fun q => dRho_lin hE (bas q) ℓ'
  have hA : ∀ q, HasDerivAt (A q) (rightDerivative₃ D j (fun x => bas.coord q (v0 D j v x)) Y y) 0 := fun q =>
    smooth_line D j _ (v.2.2.1 (fun i => i.elim0) (bas.coord q) y) Y
  have hB : ∀ q, HasDerivAt (fun s : ℝ => ℓ' (ρi (E s) (bas q))) (L q (fun ι => rl D j Y ι)) 0 := fun q =>
    (hL q _).2
  have hE0 : E 0 = 1 := by funext ι; simp [E, expUnit_zero₄]
  have hA0 : ∀ q, A q 0 = bas.coord q (v0 D j v y) := fun q => by simp [A, ex_zero]
  have htot := HasDerivAt.sum (u := Finset.univ) (A := fun q s => A q s * ℓ' (ρi (E s) (bas q)))
    fun q _ => (hA q).mul (hB q)
  rw [Finset.sum_fn] at htot
  rw [hfun]
  refine htot.congr_deriv ?_
  simp only [hE0, map_one, Module.End.one_apply, hA0]
  have h1 : ∑ q, rightDerivative₃ D j (fun x => bas.coord q (v0 D j v x)) Y y * ℓ' (bas q) =
      rightDerivative₃ D j (fun x => ℓ' (v0 D j v x)) Y y := by
    have hl := smooth_line D j _ (v.2.2.1 (fun i => i.elim0) ℓ' y) Y
    have hs : HasDerivAt (fun s : ℝ => ∑ q, A q s * ℓ' (bas q))
        (∑ q, rightDerivative₃ D j (fun x => bas.coord q (v0 D j v x)) Y y * ℓ' (bas q)) 0 :=
      by have := HasDerivAt.sum (u := Finset.univ) (A := fun q s => A q s * ℓ' (bas q)) fun q _ => (hA q).mul_const _
         rwa [Finset.sum_fn] at this
    have he : (fun s : ℝ => ∑ q, A q s * ℓ' (bas q)) =
        fun s : ℝ => ℓ' ((v : Alt D V 0) (fun i => i.elim0) (y * ex D j (s • Y))) := by
      funext s
      have := hsplit 1 (v0 D j v (y * ex D j (s • Y)))
      simp only [map_one, Module.End.one_apply] at this
      exact this.symm
    rw [he] at hs
    exact hs.unique hl
  have h2 : ∑ q, bas.coord q (v0 D j v y) * L q (fun ι => rl D j Y ι) =
      dRho D ρi (fun ι => rl D j Y ι) (v0 D j v y) ℓ' := by
    obtain ⟨L0, hL0⟩ := dRho_lin hE (v0 D j v y) ℓ'
    rw [(hL0 _).1]
    have hs : HasDerivAt (fun s : ℝ => ∑ q, bas.coord q (v0 D j v y) * ℓ' (ρi (E s) (bas q)))
        (∑ q, bas.coord q (v0 D j v y) * L q (fun ι => rl D j Y ι)) 0 :=
      by have := HasDerivAt.sum (u := Finset.univ)
           (A := fun q s => bas.coord q (v0 D j v y) * ℓ' (ρi (E s) (bas q))) fun q _ => (hB q).const_mul _
         rwa [Finset.sum_fn] at this
    have he : (fun s : ℝ => ∑ q, bas.coord q (v0 D j v y) * ℓ' (ρi (E s) (bas q))) =
        fun s : ℝ => ℓ' (ρi (fun ι => eU D ((s : ℂ) • rl D j Y ι)) (v0 D j v y)) := by
      funext s
      exact (hsplit (E s) (v0 D j v y)).symm
    rw [he] at hs
    exact hs.unique (hL0 _).2
  have hk := kern_rel D j d hd v h0 Y y ℓ'
  rw [Finset.sum_add_distrib, h1, h2]
  exact hk

lemma Fw_mul_ex_eq_of_d_eq_zero {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} [FiniteDimensional ℂ V] (hE : IsArchimedeanExtension D j σ ρi)
    {U : Subgroup (FiniteAdelicGL₁₁ D)} (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)) (hd : IsChevalleyEilenbergOnForms D j ρi U d)
    (v : Om D j ρi U 0) (h0 : d 0 v = 0) (x : RamanujanSelberg.G D.K D.N) (Y : RealLieAlgebraCoordinates D j) :
    ClosedZeroFormFunction D j v (x * ex D j Y) = ClosedZeroFormFunction D j v x := by
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).1
  intro ℓ
  rw [map_sub, sub_eq_zero]
  let g : ℝ → ℂ := fun t => ℓ (ClosedZeroFormFunction D j v (x * ex D j (t • Y)))
  have hg : ∀ t0, HasDerivAt g 0 t0 := by
    intro t0
    have h1 := hderiv D j hE d hd v h0 (x * ex D j (t0 • Y)) Y ℓ
    have h2 : HasDerivAt (fun s : ℝ => ℓ (ClosedZeroFormFunction D j v (x * ex D j (t0 • Y) * ex D j (s • Y)))) 0 (t0 - t0) := by
      rw [sub_self]; exact h1
    have h3 := HasDerivAt.comp_sub_const t0 t0 h2
    have e : (fun t : ℝ => ℓ (ClosedZeroFormFunction D j v (x * ex D j (t0 • Y) * ex D j ((t - t0) • Y)))) = g := by
      funext t
      simp only [g]
      rw [mul_assoc, ← ex_add]
      congr 4
      ring_nf
    rw [e] at h3
    exact h3
  have := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) 1 0
  simp only [g, one_smul, zero_smul, ex_zero, mul_one] at this
  exact this

end ArtinGaloisProofs.DeRhamAugmentation₂
