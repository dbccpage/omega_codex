import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.PairingSplits
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.SupercuspidalGeneric
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.SmoothVectors
noncomputable section
namespace ArtinSoluble.X.Schur
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.Ja CyclicBaseChange.E.SmoothVectorCosetAverage

theorem period_inv {F V V' : Type} [Field F] [NumberField F] {v : Pl F} {m : ℕ} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {ρ : Representation ℂ (GG (m + 1) v) V} {ρ' : Representation ℂ (GG (m + 1) v) V'} {ψ Λ Λ'} (S : WhittakerFunctionalData ρ ψ Λ) (S' : WhittakerFunctionalData ρ' ψ⁻¹ Λ') (C : Cu ρ)
    {B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ} (B0 : B ≠ 0) (hB : ∀ g a b, B (ρ g a) (ρ' g b) = B a b) :
    ∃ c : ℂ, ∀ y y', AutomorphicRepresentationsGL.intN (fun g : GG m v => Λ (ρ (emb m.le_succ g) y) * Λ' (ρ' (emb m.le_succ g) y')) = c * B y y' := by
  have un {u} (hu : UniT u) g y y' : Λ (ρ (u * g) y) * Λ' (ρ' (u * g) y') = Λ (ρ g y) * Λ' (ρ' g y') := by
    simp only [map_mul, Module.End.mul_apply]
    rw [S.w u hu, S'.w u hu, mul_mul_mul_comm, mul_comm (ψ _ : ℂ), inv_mul_val, one_mul]
  have fin y y' : IsUnipotentInvariantFiniteTorusSupport fun g : GG m v => Λ (ρ (emb m.le_succ g) y) * Λ' (ρ' (emb m.le_succ g) y') :=
    have c := ((fs_of S C y).cs (S.cont y) m.lt_succ_self).mul ((S'.cont y').comp (emb_cont m.le_succ))
    ⟨c.1, fun u hu g => by simp only [map_mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb _), un (emb_uni _ hu)], _, c.2, fun μ h k hk => not_not.1 fun n => h ⟨k, hk, n⟩⟩
  obtain ⟨P, hP⟩ : ∃ P : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ, ∀ y y', P y y' = AutomorphicRepresentationsGL.intN fun g : GG m v => Λ (ρ (emb m.le_succ g) y) * Λ' (ρ' (emb m.le_succ g) y') := by
    refine ⟨.mk₂ ℂ (fun y y' => AutomorphicRepresentationsGL.intN fun g : GG m v => Λ (ρ (emb m.le_succ g) y) * Λ' (ρ' (emb m.le_succ g) y')) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩ <;> intro a b c
    · simp only [LinearMap.map_add, add_mul]; exact CyclicBaseChange.E.SmoothVectorCosetAverage.unipotentQuotientIntegral_add (fin _ _) (fin _ _)
    · simp only [LinearMap.map_smul, smul_mul_assoc]; exact CyclicBaseChange.E.SmoothVectorCosetAverage.unipotentQuotientIntegral_smul (fin _ _) _
    · simp only [LinearMap.map_add, mul_add]; exact CyclicBaseChange.E.SmoothVectorCosetAverage.unipotentQuotientIntegral_add (fin _ _) (fin _ _)
    · simp only [LinearMap.map_smul, mul_smul_comm]; exact CyclicBaseChange.E.SmoothVectorCosetAverage.unipotentQuotientIntegral_smul (fin _ _) _
  have Pg g y y' : P (ρ (emb m.le_succ g) y) (ρ' (emb m.le_succ g) y') = P y y' := by
    simpa only [hP, map_mul, Module.End.mul_apply] using unipotentQuotientIntegral_mul_right (fin y y') g
  have Px u y y' : P (ρ (xk m.lt_succ_self u) y) (ρ' (xk m.lt_succ_self u) y') = P y y' := by
    rw [hP, hP]
    refine congrArg _ (funext fun g => ?_)
    rw [← un (uniT_xk m.lt_succ_self (g.1.mulVec u)) _ y y', ← embed_mul_columnUnipotent]; simp only [map_mul, Module.End.mul_apply]
  obtain ⟨c0, h⟩ := open SymplecticTransfer.LB LocalHarmonicAnalysis WeilRepresentationPresentation AutomorphicRepresentationsGL in exists_conductor ψ S.c S.c1
  obtain ⟨y1, e⟩ := S.one
  obtain ⟨z, e'⟩ := S'.one
  obtain ⟨y0, -, K⟩ := bilinear_eq_zero_of_test_vectors_cuspidal h S.s S'.s S.w S'.w e e' m m.lt_succ_self m.le_succ
  replace K (a b : ℂ) : a * P y0 z - b * B y0 z = 0 → ∀ y y', a * P y y' - b * B y y' = 0 :=
    K C (u1_of S) (u1_of S') ℂ 1 (a • P - b • B) ⟨fun _ _ => rfl, fun g y y' => congrArg₂ (a * · - b * ·) (Pg g y y') (hB ..),
      fun w hw y y' => by simp [eq_one_of_Yk_of_le hw le_rfl], fun w hw y y' => by simp [eq_one_of_Yk_of_le hw le_rfl], fun _ u y y' => congrArg₂ (a * · - b * ·) (Px u y y') (hB ..)⟩
  have n : B y0 z ≠ 0 := fun h => B0 (LinearMap.ext₂ (by simpa [h] using K 0 1))
  exact ⟨P y0 z / B y0 z, fun y y' => by rw [← hP]; linear_combination K 1 (P y0 z / B y0 z) (by simp [n]) y y'⟩

open ArtinGaloisProofs.SupercuspidalFixedPlace ArtinGalois.EllipticWhittakerLocal
theorem isWhittakerFunctional_transfer {x n} {σ : LocalCorrespondence.Irr x n} {ψ Λ} (h : IsWhittakerFunctional ψ σ Λ) : IsWhittakerFunctionalGL (v := x.v) σ.π ψ Λ := fun u hu y => by
  simpa using whittaker_unitriangular_mul₂ (σ := σ) ⟨Λ, y, h, rfl⟩ hu 1

theorem diagEmbed_eq_blockEmbed {x : LocalCorrespondence.LF} {m : ℕ} (g : x.G m) : dG g = emb m.le_succ g := Units.ext (Matrix.ext fun i j => by
  rw [blockEmbedding_val₃, emb_val, upperLeftEmbedMatrix_apply]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [(Fin.castSucc_lt_last _).ne'])

theorem mirabolicPeriod_invariant {x m} (D : LocalCorrespondence.Ms x) {σ₁ σ₂ : LocalCorrespondence.Irr x (m + 1)} (sc : σ₁.SC) (du : σ₁.IsDual σ₂) {W₁ W₂} (h1 : W₁ ∈ σ₁.Wh D.ψ) (h2 : W₂ ∈ σ₂.Wh D.ψ⁻¹) (g) :
    AutomorphicRepresentationsGL.intN (v := x.v) (fun h : x.G m => W₁ (dG h * g) * W₂ (dG h * g)) = AutomorphicRepresentationsGL.intN (v := x.v) fun h : x.G m => W₁ (dG h) * W₂ (dG h) := by
  obtain ⟨Λ, y, h, rfl⟩ := h1
  obtain ⟨Λ', y', h', rfl⟩ := h2
  obtain ⟨B, B0, hB⟩ := du
  by_cases n : Λ = 0
  · simp [n]
  by_cases n' : Λ' = 0
  · simp [n']
  obtain ⟨c, e⟩ := period_inv (v := x.v) (ρ := σ₁.π) (ρ' := σ₂.π) ⟨D.cont, D.ne, σ₁.smooth, ArtinGaloisProofs.SupercuspidalGeneric.irred σ₁, isWhittakerFunctional_transfer h, n⟩
    ⟨cont_inv D.cont, inv_ne_one.2 D.ne, σ₂.smooth, ArtinGaloisProofs.SupercuspidalGeneric.irred σ₂, isWhittakerFunctional_transfer h', n'⟩ (hasTrivialJacquetModules_of_supercuspidal (ArtinGaloisProofs.SupercuspidalGeneric.supercuspidal_toRepresentation σ₁ sc)) B0 hB
  simp only [diagEmbed_eq_blockEmbed, map_mul, Module.End.mul_apply]
  rw [e, e, hB]

theorem dist {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G) {m} {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)}
    (sc : σ₁.SC) (du : σ₁.IsDual σ₂) : Q.Dist σ₁ σ₂ := fun W₁ h1 W₂ h2 h => by
  obtain ⟨κ, -, e⟩ := per_eq Q m
  rw [e, e, mirabolicPeriod_invariant Q.D sc du h1 h2]
end ArtinSoluble.X.Schur
