import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.FaltingsEigenspaces
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Subvarieties
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Tate
open Filter Matrix ProP.Family ProP.Motives

variable {p : ℕ} [Fact p.Prime]

open Semisimple in
theorem subquotientsAreEigenspaces (faltings : Faltings p) : SubquotientsAreEigenspaces p := by
  rintro k _ κ V _ _ _ R hR ⟨g, Ω, W, π, hΩ, hS, hπ, h⟩
  obtain ⟨G, hG, h⟩ :=
    (h.and (Subvarieties.eventually_of_ringEquiv κ (Subvarieties.eventually_isConjugate Ω))).exists_mem
  choose γ hγ hW using fun σ : G => (h σ σ.2).1
  have comm (σ : G) (φ) (hφ : IsHom Ω Ω φ) : Commute (φ.map Int.cast) (γ σ) :=
    have conj := (h σ σ.2).2 (κ.symm.trans (σ.1.trans κ)) (by simp)
    (mul_hom (Varieties.isConjugateHom_self hΩ hΩ conj conj hφ) hΩ hΩ (hγ σ) (hγ σ)).symm
  have projectors := faltings.hasProjectors hΩ hS (Γ := Set.range γ) (by
    filter_upwards [Subvarieties.eventually_of_ringEquiv κ.symm hG] with σ hσ δ hδ
    let s : G := ⟨κ.trans (σ.trans κ.symm), hσ _ (by simp)⟩
    have : κ.symm.trans (s.1.trans κ) = σ := by ext; simp [s]
    exact ⟨s, isTateMatrix_unique hΩ hΩ (this ▸ hγ s) hδ⟩) (Set.forall_mem_range.2 comm)
  rw [← Set.range_comp] at projectors
  have hE : ∀ x ∈ (Matrix.map · (Int.cast : ℤ → PadicAlgCl p)) '' {φ | IsHom Ω Ω φ}, ∀ σ,
      Commute x (extend (γ σ)) := Set.forall_mem_image.2 fun φ hφ σ => by
    convert (comm σ φ hφ).map ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom).mapMatrix <;>
      ext <;> simp
  obtain ⟨i, hi, inj⟩ := exists_summand hE projectors hπ hW
  obtain ⟨x, hx, c, f, hf, inj, range⟩ :=
    exists_eigenspace (Set.image_eq_range R G ▸ hR G hG) hE projectors hi inj
  obtain ⟨φ, hφ, rfl⟩ : x ∈ (Subalgebra.toSubmodule (endomorphisms Ω)).map
    (Int.castAddHom (PadicAlgCl p)).mapMatrix.toIntLinearMap := Submodule.span_le.2 subset_rfl hx
  refine ⟨g, Ω, hΩ, by simpa using hS, φ, hφ, c, f, inj, fun y => ?_, ?_⟩
  · rw [range]
    exact Module.End.mem_eigenspace_iff
  · filter_upwards [hG] with σ hσ σ' hσ'
    obtain rfl : σ' = κ.symm.trans (σ.trans κ) := RingEquiv.ext fun z => by simpa using hσ' (κ.symm z)
    exact ⟨_, hγ ⟨σ, hσ⟩, hf ⟨σ, hσ⟩⟩

open Polynomial Subvarieties in
theorem eigenspacesAreParts : EigenspacesAreParts p := by
  intro k _ κ S V _ _ _ R _ A
  let _ := Ring.toIntAlgebra (PadicAlgCl p)
  have hΩ := A.isPeriodMatrix
  have eigen (v) := (A.mem_range _).1 ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have int : IsIntegral ℤ A.eigenvalue := ⟨_, A.φ.charpoly_monic, show aeval _ _ = _ by
    simpa [aeval_self_charpoly, map_eq_zero_iff _ A.injective, hv] using
      (intCast_aeval_mulVec (eigen v) A.φ.charpoly).symm⟩
  have root := minpoly.aeval ℤ A.eigenvalue
  obtain ⟨h, τ, i, q, r, c, hτ, hi, hq, hc, zero, left, right⟩ :=
    exists_kernel hΩ hΩ (isHom_aeval hΩ A.isHom (minpoly ℤ A.eigenvalue))
  have H : IsKernel A.φ _ i q c := ⟨hc.ne', zero, left, r, right⟩
  let incl := (q.map Int.cast).mulVecLin ∘ₗ A.incl
  have inj : Function.Injective incl := fun v w e => A.injective <| by
    rw [← smul_right_inj (Int.cast_ne_zero (α := PadicAlgCl p).2 hc.ne'),
      ← H.mulVec_mulVec_eq root (eigen v), ← H.mulVec_mulVec_eq root (eigen w)]
    exact congrArg _ e
  have := (Function.ne_iff.1 (inj.ne hv)).nonempty
  refine ⟨⟨⟨h, τ, hτ, A.isDefinedOver.of_isHom hΩ hτ hi H.injective, q * A.φ * i,
    isHom_mul (isHom_mul hq A.isHom) hi, c * A.eigenvalue, incl, inj, fun y => ?_, ?_⟩,
    H.irreducible int⟩, ?_⟩
  · rw [← H.exists_eigenvector_iff root]
    simp [← A.mem_range, incl]
  · filter_upwards [A.equivariant, eventually_of_ringEquiv κ
      ((eventually_isConjugate τ).and (eventually_isConjugate A.Ω))] with σ hσ near σ' hσ'
    obtain ⟨γ, hγ, hR⟩ := hσ σ' hσ'
    obtain ⟨fixτ, fixΩ⟩ := near σ' hσ'
    obtain ⟨γ', hγ'⟩ := Varieties.exists_isTateMatrix p hτ hτ fixτ
    have natural := mul_hom (Varieties.isConjugateHom_self hΩ hτ fixΩ fixτ hq) hτ hτ hγ hγ'
    refine ⟨γ', hγ', fun v => ?_⟩
    have := congr(extend ($natural) *ᵥ A.incl v)
    simp only [extend, Matrix.map_mul, Matrix.map_map, Function.comp_def, map_intCast,
      ← mulVec_mulVec] at this
    exact (congrArg _ (hR v)).trans this.symm
  · rintro ⟨a, N, ha, hN, primitive, lie⟩
    lift c to ℕ using hc.le
    rw [Int.natCast_pos] at hc
    refine ⟨a, c * N, ha, mul_pos hc hN, by simpa [mul_div_mul_left, hc.ne'], fun ζ hζ => ?_⟩
    obtain ⟨x, hx, hx₀⟩ := lie ζ hζ
    have root := aeval_mul_eq_zero (NeZero.pos _) hN primitive hζ root
    refine ⟨q.map Int.cast *ᵥ x, ?_, fun (h₀ : periods τ *ᵥ _ = 0) => ?_⟩
    · simpa [mul_assoc] using (H.exists_eigenvector_iff root).1 ⟨x, hx, rfl⟩
    obtain ⟨B, hB⟩ := hi
    have := congr($hB *ᵥ q.map Int.cast *ᵥ x)
    rw [← mulVec_mulVec, ← mulVec_mulVec, H.mulVec_mulVec_eq root hx, h₀] at this
    simp [mulVec_smul, hc.ne', hx₀] at this

end MainClauses.AnabelianReciprocity.ProP.Two.Tate
