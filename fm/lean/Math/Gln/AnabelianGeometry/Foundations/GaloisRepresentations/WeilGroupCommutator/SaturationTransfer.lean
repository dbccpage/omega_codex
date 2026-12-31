import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.DataStatements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.FromCount
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.MatrixMap
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.ComparisonBijective
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

theorem exists_ringEquiv_onK {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (s : ConstantPreservingAut₃ Ω F) : ∃ g : Ω ≃+* Ω, OnK s g := by
  have hinj : Function.Injective (algebraMap Ω F) := (algebraMap Ω F).injective
  choose g hg using s.keep
  choose h hh using s.keep_symm
  have hgh : ∀ c, h (g c) = c := fun c => hinj (by rw [← hh, ← hg, RingEquiv.symm_apply_apply])
  have hhg : ∀ c, g (h c) = c := fun c => hinj (by rw [← hg, ← hh, RingEquiv.apply_symm_apply])
  let e : Ω ≃+* Ω :=
    { toFun := g
      invFun := h
      left_inv := hgh
      right_inv := hhg
      map_mul' := fun x y => hinj (by rw [← hg, map_mul, map_mul, map_mul, hg, hg])
      map_add' := fun x y => hinj (by rw [← hg, map_add, map_add, map_add, hg, hg]) }
  refine ⟨e, ?_⟩
  intro c
  exact hg c

theorem exists_ringEquiv_onK_galois {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (j : Ω →+* ℂ_[l]) (k₀ : FinitePadicSubfield l)
    (τ : Au l → ConstantPreservingAut₃ Ω F) (hA : Ac j k₀ τ) (σ : Au l) (hσ : IsIsometryFixingField k₀ σ) : ∃ g : Ω ≃+* Ω, OnK (τ σ) g ∧ ∀ c, j (g c) = σ (j c) := by
  obtain ⟨g, hg⟩ := exists_ringEquiv_onK (τ σ)
  refine ⟨g, hg, fun c => ?_⟩
  obtain ⟨c', e1, e2⟩ := hA.cst σ hσ c
  have : g c = c' := (algebraMap Ω F).injective ((hg c).symm.trans e1)
  rw [this, e2]

section L
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}

theorem weil_twist_saturation_La (hU5 : U5) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C)
    (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (σ : Au l) (m : ℕ) (w : (Module.End ℚ_[l] E.toSv.Z)ˣ)
    (hs : OnK s g) (hg : ∀ c, b.j (g c) = σ (b.j c)) (hW : IsInverseFrobeniusPowerLift k σ m) (ht : s.σ M.t = M.t)
    (hL : E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ m) ρ w.1.toAddMonoidHom) :
    ∃ s' : Module.End ℚ_[l] S.Z, (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push s ∘ y) (s' z)) ∧
      ∀ j ∈ InducedHomLattice X E, IsInSaturation (InducedHomLattice X E) ((w⁻¹).1 ∘ₗ j ∘ₗ s') := by
  obtain ⟨s', hIn, -, hU⟩ := hU5 l f r k ρ R Ω κ F B P b a ε E Y M τ S X s g σ m w.1 hs hg hW ht hL
  refine ⟨s', hIn, ?_⟩
  have hN : (((ε : ℤ) * l) ^ m) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (Units.ne_zero ε) (by exact_mod_cast (Fact.out : l.Prime).ne_zero))
  let Fm : CoverHom E S →+ CoverHom E S :=
    { toFun := fun j => (w⁻¹).1 ∘ₗ j ∘ₗ s'
      map_zero' := by simp
      map_add' := fun x y => by simp [LinearMap.add_comp, LinearMap.comp_add] }
  intro j hj
  refine isInSaturation_map_of_mem_closure (InducedHomLattice X E) _ Fm ?_ j hj
  rintro j ⟨i, u, hj⟩
  obtain ⟨i', u', j', hj', e, -⟩ := hU i u j hj
  refine ⟨((ε : ℤ) * l) ^ m, hN, ?_⟩
  have h2 : ((ε : ℤ) * l) ^ m • Fm j = j' := by
    refine LinearMap.ext fun x => ?_
    have e' := LinearMap.congr_fun e x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e'
    simp only [Fm, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [← map_zsmul, ← e']
    show ((w⁻¹ * w).1) (j' x) = j' x
    simp
  rw [h2]
  exact AddSubgroup.subset_closure ⟨i', u', hj'⟩

theorem saturation_Lv_comp {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) {V : Type}
    [AddCommGroup V] [Module ℚ_[l] V] (ι : V →ₗ[ℚ_[l]] S.Z) (x : CoverHom E S) (hx : IsInSaturation (InducedHomLattice X E) x) : IsInSaturation (MapSubgroupAlongEmbedding X E ι) (x ∘ₗ ι) := by
  obtain ⟨N, hN, h⟩ := hx
  refine ⟨N, hN, ?_⟩
  rw [← LinearMap.smul_comp]
  exact AddSubgroup.subset_closure ⟨_, h, rfl⟩

end L
end PadicSections.G.LocalCurveModels
