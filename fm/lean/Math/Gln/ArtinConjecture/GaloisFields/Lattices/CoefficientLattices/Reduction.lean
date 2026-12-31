import Gln.ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.Weights
set_option autoImplicit false
open NumberField Matrix ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGalois.ZZ
open scoped Classical
noncomputable section
namespace ArtinGalois.CoefficientLatticeShape

def LatIso : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Base p) (K : IntermediateField ℚ Qb) [NumberField K] (N : ℕ)
  (k : (K →+* ℂ) → Fin N → ℤ) (O : Subring ℂ_[p]) (n n' : ℕ) (V : FiniteAdelicGeneralLinear₂ K N → Matrix (Fin n) (Fin n) ℂ_[p])
  (V' : FiniteAdelicGeneralLinear₂ K N → Matrix (Fin n') (Fin n') ℂ_[p]),
  (∀ z : ℂ_[p], z ∈ B.ι.range ↔ ∃ x : PadicAlgCl p, z = x) → Odd N → IsO O → IsLat B.ι k O V → IsLat B.ι k O V' →
  ∃ (e : ℕ) (M : Matrix (Fin n) (Fin n') ℂ_[p]) (M' : Matrix (Fin n') (Fin n) ℂ_[p]),
    (∀ i j, M i j ∈ O ∧ M' j i ∈ O) ∧ M * M' = (p : ℂ_[p]) ^ e • 1 ∧ M' * M = (p : ℂ_[p]) ^ e • 1 ∧
    ∀ u, V u * M = M * V' u

def kB (J : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum J) : (D.K →+* ℂ) → Fin D.N → ℤ := fun _ i => (J.κ : ℤ) * ((J.b : ℤ) - i.val)

def CoefficientLatticeBasisExists : Prop := ∀ (J : ArtinGalois.Fam.Base) (B : Base J.p) (D : ArtinGalois.Fam.Datum J) (c : ArtinGalois.Fam.Coef J) (W0 : ArtinGalois.Fam.BasicWeightData D),
  FitsZ B → ∃ (nd : ℕ) (b : Module.Basis (Fin nd) c.O (ArtinGalois.Fam.DescendedBasicLattice c W0)) (V : FiniteAdelicGeneralLinear₂ D.K D.N → Matrix (Fin nd) (Fin nd) ℂ_[J.p]),
    IsLat B.ι (kB J D) (CoefficientSubring c) V ∧ ∀ g : FiniteAdelicGeneralLinear₂ D.K D.N, ∀ i,
      ArtinGalois.Fam.WeylModulePadicRepresentation (ArtinGalois.Fam.WFb W0) (ArtinGalois.Fam.pPart D g) (b i : ArtinGalois.Fam.AmbientWeightTensorSpace (ArtinGalois.Fam.WFb W0)) =
        ∑ j, Classical.epsilon (fun a : PadicAlgCl J.p => (a : ℂ_[J.p]) = V g j i) • (b j : ArtinGalois.Fam.AmbientWeightTensorSpace (ArtinGalois.Fam.WFb W0))

theorem range_of_fits {J : ArtinGalois.Fam.Base} {B : Base J.p} (h : FitsZ B) :
    ∀ z : ℂ_[J.p], z ∈ B.ι.range ↔ ∃ x : PadicAlgCl J.p, z = x := by
  intro z
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨J.iC.symm y, ?_⟩
    have := h.ι (J.iC.symm y)
    rw [RingEquiv.apply_symm_apply] at this
    exact this
  · rintro ⟨x, rfl⟩
    exact ⟨J.iC x, h.ι x⟩

theorem odd_N {J : ArtinGalois.Fam.Base} (D : ArtinGalois.Fam.Datum J) : Odd D.N := by
  show Odd J.p
  rw [J.hp]; exact odd_two_mul_add_one J.b

theorem isO_coefficientRing {J : ArtinGalois.Fam.Base} (c : ArtinGalois.Fam.Coef J) : IsO (CoefficientSubring c) := by
  have := c.fin
  refine ⟨c.Ep.map (IsScalarTower.toAlgHom ℚ_[J.p] (PadicAlgCl J.p) ℂ_[J.p]),
    LinearEquiv.finiteDimensional (IntermediateField.equivMap c.Ep _).toLinearEquiv, ?_⟩
  intro x
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hb : a ∈ c.Ep ∧ Valued.v a ≤ 1 := ha
    refine ⟨⟨a, hb.1, rfl⟩, ?_⟩
    have h2 : Valued.v a ≤ 1 := hb.2
    rw [PadicAlgCl.valuation_def] at h2
    have h3 : ‖a‖ ≤ 1 := by exact_mod_cast h2
    calc ‖algebraMap (PadicAlgCl J.p) ℂ_[J.p] a‖ = ‖a‖ := PadicComplex.norm_extends J.p a
      _ ≤ 1 := h3
  · rintro ⟨⟨a, ha, rfl⟩, hn⟩
    refine ⟨a, ?_, rfl⟩
    suffices hb : a ∈ c.Ep ∧ Valued.v a ≤ 1 from hb
    refine ⟨ha, ?_⟩
    have h3 : ‖a‖ ≤ 1 := by
      have := PadicComplex.norm_extends J.p a
      rw [← this]; exact hn
    rw [PadicAlgCl.valuation_def]
    exact_mod_cast h3

theorem latFM_of_latD2_of_latIso (h1 : CoefficientLatticeBasisExists) (h2 : LatIso) : ArtinGalois.ZZ.CommensurableLatticeOfWeights := by
  unfold ArtinGalois.ZZ.CommensurableLatticeOfWeights ArtinGalois.ZZ.CommensurableTensorLatticeExists
  intro hEx hW J B D c W0 hF
  obtain ⟨nd, b, V0, hlat, hact⟩ := h1 J B D c W0 hF
  let Λ : WeightsAndLatticeBasis B c W0 := ⟨kB J D, nd, b, V0, hlat, hact, fun n χ φ π hf hm ho => hW J D n χ φ π hf hm ho⟩
  refine ⟨Λ, ?_⟩
  intro F res hres hle
  have hB := range_of_fits hF
  have hodd := odd_N D
  have hO := isO_coefficientRing c
  obtain ⟨-, h⟩ := hEx J.p B hB D.K D.N Λ.k (CoefficientSubring c) hodd hO Λ.lat.1 (fun _ _ _ _ _ _ => rfl)
  obtain ⟨l, h, g, nd', V, hV, hL⟩ := h F res hres hle
  obtain ⟨e, M, M', hM, hMM, hMM', hint⟩ := h2 J.p B D.K D.N Λ.k (CoefficientSubring c) Λ.nd nd' Λ.V V hB hodd hO Λ.lat hV
  exact ⟨l, h, g, nd', e, V, M, M', hV, hL, hM, hMM, hMM', hint⟩

end ArtinGalois.CoefficientLatticeShape
