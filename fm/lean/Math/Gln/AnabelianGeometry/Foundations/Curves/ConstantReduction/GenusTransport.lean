import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.RiemannRochGenus

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.B.UnivA PadicSections.B.UnivB PadicSections.B.UnivC IntermediateField

theorem isGenus_of_ringEquiv {K F K' F' : Type} [Field K] [Field F] [Algebra K F]
    [Field K'] [Field F'] [Algebra K' F']
    (eK : K ≃+* K') (eF : F ≃+* F') (h : ∀ c, eF (algebraMap K F c) = algebraMap K' F' (eK c))
    {g : ℤ} (hg : IsGenus K F g) : IsGenus K' F' g := by
  have hc : ∀ (D : HDiv K F) (r : K) (m : LSp D),
      lequiv eK eF h D (r • m) = eK r • lequiv eK eF h D m :=
    fun D r m => Subtype.ext (ringEquiv_map_smul_of_algebraMap_comm eK eF h r (m : F))
  let σ := Equiv.ofBijective (pmap eK eF h) ⟨pmap_inj eK eF h, pmap_surj eK eF h⟩
  constructor
  · intro D'
    set D := D'.mapDomain σ.symm
    have hD : D.mapDomain (pmap eK eF h) = D' := by
      have : (pmap eK eF h) = σ := rfl
      rw [this, ← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    obtain ⟨hfin, hle⟩ := hg.1 D
    rw [← hD]
    have := hfin
    refine ⟨finite_semi eK (lequiv eK eF h D) (hc D), ?_⟩
    rw [deg_map, ← finrank_semi eK (lequiv eK eF h D) (hc D)]; exact hle
  · obtain ⟨D, hD⟩ := hg.2
    exact ⟨D.mapDomain (pmap eK eF h), by rw [deg_map, ← finrank_semi eK (lequiv eK eF h D) (hc D)]; exact hD⟩

variable {k Om : Type} [Field k] [Field Om] [Algebra k Om] {O : ValuationSubring Om}

def ConstantsEquivResidueField (hkO : ∀ c : k, algebraMap k Om c ∈ O)
    (hsurj : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b) : k ≃+* IsLocalRing.ResidueField O :=
  RingEquiv.ofBijective ((IsLocalRing.residue O).comp
    ((algebraMap k Om).codRestrict O.toSubring hkO))
    ⟨RingHom.injective _, fun b => by
      obtain ⟨c, h, hb⟩ := hsurj b
      exact ⟨c, hb⟩⟩

theorem constantsEquivResidueField_apply (hkO : ∀ c : k, algebraMap k Om c ∈ O)
    (hsurj : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b) (c : k) :
    ConstantsEquivResidueField hkO hsurj c = IsLocalRing.residue O ⟨_, hkO c⟩ := rfl

variable {L : Type} [Field L] [Algebra k L] [Algebra (IsLocalRing.ResidueField O) L]

theorem range_algebraMap_residueField_eq (hkO : ∀ c : k, algebraMap k Om c ∈ O)
    (hsurj : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    (hres : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c) :
    Set.range (algebraMap (IsLocalRing.ResidueField O) L) = Set.range (algebraMap k L) := by
  ext y
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨c, h, rfl⟩ := hsurj b
    exact ⟨c, (hres c h).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, hres c (hkO c)⟩

theorem isFunField_residueField (hkO : ∀ c : k, algebraMap k Om c ∈ O)
    (hsurj : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    (hres : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c)
    (hL : IsFunField k L) : IsFunField (IsLocalRing.ResidueField O) L :=
  isFunField_transfer (ConstantsEquivResidueField hkO hsurj) (RingEquiv.refl L)
    (fun c => (hres c (hkO c)).symm) hL

theorem isGenus_residueField (hkO : ∀ c : k, algebraMap k Om c ∈ O)
    (hsurj : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    (hres : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c)
    {g : ℤ} (hg : IsGenus k L g) : IsGenus (IsLocalRing.ResidueField O) L g :=
  isGenus_of_ringEquiv (ConstantsEquivResidueField hkO hsurj) (RingEquiv.refl L)
    (fun c => (hres c (hkO c)).symm) hg

theorem transcendental_residueField (hkO : ∀ c : k, algebraMap k Om c ∈ O)
    (hsurj : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    (hres : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c)
    {x : L} (hx : Transcendental k x) : Transcendental (IsLocalRing.ResidueField O) x := by
  refine Transcendental.of_ringHom_of_comp_eq (f := (ConstantsEquivResidueField hkO hsurj).symm.toRingHom)
    (g := RingHom.id L) hx (ConstantsEquivResidueField hkO hsurj).symm.injective ?_
  ext b
  obtain ⟨c, rfl⟩ := (ConstantsEquivResidueField hkO hsurj).surjective b
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
  rw [constantsEquivResidueField_apply, hres, ← constantsEquivResidueField_apply hkO hsurj c]
  simp

theorem finrank_adjoin_residueField_eq (hkO : ∀ c : k, algebraMap k Om c ∈ O)
    (hsurj : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    (hres : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c)
    (x : L) :
    Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({x} : Set L)) L =
      Module.finrank (IntermediateField.adjoin k ({x} : Set L)) L := by
  have hs : (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({x} : Set L)).toSubfield =
      (IntermediateField.adjoin k ({x} : Set L)).toSubfield := by
    rw [adjoin_toSubfield, adjoin_toSubfield, range_algebraMap_residueField_eq hkO hsurj hres]
  let e := RingEquiv.subfieldCongr hs
  exact finrank_semi e (AddEquiv.refl L) (fun r m => rfl)

end G
end PadicSections
