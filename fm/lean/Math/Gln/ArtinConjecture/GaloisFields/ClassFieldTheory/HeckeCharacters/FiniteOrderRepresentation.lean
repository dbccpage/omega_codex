import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.Defs
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.F8B_hk3
open NumberField Topology
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open LocalCorrespondence (lf)

section gen
variable {p : ℕ} [Fact p.Prime]

theorem rank_one_semisimple (F : Fld) (ρ : Rep p 1) : RegularReciprocity.St.IsSemisimpleOver F ρ := by
  intro V _
  have hs : IsSimpleModule (Ql p) (Fin 1 → Ql p) := by
    rw [isSimpleModule_iff_finrank_eq_one]; simp
  rcases hs.eq_bot_or_eq_top V with h | h
  · refine ⟨⊤, fun g _ v _ => Submodule.mem_top, ?_⟩
    rw [h]; exact isCompl_bot_top
  · refine ⟨⊥, fun g _ v hv => ?_, ?_⟩
    · rw [Submodule.mem_bot] at hv ⊢; rw [hv]; simp
    · rw [h]; exact isCompl_top_bot

def dt (ρ : Rep p 1) (g : AbsGaloisRat) : Ql p := (ρ g).val.det

theorem det_eq_entry_rank_one (ρ : Rep p 1) (g : AbsGaloisRat) : dt ρ g = (ρ g).val 0 0 := by
  simp [dt]

def etaOf (ι : Ql p ≃+* ℂ) (K : Fld) (ρ : Rep p 1) (hρ : DworkFamily.St.IsRep K ρ) : Gal K →* ℂˣ where
  toFun g := Units.map ι.toRingHom.toMonoidHom (Matrix.GeneralLinearGroup.det (ρ g))
  map_one' := by
    have h1 : ρ 1 = 1 := by
      have := hρ.1 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
      rw [mul_one] at this
      exact (mul_eq_left.mp this.symm)
    simp [h1]
  map_mul' a b := by
    simp [hρ.1 a.1 a.2 b.1 b.2]

theorem etaOf_val (ι : Ql p ≃+* ℂ) (K : Fld) (ρ : Rep p 1) (hρ : DworkFamily.St.IsRep K ρ) (g : AbsGaloisRat) (hg : g ∈ Gal K) :
    ((etaOf ι K ρ hρ ⟨g, hg⟩ : ℂˣ) : ℂ) = ι ((ρ g).val 0 0) := by
  simp [etaOf]

end gen

section gen2
variable {p : ℕ} [Fact p.Prime]

theorem etaOf_ker_open (ι : Ql p ≃+* ℂ) (K : Fld) (ρ : Rep p 1) (hρ : DworkFamily.St.IsRep K ρ)
    (hf : ∃ m, 0 < m ∧ ∀ g ∈ Gal K, ρ g ^ m = 1) : IsOpen ((etaOf ι K ρ hρ).ker : Set (Gal K)) := by
  obtain ⟨m, hm, hfm⟩ := hf
  set f : Gal K → Ql p := fun g => (ρ g.1).val.det with hfdef
  have hfc : Continuous f := by
    have := (continuousOn_iff_continuous_domRestrict.mp hρ.2)
    exact this.matrix_det
  have hpow : ∀ g, f g ^ m = 1 := by
    intro g
    have h0 : ((ρ g.1 ^ m).val).det = 1 := by rw [hfm g.1 g.2]; simp
    rwa [Units.val_pow_eq_pow_val, Matrix.det_pow] at h0
  have hT : ({z : Ql p | z ^ m = 1 ∧ z ≠ 1} : Set (Ql p)).Finite := by
    refine (Polynomial.nthRoots m (1 : Ql p)).toFinset.finite_toSet.subset ?_
    intro z hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_nthRoots hm).2 hz.1
  have hker : ((etaOf ι K ρ hρ).ker : Set (Gal K)) = (f ⁻¹' {z | z ^ m = 1 ∧ z ≠ 1})ᶜ := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_compl_iff, Set.mem_preimage, Set.mem_setOf_eq, not_and,
      not_not]
    constructor
    · intro h _
      have h2 := congrArg (fun u : ℂˣ => (u : ℂ)) h
      simp only [etaOf, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_map, Units.val_one] at h2
      have : (ρ g.1).val.det = 1 := by
        have h3 : ι ((Matrix.GeneralLinearGroup.det (ρ g.1) : (Ql p)ˣ) : Ql p) = ι 1 := by simpa using h2
        simpa using ι.injective h3
      exact this
    · intro h
      have h1 : f g = 1 := h (hpow g)
      ext
      simp only [etaOf, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_map, Units.val_one]
      have : (ρ g.1).val.det = 1 := h1
      simpa [Matrix.det_fin_one] using this
  rw [hker, isOpen_compl_iff]
  exact hT.isClosed.preimage hfc

def rhoOf (ι : Ql p ≃+* ℂ) {K : Fld} (η : Gal K →* ℂˣ) : Rep p 1 := fun g =>
  if h : g ∈ Gal K then
    Units.map (Matrix.scalar (Fin 1) : Ql p →+* Matrix (Fin 1) (Fin 1) (Ql p)).toMonoidHom
      (Units.map ι.symm.toRingHom.toMonoidHom (η ⟨g, h⟩))
  else 1

theorem rhoOf_pos (ι : Ql p ≃+* ℂ) {K : Fld} (η : Gal K →* ℂˣ) (g : Gal K) :
    rhoOf ι η g.1 = Units.map (Matrix.scalar (Fin 1) : Ql p →+* Matrix (Fin 1) (Fin 1) (Ql p)).toMonoidHom
      (Units.map ι.symm.toRingHom.toMonoidHom (η g)) := by
  simp [rhoOf, g.2]

theorem rhoOf_val (ι : Ql p ≃+* ℂ) {K : Fld} (η : Gal K →* ℂˣ) (g : AbsGaloisRat) (hg : g ∈ Gal K) :
    ι ((rhoOf ι η g).val 0 0) = (η ⟨g, hg⟩ : ℂ) := by
  rw [rhoOf_pos ι η ⟨g, hg⟩]
  simp

theorem rhoOf_rep (ι : Ql p ≃+* ℂ) {K : Fld} (η : Gal K →* ℂˣ) (hk : IsOpen (η.ker : Set (Gal K))) :
    DworkFamily.St.IsRep K (rhoOf ι η) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · have := rhoOf_pos ι η (⟨a, ha⟩ * ⟨b, hb⟩)
    simp only [map_mul] at this
    rw [show a * b = ((⟨a, ha⟩ * ⟨b, hb⟩ : Gal K) : AbsGaloisRat) from rfl, this, rhoOf_pos ι η ⟨a, ha⟩, rhoOf_pos ι η ⟨b, hb⟩]
  · rw [continuousOn_iff_continuous_domRestrict]
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨(fun y => x⁻¹ * y) ⁻¹' (η.ker : Set (Gal K)), hk.preimage (continuous_const_mul _), by simp, ?_⟩
    intro y hy
    simp only [Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv] at hy
    have hxy : η y = η x := by
      have := congrArg (fun u => η x * u) hy
      have h2 : η x = η y := by simpa using this.symm
      exact h2.symm
    simp only [Set.domRestrict_apply]
    rw [rhoOf_pos ι η y, rhoOf_pos ι η x, hxy]

theorem rhoOf_fin (ι : Ql p ≃+* ℂ) {K : Fld} (η : Gal K →* ℂˣ) (hm : ∃ m, 0 < m ∧ ∀ g, η g ^ m = 1) :
    ∃ m, 0 < m ∧ ∀ g ∈ Gal K, rhoOf ι η g ^ m = 1 := by
  obtain ⟨m, hm, h⟩ := hm
  refine ⟨m, hm, fun g hg => ?_⟩
  rw [rhoOf_pos ι η ⟨g, hg⟩, ← map_pow, ← map_pow, h]
  simp
end gen2
end ArtinGaloisProofs.F8B_hk3
