import Gln.ArtinConjecture.GaloisFields.Families.Patching.LevelProperties
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
set_option autoImplicit false
open NumberField Filter Matrix ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z ArtinGalois.ZZ
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor BasicWeightData Cx RamifiedHeckeFunction LevelWeightDiamondAlgebra aFree Arith)
open scoped Classical
noncomputable section
namespace ArtinGalois.FamilyLevelPatching

theorem isO_coefficientRing_of_coef {J : ArtinGalois.Fam.Base} (c : Coef J) : IsO (CoefficientSubring c) := by
  have := c.fin
  refine ⟨c.Ep.map (IsScalarTower.toAlgHom ℚ_[J.p] (PadicAlgCl J.p) ℂ_[J.p]),
    LinearEquiv.finiteDimensional (IntermediateField.equivMap c.Ep _).toLinearEquiv, fun x => ?_⟩
  simp only [CoefficientSubring, Subring.mem_map, IntermediateField.mem_map, ArtinGalois.Fam.Oof, Subring.mem_inf,
    IsScalarTower.coe_toAlgHom']
  constructor
  · rintro ⟨y, ⟨hy, hv⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    have h1 : ‖y‖ ≤ 1 := by
      have : Valued.v y ≤ 1 := hv
      rw [PadicAlgCl.valuation_def] at this
      exact_mod_cast this
    rw [← PadicComplex.coe_eq, PadicComplex.norm_extends]; exact h1
  · rintro ⟨⟨y, hy, rfl⟩, hn⟩
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    rw [← PadicComplex.coe_eq, PadicComplex.norm_extends] at hn
    show Valued.v y ≤ 1
    rw [PadicAlgCl.valuation_def]
    exact_mod_cast hn

theorem P_sub {J : ArtinGalois.Fam.Base} (D : Datum J) : D.P ⊆ (D.S0 : Set (RamanujanSelberg.Pl D.F)) := by
  intro v hv
  unfold ArtinGalois.Fam.Datum.P at hv
  split_ifs at hv with h
  · obtain ⟨w, ⟨P1, -, h1w, h1v⟩, -, ⟨P2, -, h2w, h2v⟩⟩ := hv
    apply D.hS0
    have a2 : ((J.p : ℕ) : DworkFamily.St.Zb) ∈ P2 := by
      have := D.hvv; rw [← h2v] at this; simpa [Ideal.under, Ideal.mem_comap] using this
    have a1 : ((J.p : ℕ) : DworkFamily.St.Zb) ∈ P1 := by
      have : ((J.p : ℕ) : 𝓞 D.kF) ∈ w.asIdeal := by
        rw [← h2w]; simpa [Ideal.under, Ideal.mem_comap] using a2
      rw [← h1w] at this; simpa [Ideal.under, Ideal.mem_comap] using this
    rw [← h1v]; simpa [Ideal.under, Ideal.mem_comap] using a1
  · exact hv.elim

def liftE {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {n : ℕ} {R : Type} [CommRing R] (e : LevelWeightDiamondAlgebra D c n →+* R)
    (hs : Function.Surjective e) (hk : RingHom.ker e = aFree D c n n) (g : LevelWeightDiamondAlgebra D c n →+* ℂ_[J.p])
    (hg : aFree D c n n ≤ RingHom.ker g) : R →+* ℂ_[J.p] :=
  (Ideal.Quotient.lift (RingHom.ker e) g (fun a ha => by rw [hk] at ha; exact hg ha)).comp
    (RingHom.quotientKerEquivOfSurjective hs).symm.toRingHom

theorem liftE_apply {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {n : ℕ} {R : Type} [CommRing R]
    (e : LevelWeightDiamondAlgebra D c n →+* R) (hs : Function.Surjective e) (hk : RingHom.ker e = aFree D c n n) (g : LevelWeightDiamondAlgebra D c n →+* ℂ_[J.p])
    (hg : aFree D c n n ≤ RingHom.ker g) (s : LevelWeightDiamondAlgebra D c n) : liftE e hs hk g hg (e s) = g s := by
  have h : (RingHom.quotientKerEquivOfSurjective hs).symm (e s) = Ideal.Quotient.mk _ s := by
    rw [RingEquiv.symm_apply_eq]; rfl
  simp only [liftE, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h]
  exact Ideal.Quotient.lift_mk _ _ _

theorem dn_pow {J : ArtinGalois.Fam.Base} {D : Datum J} {n : ℕ} (d : ArtinGalois.Fam.DiamondGroupModPow D n) : d ^ (J.p ^ n) = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  simp [toAdd_pow]

theorem liftD_one {J : ArtinGalois.Fam.Base} {D : Datum J} {n : ℕ} : ArtinGalois.Fam.diamondRepresentativeLift (1 : ArtinGalois.Fam.DiamondGroupModPow D n) = 1 := by
  unfold ArtinGalois.Fam.diamondRepresentativeLift
  apply Multiplicative.toAdd.injective
  funext i
  simp

theorem kill {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {n : ℕ} (χ : Arith D) (f : LevelWeightDiamondAlgebra D c n →+* PadicAlgCl J.p)
    (hf : ArtinGalois.Fam.EvS χ n f) (hμ : χ.μ ^ (J.p ^ n) = 1) :
    aFree D c n n ≤ RingHom.ker ((algebraMap (PadicAlgCl J.p) ℂ_[J.p]).comp f) := by
  unfold ArtinGalois.Fam.aFree
  rw [Ideal.span_le]
  rintro x (⟨g, rfl⟩ | ⟨d, rfl⟩)
  · have h1 := hf.1.2.1 (g ^ (J.p ^ n))
    have h2 : (χ.μ (g ^ (J.p ^ n)) : PadicAlgCl J.p) = 1 := by
      rw [map_pow, ← MonoidHom.pow_apply, hμ]; simp
    simp only [RingHom.comp_apply] at h1
    simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, map_sub, map_one]
    erw [h1, h2]; simp
  · have h1 := hf.2 (d ^ (J.p ^ n))
    rw [dn_pow, liftD_one, map_one] at h1
    simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, map_sub, map_one]
    rw [dn_pow] at *
    erw [h1]; simp

set_option maxHeartbeats 800000 in
theorem exists_pow_p {J : ArtinGalois.Fam.Base} {D : Datum J} (c : Coef J) (hS : ArtinGalois.Fam.WeightRingProperties)
    (μ : ArtinGalois.Fam.WeightGroup D →* (PadicAlgCl J.p)ˣ) (hμ : IsOfFinOrder μ) : ∃ a : ℕ, μ ^ (J.p ^ a) = 1 := by
  have h1 := (hS J D c).1
  obtain ⟨r, ⟨φ⟩⟩ := h1
  obtain ⟨k, hk0, hk⟩ := hμ.exists_pow_eq_one
  obtain ⟨a, k', hk', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0.ne' J.p (Nat.Prime.one_lt J.fp.out).ne'
  have hu : IsUnit (k' : ℤ_[J.p]) := by
    by_contra hn
    rw [← Int.cast_natCast, PadicInt.not_isUnit_iff, PadicInt.norm_int_lt_one_iff_dvd] at hn
    exact hk' (by exact_mod_cast hn)
  refine ⟨a, MonoidHom.ext fun w => ?_⟩
  have hw : (φ.symm (Multiplicative.ofAdd (((hu.unit⁻¹ : ℤ_[J.p]ˣ) : ℤ_[J.p]) • Multiplicative.toAdd (φ w)))) ^ k' = w := by
    apply φ.injective
    rw [map_pow, φ.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, ← Nat.cast_smul_eq_nsmul ℤ_[J.p], smul_smul, IsUnit.mul_val_inv, one_smul]
  rw [MonoidHom.pow_apply, ← hw, map_pow, ← pow_mul, mul_comm, ← MonoidHom.pow_apply, hk]
  rfl

theorem triv_ev {J : ArtinGalois.Fam.Base} {D : Datum J} (c : Coef J) (hS : ArtinGalois.Fam.WeightRingProperties) (n : ℕ) :
    ∃ f : LevelWeightDiamondAlgebra D c n →+* PadicAlgCl J.p, aFree D c n n ≤ RingHom.ker ((algebraMap (PadicAlgCl J.p) ℂ_[J.p]).comp f) := by
  obtain ⟨χ, hμ, hδ, -⟩ := (hS J D c).2.2.2.1 1 1 (isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, by simp⟩)
    (isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, by simp⟩)
  have hl : χ.Lev n := fun x => by rw [hδ]; rfl
  obtain ⟨f, hf, -⟩ := (((hS J D c).2.2.1 χ).2 n hl).1
  exact ⟨f, kill χ f hf (by rw [hμ]; ext x; simp)⟩

end ArtinGalois.FamilyLevelPatching
