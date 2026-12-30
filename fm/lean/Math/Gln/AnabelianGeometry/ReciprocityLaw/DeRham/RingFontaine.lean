import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.RingConstruction
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Fontaine
open MainClauses.ArithmeticGeometry.Ring (laws crisPlus)

variable (p : ℕ) [Fact p.Prime]

def gal : LocalGroup p →* (PadicHodge.BdRPlus p ≃ₐ[ℚ_[p]] PadicHodge.BdRPlus p) :=
  toAlgAut PadicHodge.σDp PadicHodge.G.σDp_one PadicHodge.G.σDp_mul PadicHodge.G.galois_padicToBdRPlus

def t : PadicHodge.BdRPlus p := crisPlus p (PadicHodge.tC p)

theorem ker_theta : RingHom.ker (PadicHodge.thD p) = Ideal.span {t p} := (laws p).deRham.2.2.2.2.1

theorem theta_eq_zero (b : PadicHodge.BdRPlus p) : PadicHodge.thD p b = 0 ↔ t p ∣ b := by
  rw [← Ideal.mem_span_singleton, ← ker_theta, RingHom.mem_ker]

theorem associated : Associated (PadicHodge.G.xiBdRPlus p) (t p) :=
  associated_of_dvd_dvd ((PadicHodge.G.thetaBdR_eq_zero_iff_xi_dvd _).1 ((theta_eq_zero p _).2 dvd_rfl))
    ((theta_eq_zero p _).1 PadicHodge.G.thetaBdR_xi)

theorem gal_crisPlus (g : LocalGroup p) (z : PadicHodge.Acris p) :
    PadicHodge.σDp g (crisPlus p z) = crisPlus p (PadicHodge.extA (PadicHodge.good_σ g) z) := by
  have := (laws p).deRham.2.2.1
  have h : PadicHodge.σB g (algebraMap (PadicHodge.Acris p) (PadicHodge.Bcris p) z) =
      algebraMap _ _ (PadicHodge.extA (PadicHodge.good_σ g) z) := by
    rw [PadicHodge.σB, PadicHodge.extB, AlgHom.coe_mk, IsLocalization.map_eq]
  have h' := MainClauses.ArithmeticGeometry.Ring.LawsAux.crisToDeRham_act g (algebraMap (PadicHodge.Acris p) (PadicHodge.Bcris p) z)
  rw [h, (laws p).toDeRham_cris.1, (laws p).toDeRham_cris.1] at h'
  exact IsFractionRing.injective (PadicHodge.BdRPlus p) (PadicHodge.BdR p) (h'.trans (PadicHodge.W.sD_d g _)).symm

theorem gal_t (g : LocalGroup p) : PadicHodge.σDp g (t p) = cyclotomic g • t p := by
  rw [t, gal_crisPlus, (laws p).act_t, map_mul, MainClauses.ArithmeticGeometry.Ring.CrystallineB.plus_alg, ← PadicHodge.G.qD_eq_aD_algebraMap]
  rfl

theorem isLattice : IsLattice (gal p) (PadicHodge.G.thA (p := p)) (t p) (PadicHodge.aD p).range where
  t_ne_zero := (associated p).ne_zero_iff.1 PadicHodge.G.xB_ne_zero
  θ_gal := PadicHodge.G.thetaBdR_galois
  θ_eq_zero := theta_eq_zero p
  gal_t := gal_t p
  algebraMap_mem c := ⟨_, (PadicHodge.G.qD_eq_aD_algebraMap c).symm⟩
  gal_mem := by
    rintro g _ ⟨a, rfl⟩
    exact ⟨_, (PadicHodge.G.galois_ainfToBdRPlus g a).symm⟩
  norm_θ_le := by
    rintro _ ⟨a, rfl⟩
    exact (congrArg norm (PadicHodge.G.thetaBdR_ainfToBdRPlus a)).trans_le ((PadicHodge.mem_padicComplexInt_iff_norm_le_one₃ _).1 (PadicHodge.θ p a).2)
  exists_θ_eq z hz := by
    obtain ⟨a, ha⟩ := PadicHodge.θ_surj (p := p) ⟨z, (PadicHodge.mem_padicComplexInt_iff_norm_le_one₃ z).2 hz⟩
    exact ⟨_, ⟨a, rfl⟩, (PadicHodge.G.thetaBdR_ainfToBdRPlus a).trans (congrArg Subtype.val ha)⟩
  generator := by
    refine ⟨PadicHodge.G.xiBdRPlus p, ⟨_, rfl⟩, associated p, ?_⟩
    rintro _ ⟨a, rfl⟩ h
    obtain ⟨a', rfl⟩ := PadicHodge.G.xi_dvd_of_xi_dvd_ainfToBdRPlus ((PadicHodge.G.thetaBdR_eq_zero_iff_xi_dvd _).1 h)
    exact ⟨_, ⟨a', rfl⟩, map_mul _ _ _⟩

theorem exists_deRhamRing : ∃ P : DeRhamRing p, ∀ (L : Type) [Field L] (n : ℕ)
    (r : GaloisGroup L →* GL (Fin n) (PadicAlgCl p)),
    IsDeRhamEverywhere P (fun σ => (r σ).val) ↔ FontaineMazurTheory.IsDeRham r := by
  obtain ⟨-, v, f, j, -, -, tie, -⟩ := MainClauses.ArithmeticGeometry.Ring.periodRingsComparison_holds p
  have := PadicHodge.G.D_loc (p := p)
  have const (c : ℤ_[p]) : f (algebraMap (PadicHodge.BdRPlus p) (PadicHodge.BdR p) (PadicHodge.G.qD p c)) =
      PeriodRingTheory.toB p _ (PeriodRingTheory.qp p (PeriodRingTheory.AlgClosureIntegers ℤ_[p] ℚ_[p]) c) := by
    rw [PadicHodge.G.qD_eq_aD_algebraMap, tie.base, PeriodRingTheory.qp_coe_eq_zp]
    exact congrArg (fun a => PeriodRingTheory.toB p _ (PeriodRingTheory.iota p (PeriodRingTheory.AlgClosureIntegers ℤ_[p] ℚ_[p]) a))
      (PadicHodge.wittVector_map_padicInt v.toRingHom c)
  obtain ⟨P, hP⟩ := (isLattice p).exists_deRhamRing (F₀ := PadicHodge.BdR p) (F := FontaineMazurTheory.DeRhamPeriods p)
    (ker_theta p ▸ (laws p).deRham.2.1) (laws p).deRham.2.2.1
    (IsLocalization.Away.of_associated (associated p)) (fun g => (PadicHodge.σD g).toRingHom) PadicHodge.W.sD_d f const
    (fun g => PeriodRingTheory.IsLift p (PeriodRingTheory.AlgClosureIntegers ℤ_[p] ℚ_[p]) (MulSemiringAction.toRingHom _ _ g)) tie.act
  exact ⟨P, fun L _ n r => hP L n _⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Fontaine
