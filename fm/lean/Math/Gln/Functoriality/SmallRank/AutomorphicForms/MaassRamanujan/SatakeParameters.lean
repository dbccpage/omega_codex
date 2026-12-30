import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k] {n : ℕ}
theorem sat_of_hecke {π : Cusp k (Fin n)} {v : Pl k} {α : Fin n → ℂ} (h : HeckeM (π.loc v) α) : sat (π.loc v) = ms α := by
  have ex : ∃ t, ∃ α, HeckeM (π.loc v) α ∧ t = ms α := ⟨_, α, h, rfl⟩
  obtain ⟨β, hβ, e⟩ := Classical.epsilon_spec ex
  exact e.trans (RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM hβ h)
theorem one_lt_q (v : Pl k) : (1 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
theorem norm_q (v : Pl k) (z : ℂ) : ‖((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z)‖ = (SymplecticTransfer.qv v : ℝ) ^ (-z.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [one_lt_q v])]; simp
theorem nu_inv (x : Pt) (z : ℂ) : (nu x z)⁻¹ = nu x (-z) := by
  ext a
  simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, WeilDeligneTheory.E.coe_normQuasicharacter]
  rw [← Complex.cpow_neg]; congr 1; ring
theorem nu_zero (x : Pt) : nu x 0 = 1 := by
  ext a
  simp [WeilDeligneTheory.E.coe_normQuasicharacter]
theorem re_small {v : Pl k} {z : ℂ} (h1 : ‖((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z)‖ ^ 2 < SymplecticTransfer.qv v)
    (h2 : ‖(((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z))⁻¹‖ ^ 2 < SymplecticTransfer.qv v) : |z.re| < 1 / 2 := by
  have q1 := one_lt_q v
  have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith
  rw [norm_inv, norm_q] at h2
  rw [norm_q] at h1
  have e1 : ((SymplecticTransfer.qv v : ℝ) ^ (-z.re)) ^ 2 = (SymplecticTransfer.qv v : ℝ) ^ (-z.re * 2) := by
    rw [Real.rpow_mul q0.le]; norm_cast
  have e2 : (((SymplecticTransfer.qv v : ℝ) ^ (-z.re))⁻¹) ^ 2 = (SymplecticTransfer.qv v : ℝ) ^ (z.re * 2) := by
    rw [← Real.rpow_neg q0.le, neg_neg, Real.rpow_mul q0.le]; norm_cast
  rw [e1] at h1
  rw [e2] at h2
  have a1 := (Real.rpow_lt_rpow_left_iff q1).1 (h1.trans_eq (Real.rpow_one _).symm)
  have a2 := (Real.rpow_lt_rpow_left_iff q1).1 (h2.trans_eq (Real.rpow_one _).symm)
  rw [abs_lt]; constructor <;> linarith
theorem sat_dual (G : BaseChangeAndInduction.Glob) (E : BaseChangeAndInduction.LocalExponentBounds) {π : Cusp k (Fin n)} (hn : 0 < n) (u : π.Unitary) {v : Pl k} (s : (π.loc v).Sph) :
    (π.dual.loc v).Sph ∧ sat (π.dual.loc v) = (sat (π.loc v)).map (·⁻¹) := by
  obtain ⟨-, -, -, d, -, hd, -, -, -, hs, -, -, -⟩ := G k n π v hn
  obtain ⟨-, Z, hZ, hp⟩ := hs s
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hz, -, -⟩ := G k n π.dual v hn
  obtain ⟨b, -⟩ := (E k n π v hn u).1 s
  have sm : ∀ z ∈ Z, |z.re| < 1 / 2 := fun z hzZ => by
    have m : ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z) ∈ sat (π.loc v) := by
      rw [hZ]; exact Multiset.mem_map_of_mem _ hzZ
    exact re_small (b _ m).1 (b _ m).2
  have dp : 0 < dm (localComponentClass π v) := by rw [d]; exact hn
  have e : supp (localComponentClass π.dual v) = (Z.map Neg.neg).map fun z => ch (nu _ z) := by
    rw [hd, support_classDual dp, hp, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp]
    rw [classDual_character, nu_inv]
  have sp : ∀ z ∈ Z.map Neg.neg, ∀ z' ∈ Z.map Neg.neg, |(z - z').re| < 1 := fun z hz1 z' hz2 => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz1
    obtain ⟨b', hb, rfl⟩ := Multiset.mem_map.1 hz2
    have := abs_lt.1 (sm a ha)
    have := abs_lt.1 (sm b' hb)
    simp only [Complex.sub_re, Complex.neg_re]
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨s', e'⟩ := hz _ e sp
  refine ⟨s', e'.trans ?_⟩
  rw [hZ, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp, neg_neg]
  rw [Complex.cpow_neg, inv_inv]
theorem nu_unit (x : Pt) (hq : 0 < x.q) {z : ℂ} (h : z.re = 0) (a) : ‖(nu x z a : ℂ)‖ = 1 := by
  rw [WeilDeligneTheory.E.coe_normQuasicharacter, Complex.norm_natCast_cpow_of_pos hq]
  simp [h]
theorem unitarySupport_of_satake_norm_one (G : BaseChangeAndInduction.Glob) {π : Cusp k (Fin n)} (hn : 0 < n) {v : Pl k} (s : (π.loc v).Sph) (h : ∀ α ∈ sat (π.loc v), ‖α‖ = 1) :
    AllUnitaryChars (supp (localComponentClass π v)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -, -, -⟩ := G k n π v hn
  obtain ⟨-, Z, hZ, hp⟩ := hs s
  intro c hc
  rw [hp] at hc
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hc
  have m : ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z) ∈ sat (π.loc v) := by
    rw [hZ]; exact Multiset.mem_map_of_mem (fun z => ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z)) hz
  have h1 := h _ m
  rw [norm_q] at h1
  have hr : z.re = 0 := by
    rcases lt_trichotomy z.re 0 with h2 | h2 | h2
    · exact absurd h1 (Real.one_lt_rpow (one_lt_q v) (by linarith)).ne'
    · exact h2
    · exact absurd h1 (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_q v) (by linarith)).ne
  refine ⟨nu _ z, WeilDeligneTheory.E.continuous_normQuasicharacter z, nu_unit _ ?_ hr, rfl⟩
  rw [residueCard_eq_absNorm₇]; exact Nat.zero_lt_of_lt (one_lt_absNorm v)
theorem unitarySupport_isobaric_of_satake_norm_one (G : BaseChangeAndInduction.Glob) {Y : Isob k} {v : Pl k} (s : SphI Y v) (h : ∀ α ∈ satI Y v, ‖α‖ = 1) : AllUnitaryChars (isobaricSupport Y v) := by
  intro c hc
  obtain ⟨ρ, hρ, hm⟩ := Multiset.mem_bind.1 hc
  exact unitarySupport_of_satake_norm_one G ρ.2 (s ρ hρ) (fun α ha => h α (Multiset.mem_bind.2 ⟨ρ, hρ, ha⟩)) c hm
theorem localClass_hecke_one_eq_nu_zero (v : Pl k) [Fact CharCusp] : localComponentClass (Hecke.one k).cusp v = ch (nu _ 0) := by
  have i : AutomorphicRepresentationsGL.IsIsomorphicRep ((Hecke.one k).cusp.loc v) (LocalCoefficients.chr (ptV k v) (lch (Hecke.one k) v)) :=
    AutomorphicRepresentationsGL.Lc.RIso.symm ((LocalCoefficients.locF_holds _ _ _ v).2.2.1 _ ((Hecke.one k).isLoc v))
  have e : lch (Hecke.one k) v = nu _ 0 := by
    rw [nu_zero]; ext a
    exact congrArg Units.val (Hecke.loc_apply _ _ _)
  rw [← e]; exact LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i
theorem one_sat (G : BaseChangeAndInduction.Glob) [Fact CharCusp] (v : Pl k) : ((Hecke.one k).cusp.loc v).Sph ∧ sat ((Hecke.one k).cusp.loc v) = {1} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hz, -, -⟩ := G k 1 (Hecke.one k).cusp v one_pos
  have e : supp (localComponentClass (Hecke.one k).cusp v) = ({0} : Multiset ℂ).map fun z => ch (nu _ z) := by
    rw [localClass_hecke_one_eq_nu_zero, (cuspidal_charClass (WeilDeligneTheory.E.continuous_normQuasicharacter 0)).supp]; rfl
  obtain ⟨s, e'⟩ := hz _ e (by simp)
  exact ⟨s, e'.trans (by simp)⟩
theorem one_unit [Fact CharCusp] : (Hecke.one k).cusp.Unitary := Hecke.unitary_of _ (by simp [Hecke.one])
theorem isIsobaricTensorPower_zero (G : BaseChangeAndInduction.Glob) [Fact CharCusp] (π : Cusp k (Fin 2)) [IsCMField k] : IsIsobaricTensorPower π 0 (oneI k) := by
  refine ⟨?_, by simp [rank, oneI], fun v _ _ => ⟨?_, ?_⟩⟩
  · intro ρ h; rw [oneI, Multiset.mem_singleton] at h; subst h; exact one_unit
  · intro ρ h; rw [oneI, Multiset.mem_singleton] at h; subst h; exact (one_sat G v).1
  · simp only [satI, oneI, Multiset.singleton_bind, multisetTensorPow]; exact (one_sat G v).2
end AutomorphicTensorProduct
