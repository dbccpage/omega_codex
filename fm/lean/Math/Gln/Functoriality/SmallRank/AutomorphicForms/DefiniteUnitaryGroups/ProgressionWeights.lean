import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.A2
noncomputable section
variable {K : Fld} [NumberField K] {n : ℕ}

def wtU (K : Fld) (n u : ℕ) : (K →+* ℂ) → Fin n → ℤ :=
  fun _ i => ((u : ℤ) - 1) * ((((n - 1) / 2 : ℕ) : ℤ) - (i.val : ℤ))

theorem ap_iff {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {u : ℕ} (hu : 0 < u) (ho : Odd n) :
    PolarisedDeformation.HasArithmeticProgressionWeights π u ↔ π.Wt (wtU K n u) := by
  obtain ⟨m, rfl⟩ := ho
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  have key : ∀ τ, (Finset.univ.val.map fun i : Fin (2 * m + 1) =>
      -(((wtU K (2 * m + 1) u τ i : ℤ) : ℂ) + AutomorphicRepresentationsGL.rhoB (2 * m + 1) i)) = PolarisedDeformation.apM (2 * m + 1) u :=
    fun τ => PolarisedDeformation.kb.univ_map_eq u _ fun i => by
      simp only [wtU, AutomorphicRepresentationsGL.rhoB, hm]; push_cast; ring
  have anti : ∀ τ, Antitone (wtU K (2 * m + 1) u τ) := fun τ a b hab => by
    have : (a.val : ℤ) ≤ b.val := by exact_mod_cast hab
    have h1 : (1 : ℤ) ≤ u := by exact_mod_cast hu
    simp only [wtU, hm]; nlinarith
  exact ⟨fun h τ => ⟨anti τ, (h τ).trans (key τ).symm⟩, fun h τ => (h τ).2.trans (key τ)⟩

theorem wtOk_wtU_of_pos_of_odd {u : ℕ} (hu : 0 < u) (ho : Odd n) : IsDominantConjSelfDualWeight (wtU K n u) := fun φ => by
  obtain ⟨m, rfl⟩ := ho
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  refine ⟨fun a b hab => ?_, fun i => ?_⟩
  · have : (a.val : ℤ) ≤ b.val := by exact_mod_cast hab
    have h1 : (1 : ℤ) ≤ u := by exact_mod_cast hu
    simp only [wtU, hm]; nlinarith
  · have e : ((i.rev).val : ℤ) = 2 * m - i.val := by
      have := Fin.val_rev i
      have h2 := i.2
      omega
    simp only [wtU, hm, e]; ring

theorem pos_u {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {u : ℕ} (hr : PolarisedDeformation.Rg π) (h : PolarisedDeformation.HasArithmeticProgressionWeights π u) : 0 < u := by
  refine Nat.pos_of_ne_zero fun e => ?_
  subst e
  obtain ⟨a, ha⟩ := hr.ra
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have h1 := hr.one
  have h2 := (ha φ).2.symm.trans (h φ)
  have key : ∀ i : Fin n, -(((a φ i : ℤ) : ℂ) + AutomorphicRepresentationsGL.rhoB n i) = 0 := fun i => by
    have : -(((a φ i : ℤ) : ℂ) + AutomorphicRepresentationsGL.rhoB n i) ∈ PolarisedDeformation.apM n 0 := by
      rw [← h2]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, -, e⟩ := Multiset.mem_map.1 this
    simpa using e.symm
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, h1⟩
  have hle := (ha φ).1 (show i0 ≤ i1 from Fin.mk_le_mk.2 (by omega))
  have k0 := key i0
  have k1 := key i1
  simp only [AutomorphicRepresentationsGL.rhoB, i0, i1] at k0 k1
  have e : ((a φ i0 : ℤ) : ℂ) - ((a φ i1 : ℤ) : ℂ) = -1 := by
    simp only [i0, i1]
    push_cast at k0 k1
    linear_combination k1 - k0
  have e' : a φ i0 - a φ i1 = -1 := by exact_mod_cast e
  omega

theorem unramifiedTwist_self (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) {P : Ideal Zb} (hP : P.IsMaximal) : PolarisedDeformation.IsUnramifiedTwistAt π π P :=
  ⟨hP, 0, by rw [BaseChangeAndInduction.nu_zero, BaseChangeAndInduction.tw_one]⟩

theorem hasPrescribedLocalTypes_self (T : Finset (Ideal Zb)) {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {u : ℕ} (hr : PolarisedDeformation.Rg π) (h : PolarisedDeformation.HasArithmeticProgressionWeights π u) :
    HasPrescribedLocalTypes T (wtU K n u) π π where
  conjSelfDual₂ := hr.conjSelfDual₂
  wt := (ap_iff (pos_u hr h) hr.odd).1 h
  inert := fun P hP hs => (hr.gd P hP).resolve_left hs
  ut := fun P hP _ => unramifiedTwist_self π hP
end
end TameTaylorWilesSystems.A2
end
section

open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers

theorem le_of_fieldTower₄ {K K' : Fld} (h : PolarisedDeformation.FieldTower₃ K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => obtain ⟨d, hd⟩ := hs; exact ih.trans hd.2.2.2.1

theorem tower (hFl : PolarisedDeformation.K.Fl) {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (hFd : PolarisedDeformation.Fd K)
    {R : Rep n (Ol l)} (hR : IsRep (Gal K) R) {D : Set (Ideal Zb)} (hD : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K D)
    {P : Ideal Zb} (hP : P.IsMaximal) (hPD : P ∉ D) (f : ℕ) (hf : 0 < f) :
    ∃ K' : Fld, PolarisedDeformation.FieldTower₃ K K' ∧ PolarisedDeformation.Fd K' ∧ FiniteDimensional ℚ K' ∧ K ≤ K' ∧
      (∀ g ∈ Gal K, ∃ h ∈ Gal K', red R h = red R g) ∧ (∀ P' ∈ D, loc K P' ≤ Gal K' ∧ PolarisedDeformation.Spl K' P') ∧
      Ine P ⊓ Gal K ≤ Gal K' ∧ PolarisedDeformation.Spl K' P ∧ GaloisComparison.qq K' P = GaloisComparison.qq K P ^ f := by
  have hfd : FiniteDimensional ℚ K := inferInstance
  obtain ⟨N₀, hN₀, hN₀G, hIN, hqN⟩ := hFl.2.1 K P f hfd hP hf
  haveI := hN₀
  obtain ⟨N₁, hN₁, hker⟩ := AutomorphyLiftingStatement.exists_ker hfd hR
  haveI := hN₁
  obtain ⟨X, hX, hX1, hXn⟩ := CharactersWithLocalConditions.exists_normal (N₁ ⊔ K)
  have hXG : GalOver (PolarisedDeformation.kp K) X := ⟨(subfield_le_self K).trans (le_sup_right.trans hX1), fun g _ h hh => hXn g h hh⟩
  obtain ⟨Bd, hBd⟩ := hD.fin
  obtain ⟨S₀, hS₀D, hS₀inj, hS₀cov⟩ := AutomorphyLiftingStatement.reps (finiteDimensional_realSubfield₂ K) (fun P' => P' ∈ D) Bd
    fun P' h => ⟨hD.max P' h, hBd P' h⟩
  have hPS₀ : P ∉ S₀ := fun h => hPD (hS₀D P h)
  set S := insert P S₀
  have hS : PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) S := by
    refine ⟨fun P' h => ?_, fun P₁ h₁ P₂ h₂ hs => ?_⟩
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact hP
      · exact hD.max P' (hS₀D P' h)
    · rcases Finset.mem_insert.1 h₁ with e1 | h₁ <;> rcases Finset.mem_insert.1 h₂ with e2 | h₂
      · rw [e1, e2]
      · rw [e1] at hs; exact absurd (mem_D_of_same hD (hS₀D P₂ h₂) (same_symm hs)) hPD
      · rw [e2] at hs; exact absurd (mem_D_of_same hD (hS₀D P₁ h₁) hs) hPD
      · exact hS₀inj P₁ h₁ P₂ h₂ hs
  let N' : Ideal Zb → Fld := fun P' => if P' = P then K ⊔ N₀ else K
  have hN'P : N' P = K ⊔ N₀ := if_pos rfl
  have hN'o : ∀ P' ∈ S₀, N' P' = K := fun P' h => if_neg fun (e : P' = P) => hPS₀ (e ▸ h)
  have hcond : ∀ P' ∈ S, FiniteDimensional ℚ (N' P') ∧
      ∀ g ∈ AutomorphyLiftingStatement.loc (PolarisedDeformation.kp K) P', ∀ h ∈ AutomorphyLiftingStatement.loc K P' ⊓ Gal (N' P'), g * h * g⁻¹ ∈ Gal (N' P') := by
    intro P' hP'
    rcases Finset.mem_insert.1 hP' with e | h
    · rw [e, hN'P]
      refine ⟨IntermediateField.finiteDimensional_sup _ _, fun g hg h hh => ?_⟩
      rw [Gal_sup] at hh ⊢
      have hh2 := Subgroup.mem_inf.1 hh.2
      exact ⟨cm_normal hFd.1 (Subgroup.mem_inf.1 hg).2 hh2.1, hN₀G.2 g (mem_Gal_bot g) h hh2.2⟩
    · rw [hN'o P' h]
      exact ⟨hfd, fun g hg h hh => cm_normal hFd.1 (Subgroup.mem_inf.1 hg).2 (Subgroup.mem_inf.1 hh).2⟩
  obtain ⟨K', htw, hFd', -, hdisj, hloc⟩ := hFl.1 K X S N' hFd hX hXG hS hcond
  have hfd' : FiniteDimensional ℚ K' := hFd'.1.fd
  have hle := le_of_fieldTower₄ htw
  have hlocP : ∀ x, x ∈ loc K' P ↔ x ∈ loc K P ⊓ Gal (K ⊔ N₀) := fun x => by
    have := (hloc P (Finset.mem_insert_self _ _) 1 (one_mem _)).2 x
    simpa [hN'P] using this
  refine ⟨K', htw, hFd', hfd', hle, fun g hg => ?_, fun P' hP' => ?_, fun x hx => ?_,
    by simpa using (hloc P (Finset.mem_insert_self _ _) 1 (one_mem _)).1, ?_⟩
  · obtain ⟨h, hh, hhg⟩ := hdisj g hg
    have hN : h⁻¹ * g ∈ Gal N₁ :=
      CharactersWithLocalConditions.Gal_anti (le_sup_left.trans hX1) hhg
    obtain ⟨hK, h1⟩ := hker _ hN
    have hhK : h ∈ Gal K := CharactersWithLocalConditions.Gal_anti hle hh
    refine ⟨h, hh, ?_⟩
    have e : g = h * (h⁻¹ * g) := by group
    rw [e, hR.1.red h hhK _ hK, h1, mul_one]
  · obtain ⟨P₁, hP₁, g, hg, rfl⟩ := hS₀cov P' hP'
    have hl := hloc P₁ (Finset.mem_insert_of_mem hP₁) g hg
    rw [hN'o P₁ hP₁] at hl
    refine ⟨fun y hy => ?_, hl.1⟩
    have hy' : g⁻¹ * y * g ∈ loc K P₁ ⊓ Gal K := by
      have hyD := (Subgroup.mem_inf.1 hy).1
      have hyK := (Subgroup.mem_inf.1 hy).2
      have h2 : g⁻¹ * y * g ∈ Gal K := by
        have := cm_normal hFd.1 (inv_mem hg) hyK
        simpa using this
      refine ⟨⟨CharactersWithLocalConditions.mem_Dec.2 ?_, h2⟩, h2⟩
      rw [mul_smul, mul_smul, CharactersWithLocalConditions.mem_Dec.1 hyD, inv_smul_smul]
    have := (hl.2 _).2 hy'
    have e : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
    rw [e] at this
    exact (Subgroup.mem_inf.1 this).2
  · have hxl : x ∈ loc K P := ⟨Ideal.inertia_le_stabilizer P hx.1, hx.2⟩
    have : x ∈ Gal (K ⊔ N₀) := by rw [Gal_sup]; exact ⟨hx.2, hIN hx.1⟩
    exact (Subgroup.mem_inf.1 ((hlocP x).2 ⟨hxl, this⟩)).2
  · rw [← hqN]
    refine residueCard_eq_of_localGroup_eq hfd' (IntermediateField.finiteDimensional_sup _ _) hP ?_
    ext x
    rw [hlocP x]
    simp only [AutomorphyLiftingStatement.loc, Subgroup.mem_inf, Gal_sup]
    tauto

end UnitaryFormTowers
end TameTaylorWilesSystems
end
