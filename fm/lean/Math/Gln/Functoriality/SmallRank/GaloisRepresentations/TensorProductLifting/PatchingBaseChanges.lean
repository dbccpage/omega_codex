import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.WeakTensorSatake
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SpectralIdentityClassForm
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.mm2
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k]

theorem sphI_pair_iff {τ τ' : CF k} {v : AutomorphicTensorProduct.Pl k} : SphI {τ, τ'} v ↔ (τ.f.loc v).Sph ∧ (τ'.f.loc v).Sph := by
  simp [SphI]

def SphericalExponents (π : CF k) (v : AutomorphicTensorProduct.Pl k) : Multiset ℂ := Classical.epsilon fun Z =>
  sat (π.f.loc v) = Z.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧ supp (localComponentClass π.f v) = Z.map fun z => ch (nu _ z)
theorem satake_and_supp_eq_map_Zx (Gl : BaseChangeAndInduction.Glob) (π : CF k) {v : AutomorphicTensorProduct.Pl k} (s : (π.f.loc v).Sph) :
    sat (π.f.loc v) = (SphericalExponents π v).map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧ supp (localComponentClass π.f v) = (SphericalExponents π v).map fun z => ch (nu _ z) :=
  Classical.epsilon_spec (sph_Z Gl π.f π.2 s)

variable [IsCMField k]

theorem loc_step (lg : AutomorphicTensorProduct.WeakProductFinitePlacesNonunitary) (cs : AutomorphicTensorProduct.SupportCharsFromGamma) (Gl : BaseChangeAndInduction.Glob) (ls : BaseChangeAndInduction.WeakLiftSplitExactness) (uk : IsUnramifiedCMField k) {S : Finset (AutomorphicTensorProduct.Pl k)}
    {τ τ' : CF k} (uτ : τ.f.Unitary) (uτ' : τ'.f.Unitary) {k₁ : Fld} [NumberField k₁] [IsCMField k₁] {s₁ σ₁ η₁}
    (C : CycExt k k₁ 2 s₁ σ₁ η₁) (u₁ : IsUnramifiedCMField k₁) {t t' Sg : CF k₁} (L : QuadraticLiftData S τ τ' C.le t t' Sg) {v : AutomorphicTensorProduct.Pl k}
    (hv : SphI {τ, τ'} v) {w : AutomorphicTensorProduct.Pl k₁} {e} (hs : IsSplitCompletionIso (incl C.le) v w e) :
    isobaricSupport {Sg} w = (normPowerSumClasses (ptV k v) (SphericalExponents τ v) (SphericalExponents τ' v)).map (pull e.symm.toRingHom) := by
  obtain ⟨s1, s2⟩ := sphI_pair_iff.1 hv
  have hf := BaseChangeAndInduction.SupportCharacterSeparation.residueDegree_of_localIso hs
  have ex : ∀ (a : CF k) (b : CF k₁), a.f.Unitary → b.f.Unitary → WBC C.le {a} {b} → (a.f.loc v).Sph →
      isobaricSupport {b} w = ((SphericalExponents a v).map (nu (ptV k₁ w))).map ch := fun a b ua ub hb sa => by
    have := ((ls k k₁ 2 s₁ σ₁ η₁ C Nat.prime_two uk u₁ {a} {b} (unit_one.2 ua) (unit_one.2 ub)).2 hb).1 v w e hs
    rw [this, supI_singleton₂, (satake_and_supp_eq_map_Zx Gl a sa).2, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => BaseChangeAndInduction.QuadraticBaseChangeDatum.pullNu hs hf z
  have r3 : rank {Sg} = rank {t} * rank {t'} := by simpa [rank] using L.rk
  rw [sup_core' lg cs (unit_one.2 L.ut) (unit_one.2 L.ut') L.wt r3 w (P := (SphericalExponents τ v).map (nu _)) (Q := (SphericalExponents τ' v).map (nu _))
    (fun χ m => by obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m; exact nu_cont z)
    (fun χ m => by obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m; exact nu_cont z)
    (ex τ t uτ L.ut L.bt s1) (ex τ' t' uτ' L.ut' L.bt' s2), prC_map_nu, zz_eq_map_pull_of_split hs hf]

end PolarisedDeformation.mm2
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.mm2
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k] [IsCMField k]

structure PIn : Prop where
  lg : AutomorphicTensorProduct.WeakProductFinitePlacesNonunitary
  cs : AutomorphicTensorProduct.SupportCharsFromGamma
  gl : BaseChangeAndInduction.Glob
  pi : BaseChangeAndInduction.PatchI
  ds : BaseChangeAndInduction.Desc
  bw : BaseChangeAndInduction.BCw
  ls : BaseChangeAndInduction.WeakLiftSplitExactness
  wo : BaseChangeAndInduction.WeakLiftFormalProperties
  sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne
  pl : AutomorphicTensorProduct.Places

theorem singleton_of (I : PIn) (uk : IsUnramifiedCMField k) {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) {k₁ : Fld} [NumberField k₁] [IsCMField k₁]
    {s₁ σ₁ η₁} (C : CycExt k k₁ 2 s₁ σ₁ η₁) (u₁ : IsUnramifiedCMField k₁) {Sg : CF k₁} (uS : Sg.f.Unitary) (h : WBC C.le A {Sg}) :
    ∃ a : CF k, A = {a} := by
  have rk0 : rank A = Sg.rk := by
    have := ((I.wo k k₁ C.le A A {Sg} {Sg}).2 h).2.1
    rw [← this]; simp [rank]
  induction A using Multiset.induction_on with
  | empty =>
    have h0 : 0 < Sg.rk := Sg.2
    rw [show rank (0 : Isob k) = 0 by simp [rank]] at rk0
    exact absurd rk0 h0.ne
  | cons a A₂ _ =>
    have u1 : AutomorphicTensorProduct.Unit {a} := fun π m => uA π (by rw [Multiset.mem_singleton.1 m]; exact Multiset.mem_cons_self _ _)
    have u2 : AutomorphicTensorProduct.Unit A₂ := fun π m => uA π (Multiset.mem_cons_of_mem m)
    obtain ⟨X₁, x1, b1, -⟩ := I.bw k k₁ 2 s₁ σ₁ η₁ C Nat.prime_two uk u₁ {a} u1
    obtain ⟨X₂, x2, b2, -⟩ := I.bw k k₁ 2 s₁ σ₁ η₁ C Nat.prime_two uk u₁ A₂ u2
    have b3 : WBC C.le (a ::ₘ A₂) (X₁ + X₂) := by
      have := ((I.wo k k₁ C.le {a} A₂ X₁ X₂).2 b1).1 b2
      simpa using this
    have e : X₁ + X₂ = {Sg} := BaseChangeAndInduction.TwistActionPoleCount.weakBaseChange_unique₄ I.sm C.le (BaseChangeAndInduction.TwistActionPoleCount.unit_add x1 x2) (unit_one.2 uS) b3 h
    have r1 : rank X₁ = a.rk := by
      rw [((I.wo k k₁ C.le {a} {a} X₁ X₁).2 b1).2.1]; simp [rank]
    have n1 : X₁ ≠ 0 := fun z => by
      have h0 : 0 < a.rk := a.2
      rw [z, show rank (0 : Isob k₁) = 0 by simp [rank]] at r1
      exact h0.ne r1
    have c := congrArg Multiset.card e
    simp only [Multiset.card_add, Multiset.card_singleton] at c
    have c1 : 0 < Multiset.card X₁ := Multiset.card_pos.2 n1
    have z2 : X₂ = 0 := Multiset.card_eq_zero.1 (by omega)
    have r2 : rank A₂ = 0 := by
      rw [← ((I.wo k k₁ C.le A₂ A₂ X₂ X₂).2 b2).2.1, z2]; simp [rank]
    have z3 : A₂ = 0 := by
      by_contra hn; have := rank_pos hn; omega
    exact ⟨a, by simp [z3]⟩

theorem end_patch (I : PIn) (uk : IsUnramifiedCMField k) (S : Finset (AutomorphicTensorProduct.Pl k)) (τ τ' : CF k) (uτ : τ.f.Unitary) (uτ' : τ'.f.Unitary)
    (hL : ∀ B : Finset (AutomorphicTensorProduct.Pl k), ∃ (k₁ : Fld) (_ : NumberField k₁) (_ : IsCMField k₁) (s₁ : G) (σ₁ : k₁ ≃+* k₁)
      (η₁ : Hecke k) (C : CycExt k k₁ 2 s₁ σ₁ η₁) (t t' Sg : CF k₁), IsUnramifiedCMField k₁ ∧ (∀ v ∈ B, SplitIn C.le v) ∧
        QuadraticLiftData S τ τ' C.le t t' Sg) :
    ∃ σ : CF k, σ.f.Unitary ∧ IsWeakTensorProduct₂ {τ} {τ'} {σ} ∧ (∀ v ∉ S, SphI {τ, τ'} v → (σ.f.loc v).Sph) ∧
      ∀ (k₁ : Fld) [NumberField k₁] (h : k ≤ k₁) (t t' Sg : CF k₁), QuadraticLiftData S τ τ' h t t' Sg → WBC h {σ} {Sg} := by
  set D : ∀ v : AutomorphicTensorProduct.Pl k, Multiset (Cl (ptV k v)) := fun v => normPowerSumClasses (ptV k v) (SphericalExponents τ v) (SphericalExponents τ' v) with hD
  set T : AutomorphicTensorProduct.Pl k → Multiset ℂ := fun v => tens (satI {τ} v) (satI {τ'} v) with hT
  obtain ⟨A, uA, hA⟩ := I.pi k {v | v ∉ S ∧ SphI {τ, τ'} v} D T fun B => by
    obtain ⟨k₁, _, _, s₁, σ₁, η₁, C, t, t', Sg, u₁, hB, L⟩ := hL B
    exact ⟨k₁, inferInstance, s₁, σ₁, η₁, C, {Sg}, I.ds k k₁ 2 s₁ σ₁ η₁ C Nat.prime_two uk u₁,
      I.bw k k₁ 2 s₁ σ₁ η₁ C Nat.prime_two uk u₁, unit_one.2 L.uS, L.sat, fun v hv hG =>
      ⟨hB v hv, fun w e hs => loc_step I.lg I.cs I.gl I.ls uk uτ uτ' C u₁ L hG.2 hs⟩⟩
  have aeS : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  have ae : ∀ᶠ v in cofinite, satI A v = T v := by
    filter_upwards [aeS, sph_ae' {τ, τ'}, sph_ae' A] with v h1 h2 h3
    obtain ⟨s1, s2⟩ := sphI_pair_iff.1 h2
    rw [satI_eq_map_supI I.gl A v h3, hA v ⟨h1, h2⟩, hD]
    simp only [hT, satI_singleton₃]
    rw [map_gv_zz_eq_tens, (satake_and_supp_eq_map_Zx I.gl τ s1).1, (satake_and_supp_eq_map_Zx I.gl τ' s2).1]
  have bc : ∀ (k₁ : Fld) [NumberField k₁] (h : k ≤ k₁) (t t' Sg : CF k₁), QuadraticLiftData S τ τ' h t t' Sg → WBC h A {Sg} :=
    fun k₁ _ h t t' Sg L => weakBaseChange_of_satake ae L.sat
  obtain ⟨k₁, _, _, s₁, σ₁, η₁, C, t, t', Sg, u₁, -, L⟩ := hL ∅
  obtain ⟨σ, rfl⟩ := singleton_of I uk uA C u₁ L.uS (bc k₁ C.le t t' Sg L)
  refine ⟨σ, unit_one.1 uA, ae, fun v hv hs => ?_, bc⟩
  obtain ⟨k₂, _, _, s₂, σ₂, η₂, C₂, t₂, t₂', Sg₂, u₂, hB, L₂⟩ := hL {v}
  obtain ⟨w, rfl⟩ := exists_place_above₄ (k' := k₂) C₂.le v
  obtain ⟨s1, s2⟩ := sphI_pair_iff.1 hs
  have lT : ∀ (a : CF k) (b : CF k₂), a.f.Unitary → b.f.Unitary → WBC C₂.le {a} {b} → (a.f.loc (und C₂.le w)).Sph →
      (b.f.loc w).Sph := fun a b ua ub hb sa => by
    have := (((I.ls k k₂ 2 s₂ σ₂ η₂ C₂ Nat.prime_two uk u₂ {a} {b} (unit_one.2 ua) (unit_one.2 ub)).2 hb).2 w).1
      (by simpa [SphI] using sa)
    simpa [SphI] using this.1
  have sS := L₂.sph w hv (lT τ t₂ uτ L₂.ut L₂.bt s1) (lT τ' t₂' uτ' L₂.ut' L₂.bt' s2)
  have ηu : η₂.Unr (und C₂.le w) := fun u _ => by
    rw [((I.pl k k₂ 2 s₂ σ₂ η₂ C₂ Nat.prime_two _).2.1.1 (hB _ (Finset.mem_singleton_self _)))]; rfl
  have := (((I.ls k k₂ 2 s₂ σ₂ η₂ C₂ Nat.prime_two uk u₂ {σ} {Sg₂} uA (unit_one.2 L₂.uS)).2 (bc k₂ C₂.le _ _ _ L₂)).2 w).2.1 ηu
    (by simpa [SphI] using sS)
  simpa [SphI] using this

end PolarisedDeformation.mm2
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.mm2
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

section
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

theorem sph_iff {π : Cusp K (Fin n)} {P : Ideal Zb} (hP : P.IsMaximal) : Sph π P ↔ (π.loc (pt K P hP).v).Sph :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hP, h⟩⟩

theorem inertia_inf_eq_of_loc_le {P : Ideal Zb} (hl : loc K P ≤ Gal K') (le : K ≤ K') : Ine P ⊓ Gal K' = Ine P ⊓ Gal K :=
  le_antisymm (inf_le_inf_left _ (Gal_anti le)) fun g hg => ⟨hg.1, hl ⟨Ine_le_Dec P hg.1, hg.2⟩⟩

theorem tm_of_loc_le {P : Ideal Zb} (hl : loc K P ≤ Gal K') (le : K ≤ K') {e : ℕ} {ϑ : G → ℂˣ} (h : Tm K P e ϑ) :
    Tm K' P e ϑ := by
  unfold Tm; rw [inertia_inf_eq_of_loc_le hl le]; exact h

theorem placeNorm_eq_of_loc_le {P : Ideal Zb} (hP : P.IsMaximal) (hl : loc K P ≤ Gal K') (le : K ≤ K') : GaloisComparison.qq K' P = GaloisComparison.qq K P :=
  (ke.residueCard_eq_of_decomposition_eq inferInstance inferInstance hP (le_antisymm (fun g hg => ⟨hg.1, hl hg⟩)
    (inf_le_inf_left _ (Gal_anti le)))).symm

theorem isDepthZeroSupercuspidalType_of_loc_le (up : PolarisedDeformation.K.Up) {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (hK : Fd K) (ht : FieldTower₃ K K') (u : π.Unitary)
    (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') {P : Ideal Zb} (hP : P.IsMaximal) (hl : loc K P ≤ Gal K') {e : ℕ} {ϑ : G → ℂˣ}
    (h : IsDepthZeroSupercuspidalType π P e ϑ) : IsDepthZeroSupercuspidalType π' P e ϑ := by
  have le := (ke.fieldTower_isUnramifiedCMField_and_le ht hK).2
  obtain ⟨-, -, -, -, -, -, X⟩ := up n K K' π π' hK ht u u' bc
  obtain ⟨-, -, -, -, -, -, -, Y, -⟩ := X P
  refine (Y e ϑ h).1 (tm_of_loc_le hl le h.1) ?_
  rw [placeNorm_eq_of_loc_le hP hl le]; exact h.2.2.1

theorem ty1_up (up : PolarisedDeformation.K.Up) {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (hK : Fd K) (ht : FieldTower₃ K K') (u : π.Unitary)
    (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') {P : Ideal Zb} (hP : P.IsMaximal) (hl : loc K P ≤ Gal K') (h : HasLargePrimeOrderType π 1 P) :
    HasLargePrimeOrderType π' 1 P := by
  obtain ⟨e, ϑ, a, b, c, d⟩ := h
  exact ⟨e, ϑ, a, b, c, isDepthZeroSupercuspidalType_of_loc_le up hK ht u u' bc hP hl d⟩
end

structure DD (k : Fld) [NumberField k] (m : ℕ) (S : Finset (AutomorphicTensorProduct.Pl k)) (D : Set (Ideal Zb)) : Prop where
  max : ∀ P ∈ D, P.IsMaximal
  iff : ∀ P (hP : P.IsMaximal), P ∈ D ↔ (pt k P hP).v ∈ S
  inv : ∀ P ∈ D, ∀ g ∈ Gal (kp k), g • P ∈ D
  spl : ∀ P ∈ D, Spl k P
  fin : ∃ B : Finset ℕ, ∀ P ∈ D, ¬ Off B P
  qq : ∀ P ∈ D, GaloisComparison.qq k P ≡ 1 [MOD 4 * m ^ 2]

section
variable {k K : Fld} [NumberField k] [NumberField K] {m : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)} {D : Set (Ideal Zb)}

theorem one_notMem {P : Ideal Zb} (hP : P.IsMaximal) : ((1 : ℕ) : Zb) ∉ P := fun h =>
  hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h))

theorem degreeSet_up (h : DD k m S D) (hk : Fd k) (ht : FieldTower₃ k K) (hK : Fd K) (hl : ∀ P ∈ D, loc k P ≤ Gal K)
    {P₀ P₁ : Ideal Zb} (h0 : P₀ ∈ D) (h1 : P₁ ∈ D) (far : Far P₀ P₁) : IsDivisionPlaceSet 1 m K D := by
  have le := (ke.fieldTower_isUnramifiedCMField_and_le ht hk).2
  refine ⟨⟨h.max, fun P m => ke.spl_of_tower ht hK (h.spl P m), fun P m => one_notMem (h.max P m), h.fin,
    fun P m g hg => h.inv P m g (Gal_anti (ke.maximalReal_le_of_le le) hg)⟩, ⟨P₀, h0, P₁, h1, far, by simp, by simp⟩, fun P m => ?_⟩
  rw [placeNorm_eq_of_loc_le (h.max P m) (hl P m) le]; exact h.qq P m
end

def RamifiedPlacesOutside {K : Fld} [NumberField K] {a b : ℕ} (x : Cusp K (Fin a)) (y : Cusp K (Fin b)) (D : Set (Ideal Zb)) : Set (Ideal Zb) :=
  {P | P.IsMaximal ∧ P ∉ D ∧ (¬ Sph x P ∨ ¬ Sph y P)}

section
variable {K : Fld} [NumberField K] {a b : ℕ} {x : Cusp K (Fin a)} {y : Cusp K (Fin b)} {D : Set (Ideal Zb)}

theorem dv_one_UU (lo : PolarisedDeformation.K.Lo) (hK : Fd K) (ha : 0 < a) (hb : 0 < b) (gx : Gd x) (gy : Gd y) (cx : IsUnitaryConjSelfDual x) (cy : IsUnitaryConjSelfDual y)
    (hD : ∀ P ∈ D, ∀ g ∈ Gal (kp K), g • P ∈ D) : IsSplitPlaceSetAwayFromEll 1 K (RamifiedPlacesOutside x y D) := by
  obtain ⟨Bx, hBx⟩ := (lo a K x ⊥ ha hK cx.1).2.2.1
  obtain ⟨By, hBy⟩ := (lo b K y ⊥ hb hK cy.1).2.2.1
  have sph_inv : ∀ {c : ℕ} (hc : 0 < c) (z : Cusp K (Fin c)), IsUnitaryConjSelfDual z → ∀ (P : Ideal Zb) g, g ∈ Gal (kp K) →
      ¬ Sph z P → ¬ Sph z (g • P) := fun hc z cz P g hg hn hs => by
    have l := (lo _ K z (g • P) hc hK cz.1).2.2.2.2.2.2.2.2.2.2 g⁻¹ (inv_mem hg) cz
    have := l.2.1 hs
    rw [inv_smul_smul] at this
    exact hn this
  refine ⟨fun P h => h.1, fun P h => ?_, fun P h => one_notMem h.1, ⟨Bx ∪ By, fun P h ho => ?_⟩, fun P h g hg => ?_⟩
  · rcases h.2.2 with e | e
    · exact (gx P h.1).resolve_right e
    · exact (gy P h.1).resolve_right e
  · have o1 : Off Bx P := fun p m => ho p (Finset.mem_union_left _ m)
    have o2 : Off By P := fun p m => ho p (Finset.mem_union_right _ m)
    rcases h.2.2 with e | e
    · exact e (hBx P h.1 o1)
    · exact e (hBy P h.1 o2)
  · refine ⟨WeilDeligneTheory.max_smul g h.1, fun m => h.2.1 ?_, ?_⟩
    · have := hD _ m g⁻¹ (inv_mem hg)
      rwa [inv_smul_smul] at this
    · exact h.2.2.imp (sph_inv ha x cx P g hg) (sph_inv hb y cy P g hg)
end

theorem weakBaseChange_trans₂ (wo : BaseChangeAndInduction.WeakLiftFormalProperties) {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k''] {h : k ≤ k'} {h' : k' ≤ k''}
    {A : Isob k} {A' : Isob k'} {A'' : Isob k''} (a : WBC h A A') (b : WBC h' A' A'') : WBC (h.trans h') A A'' :=
  ((wo k k' h A A A' A').2 a).2.2.2.2.2 k'' h' A'' b

end PolarisedDeformation.mm2
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.mm2
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

structure SIn : Prop where
  main : M.Main
  auxPatchingHypothesis : M.Pde
  up : PolarisedDeformation.K.Up
  lo : PolarisedDeformation.K.Lo
  lg : PolarisedDeformation.K.WeakTensorLocalConsequences
  bc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit
  quad : AutomorphicTensorProduct.Quad
  wo : BaseChangeAndInduction.WeakLiftFormalProperties
  sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne

structure TypedForm {k : Fld} [NumberField k] {n : ℕ} (u : ℕ) (τ : Cusp k (Fin n)) (D : Set (Ideal Zb)) : Prop where
  conjSelfDual₂ : IsUnitaryConjSelfDual τ
  ap : HasArithmeticProgressionWeights τ u
  ty : ∀ P ∈ D, HasLargePrimeOrderType τ 1 P

section
variable {k k₁ : Fld} [NumberField k] [NumberField k₁] {n : ℕ} {τ : Cusp k (Fin n)} {t : Cusp k₁ (Fin n)}

theorem sc_up (up : PolarisedDeformation.K.Up) (hk : Fd k) (ht : FieldTower₃ k k₁) (uτ : τ.Unitary) (ut : t.Unitary) (bt : IsWeakBaseChangeOf τ t) {P : Ideal Zb}
    (hl : loc k P ≤ Gal k₁) (sc : IsSupercuspidalAt₂ τ P) : IsSupercuspidalAt₂ t P := by
  obtain ⟨-, -, -, -, -, -, X⟩ := up n k k₁ τ t hk ht uτ ut bt
  obtain ⟨-, -, -, -, -, -, -, -, Y⟩ := X P
  exact (Y hl).2.1 sc

theorem sph_up (up : PolarisedDeformation.K.Up) (hk : Fd k) (ht : FieldTower₃ k k₁) (uτ : τ.Unitary) (ut : t.Unitary) (bt : IsWeakBaseChangeOf τ t) {P : Ideal Zb}
    (s : Sph τ P) : Sph t P := by
  obtain ⟨-, -, -, -, -, -, X⟩ := up n k k₁ τ t hk ht uτ ut bt
  exact (X P).2.1 s

theorem iwa_baseChange_tower (up : PolarisedDeformation.K.Up) (hk : Fd k) (ht : FieldTower₃ k k₁) (uτ : τ.Unitary) (ut : t.Unitary) (bt : IsWeakBaseChangeOf τ t) {P : Ideal Zb}
    (s : HasIwahoriFixedVector τ P) : HasIwahoriFixedVector t P := by
  obtain ⟨-, -, -, -, -, -, X⟩ := up n k k₁ τ t hk ht uτ ut bt
  exact (X P).2.2.1 s

theorem gd_of_baseChange [IsCMField k₁] (up : PolarisedDeformation.K.Up) (hk : Fd k) (ht : FieldTower₃ k k₁) (uτ : τ.Unitary) (ut : t.Unitary) (bt : IsWeakBaseChangeOf τ t)
    (h : k ≤ k₁) (hB : ∀ v, (τ.loc v).Sph ∨ ∀ w, und h w = v → Split w) : Gd t := fun P hP => by
  rcases hB (pt k P hP).v with s | s
  · exact .inr (sph_up up hk ht uτ ut bt ⟨hP, s⟩)
  · exact .inl ((ke.spl_iff k₁ P hP).2 (s _ (ke.under_place_point_of_le k k₁ P hP h)))

theorem inDefiniteUnitaryRangeOdd_baseChange (I : SIn) (hk : Fd k) (ht : FieldTower₃ k k₁) (uτ : τ.Unitary) (ut : t.Unitary) (bt : IsWeakBaseChangeOf τ t) (hn : 0 < n) (ho : Odd n)
    (h1 : 1 < n) (c : IsUnitaryConjSelfDual τ) {u : ℕ} (hu : 0 < u) (ap : HasArithmeticProgressionWeights τ u) (g : Gd t) : Rg t := by
  obtain ⟨f, cs, -, -, -, a, -⟩ := I.up n k k₁ τ t hk ht uτ ut bt
  exact ⟨ho, h1, f, cs c, (I.lo n k₁ t ⊥ hn f ut).2.1 u hu ho ((a u).1 ap), g⟩

theorem chain (I : SIn) {k' L : Fld} [NumberField k'] [NumberField L] (hn : 0 < n) (hk : Fd k) (uτ : τ.Unitary) (t1 : FieldTower₃ k k₁)
    (t0 : FieldTower₃ k k') (t2 : FieldTower₃ k₁ L) (t3 : FieldTower₃ k' L) {P : Ideal Zb} (sc : IsSupercuspidalAt₂ τ P) (l1 : loc k P ≤ Gal k₁)
    (l2 : loc k P ≤ Gal k') (l3 : loc k P ≤ Gal L) {u : Cusp k' (Fin n)} (uu : u.Unitary) (bu : IsWeakBaseChangeOf τ u) :
    ∃ (t : Cusp k₁ (Fin n)) (x : Cusp L (Fin n)), t.Unitary ∧ x.Unitary ∧ IsWeakBaseChangeOf τ t ∧ IsWeakBaseChangeOf t x ∧ IsWeakBaseChangeOf u x := by
  obtain ⟨f1, le1⟩ := ke.fieldTower_isUnramifiedCMField_and_le t1 hk
  obtain ⟨f0, le0⟩ := ke.fieldTower_isUnramifiedCMField_and_le t0 hk
  obtain ⟨t, ut, bt⟩ := I.bc n k k₁ τ P hn hk t1 uτ sc l1
  obtain ⟨x, ux, bx⟩ := I.bc n k₁ L t P hn f1 t2 ut (sc_up I.up hk t1 uτ ut bt l1 sc)
    ((inf_le_inf_left _ (Gal_anti le1)).trans l3)
  obtain ⟨y, uy, by'⟩ := I.bc n k' L u P hn f0 t3 uu (sc_up I.up hk t0 uτ uu bu l2 sc)
    ((inf_le_inf_left _ (Gal_anti le0)).trans l3)
  refine ⟨t, x, ut, ux, bt, bx, ?_⟩
  obtain ⟨h1, n1, b1⟩ := bt
  obtain ⟨h2, n2, b2⟩ := bx
  obtain ⟨h3, n3, b3⟩ := bu
  obtain ⟨h4, n4, b4⟩ := by'
  have e := BaseChangeAndInduction.TwistActionPoleCount.weakBaseChange_unique₄ I.sm (h1.trans h2) (unit_one.2 ux) (unit_one.2 uy) (weakBaseChange_trans₂ I.wo b1 b2) (weakBaseChange_trans₂ I.wo b3 b4)
  have e' : x = y := (BaseChangeAndInduction.TwistActionPoleCount.cf_inj₂ n2 n4).1 (Multiset.singleton_inj.1 e)
  rw [e']; exact ⟨h4, n4, b4⟩
end
end PolarisedDeformation.mm2
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.mm2
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

theorem stage (I : SIn) {k : Fld} [NumberField k] [IsCMField k] {m m' kk : ℕ} {D : Set (Ideal Zb)} (hp : PrimeRankParameters m m' kk) (hk : Fd k) (uk : IsUnramifiedCMField k)
    (hkD : ∀ P ∈ D, (kk : Zb) ∉ P)
    {S : Finset (AutomorphicTensorProduct.Pl k)} (hD : DD k m S D) {P₀ P₁ : Ideal Zb} (h0 : P₀ ∈ D) (h1 : P₁ ∈ D)
    (far : Far P₀ P₁) {π₀ : Cusp k (Fin m)} (w0 : W0 π₀) (t0 : ∀ P ∈ D, HasLargePrimeOrderType π₀ 1 P) (seed : ∃ P ∈ D, PSeed π₀ P)
    (pot : IsPotentiallySphericalOutside π₀ D) {τ : Cusp k (Fin m)} {τ' : Cusp k (Fin m')} (hm : 0 < m) (hm' : 0 < m') (hmm : 0 < m * m')
    (fτ : TypedForm (m * kk) τ D) (fτ' : TypedForm (m ^ 2 * kk) τ' D) (same : ∃ P ∈ D, HaveTypesOfSameOrder π₀ τ P)
    (hH : HilbertNinetyTowerProperty S {cf τ hm, cf τ' hm'}) (B : Finset (AutomorphicTensorProduct.Pl k)) :
    ∃ (k₁ : Fld) (_ : NumberField k₁) (_ : IsCMField k₁) (s₁ : G) (σ₁ : k₁ ≃+* k₁) (η₁ : Hecke k)
      (C : CycExt k k₁ 2 s₁ σ₁ η₁) (t : Cusp k₁ (Fin m)) (t' : Cusp k₁ (Fin m')) (Sg : Cusp k₁ (Fin (m * m'))),
      IsUnramifiedCMField k₁ ∧ (∀ v ∈ B, SplitIn C.le v) ∧
      QuadraticLiftData S (cf τ hm) (cf τ' hm') C.le (cf t hm) (cf t' hm') (cf Sg hmm) ∧
      ∃ (L : Fld) (_ : NumberField L) (hL : k₁ ≤ L) (x : Cusp L (Fin m)) (x' : Cusp L (Fin m')) (y : Cusp L (Fin (m * m'))),
        Tower (ovr {v | ¬ SphI {cf τ hm, cf τ' hm'} v}) k L ∧ x.Unitary ∧ x'.Unitary ∧ y.Unitary ∧
        WBC (C.le.trans hL) {cf τ hm} {cf x hm} ∧ WBC (C.le.trans hL) {cf τ' hm'} {cf x' hm'} ∧
        WBC hL {cf Sg hmm} {cf y hmm} ∧
        ∀ w, und (C.le.trans hL) w ∉ S → ParCl w (x.loc w) (x'.loc w) (y.loc w) := by
  have fk : FiniteDimensional ℚ k := inferInstance
  have gk : GalOver k k := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  have uτ := fτ.conjSelfDual₂.1
  have uτ' := fτ'.conjSelfDual₂.1
  have odd : Odd m := hp.pm.odd_of_ne_two hp.m2
  have odd' : Odd m' := hp.pm'.odd_of_ne_two (by have := hp.pm.two_le; have := hp.lt; omega)
  have one := hp.pm.one_lt
  have one' := hp.pm'.one_lt
  have hu : 0 < m * kk := Nat.mul_pos hm hp.pk.pos
  have hu' : 0 < m ^ 2 * kk := Nat.mul_pos (by positivity) hp.pk.pos
  obtain ⟨A, hA⟩ : ∃ A : Isob k, A = {cf τ hm, cf τ' hm'} := ⟨_, rfl⟩
  rw [← hA] at hH ⊢
  have Bfin : {v | ¬ SphI A v}.Finite := Filter.eventually_cofinite.1 (sph_ae' A)
  obtain ⟨k₁, _, _, s₁, σ₁, η₁, C, ok, -, hBs, hU⟩ := I.quad k k Bfin.toFinset (S ∪ B) uk fk gk
  have hBs' : ∀ v, ¬ SphI A v → SplitIn C.le v ∧ ∀ w, und C.le w = v → Split w :=
    fun v h => hBs v (Bfin.mem_toFinset.2 h)
  have l₁ : ∀ P ∈ D, loc k P ≤ Gal k₁ := fun P m => by
    have hP := hD.max P m
    have := (ke.splitIn_iff k k₁ P hP C.le).1 (hU _ (Finset.mem_union_left _ ((hD.iff P hP).1 m))) 1 (one_mem _)
    simpa using this
  have tw1 : Tower (ovr {v | ¬ SphI A v}) k k₁ := Tower.step k k k₁ 2 s₁ σ₁ η₁ C (Tower.refl k) Nat.prime_two ok.1 fun v => by
    by_cases hv : SphI A v
    · rcases ok.2 v with a | a
      · exact .inl a
      · refine .inr (.inr ⟨a, ?_⟩)
        rw [Set.disjoint_left]
        rintro P ⟨-, u, hu, e⟩ ⟨-, u', hu', e'⟩
        obtain rfl : u = v := hu
        have : u = u' := HeightOneSpectrum.ext (e.symm.trans e')
        exact hu' (this ▸ hv)
    · exact .inr (.inl (hBs' v hv).1)
  obtain ⟨tK1, f1⟩ := ke.tower_of_tower _ tw1 hk
  obtain ⟨k', _, _, hk', twk', -, splk', hf⟩ := hH k fk gk
  obtain ⟨tK', f'⟩ := ke.tower_of_tower _ twk' hk
  obtain ⟨u, uu, ub, ui⟩ := hf (cf τ hm) (by simp [hA])
  obtain ⟨u', uu', ub', ui'⟩ := hf (cf τ' hm') (by simp [hA])
  obtain ⟨K, hK⟩ : ∃ K, K = k₁ ⊔ k' := ⟨_, rfl⟩
  haveI : NumberField K := { to_finiteDimensional := hK ▸ fd_sup inferInstance inferInstance }
  have tK₁K : FieldTower₃ k₁ K := hK ▸ ke.fieldTower_sup_of_towers hk tK' tK1
  have tK'K : FieldTower₃ k' K := by
    have := ke.fieldTower_sup_of_towers hk tK1 tK'
    rw [sup_comm] at this; exact hK ▸ this
  have tkK : FieldTower₃ k K := tK1.trans tK₁K
  obtain ⟨fK, le₁⟩ := ke.fieldTower_isUnramifiedCMField_and_le tK₁K f1
  have leK := (ke.fieldTower_isUnramifiedCMField_and_le tkK hk).2
  have l' : ∀ P ∈ D, loc k P ≤ Gal k' := fun P m => by
    have hP := hD.max P m
    have := (ke.splitIn_iff k k' P hP hk').1 (splk' _ ((hD.iff P hP).1 m)) 1 (one_mem _)
    simpa using this
  have lK : ∀ P ∈ D, loc k P ≤ Gal K := fun P m g hg => by
    rw [hK, Gal_sup]; exact ⟨l₁ P m hg, l' P m hg⟩
  have lek₁ := (ke.fieldTower_isUnramifiedCMField_and_le tK1 hk).2
  have l₁K : ∀ P ∈ D, loc k₁ P ≤ Gal K := fun P m => (inf_le_inf_left _ (Gal_anti lek₁)).trans (lK P m)
  have sc : ∀ {n : ℕ} (hn : 0 < n) (z : Cusp k (Fin n)), z.Unitary → HasLargePrimeOrderType z 1 P₀ → IsSupercuspidalAt₂ z P₀ := fun hn z uz ⟨e, ϑ, _, _, _, ty⟩ =>
    (I.lo _ k z P₀ hn hk uz).2.2.2.2.2.2.2.2.1 e ϑ ty
  obtain ⟨t, x, ut, ux, bt, bx, bux⟩ := chain I hm hk uτ tK1 tK' tK₁K tK'K (sc hm τ uτ (fτ.ty P₀ h0)) (l₁ P₀ h0) (l' P₀ h0)
    (lK P₀ h0) uu ⟨hk', hm, ub⟩
  obtain ⟨t', x', ut', ux', bt', bx', bux'⟩ := chain I hm' hk uτ' tK1 tK' tK₁K tK'K (sc hm' τ' uτ' (fτ'.ty P₀ h0)) (l₁ P₀ h0)
    (l' P₀ h0) (lK P₀ h0) uu' ⟨hk', hm', ub'⟩
  have sA : ∀ v, SphI A v → (τ.loc v).Sph ∧ (τ'.loc v).Sph := fun v h => sphI_pair_iff.1 (hA ▸ h)
  have gdt : Gd t := gd_of_baseChange I.up hk tK1 uτ ut bt C.le fun v => by
    by_cases hv : SphI A v
    · exact .inl (sA v hv).1
    · exact .inr (hBs' v hv).2
  have gdt' : Gd t' := gd_of_baseChange I.up hk tK1 uτ' ut' bt' C.le fun v => by
    by_cases hv : SphI A v
    · exact .inl (sA v hv).2
    · exact .inr (hBs' v hv).2
  have rgt := inDefiniteUnitaryRangeOdd_baseChange I hk tK1 uτ ut bt hm odd one fτ.conjSelfDual₂ hu fτ.ap gdt
  have rgt' := inDefiniteUnitaryRangeOdd_baseChange I hk tK1 uτ' ut' bt' hm' odd' one' fτ'.conjSelfDual₂ hu' fτ'.ap gdt'
  have apt : HasArithmeticProgressionWeights t (m * kk) := ((I.up m k k₁ τ t hk tK1 uτ ut bt).2.2.2.2.2.1 _).1 fτ.ap
  have apt' : HasArithmeticProgressionWeights t' (m ^ 2 * kk) := ((I.up m' k k₁ τ' t' hk tK1 uτ' ut' bt').2.2.2.2.2.1 _).1 fτ'.ap
  have upx := I.up m k₁ K t x f1 tK₁K ut ux bx
  have upx' := I.up m' k₁ K t' x' f1 tK₁K ut' ux' bx'
  have rgx := upx.2.2.2.2.1 rgt
  have rgx' := upx'.2.2.2.2.1 rgt'
  have apx := (upx.2.2.2.2.2.1 _).1 apt
  have apx' := (upx'.2.2.2.2.2.1 _).1 apt'
  have tyt : ∀ P ∈ D, HasLargePrimeOrderType t 1 P := fun P m => ty1_up I.up hk tK1 uτ ut bt (hD.max P m) (l₁ P m) (fτ.ty P m)
  have tyt' : ∀ P ∈ D, HasLargePrimeOrderType t' 1 P := fun P m => ty1_up I.up hk tK1 uτ' ut' bt' (hD.max P m) (l₁ P m) (fτ'.ty P m)
  have tyx : ∀ P ∈ D, HasLargePrimeOrderType x 1 P := fun P m => ty1_up I.up f1 tK₁K ut ux bx (hD.max P m) (l₁K P m) (tyt P m)
  have tyx' : ∀ P ∈ D, HasLargePrimeOrderType x' 1 P := fun P m => ty1_up I.up f1 tK₁K ut' ux' bx' (hD.max P m) (l₁K P m) (tyt' P m)
  have hUd : IsSplitPlaceSetAwayFromEll 1 K (RamifiedPlacesOutside x x' D) := dv_one_UU I.lo fK hm hm' rgx.gd rgx'.gd rgx.conjSelfDual₂ rgx'.conjSelfDual₂
    fun P m g hg => hD.inv P m g (Gal_anti (ke.maximalReal_le_of_le leK) hg)
  have disj : Disjoint D (RamifiedPlacesOutside x x' D) := Set.disjoint_left.2 fun P a b => b.2.1 a
  have iw : ∀ {n : ℕ} {u : Cusp k' (Fin n)}, (∀ w, und hk' w ∉ S → Fixes (u.loc w) (AutomorphicRepresentationsGL.Iw w _) ∧ (Split w ∨ (u.loc w).Sph)) →
      ∀ P (hP : P.IsMaximal), P ∉ D → HasIwahoriFixedVector u P := fun h P hP a =>
    ⟨hP, (h (pt k' P hP).v (by rw [ke.under_place_point_of_le k k' P hP hk']; exact fun c => a ((hD.iff P hP).2 c))).1⟩
  have fm : IsTypedIwahoriForm x (m * kk) 1 D (RamifiedPlacesOutside x x' D) := ⟨rgx, apx, tyx, fun P hP a b => by_contra fun hn => b ⟨hP, a, .inl hn⟩,
    fun P h => iwa_baseChange_tower I.up f' tK'K uu ux bux (iw ui P h.1 h.2.1)⟩
  have fm' : IsTypedIwahoriForm x' (m ^ 2 * kk) 1 D (RamifiedPlacesOutside x x' D) := ⟨rgx', apx', tyx', fun P hP a b => by_contra fun hn => b ⟨hP, a, .inr hn⟩,
    fun P h => iwa_baseChange_tower I.up f' tK'K uu' ux' bux' (iw ui' P h.1 h.2.1)⟩
  have same' : ∃ P ∈ D, HaveTypesOfSameOrder π₀ x P := by
    obtain ⟨P, m, e, ϑ, ϑ', pe, je, a, b⟩ := same
    exact ⟨P, m, e, ϑ, ϑ', pe, je, a, isDepthZeroSupercuspidalType_of_loc_le I.up f1 tK₁K ut ux bx (hD.max P m) (l₁K P m)
      (isDepthZeroSupercuspidalType_of_loc_le I.up hk tK1 uτ ut bt (hD.max P m) (l₁ P m) b)⟩
  obtain ⟨A₀, L, _, π₁, π₁', A₁, pa, hs, tL, -, uπ, uπ', uA₁, bπ, bπ', bA, par⟩ := I.main m m' kk k K π₀ x x' D (RamifiedPlacesOutside x x' D) hp hk
    tkK w0 (degreeSet_up hD hk tkK fK lK h0 h1 far) hkD (fun P m => ⟨lK P m, t0 P m⟩) seed same' pot hUd disj fm fm'
  have spl₁ : ∀ P ∈ D, Spl k₁ P := fun P m => ke.spl_of_tower tK1 f1 (hD.spl P m)
  have sphK : ∀ P (hP : P.IsMaximal), P ∉ D → Sph t P → Sph t' P → Sph A₀ P := fun P hP a s1 s2 => hs P hP a fun c =>
    c.2.2.elim (· (sph_up I.up f1 tK₁K ut ux bx s1)) (· (sph_up I.up f1 tK₁K ut' ux' bx' s2))
  obtain ⟨Sg, pS, bS⟩ := (I.auxPatchingHypothesis m m' (m * kk) (m ^ 2 * kk) k₁ K t t' x x' ![P₀, P₁] hp.pm hp.pm' hp.lt.ne tK₁K rgt rgt' apt apt'
    hu (le_of_eq (by ring)) ux ux' bx bx' far (Fin.forall_fin_two.2 ⟨⟨spl₁ _ h0, l₁K _ h0, tyt _ h0, tyt' _ h0⟩,
      ⟨spl₁ _ h1, l₁K _ h1, tyt _ h1, tyt' _ h1⟩⟩)).1 A₀ pa fun P s1 s2 ns =>
    sphK P (s1.1) (fun m => ns (spl₁ P m)) s1 s2
  have wS : IsWeakTensorProduct₃ t t' Sg := pS.2.1
  have uS : Sg.Unitary := pS.1.1
  have uA₀ : A₀.Unitary := pa.1.1
  have tk₁L : FieldTower₃ k₁ L := tK₁K.trans tL
  have hL : k₁ ≤ L := (ke.fieldTower_isUnramifiedCMField_and_le tk₁L f1).2
  have hspB : ∀ P ∈ ovr {v | ¬ SphI A v}, Spl k₁ P := by
    rintro P ⟨hP, v, hv, e⟩
    have ev : (pt k P hP).v = v := HeightOneSpectrum.ext e
    exact (ke.spl_iff k₁ P hP).2 ((hBs' v hv).2 _ ((ke.under_place_point_of_le k k₁ P hP C.le).trans ev))
  have wb : ∀ {n : ℕ} {a : Cusp k (Fin n)} {b : Cusp k₁ (Fin n)}, IsWeakBaseChangeOf a b → ∀ hn : 0 < n, WBC C.le {cf a hn} {cf b hn} :=
    fun ⟨_, _, c⟩ _ => c
  have wb' : ∀ {K₁ K₂ : Fld} [NumberField K₁] [NumberField K₂] {n : ℕ} {a : Cusp K₁ (Fin n)} {b : Cusp K₂ (Fin n)} (h : K₁ ≤ K₂),
      IsWeakBaseChangeOf a b → ∀ hn : 0 < n, WBC h {cf a hn} {cf b hn} := fun _ ⟨_, _, c⟩ _ => c
  refine ⟨k₁, inferInstance, inferInstance, s₁, σ₁, η₁, C, t, t', Sg, ok.1, fun v hv => hU v (Finset.mem_union_right _ hv),
    ⟨ut, ut', uS, wb bt hm, wb bt' hm', ?_, rfl, fun w hw s1 s2 => ?_⟩, L, inferInstance, hL, π₁, π₁', A₁, ?_, uπ, uπ', uA₁,
    weakBaseChange_trans₂ I.wo (wb bt hm) (weakBaseChange_trans₂ I.wo (wb' le₁ bx hm) (wb' (ke.fieldTower_isUnramifiedCMField_and_le tL fK).2 bπ hm)),
    weakBaseChange_trans₂ I.wo (wb bt' hm') (weakBaseChange_trans₂ I.wo (wb' le₁ bx' hm') (wb' (ke.fieldTower_isUnramifiedCMField_and_le tL fK).2 bπ' hm')),
    weakBaseChange_trans₂ I.wo (wb' le₁ bS hmm) (wb' (ke.fieldTower_isUnramifiedCMField_and_le tL fK).2 bA hmm), fun w hw => ?_⟩
  · obtain ⟨_, _, _, c⟩ := wS; exact c
  · obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k₁ w
    obtain rfl : (pt k₁ P hP).v = w := HeightOneSpectrum.ext e
    rw [ke.under_place_point_of_le k k₁ P hP C.le] at hw
    have hnD : P ∉ D := fun m => hw ((hD.iff P hP).1 m)
    obtain ⟨_, r⟩ := (I.lg m m' k₁ t t' Sg P f1 ut ut' uS wS).2.2.1 K A₀ tK₁K uA₀ bS ⟨hP, s1⟩ ⟨hP, s2⟩
      (sphK P hP hnD ⟨hP, s1⟩ ⟨hP, s2⟩)
    exact r
  · exact (towerF _ k k₁ tw1).2.1 L (ke.tower_of_twr_of_spl _ tk₁L hspB)
  · obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over L w
    obtain rfl : (pt L P hP).v = w := HeightOneSpectrum.ext e
    rw [ke.under_place_point_of_le k L P hP] at hw
    exact par P hP fun m => hw ((hD.iff P hP).1 m)

end PolarisedDeformation.mm2
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.mm2
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

structure DegreeOnePlacePair (k : Fld) (m : ℕ) (P₀ P₁ : Ideal Zb) (p₀ p₁ : ℕ) : Prop where
  h0 : P₀.IsMaximal
  h1 : P₁.IsMaximal
  q0 : p₀.Prime
  q1 : p₁.Prime
  m0 : (p₀ : Zb) ∈ P₀
  m1 : (p₁ : Zb) ∈ P₁
  ne : p₀ ≠ p₁
  d0 : ∀ P' : Ideal Zb, P'.IsMaximal → (p₀ : Zb) ∈ P' → Dec P' ≤ Gal k ∧ GaloisComparison.qq k P' ≡ 1 [MOD 4 * m ^ 2]
  d1 : ∀ P' : Ideal Zb, P'.IsMaximal → (p₁ : Zb) ∈ P' → Dec P' ≤ Gal k ∧ GaloisComparison.qq k P' ≡ 1 [MOD 4 * m ^ 2]

theorem prime_uniq {P : Ideal Zb} (hP : P.IsMaximal) {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (ma : (a : Zb) ∈ P)
    (mb : (b : Zb) ∈ P) : a = b := by
  by_contra h
  exact not_cop hP ((Nat.coprime_primes ha hb).2 h) ma mb

abbrev pv (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) : AutomorphicTensorProduct.Pl k := (pt k P hP).v

def PlacePair (P₀ P₁ : Ideal Zb) : Finset (Ideal Zb) := {P₀, P₁}
def PlacesOverPair (k : Fld) (P₀ P₁ : Ideal Zb) : Set (Ideal Zb) := {P | ¬ GreenbergWilesCohomology.Out (kp k) (PlacePair P₀ P₁) P}
def S1z (k : Fld) [NumberField k] {P₀ P₁ : Ideal Zb} (h0 : P₀.IsMaximal) (h1 : P₁.IsMaximal) : Finset (AutomorphicTensorProduct.Pl k) :=
  {pv k P₀ h0, pv k P₁ h1}

theorem mem_S1z_iff {k : Fld} [NumberField k] {P₀ P₁ : Ideal Zb} {h0 : P₀.IsMaximal} {h1 : P₁.IsMaximal} {w : AutomorphicTensorProduct.Pl k} :
    w ∈ S1z k h0 h1 ↔ w = pv k P₀ h0 ∨ w = pv k P₁ h1 := by
  simp [S1z]

section
variable {k : Fld} {m : ℕ} {P₀ P₁ : Ideal Zb} {p₀ p₁ : ℕ}

theorem mem_placesOverPair {P : Ideal Zb} : P ∈ PlacesOverPair k P₀ P₁ ↔ ∃ g ∈ Gal (kp k), P = g • P₀ ∨ P = g • P₁ := by
  simp only [PlacesOverPair, PlacePair, GreenbergWilesCohomology.Out, Set.mem_ofPred_eq, not_forall, not_not, Finset.mem_insert, Finset.mem_singleton, Same]
  constructor
  · rintro ⟨P', (rfl | rfl), g, hg, e⟩
    · exact ⟨g, hg, .inl e⟩
    · exact ⟨g, hg, .inr e⟩
  · rintro ⟨g, hg, e | e⟩
    · exact ⟨P₀, .inl rfl, g, hg, e⟩
    · exact ⟨P₁, .inr rfl, g, hg, e⟩

theorem DegreeOnePlacePair.far (h : DegreeOnePlacePair k m P₀ P₁ p₀ p₁) : Far P₀ P₁ := fun p hp a b => by
  have e0 := prime_uniq h.h0 hp h.q0 a h.m0
  have e1 := prime_uniq h.h1 hp h.q1 b h.m1
  exact h.ne (e0.symm.trans e1)

theorem nat_smul {P : Ideal Zb} {n : ℕ} (g : G) (h : (n : Zb) ∈ P) : (n : Zb) ∈ g • P :=
  Same.nat (k := ⊥) ⟨g, Gal_bot g, rfl⟩ h

theorem DegreeOnePlacePair.mem (h : DegreeOnePlacePair k m P₀ P₁ p₀ p₁) {P : Ideal Zb} (hP : P ∈ PlacesOverPair k P₀ P₁) : (p₀ : Zb) ∈ P ∨ (p₁ : Zb) ∈ P := by
  obtain ⟨g, -, rfl | rfl⟩ := mem_placesOverPair.1 hP
  · exact .inl (nat_smul g h.m0)
  · exact .inr (nat_smul g h.m1)

theorem DegreeOnePlacePair.reps (h : DegreeOnePlacePair k m P₀ P₁ p₀ p₁) : GreenbergWilesCohomology.Reps (kp k) (PlacePair P₀ P₁) := by
  refine ⟨fun P m => ?_, fun P a P' b s => ?_⟩
  · rcases Finset.mem_insert.1 m with rfl | m
    · exact h.h0
    · rw [Finset.mem_singleton.1 m]; exact h.h1
  · have f0 : ¬ Same (kp k) P₀ P₁ := fun s => h.ne (prime_uniq h.h1 h.q0 h.q1 (Same.nat s h.m0) h.m1)
    have f1 : ¬ Same (kp k) P₁ P₀ := fun s => h.ne (prime_uniq h.h0 h.q0 h.q1 h.m0 (Same.nat s h.m1))
    simp only [PlacePair, Finset.mem_insert, Finset.mem_singleton] at a b
    rcases a with rfl | rfl <;> rcases b with rfl | rfl
    · rfl
    · exact absurd s f0
    · exact absurd s f1
    · rfl

theorem DegreeOnePlacePair.isMaximal_of_mem_primeSet (h : DegreeOnePlacePair k m P₀ P₁ p₀ p₁) {P : Ideal Zb} (hP : P ∈ PlacesOverPair k P₀ P₁) : P.IsMaximal := by
  obtain ⟨g, -, rfl | rfl⟩ := mem_placesOverPair.1 hP
  · exact WeilDeligneTheory.max_smul g h.h0
  · exact WeilDeligneTheory.max_smul g h.h1
end

section
variable {k : Fld} [NumberField k] [IsCMField k] {m : ℕ} {P₀ P₁ : Ideal Zb} {p₀ p₁ : ℕ}

theorem pt_eq {P Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal) (e : pv k P hP = pv k Q hQ) :
    P.under (𝓞 k) = Q.under (𝓞 k) := congrArg HeightOneSpectrum.asIdeal e

theorem cv_pv_eq_pv_smul {P : Ideal Zb} (hP : P.IsMaximal) {s : G} (hs : s ∈ Gal (kp k)) (hk : s ∉ Gal k) :
    cv (pv k P hP) = pv k (s • P) (WeilDeligneTheory.max_smul s hP) := by
  have := hP
  have := WeilDeligneTheory.max_smul s hP
  exact AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conjPlace_place (k := k) P (s := s) (by rw [kb.maximalReal_eq_maximalReal]; exact hs) hk

theorem ex_s : ∃ s ∈ Gal (kp k), s ∉ Gal k := by
  have := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.exists_s k
  rwa [kb.maximalReal_eq_maximalReal] at this

theorem mem_gal_kp_of_mem_gal (g : G) (hg : g ∈ Gal k) : g ∈ Gal (kp k) := Gal_anti inf_le_left hg

theorem DegreeOnePlacePair.spl (h : DegreeOnePlacePair k m P₀ P₁ p₀ p₁) {P : Ideal Zb} (hP : P ∈ PlacesOverPair k P₀ P₁) : Spl k P := by
  rcases h.mem hP with a | a
  · exact inf_le_left.trans (h.d0 P (h.isMaximal_of_mem_primeSet hP) a).1
  · exact inf_le_left.trans (h.d1 P (h.isMaximal_of_mem_primeSet hP) a).1

theorem left_mem_placesOverPair (h : DegreeOnePlacePair k m P₀ P₁ p₀ p₁) : P₀ ∈ PlacesOverPair k P₀ P₁ := mem_placesOverPair.2 ⟨1, one_mem _, .inl (one_smul _ _).symm⟩
theorem mem1 (h : DegreeOnePlacePair k m P₀ P₁ p₀ p₁) : P₁ ∈ PlacesOverPair k P₀ P₁ := mem_placesOverPair.2 ⟨1, one_mem _, .inr (one_smul _ _).symm⟩

theorem DegreeOnePlacePair.sp (h : DegreeOnePlacePair k m P₀ P₁ p₀ p₁) : ∀ w ∈ S1z k h.h0 h.h1, cv w ∉ S1z k h.h0 h.h1 := by
  obtain ⟨s, hs, hk⟩ := ex_s (k := k)
  have key : ∀ {P Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal) {a : ℕ}, (a : Zb) ∈ P →
      ¬ (a : Zb) ∈ Q → cv (pv k P hP) ≠ pv k Q hQ := fun hP hQ a ma nq e => by
    rw [cv_pv_eq_pv_smul hP hs hk] at e
    have e' := pt_eq _ _ e
    have := (nat_mem_under k (s • _) a).2 (nat_smul s ma)
    rw [e'] at this
    exact nq ((nat_mem_under k _ a).1 this)
  have self : ∀ {P : Ideal Zb} (hP : P.IsMaximal), P ∈ PlacesOverPair k P₀ P₁ → cv (pv k P hP) ≠ pv k P hP := fun hP m =>
    (ke.spl_iff k _ hP).1 (h.spl m)
  have far := h.far
  have n0 : (p₁ : Zb) ∉ P₀ := fun c => far p₁ h.q1 c h.m1
  have n1 : (p₀ : Zb) ∉ P₁ := fun c => far p₀ h.q0 h.m0 c
  intro w hw hc
  rcases mem_S1z_iff.1 hw with rfl | rfl <;> rcases mem_S1z_iff.1 hc with c | c
  · exact self h.h0 (left_mem_placesOverPair h) c
  · exact key h.h0 h.h1 h.m0 n1 c
  · exact key h.h1 h.h0 h.m1 n0 c
  · exact self h.h1 (mem1 h) c

theorem DegreeOnePlacePair.dd (h : DegreeOnePlacePair k m P₀ P₁ p₀ p₁) :
    DD k m (S1z k h.h0 h.h1 ∪ (S1z k h.h0 h.h1).image cv) (PlacesOverPair k P₀ P₁) := by
  refine ⟨fun P a => h.isMaximal_of_mem_primeSet a, fun P hP => ?_, fun P a g hg => ?_, fun P a => h.spl a, ⟨{p₀, p₁}, fun P a o => ?_⟩, fun P a => ?_⟩
  · have := hP
    have := h.h0
    have := h.h1
    obtain ⟨s, hs, hk⟩ := ex_s (k := k)
    have fw : ∀ {Q : Ideal Zb} (hQ : Q.IsMaximal) (g : G), g ∈ Gal (kp k) → pv k Q hQ ∈ S1z k h.h0 h.h1 → P = g • Q →
        pv k P hP ∈ S1z k h.h0 h.h1 ∪ (S1z k h.h0 h.h1).image cv := fun hQ g hg m e => by
      subst e
      by_cases gk : g ∈ Gal k
      · refine Finset.mem_union_left _ ?_
        have : pv k (g • _) hP = pv k _ hQ :=
          HeightOneSpectrum.ext (Same.under (k := k) ⟨g, gk, rfl⟩).symm
        rw [this]; exact m
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, m, cv_pv_eq_pv_smul hQ hg gk⟩)
    constructor
    · intro a
      obtain ⟨g, hg, e | e⟩ := mem_placesOverPair.1 a
      · exact fw h.h0 g hg (mem_S1z_iff.2 (.inl rfl)) e
      · exact fw h.h1 g hg (mem_S1z_iff.2 (.inr rfl)) e
    · intro a
      have bk : ∀ (Q : Ideal Zb) [Q.IsPrime], P.under (𝓞 k) = Q.under (𝓞 k) → ∃ g' ∈ Gal (kp k), P = g' • Q := fun Q _ e => by
        obtain ⟨x, hx, ex⟩ := trans_primes k Q P e.symm
        exact ⟨x, mem_gal_kp_of_mem_gal x hx, ex⟩
      have bs : ∀ (Q : Ideal Zb) (hQ : Q.IsMaximal), cv (pv k Q hQ) = pv k P hP → ∃ g' ∈ Gal (kp k), P = g' • Q := fun Q hQ e => by
        rw [cv_pv_eq_pv_smul hQ hs hk] at e
        have := WeilDeligneTheory.max_smul s hQ
        obtain ⟨g, a, b⟩ := bk (s • Q) (pt_eq _ _ e).symm
        exact ⟨g * s, mul_mem a hs, by rw [b, mul_smul]⟩
      rcases Finset.mem_union.1 a with c | c
      · rcases mem_S1z_iff.1 c with c | c
        · obtain ⟨g, a, b⟩ := bk P₀ (pt_eq _ _ c)
          exact mem_placesOverPair.2 ⟨g, a, .inl b⟩
        · obtain ⟨g, a, b⟩ := bk P₁ (pt_eq _ _ c)
          exact mem_placesOverPair.2 ⟨g, a, .inr b⟩
      · obtain ⟨w, wm, wc⟩ := Finset.mem_image.1 c
        rcases mem_S1z_iff.1 wm with rfl | rfl
        · obtain ⟨g, a, b⟩ := bs P₀ h.h0 wc
          exact mem_placesOverPair.2 ⟨g, a, .inl b⟩
        · obtain ⟨g, a, b⟩ := bs P₁ h.h1 wc
          exact mem_placesOverPair.2 ⟨g, a, .inr b⟩
  · obtain ⟨x, hx, e | e⟩ := mem_placesOverPair.1 a
    · exact mem_placesOverPair.2 ⟨g * x, mul_mem hg hx, .inl (by rw [e, mul_smul])⟩
    · exact mem_placesOverPair.2 ⟨g * x, mul_mem hg hx, .inr (by rw [e, mul_smul])⟩
  · rcases h.mem a with c | c
    · exact o p₀ (by simp) h.q0 c
    · exact o p₁ (by simp) h.q1 c
  · rcases h.mem a with c | c
    · exact (h.d0 P (h.isMaximal_of_mem_primeSet a) c).2
    · exact (h.d1 P (h.isMaximal_of_mem_primeSet a) c).2
end
end PolarisedDeformation.mm2
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.mm2
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

section
variable {k : Fld} [NumberField k] {m r : ℕ} {P₀ P₁ : Ideal Zb} {p₀ p₁ : ℕ}

theorem seed_two (seed : Seed) (hr : r.Prime) (r2 : r ≠ 2) (hk : Fd k) (h : DegreeOnePlacePair k m P₀ P₁ p₀ p₁) (t0 : TyD r k P₀)
    (t1 : TyD r k P₁) : ∃ π₀ : Cusp k (Fin r), W0 π₀ ∧
      (∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound r < e ∧ IsDepthZeroSupercuspidalType π₀ P₀ e ϑ) ∧
      (∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound r < e ∧ IsDepthZeroSupercuspidalType π₀ P₁ e ϑ) ∧ PSeed π₀ P₀ ∧ IsPotentiallySphericalOutside π₀ (PlacesOverPair k P₀ P₁) := by
  obtain ⟨s₀, θ₀, a0, b0, c0, d0, e0⟩ := t0
  obtain ⟨s₁, θ₁, a1, b1, c1, d1, e1⟩ := t1
  have ne : P₀ ≠ P₁ := fun e => h.ne (prime_uniq h.h0 h.q0 h.q1 h.m0 (e ▸ h.m1))
  obtain ⟨s, i0, i1⟩ : ∃ s : Ideal Zb → ℕ, s P₀ = s₀ ∧ s P₁ = s₁ :=
    ⟨fun P => if P = P₀ then s₀ else s₁, if_pos rfl, if_neg ne.symm⟩
  obtain ⟨θ, j0, j1⟩ : ∃ θ : Ideal Zb → G → ℂˣ, θ P₀ = θ₀ ∧ θ P₁ = θ₁ :=
    ⟨fun P => if P = P₀ then θ₀ else θ₁, if_pos rfl, if_neg ne.symm⟩
  obtain ⟨π₀, w, hy, pot⟩ := seed r k (PlacePair P₀ P₁) s θ hr r2 hk h.reps ⟨P₀, by simp [PlacePair]⟩ fun P m => by
    simp only [PlacePair, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl | rfl
    · rw [i0, j0]; exact ⟨(h.d0 _ h.h0 h.m0).1, a0, c0, d0, e0⟩
    · rw [i1, j1]; exact ⟨(h.d1 _ h.h1 h.m1).1, a1, c1, d1, e1⟩
  have y0 := hy P₀ (by simp [PlacePair])
  have y1 := hy P₁ (by simp [PlacePair])
  rw [i0, j0] at y0
  rw [i1, j1] at y1
  exact ⟨π₀, w, ⟨s₀, θ₀, a0, b0, y0.1⟩, ⟨s₁, θ₁, a1, b1, y1.1⟩, y0.2, pot⟩

theorem ty1_of {π : Cusp k (Fin r)} {P : Ideal Zb}
    (h : ∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound r < e ∧ IsDepthZeroSupercuspidalType π P e ϑ) : HasLargePrimeOrderType π 1 P := by
  obtain ⟨e, ϑ, a, b, c⟩ := h
  exact ⟨e, ϑ, a, b, a.one_lt.ne', c⟩

theorem ty1_of_mem_Dz (lo : PolarisedDeformation.K.Lo) (hk : Fd k) (hr : 0 < r) {π : Cusp k (Fin r)} (c : IsUnitaryConjSelfDual π) (a0 : HasLargePrimeOrderType π 1 P₀) (a1 : HasLargePrimeOrderType π 1 P₁) :
    ∀ P ∈ PlacesOverPair k P₀ P₁, HasLargePrimeOrderType π 1 P := fun P a => by
  have key : ∀ {Q : Ideal Zb} (g : G), g ∈ Gal (kp k) → HasLargePrimeOrderType π 1 Q → HasLargePrimeOrderType π 1 (g • Q) := fun {Q} g hg ⟨e, ϑ, x, y, z, w⟩ =>
    ⟨e, _, x, y, z, (lo r k π Q hr hk c.1).2.2.2.2.2.2.2.2.2.2 g hg c |>.2.2.2.2.2.2.2 e ϑ w⟩
  obtain ⟨g, hg, rfl | rfl⟩ := mem_placesOverPair.1 a
  · exact key g hg a0
  · exact key g hg a1

theorem isDepthZeroSupercuspidalType_twist (lo : PolarisedDeformation.K.Lo) (hk : Fd k) (hr : 0 < r) {π π₀ : Cusp k (Fin r)} (u : π.Unitary) (u₀ : π₀.Unitary) {P : Ideal Zb}
    (hP : P.IsMaximal) {z : ℂ} (hc : localComponentClass π (pt k P hP).v = BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z) (localComponentClass π₀ (pt k P hP).v)) {e : ℕ} {ϑ : G → ℂˣ}
    (h : IsDepthZeroSupercuspidalType π₀ P e ϑ) : IsDepthZeroSupercuspidalType π P e ϑ := by
  have ut : IsUnramifiedTwistAt π π₀ P := ⟨hP, z, by
    rw [← kb.nu_eq] at hc; exact hc⟩
  exact ((lo r k π P hr hk u).2.2.2.2.2.2.2.2.2.1 π₀ u₀ ut).2.2 e ϑ h

theorem ap_of_wt {n u : ℕ} (l : ArithProgressionWeights k) (hc : ∀ φ, l.c φ = 0) (hs : ∀ φ, l.st φ = u) {τ : Cusp k (Fin (2 * n + 1))}
    (h : τ.Wt (l.a n)) : HasArithmeticProgressionWeights τ u := fun φ => (h φ).2.trans (kb.univ_map_eq u _ fun i => by
  simp only [ArithProgressionWeights.a, hc, hs, AutomorphicRepresentationsGL.rhoB]
  push_cast
  ring)
end
end PolarisedDeformation.mm2
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct mm2
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl CycExt)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

theorem tT_core (I : SIn) (J : PIn) (seed : Seed) : AutomorphicTensorProduct.TT := by
  intro k _ _ n n' bad hB hn hlt pm pm'
  have hc : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have hk : Fd k := ke.isUnramifiedCMField_of_base k hB
  have uk : IsUnramifiedCMField k := hB.1
  have fk : FiniteDimensional ℚ k := inferInstance
  have m2 : 2 * n + 1 ≠ 2 := by omega
  have m2' : 2 * n' + 1 ≠ 2 := by omega
  have hm : 0 < 2 * n + 1 := Nat.succ_pos _
  have hm' : 0 < 2 * n' + 1 := Nat.succ_pos _
  have hmm : 0 < (2 * n + 1) * (2 * n' + 1) := Nat.mul_pos hm hm'
  have hpv : ∀ v : AutomorphicTensorProduct.Pl k, ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := fun v => by
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
    have := hP
    obtain ⟨p, hp, hpP⟩ := exists_prime_under P
    exact ⟨p, hp, e ▸ (nat_mem_under k P p).2 hpP⟩
  choose pv' pv1 pv2 using hpv
  have hB₀ : ∀ p ∈ bad.image pv', p.Prime := fun p m => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 m; exact pv1 v
  obtain ⟨P₀, p₀, a0, b0, c0, d0, e0, f0, g0⟩ := place_ex hc k fk pm pm' (bad.image pv') hB₀
  obtain ⟨P₁, p₁, a1, b1, c1, d1, e1, f1, g1⟩ := place_ex hc k fk pm pm' (insert p₀ (bad.image pv')) fun p m => by
    rcases Finset.mem_insert.1 m with rfl | m
    · exact b0
    · exact hB₀ p m
  have h : DegreeOnePlacePair k (2 * n + 1) P₀ P₁ p₀ p₁ := ⟨a0, a1, b0, b1, c0, c1, fun e => d1 (e ▸ Finset.mem_insert_self _ _), e0, e1⟩
  obtain ⟨π₀, w0, y0, y1, ps, pot⟩ := seed_two seed pm m2 hk h f0 f1
  obtain ⟨π₀', w0', y0', y1', -, -⟩ := seed_two seed pm' m2' hk h g0 g1
  have t0 := ty1_of_mem_Dz I.lo hk hm w0.1 (ty1_of y0) (ty1_of y1)
  have exT : ∀ {r : ℕ} (hr : 0 < r) (π : Cusp k (Fin r)), π.Unitary →
      (∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound r < e ∧ IsDepthZeroSupercuspidalType π P₀ e ϑ) →
      (∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound r < e ∧ IsDepthZeroSupercuspidalType π P₁ e ϑ) →
      ∃ T : Types k r, T.S1 = S1z k h.h0 h.h1 ∧ ∀ w, T.τ0 w = localComponentClass π w := fun {r} hr π u q0 q1 => by
    have sc : ∀ {P : Ideal Zb} (hP : P.IsMaximal), (∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound r < e ∧ IsDepthZeroSupercuspidalType π P e ϑ) →
        Cu (localComponentClass π (pv k P hP)) ∧ dm (localComponentClass π (pv k P hP)) = r := fun {P} hP ⟨e, ϑ, _, _, ty⟩ => by
      obtain ⟨_, c⟩ := (I.lo r k π P hr hk u).2.2.2.2.2.2.2.2.1 e ϑ ty
      exact ⟨c, BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent π _⟩
    refine ⟨⟨S1z k h.h0 h.h1, ⟨pv k P₀ h.h0, mem_S1z_iff.2 (.inl rfl)⟩, h.sp, fun w => localComponentClass π w, fun w hw => ?_⟩, rfl, fun _ => rfl⟩
    rcases mem_S1z_iff.1 hw with rfl | rfl
    · exact sc h.h0 q0
    · exact sc h.h1 q1
  obtain ⟨T, hT1, hT2⟩ := exT hm π₀ w0.1.1 y0 y1
  obtain ⟨T', hT1', hT2'⟩ := exT hm' π₀' w0'.1.1 y0' y1'
  have hS : T.S = S1z k h.h0 h.h1 ∪ (S1z k h.h0 h.h1).image cv := by rw [Types.S, hT1]
  have hD : DD k (2 * n + 1) T.S (PlacesOverPair k P₀ P₁) := hS ▸ h.dd
  refine ⟨T, T', hT1.trans hT1'.symm, ?_, fun Kb => ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hb
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
    have ev : pv k P hP = v := HeightOneSpectrum.ext e
    have hv' : pv k P hP ∈ T.S := by rw [ev]; exact hv
    have a : P ∈ PlacesOverPair k P₀ P₁ := (hD.iff P hP).2 hv'
    have q : (pv' v : Zb) ∈ P := (nat_mem_under k P _).1 (e ▸ pv2 v)
    rcases h.mem a with c | c
    · have := prime_uniq hP (pv1 v) b0 q c
      exact d0 (this ▸ Finset.mem_image_of_mem _ hb)
    · have := prime_uniq hP (pv1 v) b1 q c
      exact d1 (this ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb))
  · obtain ⟨kk, kg, kq⟩ := Nat.exists_infinite_primes (Kb + (2 * n' + 1) + p₀ + p₁ + 3)
    have hp : PrimeRankParameters (2 * n + 1) (2 * n' + 1) kk := ⟨pm, pm', kq, m2, by omega, by omega, by omega, by omega⟩
    have hkD : ∀ P ∈ PlacesOverPair k P₀ P₁, (kk : Zb) ∉ P := fun P a c => by
      rcases h.mem a with x | x
      · have := prime_uniq (h.isMaximal_of_mem_primeSet a) kq b0 c x; omega
      · have := prime_uniq (h.isMaximal_of_mem_primeSet a) kq b1 c x; omega
    refine ⟨⟨fun _ => 0, fun _ => (2 * n + 1) * kk, by simp, fun _ => rfl⟩,
      ⟨fun _ => 0, fun _ => (2 * n + 1) ^ 2 * kk, by simp, fun _ => rfl⟩, fun φ => ⟨rfl, rfl, ?_, ?_⟩, fun τ τ' hτ hτ' hH => ?_⟩
    · show Kb ≤ (2 * n + 1) * kk
      nlinarith
    · show (2 * n + 1) * ((2 * n + 1) * kk) ≤ (2 * n + 1) ^ 2 * kk
      exact le_of_eq (by ring)
    obtain ⟨z, uτ, cjτ, wτ, clτ⟩ := hτ
    obtain ⟨z', uτ', cjτ', wτ', clτ'⟩ := hτ'
    have cτ : IsUnitaryConjSelfDual τ := ⟨uτ, inferInstance, cjτ⟩
    have cτ' : IsUnitaryConjSelfDual τ' := ⟨uτ', inferInstance, cjτ'⟩
    have s0 : pv k P₀ h.h0 ∈ T.S1 := hT1 ▸ mem_S1z_iff.2 (.inl rfl)
    have s1 : pv k P₁ h.h1 ∈ T.S1 := hT1 ▸ mem_S1z_iff.2 (.inr rfl)
    have s0' : pv k P₀ h.h0 ∈ T'.S1 := hT1' ▸ mem_S1z_iff.2 (.inl rfl)
    have s1' : pv k P₁ h.h1 ∈ T'.S1 := hT1' ▸ mem_S1z_iff.2 (.inr rfl)
    have ty0 : ∀ {e ϑ}, IsDepthZeroSupercuspidalType π₀ P₀ e ϑ → IsDepthZeroSupercuspidalType τ P₀ e ϑ := fun y =>
      isDepthZeroSupercuspidalType_twist I.lo hk hm uτ w0.1.1 h.h0 ((clτ _ s0).trans (by rw [hT2])) y
    have ty1 : ∀ {e ϑ}, IsDepthZeroSupercuspidalType π₀ P₁ e ϑ → IsDepthZeroSupercuspidalType τ P₁ e ϑ := fun y =>
      isDepthZeroSupercuspidalType_twist I.lo hk hm uτ w0.1.1 h.h1 ((clτ _ s1).trans (by rw [hT2])) y
    have ty0' : ∀ {e ϑ}, IsDepthZeroSupercuspidalType π₀' P₀ e ϑ → IsDepthZeroSupercuspidalType τ' P₀ e ϑ := fun y =>
      isDepthZeroSupercuspidalType_twist I.lo hk hm' uτ' w0'.1.1 h.h0 ((clτ' _ s0').trans (by rw [hT2'])) y
    have ty1' : ∀ {e ϑ}, IsDepthZeroSupercuspidalType π₀' P₁ e ϑ → IsDepthZeroSupercuspidalType τ' P₁ e ϑ := fun y =>
      isDepthZeroSupercuspidalType_twist I.lo hk hm' uτ' w0'.1.1 h.h1 ((clτ' _ s1').trans (by rw [hT2'])) y
    have up1 : ∀ {r : ℕ} {a b : Cusp k (Fin r)} {P : Ideal Zb}, (∀ {e ϑ}, IsDepthZeroSupercuspidalType a P e ϑ → IsDepthZeroSupercuspidalType b P e ϑ) →
        (∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound r < e ∧ IsDepthZeroSupercuspidalType a P e ϑ) → HasLargePrimeOrderType b 1 P := fun f ⟨e, ϑ, x, y, w⟩ =>
      ⟨e, ϑ, x, y, x.one_lt.ne', f w⟩
    have fτ : TypedForm ((2 * n + 1) * kk) τ (PlacesOverPair k P₀ P₁) := ⟨cτ, ap_of_wt _ (fun _ => rfl) (fun _ => rfl) wτ,
      ty1_of_mem_Dz I.lo hk hm cτ (up1 ty0 y0) (up1 ty1 y1)⟩
    have fτ' : TypedForm ((2 * n + 1) ^ 2 * kk) τ' (PlacesOverPair k P₀ P₁) := ⟨cτ', ap_of_wt _ (fun _ => rfl) (fun _ => rfl) wτ',
      ty1_of_mem_Dz I.lo hk hm' cτ' (up1 ty0' y0') (up1 ty1' y1')⟩
    have same : ∃ P ∈ PlacesOverPair k P₀ P₁, HaveTypesOfSameOrder π₀ τ P := by
      obtain ⟨e, ϑ, x, y, w⟩ := y0
      exact ⟨P₀, left_mem_placesOverPair h, e, ϑ, ϑ, x, y, w, ty0 w⟩
    have st := stage I hp hk uk hkD hD (left_mem_placesOverPair h) (mem1 h) h.far w0 t0 ⟨P₀, left_mem_placesOverPair h, ps⟩ pot hm hm' hmm fτ fτ' same hH
    obtain ⟨σ, uσ, wσ, sσ, bσ⟩ := end_patch J uk T.S (cf τ hm) (cf τ' hm') uτ uτ' fun B => by
      obtain ⟨k₁, _, _, s₁, σ₁, η₁, C, t, t', Sg, u₁, hB, L, -⟩ := st B
      exact ⟨k₁, inferInstance, inferInstance, s₁, σ₁, η₁, C, cf t hm, cf t' hm', cf Sg hmm, u₁, hB, L⟩
    obtain ⟨k₁, _, _, s₁, σ₁, η₁, C, t, t', Sg, u₁, -, L, Lf, _, hLe, x, x', y, tw, ux, ux', uy, bx, bx', by', par⟩ := st ∅
    have bs := bσ k₁ C.le _ _ _ L
    have rk : σ.rk = (2 * n + 1) * (2 * n' + 1) := by
      have := ((J.wo k k₁ C.le {σ} {σ} {cf Sg hmm} {cf Sg hmm}).2 bs).2.1
      simpa [rank] using this.symm
    obtain ⟨σ', rfl⟩ := AutomorphicTensorProduct.exists_cusp_cast_cf_eq σ hmm rk
    exact ⟨cf σ' hmm, uσ, wσ, sσ, Lf, inferInstance, C.le.trans hLe, x, x', y, tw, ⟨ux, bx⟩, ⟨ux', bx'⟩,
      ⟨uy, weakBaseChange_trans₂ J.wo bs by'⟩, par⟩

theorem tT (main : M.Main) (pde : M.Pde) (seed : Seed) (up : K.Up) (lo : K.Lo) (lg : K.WeakTensorLocalConsequences) (bc : K.BaseChangeSupercuspidalSplit) (quad : AutomorphicTensorProduct.Quad)
    (lgn : AutomorphicTensorProduct.WeakProductFinitePlacesNonunitary) (cs : AutomorphicTensorProduct.SupportCharsFromGamma) (pl : AutomorphicTensorProduct.Places) (gl : BaseChangeAndInduction.Glob) (pt : BaseChangeAndInduction.PatchI) (ds : BaseChangeAndInduction.Desc) (bw : BaseChangeAndInduction.BCw)
    (ls : BaseChangeAndInduction.WeakLiftSplitExactness) (wo : BaseChangeAndInduction.WeakLiftFormalProperties) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) : AutomorphicTensorProduct.TT :=
  tT_core ⟨main, pde, up, lo, lg, bc, quad, wo, sm⟩ ⟨lgn, cs, gl, pt, ds, bw, ls, wo, sm, pl⟩ seed

end PolarisedDeformation
end
end
