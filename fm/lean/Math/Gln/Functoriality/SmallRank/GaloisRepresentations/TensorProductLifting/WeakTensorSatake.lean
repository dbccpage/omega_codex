import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.EnlargingTypes
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.mm2
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp Fixes Hecke incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k]

theorem sup_core' (lg : AutomorphicTensorProduct.WeakProductFinitePlacesNonunitary) (cs : AutomorphicTensorProduct.SupportCharsFromGamma) {X Z A : Isob k} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z)
    (h : IsWeakTensorProduct₂ X Z A) (r3 : rank A = rank X * rank Z) (u : AutomorphicTensorProduct.Pl k)
    {P Q : Multiset (Chr (ptV k u))} (hP : ∀ χ ∈ P, Continuous χ) (hQ : ∀ χ ∈ Q, Continuous χ)
    (eP : isobaricSupport X u = P.map ch) (eQ : isobaricSupport Z u = Q.map ch) : isobaricSupport A u = prC P Q := by
  obtain ⟨c, hc⟩ := lg k X Z A uX uZ h
  have G := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good u
  have H : ∀ χ : Chr (ptV k u), Continuous χ → MeromorphicEq (multisetGammaFactor ((isobaricSupport A u).map (tw χ)) {ch 1} (ψv u))
      fun s => c u * multisetGammaFactor ((isobaricSupport X u).map (tw χ)) (isobaricSupport Z u) (ψv u) s := fun χ kχ => by
    have := (hc u).2 χ kχ
    unfold isobaricTwistedLocalGamma at this
    rwa [isobaricSupport_one] at this
  have key := cs (ptV k u) (ψv u) (isobaricSupport A u) (isobaricSupport X u) (isobaricSupport Z u) (c u) G (cus_supI_isobaric _ _) (cus_supI_isobaric _ _) (cus_supI_isobaric _ _)
    (hc u).1 H
  have cnt : ∀ μ : Chr (ptV k u), Continuous μ → (isobaricSupport A u).count (ch μ) = (prC P Q).count (ch μ) := fun μ kμ => by
    have := key μ⁻¹ (TensorLocalData.cont_inv' kμ)
    have e0 : (μ⁻¹)⁻¹ = μ := inv_inv μ
    rw [e0, eP, eQ, FF_map_ch_eq_sum_card_filter] at this
    rw [this, count_charProduct]
  have mem : ∀ d ∈ prC P Q, ∃ μ : Chr (ptV k u), Continuous μ ∧ d = ch μ := fun d m => by
    obtain ⟨α, a, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨β, b, rfl⟩ := Multiset.mem_map.1 m
    exact ⟨_, (hP α a).mul (hQ β b), rfl⟩
  have le : prC P Q ≤ isobaricSupport A u := Multiset.le_iff_count.2 fun d => by
    by_cases m : d ∈ prC P Q
    · obtain ⟨μ, kμ, rfl⟩ := mem d m
      exact (cnt μ kμ).ge
    · simp [Multiset.count_eq_zero_of_notMem m]
  obtain ⟨R, eR⟩ := Multiset.le_iff_exists_add.1 le
  have r1 := rk_isobaricSupport A u
  have r2 := rk_charProduct hP hQ
  have r4 := rk_isobaricSupport X u
  have r5 := rk_isobaricSupport Z u
  rw [eP, rk_map_ch_eq_card hP] at r4
  rw [eQ, rk_map_ch_eq_card hQ] at r5
  have r6 : rk (isobaricSupport A u) = rk (prC P Q) + rk R := by rw [eR]; simp [rk]
  have r7 : rk R = 0 := by rw [r1, r3, r2, ← r4, ← r5] at r6; omega
  have r8 : R = 0 := Multiset.eq_zero_of_forall_notMem fun c m => by
    have p : 0 < dm c := (cus_supI_isobaric A u c (by rw [eR]; exact Multiset.mem_add.2 (.inr m))).pos
    have := Multiset.sum_eq_zero_iff.1 r7 _ (Multiset.mem_map_of_mem _ m)
    omega
  rw [eR, r8, add_zero]

def normPowerSumClasses (x : WeilDeligneTheory.Pt) (X Y : Multiset ℂ) : Multiset (Cl x) := X.bind fun a => Y.map fun b => ch (nu x (a + b))

theorem prC_map_nu (x : WeilDeligneTheory.Pt) (X Y : Multiset ℂ) : prC (X.map (nu x)) (Y.map (nu x)) = normPowerSumClasses x X Y := by
  simp only [prC, normPowerSumClasses, Multiset.bind_map, Multiset.map_map, Function.comp_def, nu_add]

theorem zz_eq_map_pull_of_split {k' : Fld} [NumberField k'] {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    {e : (ptV k v).K ≃+* (ptV k' w).K} (hs : IsSplitCompletionIso (incl h) v w e) (hf : fd h w = 1) (X Y : Multiset ℂ) :
    normPowerSumClasses (ptV k' w) X Y = (normPowerSumClasses (ptV k v) X Y).map (pull e.symm.toRingHom) := by
  simp only [normPowerSumClasses, Multiset.map_bind, Multiset.map_map, Function.comp_def, BaseChangeAndInduction.QuadraticBaseChangeDatum.pullNu hs hf]

theorem map_gv_zz_eq_tens (v : AutomorphicTensorProduct.Pl k) (X Y : Multiset ℂ) : (normPowerSumClasses (ptV k v) X Y).map (TensorLocalData.gv _) =
    tens (X.map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) (Y.map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) := by
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
  simp only [normPowerSumClasses, tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, TensorLocalData.gv_ptV_ch_nu_eq_qv_cpow]
  refine Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => ?_
  rw [neg_add, Complex.cpow_add _ _ q0]

theorem sph_Z (G : BaseChangeAndInduction.Glob) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) {v : AutomorphicTensorProduct.Pl k} (s : (π.loc v).Sph) :
    ∃ Z : Multiset ℂ, sat (π.loc v) = Z.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧
      supp (localComponentClass π v) = Z.map fun z => ch (nu _ z) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, sph, -⟩ := G k n π v hn
  exact (sph s).2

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
variable {k : Fld} [NumberField k]

theorem satI_singleton₃ (π : CF k) (v : AutomorphicTensorProduct.Pl k) : satI {π} v = sat (π.f.loc v) := by simp [satI]
theorem supI_singleton₂ (π : CF k) (v : AutomorphicTensorProduct.Pl k) : isobaricSupport {π} v = supp (localComponentClass π.f v) := by simp [isobaricSupport]
theorem tens_pow (s t : Multiset ℂ) (f : ℕ) : (tens s t).map (· ^ f) = tens (s.map (· ^ f)) (t.map (· ^ f)) := by
  simp only [tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, mul_pow]

theorem satI_eq_map_supI (Gl : BaseChangeAndInduction.Glob) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (hs : SphI A v) : satI A v = (isobaricSupport A v).map (TensorLocalData.gv _) := by
  rw [satI, isobaricSupport, Multiset.map_bind]
  refine Multiset.bind_congr fun π m => ?_
  obtain ⟨Zs, hsat, hsupp⟩ := sph_Z Gl π.f π.2 (hs π m)
  rw [hsat, hsupp, Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ => (TensorLocalData.gv_ptV_ch_nu_eq_qv_cpow v z).symm

theorem sph_ae' (A : Isob k) : ∀ᶠ v in cofinite, SphI A v := by
  have : ∀ᶠ v in cofinite, ∀ π ∈ A.toFinset, (π.f.loc v).Sph :=
    (Filter.eventually_all_finset _).2 fun π _ => BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π.f
  exact this.mono fun v h π m => h π (Multiset.mem_toFinset.2 m)

theorem exists_place_above₄ {k' : Fld} [NumberField k'] (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : ∃ w : AutomorphicTensorProduct.Pl k', und h w = v := by
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
  refine ⟨(pt k' P hP).v, (ke.under_place_point_of_le k k' P hP h).trans (IsDedekindDomain.HeightOneSpectrum.ext e)⟩

structure QuadraticLiftData {k₁ : Fld} [NumberField k₁] (S : Finset (AutomorphicTensorProduct.Pl k)) (τ τ' : CF k) (h : k ≤ k₁) (t t' Sg : CF k₁) : Prop where
  ut : t.f.Unitary
  ut' : t'.f.Unitary
  uS : Sg.f.Unitary
  bt : WBC h {τ} {t}
  bt' : WBC h {τ'} {t'}
  wt : IsWeakTensorProduct₂ {t} {t'} {Sg}
  rk : Sg.rk = t.rk * t'.rk
  sph : ∀ w, und h w ∉ S → (t.f.loc w).Sph → (t'.f.loc w).Sph → (Sg.f.loc w).Sph

section
variable {k₁ : Fld} [NumberField k₁] {S : Finset (AutomorphicTensorProduct.Pl k)} {τ τ' : CF k} {h : k ≤ k₁} {t t' Sg : CF k₁}
theorem QuadraticLiftData.sat (L : QuadraticLiftData S τ τ' h t t' Sg) : ∀ᶠ w in cofinite,
    satI {Sg} w = (tens (satI {τ} (und h w)) (satI {τ'} (und h w))).map (· ^ fd h w) := by
  filter_upwards [L.wt, L.bt, L.bt'] with w a b c
  rw [a, b, c, tens_pow]
end

theorem weakBaseChange_of_satake {k₁ : Fld} [NumberField k₁] {h : k ≤ k₁} {A : Isob k} {B : Isob k₁} {T : AutomorphicTensorProduct.Pl k → Multiset ℂ}
    (hA : ∀ᶠ v in cofinite, satI A v = T v) (hB : ∀ᶠ w in cofinite, satI B w = (T (und h w)).map (· ^ fd h w)) :
    WBC h A B := by
  filter_upwards [hB, BaseChangeAndInduction.eventually_placeUnder (h := h) hA] with w a b
  rw [a, b]

end PolarisedDeformation.mm2
end
end
