import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.AuxiliaryPlace
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.RestrictionLemmas
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.ExistenceOfForms
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.AuxiliaryLevel
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
section

open CategoryTheory groupCohomology
open ArithmeticGroupCohomology ArithmeticGroupCohomology.CupProductInjectivity₂
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DerivedPatching
namespace FiniteDetectionOfClasses
variable {S T Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢]

theorem isCocycle_iCocycles₃ {k G : Type} [CommRing k] [Group G] (M : Rep.{0} k G) (n : ℕ) (z : cocycles M n) :
    IsCoc M n (iCocycles M n z) := ArithmeticGroupCohomology.CocyclesAsFunctions.d_hom_iCocycles_eq_zero M n z

def cocycleRestrictComponent (hC : CompTest) (L : Level S 𝒢) (a : L.Act T) (ι : Γ →* 𝒢) (N : Type) [AddCommGroup N] [Module S N] (n : ℕ)
    (R : Set 𝒢) (hR : ∀ g, ∃ γ, ∃ y ∈ R, y⁻¹ * (ι γ * g) ∈ L.K) (z : cocycles (coef a N ι) n) (g : 𝒢) :
    cocycles (compRep L ι g N) n :=
  cocyclesMk (fun γ => (iCocycles _ n z fun i => (γ i).1 : Fn a N).val g)
    ((hC S T Γ 𝒢 L a ι N n _ R hR (isCocycle_iCocycles₃ _ n z)).2 g).1

theorem iCocycles_cocycleRestrictComponent (hC : CompTest) (L : Level S 𝒢) (a : L.Act T) (ι : Γ →* 𝒢) (N : Type) [AddCommGroup N] [Module S N] (n : ℕ)
    (R : Set 𝒢) (hR : ∀ g, ∃ γ, ∃ y ∈ R, y⁻¹ * (ι γ * g) ∈ L.K) (z : cocycles (coef a N ι) n) (g : 𝒢) :
    iCocycles (compRep L ι g N) n (cocycleRestrictComponent hC L a ι N n R hR z g) =
      fun γ : Fin n → stabAt ι L.K g => Fn.val (a := a) (N := N) (iCocycles (coef a N ι) n z fun i => (γ i).1) g :=
  iCocycles_mk _ ((hC S T Γ 𝒢 L a ι N n _ R hR (isCocycle_iCocycles₃ _ n z)).2 g).1

theorem comp_inj (hC : CompTest) (L : Level S 𝒢) (a : L.Act T) (ι : Γ →* 𝒢) (N : Type) [AddCommGroup N] [Module S N]
    (n : ℕ) (R : Set 𝒢) (hR : ∀ g, ∃ γ, ∃ y ∈ R, y⁻¹ * (ι γ * g) ∈ L.K) :
    ∃ f : coh a N ι n → ∀ g : R, groupCohomology (compRep L ι g.1 N) n, Function.Injective f := by
  let rp := Function.surjInv (pi_surj (coef a N ι) n)
  have hrp : ∀ x, π _ n (rp x) = x := Function.surjInv_eq _
  refine ⟨fun x g => π _ n (cocycleRestrictComponent hC L a ι N n R hR (rp x) g.1), fun x y h => ?_⟩
  have key := (hC S T Γ 𝒢 L a ι N n _ R hR (isCocycle_iCocycles₃ _ n (rp x - rp y))).1 fun g hg => by
    have e := congrFun h ⟨g, hg⟩
    have e0 := (pi_zero_iff _ n (cocycleRestrictComponent hC L a ι N n R hR (rp x) g - cocycleRestrictComponent hC L a ι N n R hR (rp y) g)).1
      (by rw [map_sub]; exact sub_eq_zero.2 e)
    rw [map_sub] at e0
    have e1 := iCocycles_cocycleRestrictComponent hC L a ι N n R hR (rp x) g
    have e2 := iCocycles_cocycleRestrictComponent hC L a ι N n R hR (rp y) g
    rw [e1, e2] at e0
    convert e0 using 1
    funext γ
    rw [map_sub]
    rfl
  have := (pi_zero_iff _ n _).2 key
  rw [map_sub, hrp, hrp] at this
  exact sub_eq_zero.1 this

section loc
variable {K' K : Subgroup 𝒢} (ι : Γ →* 𝒢) (g : 𝒢)

def sub' (K' K : Subgroup 𝒢) : Subgroup (stabAt ι K g) := (K'.subgroupOf K).comap (toLev ι K g)

def stabilizerSubgroupEquivComap (hle : K' ≤ K) : sub' ι g K' K ≃* K'.comap ((MulAut.conj g⁻¹).toMonoidHom.comp ι) where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hle y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem loc_fin (hF : FinLoc) (hI : FinLocI) (hT : TopFin) {n l r : ℕ} (hle : K' ≤ K) (hn : (K'.subgroupOf K).Normal)
    (hi : ¬ l ∣ K'.relIndex K) (X : Geom ι K' n) (hl : l.Prime) (M : Rep.{0} ℤ (stabAt ι K g)) (hf : Finite M.V)
    (ht : ∀ x : M.V, (l ^ r : ℤ) • x = 0) (j : ℕ) :
    Finite (groupCohomology M j) ∧ (n < j → Subsingleton (groupCohomology M j)) := by
  have hd : (sub' ι g K' K).index ∣ K'.relIndex K := by
    have h1 := Subgroup.relIndex_dvd_index_of_normal (K'.subgroupOf K) (toLev ι K g).range
    rw [sub', Subgroup.index_comap]
    exact h1
  have h0 : K'.relIndex K ≠ 0 := fun e => hi (e ▸ dvd_zero l)
  refine hI _ (sub' ι g K' K) n l r M (hn.comap _) ⟨fun e => h0 (by simpa [e] using hd)⟩ (fun c => hi (c.trans hd)) hl hf ht
    (fun M' j' f' t' => ?_) j
  let e := stabilizerSubgroupEquivComap ι g hle
  let B : Rep.{0} ℤ (K'.comap ((MulAut.conj g⁻¹).toMonoidHom.comp ι)) := Rep.res e.symm.toMonoidHom M'
  let c := ModularityOverCMFields.TorsionCohomologyFiniteness.cohEq e M' B (AddEquiv.refl _) (fun x y => by simp [B, Rep.res]) j'
  obtain ⟨u, v⟩ := hF Γ 𝒢 ι K' n X g l r B hT hl f' t' j'
  exact ⟨Finite.of_equiv _ c.symm.toEquiv, fun h => haveI := v h; c.toEquiv.injective.subsingleton⟩

theorem comp_fin (hF : FinLoc) (hI : FinLocI) (hT : TopFin) (hS : ScalInd) {n l r : ℕ} (L : Level S 𝒢) {K' : Subgroup 𝒢}
    (hle : K' ≤ L.K) (hn : (K'.subgroupOf L.K).Normal) (hi : ¬ l ∣ K'.relIndex L.K) (X : Geom ι K' n) (hl : l.Prime)
    (N : Type) [AddCommGroup N] [Module S N] (hf : Finite N) (hr : ∀ x : N, l ^ r • x = 0) (j : ℕ) :
    Finite (groupCohomology (compRep L ι g N) j) ∧ (n < j → Subsingleton (groupCohomology (compRep L ι g N) j)) := by
  obtain ⟨e⟩ := hS ℤ S _ (compRep L ι g N) j
  obtain ⟨u, v⟩ := loc_fin ι g hF hI hT hle hn hi X hl (resSc ℤ (compRep L ι g N)) hf (fun x => by
    have e2 : ∀ y : N, ((l : ℤ) ^ r) • y = 0 := fun y => by
      rw [← Nat.cast_pow, natCast_zsmul]
      exact hr y
    exact e2 x) j
  exact ⟨Finite.of_equiv _ e.toEquiv, fun h => haveI := v h; e.symm.toEquiv.injective.subsingleton⟩

theorem cov_fin (hF : FinLoc) (hI : FinLocI) (hT : TopFin) (hS : ScalInd) (hC : CompTest) {n l r : ℕ} (L : Level S 𝒢)
    (a : L.Act T) {K' : Subgroup 𝒢} (hle : K' ≤ L.K) (hn : (K'.subgroupOf L.K).Normal) (hi : ¬ l ∣ K'.relIndex L.K)
    (X : Geom ι K' n) (hl : l.Prime) (N : Type) [AddCommGroup N] [Module S N] (hf : Finite N) (hr : ∀ x : N, l ^ r • x = 0)
    (j : ℕ) : Finite (coh a N ι j) ∧ (n < j → Subsingleton (coh a N ι j)) := by
  obtain ⟨s, hs⟩ := X.cls
  obtain ⟨f, inj⟩ := comp_inj hC L a ι N j (s : Set 𝒢) fun g => by
    obtain ⟨γ, y, hy, e⟩ := hs g
    exact ⟨γ, y, hy, hle e⟩
  have hh := fun g : (s : Set 𝒢) => comp_fin ι g.1 hF hI hT hS L hle hn hi X hl N hf hr j
  refine ⟨?_, fun h => ?_⟩
  · have := fun g => (hh g).1
    exact Finite.of_injective f inj
  · have := fun g => (hh g).2 h
    exact inj.subsingleton
end loc
end FiniteDetectionOfClasses
end DerivedPatching
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open ArithmeticGroupCohomology (prodGL prodSubgroupPGL localComponentGL)

noncomputable section
namespace DerivedPatching
open PermutationModuleMap FiniteDetectionOfClasses in
theorem FiniteDetectionOfClasses.fin_any (h1 : ArithmeticGroupCohomology.TopFin) (h2 : ArithmeticGroupCohomology.GeometryPGL) (h3 : ArithmeticGroupCohomology.NeatLevelPGL) (h5 : ArithmeticGroupCohomology.CompTest) (h6 : B.AuxiliaryPlaceExists₄) (l : ℕ) (F : Fld)
    [NumberField F] [IsCMField F] (S T : Type) [CommRing S] [CommRing T] [Algebra S T] (L : ArithmeticGroupCohomology.Level S (ArithmeticGroupCohomology.PGa F))
    (a : L.Act T) (N : Type) [AddCommGroup N] [Module S N] (j : ℕ) (hl : l.Prime) (hL : PolarisedDeformation.Lrg 5 l F) (hK : ArithmeticGroupCohomology.IsLevelPGL L.K)
    (hf : Finite N) (hr' : ∃ r, ∀ x : N, l ^ r • x = 0) : Finite (ArithmeticGroupCohomology.coh a N (ArithmeticGroupCohomology.rationalToAdelicPGL F) j) ∧
      (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) < j → Subsingleton (ArithmeticGroupCohomology.coh a N (ArithmeticGroupCohomology.rationalToAdelicPGL F) j)) := by
  obtain ⟨r, hr⟩ := hr'
  obtain ⟨hKle, J, hJ, hJK⟩ := hK
  obtain ⟨w, p, -, hp, hp2, pw, pw2, hq⟩ := h6 l F ∅ hl hL
  have hlev := lev (∅ : Finset (TameTaylorWilesSystems.Pl F)) (Finset.notMem_empty w)
  have hneatEmpty : ArithmeticGroupCohomology.IsTorsionFreeLevel (ArithmeticGroupCohomology.rationalToAdelicPGL F) (prodSubgroupPGL (IwahoriCongruenceLevel₂ (∅ : Finset (TameTaylorWilesSystems.Pl F)) w)) := h3 F (IwahoriCongruenceLevel₂ ∅ w) w p hp hp2 pw pw2
    (fun k hk i j => by
      rw [Jc_self_eq_Cw] at hk
      exact ((mem_principalCongruenceSubgroupAt w).1 hk).2 i j) (hlev.1 w).2
  have neat : ArithmeticGroupCohomology.IsTorsionFreeLevel (ArithmeticGroupCohomology.rationalToAdelicPGL F) (prodSubgroupPGL (IwahoriCongruenceLevel₂ (∅ : Finset (TameTaylorWilesSystems.Pl F)) w) ⊓ L.K) := fun g γ h => hneatEmpty g γ h.1
  obtain ⟨X, -⟩ := h2 F _ (lev_aux hKle hJ hJK w) neat
  exact cov_fin (ArithmeticGroupCohomology.rationalToAdelicPGL F) (ArithmeticGroupCohomology.finLoc_of ArithmeticGroupCohomology.geomRestr ArithmeticGroupCohomology.resInj ArithmeticGroupCohomology.scalInd) (ArithmeticGroupCohomology.finLocI ArithmeticGroupCohomology.resInj ArithmeticGroupCohomology.scalInd) h1 ArithmeticGroupCohomology.scalInd
    h5 L a inf_le_right (normal_aux hKle w) (idx_aux hl hKle hq) X hl N hf hr j

theorem cohomology_finite_of_neat_auxiliary (h1 : ArithmeticGroupCohomology.TopFin) (h2 : ArithmeticGroupCohomology.GeometryPGL) (h3 : ArithmeticGroupCohomology.NeatLevelPGL) (_h4 : ArithmeticGroupCohomology.DoubleCosetFinitePGL) (h5 : ArithmeticGroupCohomology.CompTest) (h6 : B.AuxiliaryPlaceExists₄) : A1f := by
  intro l F _ S _ D c I ϖ Y N _ _ j hl hb hL hf hr
  obtain ⟨cmI, -⟩ := PolarisedDeformation.fd_cm F hb.1
  have hlev : ArithmeticGroupCohomology.IsLev (IwahoriLevelOn D) := ⟨fun u => ⟨PermutationModuleMap.isOpen_iwahoriLevelOn D u, PermutationModuleMap.Jw_le_integralGL2 D u⟩,
    D.finite_toSet.subset fun u hu => by
      by_contra cc
      exact hu (by rw [IwahoriLevelOn, if_neg (by simpa using cc), TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃])⟩
  have := FiniteDetectionOfClasses.fin_any h1 h2 h3 h5 h6 l F S _ Y.L Y.a N j hl hL (Y.hK ▸
    ⟨Subgroup.map_mono fun g hg => PermutationModuleMap.mem_prodGL_iff₂.2 fun u => hlev.1 u |>.2 (PermutationModuleMap.mem_prodGL_iff₂.1 hg u), IwahoriLevelOn D, hlev, le_rfl⟩) hf hr
  rwa [FiniteDetectionOfClasses.card_complexPlaces_eq_finrank_realSubfield] at this

end DerivedPatching
end
end
