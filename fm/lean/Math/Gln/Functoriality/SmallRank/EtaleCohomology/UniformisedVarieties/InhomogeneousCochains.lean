import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.ShortComplexDuality
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Sheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.CartesianArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.EtaleSectionsNaturality
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ShriekUnit
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.InductionLemmas
section
open CategoryTheory groupHomology
noncomputable section
namespace UniformisedCohomology
open InhomogeneousChains₂
section
variable (Λ : Type) [CommRing Λ] (G S : Type) [Group G] [MulAction G S]

abbrev cochainsOf : CochainComplex (ModuleCat.{0} Λ) ℕ := groupCohomology.inhomogeneousCochains (funRep Λ G S)

variable {G}
def pairFun : (S → Λ) ≃ₗ[Λ] Module.Dual Λ (MonoidAlgebra Λ S) :=
  (Finsupp.llift Λ Λ Λ S).trans (MonoidAlgebra.coeffLinearEquiv Λ).dualMap

variable {Λ S}
lemma pairFun_apply (a : S → Λ) (x : MonoidAlgebra Λ S) :
    pairFun Λ S a x = Finsupp.linearCombination Λ a x.coeff := by
  simp [pairFun, Finsupp.linearCombination, Finsupp.lift_apply, Finsupp.llift_apply]

lemma pairFun_single (a : S → Λ) (s : S) (x : Λ) : pairFun Λ S a (MonoidAlgebra.single s x) = x * a s := by
  simp [pairFun_apply]

variable (Λ G S) in
def pairChain (n : ℕ) : ((Fin n → G) → S → Λ) ≃ₗ[Λ] Module.Dual Λ (Chain Λ G S n) :=
  (LinearEquiv.piCongrRight fun _ => pairFun Λ S).trans (Finsupp.lsum Λ)

omit [Group G] [MulAction G S] in
lemma pairChain_single (n : ℕ) (f : (Fin n → G) → S → Λ) (g : Fin n → G) (a : MonoidAlgebra Λ S) :
    pairChain Λ G S n f (Finsupp.single g a) = pairFun Λ S (f g) a := by
  simp [pairChain]

variable (Λ G S) in
def dFun (n : ℕ) (f : (Fin n → G) → S → Λ) : (Fin (n + 1) → G) → S → Λ := fun g s =>
  f (fun i => g i.succ) ((g 0)⁻¹ • s) +
    Finset.univ.sum fun j : Fin (n + 1) => (-1 : Λ) ^ ((j : ℕ) + 1) * f (Fin.contractNth j (· * ·) g) s

lemma adj_succ (n : ℕ) (f : (Fin n → G) → S → Λ) (y : Chain Λ G S (n + 1)) :
    pairChain Λ G S (n + 1) (dFun Λ G S n f) y = pairChain Λ G S n f (dChain Λ G S n y) := by
  refine chain_induction (P := fun y => pairChain Λ G S (n + 1) (dFun Λ G S n f) y =
    pairChain Λ G S n f (dChain Λ G S n y)) Λ y
    (by rw [map_zero, map_zero, map_zero]) (fun a b ha hb => by simp only [map_add, ha, hb]) fun g s x => ?_
  rw [pairChain_single, d_single, map_add, map_sum, pairChain_single, pairFun_single, pairFun_single]
  simp only [map_smul, pairChain_single, pairFun_single, dFun, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

set_option backward.isDefEq.respectTransparency false in
lemma d_eq_dFun (n : ℕ) (f : (Fin n → G) → S → Λ) (g : Fin (n + 1) → G) (s : S) :
    ((inhomogeneousCochains.d (funRep Λ G S) n).hom f g : S → Λ) s = dFun Λ G S n f g s := by
  rw [inhomogeneousCochains.d_hom_apply]
  change ((funRep Λ G S).ρ (g 0) (f fun i => g i.succ) : S → Λ) s +
    ((Finset.univ.sum fun j : Fin (n + 1) => (-1 : Λ) ^ ((j : ℕ) + 1) • (f (Fin.contractNth j (· * ·) g) : S → Λ)) :
      S → Λ) s = _
  rw [Finset.sum_apply]
  rfl

variable (Λ G S) in
set_option backward.isDefEq.respectTransparency false in
def pairCo (n : ℕ) : (cochainsOf Λ G S).X n ≃ₗ[Λ] Module.Dual Λ ((chainsOf Λ G S).X n) :=
  pairChain Λ G S n

set_option backward.isDefEq.respectTransparency false in
lemma pairCo_adj (i j : ℕ) (x : (cochainsOf Λ G S).X i) (y : (chainsOf Λ G S).X j) :
    pairCo Λ G S j ((cochainsOf Λ G S).d i j x) y = pairCo Λ G S i x ((chainsOf Λ G S).d j i y) := by
  by_cases h : i + 1 = j
  · subst h
    rw [AugmentedChainBoundaries.d_chainsOf, groupCohomology.inhomogeneousCochains.d_def]
    have : (inhomogeneousCochains.d (funRep Λ G S) i).hom x = dFun Λ G S i x :=
      funext fun g => funext fun s => d_eq_dFun i x g s
    exact (congrArg (fun c => pairChain Λ G S (i + 1) c y) this).trans (adj_succ i x y)
  · rw [(cochainsOf Λ G S).shape i j h, (chainsOf Λ G S).shape j i h]
    simp

variable {T U : Type} [MulAction G T] [MulAction G U]

abbrev mapChain (f : Rep.ofMulAction Λ G T ⟶ Rep.ofMulAction Λ G U) (n : ℕ) : Chain Λ G T n →ₗ[Λ] Chain Λ G U n :=
  ((chainsMap (A := Rep.ofMulAction Λ G T) (B := Rep.ofMulAction Λ G U) (MonoidHom.id G) f).f n).hom

set_option backward.isDefEq.respectTransparency false in
lemma mapChain_single (f : Rep.ofMulAction Λ G T ⟶ Rep.ofMulAction Λ G U) (n : ℕ) (g : Fin n → G)
    (a : MonoidAlgebra Λ T) : mapChain f n (Finsupp.single g a) = Finsupp.single g (f.hom a) :=
  chainsMap_f_single (A := Rep.ofMulAction Λ G T) (B := Rep.ofMulAction Λ G U) (MonoidHom.id G) f n g a

set_option backward.isDefEq.respectTransparency false in
lemma pair_map (f : Rep.ofMulAction Λ G T ⟶ Rep.ofMulAction Λ G U) (fd : funRep Λ G U ⟶ funRep Λ G T)
    (hd : ∀ (a : U → Λ) (t : T), (fd.hom a : T → Λ) t = pairFun Λ U a (f.hom (MonoidAlgebra.single t 1)))
    (n : ℕ) (c : (Fin n → G) → U → Λ) (y : Chain Λ G T n) :
    pairChain Λ G T n (fun g => (fd.hom (c g) : T → Λ)) y =
      pairChain Λ G U n c (mapChain f n y) := by
  refine chain_induction (P := fun y => pairChain Λ G T n (fun g => (fd.hom (c g) : T → Λ)) y =
      pairChain Λ G U n c (mapChain f n y)) Λ y
    (by rw [map_zero, map_zero, map_zero]) (fun a b ha hb => by simp only [map_add, ha, hb]) fun g t x => ?_
  rw [pairChain_single, pairFun_single, hd, mapChain_single, pairChain_single,
    show (MonoidAlgebra.single t x : MonoidAlgebra Λ T) = x • MonoidAlgebra.single t 1 by simp,
    show f.hom (x • MonoidAlgebra.single t 1) = x • f.hom (MonoidAlgebra.single t 1) from map_smul f.hom.toLinearMap x _,
    map_smul, smul_eq_mul]
end
end UniformisedCohomology
end
end
section
open CategoryTheory groupHomology
noncomputable section
namespace UniformisedCohomology
open InhomogeneousChains₂
section
variable (Λ : Type) [CommRing Λ] {G : Type} [Group G] {T U : Type} [MulAction G T] [MulAction G U]

def pushRep (π : T →[G] U) : Rep.ofMulAction Λ G T ⟶ Rep.ofMulAction Λ G U :=
  Rep.ofHom ⟨MonoidAlgebra.mapDomainLinearMap Λ Λ π, fun g => by
    refine MonoidAlgebra.lhom_ext' fun t => LinearMap.ext_ring ?_
    simp [Representation.ofMulAction_single, map_smul]⟩

lemma pushRep_single (π : T →[G] U) (t : T) (x : Λ) :
    (pushRep Λ π).hom (MonoidAlgebra.single t x) = MonoidAlgebra.single (π t) x :=
  MonoidAlgebra.mapDomainLinearMap_single _ _ _

namespace CochainPullbackTrace
def pullLin (π : T →[G] U) (hfin : ∀ u, (π ⁻¹' {u}).Finite) : MonoidAlgebra Λ U →ₗ[Λ] MonoidAlgebra Λ T :=
  Finsupp.linearCombination Λ (fun u => ∑ t ∈ (hfin u).toFinset, MonoidAlgebra.single t (1 : Λ)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv Λ).toLinearMap

omit [Group G] [MulAction G T] [MulAction G U] in
lemma pullLin_single [Group G] [MulAction G T] [MulAction G U] (π : T →[G] U) (hfin : ∀ u, (π ⁻¹' {u}).Finite)
    (u : U) (x : Λ) : pullLin Λ π hfin (MonoidAlgebra.single u x) =
      x • ∑ t ∈ (hfin u).toFinset, MonoidAlgebra.single t (1 : Λ) := by
  simp [pullLin]

lemma pull_fibre (π : T →[G] U) (hfin : ∀ u, (π ⁻¹' {u}).Finite) (g : G) (u : U) :
    ∑ t ∈ (hfin (g • u)).toFinset, MonoidAlgebra.single t (1 : Λ) =
      ∑ t ∈ (hfin u).toFinset, MonoidAlgebra.single (g • t) (1 : Λ) := by
  refine Finset.sum_nbij' (g⁻¹ • ·) (g • ·) (fun t ht => ?_) (fun t ht => ?_) (fun t _ => by simp)
    (fun t _ => by simp) (fun t _ => by simp)
  · simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at ht ⊢
    rw [map_smul, ht, inv_smul_smul]
  · simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at ht ⊢
    rw [map_smul, ht]
end CochainPullbackTrace

def pullRep (π : T →[G] U) (hfin : ∀ u, (π ⁻¹' {u}).Finite) : Rep.ofMulAction Λ G U ⟶ Rep.ofMulAction Λ G T :=
  Rep.ofHom ⟨CochainPullbackTrace.pullLin Λ π hfin, fun g => by
    refine MonoidAlgebra.lhom_ext' fun u => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Representation.ofMulAction_single,
      CochainPullbackTrace.pullLin_single, CochainPullbackTrace.pull_fibre, map_smul, map_sum]⟩

lemma pullRep_single (π : T →[G] U) (hfin : ∀ u, (π ⁻¹' {u}).Finite) (u : U) (x : Λ) :
    (pullRep Λ π hfin).hom (MonoidAlgebra.single u x) =
      x • ∑ t ∈ (hfin u).toFinset, MonoidAlgebra.single t (1 : Λ) :=
  CochainPullbackTrace.pullLin_single Λ π hfin u x

namespace CochainPullbackTrace
def trLin (π : T →[G] U) (hfin : ∀ u, (π ⁻¹' {u}).Finite) : (T → Λ) →ₗ[Λ] (U → Λ) :=
  LinearMap.pi fun u => ∑ t ∈ (hfin u).toFinset, LinearMap.proj t

omit [Group G] [MulAction G T] [MulAction G U] in
lemma trLin_apply [Group G] [MulAction G T] [MulAction G U] (π : T →[G] U) (hfin : ∀ u, (π ⁻¹' {u}).Finite)
    (a : T → Λ) (u : U) : trLin Λ π hfin a u = ∑ t ∈ (hfin u).toFinset, a t := by
  simp [trLin]
end CochainPullbackTrace

def funTr (π : T →[G] U) (hfin : ∀ u, (π ⁻¹' {u}).Finite) : funRep Λ G T ⟶ funRep Λ G U :=
  Rep.ofHom ⟨CochainPullbackTrace.trLin Λ π hfin, fun g => by
    refine LinearMap.ext fun a => funext fun u => ?_
    change CochainPullbackTrace.trLin Λ π hfin (fun t => a (g⁻¹ • t)) u = CochainPullbackTrace.trLin Λ π hfin a (g⁻¹ • u)
    rw [CochainPullbackTrace.trLin_apply, CochainPullbackTrace.trLin_apply]
    refine Finset.sum_nbij' (g⁻¹ • ·) (g • ·) (fun t ht => ?_) (fun t ht => ?_) (fun t _ => by simp)
      (fun t _ => by simp) (fun t _ => rfl)
    · simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at ht ⊢
      rw [map_smul, ht]
    · simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at ht ⊢
      rw [map_smul, ht, smul_inv_smul]⟩

lemma funTr_apply (π : T →[G] U) (hfin : ∀ u, (π ⁻¹' {u}).Finite) (a : T → Λ) (u : U) :
    ((funTr Λ π hfin).hom a : U → Λ) u = ∑ᶠ t ∈ π ⁻¹' {u}, a t := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (hfin u)]
  exact CochainPullbackTrace.trLin_apply Λ π hfin a u

end
section
variable (Λ : Type) [Field Λ] (G : Type) [Group G] (S : Type) [MulAction G S]

def dualIso (n : ℕ) : groupCohomology (funRep Λ G S) n ≃ₗ[Λ] Module.Dual Λ (groupHomology (Rep.ofMulAction Λ G S) n) :=
  ShortComplexDuality.dualHomology (chainsOf Λ G S) (cochainsOf Λ G S) (pairCo Λ G S) pairCo_adj n

theorem dualIso_pi (n : ℕ) (z : (cochainsOf Λ G S).cycles n) (w : (chainsOf Λ G S).cycles n) :
    dualIso Λ G S n ((cochainsOf Λ G S).homologyπ n z) ((chainsOf Λ G S).homologyπ n w) =
      pairCo Λ G S n ((cochainsOf Λ G S).iCycles n z) ((chainsOf Λ G S).iCycles n w) :=
  ShortComplexDuality.dualHomology_pi _ _ _ _ n z w

variable {Λ G} {T U : Type} [MulAction G T] [MulAction G U]

set_option backward.isDefEq.respectTransparency false in
theorem dualIso_nat (f : Rep.ofMulAction Λ G T ⟶ Rep.ofMulAction Λ G U) (fd : funRep Λ G U ⟶ funRep Λ G T)
    (hd : ∀ (a : U → Λ) (t : T), (fd.hom a : T → Λ) t = pairFun Λ U a (f.hom (MonoidAlgebra.single t 1)))
    (n : ℕ) (x : groupCohomology (funRep Λ G U) n) :
    dualIso Λ G T n (groupCohomology.map (MonoidHom.id G) fd n x) =
      dualIso Λ G U n x ∘ₗ (groupHomology.map (MonoidHom.id G) f n).hom :=
  ShortComplexDuality.dualHomology_nat (K := chainsOf Λ G T) (L := cochainsOf Λ G T) (e := pairCo Λ G T) pairCo_adj
    (pairCo Λ G U) pairCo_adj
    (chainsMap (A := Rep.ofMulAction Λ G T) (B := Rep.ofMulAction Λ G U) (MonoidHom.id G) f)
    (groupCohomology.cochainsMap (A := funRep Λ G U) (B := funRep Λ G T) (MonoidHom.id G) fd)
    (fun n c y => pair_map f fd hd n c y) n x

theorem dualIso_pull (π : T →[G] U) (n : ℕ) (x : groupCohomology (funRep Λ G U) n) :
    dualIso Λ G T n (groupCohomology.map (MonoidHom.id G) (funPull Λ π) n x) =
      dualIso Λ G U n x ∘ₗ (groupHomology.map (MonoidHom.id G) (pushRep Λ π) n).hom :=
  dualIso_nat _ _ (fun a t => by
    rw [pushRep_single, pairFun_single, one_mul]
    rfl) n x

theorem dualIso_tr (π : T →[G] U) (hfin : ∀ u, (π ⁻¹' {u}).Finite) (σ : funRep Λ G T ⟶ funRep Λ G U)
    (hσ : ∀ (a : T → Λ) (u : U), (σ.hom a : U → Λ) u = ∑ᶠ t ∈ π ⁻¹' {u}, a t)
    (n : ℕ) (x : groupCohomology (funRep Λ G T) n) :
    dualIso Λ G U n (groupCohomology.map (MonoidHom.id G) σ n x) =
      dualIso Λ G T n x ∘ₗ (groupHomology.map (MonoidHom.id G) (pullRep Λ π hfin) n).hom :=
  dualIso_nat _ _ (fun a u => by
    rw [hσ, pullRep_single, one_smul, map_sum, finsum_mem_eq_finite_toFinset_sum _ (hfin u)]
    simp [pairFun_single]) n x
end
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace DegreeReindexing
variable {Λ : Type} [CommRing Λ]
theorem reidx {b : ℤ} (P : ∀ k : ℤ, (0 : ℤ) + b = k → Prop) (h : P (0 + b) rfl) : P b (zero_add b) := by
  have key : ∀ (k : ℤ) (hk : (0 : ℤ) + b = k), P k hk := by
    intro k hk
    subst hk
    exact h
  exact key b (zero_add b)
end DegreeReindexing
variable {Λ : Type} [CommRing Λ]
open DegreeReindexing in
theorem proj_arrow {X' X : SmallScheme₂} (c : X' ⟶ X) [IsFinite c] [Etale c] {P₀ : D Λ X}
    {φ₀ : DerivedArrowOver c 0 (done Λ X') P₀} (hφ : φ₀.IsPush) {τ₀ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P₀} (hτ : IsTr φ₀ τ₀) {b : ℤ}
    (x : EtaleHypercohomology (done Λ X) b) (w₀ : DerivedArrowOver (𝟙 X) b P₀ P₀)
    (hw : φ₀.comp w₀ c b = ((DerivedArrowOver.u c).act x b).comp φ₀ c b) :
    τ₀.comp w₀ (𝟙 X) b = x.comp τ₀ (𝟙 X) b := by
  obtain ⟨η, hη, d, o⟩ := isEtaleShriek_finite_etale0 hφ (bounded_single₂ _)
  have hu := viaEta_eq_id_of_isTr d o τ₀ hτ
  apply (bijective_viaEta_comp hη (DerivedArrowOver.cst_isCartesianOfDegree (f := c) (ModuleCat.of Λ Λ)) b).1
  show DerivedArrowOver.viaEta η ((DerivedArrowOver.u c).comp (τ₀.comp w₀ (𝟙 X) b) c b) = DerivedArrowOver.viaEta η ((DerivedArrowOver.u c).comp (x.comp τ₀ (𝟙 X) b) c b)
  set χ := (DerivedArrowOver.u c).comp τ₀ c 0 with hχ
  set x' := (DerivedArrowOver.u c).act x b with hx'
  have E := tr_eta_nat (j := 𝟙 X') (Category.id_comp c) (bounded_single₂ _) (DerivedArrowOver.id_isCartesianOfDegree _) hφ (e₁ := DerivedArrowOver.id _)
    (by rw [DerivedArrowOver.id_comp]; exact d) (by rw [DerivedArrowOver.id_comp]; exact d) o o x' x' w₀
    (by rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]) hw χ (n := 0)
  have E' : DerivedArrowOver.viaEta η (χ.comp w₀ c b) = x' := by
    have := reidx (b := b) (fun k hk => DerivedArrowOver.viaEta η (χ.comp w₀ c k rfl hk) =
        (DerivedArrowOver.viaEta η χ).comp x' (𝟙 X') k (Category.comp_id _) hk) E
    rw [this, hu, DerivedArrowOver.id_comp]
  rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.u c) τ₀ w₀ (Category.comp_id c) (Category.id_comp _) (Category.comp_id c)
    (zero_add 0) (zero_add b) (zero_add b), ← hχ, E',
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u c) x τ₀ (Category.comp_id c) (Category.id_comp _) (Category.comp_id c)
    (zero_add b) (add_zero b) (add_zero b), ← DerivedArrowOver.act_comp_u (DerivedArrowOver.u c) x (zero_add b), ← hx',
    DerivedArrowOver.comp_assoc x' (DerivedArrowOver.u c) τ₀ (Category.id_comp c) (Category.comp_id c) (Category.id_comp c)
    (add_zero b) (add_zero 0) (add_zero b), ← hχ, tr_viaEta_comp η x' χ (add_zero b), hu, DerivedArrowOver.comp_id]
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
variable (Λ : Type) [CommRing Λ] (G D : Type) [Group G] [TopologicalSpace D] [MulAction G D]
structure UniformisationData₃ where
  Xb : SmallScheme₂
  X : SmallScheme₂
  j : X ⟶ Xb
  [oj : IsOpenImmersion j]
  f : Xb ⟶ Sp ℂ
  pf : IsProj f
  S : Type
  [act : MulAction G S]
  u : D → S → Pts (j ≫ f)
  un : Unif (j ≫ f) G D S u
  J : EtaleCohomologyTheory.D Λ Xb
  e : DerivedArrowOver j 0 (done Λ X) J
  he : e.IsExt0
attribute [instance] UniformisationData₃.oj UniformisationData₃.act
variable {Λ G D}
structure UniformisationData₃.Mor (U' U : UniformisationData₃ Λ G D) where
  c : U'.X ⟶ U.X
  cb : U'.Xb ⟶ U.Xb
  [fin : IsFinite c]
  [et : Etale c]
  sq : IsPullback U'.j c cb U.j
  ov : cb ≫ U.f = U'.f
  π : U'.S →[G] U.S
  finiteFibres₂ : ∀ s, (π ⁻¹' {s}).Finite
  hu : ∀ x s, (U'.u x s).map c (by rw [← Category.assoc, ← sq.w, Category.assoc, ov]) = U.u x (π s)
def UniformisationData₃.Mor.IsPull {U' U : UniformisationData₃ Λ G D} (m : U'.Mor U) (a : DerivedArrowOver m.cb 0 U'.J U.J) : Prop :=
  U'.e.comp a (U'.j ≫ m.cb) 0 = (DerivedArrowOver.u m.c).comp U.e (U'.j ≫ m.cb) 0 m.sq.w.symm
def UniformisationData₃.Mor.IsTrace {U' U : UniformisationData₃ Λ G D} (m : U'.Mor U) {Q : EtaleCohomologyTheory.D Λ U.Xb} (ψ : DerivedArrowOver m.cb 0 U'.J Q)
    (κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q) : Prop :=
  ψ.IsPush ∧ ∃ (P₀ : EtaleCohomologyTheory.D Λ U.X) (φ₀ : DerivedArrowOver m.c 0 (done Λ U'.X) P₀) (τ₀ : DerivedArrowOver (𝟙 U.X) 0 (done Λ U.X) P₀)
    (ρ : DerivedArrowOver U.j 0 P₀ Q), φ₀.IsPush ∧ IsTr φ₀ τ₀ ∧ ρ.IsCartesianOfDegree ∧
    U'.e.comp ψ (U'.j ≫ m.cb) 0 = φ₀.comp ρ (U'.j ≫ m.cb) 0 m.sq.w.symm ∧
    τ₀.comp ρ U.j 0 = U.e.comp κ U.j 0
def UniformisationData₃.Mor.IsTraceD {U' U : UniformisationData₃ Λ G D} (m : U'.Mor U) {Q : EtaleCohomologyTheory.D Λ U.Xb} (ψ : DerivedArrowOver m.cb 0 U'.J Q)
    (κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q) {P₀ : EtaleCohomologyTheory.D Λ U.X} (φ₀ : DerivedArrowOver m.c 0 (done Λ U'.X) P₀) (τ₀ : DerivedArrowOver (𝟙 U.X) 0 (done Λ U.X) P₀)
    (ρ : DerivedArrowOver U.j 0 P₀ Q) : Prop :=
  ψ.IsPush ∧ φ₀.IsPush ∧ IsTr φ₀ τ₀ ∧ ρ.IsCartesianOfDegree ∧
    U'.e.comp ψ (U'.j ≫ m.cb) 0 = φ₀.comp ρ (U'.j ≫ m.cb) 0 m.sq.w.symm ∧
    τ₀.comp ρ U.j 0 = U.e.comp κ U.j 0
def UniformisationData₃.IsCup (U : UniformisationData₃ Λ G D) {b : ℤ} (x : EtaleHypercohomology (done Λ U.X) b) (v : DerivedArrowOver (𝟙 U.Xb) b U.J U.J) : Prop :=
  U.e.comp v U.j b = x.comp U.e U.j b
def UniformisationData₃.Mor.shriekPushforward₂ {U' U : UniformisationData₃ Λ G D} (m : U'.Mor U) {Q : EtaleCohomologyTheory.D Λ U.Xb} {ψ : DerivedArrowOver m.cb 0 U'.J Q}
    (hψ : ψ.IsPush) (κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q) (k : ℤ) : EtaleHypercohomology U'.J k →ₗ[Λ] EtaleHypercohomology U.J k :=
  κ.actLinearMap k k ∘ₗ (LinearEquiv.ofBijective (ψ.actLinearMap k k) (hψ.acyc k k (zero_add k))).symm.toLinearMap
variable (Λ G D)
def mulRep {S : Type} [MulAction G S] (a : S → Λ) (ha : ∀ (g : G) s, a (g • s) = a s) :
    Rep.ofMulAction Λ G S ⟶ Rep.ofMulAction Λ G S :=
  Rep.ofHom ⟨Finsupp.linearCombination Λ (fun s => MonoidAlgebra.single s (a s)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv Λ).toLinearMap, fun g => by
    refine MonoidAlgebra.lhom_ext' fun s => LinearMap.ext_ring ?_
    simp [Representation.ofMulAction_single, ha]⟩
def StHc : Prop := ∀ (n : ℕ), Nonempty (D ≃ₜ (Fin n → ℝ)) → Orient G D →
  ∃ θ : ∀ (U : UniformisationData₃ Λ G D) (k : ℕ), EtaleHypercohomology U.J (n - k) ≃ₗ[Λ] groupHomology (Rep.ofMulAction Λ G U.S) k,
    (∀ (U : UniformisationData₃ Λ G D) (m : ℤ), n < m → Subsingleton (EtaleHypercohomology U.J m)) ∧
    (∀ (U' U : UniformisationData₃ Λ G D) (m : U'.Mor U) (a : DerivedArrowOver m.cb 0 U'.J U.J), m.IsPull a → ∀ (k : ℕ) (y : EtaleHypercohomology U.J (n - k)),
      θ U' k (a.act y (n - k)) = groupHomology.map (MonoidHom.id G)
        (pullRep Λ m.π m.finiteFibres₂) k (θ U k y)) ∧
    (∀ (U' U : UniformisationData₃ Λ G D) (m : U'.Mor U) (Q : EtaleCohomologyTheory.D Λ U.Xb) (ψ : DerivedArrowOver m.cb 0 U'.J Q) (κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q)
      (h : m.IsTrace ψ κ) (k : ℕ) (y : EtaleHypercohomology U'.J (n - k)),
      θ U k (m.shriekPushforward₂ h.1 κ (n - k) y) = groupHomology.map (MonoidHom.id G)
        (pushRep Λ m.π) k (θ U' k y)) ∧
    (∀ (U : UniformisationData₃ Λ G D) (x : EtaleHypercohomology (done Λ U.X) 0) (v : DerivedArrowOver (𝟙 U.Xb) 0 U.J U.J), U.IsCup x v →
      ∀ (a : U.S → Λ) (ha : ∀ (g : G) s, a (g • s) = a s),
      (∀ z s, lcEquiv U.X (ModuleCat.of Λ Λ) x (U.u z s).pt = a s) → ∀ (k : ℕ) (y : EtaleHypercohomology U.J (n - k)),
      θ U k (v.act y (n - k)) = groupHomology.map (MonoidHom.id G) (mulRep Λ G a ha) k (θ U k y))
def FiniteEtaleProjectionFormula : Prop := ∀ (U' U : UniformisationData₃ Λ G D) (m : U'.Mor U) (Q : EtaleCohomologyTheory.D Λ U.Xb) (ψ : DerivedArrowOver m.cb 0 U'.J Q) (κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q)
  (P₀ : EtaleCohomologyTheory.D Λ U.X) (φ₀ : DerivedArrowOver m.c 0 (done Λ U'.X) P₀) (τ₀ : DerivedArrowOver (𝟙 U.X) 0 (done Λ U.X) P₀) (ρ : DerivedArrowOver U.j 0 P₀ Q)
  (h : m.IsTraceD ψ κ φ₀ τ₀ ρ) (b k : ℤ),
  (∀ (x : EtaleHypercohomology (done Λ U.X) b) (v : DerivedArrowOver (𝟙 U.Xb) b U.J U.J) (v' : DerivedArrowOver (𝟙 U'.Xb) b U'.J U'.J), U.IsCup x v →
    U'.IsCup ((DerivedArrowOver.u m.c).act x b) v' → ∀ z : EtaleHypercohomology U'.J k,
      m.shriekPushforward₂ h.1 κ (b + k) (v'.act z (b + k)) = v.act (m.shriekPushforward₂ h.1 κ k z) (b + k)) ∧
  (∀ (a : DerivedArrowOver m.cb 0 U'.J U.J), m.IsPull a → ∀ (w : EtaleHypercohomology (done Λ U'.X) b) (v' : DerivedArrowOver (𝟙 U'.Xb) b U'.J U'.J)
    (v : DerivedArrowOver (𝟙 U.Xb) b U.J U.J), U'.IsCup w v' → U.IsCup (trL h.2.1 τ₀ b w) v → ∀ y : EtaleHypercohomology U.J k,
      m.shriekPushforward₂ h.1 κ (b + k) (v'.act (a.act y k) (b + k)) = v.act y (b + k))
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace CupProductFunctoriality
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]

theorem sq_id (U : UniformisationData₃ Λ G D) : IsPullback U.j (𝟙 U.X) (𝟙 U.Xb) U.j := IsPullback.of_vert_isIso ⟨by simp⟩

def eLin (U : UniformisationData₃ Λ G D) (b : ℤ) : DerivedArrowOver (𝟙 U.Xb) b U.J U.J →ₗ[Λ] DerivedArrowOver U.j b (done Λ U.X) U.J where
  toFun v := U.e.comp v U.j b
  map_add' v w := by simp
  map_smul' r v := by simp

def compUnitLinear (U : UniformisationData₃ Λ G D) (b : ℤ) : EtaleHypercohomology (done Λ U.X) b →ₗ[Λ] DerivedArrowOver U.j b (done Λ U.X) U.J where
  toFun x := x.comp U.e U.j b
  map_add' v w := by simp
  map_smul' r v := by simp

theorem eLin_bijective (U : UniformisationData₃ Λ G D) (b : ℤ) : Function.Bijective (eLin U b) :=
  U.he.bijective_cartesian_comp_of_ext0 (sq_id U) U.e U.he.1 b U.j (by simp)

theorem Le_bij (U : UniformisationData₃ Λ G D) (b : ℤ) : Function.Bijective (compUnitLinear U b) :=
  DerivedArrowOver.IsCartesianOfDegree.bij U.he.1 (𝟙 U.X) U.j (by simp) b b (by omega) (done Λ U.X)

def cupOperatorEquiv (U : UniformisationData₃ Λ G D) (b : ℤ) : EtaleHypercohomology (done Λ U.X) b ≃ₗ[Λ] DerivedArrowOver (𝟙 U.Xb) b U.J U.J :=
  (LinearEquiv.ofBijective (compUnitLinear U b) (Le_bij U b)).trans (LinearEquiv.ofBijective (eLin U b) (eLin_bijective U b)).symm

theorem cupOperatorEquiv_isCup (U : UniformisationData₃ Λ G D) {b : ℤ} (x : EtaleHypercohomology (done Λ U.X) b) : U.IsCup x (cupOperatorEquiv U b x) := by
  have := (LinearEquiv.ofBijective (eLin U b) (eLin_bijective U b)).apply_symm_apply (compUnitLinear U b x)
  exact this

theorem isCup_iff (U : UniformisationData₃ Λ G D) {b : ℤ} (x : EtaleHypercohomology (done Λ U.X) b) (v : DerivedArrowOver (𝟙 U.Xb) b U.J U.J) :
    U.IsCup x v ↔ v = cupOperatorEquiv U b x := by
  refine ⟨fun h => (eLin_bijective U b).1 ?_, fun h => h ▸ cupOperatorEquiv_isCup U x⟩
  exact h.trans (cupOperatorEquiv_isCup U x).symm

theorem isCup_comp (U : UniformisationData₃ Λ G D) {i j m : ℤ} (h : i + j = m) {x : EtaleHypercohomology (done Λ U.X) i} {y : EtaleHypercohomology (done Λ U.X) j}
    {v : DerivedArrowOver (𝟙 U.Xb) i U.J U.J} {w : DerivedArrowOver (𝟙 U.Xb) j U.J U.J} (hv : U.IsCup x v) (hw : U.IsCup y w) :
    U.IsCup (x.comp y (𝟙 U.X) m) (v.comp w (𝟙 U.Xb) m) := by
  unfold UniformisationData₃.IsCup at *
  calc U.e.comp (v.comp w (𝟙 U.Xb) m) U.j m
      = (U.e.comp v U.j i).comp w U.j m :=
        (DerivedArrowOver.comp_assoc U.e v w (by simp) (by simp) (by simp) (by omega) h (by omega)).symm
    _ = (x.comp U.e U.j i).comp w U.j m := by rw [hv]
    _ = x.comp (U.e.comp w U.j j) U.j m :=
        DerivedArrowOver.comp_assoc x U.e w (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)
    _ = x.comp (y.comp U.e U.j j) U.j m := by rw [hw]
    _ = (x.comp y (𝟙 U.X) m).comp U.e U.j m :=
        (DerivedArrowOver.comp_assoc x y U.e (by simp) (by simp) (by simp) h (by omega) (by omega)).symm

theorem isCup_id (U : UniformisationData₃ Λ G D) : U.IsCup (DerivedArrowOver.id (done Λ U.X)) (DerivedArrowOver.id U.J) := by
  unfold UniformisationData₃.IsCup
  rw [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]

theorem cupOperatorEquiv_comp (U : UniformisationData₃ Λ G D) {i j m : ℤ} (h : i + j = m) (x : EtaleHypercohomology (done Λ U.X) i) (y : EtaleHypercohomology (done Λ U.X) j) :
    cupOperatorEquiv U m (x.comp y (𝟙 U.X) m) = (cupOperatorEquiv U i x).comp (cupOperatorEquiv U j y) (𝟙 U.Xb) m :=
  ((isCup_iff U _ _).1 (isCup_comp U h (cupOperatorEquiv_isCup U x) (cupOperatorEquiv_isCup U y))).symm

theorem cupOperatorEquiv_id (U : UniformisationData₃ Λ G D) : cupOperatorEquiv U 0 (DerivedArrowOver.id (done Λ U.X)) = DerivedArrowOver.id U.J :=
  ((isCup_iff U _ _).1 (isCup_id U)).symm
end CupProductFunctoriality
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace DegreeZeroClassValues

theorem pt_cont {X : SmallScheme₂} (f : X ⟶ Sp ℂ) : Continuous fun x : Pts f => x.pt := by
  refine continuous_def.2 fun O hO => TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨⟨O, hO⟩, 1, Set.univ, isOpen_univ, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · intro hx
    have h : ⊤ ≤ x.1 ⁻¹ᵁ (⟨O, hO⟩ : X.Opens) := fun q _ => by
      rw [Subsingleton.elim q (IsLocalRing.closedPoint ℂ)]
      exact hx
    exact ⟨_, h, rfl⟩
  · rintro ⟨c, h, -⟩
    exact h (Set.mem_univ (IsLocalRing.closedPoint ℂ))

theorem preconnected_of_homeomorph_euclidean {n : ℕ} {D : Type} [TopologicalSpace D] (e : D ≃ₜ (Fin n → ℝ)) : PreconnectedSpace D :=
  e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous

variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]

theorem lc_eq (U : UniformisationData₃ Λ G D) [PreconnectedSpace D] (ℓ : LocallyConstant U.X Λ) (z z' : D) (s : U.S) :
    ℓ (U.u z s).pt = ℓ (U.u z' s).pt :=
  (ℓ.isLocallyConstant.comp_continuous ((pt_cont _).comp (U.un.loc s).continuous)).apply_eq_of_preconnectedSpace z z'

theorem u_smul (U : UniformisationData₃ Λ G D) (g : G) (z : D) (s : U.S) : U.u (g⁻¹ • z) s = U.u z (g • s) :=
  (U.un.fib _ _ _ _).2 ⟨g, smul_inv_smul g z, rfl⟩

def fnOn (U : UniformisationData₃ Λ G D) (z₀ : D) (x : EtaleHypercohomology (done Λ U.X) 0) (s : U.S) : Λ := lcEquiv U.X (ModuleCat.of Λ Λ) x (U.u z₀ s).pt

theorem fn_spec (U : UniformisationData₃ Λ G D) [PreconnectedSpace D] (z₀ : D) (x : EtaleHypercohomology (done Λ U.X) 0) (z : D) (s : U.S) :
    lcEquiv U.X (ModuleCat.of Λ Λ) x (U.u z s).pt = fnOn U z₀ x s :=
  lc_eq U _ z z₀ s

theorem fn_inv (U : UniformisationData₃ Λ G D) [PreconnectedSpace D] (z₀ : D) (x : EtaleHypercohomology (done Λ U.X) 0) (g : G) (s : U.S) :
    fnOn U z₀ x (g • s) = fnOn U z₀ x s := by
  unfold fnOn
  rw [← u_smul]
  exact lc_eq U _ _ _ _
end DegreeZeroClassValues
end UniformisedCohomology
end
end
section
open CategoryTheory groupHomology
noncomputable section
namespace UniformisedCohomology
namespace ZeroChainClasses
open InhomogeneousChains₂
variable {Λ : Type} [CommRing Λ] {G : Type} [Group G] {S T : Type} [MulAction G S] [MulAction G T]

abbrev pointZeroChain (s : S) : Chain Λ G S 0 := Finsupp.single (fun i => i.elim0) (MonoidAlgebra.single s 1)

theorem exists_cyc (c : Chain Λ G S 0) : ∃ z : (chainsOf Λ G S).cycles 0, (chainsOf Λ G S).iCycles 0 z = c :=
  ShortComplexDuality.exists_cycle ((chainsOf Λ G S).sc 0) _ (AugmentedChainBoundaries.d_zero_out Λ G S _ _)

variable (Λ G) in
def clsPt (s : S) : groupHomology (Rep.ofMulAction Λ G S) 0 :=
  (chainsOf Λ G S).homologyπ 0 (exists_cyc (pointZeroChain (Λ := Λ) (G := G) s)).choose

theorem map_pi (F : chainsOf Λ G S ⟶ chainsOf Λ G T) (z : (chainsOf Λ G S).cycles 0) :
    ∃ z' : (chainsOf Λ G T).cycles 0, (chainsOf Λ G T).iCycles 0 z' = F.f 0 ((chainsOf Λ G S).iCycles 0 z) ∧
      HomologicalComplex.homologyMap F 0 ((chainsOf Λ G S).homologyπ 0 z) = (chainsOf Λ G T).homologyπ 0 z' :=
  ⟨HomologicalComplex.cyclesMap F 0 z, congr(($(HomologicalComplex.cyclesMap_i F 0)).hom z),
    congr(($(HomologicalComplex.homologyπ_naturality F 0)).hom z)⟩

theorem homAug_cls (s : S) : homAug Λ G S (clsPt Λ G s) = 1 := by
  have h := homAug_pi Λ G S (exists_cyc (pointZeroChain (Λ := Λ) (G := G) s)).choose
  rw [(exists_cyc _).choose_spec] at h
  exact h.trans (aug_single _ _ _)

theorem map_mulRep_cls (a : S → Λ) (ha : ∀ (g : G) s, a (g • s) = a s) (s : S) :
    groupHomology.map (MonoidHom.id G) (mulRep Λ G a ha) 0 (clsPt Λ G s) = a s • clsPt Λ G s := by
  obtain ⟨z', h1, h2⟩ := map_pi (chainsMap (A := Rep.ofMulAction Λ G S) (B := Rep.ofMulAction Λ G S) (MonoidHom.id G)
    (mulRep Λ G a ha)) (exists_cyc (pointZeroChain (Λ := Λ) (G := G) s)).choose
  have hz : z' = a s • (exists_cyc (pointZeroChain (Λ := Λ) (G := G) s)).choose := by
    apply ShortComplexDuality.i_inj ((chainsOf Λ G S).sc 0)
    change (chainsOf Λ G S).iCycles 0 z' = (chainsOf Λ G S).iCycles 0 (a s • _)
    rw [h1, map_smul, (exists_cyc _).choose_spec, chainsMap_f_single]
    simp [mulRep, Finsupp.smul_single]
  show HomologicalComplex.homologyMap (chainsMap (A := Rep.ofMulAction Λ G S) (B := Rep.ofMulAction Λ G S)
    (MonoidHom.id G) (mulRep Λ G a ha)) 0 (clsPt Λ G s) = _
  rw [clsPt, h2, hz, map_smul]
  rfl
theorem aug_push (π : S →[G] T) (c : Chain Λ G S 0) :
    augChain Λ G T ((chainsMap (A := Rep.ofMulAction Λ G S) (B := Rep.ofMulAction Λ G T) (MonoidHom.id G)
      (pushRep Λ π)).f 0 c) = augChain Λ G S c := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single g x =>
    rw [chainsMap_f_single]
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, Finsupp.single_zero]
    | add x y hx hy => simp only [map_add, Finsupp.single_add] at hx hy ⊢; rw [hx, hy]
    | single s r =>
      erw [pushRep_single]
      rw [aug_single, aug_single]

theorem homAug_push (π : S →[G] T) (h : groupHomology (Rep.ofMulAction Λ G S) 0) :
    homAug Λ G T (groupHomology.map (MonoidHom.id G) (pushRep Λ π) 0 h) = homAug Λ G S h := by
  obtain ⟨z, rfl⟩ : ∃ z : (chainsOf Λ G S).cycles 0, (chainsOf Λ G S).homologyπ 0 z = h :=
    ShortComplexDuality.pi_surj ((chainsOf Λ G S).sc 0) h
  obtain ⟨z', h1, h2⟩ := map_pi (chainsMap (A := Rep.ofMulAction Λ G S) (B := Rep.ofMulAction Λ G T)
    (MonoidHom.id G) (pushRep Λ π)) z
  show homAug Λ G T (HomologicalComplex.homologyMap (chainsMap (A := Rep.ofMulAction Λ G S)
    (B := Rep.ofMulAction Λ G T) (MonoidHom.id G) (pushRep Λ π)) 0 ((chainsOf Λ G S).homologyπ 0 z)) = _
  rw [h2, homAug_pi, homAug_pi, h1]
  exact aug_push π _
theorem map_mulRep_zero (a : S → Λ) (ha : ∀ (g : G) s, a (g • s) = a s) (h0 : ∀ s, a s = 0)
    (h : groupHomology (Rep.ofMulAction Λ G S) 0) :
    groupHomology.map (B := Rep.ofMulAction Λ G S) (MonoidHom.id G) (mulRep Λ G a ha) 0 h = 0 := by
  obtain ⟨z, rfl⟩ : ∃ z : (chainsOf Λ G S).cycles 0, (chainsOf Λ G S).homologyπ 0 z = h :=
    ShortComplexDuality.pi_surj ((chainsOf Λ G S).sc 0) h
  obtain ⟨z', h1, h2⟩ := map_pi (chainsMap (A := Rep.ofMulAction Λ G S) (B := Rep.ofMulAction Λ G S)
    (MonoidHom.id G) (mulRep Λ G a ha)) z
  have hz : z' = 0 := by
    apply ShortComplexDuality.i_inj ((chainsOf Λ G S).sc 0)
    change (chainsOf Λ G S).iCycles 0 z' = (chainsOf Λ G S).iCycles 0 0
    rw [h1, map_zero]
    generalize (chainsOf Λ G S).iCycles 0 z = c
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | single g x =>
      rw [chainsMap_f_single]
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp only [map_zero, Finsupp.single_zero]
      | add x y hx hy => simp only [map_add, Finsupp.single_add] at hx hy ⊢; rw [hx, hy, add_zero]
      | single s r => simp [mulRep, h0]
  show HomologicalComplex.homologyMap (chainsMap (A := Rep.ofMulAction Λ G S) (B := Rep.ofMulAction Λ G S)
    (MonoidHom.id G) (mulRep Λ G a ha)) 0 ((chainsOf Λ G S).homologyπ 0 z) = 0
  rw [h2, hz, map_zero]
variable (Λ G) in
def mulH (a : S → Λ) (ha : ∀ (g : G) s, a (g • s) = a s) (k : ℕ) :
    groupHomology (Rep.ofMulAction Λ G S) k →ₗ[Λ] groupHomology (Rep.ofMulAction Λ G S) k :=
  (groupHomology.map (B := Rep.ofMulAction Λ G S) (MonoidHom.id G) (mulRep Λ G a ha) k).hom

theorem mul_pointClass_eq_smul (a : S → Λ) (ha : ∀ (g : G) s, a (g • s) = a s) (s : S) :
    mulH Λ G a ha 0 (clsPt Λ G s) = a s • clsPt Λ G s := map_mulRep_cls a ha s

theorem groupHomology_mul_eq_zero_of_zero (a : S → Λ) (ha : ∀ (g : G) s, a (g • s) = a s) (h0 : ∀ s, a s = 0)
    (h : groupHomology (Rep.ofMulAction Λ G S) 0) : mulH Λ G a ha 0 h = 0 := map_mulRep_zero a ha h0 h
end ZeroChainClasses
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace TopDegreeFunctional
open CupProductFunctoriality ZeroChainClasses
variable {Λ : Type} [Field Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]

abbrev topDeg (n : ℕ) : ℤ := (n : ℤ) - ((0 : ℕ) : ℤ)

structure PoincareTraceData (U : UniformisationData₃ Λ G D) (n : ℕ)
    (θ : ∀ k : ℕ, EtaleHypercohomology U.J (n - k) ≃ₗ[Λ] groupHomology (Rep.ofMulAction Λ G U.S) k)
    (t₀ : EtaleHypercohomology U.J (topDeg n) →ₗ[Λ] Λ) : Prop where
  hP : ∀ (i m : ℤ) (h : m + i = topDeg n), Function.Bijective fun v : DerivedArrowOver (𝟙 U.Xb) m U.J U.J =>
    (t₀ ∘ₗ v.actLinearMap i _ h : Module.Dual Λ (EtaleHypercohomology U.J i))
  cupProductCompat : ∀ (x : EtaleHypercohomology (done Λ U.X) 0) (v : DerivedArrowOver (𝟙 U.Xb) 0 U.J U.J), U.IsCup x v →
    ∀ (a : U.S → Λ) (ha : ∀ (g : G) s, a (g • s) = a s),
    (∀ z s, lcEquiv U.X (ModuleCat.of Λ Λ) x (U.u z s).pt = a s) → ∀ (k : ℕ) (y : EtaleHypercohomology U.J (n - k)),
      θ k (v.act y (n - k)) = mulH Λ G a ha k (θ k y)

theorem zero_act {X Y : SmallScheme₂} {f : X ⟶ Y} {m n : ℤ} {K : EtaleCohomologyTheory.D Λ X} {L : EtaleCohomologyTheory.D Λ Y} (c : EtaleHypercohomology L n) (k : ℤ)
    (h : m + n = k) : (0 : DerivedArrowOver f m K L).act c k h = 0 := by
  have := DerivedArrowOver.smul_act (0 : Λ) (0 : DerivedArrowOver f m K L) c h
  rwa [zero_smul, zero_smul] at this

variable {U : UniformisationData₃ Λ G D} {n : ℕ} {θ : ∀ k : ℕ, EtaleHypercohomology U.J (n - k) ≃ₗ[Λ] groupHomology (Rep.ofMulAction Λ G U.S) k}
  {t₀ : EtaleHypercohomology U.J (topDeg n) →ₗ[Λ] Λ}

def tfun (θ : ∀ k : ℕ, EtaleHypercohomology U.J (n - k) ≃ₗ[Λ] groupHomology (Rep.ofMulAction Λ G U.S) k) : EtaleHypercohomology U.J (topDeg n) →ₗ[Λ] Λ :=
  homAug Λ G U.S ∘ₗ (θ 0).toLinearMap

variable (P : PoincareTraceData U n θ t₀) [PreconnectedSpace D] (z₀ : D)
include P

theorem actFn (x : EtaleHypercohomology (done Λ U.X) 0) (k : ℕ) (y : EtaleHypercohomology U.J (n - k)) :
    θ k ((cupOperatorEquiv U 0 x).act y (n - k)) = mulH Λ G (DegreeZeroClassValues.fnOn U z₀ x) (DegreeZeroClassValues.fn_inv U z₀ x) k (θ k y) :=
  P.cupProductCompat x _ (cupOperatorEquiv_isCup U x) _ _ (DegreeZeroClassValues.fn_spec U z₀ x) k y

theorem keyEq (x : EtaleHypercohomology (done Λ U.X) 0) (s : U.S) :
    tfun θ ((cupOperatorEquiv U 0 x).act ((θ 0).symm (clsPt Λ G s)) (topDeg n) (zero_add _)) = DegreeZeroClassValues.fnOn U z₀ x s := by
  show homAug Λ G U.S (θ 0 _) = _
  rw [actFn P z₀, LinearEquiv.apply_symm_apply, mul_pointClass_eq_smul, map_smul, homAug_cls, smul_eq_mul, mul_one]

theorem kerOne (x : EtaleHypercohomology (done Λ U.X) 0) (h0 : ∀ s, DegreeZeroClassValues.fnOn U z₀ x s = 0) : x = 0 := by
  have h1 : ∀ y : EtaleHypercohomology U.J (topDeg n), (cupOperatorEquiv U 0 x).act y (topDeg n) (zero_add _) = 0 := fun y =>
    (θ 0).injective (by rw [actFn P z₀, groupHomology_mul_eq_zero_of_zero _ _ h0, map_zero])
  have h2 : cupOperatorEquiv U 0 x = 0 := (P.hP (topDeg n) 0 (zero_add _)).1 (LinearMap.ext fun y => by
    show t₀ ((cupOperatorEquiv U 0 x).act y _ _) = t₀ ((0 : DerivedArrowOver (𝟙 U.Xb) 0 U.J U.J).act y _ _)
    rw [h1, zero_act])
  exact (cupOperatorEquiv U 0).map_eq_zero_iff.1 h2

theorem fn_comp (x y : EtaleHypercohomology (done Λ U.X) 0) (s : U.S) :
    DegreeZeroClassValues.fnOn U z₀ (x.comp y (𝟙 U.X) 0) s = DegreeZeroClassValues.fnOn U z₀ x s * DegreeZeroClassValues.fnOn U z₀ y s := by
  have e1 : (cupOperatorEquiv U 0 (x.comp y (𝟙 U.X) 0)).act ((θ 0).symm (clsPt Λ G s)) (topDeg n) (zero_add _) =
      (cupOperatorEquiv U 0 x).act ((cupOperatorEquiv U 0 y).act ((θ 0).symm (clsPt Λ G s)) (topDeg n) (zero_add _)) (topDeg n) (zero_add _) := by
    rw [cupOperatorEquiv_comp U (zero_add (0 : ℤ))]
    exact (DerivedArrowOver.act_act _ _ _ (by simp) (zero_add _) (zero_add _) (zero_add _)).symm
  have e2 : θ 0 ((cupOperatorEquiv U 0 y).act ((θ 0).symm (clsPt Λ G s)) (topDeg n) (zero_add _)) = DegreeZeroClassValues.fnOn U z₀ y s • clsPt Λ G s := by
    rw [actFn P z₀, LinearEquiv.apply_symm_apply, mul_pointClass_eq_smul]
  rw [← keyEq P z₀ (x.comp y (𝟙 U.X) 0) s, e1]
  show homAug Λ G U.S (θ 0 _) = _
  rw [actFn P z₀, e2, map_smul, mul_pointClass_eq_smul, map_smul, map_smul, homAug_cls, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
end TopDegreeFunctional
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace PerfectFunctional
open CupProductFunctoriality ZeroChainClasses TopDegreeFunctional
variable {Λ : Type} [Field Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
variable {U : UniformisationData₃ Λ G D} {n : ℕ} {θ : ∀ k : ℕ, EtaleHypercohomology U.J (n - k) ≃ₗ[Λ] groupHomology (Rep.ofMulAction Λ G U.S) k}
  {t₀ : EtaleHypercohomology U.J (topDeg n) →ₗ[Λ] Λ}

theorem degEq (n b : ℕ) : (b : ℤ) + ((n : ℤ) - (b : ℤ)) = topDeg n := by simp [TopDegreeFunctional.topDeg]

variable (P : PoincareTraceData U n θ t₀) [PreconnectedSpace D] (z₀ : D)
include P

omit P [PreconnectedSpace D] in
theorem fn_id (s : U.S) : DegreeZeroClassValues.fnOn U z₀ (DerivedArrowOver.id (done Λ U.X)) s = 1 := lcEquiv_id _

theorem fn_inj {x y : EtaleHypercohomology (done Λ U.X) 0} (h : ∀ s, DegreeZeroClassValues.fnOn U z₀ x s = DegreeZeroClassValues.fnOn U z₀ y s) : x = y := by
  have : x - y = 0 := kerOne P z₀ (x - y) fun s => by
    simp only [DegreeZeroClassValues.fnOn, map_sub, LocallyConstant.sub_apply]
    exact sub_eq_zero.2 (h s)
  exact sub_eq_zero.1 this

omit [PreconnectedSpace D] in
theorem exists_w : ∃ e : EtaleHypercohomology (done Λ U.X) 0, ∀ y : EtaleHypercohomology U.J (topDeg n),
    tfun θ y = t₀ ((cupOperatorEquiv U 0 e).act y (topDeg n) (zero_add _)) := by
  obtain ⟨w, hw⟩ := (P.hP (topDeg n) 0 (zero_add _)).2 (tfun θ)
  refine ⟨(cupOperatorEquiv U 0).symm w, fun y => ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  exact (LinearMap.congr_fun hw y).symm

variable {e : EtaleHypercohomology (done Λ U.X) 0} (he : ∀ y : EtaleHypercohomology U.J (topDeg n), tfun θ y = t₀ ((cupOperatorEquiv U 0 e).act y (topDeg n) (zero_add _)))
include he

omit P [PreconnectedSpace D] in
theorem trace_cupOperatorEquiv_act (x : EtaleHypercohomology (done Λ U.X) 0) (y : EtaleHypercohomology U.J (topDeg n)) :
    tfun θ ((cupOperatorEquiv U 0 x).act y (topDeg n) (zero_add _)) =
      t₀ ((cupOperatorEquiv U 0 (e.comp x (𝟙 U.X) 0)).act y (topDeg n) (zero_add _)) := by
  rw [he, cupOperatorEquiv_comp U (zero_add (0 : ℤ)), DerivedArrowOver.act_act _ _ _ (Category.comp_id (𝟙 U.Xb)) (zero_add _) (zero_add _) (zero_add _)]

include z₀ in
theorem lcEquiv_ne_zero (p : U.X) : lcEquiv U.X (ModuleCat.of Λ Λ) e p ≠ 0 := by
  classical
  intro hp
  let ℓ := lcEquiv U.X (ModuleCat.of Λ Λ) e
  let L : LocallyConstant U.X (ModuleCat.of Λ Λ) := ℓ.map fun c : Λ => if c = 0 then (1 : Λ) else 0
  let g := (lcEquiv U.X (ModuleCat.of Λ Λ)).symm L
  have hg : ∀ s, DegreeZeroClassValues.fnOn U z₀ g s = if DegreeZeroClassValues.fnOn U z₀ e s = 0 then 1 else 0 := fun s => by
    show lcEquiv U.X (ModuleCat.of Λ Λ) g _ = _
    rw [show lcEquiv U.X (ModuleCat.of Λ Λ) g = L from LinearEquiv.apply_symm_apply _ _]
    rfl
  have h1 : e.comp g (𝟙 U.X) 0 = 0 := kerOne P z₀ _ fun s => by
    rw [fn_comp P z₀, hg]
    split_ifs with h
    · rw [h, zero_mul]
    · rw [mul_zero]
  have h2 : ∀ s, DegreeZeroClassValues.fnOn U z₀ g s = 0 := fun s => by
    rw [← keyEq P z₀ g s, trace_cupOperatorEquiv_act he, h1, map_zero (cupOperatorEquiv U 0), zero_act, map_zero]
  have h3 : g = 0 := kerOne P z₀ g h2
  have h4 : L = 0 := by
    rw [← LinearEquiv.apply_symm_apply (lcEquiv U.X (ModuleCat.of Λ Λ)) L]
    exact (congrArg _ h3).trans (map_zero _)
  have h5 : (if lcEquiv U.X (ModuleCat.of Λ Λ) e p = 0 then (1 : Λ) else 0) = 0 := congrArg (fun l => l p) h4
  rw [if_pos hp] at h5
  exact one_ne_zero h5

include z₀ in
theorem inv_e : ∃ e' : EtaleHypercohomology (done Λ U.X) 0, e.comp e' (𝟙 U.X) 0 = DerivedArrowOver.id _ ∧ e'.comp e (𝟙 U.X) 0 = DerivedArrowOver.id _ := by
  let ℓ := lcEquiv U.X (ModuleCat.of Λ Λ) e
  let L : LocallyConstant U.X (ModuleCat.of Λ Λ) := ℓ.map fun c : Λ => c⁻¹
  let e' := (lcEquiv U.X (ModuleCat.of Λ Λ)).symm L
  have hg : ∀ s, DegreeZeroClassValues.fnOn U z₀ e' s = (DegreeZeroClassValues.fnOn U z₀ e s)⁻¹ := fun s => by
    show lcEquiv U.X (ModuleCat.of Λ Λ) e' _ = _
    rw [show lcEquiv U.X (ModuleCat.of Λ Λ) e' = L from LinearEquiv.apply_symm_apply _ _]
    rfl
  refine ⟨e', fn_inj P z₀ fun s => ?_, fn_inj P z₀ fun s => ?_⟩
  · rw [fn_comp P z₀, hg, fn_id]
    exact mul_inv_cancel₀ (lcEquiv_ne_zero P z₀ he (U.u z₀ s).pt)
  · rw [fn_comp P z₀, hg, fn_id]
    exact inv_mul_cancel₀ (lcEquiv_ne_zero P z₀ he (U.u z₀ s).pt)
omit he

include z₀ in
theorem perfect (b : ℕ) : Function.Bijective fun v : DerivedArrowOver (𝟙 U.Xb) b U.J U.J =>
    (tfun θ ∘ₗ v.actLinearMap (n - b) (topDeg n) (degEq n b) : Module.Dual Λ (EtaleHypercohomology U.J (n - b))) := by
  obtain ⟨e, he⟩ := exists_w P
  obtain ⟨e', h1, h2⟩ := inv_e P z₀ he
  have hw1 : (cupOperatorEquiv U 0 e).comp (cupOperatorEquiv U 0 e') (𝟙 U.Xb) 0 = DerivedArrowOver.id U.J := by
    rw [← cupOperatorEquiv_comp U (zero_add (0 : ℤ)), h1, cupOperatorEquiv_id]
  have hw2 : (cupOperatorEquiv U 0 e').comp (cupOperatorEquiv U 0 e) (𝟙 U.Xb) 0 = DerivedArrowOver.id U.J := by
    rw [← cupOperatorEquiv_comp U (zero_add (0 : ℤ)), h2, cupOperatorEquiv_id]
  have bij : Function.Bijective fun v : DerivedArrowOver (𝟙 U.Xb) b U.J U.J => (cupOperatorEquiv U 0 e).comp v (𝟙 U.Xb) b := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun v => (cupOperatorEquiv U 0 e').comp v (𝟙 U.Xb) b, fun v => ?_, fun v => ?_⟩
    · show (cupOperatorEquiv U 0 e').comp ((cupOperatorEquiv U 0 e).comp v (𝟙 U.Xb) b) (𝟙 U.Xb) b = v
      rw [← DerivedArrowOver.comp_assoc _ _ v (Category.comp_id (𝟙 U.Xb)) (Category.comp_id (𝟙 U.Xb)) (Category.comp_id (𝟙 U.Xb)) (zero_add (0 : ℤ)) (zero_add _) (zero_add _), hw2, DerivedArrowOver.id_comp]
    · show (cupOperatorEquiv U 0 e).comp ((cupOperatorEquiv U 0 e').comp v (𝟙 U.Xb) b) (𝟙 U.Xb) b = v
      rw [← DerivedArrowOver.comp_assoc _ _ v (Category.comp_id (𝟙 U.Xb)) (Category.comp_id (𝟙 U.Xb)) (Category.comp_id (𝟙 U.Xb)) (zero_add (0 : ℤ)) (zero_add _) (zero_add _), hw1, DerivedArrowOver.id_comp]
  have eq : (fun v : DerivedArrowOver (𝟙 U.Xb) b U.J U.J =>
      (tfun θ ∘ₗ v.actLinearMap (n - b) (topDeg n) (degEq n b) : Module.Dual Λ (EtaleHypercohomology U.J (n - b)))) =
      (fun v : DerivedArrowOver (𝟙 U.Xb) b U.J U.J => (t₀ ∘ₗ v.actLinearMap (n - b) (topDeg n) (degEq n b) : Module.Dual Λ (EtaleHypercohomology U.J (n - b)))) ∘
        fun v => (cupOperatorEquiv U 0 e).comp v (𝟙 U.Xb) b := funext fun v => LinearMap.ext fun y => by
    show tfun θ (v.act y _ (degEq n b)) = t₀ (((cupOperatorEquiv U 0 e).comp v (𝟙 U.Xb) b).act y _ (degEq n b))
    rw [he, DerivedArrowOver.act_act _ v y (Category.comp_id (𝟙 U.Xb)) (degEq n b) (zero_add _) (zero_add _)]
  rw [eq]
  exact (P.hP _ _ (degEq n b)).comp bij
end PerfectFunctional
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace PullbackTraceCompatibility
open CupProductFunctoriality
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]

theorem exists_pull {U' U : UniformisationData₃ Λ G D} (m : U'.Mor U) : ∃ a : DerivedArrowOver m.cb 0 U'.J U.J, m.IsPull a :=
  (U.he.bij m.sq U'.e U'.he.1 0 (DerivedArrowOver.u m.c)).exists

theorem isTrace {U' U : UniformisationData₃ Λ G D} {m : U'.Mor U} {Q : EtaleCohomologyTheory.D Λ U.Xb} {ψ : DerivedArrowOver m.cb 0 U'.J Q}
    {κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q} {P₀ : EtaleCohomologyTheory.D Λ U.X} {φ₀ : DerivedArrowOver m.c 0 (done Λ U'.X) P₀}
    {τ₀ : DerivedArrowOver (𝟙 U.X) 0 (done Λ U.X) P₀} {ρ : DerivedArrowOver U.j 0 P₀ Q} (h : m.IsTraceD ψ κ φ₀ τ₀ ρ) : m.IsTrace ψ κ :=
  ⟨h.1, P₀, φ₀, τ₀, ρ, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem core {U' U : UniformisationData₃ Λ G D} (hPF : FiniteEtaleProjectionFormula Λ G D) (m₁ m₂ : U'.Mor U)
    {Q₁ : EtaleCohomologyTheory.D Λ U.Xb} {ψ₁ : DerivedArrowOver m₁.cb 0 U'.J Q₁} {κ₁ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q₁} {P₁ : EtaleCohomologyTheory.D Λ U.X}
    {φ₁ : DerivedArrowOver m₁.c 0 (done Λ U'.X) P₁} {τ₁ : DerivedArrowOver (𝟙 U.X) 0 (done Λ U.X) P₁} {ρ₁ : DerivedArrowOver U.j 0 P₁ Q₁}
    (h₁ : m₁.IsTraceD ψ₁ κ₁ φ₁ τ₁ ρ₁)
    {Q₂ : EtaleCohomologyTheory.D Λ U.Xb} {ψ₂ : DerivedArrowOver m₂.cb 0 U'.J Q₂} {κ₂ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q₂} {P₂ : EtaleCohomologyTheory.D Λ U.X}
    {φ₂ : DerivedArrowOver m₂.c 0 (done Λ U'.X) P₂} {τ₂ : DerivedArrowOver (𝟙 U.X) 0 (done Λ U.X) P₂} {ρ₂ : DerivedArrowOver U.j 0 P₂ Q₂}
    (h₂ : m₂.IsTraceD ψ₂ κ₂ φ₂ τ₂ ρ₂)
    (a₂ : DerivedArrowOver m₂.cb 0 U'.J U.J) (ha₂ : m₂.IsPull a₂) (b k N : ℤ) (hN : b + k = N)
    (T : EtaleHypercohomology U.J N →ₗ[Λ] Λ) (T' : EtaleHypercohomology U'.J N →ₗ[Λ] Λ)
    (hT₁ : ∀ z, T (m₁.shriekPushforward₂ h₁.1 κ₁ N z) = T' z) (hT₂ : ∀ z, T (m₂.shriekPushforward₂ h₂.1 κ₂ N z) = T' z)
    (x : EtaleHypercohomology (done Λ U.X) b) (y : EtaleHypercohomology U.J k) :
    T ((cupOperatorEquiv U b (trL h₂.2.1 τ₂ b ((DerivedArrowOver.u m₁.c).act x b))).act y N hN) =
      T ((cupOperatorEquiv U b x).act (m₁.shriekPushforward₂ h₁.1 κ₁ k (a₂.act y k)) N hN) := by
  subst hN
  have e1 := (hPF U' U m₂ Q₂ ψ₂ κ₂ P₂ φ₂ τ₂ ρ₂ h₂ b k).2 a₂ ha₂ ((DerivedArrowOver.u m₁.c).act x b)
    (cupOperatorEquiv U' b ((DerivedArrowOver.u m₁.c).act x b)) (cupOperatorEquiv U b (trL h₂.2.1 τ₂ b ((DerivedArrowOver.u m₁.c).act x b)))
    (cupOperatorEquiv_isCup U' _) (cupOperatorEquiv_isCup U _) y
  have e2 := (hPF U' U m₁ Q₁ ψ₁ κ₁ P₁ φ₁ τ₁ ρ₁ h₁ b k).1 x (cupOperatorEquiv U b x) (cupOperatorEquiv U' b ((DerivedArrowOver.u m₁.c).act x b))
    (cupOperatorEquiv_isCup U _) (cupOperatorEquiv_isCup U' _) (a₂.act y k)
  rw [← e1, hT₂, ← hT₁, e2]
end PullbackTraceCompatibility
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace HeckeDuality
open CupProductFunctoriality TopDegreeFunctional PerfectFunctional ZeroChainClasses
variable {Λ : Type} [Field Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]

theorem dual_hecke {S T : Type} [MulAction G S] [MulAction G T] (π₁ π₂ : T →[G] S)
    (fin₂ : ∀ s, (π₂ ⁻¹' {s}).Finite) (σ : funRep Λ G T ⟶ funRep Λ G S)
    (hσ : ∀ (a : T → Λ) (s : S), (σ.hom a : S → Λ) s = ∑ᶠ t ∈ π₂ ⁻¹' {s}, a t) (b : ℕ)
    (w : groupCohomology (funRep Λ G S) b) (h : groupHomology (Rep.ofMulAction Λ G S) b) :
    dualIso Λ G S b (groupCohomology.map (MonoidHom.id G) (funPull Λ π₁ ≫ σ) b w) h =
      dualIso Λ G S b w (groupHomology.map (MonoidHom.id G) (pushRep Λ π₁) b
        (groupHomology.map (MonoidHom.id G) (pullRep Λ π₂ fin₂) b h)) := by
  rw [groupCohomology.map_id_comp]
  show dualIso Λ G S b (groupCohomology.map (MonoidHom.id G) σ b
    (groupCohomology.map (MonoidHom.id G) (funPull Λ π₁) b w)) h = _
  rw [dualIso_tr π₂ fin₂ σ hσ b]
  show dualIso Λ G T b (groupCohomology.map (MonoidHom.id G) (funPull Λ π₁) b w) _ = _
  rw [dualIso_pull π₁ b]
  rfl

variable {n : ℕ} (θ : ∀ (U : UniformisationData₃ Λ G D) (k : ℕ), EtaleHypercohomology U.J (n - k) ≃ₗ[Λ] groupHomology (Rep.ofMulAction Λ G U.S) k)

def traceCompDual (U : UniformisationData₃ Λ G D) (b : ℕ) : DerivedArrowOver (𝟙 U.Xb) b U.J U.J →ₗ[Λ] Module.Dual Λ (EtaleHypercohomology U.J (n - b)) where
  toFun v := tfun (θ U) ∘ₗ v.actLinearMap (n - b) (topDeg n) (degEq n b)
  map_add' v w := LinearMap.ext fun y => by
    show tfun (θ U) ((v + w).act y _ _) = tfun (θ U) (v.act y _ _) + tfun (θ U) (w.act y _ _)
    rw [DerivedArrowOver.add_act, map_add]
  map_smul' r v := LinearMap.ext fun y => by
    show tfun (θ U) ((r • v).act y _ _) = r • tfun (θ U) (v.act y _ _)
    rw [DerivedArrowOver.smul_act, map_smul]

def poincarePairingEquiv₂ (U : UniformisationData₃ Λ G D) (hbij : ∀ b, Function.Bijective (traceCompDual θ U b)) (b : ℕ) :
    EtaleHypercohomology (done Λ U.X) b ≃ₗ[Λ] Module.Dual Λ (groupHomology (Rep.ofMulAction Λ G U.S) b) :=
  (cupOperatorEquiv U b).trans ((LinearEquiv.ofBijective (traceCompDual θ U b) (hbij b)).trans (θ U b).symm.dualMap)

theorem poincarePairingEquiv_apply₂ (U : UniformisationData₃ Λ G D) (hbij : ∀ b, Function.Bijective (traceCompDual θ U b)) (b : ℕ)
    (x : EtaleHypercohomology (done Λ U.X) b) (h : groupHomology (Rep.ofMulAction Λ G U.S) b) :
    poincarePairingEquiv₂ θ U hbij b x h = tfun (θ U) ((cupOperatorEquiv U b x).act ((θ U b).symm h) (topDeg n) (degEq n b)) := rfl

theorem traceFun_shriek (htr : ∀ (U' U : UniformisationData₃ Λ G D) (m : U'.Mor U) (Q : EtaleCohomologyTheory.D Λ U.Xb) (ψ : DerivedArrowOver m.cb 0 U'.J Q)
      (κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q) (h : m.IsTrace ψ κ) (k : ℕ) (y : EtaleHypercohomology U'.J (n - k)),
      θ U k (m.shriekPushforward₂ h.1 κ (n - k) y) = groupHomology.map (MonoidHom.id G) (pushRep Λ m.π) k (θ U' k y))
    {U' U : UniformisationData₃ Λ G D} (m : U'.Mor U) {Q : EtaleCohomologyTheory.D Λ U.Xb} {ψ : DerivedArrowOver m.cb 0 U'.J Q} {κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q}
    (h : m.IsTrace ψ κ) (z : EtaleHypercohomology U'.J (topDeg n)) : tfun (θ U) (m.shriekPushforward₂ h.1 κ (topDeg n) z) = tfun (θ U') z := by
  show homAug Λ G U.S (θ U 0 _) = homAug Λ G U'.S (θ U' 0 z)
  rw [htr U' U m Q ψ κ h 0 z, homAug_push]

theorem hecke (hPF : FiniteEtaleProjectionFormula Λ G D)
    (hpull : ∀ (U' U : UniformisationData₃ Λ G D) (m : U'.Mor U) (a : DerivedArrowOver m.cb 0 U'.J U.J), m.IsPull a → ∀ (k : ℕ) (y : EtaleHypercohomology U.J (n - k)),
      θ U' k (a.act y (n - k)) = groupHomology.map (MonoidHom.id G) (pullRep Λ m.π m.finiteFibres₂) k (θ U k y))
    (htr : ∀ (U' U : UniformisationData₃ Λ G D) (m : U'.Mor U) (Q : EtaleCohomologyTheory.D Λ U.Xb) (ψ : DerivedArrowOver m.cb 0 U'.J Q)
      (κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q) (h : m.IsTrace ψ κ) (k : ℕ) (y : EtaleHypercohomology U'.J (n - k)),
      θ U k (m.shriekPushforward₂ h.1 κ (n - k) y) = groupHomology.map (MonoidHom.id G) (pushRep Λ m.π) k (θ U' k y))
    {U' U : UniformisationData₃ Λ G D} (hbij : ∀ b, Function.Bijective (traceCompDual θ U b)) (m₁ m₂ : U'.Mor U)
    {Q₁ : EtaleCohomologyTheory.D Λ U.Xb} {ψ₁ : DerivedArrowOver m₁.cb 0 U'.J Q₁} {κ₁ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q₁} {P₁ : EtaleCohomologyTheory.D Λ U.X}
    {φ₁ : DerivedArrowOver m₁.c 0 (done Λ U'.X) P₁} {τ₁ : DerivedArrowOver (𝟙 U.X) 0 (done Λ U.X) P₁} {ρ₁ : DerivedArrowOver U.j 0 P₁ Q₁}
    (h₁ : m₁.IsTraceD ψ₁ κ₁ φ₁ τ₁ ρ₁)
    {Q₂ : EtaleCohomologyTheory.D Λ U.Xb} {ψ₂ : DerivedArrowOver m₂.cb 0 U'.J Q₂} {κ₂ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q₂} {P₂ : EtaleCohomologyTheory.D Λ U.X}
    {φ₂ : DerivedArrowOver m₂.c 0 (done Λ U'.X) P₂} {τ₂ : DerivedArrowOver (𝟙 U.X) 0 (done Λ U.X) P₂} {ρ₂ : DerivedArrowOver U.j 0 P₂ Q₂}
    (h₂ : m₂.IsTraceD ψ₂ κ₂ φ₂ τ₂ ρ₂) (b : ℕ) (x : EtaleHypercohomology (done Λ U.X) b)
    (h : groupHomology (Rep.ofMulAction Λ G U.S) b) :
    poincarePairingEquiv₂ θ U hbij b (trL h₂.2.1 τ₂ b ((DerivedArrowOver.u m₁.c).act x b)) h =
      poincarePairingEquiv₂ θ U hbij b x (groupHomology.map (MonoidHom.id G) (pushRep Λ m₁.π) b
        (groupHomology.map (MonoidHom.id G) (pullRep Λ m₂.π m₂.finiteFibres₂) b h)) := by
  obtain ⟨a₂, ha₂⟩ := PullbackTraceCompatibility.exists_pull m₂
  rw [poincarePairingEquiv_apply₂, poincarePairingEquiv_apply₂]
  have e := PullbackTraceCompatibility.core hPF m₁ m₂ h₁ h₂ a₂ ha₂ b ((n : ℤ) - (b : ℤ)) (topDeg n) (degEq n b) (tfun (θ U)) (tfun (θ U'))
    (traceFun_shriek θ htr m₁ (PullbackTraceCompatibility.isTrace h₁)) (traceFun_shriek θ htr m₂ (PullbackTraceCompatibility.isTrace h₂)) x ((θ U b).symm h)
  have e2 : m₁.shriekPushforward₂ h₁.1 κ₁ ((n : ℤ) - (b : ℤ)) (a₂.act ((θ U b).symm h) ((n : ℤ) - (b : ℤ))) =
      (θ U b).symm (groupHomology.map (MonoidHom.id G) (pushRep Λ m₁.π) b
        (groupHomology.map (MonoidHom.id G) (pullRep Λ m₂.π m₂.finiteFibres₂) b h)) := by
    rw [LinearEquiv.eq_symm_apply, htr U' U m₁ Q₁ ψ₁ κ₁ (PullbackTraceCompatibility.isTrace h₁) b, hpull U' U m₂ a₂ ha₂ b,
      LinearEquiv.apply_symm_apply]
  rw [e, e2]
end HeckeDuality
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
def ExistsTraceData (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (G D : Type) [Group G] [TopologicalSpace D] [MulAction G D] : Prop :=
  ∀ (U' U : UniformisationData₃ Λ G D) (m : U'.Mor U) (P₀ : EtaleCohomologyTheory.D Λ U.X) (φ₀ : DerivedArrowOver m.c 0 (done Λ U'.X) P₀)
    (τ₀ : DerivedArrowOver (𝟙 U.X) 0 (done Λ U.X) P₀), φ₀.IsPush → IsTr φ₀ τ₀ →
    ∃ (Q : EtaleCohomologyTheory.D Λ U.Xb) (ψ : DerivedArrowOver m.cb 0 U'.J Q) (κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q) (ρ : DerivedArrowOver U.j 0 P₀ Q), m.IsTraceD ψ κ φ₀ τ₀ ρ
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace BarComplexFibres
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]

structure CompactAnalyticModel (U : UniformisationData₃ Λ G D) where
  T : Type
  tT : TopologicalSpace T
  cT : CHaus T
  ε : SpecContinuousFunctions T ⟶ U.Xb
  an : IsAnalyticModel U.f ε
  cd : ℕ
  hcd : CohomologicalDimLE T Λ cd
attribute [instance] CompactAnalyticModel.tT CompactAnalyticModel.cT

theorem nonempty_compactAnalyticModel (hEx : StEx Λ) (U : UniformisationData₃ Λ G D) : Nonempty (CompactAnalyticModel U) := by
  obtain ⟨T, t1, t2, ε, h, k, hk⟩ := hEx U.Xb U.f U.pf
  exact ⟨⟨T, t1, t2, ε, h, k, hk⟩⟩

instance sep (U : UniformisationData₃ Λ G D) : IsSeparated U.f := by
  have := IsProj.isProper U.pf
  infer_instance

def homeo (hH : StHomeo) {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U) : A.T ≃ₜ Pts U.f :=
  (hH A.T U.Xb U.f A.ε A.an).homeomorph

theorem homeo_apply (hH : StHomeo) {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U) (t : A.T) : (homeo hH A t).1 = evalPoint t ≫ A.ε := rfl

def uT (hH : StHomeo) {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U) (x : D) (s : U.S) : A.T :=
  (homeo hH A).symm (Pts.map U.j rfl (U.u x s))

theorem loc (hH : StHomeo) (hP : StPtsMap) {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U) (s : U.S) :
    IsLocalHomeomorph fun x => uT hH A x s :=
  (homeo hH A).symm.isLocalHomeomorph.comp
    (((hP.2 U.X U.Xb U.f U.j).isLocalHomeomorph).comp (U.un.loc s))

theorem evalPoint_uniformisation_comp (hH : StHomeo) {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U) (x : D) (s : U.S) :
    evalPoint (uT hH A x s) ≫ A.ε = (U.u x s).1 ≫ U.j := by
  rw [← homeo_apply hH A, uT, Homeomorph.apply_symm_apply]; rfl

theorem u_eq_of_uT_eq (hH : StHomeo) (hP : StPtsMap) {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U) {x x' : D} {s s' : U.S}
    (h : uT hH A x s = uT hH A x' s') : U.u x s = U.u x' s' :=
  (hP.2 U.X U.Xb U.f U.j).injective ((homeo hH A).symm.injective h)

theorem uniformisation_smul_invariant (hH : StHomeo) {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U) (g : G) (x : D) (s : U.S) :
    uT hH A (g • x) (g • s) = uT hH A x s := by
  unfold uT; rw [(U.un.fib (g • x) (g • s) x s).2 ⟨g⁻¹, inv_smul_smul g x, inv_smul_smul g s⟩]

theorem cont_of (hO : Orient G D) (g : G) : Continuous fun x : D => g • x := by
  obtain ⟨H, _, _, _, _, _, ρ, hρ⟩ := hO
  have : (fun x : D => g • x) = fun x => ρ g • x := funext fun x => ((hρ g).1 x).symm
  rw [this]; exact continuous_const_smul _

def bar (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U) : BarDat A.T G D U.S where
  u := uT hH A
  loc := loc hH hP A
  inv := uniformisation_smul_invariant hH A
  cont := cont_of hO

theorem bar_fib (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U) :
    ∀ x s x' s', (bar hH hP hO A).u x s = (bar hH hP hO A).u x' s' → ∃ g : G, g • x = x' ∧ g • s = s' :=
  fun _ _ _ _ h => (U.un.fib _ _ _ _).1 (u_eq_of_uT_eq hH hP A h)

theorem mem_im (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U) (t : A.T) :
    (∃ x s, (bar hH hP hO A).u x s = t) ↔ ∃ y : Sp ℂ ⟶ U.X, evalPoint t ≫ A.ε = y ≫ U.j := by
  constructor
  · rintro ⟨x, s, rfl⟩
    exact ⟨_, evalPoint_uniformisation_comp hH A x s⟩
  · rintro ⟨y, hy⟩
    have hy' : y ≫ U.j ≫ U.f = 𝟙 _ := by
      rw [← Category.assoc, ← hy, Category.assoc, A.an.ovr, evalPoint_comp_structMap]
    obtain ⟨x, s, hxs⟩ := U.un.srj ⟨y, hy'⟩
    refine ⟨x, s, (homeo hH A).injective (Subtype.ext ?_)⟩
    show ((homeo hH A) (uT hH A x s)).1 = _
    rw [uT, Homeomorph.apply_symm_apply, homeo_apply, hy, hxs]
    rfl
end BarComplexFibres
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
variable (Λ : Type) [CommRing Λ]
def StPt : Prop := ∀ (T : Type) [TopologicalSpace T] [CHaus T] (q : LocalHomeoOver T) (V : (SpecContinuousFunctions T).Etale)
  (s : PullbackHypercohomologyAlong (LocalHomeoSheafComplex Λ q) (eh V) 0) (t : T) (v : Sp ℂ ⟶ V.left) (hv : v ≫ eh V = evalPoint t) (e : q.E), q.q ⁻¹' {t} = {e} →
  (show goodSub Λ q V from etSec (P Λ q) V s).1 ⟨v, t, hv⟩ = Finsupp.single e 1 →
  (s.res v (evalPoint t) hv).IsCartesianOfDegree
namespace OpenPartExtension
set_option linter.unusedSectionVars false
open BarComplexFibres
variable {Λ} {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
  (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U)

abbrev M : LocalHomeoOver A.T := (bar hH hP hO A).im

theorem isOpen_M : IsOpen {t : A.T | ∃ x s, (bar hH hP hO A).u x s = t} := by
  have : {t | ∃ x s, (bar hH hP hO A).u x s = t} = ⋃ s, Set.range fun x => (bar hH hP hO A).u x s := by
    ext; simp [eq_comm]; tauto
  rw [this]; exact isOpen_iUnion fun s => ((bar hH hP hO A).loc s).isOpenMap.isOpen_range

abbrev preimageOpenImmersion : pullback A.ε U.j ⟶ SpecContinuousFunctions A.T := pullback.fst A.ε U.j
abbrev eV : pullback A.ε U.j ⟶ U.X := pullback.snd A.ε U.j
theorem sq : IsPullback (preimageOpenImmersion A) (eV A) A.ε U.j := IsPullback.of_hasPullback _ _
instance : IsOpenImmersion (preimageOpenImmersion A) := inferInstance
abbrev PreimageEtaleScheme : (SpecContinuousFunctions A.T).Etale := Scheme.Etale.mk (preimageOpenImmersion A)

theorem mem_of_cpt (v : CPt (PreimageEtaleScheme A)) : ∃ x s, (bar hH hP hO A).u x s = v.tp := by
  refine (mem_im hH hP hO A v.tp).2 ⟨v.1 ≫ eV A, ?_⟩
  rw [← v.complexPoint_comp_eq_evalPoint]
  exact (congrArg (fun g => v.1 ≫ g) (sq A).w).trans (Category.assoc _ _ _).symm

def one (v : CPt (PreimageEtaleScheme A)) : (M hH hP hO A).E →₀ Λ := Finsupp.single ⟨v.tp, mem_of_cpt hH hP hO A v⟩ 1

theorem good_one : Good Λ (M hH hP hO A) (one hH hP hO A) := by
  intro v₀
  classical
  let S := {t : A.T | ∃ x s, (bar hH hP hO A).u x s = t}
  let σ : A.T → (M hH hP hO A).E := fun t => if h : t ∈ S then ⟨t, h⟩ else ⟨v₀.tp, mem_of_cpt hH hP hO A v₀⟩
  have hσ : ∀ t (h : t ∈ S), σ t = ⟨t, h⟩ := fun t h => by
    exact dif_pos h
  refine ⟨Set.univ, S, 1, fun _ => σ, fun _ => 1, isOpen_univ, trivial, isOpen_M hH hP hO A,
    fun v _ => mem_of_cpt hH hP hO A v, fun _ => ⟨?_, fun t ht => by show (σ t).1 = t; rw [hσ t ht]⟩, fun v _ => ?_⟩
  · refine continuousOn_iff_continuous_restrict.2
      ((continuous_subtype_val.subtype_mk (fun t : S => t.2)).congr fun t => ?_)
    simp only [Set.restrict_apply]; exact (hσ t.1 t.2).symm
  · rw [Fin.sum_univ_one, one]
    beta_reduce
    rw [hσ _ (mem_of_cpt hH hP hO A v)]

def cls : PullbackHypercohomologyAlong (LocalHomeoSheafComplex Λ (M hH hP hO A)) (eh (PreimageEtaleScheme A)) 0 :=
  (etSec (P Λ (M hH hP hO A)) (PreimageEtaleScheme A)).symm ⟨one hH hP hO A, good_one hH hP hO A⟩

theorem ex_ext : ∃! a : DerivedArrowOver A.ε 0 (LocalHomeoSheafComplex Λ (M hH hP hO A)) U.J,
    (DerivedArrowOver.cartesianArrow (preimageOpenImmersion A) _).comp a (preimageOpenImmersion A ≫ A.ε) 0 = ((cls hH hP hO A).comp (DerivedArrowOver.u (eV A)) (eV A) 0 (Category.id_comp _)).comp U.e (preimageOpenImmersion A ≫ A.ε) 0
      (sq A).w.symm :=
  U.he.bij (sq A) (DerivedArrowOver.cartesianArrow (preimageOpenImmersion A) _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) 0 _

def ext : DerivedArrowOver A.ε 0 (LocalHomeoSheafComplex Λ (M hH hP hO A)) U.J := (ex_ext hH hP hO A).exists.choose

theorem ext_spec : (DerivedArrowOver.cartesianArrow (preimageOpenImmersion A) _).comp (ext hH hP hO A) (preimageOpenImmersion A ≫ A.ε) 0 =
    ((cls hH hP hO A).comp (DerivedArrowOver.u (eV A)) (eV A) 0 (Category.id_comp _)).comp U.e (preimageOpenImmersion A ≫ A.ε) 0 (sq A).w.symm :=
  (ex_ext hH hP hO A).exists.choose_spec

end OpenPartExtension
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ExtensionAcyclicity
set_option linter.unusedSectionVars false
open BarComplexFibres OpenPartExtension
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
  (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U)

theorem isZero_P (t : A.T) (ht : ¬ ∃ x s, (bar hH hP hO A).u x s = t) :
    IsZero ((derivedEtalePullback Λ (evalPoint t)).obj (LocalHomeoSheafComplex Λ (M hH hP hO A))) := by
  have h1 : (M hH hP hO A).q ⁻¹' {t} = ∅ := by
    ext e; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro he; exact ht (he ▸ e.2)
  have h2 := (isZero_pb_iff_isZero_stalk (evalPoint t) (P Λ (M hH hP hO A))).2 (FreeSheafStalks.stalk_isZero (Λ := Λ) _ h1)
  exact ((singleTerm₂ Λ _).map_isZero h2).of_iso (((pb Λ (evalPoint t)).mapDerivedCategorySingleFunctor 0).app _)

theorem lift_of_range {t : A.T} (h : (evalPoint t ≫ A.ε) (IsLocalRing.closedPoint ℂ) ∈ Set.range U.j) :
    ∃ y : Sp ℂ ⟶ U.X, evalPoint t ≫ A.ε = y ≫ U.j := by
  refine ⟨IsOpenImmersion.lift U.j (evalPoint t ≫ A.ε) ?_, (IsOpenImmersion.lift_fac _ _ _).symm⟩
  rintro _ ⟨p, rfl⟩
  have : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
  rw [this]; exact h

theorem isZero_J (t : A.T) (ht : ¬ ∃ x s, (bar hH hP hO A).u x s = t) :
    IsZero ((derivedEtalePullback Λ (evalPoint t)).obj ((derivedEtalePullback Λ A.ε).obj U.J)) := by
  have h1 := U.he.2 ⟨ℂ, evalPoint t ≫ A.ε⟩ fun h => ht ((mem_im hH hP hO A t).2 (lift_of_range A h))
  exact h1.of_iso ((derivedPullbackCompIso Λ (evalPoint t) A.ε _ rfl).app U.J)

theorem isCartesianOfDegree_at_image_point (hPt : StPt Λ) (t : A.T) (ht : ∃ x s, (bar hH hP hO A).u x s = t) :
    ((DerivedArrowOver.cartesianArrow (evalPoint t) (LocalHomeoSheafComplex Λ (M hH hP hO A))).comp (ext hH hP hO A) (evalPoint t ≫ A.ε) 0).IsCartesianOfDegree := by
  obtain ⟨y, hy⟩ := (mem_im hH hP hO A t).1 ht
  let v : Sp ℂ ⟶ pullback A.ε U.j := pullback.lift (evalPoint t) y hy
  have hv : v ≫ eh (PreimageEtaleScheme A) = evalPoint t := pullback.lift_fst _ _ _
  have hv2 : v ≫ eV A = y := pullback.lift_snd _ _ _
  have hval : (show goodSub Λ (M hH hP hO A) (PreimageEtaleScheme A) from etSec (P Λ (M hH hP hO A)) (PreimageEtaleScheme A) (cls hH hP hO A)).1
      ⟨v, t, hv⟩ = Finsupp.single ⟨t, ht⟩ 1 := by
    dsimp only
    rw [show etSec (P Λ (M hH hP hO A)) (PreimageEtaleScheme A) (cls hH hP hO A) = ⟨one hH hP hO A, good_one hH hP hO A⟩ from
      LinearEquiv.apply_symm_apply _ _]
    show Finsupp.single _ 1 = _
    congr 2
    exact evalPoint_inj ((CPt.complexPoint_comp_eq_evalPoint (V := PreimageEtaleScheme A) ⟨v, t, hv⟩).symm.trans hv)
  have exists_place_above₆ : (M hH hP hO A).q ⁻¹' {t} = {⟨t, ht⟩} := by
    ext e; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
  have R1 := hPt A.T (M hH hP hO A) (PreimageEtaleScheme A) (cls hH hP hO A) t v hv ⟨t, ht⟩ exists_place_above₆ hval
  have R2 : ((DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (M hH hP hO A)) v (eh (PreimageEtaleScheme A)) (evalPoint t) hv).comp (cls hH hP hO A) v 0
      (Category.comp_id _)).IsCartesianOfDegree := by
    have e := DerivedArrowOver.act_comp_u (DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (M hH hP hO A)) v (eh (PreimageEtaleScheme A)) (evalPoint t) hv) (cls hH hP hO A) (add_zero 0)
    have := R1.comp (DerivedArrowOver.cst_isCartesianOfDegree (f := v) (ModuleCat.of Λ Λ)) (fg := v) (k := 0) (Category.id_comp _) (add_zero 0)
    exact cast (congrArg DerivedArrowOver.IsCartesianOfDegree e) this
  have R3 := R2.comp (DerivedArrowOver.cst_isCartesianOfDegree (f := eV A) (ModuleCat.of Λ Λ)) (fg := v ≫ eV A) (k := 0) rfl (add_zero 0)
  have E3 := DerivedArrowOver.comp_assoc (DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (M hH hP hO A)) v (eh (PreimageEtaleScheme A)) (evalPoint t) hv) (cls hH hP hO A)
    (DerivedArrowOver.u (eV A)) (Category.comp_id v) (Category.id_comp _) rfl (add_zero 0) (add_zero 0) (add_zero 0)
  have R3' := cast (congrArg DerivedArrowOver.IsCartesianOfDegree E3) R3
  have hw : (v ≫ eV A) ≫ U.j = evalPoint t ≫ A.ε := by rw [hy, ← hv2]
  have R4 := R3'.comp U.he.1 (fg := evalPoint t ≫ A.ε) (k := 0) hw (add_zero 0)
  have E4 := DerivedArrowOver.comp_assoc (DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (M hH hP hO A)) v (eh (PreimageEtaleScheme A)) (evalPoint t) hv)
    ((cls hH hP hO A).comp (DerivedArrowOver.u (eV A)) (eV A) 0 (Category.id_comp _)) U.e rfl (sq A).w.symm hw
    (add_zero 0) (add_zero 0) (add_zero 0)
  have R5 := cast (congrArg DerivedArrowOver.IsCartesianOfDegree E4) R4
  have E6 := DerivedArrowOver.comp_assoc (DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (M hH hP hO A)) v (eh (PreimageEtaleScheme A)) (evalPoint t) hv) (DerivedArrowOver.cartesianArrow (preimageOpenImmersion A) _)
    (ext hH hP hO A) hv rfl rfl (add_zero 0) (add_zero 0) (add_zero 0)
  have E7 := DerivedArrowOver.tr_comp_cart_eq_cart (LocalHomeoSheafComplex Λ (M hH hP hO A)) v (eh (PreimageEtaleScheme A)) (evalPoint t) hv
  have E := (E6.trans (congrArg (fun z => (DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (M hH hP hO A)) v (eh (PreimageEtaleScheme A)) (evalPoint t) hv).comp z
    (evalPoint t ≫ A.ε) 0 (by rw [← Category.assoc]; exact congrArg (· ≫ A.ε) hv)) (ext_spec hH hP hO A))).symm.trans
    (congrArg (fun z => z.comp (ext hH hP hO A) (evalPoint t ≫ A.ε) 0) E7)
  exact cast (congrArg DerivedArrowOver.IsCartesianOfDegree E) R5

theorem ext_cIso (hPt : StPt Λ) (t : A.T) :
    ((DerivedArrowOver.cartesianArrow (evalPoint t) (LocalHomeoSheafComplex Λ (M hH hP hO A))).comp (ext hH hP hO A) (evalPoint t ≫ A.ε) 0).IsCartesianOfDegree := by
  by_cases ht : ∃ x s, (bar hH hP hO A).u x s = t
  · exact isCartesianOfDegree_at_image_point hH hP hO A hPt t ht
  · rw [cart_comp_isCartesianOfDegree_iff_isIso]
    have h1 := isZero_J hH hP hO A t ht
    have h2 : IsZero ((derivedEtalePullback Λ (evalPoint t)).obj ((LocalHomeoSheafComplex Λ (M hH hP hO A))⟦(0 : ℤ)⟧)) :=
      (isZero_P hH hP hO A t ht).of_iso ((derivedEtalePullback Λ (evalPoint t)).mapIso ((shiftFunctorZero _ ℤ).app _))
    exact ⟨⟨h2.to_ _, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩

theorem bdd_J : Bdd U.J := U.he.bdd_c3 (bounded_single₂ _)

theorem ext_acyc (hPt : StPt Λ) (hCA : ∀ (X : SmallScheme₂) (f : X ⟶ Sp ℂ), IsProj f → Cmp Λ f) (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) :
    (ext hH hP hO A).Acyc := by
  obtain ⟨a', ha'⟩ := (DerivedArrowOver.cart_isCartesianOfDegree A.ε U.J).bij (𝟙 _) A.ε (Category.id_comp _) 0 0 rfl
    (LocalHomeoSheafComplex Λ (M hH hP hO A)) |>.2 (ext hH hP hO A)
  have hc : CartesianAtClosedPoints a' := fun t => by
    have := ext_cIso hH hP hO A hPt t
    rw [← ha', ← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) rfl (add_zero 0) (add_zero 0)
      (add_zero 0)] at this
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ this (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hJ : Bdd ((derivedEtalePullback Λ A.ε).obj U.J) := (DerivedArrowOver.cart_isCartesianOfDegree A.ε U.J).bdd (bdd_J (U := U))
  have h1 := closedPointIsoCriterion₂ A.T 0 _ _ a' (bounded_single₂ _) hJ hc
  have h2 := hCA U.Xb U.f U.pf A.T A.ε A.an U.J (bdd_J (U := U))
  rw [← ha']
  exact h1.comp h2 _ _

end ExtensionAcyclicity
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace BarChainComplex
set_option linter.unusedSectionVars false
open BarComplexFibres OpenPartExtension

structure Hy (Λ : Type) [CommRing Λ] (G D : Type) [Group G] [TopologicalSpace D] [MulAction G D] (n : ℕ) where
  hD : D ≃ₜ (Fin n → ℝ)
  hH : StHomeo
  hP : StPtsMap
  hFun : StFun
  hO : Orient G D
  hEx : StEx Λ
  hCA : ∀ (X : SmallScheme₂) (f : X ⟶ Sp ℂ), IsProj f → Cmp Λ f
  closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ
  hPt : StPt Λ
  hHA : ResolutionComputesCohomology Λ
  hIota : StIota Λ
  hSum : StSum Λ
  H : Type
  [gH : Group H]
  [tH : TopologicalSpace H]
  [iH : IsTopologicalGroup H]
  [aH : MulAction H D]
  [cH : ContinuousSMul H D]
  ρ : G →* H
  hρ : ∀ g, (∀ x : D, ρ g • x = g • x) ∧ Joined 1 (ρ g)
  o : ∀ (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T) (hs : IsLocalHomeomorph s),
      EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) n
  ho : IsOrientationClass Λ n D H o
  hBar : StBar2 Λ
  hTor : ∃ l : ℕ, Tor Λ l
attribute [instance] Hy.gH Hy.tH Hy.iH Hy.aH Hy.cH

section norm
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] {n : ℕ}

theorem eq_mk (X Y : AcyclicResolutionData Λ T n) (h1 : ∀ k, X.P k = Y.P k) (h2 : X.A = Y.A) (h3 : ∀ k, HEq (X.d k) (Y.d k))
    (h4 : HEq X.ε Y.ε) : X = Y := by
  obtain ⟨P, d, A, ε, dd, dε, ex0, ex, van⟩ := X
  obtain ⟨P', d', A', ε', dd', dε', ex0', ex', van'⟩ := Y
  obtain rfl : P = P' := funext h1
  obtain rfl : d = d' := funext fun k => eq_of_heq (h3 k)
  obtain rfl : A = A' := h2
  obtain rfl : ε = ε' := eq_of_heq h4
  rfl

theorem d_comp_d_of_heq (X : AcyclicResolutionData Λ T n) (P' : ℕ → Sh Λ (SpecContinuousFunctions T)) (d' : ∀ k, P' (k + 1) ⟶ P' k)
    (h1 : ∀ k, X.P k = P' k) (h3 : ∀ k, HEq (X.d k) (d' k)) : ∀ k, d' (k + 1) ≫ d' k = 0 := by
  obtain ⟨P, d, A, ε, dd, dε, ex0, ex, van⟩ := X
  obtain rfl : P = P' := funext h1
  obtain rfl : d = d' := funext fun k => eq_of_heq (h3 k)
  exact dd

theorem f_dε (X : AcyclicResolutionData Λ T n) (P' : ℕ → Sh Λ (SpecContinuousFunctions T)) (d' : ∀ k, P' (k + 1) ⟶ P' k) (A' : Sh Λ (SpecContinuousFunctions T))
    (ε' : P' 0 ⟶ A') (h1 : ∀ k, X.P k = P' k) (h2 : X.A = A') (h3 : ∀ k, HEq (X.d k) (d' k)) (h4 : HEq X.ε ε') :
    d' 0 ≫ ε' = 0 := by
  obtain ⟨P, d, A, ε, dd, dε, ex0, ex, van⟩ := X
  obtain rfl : P = P' := funext h1
  obtain rfl : d = d' := funext fun k => eq_of_heq (h3 k)
  obtain rfl : A = A' := h2
  obtain rfl : ε = ε' := eq_of_heq h4
  exact dε

theorem exact_augmentation_of_heq (X : AcyclicResolutionData Λ T n) (P' : ℕ → Sh Λ (SpecContinuousFunctions T)) (d' : ∀ k, P' (k + 1) ⟶ P' k) (A' : Sh Λ (SpecContinuousFunctions T))
    (ε' : P' 0 ⟶ A') (h1 : ∀ k, X.P k = P' k) (h2 : X.A = A') (h3 : ∀ k, HEq (X.d k) (d' k)) (h4 : HEq X.ε ε')
    (w : d' 0 ≫ ε' = 0) : ∀ t : T, ((ShortComplex.mk _ _ w).map (pb Λ (evalPoint t))).Exact ∧ Epi ((pb Λ (evalPoint t)).map ε') := by
  obtain ⟨P, d, A, ε, dd, dε, ex0, ex, van⟩ := X
  obtain rfl : P = P' := funext h1
  obtain rfl : d = d' := funext fun k => eq_of_heq (h3 k)
  obtain rfl : A = A' := h2
  obtain rfl : ε = ε' := eq_of_heq h4
  exact ex0

theorem f_ex (X : AcyclicResolutionData Λ T n) (P' : ℕ → Sh Λ (SpecContinuousFunctions T)) (d' : ∀ k, P' (k + 1) ⟶ P' k)
    (h1 : ∀ k, X.P k = P' k) (h3 : ∀ k, HEq (X.d k) (d' k)) (w : ∀ k, d' (k + 1) ≫ d' k = 0) :
    ∀ (t : T) (k : ℕ), ((ShortComplex.mk _ _ (w k)).map (pb Λ (evalPoint t))).Exact := by
  obtain ⟨P, d, A, ε, dd, dε, ex0, ex, van⟩ := X
  obtain rfl : P = P' := funext h1
  obtain rfl : d = d' := funext fun k => eq_of_heq (h3 k)
  exact ex

theorem f_van (X : AcyclicResolutionData Λ T n) (P' : ℕ → Sh Λ (SpecContinuousFunctions T)) (h1 : ∀ k, X.P k = P' k) :
    ∀ k (m : ℤ), m ≠ n → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj (P' k)) m) := by
  obtain ⟨P, d, A, ε, dd, dε, ex0, ex, van⟩ := X
  obtain rfl : P = P' := funext h1
  exact van

theorem f_psi {C : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Module Λ (C k)] (dC : ∀ k, C (k + 1) → C k)
    (X Y : AcyclicResolutionData Λ T n) (P' : ℕ → Sh Λ (SpecContinuousFunctions T)) (hY : ∀ k, Y.P k = P' k) (hXY : X = Y)
    (I : ℕ → Type) (z : ∀ k, I k → EtaleHypercohomology ((singleTerm₂ Λ _).obj (P' k)) n) (b : ∀ k, I k → C k)
    (H : ∃ ψ : ∀ k, EtaleHypercohomology ((singleTerm₂ Λ _).obj (X.P k)) n ≃ₗ[Λ] C k, (∀ k c, ψ k (X.δ k c) = dC k (ψ (k + 1) c)) ∧
      ∀ (k : ℕ) (i : I k) (e : (singleTerm₂ Λ _).obj (P' k) = (singleTerm₂ Λ _).obj (X.P k)),
        ψ k (cast (congrArg (fun K => EtaleHypercohomology K n) e) (z k i)) = b k i) :
    ∃ ψ : ∀ k, EtaleHypercohomology ((singleTerm₂ Λ _).obj (Y.P k)) n ≃ₗ[Λ] C k, (∀ k c, ψ k (Y.δ k c) = dC k (ψ (k + 1) c)) ∧
      ∀ (k : ℕ) (i : I k) (e : (singleTerm₂ Λ _).obj (P' k) = (singleTerm₂ Λ _).obj (Y.P k)),
        ψ k (cast (congrArg (fun K => EtaleHypercohomology K n) e) (z k i)) = b k i := by
  subst hXY; exact H
end norm

section gen
variable {Λ : Type} [CommRing Λ] {T G D S : Type} [TopologicalSpace T] [CHaus T] [Group G] [TopologicalSpace D]
  [MulAction G D] [MulAction G S] {n : ℕ} (B : BarDat T G D S)
  (o : ∀ (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T) (hs : IsLocalHomeomorph s),
      EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) n)

def zb (k : ℕ) (i : (Fin k → G) × S) : EtaleHypercohomology ((singleTerm₂ Λ _).obj (P Λ (B.bar k))) n :=
  (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (freeSheafPushforward (q := B.bar k) (q' := B.sheet i.2)
    (fun x : D => (⟨i, x⟩ : Σ i : (Fin k → G) × S, D))
      (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S => D)) fun _ => rfl))).act
      (o T (fun x => B.u x i.2) (B.loc i.2)) n

def BarCon : Prop := ∃ X : AcyclicResolutionData Λ T n, (∀ k, X.P k = P Λ (B.bar k)) ∧ X.A = P Λ B.im ∧
    (∀ k, HEq (X.d k) (B.d Λ k)) ∧ HEq X.ε (B.ε Λ) ∧
    ∃ ψ : ∀ k, EtaleHypercohomology ((singleTerm₂ Λ _).obj (X.P k)) n ≃ₗ[Λ]
        ((groupHomology.inhomogeneousChains (Rep.ofMulAction Λ G S)).X k),
      (∀ k c, ψ k (X.δ k c) = (groupHomology.inhomogeneousChains (Rep.ofMulAction Λ G S)).d (k + 1) k (ψ (k + 1) c)) ∧
      ∀ (k : ℕ) (i : (Fin k → G) × S) (e : (singleTerm₂ Λ _).obj (P Λ (B.bar k)) = (singleTerm₂ Λ _).obj (X.P k)),
        ψ k (cast (congrArg (fun K => EtaleHypercohomology K n) e) (zb B o k i)) = Finsupp.single i.1 (MonoidAlgebra.single i.2 1)

variable {B o} (hc : BarCon B o)
include hc

theorem bar_d_comp_d : ∀ k, B.d Λ (k + 1) ≫ B.d Λ k = 0 :=
  have ⟨X, h1, _, h3, _⟩ := hc
  d_comp_d_of_heq X (fun k => P Λ (B.bar k)) (fun k => B.d Λ k) h1 h3

theorem g_dε : B.d Λ 0 ≫ B.ε Λ = 0 :=
  have ⟨X, h1, h2, h3, h4, _⟩ := hc
  f_dε X (fun k => P Λ (B.bar k)) (fun k => B.d Λ k) _ (B.ε Λ) h1 h2 h3 h4

theorem bar_exact_augmentation : ∀ t : T, ((ShortComplex.mk _ _ (g_dε hc)).map (pb Λ (evalPoint t))).Exact ∧
    Epi ((pb Λ (evalPoint t)).map (B.ε Λ)) :=
  have ⟨X, h1, h2, h3, h4, _⟩ := hc
  exact_augmentation_of_heq X (fun k => P Λ (B.bar k)) (fun k => B.d Λ k) _ (B.ε Λ) h1 h2 h3 h4 (g_dε hc)

theorem g_ex : ∀ (t : T) (k : ℕ), ((ShortComplex.mk _ _ (bar_d_comp_d hc k)).map (pb Λ (evalPoint t))).Exact :=
  have ⟨X, h1, _, h3, _⟩ := hc
  f_ex X (fun k => P Λ (B.bar k)) (fun k => B.d Λ k) h1 h3 (bar_d_comp_d hc)

theorem g_van : ∀ k (m : ℤ), m ≠ n → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj (P Λ (B.bar k))) m) :=
  have ⟨X, h1, _⟩ := hc
  f_van X (fun k => P Λ (B.bar k)) h1

def barAcyclicResolution : AcyclicResolutionData Λ T n where
  P k := P Λ (B.bar k)
  d k := B.d Λ k
  A := P Λ B.im
  ε := B.ε Λ
  dd := bar_d_comp_d hc
  dε := g_dε hc
  ex0 := bar_exact_augmentation hc
  ex := g_ex hc
  van := g_van hc

theorem g_psi : ∃ ψ : ∀ k, EtaleHypercohomology ((singleTerm₂ Λ _).obj (P Λ (B.bar k))) n ≃ₗ[Λ]
        ((groupHomology.inhomogeneousChains (Rep.ofMulAction Λ G S)).X k),
      (∀ k c, ψ k ((barAcyclicResolution hc).δ k c) =
        (groupHomology.inhomogeneousChains (Rep.ofMulAction Λ G S)).d (k + 1) k (ψ (k + 1) c)) ∧
      ∀ (k : ℕ) (i : (Fin k → G) × S), ψ k (zb B o k i) = Finsupp.single i.1 (MonoidAlgebra.single i.2 1) := by
  obtain ⟨X, h1, h2, h3, h4, H⟩ := id hc
  obtain ⟨ψ, hψ, hb⟩ := f_psi (fun k => (groupHomology.inhomogeneousChains (Rep.ofMulAction Λ G S)).d (k + 1) k)
    X (barAcyclicResolution hc) (fun k => P Λ (B.bar k)) (fun _ => rfl) (eq_mk X (barAcyclicResolution hc) h1 h2 h3 h4) (fun k => (Fin k → G) × S)
    (zb B o) (fun k i => Finsupp.single i.1 (MonoidAlgebra.single i.2 1)) H
  exact ⟨ψ, hψ, fun k i => hb k i rfl⟩

def barChains : InhomogeneousChainModel.Cx (Rep.ofMulAction Λ G S) where
  V k := EtaleHypercohomology ((singleTerm₂ Λ _).obj (P Λ (B.bar k))) n
  δ := (barAcyclicResolution hc).δ
  ψ := (g_psi hc).choose
  hψ := (g_psi hc).choose_spec.1

theorem barChains_basis (k : ℕ) (i : (Fin k → G) × S) :
    (barChains hc).ψ k (zb B o k i) = Finsupp.single i.1 (MonoidAlgebra.single i.2 1) :=
  (g_psi hc).choose_spec.2 k i
end gen

variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D] {n : ℕ}
  (h : Hy Λ G D n) {U : UniformisationData₃ Λ G D} (A : CompactAnalyticModel U)

abbrev B : BarDat A.T G D U.S := bar h.hH h.hP h.hO A

theorem bar_con : BarCon (B h A) h.o :=
  h.hBar A.T G D U.S n h.hD (B h A) U.un.fre (bar_fib h.hH h.hP h.hO A) h.H h.ρ h.hρ h.o h.ho

def hd : AcyclicResolutionData Λ A.T n := barAcyclicResolution (bar_con h A)

def cx : InhomogeneousChainModel.Cx (Rep.ofMulAction Λ G U.S) := barChains (bar_con h A)

theorem sheet_class_eq_single (k : ℕ) (i : (Fin k → G) × U.S) :
    (cx h A).ψ k (zb (B h A) h.o k i) = Finsupp.single i.1 (MonoidAlgebra.single i.2 1) :=
  barChains_basis (bar_con h A) k i

end BarChainComplex
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace BarCohomologyComparison
set_option linter.unusedSectionVars false
open BarComplexFibres OpenPartExtension ExtensionAcyclicity BarChainComplex
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D] {n : ℕ}
  (h : Hy Λ G D n) {U : UniformisationData₃ Λ G D}

def an (U : UniformisationData₃ Λ G D) : CompactAnalyticModel U := Classical.choice (nonempty_compactAnalyticModel h.hEx U)

def cohomologyDegreeCast {X : SmallScheme₂} (K : EtaleCohomologyTheory.D Λ X) {a b : ℤ} (e : a = b) : EtaleHypercohomology K a ≃ₗ[Λ] EtaleHypercohomology K b := by
  subst e; exact LinearEquiv.refl _ _

theorem cohomologyDegreeCast_refl {X : SmallScheme₂} (K : EtaleCohomologyTheory.D Λ X) (a : ℤ) (c : EtaleHypercohomology K a) : cohomologyDegreeCast K (rfl : a = a) c = c := rfl

def E1 (A : CompactAnalyticModel U) (m : ℤ) : EtaleHypercohomology U.J m ≃ₗ[Λ] EtaleHypercohomology (LocalHomeoSheafComplex Λ (B h A).im) m :=
  LinearEquiv.ofBijective ((ext h.hH h.hP h.hO A).actLinearMap m m (zero_add m))
    (ext_acyc h.hH h.hP h.hO A h.hPt h.hCA h.closedPointIsoCriterion₂ m m (zero_add m))

theorem E1_apply (A : CompactAnalyticModel U) (m : ℤ) (c : EtaleHypercohomology U.J m) : E1 h A m c = (ext h.hH h.hP h.hO A).act c m := rfl

theorem hB (A : CompactAnalyticModel U) : ∃ B, CohomologicalDimLE A.T Λ B := ⟨A.cd, A.hcd⟩

def augmentedComparisonMap : ∀ (T : Type) [TopologicalSpace T] [CHaus T], (∃ B, CohomologicalDimLE T Λ B) → ∀ (X : AcyclicResolutionData Λ T n) (k : ℕ),
      EtaleHypercohomology ((singleTerm₂ Λ _).obj X.A) (n - (k + 1)) ≃ₗ[Λ]
        (LinearMap.ker (X.δ k) ⧸ (LinearMap.range (X.δ (k + 1))).comap (LinearMap.ker (X.δ k)).subtype) :=
  (h.hHA n).2.2.choose

def Q0 (A : CompactAnalyticModel U) : (EtaleHypercohomology ((singleTerm₂ Λ _).obj ((hd h A).P 0)) n ⧸ LinearMap.range ((hd h A).δ 0)) ≃ₗ[Λ]
    EtaleHypercohomology ((singleTerm₂ Λ _).obj (hd h A).A) n :=
  (Submodule.quotEquivOfEq _ _ ((h.hHA n).2.1 A.T A.cd A.hcd (hd h A)).2.symm) ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ ((h.hHA n).2.1 A.T A.cd A.hcd (hd h A)).1

def I0 (A : CompactAnalyticModel U) : (EtaleHypercohomology ((singleTerm₂ Λ _).obj ((hd h A).P 0)) n ⧸ LinearMap.range ((hd h A).δ 0)) ≃ₗ[Λ]
    groupHomology (Rep.ofMulAction Λ G U.S) 0 := (cx h A).cokerEquivHomologyZero

def I1 (A : CompactAnalyticModel U) (k : ℕ) : (LinearMap.ker ((hd h A).δ k) ⧸
    (LinearMap.range ((hd h A).δ (k + 1))).comap (LinearMap.ker ((hd h A).δ k)).subtype) ≃ₗ[Λ]
    groupHomology (Rep.ofMulAction Λ G U.S) (k + 1) := (cx h A).hIso k

def θ (U : UniformisationData₃ Λ G D) : ∀ k : ℕ, EtaleHypercohomology U.J (n - k) ≃ₗ[Λ] groupHomology (Rep.ofMulAction Λ G U.S) k
  | 0 => cohomologyDegreeCast U.J (by simp) ≪≫ₗ E1 h (an h U) n ≪≫ₗ (Q0 h (an h U)).symm ≪≫ₗ I0 h (an h U)
  | k + 1 => cohomologyDegreeCast U.J (by push_cast; ring) ≪≫ₗ E1 h (an h U) _ ≪≫ₗ
      augmentedComparisonMap h (an h U).T (hB (an h U)) (hd h (an h U)) k ≪≫ₗ I1 h (an h U) k

include h in
theorem vanish (U : UniformisationData₃ Λ G D) (m : ℤ) (hm : (n : ℤ) < m) : Subsingleton (EtaleHypercohomology U.J m) :=
  have := (h.hHA n).1 (an h U).T (an h U).cd (an h U).hcd (hd h (an h U)) m hm
  (E1 h (an h U) m).toEquiv.subsingleton_congr.2 this

end BarCohomologyComparison
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
open BarComplexFibres OpenPartExtension ExtensionAcyclicity BarChainComplex BarCohomologyComparison
section iota
variable (Λ : Type) [CommRing Λ]
def StIotaNat : Prop := ∀ (T T' : Type) [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] (φ : C(T', T))
  (q q' : LocalHomeoOver T') (c : q'.E → q.E) (hc : Continuous c) (hq : ∀ x, q.q (c x) = q'.q x)
  (h : IsLocalHomeomorph (φ ∘ q.q)) (h' : IsLocalHomeomorph (φ ∘ q'.q)),
  freeSheafPushforward (Λ := Λ) (q := q.push φ h) (q' := q'.push φ h') c hc (fun x => congrArg φ (hq x)) ≫ iota φ q h =
    iota φ q' h' ≫ (push Λ (spc φ)).map (freeSheafPushforward c hc hq)
end iota
section
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D] {n : ℕ}
  (h : Hy Λ G D n)
def StHcPull : Prop := ∀ (U' U : UniformisationData₃ Λ G D) (m : U'.Mor U) (a : DerivedArrowOver m.cb 0 U'.J U.J), m.IsPull a →
  ∀ (k : ℕ) (y : EtaleHypercohomology U.J (n - k)), θ h U' k (a.act y (n - k)) =
    groupHomology.map (MonoidHom.id G) (pullRep Λ m.π m.finiteFibres₂) k (θ h U k y)
def StHcTr : Prop := ∀ (U' U : UniformisationData₃ Λ G D) (m : U'.Mor U) (Q : EtaleCohomologyTheory.D Λ U.Xb) (ψ : DerivedArrowOver m.cb 0 U'.J Q)
  (κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q) (hm : m.IsTrace ψ κ) (k : ℕ) (y : EtaleHypercohomology U'.J (n - k)),
  θ h U k (m.shriekPushforward₂ hm.1 κ (n - k) y) = groupHomology.map (MonoidHom.id G) (pushRep Λ m.π) k (θ h U' k y)
def StHcCup : Prop := ∀ (U : UniformisationData₃ Λ G D) (x : EtaleHypercohomology (done Λ U.X) 0) (v : DerivedArrowOver (𝟙 U.Xb) 0 U.J U.J), U.IsCup x v →
  ∀ (a : U.S → Λ) (ha : ∀ (g : G) s, a (g • s) = a s),
  (∀ z s, lcEquiv U.X (ModuleCat.of Λ Λ) x (U.u z s).pt = a s) → ∀ (k : ℕ) (y : EtaleHypercohomology U.J (n - k)),
  θ h U k (v.act y (n - k)) = groupHomology.map (MonoidHom.id G) (mulRep Λ G a ha) k (θ h U k y)
end
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
open BarChainComplex BarCohomologyComparison
theorem stHc (Λ : Type) [Field Λ] (p : ℕ) [Coef Λ p 1] (G D : Type) [Group G] [TopologicalSpace D] [MulAction G D]
    (hH : StHomeo) (hP : StPtsMap) (hFun : StFun) (hEx : StEx Λ) (hCA : StCAll Λ (p ^ 1)) (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ)
    (hPt : StPt Λ) (hHA : ResolutionComputesCohomology Λ) (hIota : StIota Λ) (hSum : StSum Λ) (hOri : SheetOrientationCohomology Λ) (hBar : StBar2 Λ)
    (hSourceGaloisDataForLargePrimes : ∀ (n : ℕ) (h : Hy Λ G D n), StHcPull h) (hTr : ∀ (n : ℕ) (h : Hy Λ G D n), StHcTr h)
    (hCup : ∀ (n : ℕ) (h : Hy Λ G D n), StHcCup h) : StHc Λ G D := by
  intro n ⟨hD⟩ hO
  obtain ⟨H, _, _, _, _, _, ρ, hρ⟩ := id hO
  obtain ⟨o, c1, c2, c3, c4⟩ := hOri n D hD H
  let h : Hy Λ G D n :=
    { hD := hD, hH := hH, hP := hP, hFun := hFun, hO := hO, hEx := hEx, hCA := hCA, closedPointIsoCriterion₂ := closedPointIsoCriterion₂, hPt := hPt,
      hHA := hHA, hIota := hIota, hSum := hSum, H := H, ρ := ρ, hρ := hρ, o := o,
      ho := ⟨c1, c2, fun T _ _ s hs g hg _ hs' => c3 T s hs g hg hs', c4⟩, hBar := hBar,
      hTor := ⟨p ^ 1, inferInstance⟩ }
  exact ⟨θ h, vanish h, hSourceGaloisDataForLargePrimes n h, hTr n h, hCup n h⟩
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ShriekActionTrace
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
theorem shriek_act {U' U : UniformisationData₃ Λ G D} (m : U'.Mor U) {Q : EtaleCohomologyTheory.D Λ U.Xb} {ψ : DerivedArrowOver m.cb 0 U'.J Q}
    (hψ : ψ.IsPush) (κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q) (k : ℤ) (y : EtaleHypercohomology Q k) :
    m.shriekPushforward₂ hψ κ k (ψ.act y k) = κ.act y k := by
  have e : (LinearEquiv.ofBijective (ψ.actLinearMap k k (zero_add k)) (hψ.acyc k k (zero_add k))).symm (ψ.act y k) = y := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  unfold UniformisationData₃.Mor.shriekPushforward₂
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e]
  rfl
theorem traceLinear_eq_act {X' X : SmallScheme₂} {c : X' ⟶ X} {P : EtaleCohomologyTheory.D Λ X} {φ : DerivedArrowOver c 0 (done Λ X') P} (hφ : φ.IsPush)
    (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) {n : ℤ} (β : EtaleHypercohomology P n) (w : EtaleHypercohomology (done Λ X') n) (h : φ.act β n = w) :
    trL hφ τ n w = τ.act β n := by
  have e : (LinearEquiv.ofBijective (φ.actLinearMap n n (zero_add n)) (hφ.acyc n n (zero_add n))).symm w = β := by
    rw [LinearEquiv.symm_apply_eq]; exact h.symm
  unfold trL
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e]
  rfl
end ShriekActionTrace
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
open ShriekActionTrace
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
theorem second_projection_formula {U' U : UniformisationData₃ Λ G D} (m : U'.Mor U) {Q : EtaleCohomologyTheory.D Λ U.Xb} {ψ : DerivedArrowOver m.cb 0 U'.J Q}
    {κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q} {P₀ : EtaleCohomologyTheory.D Λ U.X} {φ₀ : DerivedArrowOver m.c 0 (done Λ U'.X) P₀}
    {τ₀ : DerivedArrowOver (𝟙 U.X) 0 (done Λ U.X) P₀} {ρ : DerivedArrowOver U.j 0 P₀ Q} (h : m.IsTraceD ψ κ φ₀ τ₀ ρ) {b k : ℤ}
    (a : DerivedArrowOver m.cb 0 U'.J U.J) (ha : m.IsPull a) (w : EtaleHypercohomology (done Λ U'.X) b) (v' : DerivedArrowOver (𝟙 U'.Xb) b U'.J U'.J)
    (v : DerivedArrowOver (𝟙 U.Xb) b U.J U.J) (hv' : U'.IsCup w v') (hv : U.IsCup (trL h.2.1 τ₀ b w) v) (y : EtaleHypercohomology U.J k) :
    m.shriekPushforward₂ h.1 κ (b + k) (v'.act (a.act y k) (b + k)) = v.act y (b + k) := by
  have hψ := h.1
  have hφ := h.2.1
  have E1 := h.2.2.2.2.1
  have E2 := h.2.2.2.2.2
  have hsq : m.c ≫ U.j = U'.j ≫ m.cb := m.sq.w.symm
  obtain ⟨β, hβ⟩ := (hψ.bij (𝟙 U.Xb) m.cb (Category.comp_id _) b b (zero_add b) U.J).2
    (v'.comp a m.cb b (Category.id_comp _) (add_zero b))
  obtain ⟨β₀, hβ₀⟩ := (U.he.1.bij (𝟙 U.X) U.j (Category.id_comp _) b b (add_zero b) P₀).2 (ρ.comp β U.j b)
  simp only at hβ hβ₀
  have h1 : φ₀.comp β₀ m.c b = w.comp (DerivedArrowOver.u m.c) m.c b := by
    apply (U.he.1.bij m.c (U'.j ≫ m.cb) hsq b b (add_zero b) (done Λ U'.X)).1
    simp only
    calc (φ₀.comp β₀ m.c b).comp U.e (U'.j ≫ m.cb) b
        = φ₀.comp (β₀.comp U.e U.j b) (U'.j ≫ m.cb) b :=
          DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) hsq (zero_add b) (add_zero b) (add_zero b)
      _ = φ₀.comp (ρ.comp β U.j b) (U'.j ≫ m.cb) b := by rw [hβ₀]
      _ = (φ₀.comp ρ (U'.j ≫ m.cb) 0).comp β (U'.j ≫ m.cb) b :=
          (DerivedArrowOver.comp_assoc _ _ _ hsq (Category.comp_id _) (Category.comp_id _) (add_zero 0) (zero_add b) (zero_add b)).symm
      _ = (U'.e.comp ψ (U'.j ≫ m.cb) 0).comp β (U'.j ≫ m.cb) b := by rw [E1]
      _ = U'.e.comp (ψ.comp β m.cb b) (U'.j ≫ m.cb) b :=
          DerivedArrowOver.comp_assoc _ _ _ rfl (Category.comp_id _) (Category.comp_id _) (add_zero 0) (zero_add b) (zero_add b)
      _ = U'.e.comp (v'.comp a m.cb b) (U'.j ≫ m.cb) b := by rw [hβ]
      _ = (U'.e.comp v' U'.j b).comp a (U'.j ≫ m.cb) b :=
          (DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) rfl (zero_add b) (add_zero b) (add_zero b)).symm
      _ = (w.comp U'.e U'.j b).comp a (U'.j ≫ m.cb) b := by rw [hv']
      _ = w.comp (U'.e.comp a (U'.j ≫ m.cb) 0) (U'.j ≫ m.cb) b :=
          DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) rfl rfl (add_zero b) (add_zero 0) (add_zero b)
      _ = w.comp ((DerivedArrowOver.u m.c).comp U.e (U'.j ≫ m.cb) 0) (U'.j ≫ m.cb) b := by rw [ha]
      _ = (w.comp (DerivedArrowOver.u m.c) m.c b).comp U.e (U'.j ≫ m.cb) b :=
          (DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) hsq hsq (add_zero b) (add_zero 0) (add_zero b)).symm
  have h2 : φ₀.act β₀ b = w := DerivedArrowOver.act_inj m.c ((DerivedArrowOver.act_comp_u φ₀ β₀ (zero_add b)).trans h1)
  have h3 : τ₀.comp β₀ (𝟙 U.X) b = trL hφ τ₀ b w := by
    rw [traceLinear_eq_act hφ τ₀ β₀ w h2, DerivedArrowOver.act_id_map τ₀ β₀ (zero_add b)]
  have h4 : κ.comp β (𝟙 U.Xb) b = v := by
    apply (key_bij_3g U.j U.J U.he.2 U.e U.he.1 b).1
    simp only
    rw [hv]
    calc U.e.comp (κ.comp β (𝟙 U.Xb) b) U.j b = (U.e.comp κ U.j 0).comp β U.j b :=
          (DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (add_zero 0)
            (zero_add b) (zero_add b)).symm
      _ = (τ₀.comp ρ U.j 0).comp β U.j b := by rw [E2]
      _ = τ₀.comp (ρ.comp β U.j b) U.j b :=
          DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
            (zero_add b) (zero_add b)
      _ = τ₀.comp (β₀.comp U.e U.j b) U.j b := by rw [hβ₀]
      _ = (τ₀.comp β₀ (𝟙 U.X) b).comp U.e U.j b :=
          (DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) (Category.id_comp _) (zero_add b)
            (add_zero b) (add_zero b)).symm
      _ = _ := by rw [h3]
  rw [DerivedArrowOver.act_act v' a y (Category.id_comp _) (zero_add k) rfl (add_zero b), ← hβ,
    ← DerivedArrowOver.act_act ψ β y (Category.comp_id _) rfl (zero_add _) (zero_add b), shriek_act,
    DerivedArrowOver.act_act κ β y (Category.id_comp _) rfl (zero_add _) (zero_add b), h4]
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
open ShriekActionTrace
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
theorem cup_of_van {U' U : UniformisationData₃ Λ G D} (m : U'.Mor U) {Q : EtaleCohomologyTheory.D Λ U.Xb} {ψ : DerivedArrowOver m.cb 0 U'.J Q}
    {κ : DerivedArrowOver (𝟙 U.Xb) 0 U.J Q} {P₀ : EtaleCohomologyTheory.D Λ U.X} {φ₀ : DerivedArrowOver m.c 0 (done Λ U'.X) P₀}
    {τ₀ : DerivedArrowOver (𝟙 U.X) 0 (done Λ U.X) P₀} {ρ : DerivedArrowOver U.j 0 P₀ Q} (h : m.IsTraceD ψ κ φ₀ τ₀ ρ)
    (hvan : VanOn Q (Set.range U.j)ᶜ) {b k : ℤ} (x : EtaleHypercohomology (done Λ U.X) b) (v : DerivedArrowOver (𝟙 U.Xb) b U.J U.J)
    (v' : DerivedArrowOver (𝟙 U'.Xb) b U'.J U'.J) (hv : U.IsCup x v) (hv' : U'.IsCup ((DerivedArrowOver.u m.c).act x b) v')
    (z : EtaleHypercohomology U'.J k) : m.shriekPushforward₂ h.1 κ (b + k) (v'.act z (b + k)) = v.act (m.shriekPushforward₂ h.1 κ k z) (b + k) := by
  have hψ := h.1
  have hρ := h.2.2.2.1
  have E1 := h.2.2.2.2.1
  have E2 := h.2.2.2.2.2
  have := m.fin
  have := m.et
  have hsq : m.c ≫ U.j = U'.j ≫ m.cb := m.sq.w.symm
  set x' := (DerivedArrowOver.u m.c).act x b with hx'
  obtain ⟨y, rfl⟩ := (hψ.acyc k k (zero_add k)).2 z
  obtain ⟨W, hW⟩ := (hψ.bij (𝟙 U.Xb) m.cb (Category.comp_id _) b b (zero_add b) Q).2
    (v'.comp ψ m.cb b (Category.id_comp _) (add_zero b))
  obtain ⟨W₀, hW₀⟩ := (hρ.bij (𝟙 U.X) U.j (Category.id_comp _) b b (add_zero b) P₀).2 (ρ.comp W U.j b)
  simp only at hW hW₀
  have h1 : φ₀.comp W₀ m.c b = x'.comp φ₀ m.c b := by
    apply (hρ.bij m.c (U'.j ≫ m.cb) hsq b b (add_zero b) (done Λ U'.X)).1
    simp only
    calc (φ₀.comp W₀ m.c b).comp ρ (U'.j ≫ m.cb) b
        = φ₀.comp (W₀.comp ρ U.j b) (U'.j ≫ m.cb) b :=
          DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) hsq (zero_add b) (add_zero b) (add_zero b)
      _ = φ₀.comp (ρ.comp W U.j b) (U'.j ≫ m.cb) b := by rw [hW₀]
      _ = (φ₀.comp ρ (U'.j ≫ m.cb) 0).comp W (U'.j ≫ m.cb) b :=
          (DerivedArrowOver.comp_assoc _ _ _ hsq (Category.comp_id _) (Category.comp_id _) (add_zero 0) (zero_add b) (zero_add b)).symm
      _ = (U'.e.comp ψ (U'.j ≫ m.cb) 0).comp W (U'.j ≫ m.cb) b := by rw [E1]
      _ = U'.e.comp (ψ.comp W m.cb b) (U'.j ≫ m.cb) b :=
          DerivedArrowOver.comp_assoc _ _ _ rfl (Category.comp_id _) (Category.comp_id _) (add_zero 0) (zero_add b) (zero_add b)
      _ = U'.e.comp (v'.comp ψ m.cb b) (U'.j ≫ m.cb) b := by rw [hW]
      _ = (U'.e.comp v' U'.j b).comp ψ (U'.j ≫ m.cb) b :=
          (DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) rfl (zero_add b) (add_zero b) (add_zero b)).symm
      _ = (x'.comp U'.e U'.j b).comp ψ (U'.j ≫ m.cb) b := by rw [hv']
      _ = x'.comp (U'.e.comp ψ (U'.j ≫ m.cb) 0) (U'.j ≫ m.cb) b :=
          DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) rfl rfl (add_zero b) (add_zero 0) (add_zero b)
      _ = x'.comp (φ₀.comp ρ (U'.j ≫ m.cb) 0) (U'.j ≫ m.cb) b := by rw [E1]
      _ = (x'.comp φ₀ m.c b).comp ρ (U'.j ≫ m.cb) b :=
          (DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) hsq hsq (add_zero b) (add_zero 0) (add_zero b)).symm
  have h3 : τ₀.comp W₀ (𝟙 U.X) b = x.comp τ₀ (𝟙 U.X) b := proj_arrow m.c h.2.1 h.2.2.1 x W₀ h1
  have h4 : κ.comp W (𝟙 U.Xb) b = v.comp κ (𝟙 U.Xb) b := by
    apply (key_bij_3g U.j Q hvan U.e U.he.1 b).1
    simp only
    calc U.e.comp (κ.comp W (𝟙 U.Xb) b) U.j b = (U.e.comp κ U.j 0).comp W U.j b :=
          (DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (add_zero 0)
            (zero_add b) (zero_add b)).symm
      _ = (τ₀.comp ρ U.j 0).comp W U.j b := by rw [E2]
      _ = τ₀.comp (ρ.comp W U.j b) U.j b :=
          DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
            (zero_add b) (zero_add b)
      _ = τ₀.comp (W₀.comp ρ U.j b) U.j b := by rw [hW₀]
      _ = (τ₀.comp W₀ (𝟙 U.X) b).comp ρ U.j b :=
          (DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) (Category.id_comp _) (zero_add b)
            (add_zero b) (add_zero b)).symm
      _ = (x.comp τ₀ (𝟙 U.X) b).comp ρ U.j b := by rw [h3]
      _ = x.comp (τ₀.comp ρ U.j 0) U.j b :=
          DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero b)
            (add_zero 0) (add_zero b)
      _ = x.comp (U.e.comp κ U.j 0) U.j b := by rw [E2]
      _ = (x.comp U.e U.j b).comp κ U.j b :=
          (DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero b)
            (add_zero 0) (add_zero b)).symm
      _ = (U.e.comp v U.j b).comp κ U.j b := by rw [hv]
      _ = U.e.comp (v.comp κ (𝟙 U.Xb) b) U.j b :=
          DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) (Category.comp_id _) (zero_add b)
            (add_zero b) (add_zero b)
  rw [shriek_act, DerivedArrowOver.act_act v' ψ y (Category.id_comp _) (zero_add k) rfl (add_zero b), ← hW,
    ← DerivedArrowOver.act_act ψ W y (Category.comp_id _) rfl (zero_add _) (zero_add b), shriek_act,
    DerivedArrowOver.act_act κ W y (Category.id_comp _) rfl (zero_add _) (zero_add b), h4,
    DerivedArrowOver.act_act v κ y (Category.id_comp _) (zero_add k) rfl (add_zero b)]
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace CompactifiedBaseChange
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
theorem properBaseChange_cb {n : ℕ} [Tor Λ n] {U' U : UniformisationData₃ Λ G D} (m : U'.Mor U) : UniversalPushforwardBaseChange Λ m.cb := by
  have hn : IsUnit (n : ℂ) := (Nat.cast_ne_zero.2 (Tor.ne (Λ := Λ))).isUnit
  have := U.pf.isProper
  have := U'.pf.isProper
  let Γ : U'.Xb ⟶ pullback U.f U'.f := pullback.lift m.cb (𝟙 U'.Xb) (by rw [m.ov, Category.id_comp])
  have h1 : Γ ≫ pullback.snd U.f U'.f = 𝟙 _ := pullback.lift_snd _ _ _
  have h2 : Γ ≫ pullback.fst U.f U'.f = m.cb := pullback.lift_fst _ _ _
  have : IsClosedImmersion (Γ ≫ pullback.snd U.f U'.f) := by rw [h1]; infer_instance
  have : IsClosedImmersion Γ := IsClosedImmersion.of_comp Γ (pullback.snd U.f U'.f)
  have hf : UniversalPushforwardBaseChange Λ (pullback.fst U.f U'.f) :=
    (properBaseChange_of_isProj hn U'.pf).bc (IsPullback.of_hasPullback U.f U'.f).flip
  rw [← h2]
  exact (universalPushforwardBaseChange_integral Γ).comp hf
end CompactifiedBaseChange
open CompactifiedBaseChange
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
theorem UniformisationData₃.uniformisation_complex_bdd (U : UniformisationData₃ Λ G D) : Bdd U.J := ⟨0, ind_isGE_open U.j U.he.1 U.he.2 0⟩
theorem van_push {n : ℕ} [Tor Λ n] {U' U : UniformisationData₃ Λ G D} (m : U'.Mor U) {Q : EtaleCohomologyTheory.D Λ U.Xb}
    {ψ : DerivedArrowOver m.cb 0 U'.J Q} (hψ : ψ.IsPush) : VanOn Q (Set.range U.j)ᶜ := by
  have := U.pf.isProper
  have : IsQuasiCompactSeparated U.Xb := qs_of_quasiCompact_of_isSeparated U.f
  refine vanOn_push_of_properBaseChange (properBaseChange_cb m) U'.uniformisation_complex_bdd hψ U'.he.2 fun z hz hz' => hz ?_
  obtain ⟨a, rfl⟩ := hz'
  refine ⟨m.c a, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← m.sq.w, Scheme.Hom.comp_apply]
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
theorem finiteEtaleProjectionFormula_holds (Λ : Type) [CommRing Λ] {n : ℕ} [Tor Λ n] (G D : Type) [Group G] [TopologicalSpace D]
    [MulAction G D] : FiniteEtaleProjectionFormula Λ G D := by
  intro U' U m Q ψ κ P₀ φ₀ τ₀ ρ h b k
  exact ⟨fun x v v' hv hv' z => cup_of_van m h (van_push m h.1) x v v' hv hv' z,
    fun a ha w v' v hv' hv y => second_projection_formula m h a ha w v' v hv' hv y⟩
end UniformisedCohomology
end
end
