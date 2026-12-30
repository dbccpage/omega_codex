import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartPairIncidence
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartRing
import Gln.AlgebraicGeometry.Resolution.Coordinates.EtaleCoordinates
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdeal
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Derivations.SheafOrderDrop
import Gln.AlgebraicGeometry.Resolution.Derivations.SmoothDerivBaseChange
import Gln.AlgebraicGeometry.Resolution.Derivations.Taylor
import Gln.AlgebraicGeometry.Resolution.Derivations.TaylorCompare
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.ForMathlib.SchemeLemmas
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.MaximalContact.StalkSpreading

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

theorem sub_mem_maximalIdeal_of_apply_eq {R K : Type*} [CommRing R] [IsLocalRing R] [CommRing K]
    (f : R →+* K) (hK : IsField K) [IsLocalHom f] {a b : R} (h : f a = f b) :
    a - b ∈ IsLocalRing.maximalIdeal R := by
  have : Nontrivial K := ⟨hK.exists_pair_ne⟩
  have h0 : f (a - b) = 0 := by rw [map_sub, h, sub_self]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu' : IsUnit (f (a - b)) := hu.map f
  rw [h0] at hu'
  exact zero_ne_one (isUnit_zero_iff.mp hu')

section Charts

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem coordFun_topIso_eq_coord (c : EtaleChart p U m) (j : Fin m) :
    U.topIso.hom.hom (c.coordFun j) = c.coord j :=
  rfl

private theorem ι_appLE_top_eq_topIso_inv {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact AlgebraicGeometry.Scheme.presheaf_map_eq_of_parallel ..

private theorem germ_topIso_inv_mem_maximalIdeal {X₁ : Scheme.{u}} (V : X₁.Opens) (y : ↥X₁)
    (hy : y ∈ V) (htop : openPoint V y hy ∈ (⊤ : (V.toScheme).Opens)) (s : Γ(X₁, V))
    (hs : (X₁.presheaf.germ V y hy).hom s ∈ IsLocalRing.maximalIdeal ↑(X₁.presheaf.stalk y)) :
    (V.toScheme.presheaf.germ ⊤ (openPoint V y hy) htop).hom (V.topIso.inv.hom s) ∈
      IsLocalRing.maximalIdeal ↑(V.toScheme.presheaf.stalk (openPoint V y hy)) := by
  have e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V := fun z _ => z.2
  have hy' : openPoint V y hy ∈ V.ι ⁻¹ᵁ V := hy
  have hnu : ¬ IsUnit ((X₁.presheaf.germ V y hy).hom s) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hs
    exact hs
  have happ : V.topIso.inv = V.ι.app V ≫ V.toScheme.presheaf.map (homOfLE e).op :=
    (ι_appLE_top_eq_topIso_inv V e).symm
  have h1 : V.topIso.inv ≫ V.toScheme.presheaf.germ ⊤ (openPoint V y hy) htop
      = V.ι.app V ≫ V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ V) (openPoint V y hy) hy' := by
    rw [happ, Category.assoc, TopCat.Presheaf.germ_res]
  have h2 : (V.toScheme.presheaf.germ ⊤ (openPoint V y hy) htop).hom (V.topIso.inv.hom s)
      = (V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ V) (openPoint V y hy) hy').hom
          ((V.ι.app V).hom s) := by
    have h := congrArg
      (fun f : Γ(X₁, V) ⟶ V.toScheme.presheaf.stalk (openPoint V y hy) =>
        CommRingCat.Hom.hom f s) h1
    exact h
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, h2]
  intro hu
  apply hnu
  have hmem : openPoint V y hy ∈ V.ι ⁻¹ᵁ (X₁.basicOpen s) := by
    rw [Scheme.preimage_basicOpen]
    exact (V.toScheme.mem_basicOpen ((V.ι.app V).hom s) (openPoint V y hy) hy').2 hu
  exact (X₁.mem_basicOpen s y hy).1 hmem

theorem chartsAgreeAt_of_coord_eq_of_germ_mem {n : ℕ} (c₁ c₂ : EtaleChart p U n) (j : Fin n)
    (x : X) (hx : x ∈ U)
    (hcoord : ∀ i : Fin n, i ≠ j → c₁.coord i = c₂.coord i)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.coord j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.coord j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x)) :
    ChartsAgreeAt c₁ c₂ x hx := by
  refine chartsAgreeAt_of_germ_sub_mem_maximalIdeal c₁ c₂ x hx ?_
  intro i
  by_cases hij : i = j
  · rw [hij]
    have e1 : U.topIso.inv.hom (c₁.coord j) = c₁.coordFun j :=
      Iso.hom_inv_id_apply U.topIso (c₁.coordFun j)
    have e2 : U.topIso.inv.hom (c₂.coord j) = c₂.coordFun j :=
      Iso.hom_inv_id_apply U.topIso (c₂.coordFun j)
    have h1 := germ_topIso_inv_mem_maximalIdeal U x hx (by trivial) (c₁.coord j) hg₁
    have h2 := germ_topIso_inv_mem_maximalIdeal U x hx (by trivial) (c₂.coord j) hg₂
    rw [e1] at h1
    rw [e2] at h2
    rw [map_sub]
    exact Submodule.sub_mem _ h1 h2
  · have hc := hcoord i hij
    have h' : U.topIso.inv.hom (U.topIso.hom.hom (c₁.coordFun i))
        = U.topIso.inv.hom (U.topIso.hom.hom (c₂.coordFun i)) :=
      congrArg (fun z => U.topIso.inv.hom z) hc
    have h'' : c₁.coordFun i = c₂.coordFun i :=
      (Iso.hom_inv_id_apply U.topIso (c₁.coordFun i)).symm.trans
        (h'.trans (Iso.hom_inv_id_apply U.topIso (c₂.coordFun i)))
    rw [h'', sub_self, map_zero]
    exact Submodule.zero_mem _

theorem coordIdeal_eq_of_coord_eq {n : ℕ} (hU : IsAffineOpen U) (c₁ c₂ : EtaleChart p U n)
    (S : Finset (Fin n)) (h : ∀ i ∈ S, c₁.coord i = c₂.coord i) :
    c₁.coordIdeal S = c₂.coordIdeal S := by
  have hUaff : IsAffine U.toScheme := hU
  have hcf : ∀ i ∈ S,
      (c₁.map.appTop).hom (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up i : ULift.{u} (Fin n)))
        = (c₂.map.appTop).hom (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up i : ULift.{u} (Fin n))) := by
    intro i hi
    have h1 := congrArg (fun z : Γ(X, U) => U.topIso.inv.hom z) (h i hi)
    have key : c₁.coordFun i = c₂.coordFun i :=
      (Iso.hom_inv_id_apply U.topIso (c₁.coordFun i)).symm.trans
        (h1.trans (Iso.hom_inv_id_apply U.topIso (c₂.coordFun i)))
    exact key
  rw [EtaleChart.coordIdeal_eq, EtaleChart.coordIdeal_eq, coordSubspaceIdeal_eq,
    Scheme.IdealSheafData.comap_ofIdealTop_res, Scheme.IdealSheafData.comap_ofIdealTop_res,
    Ideal.map_span, Ideal.map_span]
  refine congrArg Scheme.IdealSheafData.ofIdealTop (congrArg Ideal.span ?_)
  refine Set.image_congr ?_
  rintro _ ⟨i, hi, rfl⟩
  exact hcf i (Finset.mem_coe.mp hi)

end Charts

private theorem mem_maximalIdeal_of_map_eq_zero {A C : Type*} [CommRing A] [CommRing C]
    [IsLocalRing A] [Nontrivial C] (σ : A →+* C) {a : A} (ha : σ a = 0) :
    a ∈ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 : IsUnit (σ a) := hu.map σ
  rw [ha] at h1
  exact zero_ne_one (isUnit_zero_iff.mp h1)

private theorem eqToHom_comp_stalkMap_congr {X W : Scheme.{u}} (f g : W ⟶ X) (hfg : f = g)
    (z : ↥W) (x : ↥X) (hf : f.base z = x) (hg : g.base z = x) :
    eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap z
      = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm) ≫ g.stalkMap z := by
  subst hfg
  rfl

private theorem map_stalkMap_stalkIdeal_eq {X W : Scheme.{u}} (f : W ⟶ X) (I : X.IdealSheafData)
    (z : ↥W) (x : ↥X) (hfz : f.base z = x) :
    Ideal.map ((f.stalkMap z).hom) (stalkIdeal I (f.base z))
      = Ideal.map ((eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm)
          ≫ f.stalkMap z).hom) (stalkIdeal I x) := by
  subst hfz
  rw [eqToHom_refl, Category.id_comp]

private theorem eqToHom_comp_stalkMap_germ {X W : Scheme.{u}} (f : W ⟶ X) (z : ↥W) (x : ↥X)
    (hfz : f.base z = x) (U : X.Opens) (hxU : x ∈ U) (V : W.Opens) (hzV : z ∈ V)
    (e : V ≤ f ⁻¹ᵁ U) (s : Γ(X, U)) :
    (eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm) ≫ f.stalkMap z).hom
        ((X.presheaf.germ U x hxU).hom s)
      = (W.presheaf.germ V z hzV).hom ((f.appLE U V e).hom s) := by
  subst hfz
  have key : X.presheaf.germ U (f.base z) hxU ≫ f.stalkMap z
      = f.appLE U V e ≫ W.presheaf.germ V z hzV := by
    rw [Scheme.Hom.appLE, Category.assoc, W.presheaf.germ_res (homOfLE e) z hzV]
    simp
  have h2 := congrArg (fun t : Γ(X, U) ⟶ W.presheaf.stalk z => CommRingCat.Hom.hom t s) key
  rw [eqToHom_refl, Category.id_comp]
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h2

private theorem eqToHom_comp_stalkMap_mem_maximalIdeal {X W : Scheme.{u}} (f : W ⟶ X) (z : ↥W)
    (x : ↥X) (hfz : f.base z = x) {a : ↥(X.presheaf.stalk x)}
    (ha : a ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk x)) :
    (eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm) ≫ f.stalkMap z).hom a
      ∈ IsLocalRing.maximalIdeal ↥(W.presheaf.stalk z) := by
  subst hfz
  rw [eqToHom_refl, Category.id_comp]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  intro hu
  exact ha (isUnit_of_map_unit ((f.stalkMap z).hom) a hu)

private theorem appLE_topIso_hom_eq_appTop {X W : Scheme.{u}} (U : X.Opens) (f : W ⟶ X)
    (g : W ⟶ U.toScheme) (hfg : f = g ≫ U.ι) (e : (⊤ : W.Opens) ≤ f ⁻¹ᵁ U)
    (t : Γ(U.toScheme, ⊤)) :
    (f.appLE U ⊤ e).hom (U.topIso.hom.hom t) = (g.appTop).hom t := by
  subst hfg
  have e₀ : (⊤ : (U.toScheme).Opens) ≤ U.ι ⁻¹ᵁ U := fun z _ => z.2
  have e' : (⊤ : W.Opens) ≤ g ⁻¹ᵁ (⊤ : (U.toScheme).Opens) := fun z _ => trivial
  have hcomp : (g ≫ U.ι).appLE U ⊤ e = U.ι.appLE U ⊤ e₀ ≫ g.appLE ⊤ ⊤ e' :=
    (Scheme.Hom.appLE_comp_appLE ..).symm
  have hpar : W.presheaf.map (homOfLE e').op
      = W.presheaf.map (𝟙 (Opposite.op (⊤ : W.Opens))) :=
    AlgebraicGeometry.Scheme.presheaf_map_eq_of_parallel ..
  have hmapid : W.presheaf.map (homOfLE e').op = 𝟙 Γ(W, ⊤) := by
    rw [hpar, CategoryTheory.Functor.map_id]
  have happ : g.appLE (⊤ : (U.toScheme).Opens) (⊤ : W.Opens) e' = g.appTop := by
    show g.app ⊤ ≫ W.presheaf.map (homOfLE e').op = g.appTop
    rw [hmapid]
    exact Category.comp_id _
  rw [hcomp, ι_appLE_top_eq_topIso_inv U e₀, happ]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact congrArg ((g.appTop).hom) (Iso.hom_inv_id_apply U.topIso t)

private theorem taylor_compare_of_coordShift (kk : Type u) [Field kk] {ι : Type u} {R : Type u}
    [CommRing R] {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    [Algebra kk R] [Algebra (MvPolynomial ι kk) R] [IsScalarTower kk (MvPolynomial ι kk) R]
    [Algebra.FormallyEtale (MvPolynomial ι kk) R]
    (φ φ' : R →+* B) (j : ι) (b : R)
    (hcong : ∀ f : R, φ f - φ' f ∈ IsLocalRing.maximalIdeal B)
    (hβ : φ b ∈ IsLocalRing.maximalIdeal B)
    (hconst : ∀ c : kk, φ (algebraMap (MvPolynomial ι kk) R (MvPolynomial.C c))
      = φ' (algebraMap (MvPolynomial ι kk) R (MvPolynomial.C c)))
    (hne : ∀ i : ι, i ≠ j → φ (EtaleCoordinates.coord kk ι R i)
      = φ' (EtaleCoordinates.coord kk ι R i))
    (hj : φ (EtaleCoordinates.coord kk ι R j) + φ b
      = φ' (EtaleCoordinates.coord kk ι R j)) :
    (∀ M J : Ideal R, b ∈ M → M * derivIdeal kk J ≤ J → Ideal.map φ' J ≤ Ideal.map φ J)
      ∧ (∀ Iid : Ideal B, φ b ∈ Iid → ∀ f : R, φ f - φ' f ∈ Iid) := by
  classical
  have hD1 : (EtaleCoordinates.partialDeriv kk ι R j) (EtaleCoordinates.coord kk ι R j) = 1 :=
    EtaleCoordinates.partialDeriv_coord_self kk ι R j
  have hD0 : ∀ i : ι, i ≠ j →
      (EtaleCoordinates.partialDeriv kk ι R j) (EtaleCoordinates.coord kk ι R i) = 0 :=
    fun i hi => EtaleCoordinates.partialDeriv_coord_of_ne kk ι R j i (Ne.symm hi)
  have hDC : ∀ c : kk, (EtaleCoordinates.partialDeriv kk ι R j)
      (algebraMap (MvPolynomial ι kk) R (MvPolynomial.C c)) = 0 := by
    intro c
    have hmap : algebraMap (MvPolynomial ι kk) R (MvPolynomial.C c) = algebraMap kk R c := by
      rw [IsScalarTower.algebraMap_apply kk (MvPolynomial ι kk) R c]
      simp [MvPolynomial.algebraMap_eq]
    rw [hmap]
    exact Derivation.map_algebraMap _ c
  have hvar : ∀ (i : ι) (N : ℕ), 1 ≤ N →
      Taylor.truncTaylor φ (EtaleCoordinates.partialDeriv kk ι R j) (φ b) N
          (algebraMap (MvPolynomial ι kk) R (MvPolynomial.X i)) -
        φ' (algebraMap (MvPolynomial ι kk) R (MvPolynomial.X i))
          ∈ IsLocalRing.maximalIdeal B ^ N := by
    intro i N hN
    have hco : algebraMap (MvPolynomial ι kk) R (MvPolynomial.X i)
        = EtaleCoordinates.coord kk ι R i := rfl
    rcases Nat.lt_or_ge N 2 with h2 | h2
    · have hN1 : N = 1 := by omega
      subst hN1
      rw [hco, truncTaylor_order_one, pow_one]
      rcases eq_or_ne i j with hij | hij
      · subst hij
        have hsub : φ (EtaleCoordinates.coord kk ι R i)
            - φ' (EtaleCoordinates.coord kk ι R i) = -(φ b) := by
          rw [← hj]; ring
        rw [hsub]
        exact Submodule.neg_mem _ hβ
      · rw [hne i hij, sub_self]
        exact Submodule.zero_mem _
    · rcases eq_or_ne i j with hij | hij
      · subst hij
        rw [hco, truncTaylor_of_deriv_deriv_eq_zero φ _ (φ b) N h2 _
            (by rw [hD1]; simp), hD1, map_one, one_mul, hj, sub_self]
        exact Submodule.zero_mem _
      · rw [hco, truncTaylor_of_deriv_deriv_eq_zero φ _ (φ b) N h2 _
            (by rw [hD0 i hij]; simp), hD0 i hij, map_zero, zero_mul, add_zero,
          hne i hij, sub_self]
        exact Submodule.zero_mem _
  have hrep := taylorReproduces_mvPolynomial (k := kk) (ι := ι) φ φ'
    (EtaleCoordinates.partialDeriv kk ι R j) (φ b) hβ hconst hDC hvar
  have : Algebra.FormallyUnramified (MvPolynomial ι kk) R := inferInstance
  refine ⟨fun M J hbM hMJ => ?_, fun Iid hbI f => ?_⟩
  · exact map_le_map_of_stable (MvPolynomial ι kk) φ φ'
      (EtaleCoordinates.partialDeriv kk ι R j) (φ b) b J hcong hβ hrep rfl
      (pow_mul_iterate_deriv_mem kk M J (EtaleCoordinates.partialDeriv kk ι R j) b hMJ hbM)
  · exact sub_mem_of_beta_mem (MvPolynomial ι kk) φ φ'
      (EtaleCoordinates.partialDeriv kk ι R j) (φ b) hcong hβ hrep Iid hbI f

private theorem chart_taylor_compare (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : EtaleChart p U n) (j : Fin n)
    (x : X) (hx : x ∈ U) [Algebra k ↥(X.presheaf.stalk x)]
    (halg : ∀ a : k, algebraMap k ↥(X.presheaf.stalk x) a = stalkAlgebraMap k p x a)
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    (φ φ' : ↥(X.presheaf.stalk x) →+* B) (b : ↥(X.presheaf.stalk x))
    (hcong : ∀ f : ↥(X.presheaf.stalk x), φ f - φ' f ∈ IsLocalRing.maximalIdeal B)
    (hβ : φ b ∈ IsLocalRing.maximalIdeal B)
    (hconst : ∀ a : k, φ (stalkAlgebraMap k p x a) = φ' (stalkAlgebraMap k p x a))
    (hne : ∀ i : Fin n, i ≠ j → φ ((X.presheaf.germ U x hx).hom (c.coord i))
      = φ' ((X.presheaf.germ U x hx).hom (c.coord i)))
    (hj : φ ((X.presheaf.germ U x hx).hom (c.coord j)) + φ b
      = φ' ((X.presheaf.germ U x hx).hom (c.coord j))) :
    (∀ M J : Ideal ↥(X.presheaf.stalk x), b ∈ M → M * derivIdeal k J ≤ J →
        Ideal.map φ' J ≤ Ideal.map φ J)
      ∧ (∀ Iid : Ideal B, φ b ∈ Iid → ∀ f : ↥(X.presheaf.stalk x), φ f - φ' f ∈ Iid) := by
  classical
  let instP : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x) :=
    RingHom.toAlgebra ((X.presheaf.germ U x hx).hom.comp c.chartRingHom)
  have instTow : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k)
      ↥(X.presheaf.stalk x) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [MvPolynomial.algebraMap_eq, halg a]
    show stalkAlgebraMap k p x a
      = (X.presheaf.germ U x hx).hom (c.chartRingHom (MvPolynomial.C a))
    rw [EtaleChart.chartRingHom_C, germ_sectionsAlgebraMap_apply]
  have instFE : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k)
      ↥(X.presheaf.stalk x) := by
    let instChart : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
    let instGerm : Algebra Γ(X, U) ↥(X.presheaf.stalk x) :=
      (X.presheaf.germ U x hx).hom.toAlgebra
    have : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U)
        ↥(X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
      c.algebra_formallyEtale hU
    have : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        ↥(X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
    have : Algebra.FormallyEtale Γ(X, U) ↥(X.presheaf.stalk x) :=
      Algebra.FormallyEtale.of_isLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    exact Algebra.FormallyEtale.comp (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U)
      ↥(X.presheaf.stalk x)
  have hcd : ∀ i : Fin n,
      EtaleCoordinates.coord k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) (ULift.up i)
        = (X.presheaf.germ U x hx).hom (c.coord i) := by
    intro i
    show (X.presheaf.germ U x hx).hom (c.chartRingHom (MvPolynomial.X (ULift.up i))) = _
    rw [EtaleChart.chartRingHom_X]
  have hconst' : ∀ a : k,
      φ (algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
            (MvPolynomial.C a))
        = φ' (algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
            (MvPolynomial.C a)) := by
    intro a
    have hA : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
        (MvPolynomial.C a) = stalkAlgebraMap k p x a := by
      show (X.presheaf.germ U x hx).hom (c.chartRingHom (MvPolynomial.C a)) = _
      rw [EtaleChart.chartRingHom_C, germ_sectionsAlgebraMap_apply]
    rw [hA, hconst a]
  have hne' : ∀ i : ULift.{u} (Fin n), i ≠ ULift.up j →
      φ (EtaleCoordinates.coord k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) i)
        = φ' (EtaleCoordinates.coord k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) i) := by
    rintro ⟨i⟩ hi
    have hij : i ≠ j := fun hc => hi (by rw [hc])
    rw [hcd i]
    exact hne i hij
  have hj' : φ (EtaleCoordinates.coord k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x)
        (ULift.up j)) + φ b
      = φ' (EtaleCoordinates.coord k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x)
        (ULift.up j)) := by
    rw [hcd j]
    exact hj
  exact taylor_compare_of_coordShift k φ φ' (ULift.up j) b hcong hβ hconst' hne' hj'

private theorem chartPair_stalkHom_compat (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} {n : ℕ} (c₁ c₂ : EtaleChart p U n) (x : X) (hx : x ∈ U)
    (h : ChartsAgreeAt c₁ c₂ x hx) :
    (∀ i : Fin n,
        (chartPairFstStalkHom c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.coord i))
          = (chartPairSndStalkHom c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₂.coord i)))
      ∧ (∀ a : k, (chartPairFstStalkHom c₁ c₂ x hx h).hom (stalkAlgebraMap k p x a)
          = (chartPairSndStalkHom c₁ c₂ x hx h).hom (stalkAlgebraMap k p x a))
      ∧ (∀ a : ↥(X.presheaf.stalk x),
          (chartPairSndStalkHom c₁ c₂ x hx h).hom a - (chartPairFstStalkHom c₁ c₂ x hx h).hom a
            ∈ IsLocalRing.maximalIdeal
                ↥((chartPair c₁ c₂).presheaf.stalk (chartPairPt c₁ c₂ x hx h))) := by
  have hfb : (chartPairFst c₁ c₂).base (chartPairPt c₁ c₂ x hx h) = x :=
    chartPairFst_chartPairPt c₁ c₂ x hx h
  have hsb : (chartPairSnd c₁ c₂).base (chartPairPt c₁ c₂ x hx h) = x :=
    chartPairSnd_chartPairPt c₁ c₂ x hx h
  have e₁ : (⊤ : (chartPair c₁ c₂).Opens) ≤ (chartPairFst c₁ c₂) ⁻¹ᵁ U :=
    fun z _ => ((pullback.fst c₁.map c₂.map).base z).2
  have e₂ : (⊤ : (chartPair c₁ c₂).Opens) ≤ (chartPairSnd c₁ c₂) ⁻¹ᵁ U :=
    fun z _ => ((pullback.snd c₁.map c₂.map).base z).2
  have F1 : ∀ i : Fin n,
      (chartPairFstStalkHom c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.coord i))
        = (chartPairSndStalkHom c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.coord i)) := by
    intro i
    rw [chartPairFstStalkHom_eq, chartPairSndStalkHom_eq,
      eqToHom_comp_stalkMap_germ (chartPairFst c₁ c₂) (chartPairPt c₁ c₂ x hx h) x hfb U hx ⊤
        trivial e₁ (c₁.coord i),
      eqToHom_comp_stalkMap_germ (chartPairSnd c₁ c₂) (chartPairPt c₁ c₂ x hx h) x hsb U hx ⊤
        trivial e₂ (c₂.coord i)]
    have hc₁ : c₁.coord i = U.topIso.hom.hom (c₁.coordFun i) := rfl
    have hc₂ : c₂.coord i = U.topIso.hom.hom (c₂.coordFun i) := rfl
    rw [hc₁, hc₂,
      appLE_topIso_hom_eq_appTop U (chartPairFst c₁ c₂) (pullback.fst c₁.map c₂.map) rfl e₁
        (c₁.coordFun i),
      appLE_topIso_hom_eq_appTop U (chartPairSnd c₁ c₂) (pullback.snd c₁.map c₂.map) rfl e₂
        (c₂.coordFun i)]
    exact congrArg _ (chartPair_coordFun_eq c₁ c₂ i)
  have F3 : ∀ a : k,
      (chartPairFstStalkHom c₁ c₂ x hx h).hom (stalkAlgebraMap k p x a)
        = (chartPairSndStalkHom c₁ c₂ x hx h).hom (stalkAlgebraMap k p x a) := by
    intro a
    rw [← germ_sectionsAlgebraMap_apply k p U x hx a, chartPairFstStalkHom_eq,
      chartPairSndStalkHom_eq,
      eqToHom_comp_stalkMap_germ (chartPairFst c₁ c₂) (chartPairPt c₁ c₂ x hx h) x hfb U hx ⊤
        trivial e₁ (sectionsAlgebraMap k p U a),
      eqToHom_comp_stalkMap_germ (chartPairSnd c₁ c₂) (chartPairPt c₁ c₂ x hx h) x hsb U hx ⊤
        trivial e₂ (sectionsAlgebraMap k p U a),
      sectionsAlgebraMap_appLE_apply k p (chartPairFst c₁ c₂) U ⊤ e₁ a,
      sectionsAlgebraMap_appLE_apply k p (chartPairSnd c₁ c₂) U ⊤ e₂ a,
      chartPair_comp_struct c₁ c₂]
  refine ⟨F1, F3, ?_⟩
  have hmor : chartPairLift c₁ c₂ x hx h ≫ chartPairFst c₁ c₂
      = chartPairLift c₁ c₂ x hx h ≫ chartPairSnd c₁ c₂ := by
    show chartPairLift c₁ c₂ x hx h ≫ (pullback.fst c₁.map c₂.map ≫ U.ι)
      = chartPairLift c₁ c₂ x hx h ≫ (pullback.snd c₁.map c₂.map ≫ U.ι)
    rw [chartPairLift_fst_assoc, chartPairLift_snd_assoc]
  have hbf : (chartPairLift c₁ c₂ x hx h ≫ chartPairFst c₁ c₂).base
      (specResidueFieldPt (openPoint U x hx)) = x := hfb
  have hbs : (chartPairLift c₁ c₂ x hx h ≫ chartPairSnd c₁ c₂).base
      (specResidueFieldPt (openPoint U x hx)) = x := hsb
  have hstalkeq := eqToHom_comp_stalkMap_congr (chartPairLift c₁ c₂ x hx h ≫ chartPairFst c₁ c₂)
    (chartPairLift c₁ c₂ x hx h ≫ chartPairSnd c₁ c₂) hmor
    (specResidueFieldPt (openPoint U x hx)) x hbf hbs
  obtain ⟨σ, hσ⟩ : ∃ σ : (chartPair c₁ c₂).presheaf.stalk (chartPairPt c₁ c₂ x hx h) ⟶
      (Spec (U.toScheme.residueField (openPoint U x hx))).presheaf.stalk
        (specResidueFieldPt (openPoint U x hx)),
      σ = (chartPairLift c₁ c₂ x hx h).stalkMap (specResidueFieldPt (openPoint U x hx)) :=
    ⟨_, rfl⟩
  have hcomp1 : (chartPairLift c₁ c₂ x hx h ≫ chartPairFst c₁ c₂).stalkMap
        (specResidueFieldPt (openPoint U x hx))
      = (chartPairFst c₁ c₂).stalkMap (chartPairPt c₁ c₂ x hx h) ≫ σ := by
    rw [hσ]
    exact Scheme.Hom.stalkMap_comp _ _ _
  have hcomp2 : (chartPairLift c₁ c₂ x hx h ≫ chartPairSnd c₁ c₂).stalkMap
        (specResidueFieldPt (openPoint U x hx))
      = (chartPairSnd c₁ c₂).stalkMap (chartPairPt c₁ c₂ x hx h) ≫ σ := by
    rw [hσ]
    exact Scheme.Hom.stalkMap_comp _ _ _
  have hkey : chartPairFstStalkHom c₁ c₂ x hx h ≫ σ
      = chartPairSndStalkHom c₁ c₂ x hx h ≫ σ := by
    rw [chartPairFstStalkHom_eq, chartPairSndStalkHom_eq, Category.assoc, Category.assoc,
      ← hcomp1, ← hcomp2]
    exact hstalkeq
  intro a
  have hc := congrArg CommRingCat.Hom.hom hkey
  have h0 : σ.hom ((chartPairFstStalkHom c₁ c₂ x hx h).hom a)
      = σ.hom ((chartPairSndStalkHom c₁ c₂ x hx h).hom a) := DFunLike.congr_fun hc a
  refine mem_maximalIdeal_of_map_eq_zero σ.hom ?_
  rw [map_sub, ← h0, sub_self]

theorem stalkIdeal_comap_chartPairPt_eq
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (_hm : 1 ≤ m)
    (hinv : IsMaxContactInvariant k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : EtaleChart p U n) (j : Fin n)
    (hcoord : ∀ i : Fin n, i ≠ j → c₁.coord i = c₂.coord i)
    (x : X) (hx : x ∈ U)
    (hmem₁ : c₁.coord j ∈ (maxContactIdeal k p I m).ideal ⟨U, hU⟩)
    (hmem₂ : c₂.coord j ∈ (maxContactIdeal k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.coord j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.coord j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    [IsLocallyNoetherian (chartPair c₁ c₂)]
    (h : ChartsAgreeAt c₁ c₂ x hx) :
    stalkIdeal (I.comap (chartPairFst c₁ c₂)) (chartPairPt c₁ c₂ x hx h) =
      stalkIdeal (I.comap (chartPairSnd c₁ c₂)) (chartPairPt c₁ c₂ x hx h) := by
  classical
  obtain ⟨F1, F3, hcong21⟩ := chartPair_stalkHom_compat k p c₁ c₂ x hx h
  have hcong12 : ∀ a : ↥(X.presheaf.stalk x),
      (chartPairFstStalkHom c₁ c₂ x hx h).hom a - (chartPairSndStalkHom c₁ c₂ x hx h).hom a
        ∈ IsLocalRing.maximalIdeal
            ↥((chartPair c₁ c₂).presheaf.stalk (chartPairPt c₁ c₂ x hx h)) := by
    intro a
    have hneg := Submodule.neg_mem _ (hcong21 a)
    rwa [neg_sub] at hneg
  have hfb : (chartPairFst c₁ c₂).base (chartPairPt c₁ c₂ x hx h) = x :=
    chartPairFst_chartPairPt c₁ c₂ x hx h
  have hsb : (chartPairSnd c₁ c₂).base (chartPairPt c₁ c₂ x hx h) = x :=
    chartPairSnd_chartPairPt c₁ c₂ x hx h
  let instRk : Algebra k ↥(X.presheaf.stalk x) := stalkAlgebra k p x
  have instBnoeth : IsNoetherianRing
      ↥((chartPair c₁ c₂).presheaf.stalk (chartPairPt c₁ c₂ x hx h)) := inferInstance
  let instQB : Algebra ℚ ↥((chartPair c₁ c₂).presheaf.stalk (chartPairPt c₁ c₂ x hx h)) :=
    RingHom.toAlgebra
      ((stalkAlgebraMap k (chartPairFst c₁ c₂ ≫ p) (chartPairPt c₁ c₂ x hx h)).comp
        (algebraMap ℚ k))
  have hinv' : maxContactIdeal k p I m * derivIdealSheaf k p I ≤ I := hinv
  have hMJ : stalkIdeal (maxContactIdeal k p I m) x * derivIdeal k (stalkIdeal I x)
      ≤ stalkIdeal I x := by
    have h0 := stalkIdeal_mono hinv' x
    rw [stalkIdeal_mul, stalkIdeal_derivIdealSheaf k p I x] at h0
    exact h0
  have hM₁ : (X.presheaf.germ U x hx).hom (c₁.coord j)
      ∈ stalkIdeal (maxContactIdeal k p I m) x :=
    germ_mem_stalkIdeal (maxContactIdeal k p I m) x ⟨U, hU⟩ hx hmem₁
  have hM₂ : (X.presheaf.germ U x hx).hom (c₂.coord j)
      ∈ stalkIdeal (maxContactIdeal k p I m) x :=
    germ_mem_stalkIdeal (maxContactIdeal k p I m) x ⟨U, hU⟩ hx hmem₂
  have hF2 : ∀ i : Fin n, i ≠ j →
      (X.presheaf.germ U x hx).hom (c₁.coord i) = (X.presheaf.germ U x hx).hom (c₂.coord i) :=
    fun i hi => congrArg _ (hcoord i hi)
  have h12 : Ideal.map (chartPairFstStalkHom c₁ c₂ x hx h).hom (stalkIdeal I x)
      ≤ Ideal.map (chartPairSndStalkHom c₁ c₂ x hx h).hom (stalkIdeal I x) := by
    have hne : ∀ i : Fin n, i ≠ j →
        (chartPairSndStalkHom c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.coord i))
          = (chartPairFstStalkHom c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₁.coord i)) := by
      intro i hi
      rw [hF2 i hi, ← F1 i, hF2 i hi]
    have hj' : (chartPairSndStalkHom c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₁.coord j))
        + (chartPairSndStalkHom c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.coord j)
              - (X.presheaf.germ U x hx).hom (c₁.coord j))
        = (chartPairFstStalkHom c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₁.coord j)) := by
      rw [map_sub, F1 j]
      ring
    have hβ : (chartPairSndStalkHom c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₂.coord j)
          - (X.presheaf.germ U x hx).hom (c₁.coord j))
        ∈ IsLocalRing.maximalIdeal
            ↥((chartPair c₁ c₂).presheaf.stalk (chartPairPt c₁ c₂ x hx h)) :=
      eqToHom_comp_stalkMap_mem_maximalIdeal (chartPairSnd c₁ c₂) (chartPairPt c₁ c₂ x hx h) x
        hsb (Submodule.sub_mem _ hg₂ hg₁)
    exact (chart_taylor_compare k p hU c₁ j x hx (fun _ => rfl)
      (chartPairSndStalkHom c₁ c₂ x hx h).hom (chartPairFstStalkHom c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₂.coord j) - (X.presheaf.germ U x hx).hom (c₁.coord j))
      hcong21 hβ (fun a => (F3 a).symm) hne hj').1
      (stalkIdeal (maxContactIdeal k p I m) x) (stalkIdeal I x)
      (Submodule.sub_mem _ hM₂ hM₁) hMJ
  have h21 : Ideal.map (chartPairSndStalkHom c₁ c₂ x hx h).hom (stalkIdeal I x)
      ≤ Ideal.map (chartPairFstStalkHom c₁ c₂ x hx h).hom (stalkIdeal I x) := by
    have hne : ∀ i : Fin n, i ≠ j →
        (chartPairFstStalkHom c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₂.coord i))
          = (chartPairSndStalkHom c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₂.coord i)) := by
      intro i hi
      rw [← hF2 i hi, F1 i, hF2 i hi]
    have hj' : (chartPairFstStalkHom c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₂.coord j))
        + (chartPairFstStalkHom c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₁.coord j)
              - (X.presheaf.germ U x hx).hom (c₂.coord j))
        = (chartPairSndStalkHom c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.coord j)) := by
      rw [map_sub, ← F1 j]
      ring
    have hβ : (chartPairFstStalkHom c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₁.coord j)
          - (X.presheaf.germ U x hx).hom (c₂.coord j))
        ∈ IsLocalRing.maximalIdeal
            ↥((chartPair c₁ c₂).presheaf.stalk (chartPairPt c₁ c₂ x hx h)) :=
      eqToHom_comp_stalkMap_mem_maximalIdeal (chartPairFst c₁ c₂) (chartPairPt c₁ c₂ x hx h) x
        hfb (Submodule.sub_mem _ hg₁ hg₂)
    exact (chart_taylor_compare k p hU c₂ j x hx (fun _ => rfl)
      (chartPairFstStalkHom c₁ c₂ x hx h).hom (chartPairSndStalkHom c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.coord j) - (X.presheaf.germ U x hx).hom (c₂.coord j))
      hcong12 hβ F3 hne hj').1
      (stalkIdeal (maxContactIdeal k p I m) x) (stalkIdeal I x)
      (Submodule.sub_mem _ hM₁ hM₂) hMJ
  have key : Ideal.map (chartPairFstStalkHom c₁ c₂ x hx h).hom (stalkIdeal I x)
      = Ideal.map (chartPairSndStalkHom c₁ c₂ x hx h).hom (stalkIdeal I x) :=
    le_antisymm h12 h21
  rw [stalkIdeal_comap, stalkIdeal_comap,
    map_stalkMap_stalkIdeal_eq (chartPairFst c₁ c₂) I (chartPairPt c₁ c₂ x hx h) x hfb,
    map_stalkMap_stalkIdeal_eq (chartPairSnd c₁ c₂) I (chartPairPt c₁ c₂ x hx h) x hsb]
  exact key

private theorem spec_map_comp_fromSpecStalk_eq {X Z : Scheme.{u}} (z : ↥Z) {x₁ x₂ : ↥X}
    (hx : x₁ = x₂) (α : X.presheaf.stalk x₁ ⟶ Z.presheaf.stalk z)
    (β : X.presheaf.stalk x₂ ⟶ Z.presheaf.stalk z)
    (hαβ : α = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hx) ≫ β) :
    Spec.map α ≫ X.fromSpecStalk x₁ = Spec.map β ≫ X.fromSpecStalk x₂ := by
  subst hx
  rw [hαβ, eqToHom_refl, Category.id_comp]

private theorem comp_eq_of_stalkMap_eq {X Y Z : Scheme.{u}} (ιm : Z ⟶ Y) (f g : Y ⟶ X) (z : ↥Z)
    (w : ↥Y) (hw : ιm.base z = w) (x : ↥X) (hf : f.base w = x) (hg : g.base w = x)
    (φ₁ φ₂ : X.presheaf.stalk x ⟶ Y.presheaf.stalk w)
    (hφ₁ : φ₁ = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap w)
    (hφ₂ : φ₂ = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm) ≫ g.stalkMap w)
    (ρ : Y.presheaf.stalk w ⟶ Z.presheaf.stalk z)
    (hρ : ρ = eqToHom (congrArg (fun y : ↥Y => Y.presheaf.stalk y) hw.symm) ≫ ιm.stalkMap z)
    (hker : ∀ a : ↥(X.presheaf.stalk x), ρ.hom (φ₁.hom a) = ρ.hom (φ₂.hom a)) :
    Z.fromSpecStalk z ≫ ιm ≫ f = Z.fromSpecStalk z ≫ ιm ≫ g := by
  subst hφ₁
  subst hφ₂
  subst hρ
  subst hw
  subst hf
  have hstalk : f.stalkMap (ιm.base z) ≫ ιm.stalkMap z
      = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm)
          ≫ (g.stalkMap (ιm.base z) ≫ ιm.stalkMap z) := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    have ha := hker a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, eqToHom_refl,
      CommRingCat.hom_id, RingHom.id_apply] at ha ⊢
    exact ha
  have key := spec_map_comp_fromSpecStalk_eq (X := X) z hg.symm
    (f.stalkMap (ιm.base z) ≫ ιm.stalkMap z) (g.stalkMap (ιm.base z) ≫ ιm.stalkMap z) hstalk
  have L : ∀ u : Y ⟶ X, Z.fromSpecStalk z ≫ ιm ≫ u
      = Spec.map (u.stalkMap (ιm.base z) ≫ ιm.stalkMap z)
        ≫ X.fromSpecStalk (u.base (ιm.base z)) := by
    intro u
    rw [← Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk ιm (x := z), Category.assoc,
      ← Scheme.SpecMap_stalkMap_fromSpecStalk u (x := ιm.base z), ← Category.assoc,
      ← Spec.map_comp]
  rw [L f, L g]
  exact key

private theorem subschemeι_appLE_eq_zero {Y : Scheme.{u}} (J : Y.IdealSheafData)
    (V : Y.affineOpens) {s : Γ(Y, V.1)} (hs : s ∈ J.ideal V) :
    (J.subschemeι.appLE V.1 (J.subschemeι ⁻¹ᵁ V.1) le_rfl).hom s = 0 := by
  have hker : J.subschemeι.ker = J := Scheme.IdealSheafData.ker_subschemeι ..
  have h2 : s ∈ (J.subschemeι.ker).ideal V := by rw [hker]; exact hs
  have h3 : (J.subschemeι.app V.1).hom s = 0 :=
    RingHom.mem_ker.mp (J.subschemeι.ideal_ker_le V h2)
  rw [Scheme.Hom.appLE]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, h3, map_zero]

private theorem stalkMap_germ_eq_zero {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.IdealSheafData)
    (z : ↥((M.comap f).subscheme)) (w : ↥Y)
    (hw : (M.comap f).subschemeι.base z = w)
    (x : ↥X) (hf : f.base w = x) (U : X.Opens) (hU : IsAffineOpen U) (hxU : x ∈ U)
    (V : Y.Opens) (hV : IsAffineOpen V) (hwV : w ∈ V) (eV : V ≤ f ⁻¹ᵁ U)
    (s : Γ(X, U)) (hs : s ∈ M.ideal ⟨U, hU⟩) :
    (eqToHom (congrArg (fun y : ↥Y => Y.presheaf.stalk y) hw.symm)
        ≫ (M.comap f).subschemeι.stalkMap z).hom
      ((eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap w).hom
        ((X.presheaf.germ U x hxU).hom s)) = 0 := by
  rw [eqToHom_comp_stalkMap_germ f w x hf U hxU V hwV eV s]
  have hzV : z ∈ (M.comap f).subschemeι ⁻¹ᵁ V := by
    show (M.comap f).subschemeι.base z ∈ V
    rw [hw]
    exact hwV
  rw [eqToHom_comp_stalkMap_germ (M.comap f).subschemeι z w hw V hwV
      ((M.comap f).subschemeι ⁻¹ᵁ V) hzV le_rfl ((f.appLE U V eV).hom s)]
  have h3 : (f.appLE U V eV).hom s ∈ (M.comap f).ideal ⟨V, hV⟩ :=
    Scheme.IdealSheafData.appLE_mem_comap_ideal M f ⟨U, hU⟩ ⟨V, hV⟩ eV hs
  rw [subschemeι_appLE_eq_zero (M.comap f) ⟨V, hV⟩ h3, map_zero]

private theorem chartPairStalkHom_eq_of_coord_mem_ker
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : EtaleChart p U n) (j : Fin n)
    (hcoord : ∀ i : Fin n, i ≠ j → c₁.coord i = c₂.coord i)
    (x : X) (hx : x ∈ U)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.coord j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.coord j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    [IsLocallyNoetherian (chartPair c₁ c₂)]
    (h : ChartsAgreeAt c₁ c₂ x hx)
    (C : CommRingCat.{u})
    (ρ : (chartPair c₁ c₂).presheaf.stalk (chartPairPt c₁ c₂ x hx h) ⟶ C)
    (hv₁ : ρ.hom ((chartPairFstStalkHom c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.coord j))) = 0)
    (hv₂ : ρ.hom ((chartPairFstStalkHom c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₂.coord j))) = 0) :
    ∀ a : ↥(X.presheaf.stalk x),
      ρ.hom ((chartPairFstStalkHom c₁ c₂ x hx h).hom a)
        = ρ.hom ((chartPairSndStalkHom c₁ c₂ x hx h).hom a) := by
  classical
  obtain ⟨F1, F3, hcong21⟩ := chartPair_stalkHom_compat k p c₁ c₂ x hx h
  have hcong12 : ∀ a : ↥(X.presheaf.stalk x),
      (chartPairFstStalkHom c₁ c₂ x hx h).hom a - (chartPairSndStalkHom c₁ c₂ x hx h).hom a
        ∈ IsLocalRing.maximalIdeal
            ↥((chartPair c₁ c₂).presheaf.stalk (chartPairPt c₁ c₂ x hx h)) := by
    intro a
    have hneg := Submodule.neg_mem _ (hcong21 a)
    rwa [neg_sub] at hneg
  have hfb : (chartPairFst c₁ c₂).base (chartPairPt c₁ c₂ x hx h) = x :=
    chartPairFst_chartPairPt c₁ c₂ x hx h
  have hF2 : ∀ i : Fin n, i ≠ j →
      (X.presheaf.germ U x hx).hom (c₁.coord i) = (X.presheaf.germ U x hx).hom (c₂.coord i) :=
    fun i hi => congrArg _ (hcoord i hi)
  let instRk : Algebra k ↥(X.presheaf.stalk x) := stalkAlgebra k p x
  have instBnoeth : IsNoetherianRing
      ↥((chartPair c₁ c₂).presheaf.stalk (chartPairPt c₁ c₂ x hx h)) := inferInstance
  let instQB : Algebra ℚ ↥((chartPair c₁ c₂).presheaf.stalk (chartPairPt c₁ c₂ x hx h)) :=
    RingHom.toAlgebra
      ((stalkAlgebraMap k (chartPairFst c₁ c₂ ≫ p) (chartPairPt c₁ c₂ x hx h)).comp
        (algebraMap ℚ k))
  have hne : ∀ i : Fin n, i ≠ j →
      (chartPairFstStalkHom c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₂.coord i))
        = (chartPairSndStalkHom c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.coord i)) := by
    intro i hi
    rw [← hF2 i hi, F1 i, hF2 i hi]
  have hj' : (chartPairFstStalkHom c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₂.coord j))
      + (chartPairFstStalkHom c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₁.coord j)
            - (X.presheaf.germ U x hx).hom (c₂.coord j))
      = (chartPairSndStalkHom c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₂.coord j)) := by
    rw [map_sub, ← F1 j]
    ring
  have hβ : (chartPairFstStalkHom c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.coord j)
        - (X.presheaf.germ U x hx).hom (c₂.coord j))
      ∈ IsLocalRing.maximalIdeal
          ↥((chartPair c₁ c₂).presheaf.stalk (chartPairPt c₁ c₂ x hx h)) :=
    eqToHom_comp_stalkMap_mem_maximalIdeal (chartPairFst c₁ c₂) (chartPairPt c₁ c₂ x hx h) x
      hfb (Submodule.sub_mem _ hg₁ hg₂)
  have hbI : (chartPairFstStalkHom c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.coord j)
        - (X.presheaf.germ U x hx).hom (c₂.coord j)) ∈ RingHom.ker ρ.hom := by
    rw [RingHom.mem_ker, map_sub, map_sub, hv₁, hv₂, sub_zero]
  have hsub := (chart_taylor_compare k p hU c₂ j x hx (fun _ => rfl)
    (chartPairFstStalkHom c₁ c₂ x hx h).hom (chartPairSndStalkHom c₁ c₂ x hx h).hom
    ((X.presheaf.germ U x hx).hom (c₁.coord j) - (X.presheaf.germ U x hx).hom (c₂.coord j))
    hcong12 hβ F3 hne hj').2 (RingHom.ker ρ.hom) hbI
  intro a
  have ha := hsub a
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at ha
  exact ha

theorem fromSpecStalk_comp_subschemeι_chartPair_eq
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (_hm : 1 ≤ m)
    (_hinv : IsMaxContactInvariant k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : EtaleChart p U n) (j : Fin n)
    (hcoord : ∀ i : Fin n, i ≠ j → c₁.coord i = c₂.coord i)
    (x : X) (hx : x ∈ U)
    (hmem₁ : c₁.coord j ∈ (maxContactIdeal k p I m).ideal ⟨U, hU⟩)
    (hmem₂ : c₂.coord j ∈ (maxContactIdeal k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.coord j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.coord j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (_hsupp : x ∈ (maxContactIdeal k p I m).support)
    [IsLocallyNoetherian (chartPair c₁ c₂)]
    [IsLocallyNoetherian ((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subscheme]
    (h : ChartsAgreeAt c₁ c₂ x hx)
    (z : ↥(((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subscheme))
    (hz : ((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subschemeι.base z =
      chartPairPt c₁ c₂ x hx h) :
    (((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subscheme).fromSpecStalk z ≫
        ((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subschemeι ≫
          chartPairFst c₁ c₂ =
      (((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subscheme).fromSpecStalk z ≫
        ((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subschemeι ≫
          chartPairSnd c₁ c₂ := by
  classical
  obtain ⟨V₀, hwV₀, hV₀⟩ :=
    AlgebraicGeometry.Scheme.exists_isAffineOpen_mem (chartPairPt c₁ c₂ x hx h)
  have hwpre : chartPairPt c₁ c₂ x hx h ∈ (chartPairFst c₁ c₂) ⁻¹ᵁ U := by
    show (chartPairFst c₁ c₂).base (chartPairPt c₁ c₂ x hx h) ∈ U
    rw [chartPairFst_chartPairPt c₁ c₂ x hx h]
    exact hx
  obtain ⟨t, htle, hwt⟩ := hV₀.exists_basicOpen_le
    (V := (V₀ ⊓ ((chartPairFst c₁ c₂) ⁻¹ᵁ U) : (chartPair c₁ c₂).Opens))
    ⟨chartPairPt c₁ c₂ x hx h, ⟨hwV₀, hwpre⟩⟩ hwV₀
  have hVaff : IsAffineOpen ((chartPair c₁ c₂).basicOpen t) := hV₀.basicOpen t
  have hVle : ((chartPair c₁ c₂).basicOpen t) ≤ (chartPairFst c₁ c₂) ⁻¹ᵁ U :=
    fun y hy => (htle hy).2
  refine comp_eq_of_stalkMap_eq
    ((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subschemeι
    (chartPairFst c₁ c₂) (chartPairSnd c₁ c₂) z (chartPairPt c₁ c₂ x hx h) hz x
    (chartPairFst_chartPairPt c₁ c₂ x hx h) (chartPairSnd_chartPairPt c₁ c₂ x hx h)
    (chartPairFstStalkHom c₁ c₂ x hx h) (chartPairSndStalkHom c₁ c₂ x hx h)
    (chartPairFstStalkHom_eq c₁ c₂ x hx h) (chartPairSndStalkHom_eq c₁ c₂ x hx h) _ rfl ?_
  refine chartPairStalkHom_eq_of_coord_mem_ker k p hU c₁ c₂ j hcoord x hx hg₁ hg₂ h _ _ ?_ ?_
  · exact stalkMap_germ_eq_zero (chartPairFst c₁ c₂) (maxContactIdeal k p I m) z
      (chartPairPt c₁ c₂ x hx h) hz x (chartPairFst_chartPairPt c₁ c₂ x hx h) U hU hx
      ((chartPair c₁ c₂).basicOpen t) hVaff hwt hVle (c₁.coord j) hmem₁
  · exact stalkMap_germ_eq_zero (chartPairFst c₁ c₂) (maxContactIdeal k p I m) z
      (chartPairPt c₁ c₂ x hx h) hz x (chartPairFst_chartPairPt c₁ c₂ x hx h) U hU hx
      ((chartPair c₁ c₂).basicOpen t) hVaff hwt hVle (c₂.coord j) hmem₂

private theorem exists_preimage_eq {Y Z : Scheme.{u}} (f : Z ⟶ Y) [IsClosedImmersion f]
    (W : Z.Opens) : ∃ V : Y.Opens, f ⁻¹ᵁ V = W := by
  have hind := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f).toIsEmbedding.toIsInducing
  obtain ⟨t, ht, hteq⟩ := hind.isOpen_iff.mp W.2
  exact ⟨⟨t, ht⟩, TopologicalSpace.Opens.ext hteq⟩

private theorem ι_comp_eq_of_le {Z Y : Scheme.{u}} {W₀ W' : Z.Opens} (hle : W₀ ≤ W')
    {f g : Z ⟶ Y} (hfg : W'.ι ≫ f = W'.ι ≫ g) : W₀.ι ≫ f = W₀.ι ≫ g := by
  rw [← Scheme.homOfLE_ι _ hle, Category.assoc, hfg, Category.assoc]

theorem exists_opens_chartPair_maxContact_unique
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m)
    (hinv : IsMaxContactInvariant k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : EtaleChart p U n) (j : Fin n)
    (hcoord : ∀ i : Fin n, i ≠ j → c₁.coord i = c₂.coord i)
    (x : X) (hx : x ∈ U)
    (hmem₁ : c₁.coord j ∈ (maxContactIdeal k p I m).ideal ⟨U, hU⟩)
    (hmem₂ : c₂.coord j ∈ (maxContactIdeal k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.coord j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.coord j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hsupp : x ∈ (maxContactIdeal k p I m).support)
    [IsLocallyNoetherian (chartPair c₁ c₂)]
    [IsLocallyNoetherian ((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subscheme] :
    ∃ h : ChartsAgreeAt c₁ c₂ x hx,
      ∃ W : (chartPair c₁ c₂).Opens, chartPairPt c₁ c₂ x hx h ∈ W ∧
        (∀ y : ↥(chartPair c₁ c₂), y ∈ W →
            stalkIdeal (I.comap (chartPairFst c₁ c₂)) y =
              stalkIdeal (I.comap (chartPairSnd c₁ c₂)) y) ∧
        restrictIdeal (I.comap (chartPairFst c₁ c₂)) W =
          restrictIdeal (I.comap (chartPairSnd c₁ c₂)) W ∧
        ((((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subschemeι ⁻¹ᵁ W).ι ≫
              ((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subschemeι ≫
                chartPairFst c₁ c₂ =
            (((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subschemeι ⁻¹ᵁ W).ι ≫
              ((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subschemeι ≫
                chartPairSnd c₁ c₂) ∧
        ((c₁.coordIdeal {j}).comap (pullback.fst c₁.map c₂.map) =
          (c₂.coordIdeal {j}).comap (pullback.snd c₁.map c₂.map)) ∧
        ∀ S : Finset (Fin n), j ∉ S → c₁.coordIdeal S = c₂.coordIdeal S := by
  classical
  have hagree : ChartsAgreeAt c₁ c₂ x hx :=
    chartsAgreeAt_of_coord_eq_of_germ_mem c₁ c₂ j x hx hcoord hg₁ hg₂
  have hst : stalkIdeal (I.comap (chartPairFst c₁ c₂)) (chartPairPt c₁ c₂ x hx hagree) =
      stalkIdeal (I.comap (chartPairSnd c₁ c₂)) (chartPairPt c₁ c₂ x hx hagree) :=
    stalkIdeal_comap_chartPairPt_eq k p I hm hinv hU c₁ c₂ j hcoord x hx hmem₁ hmem₂ hg₁ hg₂
      hagree
  obtain ⟨W₁, hW₁mem, hW₁⟩ :=
    exists_opens_stalkIdeal_eq (I.comap (chartPairFst c₁ c₂)) (I.comap (chartPairSnd c₁ c₂))
      (chartPairPt c₁ c₂ x hx hagree) hst
  have hsupp' : chartPairPt c₁ c₂ x hx hagree ∈
      ((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).support := by
    have hz : (chartPairFst c₁ c₂).base (chartPairPt c₁ c₂ x hx hagree) ∈
        (maxContactIdeal k p I m).support := by
      rw [chartPairFst_chartPairPt c₁ c₂ x hx hagree]
      exact hsupp
    rw [Scheme.IdealSheafData.support_comap]
    exact hz
  have hrange : chartPairPt c₁ c₂ x hx hagree ∈
      Set.range (((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subschemeι.base) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hsupp'
  obtain ⟨z, hz⟩ := hrange
  have hmor := fromSpecStalk_comp_subschemeι_chartPair_eq k p I hm hinv hU c₁ c₂ j hcoord x hx
    hmem₁ hmem₂ hg₁ hg₂ hsupp hagree z hz
  obtain ⟨W', hzW', hW'⟩ :=
    AlgebraicGeometry.spread_out_unique_of_isGermInjective'
      (((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subschemeι ≫ chartPairFst c₁ c₂)
      (((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subschemeι ≫ chartPairSnd c₁ c₂)
      hmor
  obtain ⟨V, hV⟩ :=
    exists_preimage_eq ((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subschemeι W'
  have hptV : chartPairPt c₁ c₂ x hx hagree ∈ V := by
    have h1 : z ∈ ((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subschemeι ⁻¹ᵁ V := by
      rw [hV]
      exact hzW'
    have h2 : ((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subschemeι.base z ∈ V := h1
    rw [hz] at h2
    exact h2
  have hstalk : ∀ y : ↥(chartPair c₁ c₂), y ∈ W₁ ⊓ V →
      stalkIdeal (I.comap (chartPairFst c₁ c₂)) y =
        stalkIdeal (I.comap (chartPairSnd c₁ c₂)) y := fun y hy => hW₁ y hy.1
  have hle : (((maxContactIdeal k p I m).comap (chartPairFst c₁ c₂)).subschemeι ⁻¹ᵁ (W₁ ⊓ V))
      ≤ W' := by
    rw [← hV]
    intro w hw
    exact hw.2
  exact ⟨hagree, W₁ ⊓ V, ⟨hW₁mem, hptV⟩, hstalk,
    restrictIdeal_eq_of_stalkIdeal_eq _ _ (W₁ ⊓ V) hstalk,
    ι_comp_eq_of_le hle hW',
    chartPair_coordIdeal_comap_eq c₁ c₂ {j},
    fun S hS => coordIdeal_eq_of_coord_eq hU c₁ c₂ S (by
      intro i hi
      refine hcoord i ?_
      rintro rfl
      exact hS hi)⟩

end Hironaka
