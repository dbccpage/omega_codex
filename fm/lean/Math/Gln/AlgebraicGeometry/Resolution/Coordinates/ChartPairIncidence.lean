import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

abbrev affineCoord (k : Type u) [Field k] (m : ℕ) (j : Fin m) :=
  AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))

section Coord

variable {X : Scheme.{u}} {k : Type u} [Field k] {q : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

@[reducible] def EtaleChart.coordFun (c : EtaleChart q U m) (j : Fin m) :
    U.toScheme.presheaf.obj (op ⊤) :=
  c.map.appTop.hom (affineCoord k m j)

end Coord

def openPoint {P : Scheme.{u}} (V : P.Opens) (p : ↥P) (hp : p ∈ V) : ↥(V.toScheme) :=
  ⟨p, hp⟩

def specResidueFieldPt {X : Scheme.{u}} (x : ↥X) : ↥(Spec (X.residueField x)) :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (X.residueField x))

section Pair

variable {P : Scheme.{u}} {k : Type u} [Field k] {q : P ⟶ Spec (CommRingCat.of k)}
  {V : P.Opens} {n : ℕ}

abbrev chartPair (c₁ c₂ : EtaleChart q V n) : Scheme.{u} := pullback c₁.map c₂.map

abbrev chartPairFst (c₁ c₂ : EtaleChart q V n) : chartPair c₁ c₂ ⟶ P :=
  pullback.fst c₁.map c₂.map ≫ V.ι

abbrev chartPairSnd (c₁ c₂ : EtaleChart q V n) : chartPair c₁ c₂ ⟶ P :=
  pullback.snd c₁.map c₂.map ≫ V.ι

theorem etale_pullback_fst_chart (c₁ c₂ : EtaleChart q V n) :
    AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) := by
  have : AlgebraicGeometry.Etale c₂.map := c₂.isEtale
  infer_instance

instance instEtalePullbackFstChart (c₁ c₂ : EtaleChart q V n) :
    AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) :=
  etale_pullback_fst_chart c₁ c₂

theorem etale_pullback_snd_chart (c₁ c₂ : EtaleChart q V n) :
    AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) := by
  have h1 : AlgebraicGeometry.Etale c₁.map := c₁.isEtale
  have h2 : AlgebraicGeometry.Etale c₂.map := c₂.isEtale
  exact inferInstance

instance instEtalePullbackSndChart (c₁ c₂ : EtaleChart q V n) :
    AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) :=
  etale_pullback_snd_chart c₁ c₂

private theorem etale_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : AlgebraicGeometry.Etale f) (hg : AlgebraicGeometry.Etale g) :
    AlgebraicGeometry.Etale (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

theorem etale_chartPairFst (c₁ c₂ : EtaleChart q V n) :
    AlgebraicGeometry.Etale (chartPairFst c₁ c₂) := by
  have h₁ : AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) :=
    etale_pullback_fst_chart c₁ c₂
  have h₂ : AlgebraicGeometry.Etale V.ι := inferInstance
  show AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map ≫ V.ι)
  exact etale_comp _ _ h₁ h₂

instance instEtaleChartPairFst (c₁ c₂ : EtaleChart q V n) :
    AlgebraicGeometry.Etale (chartPairFst c₁ c₂) :=
  etale_chartPairFst c₁ c₂

theorem etale_chartPairSnd (c₁ c₂ : EtaleChart q V n) :
    AlgebraicGeometry.Etale (chartPairSnd c₁ c₂) := by
  have h₁ : AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) :=
    etale_pullback_snd_chart c₁ c₂
  have h₂ : AlgebraicGeometry.Etale V.ι := inferInstance
  show AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map ≫ V.ι)
  exact etale_comp _ _ h₁ h₂

instance instEtaleChartPairSnd (c₁ c₂ : EtaleChart q V n) :
    AlgebraicGeometry.Etale (chartPairSnd c₁ c₂) :=
  etale_chartPairSnd c₁ c₂

theorem chartPair_condition (c₁ c₂ : EtaleChart q V n) :
    pullback.fst c₁.map c₂.map ≫ c₁.map = pullback.snd c₁.map c₂.map ≫ c₂.map :=
  pullback.condition

private theorem comp_appTop_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : C.presheaf.obj (op ⊤)) :
    (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := rfl

theorem chartPair_coordFun_eq (c₁ c₂ : EtaleChart q V n) (j : Fin n) :
    (pullback.fst c₁.map c₂.map).appTop.hom (c₁.coordFun j) =
      (pullback.snd c₁.map c₂.map).appTop.hom (c₂.coordFun j) := by
  have h : (pullback.fst c₁.map c₂.map ≫ c₁.map).appTop.hom (affineCoord k n j)
      = (pullback.snd c₁.map c₂.map ≫ c₂.map).appTop.hom (affineCoord k n j) := by
    rw [pullback.condition]
  rw [comp_appTop_apply, comp_appTop_apply] at h
  exact h

theorem chartPair_comp_struct (c₁ c₂ : EtaleChart q V n) :
    chartPairFst c₁ c₂ ≫ q = chartPairSnd c₁ c₂ ≫ q := by
  have h : (pullback.fst c₁.map c₂.map ≫ c₁.map) ≫ affineSpaceStruct k n
      = (pullback.snd c₁.map c₂.map ≫ c₂.map) ≫ affineSpaceStruct k n := by
    rw [pullback.condition]
  rw [Category.assoc, Category.assoc] at h
  rw [c₁.comp_struct, c₂.comp_struct] at h
  simpa only [Category.assoc] using h

theorem chartPair_coordIdeal_comap_eq (c₁ c₂ : EtaleChart q V n) (S : Finset (Fin n)) :
    (c₁.coordIdeal S).comap (pullback.fst c₁.map c₂.map) =
      (c₂.coordIdeal S).comap (pullback.snd c₁.map c₂.map) := by
  rw [c₁.coordIdeal_eq S, c₂.coordIdeal_eq S, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, pullback.condition]

abbrev ChartsAgreeAt (c₁ c₂ : EtaleChart q V n) (p : ↥P) (hp : p ∈ V) : Prop :=
  V.toScheme.fromSpecResidueField (openPoint V p hp) ≫ c₁.map =
    V.toScheme.fromSpecResidueField (openPoint V p hp) ≫ c₂.map

def chartPairLift (c₁ c₂ : EtaleChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAt c₁ c₂ p hp) :
    Spec (V.toScheme.residueField (openPoint V p hp)) ⟶ chartPair c₁ c₂ :=
  pullback.lift (V.toScheme.fromSpecResidueField (openPoint V p hp))
    (V.toScheme.fromSpecResidueField (openPoint V p hp)) h

@[simp] theorem chartPairLift_fst (c₁ c₂ : EtaleChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAt c₁ c₂ p hp) :
    chartPairLift c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map =
      V.toScheme.fromSpecResidueField (openPoint V p hp) :=
  pullback.lift_fst _ _ _

@[simp] theorem chartPairLift_snd (c₁ c₂ : EtaleChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAt c₁ c₂ p hp) :
    chartPairLift c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map =
      V.toScheme.fromSpecResidueField (openPoint V p hp) :=
  pullback.lift_snd _ _ _

@[simp] theorem chartPairLift_fst_assoc {W : Scheme.{u}} (c₁ c₂ : EtaleChart q V n) (p : ↥P)
    (hp : p ∈ V) (h : ChartsAgreeAt c₁ c₂ p hp) (g : V.toScheme ⟶ W) :
    chartPairLift c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map ≫ g =
      V.toScheme.fromSpecResidueField (openPoint V p hp) ≫ g := by
  rw [← Category.assoc, chartPairLift_fst]

@[simp] theorem chartPairLift_snd_assoc {W : Scheme.{u}} (c₁ c₂ : EtaleChart q V n) (p : ↥P)
    (hp : p ∈ V) (h : ChartsAgreeAt c₁ c₂ p hp) (g : V.toScheme ⟶ W) :
    chartPairLift c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map ≫ g =
      V.toScheme.fromSpecResidueField (openPoint V p hp) ≫ g := by
  rw [← Category.assoc, chartPairLift_snd]

def chartPairPt (c₁ c₂ : EtaleChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAt c₁ c₂ p hp) : ↥(chartPair c₁ c₂) :=
  (chartPairLift c₁ c₂ p hp h).base (specResidueFieldPt (openPoint V p hp))

theorem chartPairFst_chartPairPt (c₁ c₂ : EtaleChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAt c₁ c₂ p hp) :
    (chartPairFst c₁ c₂).base (chartPairPt c₁ c₂ p hp h) = p := by
  have hfs : (V.toScheme.fromSpecResidueField (openPoint V p hp)).base
      (specResidueFieldPt (openPoint V p hp)) = openPoint V p hp := by
    simp
  have e : (chartPairLift c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map).base
      (specResidueFieldPt (openPoint V p hp)) = openPoint V p hp := by
    rw [chartPairLift_fst]
    exact hfs
  have key : (pullback.fst c₁.map c₂.map).base (chartPairPt c₁ c₂ p hp h)
      = openPoint V p hp := e
  have key2 : V.ι.base ((pullback.fst c₁.map c₂.map).base (chartPairPt c₁ c₂ p hp h))
      = V.ι.base (openPoint V p hp) := by rw [key]
  exact key2

private theorem comp_base_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : ↥A) : (f ≫ g).base x = g.base (f.base x) := rfl

theorem chartPairSnd_chartPairPt (c₁ c₂ : EtaleChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAt c₁ c₂ p hp) :
    (chartPairSnd c₁ c₂).base (chartPairPt c₁ c₂ p hp h) = p := by
  have key := chartPairLift_snd_assoc c₁ c₂ p hp h V.ι
  have e1 : (V.toScheme.fromSpecResidueField (openPoint V p hp)).base
      (specResidueFieldPt (openPoint V p hp)) = openPoint V p hp := by
    simp
  have e2 : V.ι.base (openPoint V p hp) = p := rfl
  have hA := comp_base_apply (chartPairLift c₁ c₂ p hp h)
      (pullback.snd c₁.map c₂.map ≫ V.ι) (specResidueFieldPt (openPoint V p hp))
  have hB := comp_base_apply
      (V.toScheme.fromSpecResidueField (openPoint V p hp)) V.ι
      (specResidueFieldPt (openPoint V p hp))
  have h3 : (chartPairLift c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map ≫ V.ι).base
        (specResidueFieldPt (openPoint V p hp))
      = (V.toScheme.fromSpecResidueField (openPoint V p hp) ≫ V.ι).base
        (specResidueFieldPt (openPoint V p hp)) := by
    rw [key]
  exact hA.symm.trans (h3.trans (hB.trans ((congrArg (fun z => V.ι.base z) e1).trans e2)))

theorem exists_spec_field_chartPair (c₁ c₂ : EtaleChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAt c₁ c₂ p hp) :
    ∃ (K : CommRingCat.{u}), IsField K ∧
      ∃ (f : Spec K ⟶ chartPair c₁ c₂) (y : ↥(Spec K)),
        f.base y = chartPairPt c₁ c₂ p hp h ∧
          f ≫ chartPairFst c₁ c₂ = f ≫ chartPairSnd c₁ c₂ := by
  refine ⟨V.toScheme.residueField (openPoint V p hp), Field.toIsField _,
    chartPairLift c₁ c₂ p hp h, specResidueFieldPt (openPoint V p hp), rfl, ?_⟩
  show chartPairLift c₁ c₂ p hp h ≫ (pullback.fst c₁.map c₂.map ≫ V.ι) =
      chartPairLift c₁ c₂ p hp h ≫ (pullback.snd c₁.map c₂.map ≫ V.ι)
  rw [chartPairLift_fst_assoc, chartPairLift_snd_assoc]

private theorem affineSpace_hom_ext {K : Type u} [Field K] {m : ℕ} {Z : Scheme.{u}}
    (f g : Z ⟶ affineSpaceOver K m)
    (h₁ : f ≫ affineSpaceStruct K m = g ≫ affineSpaceStruct K m)
    (h₂ : ∀ i : ULift.{u} (Fin m),
      f.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of K)) i) =
        g.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of K)) i)) :
    f = g := by
  apply AffineSpace.hom_ext
  · exact h₁
  · exact h₂

private theorem not_isUnit_of_mem_maximalIdeal {R : Type u} [CommRing R] [IsLocalRing R] {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) : ¬ IsUnit a :=
  (IsLocalRing.mem_maximalIdeal a).mp ha

private theorem specResidueField_eq_zero_of_not_isUnit {X : Scheme.{u}} (x : ↥X)
    (t : Γ(Spec (X.residueField x), ⊤)) (ht : ¬ IsUnit t) : t = 0 := by
  have h2 : (Scheme.ΓSpecIso (X.residueField x)).inv.hom
      ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t) = t := by
    have e1 := congrArg CommRingCat.Hom.hom
      (Iso.hom_inv_id (Scheme.ΓSpecIso (X.residueField x)))
    rw [CommRingCat.hom_comp, CommRingCat.hom_id] at e1
    exact DFunLike.congr_fun e1 t
  by_contra hne
  have hne0 : (Scheme.ΓSpecIso (X.residueField x)).hom.hom t ≠ 0 := by
    intro h0
    apply hne
    rw [← h2, h0]
    exact map_zero _
  have hu : IsUnit ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t) :=
    isUnit_iff_ne_zero.mpr hne0
  have hu2 : IsUnit ((Scheme.ΓSpecIso (X.residueField x)).inv.hom
      ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t)) :=
    hu.map (Scheme.ΓSpecIso (X.residueField x)).inv.hom
  rw [h2] at hu2
  exact ht hu2

private theorem fromSpecResidueField_appTop_eq_zero {X : Scheme.{u}} (x : ↥X)
    (hx : x ∈ (⊤ : X.Opens)) (s : Γ(X, ⊤))
    (hs : (X.presheaf.germ ⊤ x hx).hom s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    (X.fromSpecResidueField x).appTop.hom s = 0 := by
  have hxb : x ∉ X.basicOpen s := fun hmem =>
    not_isUnit_of_mem_maximalIdeal hs ((X.mem_basicOpen_top s x).1 hmem)
  have hy : (X.fromSpecResidueField x).base (specResidueFieldPt x) = x := by simp
  have hynot : specResidueFieldPt x ∉ (Spec (X.residueField x)).basicOpen
      ((X.fromSpecResidueField x).appTop.hom s) := by
    intro hmem
    have h1 : specResidueFieldPt x ∈ (X.fromSpecResidueField x) ⁻¹ᵁ (X.basicOpen s) := by
      rw [Scheme.preimage_basicOpen]
      exact hmem
    have h2 : (X.fromSpecResidueField x).base (specResidueFieldPt x) ∈ X.basicOpen s := h1
    rw [hy] at h2
    exact hxb h2
  have hnu : ¬ IsUnit ((X.fromSpecResidueField x).appTop.hom s) := by
    intro hu
    apply hynot
    rw [Scheme.mem_basicOpen_top]
    exact hu.map
      ((Spec (X.residueField x)).presheaf.germ ⊤ (specResidueFieldPt x) (by trivial)).hom
  exact specResidueField_eq_zero_of_not_isUnit x _ hnu

theorem chartsAgreeAt_of_germ_sub_mem_maximalIdeal (c₁ c₂ : EtaleChart q V n) (p : ↥P)
    (hp : p ∈ V)
    (h : ∀ j : Fin n,
      (V.toScheme.presheaf.germ ⊤ (openPoint V p hp) (by trivial)).hom
          (c₁.coordFun j - c₂.coordFun j) ∈
        IsLocalRing.maximalIdeal (V.toScheme.presheaf.stalk (openPoint V p hp))) :
    ChartsAgreeAt c₁ c₂ p hp := by
  have hover : (V.toScheme.fromSpecResidueField (openPoint V p hp) ≫ c₁.map) ≫
        affineSpaceStruct k n =
      (V.toScheme.fromSpecResidueField (openPoint V p hp) ≫ c₂.map) ≫
        affineSpaceStruct k n := by
    rw [Category.assoc, Category.assoc, c₁.comp_struct, c₂.comp_struct]
  refine affineSpace_hom_ext _ _ hover ?_
  rintro ⟨j⟩
  have h0 := fromSpecResidueField_appTop_eq_zero (openPoint V p hp) (by trivial)
    (c₁.coordFun j - c₂.coordFun j) (h j)
  rw [map_sub, sub_eq_zero] at h0
  rw [comp_appTop_apply, comp_appTop_apply]
  exact h0

end Pair

theorem ideal_map_le_of_sub_mem {R S : Type*} [CommRing R] [CommRing S]
    (φ ψ : R →+* S) (J : Ideal R)
    (hsub : ∀ a ∈ J, φ a - ψ a ∈ Ideal.map ψ J) :
    Ideal.map φ J ≤ Ideal.map ψ J := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap]
  have h1 : φ a - ψ a ∈ Ideal.map ψ J := hsub a ha
  have h2 : ψ a ∈ Ideal.map ψ J := Ideal.mem_map_of_mem ψ ha
  have h3 : (φ a - ψ a) + ψ a ∈ Ideal.map ψ J := Ideal.add_mem _ h1 h2
  simpa using h3

theorem ideal_map_eq_of_sub_mem {R S : Type*} [CommRing R] [CommRing S]
    (φ ψ : R →+* S) (J : Ideal R)
    (h₁ : ∀ a ∈ J, φ a - ψ a ∈ Ideal.map ψ J)
    (h₂ : ∀ a ∈ J, ψ a - φ a ∈ Ideal.map φ J) :
    Ideal.map φ J = Ideal.map ψ J :=
  le_antisymm (ideal_map_le_of_sub_mem φ ψ J h₁) (ideal_map_le_of_sub_mem ψ φ J h₂)

section PairStalk

variable {P : Scheme.{u}} {k : Type u} [Field k] {q : P ⟶ Spec (CommRingCat.of k)}
  {V : P.Opens} {n : ℕ}

def chartPairFstStalkHom (c₁ c₂ : EtaleChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAt c₁ c₂ p hp) :
    P.presheaf.stalk p ⟶ (chartPair c₁ c₂).presheaf.stalk (chartPairPt c₁ c₂ p hp h) :=
  eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
      (chartPairFst_chartPairPt c₁ c₂ p hp h).symm) ≫
    (chartPairFst c₁ c₂).stalkMap (chartPairPt c₁ c₂ p hp h)

def chartPairSndStalkHom (c₁ c₂ : EtaleChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAt c₁ c₂ p hp) :
    P.presheaf.stalk p ⟶ (chartPair c₁ c₂).presheaf.stalk (chartPairPt c₁ c₂ p hp h) :=
  eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
      (chartPairSnd_chartPairPt c₁ c₂ p hp h).symm) ≫
    (chartPairSnd c₁ c₂).stalkMap (chartPairPt c₁ c₂ p hp h)

theorem chartPairFstStalkHom_eq (c₁ c₂ : EtaleChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAt c₁ c₂ p hp) :
    chartPairFstStalkHom c₁ c₂ p hp h =
      eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
          (chartPairFst_chartPairPt c₁ c₂ p hp h).symm) ≫
        (chartPairFst c₁ c₂).stalkMap (chartPairPt c₁ c₂ p hp h) := rfl

theorem chartPairSndStalkHom_eq (c₁ c₂ : EtaleChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAt c₁ c₂ p hp) :
    chartPairSndStalkHom c₁ c₂ p hp h =
      eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
          (chartPairSnd_chartPairPt c₁ c₂ p hp h).symm) ≫
        (chartPairSnd c₁ c₂).stalkMap (chartPairPt c₁ c₂ p hp h) := rfl

theorem chartPair_stalkHom_ideal_map_eq (c₁ c₂ : EtaleChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAt c₁ c₂ p hp) (J : Ideal ↥(P.presheaf.stalk p))
    (h₁ : ∀ a ∈ J, (chartPairFstStalkHom c₁ c₂ p hp h).hom a
        - (chartPairSndStalkHom c₁ c₂ p hp h).hom a
        ∈ Ideal.map (chartPairSndStalkHom c₁ c₂ p hp h).hom J)
    (h₂ : ∀ a ∈ J, (chartPairSndStalkHom c₁ c₂ p hp h).hom a
        - (chartPairFstStalkHom c₁ c₂ p hp h).hom a
        ∈ Ideal.map (chartPairFstStalkHom c₁ c₂ p hp h).hom J) :
    Ideal.map (chartPairFstStalkHom c₁ c₂ p hp h).hom J
      = Ideal.map (chartPairSndStalkHom c₁ c₂ p hp h).hom J :=
  ideal_map_eq_of_sub_mem _ _ J h₁ h₂

theorem chartPair_stalkHom_ideal_map_eq_of_congr (c₁ c₂ : EtaleChart q V n) (p : ↥P)
    (hp : p ∈ V) (h : ChartsAgreeAt c₁ c₂ p hp) (J : Ideal ↥(P.presheaf.stalk p))
    (M : Ideal ↥((chartPair c₁ c₂).presheaf.stalk (chartPairPt c₁ c₂ p hp h)))
    (hM : ∀ a : ↥(P.presheaf.stalk p), (chartPairFstStalkHom c₁ c₂ p hp h).hom a
        - (chartPairSndStalkHom c₁ c₂ p hp h).hom a ∈ M)
    (hM₁ : M ≤ Ideal.map (chartPairSndStalkHom c₁ c₂ p hp h).hom J)
    (hM₂ : M ≤ Ideal.map (chartPairFstStalkHom c₁ c₂ p hp h).hom J) :
    Ideal.map (chartPairFstStalkHom c₁ c₂ p hp h).hom J
      = Ideal.map (chartPairSndStalkHom c₁ c₂ p hp h).hom J := by
  refine chartPair_stalkHom_ideal_map_eq c₁ c₂ p hp h J (fun a _ => hM₁ (hM a))
    (fun a _ => ?_)
  have hneg : -((chartPairFstStalkHom c₁ c₂ p hp h).hom a
      - (chartPairSndStalkHom c₁ c₂ p hp h).hom a) ∈ M := Submodule.neg_mem M (hM a)
  rw [neg_sub] at hneg
  exact hM₂ hneg

end PairStalk

end Hironaka
