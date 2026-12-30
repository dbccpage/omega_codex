import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.InternalHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasicoherentPresheaves.SeparatedOnBasicOpens
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Constructions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.InternalHomGluing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.FormalGeometry.FormalFunctions.CoherentCoboundaries
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FormalFunctions.ArtinReesGlobalSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.Proper
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Completion.FiniteModuleAdicComplete
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_isCoherent_internalHom_and_existsUnique_eval_eq

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace InternalHomCohSol

section Algebra

variable {B : Type*} [CommRing B] {P : Type*} [AddCommGroup P] [Module B P]

theorem span_range_pow_eq_top {ι : Type*} (h : ι → B) (hspan : Ideal.span (Set.range h) = ⊤)
    (N : ι → ℕ) : Ideal.span (Set.range fun i => h i ^ N i) = ⊤ := by
  rw [← Ideal.radical_eq_top, eq_top_iff, ← hspan, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨N i, Ideal.subset_span ⟨i, rfl⟩⟩

theorem eq_zero_of_forall_pow_smul_eq_zero {ι : Type*} (h : ι → B) (hspan : Ideal.span (Set.range h) = ⊤)
    (z : P) (hz : ∀ i, ∃ n : ℕ, h i ^ n • z = 0) : z = 0 := by
  choose N hN using hz
  have htop := span_range_pow_eq_top h hspan N
  have hle : Ideal.span (Set.range fun i => h i ^ N i) ≤ Ideal.torsionOf B P z := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (Ideal.mem_torsionOf_iff z _).mpr (hN i)
  rw [htop, top_le_iff, Ideal.torsionOf_eq_top_iff] at hle
  exact hle

variable {ι : Type*} [Fintype ι] (h : ι → B)
variable {Pl : ι → Type*} [∀ i, AddCommGroup (Pl i)] [∀ i, Module B (Pl i)]
variable (ρ : ∀ i, P →ₗ[B] Pl i)

theorem exists_pow_smul_eq_of_isLocalizedModule [hρ : ∀ i, IsLocalizedModule (Submonoid.powers (h i)) (ρ i)]
    (y : ∀ i, Pl i) : ∃ (n : ℕ) (m : ι → P), ∀ i, h i ^ n • y i = ρ i (m i) := by
  have hi : ∀ i, ∃ (n : ℕ) (m : P), h i ^ n • y i = ρ i m := by
    intro i
    obtain ⟨⟨m, s, k, hk⟩, hs⟩ := (hρ i).surj (y i)
    refine ⟨k, m, ?_⟩
    rw [← hs, Submonoid.smul_def]
    exact congrArg (· • y i) hk
  choose n m hm using hi
  refine ⟨∑ i, n i, fun i => h i ^ (∑ j, n j - n i) • m i, fun i => ?_⟩
  have hle : n i ≤ ∑ j, n j := Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  rw [map_smul, ← hm i, smul_smul, ← pow_add, Nat.sub_add_cancel hle]

theorem exists_forall_eq_of_compatible (hspan : Ideal.span (Set.range h) = ⊤)
    [hρ : ∀ i, IsLocalizedModule (Submonoid.powers (h i)) (ρ i)]
    {Pll : ι → ι → Type*} [∀ i j, AddCommGroup (Pll i j)] [∀ i j, Module B (Pll i j)]
    (ρ2 : ∀ i j, P →ₗ[B] Pll i j)
    (hρ2 : ∀ (i j) (m : P), ρ2 i j m = 0 → ∃ n : ℕ, (h i * h j) ^ n • m = 0)
    (l : ∀ i j, Pl i →ₗ[B] Pll i j) (r : ∀ i j, Pl j →ₗ[B] Pll i j)
    (hl : ∀ i j, l i j ∘ₗ ρ i = ρ2 i j) (hr : ∀ i j, r i j ∘ₗ ρ j = ρ2 i j)
    (y : ∀ i, Pl i) (hy : ∀ i j, l i j (y i) = r i j (y j)) :
    ∃ z : P, ∀ i, ρ i z = y i := by
  classical

  obtain ⟨n, m, hm⟩ := exists_pow_smul_eq_of_isLocalizedModule h ρ y

  have hcomp : ∀ i j, ρ2 i j (h j ^ n • m i - h i ^ n • m j) = 0 := by
    intro i j
    have e1 : ρ2 i j (m i) = l i j (ρ i (m i)) := by rw [← hl i j]; rfl
    have e2 : ρ2 i j (m j) = r i j (ρ j (m j)) := by rw [← hr i j]; rfl
    rw [map_sub, map_smul, map_smul, e1, e2, ← hm i, ← hm j, map_smul, map_smul, hy i j, smul_smul,
      smul_smul, mul_comm, sub_self]

  choose K hK using fun p : ι × ι => hρ2 p.1 p.2 _ (hcomp p.1 p.2)
  set Kt : ℕ := ∑ p, K p with hKt
  have hKle : ∀ p : ι × ι, K p ≤ Kt := fun p =>
    Finset.single_le_sum (fun q _ => Nat.zero_le (K q)) (Finset.mem_univ p)
  have hkill : ∀ i j, (h i * h j) ^ Kt • (h j ^ n • m i - h i ^ n • m j) = 0 := by
    intro i j
    rw [← Nat.sub_add_cancel (hKle (i, j)), pow_add, mul_smul, hK (i, j), smul_zero]

  set m' : ι → P := fun i => h i ^ Kt • m i with hm'
  set N : ℕ := n + Kt with hN
  have hm'y : ∀ i, h i ^ N • y i = ρ i (m' i) := by
    intro i
    rw [hm', map_smul, ← hm i, smul_smul, ← pow_add, hN, add_comm]
  have hcross : ∀ i j, h j ^ N • m' i = h i ^ N • m' j := by
    intro i j
    have e := hkill i j
    rw [smul_sub, sub_eq_zero, smul_smul, smul_smul] at e
    rw [hm', smul_smul, smul_smul, hN]
    convert e using 2 <;> ring

  have h1 : (1 : B) ∈ Ideal.span (Set.range fun i => h i ^ N) := by
    rw [span_range_pow_eq_top h hspan fun _ => N]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp h1
  refine ⟨∑ i, a i • m' i, fun j => ?_⟩

  have key : h j ^ N • ρ j (∑ i, a i • m' i) = h j ^ N • y j := by
    rw [hm'y j, ← map_smul, Finset.smul_sum]
    congr 1
    calc ∑ i, h j ^ N • (a i • m' i) = ∑ i, a i • (h i ^ N • m' j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_comm, hcross i j]
      _ = (∑ i, a i • h i ^ N) • m' j := by rw [Finset.sum_smul]; simp only [smul_eq_mul, mul_smul]
      _ = m' j := by rw [ha, one_smul]
  have hu := (hρ j).map_units ⟨h j ^ N, N, rfl⟩
  rw [Module.End.isUnit_iff] at hu
  exact hu.1 key

end Algebra

section Datum

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

theorem basicOpen_mul_le_left₂ {U : V.Opens} (a b : Γ(V, U)) : V.basicOpen (a * b) ≤ V.basicOpen a :=
  (V.basicOpen_mul a b).le.trans inf_le_left

theorem basicOpen_mul_le_right₂ {U : V.Opens} (a b : Γ(V, U)) : V.basicOpen (a * b) ≤ V.basicOpen b :=
  (V.basicOpen_mul a b).le.trans inf_le_right

theorem basicOpen_res_of_le {U W : V.Opens} (hWU : W ≤ U) (g : Γ(V, U)) (hg : V.basicOpen g ≤ W) :
    V.basicOpen ((V.presheaf.map (homOfLE hWU).op).hom g) = V.basicOpen g := by
  rw [Scheme.basicOpen_res]
  exact inf_eq_right.mpr hg

theorem algebraMap_res_apply {U : V.Opens} {g g₂ : Γ(V, U)} (hle : V.basicOpen g₂ ≤ V.basicOpen g)
    (a : Γ(V, U)) :
    (V.presheaf.map (homOfLE hle).op).hom (algebraMap Γ(V, U) Γ(V, V.basicOpen g) a) =
      algebraMap Γ(V, U) Γ(V, V.basicOpen g₂) a := by
  show (V.presheaf.map (homOfLE hle).op).hom ((V.presheaf.map (homOfLE (V.basicOpen_le g)).op).hom a) =
    (V.presheaf.map (homOfLE (V.basicOpen_le g₂)).op).hom a
  rw [← CommRingCat.comp_apply, ← V.presheaf.map_comp]
  rfl

theorem algebraMap_basicOpen_apply {U : V.Opens} (g : Γ(V, U)) (a : Γ(V, U)) :
    algebraMap Γ(V, U) Γ(V, V.basicOpen g) a = (V.presheaf.map (homOfLE (V.basicOpen_le g)).op).hom a :=
  rfl

theorem isUnit_algebraMap_of_le (U : V.affineOpens) {g g₂ : Γ(V, U.1)}
    (hle : V.basicOpen g₂ ≤ V.basicOpen g) : IsUnit (algebraMap Γ(V, U.1) Γ(V, V.basicOpen g₂) g) := by
  haveI : IsLocalization.Away g Γ(V, V.basicOpen g) := U.2.isLocalization_basicOpen g
  have hu : IsUnit (algebraMap Γ(V, U.1) Γ(V, V.basicOpen g) g) := IsLocalization.Away.algebraMap_isUnit g
  have h := hu.map (V.presheaf.map (homOfLE hle).op).hom
  rwa [algebraMap_res_apply hle] at h

variable (F : OModulePresheaf π)

@[reducible] noncomputable def moduleOnBasicOpen (U : V.Opens) (f : Γ(V, U)) : Module Γ(V, U) (F.obj (V.basicOpen f)) :=
  Module.compHom (F.obj (V.basicOpen f)) (algebraMap Γ(V, U) Γ(V, V.basicOpen f))

theorem basicOpenModule_smul_def (U : V.Opens) (f : Γ(V, U)) (a : Γ(V, U)) (x : F.obj (V.basicOpen f)) :
    letI := moduleOnBasicOpen F U f
    a • x = algebraMap Γ(V, U) Γ(V, V.basicOpen f) a • x :=
  rfl

theorem isScalarTower_moduleOnBasicOpen (U : V.Opens) (f : Γ(V, U)) :
    letI := moduleOnBasicOpen F U f
    IsScalarTower Γ(V, U) Γ(V, V.basicOpen f) (F.obj (V.basicOpen f)) :=
  letI := moduleOnBasicOpen F U f
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

noncomputable def restrictToBasicOpen (U : V.Opens) (f : Γ(V, U)) :
    letI := moduleOnBasicOpen F U f
    F.obj U →ₗ[Γ(V, U)] F.obj (V.basicOpen f) :=
  letI := moduleOnBasicOpen F U f
  { toFun := F.res (V.basicOpen_le f)
    map_add' := fun x y => map_add _ x y
    map_smul' := fun a x => F.res_smul (V.basicOpen_le f) a x }

theorem restrictToBasicOpen_apply (U : V.Opens) (f : Γ(V, U)) (x : F.obj U) :
    letI := moduleOnBasicOpen F U f
    restrictToBasicOpen F U f x = F.res (V.basicOpen_le f) x := rfl

theorem isLocalizedModule_restrictToBasicOpen (hF : F.IsQuasicoherent) (U : V.affineOpens) (f : Γ(V, U.1)) :
    letI := moduleOnBasicOpen F U.1 f
    IsLocalizedModule (Submonoid.powers f) (restrictToBasicOpen F U.1 f) := by
  letI := moduleOnBasicOpen F U.1 f
  haveI := isScalarTower_moduleOnBasicOpen F U.1 f
  haveI : IsLocalization.Away f Γ(V, V.basicOpen f) := U.2.isLocalization_basicOpen f
  obtain ⟨h1, h2⟩ := hF U f
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, n, rfl⟩
    rw [Module.End.isUnit_iff]
    have hu : IsUnit (algebraMap Γ(V, U.1) Γ(V, V.basicOpen f) (f ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit f).pow n
    have := hu.smul_bijective (β := F.obj (V.basicOpen f))
    exact this
  · intro y
    obtain ⟨n, x, hx⟩ := h1 y
    exact ⟨⟨x, ⟨f ^ n, n, rfl⟩⟩, hx.symm⟩
  · intro x₁ x₂ h
    have h0 : F.res (V.basicOpen_le f) (x₁ - x₂) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr h
    obtain ⟨n, hn⟩ := h2 (x₁ - x₂) h0
    refine ⟨⟨f ^ n, n, rfl⟩, ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def, ← sub_eq_zero, ← smul_sub]
    exact hn

theorem qcAt_of_isLocalizedModule (U : V.affineOpens) (f : Γ(V, U.1))
    (h : letI := moduleOnBasicOpen F U.1 f; IsLocalizedModule (Submonoid.powers f) (restrictToBasicOpen F U.1 f)) :
    (∀ x : F.obj (V.basicOpen f), ∃ (n : ℕ) (y : F.obj U.1),
        F.res (V.basicOpen_le f) y = (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ n) • x)
      ∧ (∀ y : F.obj U.1, F.res (V.basicOpen_le f) y = 0 → ∃ n : ℕ, (f ^ n : Γ(V, U.1)) • y = 0) := by
  letI := moduleOnBasicOpen F U.1 f
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨⟨y, ⟨s, n, rfl⟩⟩, hs⟩ := h.surj x
    exact ⟨n, y, hs.symm⟩
  · have h0 : restrictToBasicOpen F U.1 f y = restrictToBasicOpen F U.1 f 0 := by rw [map_zero]; exact hy
    obtain ⟨⟨s, n, rfl⟩, hs⟩ := h.exists_of_eq h0
    refine ⟨n, ?_⟩
    simpa [Submonoid.smul_def] using hs

noncomputable def resL (U : V.Opens) {g g₂ : Γ(V, U)} (hle : V.basicOpen g₂ ≤ V.basicOpen g) :
    letI := moduleOnBasicOpen F U g; letI := moduleOnBasicOpen F U g₂
    F.obj (V.basicOpen g) →ₗ[Γ(V, U)] F.obj (V.basicOpen g₂) :=
  letI := moduleOnBasicOpen F U g; letI := moduleOnBasicOpen F U g₂
  { toFun := F.res hle
    map_add' := fun x y => map_add _ x y
    map_smul' := fun a x => by
      show F.res hle (algebraMap Γ(V, U) Γ(V, V.basicOpen g) a • x) =
        algebraMap Γ(V, U) Γ(V, V.basicOpen g₂) a • F.res hle x
      rw [F.res_smul, algebraMap_res_apply hle] }

theorem resL_apply (U : V.Opens) {g g₂ : Γ(V, U)} (hle : V.basicOpen g₂ ≤ V.basicOpen g)
    (x : F.obj (V.basicOpen g)) :
    letI := moduleOnBasicOpen F U g; letI := moduleOnBasicOpen F U g₂
    resL F U hle x = F.res hle x := rfl

theorem map_units_of_le (U : V.affineOpens) {g g₂ : Γ(V, U.1)} (hle : V.basicOpen g₂ ≤ V.basicOpen g) :
    letI := moduleOnBasicOpen F U.1 g₂
    ∀ s : Submonoid.powers g,
      IsUnit (algebraMap Γ(V, U.1) (Module.End Γ(V, U.1) (F.obj (V.basicOpen g₂))) s) := by
  letI := moduleOnBasicOpen F U.1 g₂
  rintro ⟨s, n, rfl⟩
  rw [Module.End.isUnit_iff]
  have hu : IsUnit (algebraMap Γ(V, U.1) Γ(V, V.basicOpen g₂) (g ^ n)) := by
    rw [map_pow]; exact (isUnit_algebraMap_of_le U hle).pow n
  have := hu.smul_bijective (β := F.obj (V.basicOpen g₂))
  exact this

variable {F}

abbrev BelowIdx (U : V.affineOpens) (W : V.Opens) : Type u :=
  {g : (V.presheaf.obj (op U.1) : CommRingCat.{u}) // V.basicOpen g ≤ W}

theorem span_res_eq_top (U W : V.affineOpens) (hWU : W.1 ≤ U.1) :
    Ideal.span (Set.range fun g : BelowIdx U W.1 => (V.presheaf.map (homOfLE hWU).op).hom g.1) = ⊤ := by
  rw [← W.2.self_le_iSup_basicOpen_iff]
  intro x hx
  obtain ⟨g, hgW, hxg⟩ := U.2.exists_basicOpen_le ⟨x, hx⟩ (hWU hx)
  refine Opens.mem_iSup.mpr ⟨⟨_, ⟨⟨g, hgW⟩, rfl⟩⟩, ?_⟩
  show x ∈ V.basicOpen ((V.presheaf.map (homOfLE hWU).op).hom g)
  rw [basicOpen_res_of_le hWU g hgW]
  exact hxg

theorem eq_zero_of_forall_res_eq_zero (G : OModulePresheaf π) (hG : G.IsQuasicoherent) (W : V.affineOpens)
    {ι : Type*} (k : ι → Γ(V, W.1)) (hk : Ideal.span (Set.range k) = ⊤) (y : G.obj W.1)
    (hy : ∀ i, ∃ (O : V.Opens) (_ : V.basicOpen (k i) ≤ O) (h₂ : O ≤ W.1), G.res h₂ y = 0) : y = 0 := by
  refine eq_zero_of_forall_pow_smul_eq_zero k hk y fun i => ?_
  obtain ⟨O, h₁, h₂, h0⟩ := hy i
  have h0' : G.res (V.basicOpen_le (k i)) y = 0 := by
    have e : G.res (V.basicOpen_le (k i)) y = G.res h₁ (G.res h₂ y) := (G.res_res h₁ h₂ y).symm
    rw [e, h0, map_zero]
  exact (hG W (k i)).2 y h0'

end Datum

section Phi

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
variable (F G : OModulePresheaf π) (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent) (U : V.affineOpens)
  (f₀ : F.obj U.1 →ₗ[Γ(V, U.1)] G.obj U.1)

noncomputable def Phi (g : Γ(V, U.1)) :
    letI := moduleOnBasicOpen F U.1 g; letI := moduleOnBasicOpen G U.1 g
    F.obj (V.basicOpen g) →ₗ[Γ(V, U.1)] G.obj (V.basicOpen g) :=
  letI := moduleOnBasicOpen F U.1 g; letI := moduleOnBasicOpen G U.1 g
  haveI := isLocalizedModule_restrictToBasicOpen F hF U g
  haveI := isLocalizedModule_restrictToBasicOpen G hG U g
  IsLocalizedModule.map (Submonoid.powers g) (restrictToBasicOpen F U.1 g) (restrictToBasicOpen G U.1 g) f₀

include hF hG in
theorem Phi_res (g : Γ(V, U.1)) (x : F.obj U.1) :
    Phi F G hF hG U f₀ g (F.res (V.basicOpen_le g) x) = G.res (V.basicOpen_le g) (f₀ x) := by
  letI := moduleOnBasicOpen F U.1 g; letI := moduleOnBasicOpen G U.1 g
  haveI := isLocalizedModule_restrictToBasicOpen F hF U g
  haveI := isLocalizedModule_restrictToBasicOpen G hG U g
  exact IsLocalizedModule.map_apply (Submonoid.powers g) (restrictToBasicOpen F U.1 g) (restrictToBasicOpen G U.1 g) f₀ x

theorem Phi_smul (g : Γ(V, U.1)) (c : Γ(V, V.basicOpen g)) (x : F.obj (V.basicOpen g)) :
    Phi F G hF hG U f₀ g (c • x) = c • Phi F G hF hG U f₀ g x := by
  letI := moduleOnBasicOpen F U.1 g; letI := moduleOnBasicOpen G U.1 g
  haveI := isScalarTower_moduleOnBasicOpen F U.1 g; haveI := isScalarTower_moduleOnBasicOpen G U.1 g
  haveI : IsLocalization (Submonoid.powers g) Γ(V, V.basicOpen g) := U.2.isLocalization_basicOpen g
  exact (IsLocalization.linearMap_compatibleSMul (Submonoid.powers g) Γ(V, V.basicOpen g)
    (F.obj (V.basicOpen g)) (G.obj (V.basicOpen g))).map_smul (Phi F G hF hG U f₀ g) c x

theorem res_Phi {g g₂ : Γ(V, U.1)} (hle : V.basicOpen g₂ ≤ V.basicOpen g) (x : F.obj (V.basicOpen g)) :
    G.res hle (Phi F G hF hG U f₀ g x) = Phi F G hF hG U f₀ g₂ (F.res hle x) := by
  letI := moduleOnBasicOpen F U.1 g; letI := moduleOnBasicOpen G U.1 g; letI := moduleOnBasicOpen F U.1 g₂; letI := moduleOnBasicOpen G U.1 g₂
  haveI := isLocalizedModule_restrictToBasicOpen F hF U g
  have key : (resL G U.1 hle) ∘ₗ (Phi F G hF hG U f₀ g) = (Phi F G hF hG U f₀ g₂) ∘ₗ (resL F U.1 hle) := by
    apply IsLocalizedModule.ext (Submonoid.powers g) (restrictToBasicOpen F U.1 g) (map_units_of_le G U hle)
    refine LinearMap.ext fun y => ?_
    show G.res hle (Phi F G hF hG U f₀ g (F.res (V.basicOpen_le g) y)) =
      Phi F G hF hG U f₀ g₂ (F.res hle (F.res (V.basicOpen_le g) y))
    rw [Phi_res, G.res_res, F.res_res]
    exact (Phi_res F G hF hG U f₀ g₂ y).symm
  exact LinearMap.congr_fun key x

end Phi

section Inj

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} {F G : OModulePresheaf π}

open AlgebraicGeometry.OModulePresheaf

abbrev basicOpenBelow (U : V.affineOpens) (g : (V.presheaf.obj (op U.1) : CommRingCat.{u})) : AffBelow U.1 :=
  ⟨⟨V.basicOpen g, U.2.basicOpen g⟩, V.basicOpen_le g⟩

theorem apply_basicOpen_eq_zero (hF : F.IsQuasicoherent) (U : V.affineOpens)
    (φ : (internalHom F G).obj U.1) (h0 : ∀ x, φ.1 ⟨U, le_rfl⟩ x = 0)
    (g : (V.presheaf.obj (op U.1) : CommRingCat.{u})) (x : F.obj (V.basicOpen g)) :
    φ.1 (basicOpenBelow U g) x = 0 := by
  obtain ⟨n, y, hy⟩ := (hF U g).1 x
  have h1 : φ.1 (basicOpenBelow U g) (F.res (V.basicOpen_le g) y) = 0 := by
    rw [φ.2.2 (basicOpenBelow U g) ⟨U, le_rfl⟩ (V.basicOpen_le g) y, h0, map_zero]
  rw [hy, φ.2.1] at h1
  haveI : IsLocalization.Away g Γ(V, V.basicOpen g) := U.2.isLocalization_basicOpen g
  have hu : IsUnit ((V.presheaf.map (homOfLE (V.basicOpen_le g)).op).hom (g ^ n)) := by
    rw [← algebraMap_basicOpen_apply, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit g).pow n
  exact hu.smul_left_cancel.mp (h1.trans (smul_zero _).symm)

theorem eq_zero_of_eval_eq_zero (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent) (U : V.affineOpens)
    (φ : (internalHom F G).obj U.1) (h0 : ∀ x, φ.1 ⟨U, le_rfl⟩ x = 0) : φ = 0 := by
  refine Subtype.ext (funext fun W => LinearMap.ext fun x => ?_)
  show φ.1 W x = 0
  refine eq_zero_of_forall_res_eq_zero G hG W.1
    (fun g : BelowIdx U W.1.1 => (V.presheaf.map (homOfLE W.2).op).hom g.1)
    (span_res_eq_top U W.1 W.2) _ fun g => ?_
  refine ⟨V.basicOpen g.1, le_of_eq (basicOpen_res_of_le W.2 g.1 g.2), g.2, ?_⟩
  rw [← φ.2.2 ⟨⟨V.basicOpen g.1, U.2.basicOpen g.1⟩, g.2.trans W.2⟩ W g.2 x]
  exact apply_basicOpen_eq_zero hF U φ h0 g.1 _

end Inj

section Exist

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} {F G : OModulePresheaf π}
variable (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent) (U : V.affineOpens)
  (f₀ : F.obj U.1 →ₗ[Γ(V, U.1)] G.obj U.1)

open AlgebraicGeometry.OModulePresheaf

def IsGlued (W : AffBelow U.1) (x : F.obj W.1.1) (z : G.obj W.1.1) : Prop :=
  ∀ g : BelowIdx U W.1.1, G.res g.2 z = Phi F G hF hG U f₀ g.1 (F.res g.2 x)

include hG in
theorem isGlued_unique {W : AffBelow U.1} {x : F.obj W.1.1} {z z' : G.obj W.1.1}
    (hz : IsGlued hF hG U f₀ W x z) (hz' : IsGlued hF hG U f₀ W x z') : z = z' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_res_eq_zero G hG W.1 _ (span_res_eq_top U W.1 W.2) _ fun g => ?_
  exact ⟨V.basicOpen g.1, le_of_eq (basicOpen_res_of_le W.2 g.1 g.2), g.2,
    by rw [map_sub, hz g, hz' g, sub_self]⟩

theorem isGlued_add {W : AffBelow U.1} {x x' : F.obj W.1.1} {z z' : G.obj W.1.1}
    (hz : IsGlued hF hG U f₀ W x z) (hz' : IsGlued hF hG U f₀ W x' z') :
    IsGlued hF hG U f₀ W (x + x') (z + z') :=
  fun g => by rw [map_add, map_add, map_add, hz g, hz' g]

theorem isGlued_smul {W : AffBelow U.1} {x : F.obj W.1.1} {z : G.obj W.1.1} (b : Γ(V, W.1.1))
    (hz : IsGlued hF hG U f₀ W x z) : IsGlued hF hG U f₀ W (b • x) (b • z) :=
  fun g => by rw [G.res_smul, F.res_smul, Phi_smul, hz g]

theorem isGlued_res {W₁ W₂ : AffBelow U.1} (h : W₂.1.1 ≤ W₁.1.1) {x : F.obj W₁.1.1} {z : G.obj W₁.1.1}
    (hz : IsGlued hF hG U f₀ W₁ x z) : IsGlued hF hG U f₀ W₂ (F.res h x) (G.res h z) :=
  fun g => by
    rw [G.res_res, F.res_res]
    exact hz ⟨g.1, g.2.trans h⟩

theorem isGlued_eval (x : F.obj U.1) : IsGlued hF hG U f₀ ⟨U, le_rfl⟩ x (f₀ x) :=
  fun g => (Phi_res F G hF hG U f₀ g.1 x).symm

theorem exists_isGlued (W : AffBelow U.1) (x : F.obj W.1.1) :
    ∃ z : G.obj W.1.1, IsGlued hF hG U f₀ W x z := by
  classical

  let k : BelowIdx U W.1.1 → Γ(V, W.1.1) := fun g => (V.presheaf.map (homOfLE W.2).op).hom g.1
  have hk : Ideal.span (Set.range k) = ⊤ := span_res_eq_top U W.1 W.2
  obtain ⟨T₀, hT₀, h1⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).mp hk)
  have hsel' : ∀ b : ↥T₀, ∃ g : BelowIdx U W.1.1, k g = b := fun b => hT₀ b.2
  choose sel hsel using hsel'
  have hrange : Set.range (fun i : ↥T₀ => (i : Γ(V, W.1.1))) = ↑T₀ :=
    Set.ext fun b => ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have hspanT : Ideal.span (Set.range fun i : ↥T₀ => (i : Γ(V, W.1.1))) = ⊤ := by
    rw [hrange, Ideal.eq_top_iff_one]; exact h1

  letI instPl : ∀ i : ↥T₀, Module Γ(V, W.1.1) (G.obj (V.basicOpen (i : Γ(V, W.1.1)))) :=
    fun i => moduleOnBasicOpen G W.1.1 (i : Γ(V, W.1.1))
  letI instPll : ∀ i j : ↥T₀, Module Γ(V, W.1.1) (G.obj (V.basicOpen ((i : Γ(V, W.1.1)) * (j : Γ(V, W.1.1))))) :=
    fun i j => moduleOnBasicOpen G W.1.1 ((i : Γ(V, W.1.1)) * (j : Γ(V, W.1.1)))
  haveI hρ : ∀ i : ↥T₀, IsLocalizedModule (Submonoid.powers (i : Γ(V, W.1.1)))
      (restrictToBasicOpen G W.1.1 (i : Γ(V, W.1.1))) := fun i => isLocalizedModule_restrictToBasicOpen G hG W.1 i

  have e : ∀ i : ↥T₀, V.basicOpen (i : Γ(V, W.1.1)) ≤ V.basicOpen (sel i).1 := fun i =>
    le_of_eq (by rw [← hsel i]; exact basicOpen_res_of_le W.2 (sel i).1 (sel i).2)
  have e' : ∀ i : ↥T₀, V.basicOpen (sel i).1 ≤ V.basicOpen (i : Γ(V, W.1.1)) := fun i =>
    le_of_eq (by rw [← hsel i]; exact (basicOpen_res_of_le W.2 (sel i).1 (sel i).2).symm)

  let y : ∀ i : ↥T₀, G.obj (V.basicOpen (i : Γ(V, W.1.1))) := fun i =>
    G.res (e i) (Phi F G hF hG U f₀ (sel i).1 (F.res (sel i).2 x))

  have hy : ∀ i j : ↥T₀, resL G W.1.1 (basicOpen_mul_le_left₂ (i : Γ(V, W.1.1)) j) (y i) =
      resL G W.1.1 (basicOpen_mul_le_right₂ (i : Γ(V, W.1.1)) j) (y j) := by
    intro i j
    have h3 : V.basicOpen ((i : Γ(V, W.1.1)) * (j : Γ(V, W.1.1))) ≤ V.basicOpen ((sel i).1 * (sel j).1) := by
      rw [Scheme.basicOpen_mul, Scheme.basicOpen_mul]; exact inf_le_inf (e i) (e j)
    have lhs : resL G W.1.1 (basicOpen_mul_le_left₂ (i : Γ(V, W.1.1)) j) (y i) =
        G.res h3 (Phi F G hF hG U f₀ ((sel i).1 * (sel j).1)
          (F.res ((basicOpen_mul_le_left₂ _ _).trans (sel i).2) x)) := by
      show G.res _ (G.res (e i) (Phi F G hF hG U f₀ (sel i).1 (F.res (sel i).2 x))) = _
      rw [G.res_res, ← G.res_res h3 (basicOpen_mul_le_left₂ (sel i).1 (sel j).1),
        res_Phi F G hF hG U f₀ (basicOpen_mul_le_left₂ (sel i).1 (sel j).1), F.res_res]
    have rhs : resL G W.1.1 (basicOpen_mul_le_right₂ (i : Γ(V, W.1.1)) j) (y j) =
        G.res h3 (Phi F G hF hG U f₀ ((sel i).1 * (sel j).1)
          (F.res ((basicOpen_mul_le_right₂ _ _).trans (sel j).2) x)) := by
      show G.res _ (G.res (e j) (Phi F G hF hG U f₀ (sel j).1 (F.res (sel j).2 x))) = _
      rw [G.res_res, ← G.res_res h3 (basicOpen_mul_le_right₂ (sel i).1 (sel j).1),
        res_Phi F G hF hG U f₀ (basicOpen_mul_le_right₂ (sel i).1 (sel j).1), F.res_res]
    rw [lhs, rhs]

  obtain ⟨z, hz⟩ := exists_forall_eq_of_compatible (P := G.obj W.1.1)
    (fun i : ↥T₀ => (i : Γ(V, W.1.1))) (fun i => restrictToBasicOpen G W.1.1 (i : Γ(V, W.1.1))) hspanT
    (Pll := fun i j => G.obj (V.basicOpen ((i : Γ(V, W.1.1)) * (j : Γ(V, W.1.1)))))
    (fun i j => restrictToBasicOpen G W.1.1 ((i : Γ(V, W.1.1)) * (j : Γ(V, W.1.1))))
    (fun i j m hm => (hG W.1 ((i : Γ(V, W.1.1)) * (j : Γ(V, W.1.1)))).2 m hm)
    (fun i j => resL G W.1.1 (basicOpen_mul_le_left₂ (i : Γ(V, W.1.1)) j))
    (fun i j => resL G W.1.1 (basicOpen_mul_le_right₂ (i : Γ(V, W.1.1)) j))
    (fun i j => LinearMap.ext fun m => G.res_res _ _ m)
    (fun i j => LinearMap.ext fun m => G.res_res _ _ m)
    y hy
  refine ⟨z, fun g => ?_⟩

  have hspan' : Ideal.span (Set.range fun i : ↥T₀ =>
      (V.presheaf.map (homOfLE g.2).op).hom (i : Γ(V, W.1.1))) = ⊤ := by
    have h := congrArg (Ideal.map (V.presheaf.map (homOfLE g.2).op).hom) hspanT
    rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h
    exact h
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_res_eq_zero G hG ⟨V.basicOpen g.1, U.2.basicOpen g.1⟩ _ hspan' _ fun i => ?_
  have h5 : V.basicOpen ((V.presheaf.map (homOfLE g.2).op).hom (i : Γ(V, W.1.1))) ≤
      V.basicOpen (g.1 * (sel i).1) := by
    rw [Scheme.basicOpen_res, Scheme.basicOpen_mul]
    exact inf_le_inf le_rfl (e i)
  have h6 : V.basicOpen (g.1 * (sel i).1) ≤ V.basicOpen (i : Γ(V, W.1.1)) :=
    (basicOpen_mul_le_right₂ g.1 (sel i).1).trans (e' i)
  refine ⟨V.basicOpen (g.1 * (sel i).1), h5, basicOpen_mul_le_left₂ g.1 (sel i).1, ?_⟩
  rw [map_sub, sub_eq_zero, G.res_res, res_Phi F G hF hG U f₀ (basicOpen_mul_le_left₂ g.1 (sel i).1), F.res_res,
    ← G.res_res h6 (V.basicOpen_le (i : Γ(V, W.1.1)))]
  have hzi : G.res (V.basicOpen_le (i : Γ(V, W.1.1))) z = y i := hz i
  rw [hzi]
  show G.res h6 (G.res (e i) (Phi F G hF hG U f₀ (sel i).1 (F.res (sel i).2 x))) = _
  rw [G.res_res, res_Phi F G hF hG U f₀ (h6.trans (e i)), F.res_res]

noncomputable def glueFun (W : AffBelow U.1) (x : F.obj W.1.1) : G.obj W.1.1 :=
  Classical.choose (exists_isGlued hF hG U f₀ W x)

theorem isGlued_glueFun (W : AffBelow U.1) (x : F.obj W.1.1) :
    IsGlued hF hG U f₀ W x (glueFun hF hG U f₀ W x) :=
  Classical.choose_spec (exists_isGlued hF hG U f₀ W x)

theorem glueFun_eq {W : AffBelow U.1} {x : F.obj W.1.1} {z : G.obj W.1.1} (hz : IsGlued hF hG U f₀ W x z) :
    glueFun hF hG U f₀ W x = z :=
  isGlued_unique hF hG U f₀ (isGlued_glueFun hF hG U f₀ W x) hz

noncomputable def glueLin (W : AffBelow U.1) : F.obj W.1.1 →ₗ[R] G.obj W.1.1 where
  toFun := glueFun hF hG U f₀ W
  map_add' x x' :=
    glueFun_eq hF hG U f₀ (isGlued_add hF hG U f₀ (isGlued_glueFun hF hG U f₀ W x)
      (isGlued_glueFun hF hG U f₀ W x'))
  map_smul' r x := by
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π W.1.1
    have hx : r • x = algebraMap R Γ(V, W.1.1) r • x := (algebraMap_smul Γ(V, W.1.1) r x).symm
    have hz : r • glueFun hF hG U f₀ W x = algebraMap R Γ(V, W.1.1) r • glueFun hF hG U f₀ W x :=
      (algebraMap_smul Γ(V, W.1.1) r _).symm
    rw [RingHom.id_apply, hx, hz]
    exact glueFun_eq hF hG U f₀ (isGlued_smul hF hG U f₀ _ (isGlued_glueFun hF hG U f₀ W x))

theorem glueLin_apply (W : AffBelow U.1) (x : F.obj W.1.1) :
    glueLin hF hG U f₀ W x = glueFun hF hG U f₀ W x := rfl

noncomputable def glueFamily : (internalHom F G).obj U.1 :=
  ⟨fun W => glueLin hF hG U f₀ W,
    ⟨fun W a x => glueFun_eq hF hG U f₀ (isGlued_smul hF hG U f₀ a (isGlued_glueFun hF hG U f₀ W x)),
      fun _ W' h x => glueFun_eq hF hG U f₀ (isGlued_res hF hG U f₀ h (isGlued_glueFun hF hG U f₀ W' x))⟩⟩

theorem glueFamily_apply (W : AffBelow U.1) (x : F.obj W.1.1) :
    (glueFamily hF hG U f₀).1 W x = glueFun hF hG U f₀ W x := rfl

include hF hG in

theorem existsUnique_eval_eq :
    ∃! φ : (internalHom F G).obj U.1, ∀ x : F.obj U.1, φ.1 ⟨U, le_rfl⟩ x = f₀ x := by
  refine ⟨glueFamily hF hG U f₀, fun x => glueFun_eq hF hG U f₀ (isGlued_eval hF hG U f₀ x), fun φ hφ => ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_eq_zero hF hG U _ fun x => ?_
  show φ.1 ⟨U, le_rfl⟩ x - glueFun hF hG U f₀ ⟨U, le_rfl⟩ x = 0
  rw [hφ x, glueFun_eq hF hG U f₀ (isGlued_eval hF hG U f₀ x), sub_self]

end Exist

section CoherentQuasicoherent

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} {F G : OModulePresheaf π}

open AlgebraicGeometry.OModulePresheaf

theorem sections_map_refl_apply (W : V.Opens) (a : Γ(V, W)) :
    (V.presheaf.map (homOfLE (le_refl W)).op).hom a = a := by
  rw [Subsingleton.elim (homOfLE (le_refl W)).op (𝟙 (op W)), V.presheaf.map_id]
  rfl

theorem isNoetherian_linearMap (A : Type u) [CommRing A] [IsNoetherianRing A] (M N : Type u)
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module.Finite A M] [Module.Finite A N] :
    IsNoetherian A (M →ₗ[A] N) := by
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' A M
  let E : (M →ₗ[A] N) →ₗ[A] (Fin r → N) :=
    { toFun := fun g i => g (p (Pi.single i 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hexp : ∀ (g : M →ₗ[A] N) (x : Fin r → A), g (p x) = ∑ i, x i • g (p (Pi.single i 1)) := by
    intro g x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (x i) : Fin r → A) = x i • Pi.single i 1 by
      rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, map_smul]
  refine isNoetherian_of_injective E fun g₁ g₂ h => LinearMap.ext fun m => ?_
  obtain ⟨x, rfl⟩ := hp m
  rw [hexp g₁, hexp g₂]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show g₁ (p (Pi.single i 1)) = E g₁ i from rfl, h]; rfl

noncomputable def evalU (U : V.affineOpens) :
    (internalHom F G).obj U.1 →ₗ[Γ(V, U.1)] (F.obj U.1 →ₗ[Γ(V, U.1)] G.obj U.1) where
  toFun φ :=
    { toFun := φ.1 ⟨U, le_rfl⟩
      map_add' := map_add _
      map_smul' := fun a x => φ.2.1 ⟨U, le_rfl⟩ a x }
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' a φ := by
    refine LinearMap.ext fun x => ?_
    show (V.presheaf.map (homOfLE (le_refl U.1)).op).hom a • φ.1 ⟨U, le_rfl⟩ x = a • φ.1 ⟨U, le_rfl⟩ x
    rw [sections_map_refl_apply]

theorem evalU_apply (U : V.affineOpens) (φ : (internalHom F G).obj U.1) (x : F.obj U.1) :
    evalU U φ x = φ.1 ⟨U, le_rfl⟩ x := rfl

theorem evalU_injective (hFq : F.IsQuasicoherent) (hGq : G.IsQuasicoherent) (U : V.affineOpens) :
    Function.Injective (evalU (F := F) (G := G) U) := by
  intro φ ψ h
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_eq_zero hFq hGq U _ fun x => ?_
  show φ.1 ⟨U, le_rfl⟩ x - ψ.1 ⟨U, le_rfl⟩ x = 0
  rw [sub_eq_zero]
  exact LinearMap.congr_fun h x

theorem evalU_bijective (hFq : F.IsQuasicoherent) (hGq : G.IsQuasicoherent) (U : V.affineOpens) :
    Function.Bijective (evalU (F := F) (G := G) U) := by
  refine ⟨evalU_injective hFq hGq U, fun f₀ => ?_⟩
  obtain ⟨φ, hφ, -⟩ := existsUnique_eval_eq hFq hGq U f₀
  exact ⟨φ, LinearMap.ext hφ⟩

theorem isCoherent_internalHom [IsLocallyNoetherian V] (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent)
    (hGc : G.IsCoherent) (hGq : G.IsQuasicoherent) : (internalHom F G).IsCoherent := by
  intro U
  haveI : IsNoetherianRing Γ(V, U.1) := IsLocallyNoetherian.component_noetherian U
  haveI := hFc U; haveI := hGc U
  haveI := isNoetherian_linearMap Γ(V, U.1) (F.obj U.1) (G.obj U.1)
  exact Module.Finite.of_injective (evalU U) (evalU_injective hFq hGq U)

section QC

variable (hFq : F.IsQuasicoherent) (hGq : G.IsQuasicoherent) (U : V.affineOpens) (f : Γ(V, U.1))

abbrev BasicAffineOpen : V.affineOpens := ⟨V.basicOpen f, U.2.basicOpen f⟩

noncomputable def evalD :
    letI := moduleOnBasicOpen F U.1 f; letI := moduleOnBasicOpen G U.1 f; letI := moduleOnBasicOpen (internalHom F G) U.1 f
    (internalHom F G).obj (V.basicOpen f) →ₗ[Γ(V, U.1)] (F.obj (V.basicOpen f) →ₗ[Γ(V, U.1)] G.obj (V.basicOpen f)) :=
  letI := moduleOnBasicOpen F U.1 f; letI := moduleOnBasicOpen G U.1 f; letI := moduleOnBasicOpen (internalHom F G) U.1 f
  { toFun := fun φ =>
      { toFun := φ.1 ⟨BasicAffineOpen U f, le_rfl⟩
        map_add' := map_add _
        map_smul' := fun a x => φ.2.1 ⟨BasicAffineOpen U f, le_rfl⟩ (algebraMap Γ(V, U.1) Γ(V, V.basicOpen f) a) x }
    map_add' := fun _ _ => LinearMap.ext fun _ => rfl
    map_smul' := fun a φ => by
      refine LinearMap.ext fun x => ?_
      show (V.presheaf.map (homOfLE (le_refl (V.basicOpen f))).op).hom (algebraMap Γ(V, U.1) Γ(V, V.basicOpen f) a) •
          φ.1 ⟨BasicAffineOpen U f, le_rfl⟩ x =
        algebraMap Γ(V, U.1) Γ(V, V.basicOpen f) a • φ.1 ⟨BasicAffineOpen U f, le_rfl⟩ x
      rw [sections_map_refl_apply] }

theorem evalD_apply (φ : (internalHom F G).obj (V.basicOpen f)) (x : F.obj (V.basicOpen f)) :
    letI := moduleOnBasicOpen F U.1 f; letI := moduleOnBasicOpen G U.1 f; letI := moduleOnBasicOpen (internalHom F G) U.1 f
    evalD U f φ x = φ.1 ⟨BasicAffineOpen U f, le_rfl⟩ x := rfl

include hFq hGq in
theorem evalD_bijective :
    letI := moduleOnBasicOpen F U.1 f; letI := moduleOnBasicOpen G U.1 f; letI := moduleOnBasicOpen (internalHom F G) U.1 f
    Function.Bijective (evalD (F := F) (G := G) U f) := by
  letI := moduleOnBasicOpen F U.1 f; letI := moduleOnBasicOpen G U.1 f; letI := moduleOnBasicOpen (internalHom F G) U.1 f
  haveI := isScalarTower_moduleOnBasicOpen F U.1 f; haveI := isScalarTower_moduleOnBasicOpen G U.1 f
  haveI : IsLocalization (Submonoid.powers f) Γ(V, V.basicOpen f) := U.2.isLocalization_basicOpen f
  refine ⟨fun φ ψ h => ?_, fun h => ?_⟩
  · rw [← sub_eq_zero]
    refine eq_zero_of_eval_eq_zero hFq hGq (BasicAffineOpen U f) _ fun x => ?_
    show φ.1 ⟨BasicAffineOpen U f, le_rfl⟩ x - ψ.1 ⟨BasicAffineOpen U f, le_rfl⟩ x = 0
    rw [sub_eq_zero]
    exact LinearMap.congr_fun h x
  · obtain ⟨φ, hφ, -⟩ := existsUnique_eval_eq hFq hGq (BasicAffineOpen U f)
      (h.extendScalarsOfIsLocalization (Submonoid.powers f) Γ(V, V.basicOpen f))
    exact ⟨φ, LinearMap.ext hφ⟩

include hFq hGq in

theorem evalD_res (φ : (internalHom F G).obj U.1) :
    letI := moduleOnBasicOpen F U.1 f; letI := moduleOnBasicOpen G U.1 f; letI := moduleOnBasicOpen (internalHom F G) U.1 f
    haveI := isLocalizedModule_restrictToBasicOpen F hFq U f; haveI := isLocalizedModule_restrictToBasicOpen G hGq U f
    evalD U f ((internalHom F G).res (V.basicOpen_le f) φ) =
      IsLocalizedModule.map (Submonoid.powers f) (restrictToBasicOpen F U.1 f) (restrictToBasicOpen G U.1 f) (evalU U φ) := by
  letI := moduleOnBasicOpen F U.1 f; letI := moduleOnBasicOpen G U.1 f; letI := moduleOnBasicOpen (internalHom F G) U.1 f
  haveI := isLocalizedModule_restrictToBasicOpen F hFq U f; haveI := isLocalizedModule_restrictToBasicOpen G hGq U f
  apply IsLocalizedModule.ext (Submonoid.powers f) (restrictToBasicOpen F U.1 f)
    (IsLocalizedModule.map_units (S := Submonoid.powers f) (restrictToBasicOpen G U.1 f))
  rw [IsLocalizedModule.map_comp]
  refine LinearMap.ext fun x => ?_
  show φ.1 ⟨BasicAffineOpen U f, V.basicOpen_le f⟩ (F.res (V.basicOpen_le f) x) = G.res (V.basicOpen_le f) (φ.1 ⟨U, le_rfl⟩ x)
  exact φ.2.2 ⟨BasicAffineOpen U f, V.basicOpen_le f⟩ ⟨U, le_rfl⟩ (V.basicOpen_le f) x

include hFq hGq in

theorem isLocalizedModule_res_internalHom [IsLocallyNoetherian V] (hFc : F.IsCoherent) :
    letI := moduleOnBasicOpen (internalHom F G) U.1 f
    IsLocalizedModule (Submonoid.powers f) (restrictToBasicOpen (internalHom F G) U.1 f) := by
  letI := moduleOnBasicOpen F U.1 f; letI := moduleOnBasicOpen G U.1 f; letI := moduleOnBasicOpen (internalHom F G) U.1 f
  haveI := isLocalizedModule_restrictToBasicOpen F hFq U f; haveI := isLocalizedModule_restrictToBasicOpen G hGq U f
  haveI : IsNoetherianRing Γ(V, U.1) := IsLocallyNoetherian.component_noetherian U
  haveI := hFc U
  haveI : Module.FinitePresentation Γ(V, U.1) (F.obj U.1) := Module.finitePresentation_of_finite _ _
  let e₁ : (internalHom F G).obj U.1 ≃ₗ[Γ(V, U.1)] (F.obj U.1 →ₗ[Γ(V, U.1)] G.obj U.1) :=
    LinearEquiv.ofBijective (evalU U) (evalU_bijective hFq hGq U)
  let e₂ : (internalHom F G).obj (V.basicOpen f) ≃ₗ[Γ(V, U.1)]
      (F.obj (V.basicOpen f) →ₗ[Γ(V, U.1)] G.obj (V.basicOpen f)) :=
    LinearEquiv.ofBijective (evalD U f) (evalD_bijective hFq hGq U f)
  let mapL := IsLocalizedModule.map (Submonoid.powers f) (restrictToBasicOpen F U.1 f) (restrictToBasicOpen G U.1 f)
  have h1 : IsLocalizedModule (Submonoid.powers f) (mapL ∘ₗ e₁.toLinearMap) :=
    IsLocalizedModule.of_linearEquiv_right (Submonoid.powers f) mapL e₁
  have h2 : IsLocalizedModule (Submonoid.powers f) (e₂.symm.toLinearMap ∘ₗ (mapL ∘ₗ e₁.toLinearMap)) :=
    IsLocalizedModule.of_linearEquiv (Submonoid.powers f) (mapL ∘ₗ e₁.toLinearMap) e₂.symm
  have hEq : restrictToBasicOpen (internalHom F G) U.1 f = e₂.symm.toLinearMap ∘ₗ (mapL ∘ₗ e₁.toLinearMap) := by
    refine LinearMap.ext fun φ => ?_
    show (internalHom F G).res (V.basicOpen_le f) φ = e₂.symm (mapL (e₁ φ))
    rw [eq_comm, LinearEquiv.symm_apply_eq]
    exact (evalD_res hFq hGq U f φ).symm
  rw [hEq]
  exact h2

end QC

theorem isQuasicoherent_internalHom [IsLocallyNoetherian V] (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent)
    (hGq : G.IsQuasicoherent) : (internalHom F G).IsQuasicoherent := fun U f =>
  qcAt_of_isLocalizedModule (internalHom F G) U f (isLocalizedModule_res_internalHom hFq hGq U f hFc)

end CoherentQuasicoherent

theorem main {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (CommRingCat.of R))
    [IsLocallyNoetherian V] (F G : OModulePresheaf π)
    (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent) (hGc : G.IsCoherent) (hGq : G.IsQuasicoherent) :
    (OModulePresheaf.internalHom F G).IsCoherent ∧ (OModulePresheaf.internalHom F G).IsQuasicoherent ∧
      ∀ (U : V.affineOpens) (f : F.obj U.1 →ₗ[Γ(V, U.1)] G.obj U.1),
        ∃! φ : (OModulePresheaf.internalHom F G).obj U.1, ∀ x : F.obj U.1, φ.1 ⟨U, le_rfl⟩ x = f x :=
  ⟨isCoherent_internalHom hFc hFq hGc hGq, isQuasicoherent_internalHom hFc hFq hGq,
    fun U f => existsUnique_eval_eq hFq hGq U f⟩

end InternalHomCohSol

theorem solution
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (CommRingCat.of R)) [IsLocallyNoetherian V]
    (F G : OModulePresheaf π)
    (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent) (hGc : G.IsCoherent) (hGq : G.IsQuasicoherent) :
    (AlgebraicGeometry.OModulePresheaf.internalHom F G).IsCoherent ∧
      (AlgebraicGeometry.OModulePresheaf.internalHom F G).IsQuasicoherent ∧
      ∀ (U : V.affineOpens) (f : F.obj U.1 →ₗ[Γ(V, U.1)] G.obj U.1),
        ∃! φ : (AlgebraicGeometry.OModulePresheaf.internalHom F G).obj U.1,
          ∀ x : F.obj U.1, φ.1 ⟨U, le_rfl⟩ x = f x :=
  InternalHomCohSol.main π F G hFc hFq hGc hGq
end S_AlgebraicGeometry_OModulePresheaf_isCoherent_internalHom_and_existsUnique_eval_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

theorem AlgebraicGeometry.OModulePresheaf.isCoherent_internalHom_and_existsUnique_eval_eq
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (CommRingCat.of R)) [IsLocallyNoetherian V]
    (F G : OModulePresheaf π)
    (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent) (hGc : G.IsCoherent) (hGq : G.IsQuasicoherent) :
    (internalHom F G).IsCoherent ∧ (internalHom F G).IsQuasicoherent ∧
      ∀ (U : V.affineOpens) (f : F.obj U.1 →ₗ[Γ(V, U.1)] G.obj U.1),
        ∃! φ : (internalHom F G).obj U.1, ∀ x : F.obj U.1, φ.1 ⟨U, le_rfl⟩ x = f x := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_isCoherent_internalHom_and_existsUnique_eval_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_internalHom_ext_of_apply_self_eq

set_option autoImplicit false

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

noncomputable section

namespace HomCohAux

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} {F G : OModulePresheaf π}

abbrev BasicOpenAffBelow (U : V.affineOpens) (f : Γ(V, U.1)) : OModulePresheaf.AffBelow U.1 :=
  ⟨⟨V.basicOpen f, U.2.basicOpen f⟩, V.basicOpen_le f⟩

lemma apply_basicOpen_eq (hFq : F.IsQuasicoherent) (U : V.affineOpens)
    (φ ψ : (OModulePresheaf.internalHom F G).obj U.1)
    (h : ∀ x : F.obj U.1, φ.1 ⟨U, le_rfl⟩ x = ψ.1 ⟨U, le_rfl⟩ x)
    (f : Γ(V, U.1)) (v : F.obj (V.basicOpen f)) :
    φ.1 (BasicOpenAffBelow U f) v = ψ.1 (BasicOpenAffBelow U f) v := by
  obtain ⟨N, y, hy⟩ := (hFq U f).1 v
  have hφ := φ.2.2 (BasicOpenAffBelow U f) ⟨U, le_rfl⟩ (V.basicOpen_le f) y
  have hψ := ψ.2.2 (BasicOpenAffBelow U f) ⟨U, le_rfl⟩ (V.basicOpen_le f) y
  change φ.1 (BasicOpenAffBelow U f) (F.res (V.basicOpen_le f) y) = G.res (V.basicOpen_le f) (φ.1 ⟨U, le_rfl⟩ y) at hφ
  change ψ.1 (BasicOpenAffBelow U f) (F.res (V.basicOpen_le f) y) = G.res (V.basicOpen_le f) (ψ.1 ⟨U, le_rfl⟩ y) at hψ
  rw [hy, φ.2.1 (BasicOpenAffBelow U f), h y] at hφ
  rw [hy, ψ.2.1 (BasicOpenAffBelow U f)] at hψ
  have hunit : IsUnit ((V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ N)) := by
    rw [map_pow]
    exact (RingedSpace.isUnit_res_basicOpen (X := V.toLocallyRingedSpace.toRingedSpace) f).pow N
  exact (hunit.smul_left_cancel).mp (hφ.trans hψ.symm)

lemma exists_finite_basicOpen_cover (U : V.affineOpens) (W : OModulePresheaf.AffBelow U.1) :
    ∃ (n : ℕ) (f : Fin n → Γ(V, U.1)),
      (∀ j, V.basicOpen (f j) ≤ W.1.1) ∧ W.1.1 ≤ ⨆ j, V.basicOpen (f j) := by
  classical

  have hpt : ∀ x : W.1.1, ∃ r : Γ(V, U.1), V.basicOpen r ≤ W.1.1 ∧ (x : V) ∈ V.basicOpen r :=
    fun x => U.2.exists_basicOpen_le x (W.2 x.2)
  choose r hrW hxr using hpt
  have hcov : (W.1.1 : Set V) ⊆ ⋃ x : W.1.1, (V.basicOpen (r x) : Set V) :=
    fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxr ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := W.1.2.isCompact.elim_finite_subcover (fun x : W.1.1 => (V.basicOpen (r x) : Set V))
    (fun x => (V.basicOpen (r x)).isOpen) hcov
  refine ⟨t.card, fun j => r (t.equivFin.symm j), fun j => hrW _, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht hy)
  obtain ⟨hxt, hyx⟩ := Set.mem_iUnion.mp hx
  refine Opens.mem_iSup.mpr ⟨t.equivFin ⟨x, hxt⟩, ?_⟩
  simpa using hyx

theorem internalHom_ext_of_apply_eq (hFq : F.IsQuasicoherent) (hGq : G.IsQuasicoherent) (U : V.affineOpens)
    (φ ψ : (OModulePresheaf.internalHom F G).obj U.1)
    (h : ∀ x : F.obj U.1, φ.1 ⟨U, le_rfl⟩ x = ψ.1 ⟨U, le_rfl⟩ x) : φ = ψ := by
  refine Subtype.ext (funext fun W => LinearMap.ext fun x => ?_)
  obtain ⟨n, f, hfW, hcov⟩ := exists_finite_basicOpen_cover U W

  let g : Fin n → Γ(V, W.1.1) := fun j => (V.presheaf.map (homOfLE W.2).op).hom (f j)
  have hg : ∀ j, V.basicOpen (g j) = V.basicOpen (f j) := fun j =>
    (V.basicOpen_res (f j) (homOfLE W.2).op).trans (inf_eq_right.mpr (hfW j))
  have hcov' : W.1.1 ≤ ⨆ j, V.basicOpen (g j) := by
    refine hcov.trans (iSup_le fun j => ?_)
    rw [← hg j]
    exact le_iSup (fun j => V.basicOpen (g j)) j
  rw [← sub_eq_zero]
  refine AlgebraicGeometry.OModulePresheaf.eq_zero_of_forall_res_basicOpen_eq_zero hGq W.1 g hcov' _ fun j => ?_

  have e1 : V.basicOpen (g j) ≤ V.basicOpen (f j) := (hg j).le
  rw [show G.res (V.basicOpen_le (g j)) = G.res e1 ∘ₗ G.res (hfW j) from G.res_comp e1 (hfW j),
    LinearMap.comp_apply, map_sub]
  have hφ := φ.2.2 (BasicOpenAffBelow U (f j)) W (hfW j) x
  have hψ := ψ.2.2 (BasicOpenAffBelow U (f j)) W (hfW j) x
  change φ.1 (BasicOpenAffBelow U (f j)) (F.res (hfW j) x) = G.res (hfW j) (φ.1 W x) at hφ
  change ψ.1 (BasicOpenAffBelow U (f j)) (F.res (hfW j) x) = G.res (hfW j) (ψ.1 W x) at hψ
  rw [← hφ, ← hψ, apply_basicOpen_eq hFq U φ ψ h (f j), sub_self, map_zero]

theorem internalHom_eval_unique (hFq : F.IsQuasicoherent) (hGq : G.IsQuasicoherent) (U : V.affineOpens)
    (f : F.obj U.1 →ₗ[Γ(V, U.1)] G.obj U.1)
    (φ ψ : (OModulePresheaf.internalHom F G).obj U.1)
    (hφ : ∀ x : F.obj U.1, φ.1 ⟨U, le_rfl⟩ x = f x) (hψ : ∀ x : F.obj U.1, ψ.1 ⟨U, le_rfl⟩ x = f x) :
    φ = ψ :=
  internalHom_ext_of_apply_eq hFq hGq U φ ψ fun x => (hφ x).trans (hψ x).symm

end HomCohAux

end

theorem solution
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} {F G : OModulePresheaf π}
    (hFq : F.IsQuasicoherent) (hGq : G.IsQuasicoherent) (U : V.affineOpens)
    (φ ψ : (OModulePresheaf.internalHom F G).obj U.1)
    (h : ∀ x : F.obj U.1, φ.1 ⟨U, le_rfl⟩ x = ψ.1 ⟨U, le_rfl⟩ x) : φ = ψ :=
  HomCohAux.internalHom_ext_of_apply_eq hFq hGq U φ ψ h
end S_AlgebraicGeometry_OModulePresheaf_internalHom_ext_of_apply_self_eq
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.internalHom_ext_of_apply_self_eq
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} {F G : OModulePresheaf π}
    (hFq : F.IsQuasicoherent) (hGq : G.IsQuasicoherent) (U : V.affineOpens)
    (φ ψ : (OModulePresheaf.internalHom F G).obj U.1)
    (h : ∀ x : F.obj U.1, φ.1 ⟨U, le_rfl⟩ x = ψ.1 ⟨U, le_rfl⟩ x) : φ = ψ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_internalHom_ext_of_apply_self_eq.solution
end
section
namespace FermatProofs.S_AdicCompletion_exists_linearMap_forall_val_apply_eq_mk_apply

set_option autoImplicit false

universe u

theorem solution
    {A : Type u} [CommRing A] (I : Ideal A)
    (M N : Type u) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] :
    ∃ θ : AdicCompletion I (M →ₗ[A] N) →ₗ[A] (M →ₗ[A] AdicCompletion I N),
      ∀ (x : AdicCompletion I (M →ₗ[A] N)) (n : ℕ) (g : M →ₗ[A] N),
        Submodule.Quotient.mk g = x.val n →
          ∀ m : M, (θ x m).val n = Submodule.Quotient.mk (g m) := by
  classical

  let β : ∀ n : ℕ, (M →ₗ[A] N) →ₗ[A] (M →ₗ[A] N ⧸ (I ^ n • ⊤ : Submodule A N)) :=
    fun n => LinearMap.compRight A (Submodule.mkQ (I ^ n • ⊤ : Submodule A N))
  have hβ : ∀ n : ℕ, (I ^ n • ⊤ : Submodule A (M →ₗ[A] N)) ≤ LinearMap.ker (β n) := by
    intro n
    refine Submodule.smul_le.mpr fun a ha g _ => ?_
    rw [LinearMap.mem_ker]
    ext m
    simp only [β, LinearMap.compRight_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      Submodule.mkQ_apply, LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha Submodule.mem_top)
  let α : ∀ n : ℕ, (M →ₗ[A] N) ⧸ (I ^ n • ⊤ : Submodule A (M →ₗ[A] N)) →ₗ[A]
      (M →ₗ[A] N ⧸ (I ^ n • ⊤ : Submodule A N)) :=
    fun n => (I ^ n • ⊤ : Submodule A (M →ₗ[A] N)).liftQ (β n) (hβ n)
  have hα : ∀ (n : ℕ) (g : M →ₗ[A] N) (m : M),
      α n (Submodule.Quotient.mk g) m = Submodule.Quotient.mk (g m) := by
    intro n g m
    simp only [α, Submodule.liftQ_apply, β, LinearMap.compRight_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply]

  have hcompat : ∀ (x : AdicCompletion I (M →ₗ[A] N)) {m n : ℕ} (hle : m ≤ n),
      AdicCompletion.transitionMap I N hle ∘ₗ α n (x.val n) = α m (x.val m) := by
    intro x m n hle
    obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    have hm : x.val m = Submodule.Quotient.mk g := by
      rw [← x.property hle, ← hg]
      exact Submodule.factor_mk _ g
    ext v
    rw [LinearMap.comp_apply, ← hg, hm, hα, hα]
    exact Submodule.factor_mk _ (g v)

  let θfun : AdicCompletion I (M →ₗ[A] N) → (M →ₗ[A] AdicCompletion I N) :=
    fun x => AdicCompletion.lift I (fun n => α n (x.val n)) (fun hle => hcompat x hle)
  have hθfun : ∀ (x : AdicCompletion I (M →ₗ[A] N)) (m : M) (n : ℕ),
      (θfun x m).val n = α n (x.val n) m := fun x m n => rfl
  refine ⟨{ toFun := θfun, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro x y
    refine LinearMap.ext fun m => AdicCompletion.ext fun n => ?_
    simp only [hθfun, LinearMap.add_apply, AdicCompletion.val_add_apply, LinearMap.map_add]
  · intro a x
    refine LinearMap.ext fun m => AdicCompletion.ext fun n => ?_
    simp only [hθfun, RingHom.id_apply, LinearMap.smul_apply, AdicCompletion.val_smul_apply,
      LinearMap.map_smul]
  · intro x n g hg m
    show (θfun x m).val n = _
    rw [hθfun, ← hg, hα]
end S_AdicCompletion_exists_linearMap_forall_val_apply_eq_mk_apply
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem AdicCompletion.exists_linearMap_forall_val_apply_eq_mk_apply
    {A : Type u} [CommRing A] (I : Ideal A)
    (M N : Type u) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] :
    ∃ θ : AdicCompletion I (M →ₗ[A] N) →ₗ[A] (M →ₗ[A] AdicCompletion I N),
      ∀ (x : AdicCompletion I (M →ₗ[A] N)) (n : ℕ) (g : M →ₗ[A] N),
        Submodule.Quotient.mk g = x.val n →
          ∀ m : M, (θ x m).val n = Submodule.Quotient.mk (g m) := by p2m_exact_reverting @_root_.FermatProofs.S_AdicCompletion_exists_linearMap_forall_val_apply_eq_mk_apply.solution
end
section
namespace FermatProofs.S_AdicCompletion_bijective_of_forall_val_apply_eq_mk_apply

set_option autoImplicit false

universe u

theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Finite A M] [Module.Finite A N]
    (θ : AdicCompletion I (M →ₗ[A] N) →ₗ[A] (M →ₗ[A] AdicCompletion I N))
    (hθ : ∀ (x : AdicCompletion I (M →ₗ[A] N)) (n : ℕ) (g : M →ₗ[A] N),
      Submodule.Quotient.mk g = x.val n →
        ∀ m : M, (θ x m).val n = Submodule.Quotient.mk (g m)) :
    Function.Bijective θ := by
  classical

  let ev : M → ((M →ₗ[A] N) →ₗ[A] N) := fun m =>
    { toFun := fun g => g m, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have ev_apply : ∀ (m : M) (g : M →ₗ[A] N), ev m g = g m := fun _ _ => rfl

  have hev : ∀ (x : AdicCompletion I (M →ₗ[A] N)) (m : M),
      θ x m = AdicCompletion.map I (ev m) x := by
    intro x m
    refine AdicCompletion.ext fun n => ?_
    obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    rw [hθ x n g hg m, AdicCompletion.map_val_apply, ← hg, LinearMap.reduceModIdeal_apply, ev_apply]

  obtain ⟨s, f, hf⟩ := Module.Finite.exists_fin (R := A) (M := M)
  let p : (Fin s → A) →ₗ[A] M := Fintype.linearCombination A f
  have p_apply : ∀ c : Fin s → A, p c = ∑ i, c i • f i := fun c => Fintype.linearCombination_apply A f c
  have hp : Function.Surjective p := by
    intro m
    have hm : m ∈ Submodule.span A (Set.range f) := by rw [hf]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hm
    exact ⟨c, by rw [p_apply, hc]⟩
  have p_single : ∀ i : Fin s, p (Pi.single i 1) = f i := fun i => by
    rw [show p (Pi.single i 1) = Fintype.linearCombination A f (Pi.single i 1) from rfl,
      Fintype.linearCombination_apply_single, one_smul]

  let j : (M →ₗ[A] N) →ₗ[A] (Fin s → N) := LinearMap.pi fun i => ev (f i)
  have j_apply : ∀ (g : M →ₗ[A] N) (i : Fin s), j g i = g (f i) := fun _ _ => rfl
  have proj_comp_j : ∀ i : Fin s, LinearMap.proj i ∘ₗ j = ev (f i) := fun i => rfl
  have hj : Function.Injective j := by
    intro g g' h
    refine LinearMap.ext_on_range hf fun i => ?_
    rw [← j_apply, ← j_apply, h]

  obtain ⟨r, k, hk⟩ := Module.Finite.exists_fin (R := A) (M := ↥(LinearMap.ker p))

  let dc : Fin r → ((Fin s → N) →ₗ[A] N) := fun t => ∑ i, (k t : Fin s → A) i • LinearMap.proj i
  have dc_apply : ∀ (t : Fin r) (y : Fin s → N), dc t y = ∑ i, (k t : Fin s → A) i • y i := by
    intro t y
    simp only [dc, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply]
  let d : (Fin s → N) →ₗ[A] (Fin r → N) := LinearMap.pi dc
  have proj_comp_d : ∀ t : Fin r, LinearMap.proj t ∘ₗ d = dc t := fun t => rfl

  have hdj : ∀ g : M →ₗ[A] N, d (j g) = 0 := by
    intro g
    funext t
    show dc t (j g) = 0
    rw [dc_apply]
    simp only [j_apply]
    rw [← show g (p (k t : Fin s → A)) = ∑ i, (k t : Fin s → A) i • g (f i) by
      rw [p_apply, map_sum]; simp only [map_smul]]
    rw [LinearMap.mem_ker.mp (k t).2, map_zero]
  have hker_d : ∀ y : Fin s → N, d y = 0 → ∃ g : M →ₗ[A] N, j g = y := by
    intro y hy
    let yt : (Fin s → A) →ₗ[A] N := Fintype.linearCombination A y
    have yt_apply : ∀ c, yt c = ∑ i, c i • y i := fun c => Fintype.linearCombination_apply A y c
    have hK : LinearMap.ker p ≤ LinearMap.ker yt := by
      intro κ hκ
      have hκ' : (⟨κ, hκ⟩ : ↥(LinearMap.ker p)) ∈ Submodule.span A (Set.range k) := by
        rw [hk]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hκ'
      have hκc : κ = ∑ t, c t • (k t : Fin s → A) := by
        have := congrArg (fun z : ↥(LinearMap.ker p) => (z : Fin s → A)) hc
        simpa using this.symm
      rw [LinearMap.mem_ker, hκc, map_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [map_smul, yt_apply, ← dc_apply]
      have : dc t y = d y t := rfl
      rw [this, hy, Pi.zero_apply, smul_zero]
    let g : M →ₗ[A] N :=
      (LinearMap.ker p).liftQ yt hK ∘ₗ (p.quotKerEquivOfSurjective hp).symm.toLinearMap
    have g_p : ∀ c, g (p c) = yt c := by
      intro c
      show (LinearMap.ker p).liftQ yt hK ((p.quotKerEquivOfSurjective hp).symm (p c)) = yt c
      rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
    refine ⟨g, funext fun i => ?_⟩
    rw [j_apply, ← p_single, g_p, yt_apply]
    simp [Pi.single_apply]
  let dR : (Fin s → N) →ₗ[A] ↥(LinearMap.range d) := d.rangeRestrict
  have hdR : Function.Surjective dR := LinearMap.surjective_rangeRestrict d
  have sub_comp_dR : (LinearMap.range d).subtype ∘ₗ dR = d := LinearMap.ext fun _ => rfl
  have hexact : Function.Exact j dR := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
    refine le_antisymm (fun y hy => ?_) ?_
    · obtain ⟨g, hg⟩ := hker_d y hy
      exact ⟨g, hg⟩
    · rintro _ ⟨g, rfl⟩
      exact hdj g

  have map_dc : ∀ (t : Fin r) (y : AdicCompletion I (Fin s → N)),
      AdicCompletion.map I (dc t) y = ∑ i, (k t : Fin s → A) i • AdicCompletion.map I (LinearMap.proj i) y := by
    intro t y
    refine AdicCompletion.ext fun n => ?_
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
    rw [AdicCompletion.map_val_apply, ← hw, LinearMap.reduceModIdeal_apply, dc_apply,
      AdicCompletion.val_sum_apply]
    simp only [AdicCompletion.val_smul_apply, AdicCompletion.map_val_apply, ← hw,
      LinearMap.reduceModIdeal_apply, LinearMap.proj_apply]
    rw [← Submodule.mkQ_apply, map_sum]
    simp only [map_smul, Submodule.mkQ_apply]

  have pi_inj : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (y y' : AdicCompletion I (ι → N)),
      (∀ i, AdicCompletion.map I (LinearMap.proj i) y = AdicCompletion.map I (LinearMap.proj i) y') →
      y = y' := by
    intro ι _ _ y y' h
    apply (AdicCompletion.piEquivOfFintype I (fun _ : ι => N)).injective
    rw [AdicCompletion.piEquivOfFintype_apply, AdicCompletion.piEquivOfFintype_apply]
    funext i
    exact h i
  constructor
  ·
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply AdicCompletion.map_injective I hj
    rw [map_zero]
    refine pi_inj _ _ fun i => ?_
    rw [map_zero, AdicCompletion.map_comp_apply, proj_comp_j, ← hev, hx, LinearMap.zero_apply]
  ·
    intro F
    let z : Fin s → AdicCompletion I N := fun i => F (f i)
    let yh : AdicCompletion I (Fin s → N) := (AdicCompletion.piEquivOfFintype I (fun _ : Fin s => N)).symm z
    have hyh : ∀ i, AdicCompletion.map I (LinearMap.proj i) yh = F (f i) := by
      intro i
      have := (AdicCompletion.piEquivOfFintype I (fun _ : Fin s => N)).apply_symm_apply z
      rw [AdicCompletion.piEquivOfFintype_apply] at this
      exact congrFun this i
    have hd0 : AdicCompletion.map I d yh = 0 := by
      refine pi_inj _ _ fun t => ?_
      rw [map_zero, AdicCompletion.map_comp_apply, proj_comp_d, map_dc]
      simp only [hyh]
      rw [← show F (p (k t : Fin s → A)) = ∑ i, (k t : Fin s → A) i • F (f i) by
        rw [p_apply, map_sum]; simp only [map_smul]]
      rw [LinearMap.mem_ker.mp (k t).2, map_zero]
    have hdR0 : AdicCompletion.map I dR yh = 0 := by
      apply AdicCompletion.map_injective I (Submodule.injective_subtype (LinearMap.range d))
      rw [map_zero, AdicCompletion.map_comp_apply, sub_comp_dR, hd0]
    obtain ⟨x, hx⟩ := ((AdicCompletion.map_exact hj hexact hdR) yh).mp hdR0
    refine ⟨x, LinearMap.ext_on_range hf fun i => ?_⟩
    rw [hev, ← proj_comp_j, ← AdicCompletion.map_comp_apply, hx, hyh]
end S_AdicCompletion_bijective_of_forall_val_apply_eq_mk_apply
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem AdicCompletion.bijective_of_forall_val_apply_eq_mk_apply
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Finite A M] [Module.Finite A N]
    (θ : AdicCompletion I (M →ₗ[A] N) →ₗ[A] (M →ₗ[A] AdicCompletion I N))
    (hθ : ∀ (x : AdicCompletion I (M →ₗ[A] N)) (n : ℕ) (g : M →ₗ[A] N),
      Submodule.Quotient.mk g = x.val n →
        ∀ m : M, (θ x m).val n = Submodule.Quotient.mk (g m)) :
    Function.Bijective θ := by p2m_exact_reverting @_root_.FermatProofs.S_AdicCompletion_bijective_of_forall_val_apply_eq_mk_apply.solution
end
section
namespace FermatProofs.S_Module_Finite_existsUnique_forall_mkQ_comp_eq_of_forall_factor_comp_eq

set_option autoImplicit false

universe u

theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Finite A M] [Module.Finite A N]
    (ψ : ∀ n : ℕ, M →ₗ[A] N ⧸ (I ^ (n + 1) • (⊤ : Submodule A N)))
    (hψ : ∀ n : ℕ,
      Submodule.factor (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))) ∘ₗ ψ (n + 1) = ψ n) :
    ∃! Φ : ∀ n : ℕ, (M →ₗ[A] N) ⧸ (I ^ (n + 1) • (⊤ : Submodule A (M →ₗ[A] N))),
      (∀ n : ℕ, Submodule.factor (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))) (Φ (n + 1)) = Φ n) ∧
      (∀ (n : ℕ) (g : M →ₗ[A] N), Submodule.Quotient.mk g = Φ n →
        (Submodule.mkQ (I ^ (n + 1) • (⊤ : Submodule A N))) ∘ₗ g = ψ n) := by
  classical
  obtain ⟨θ, hθ⟩ := AdicCompletion.exists_linearMap_forall_val_apply_eq_mk_apply I M N
  have hbij := AdicCompletion.bijective_of_forall_val_apply_eq_mk_apply I θ hθ

  have hsubN : ∀ a b : N ⧸ (I ^ 0 • (⊤ : Submodule A N)), a = b := by
    intro a b
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact Submodule.mem_top
  have hsubH : ∀ a b : (M →ₗ[A] N) ⧸ (I ^ 0 • (⊤ : Submodule A (M →ₗ[A] N))), a = b := by
    intro a b
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact Submodule.mem_top
  have antiN : Antitone fun n : ℕ => (I ^ n • ⊤ : Submodule A N) :=
    fun _ _ h => Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  have antiH : Antitone fun n : ℕ => (I ^ n • ⊤ : Submodule A (M →ₗ[A] N)) :=
    fun _ _ h => Submodule.smul_mono_left (Ideal.pow_le_pow_right h)

  let ψ' : ∀ n : ℕ, M →ₗ[A] N ⧸ (I ^ n • (⊤ : Submodule A N)) := fun n =>
    match n with
    | 0 => 0
    | n + 1 => ψ n
  have hψ'v : ∀ (v : M) {m n : ℕ} (hle : m ≤ n),
      AdicCompletion.transitionMap I N hle (ψ' n v) = ψ' m v := by
    intro v m n hle
    refine (Submodule.eq_factor_of_eq_factor_succ antiN (fun n => ψ' n v) (fun m => ?_) hle).symm
    cases m with
    | zero => exact hsubN _ _
    | succ m => exact (LinearMap.congr_fun (hψ m) v).symm
  have hψ' : ∀ {m n : ℕ} (hle : m ≤ n), AdicCompletion.transitionMap I N hle ∘ₗ ψ' n = ψ' m :=
    fun hle => LinearMap.ext fun v => hψ'v v hle
  let Ψ : M →ₗ[A] AdicCompletion I N := AdicCompletion.lift I ψ' hψ'
  have hΨ : ∀ (v : M) (n : ℕ), (Ψ v).val (n + 1) = ψ n v := fun v n => rfl
  obtain ⟨x, hx⟩ := hbij.2 Ψ
  refine ⟨fun n => x.val (n + 1), ⟨fun n => x.property (Nat.le_succ (n + 1)), ?_⟩, ?_⟩
  · intro n g hg
    ext v
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, ← hθ x (n + 1) g hg v, hx, hΨ]
  · rintro Φ' ⟨hc', hcl'⟩

    let Φ'' : ∀ n : ℕ, (M →ₗ[A] N) ⧸ (I ^ n • (⊤ : Submodule A (M →ₗ[A] N))) := fun n =>
      match n with
      | 0 => 0
      | n + 1 => Φ' n
    have hΦ'' : ∀ {m n : ℕ} (hle : m ≤ n),
        AdicCompletion.transitionMap I (M →ₗ[A] N) hle (Φ'' n) = Φ'' m := by
      intro m n hle
      refine (Submodule.eq_factor_of_eq_factor_succ antiH Φ'' (fun m => ?_) hle).symm
      cases m with
      | zero => exact hsubH _ _
      | succ m => exact (hc' m).symm
    let x' : AdicCompletion I (M →ₗ[A] N) := ⟨Φ'', fun hle => hΦ'' hle⟩
    have hx' : θ x' = Ψ := by
      refine LinearMap.ext fun v => AdicCompletion.ext fun n => ?_
      cases n with
      | zero => exact hsubN _ _
      | succ n =>
        obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ (Φ' n)
        rw [hθ x' (n + 1) g hg v, hΨ, ← hcl' n g hg, LinearMap.comp_apply, Submodule.mkQ_apply]
    have hxx : x' = x := hbij.1 (hx'.trans hx.symm)
    funext n
    show x'.val (n + 1) = x.val (n + 1)
    rw [hxx]
end S_Module_Finite_existsUnique_forall_mkQ_comp_eq_of_forall_factor_comp_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem Module.Finite.existsUnique_forall_mkQ_comp_eq_of_forall_factor_comp_eq
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Finite A M] [Module.Finite A N]
    (ψ : ∀ n : ℕ, M →ₗ[A] N ⧸ (I ^ (n + 1) • (⊤ : Submodule A N)))
    (hψ : ∀ n : ℕ,
      Submodule.factor (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))) ∘ₗ ψ (n + 1) = ψ n) :
    ∃! Φ : ∀ n : ℕ, (M →ₗ[A] N) ⧸ (I ^ (n + 1) • (⊤ : Submodule A (M →ₗ[A] N))),
      (∀ n : ℕ, Submodule.factor (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))) (Φ (n + 1)) = Φ n) ∧
      (∀ (n : ℕ) (g : M →ₗ[A] N), Submodule.Quotient.mk g = Φ n →
        (Submodule.mkQ (I ^ (n + 1) • (⊤ : Submodule A N))) ∘ₗ g = ψ n) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Finite_existsUnique_forall_mkQ_comp_eq_of_forall_factor_comp_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_eq_zero_of_d_eq_zero_of_forall_mem_pow_smul_of_isProper

set_option autoImplicit false

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

noncomputable section

namespace FormalGAGASeparatedness

variable {A : Type u} [CommRing A] {P : Scheme.{u}} {q : P ⟶ Spec (CommRingCat.of A)}
variable (F : OModulePresheaf q) (K : P.OrderedAffineCover)

scoped instance instSubsingletonFinHAddNatOfNat : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
scoped instance instUniqueFinHAddNatOfNat : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))

lemma inter_zero (s : K.Idx 0) : K.inter s = K.U (s.1 0) := by
  simp only [Scheme.OrderedAffineCover.inter]
  exact iInf_unique (f := fun j : Fin (0 + 1) => K.U (s.1 j))

lemma isAffineOpen_inter_zero (s : K.Idx 0) : IsAffineOpen (K.inter s) := by
  rw [inter_zero]; exact K.isAffineOpen _

def vertex (i : K.ι) : K.Idx 0 := ⟨fun _ => i, fun a b h => absurd h (by simp [Subsingleton.elim a b])⟩

lemma idx_zero_ext₂ {s t : K.Idx 0} (h : s.1 0 = t.1 0) : s = t := by
  apply Subtype.ext; funext k
  rw [Subsingleton.elim k 0]; exact h

def edge (i j : K.ι) (hij : i < j) : K.Idx 1 :=
  ⟨![i, j], Fin.strictMono_iff_lt_succ.mpr fun k => by fin_cases k; simpa using hij⟩

lemma face_edge_zero (i j : K.ι) (hij : i < j) : K.face (edge K i j hij) 0 = vertex K j := by
  apply idx_zero_ext₂; simp [Scheme.OrderedAffineCover.face_val, edge, vertex]

lemma face_edge_one (i j : K.ι) (hij : i < j) : K.face (edge K i j hij) 1 = vertex K i := by
  apply idx_zero_ext₂
  simp only [Scheme.OrderedAffineCover.face_val, edge, vertex, Function.comp_apply]
  rfl

lemma eq_vertex (s : K.Idx 0) : s = vertex K (s.1 0) := idx_zero_ext₂ K rfl

lemma exists_edge {s t : K.Idx 0} (hst : s ≠ t) :
    ∃ σ : K.Idx 1, (K.face σ 0 = t ∧ K.face σ 1 = s) ∨ (K.face σ 0 = s ∧ K.face σ 1 = t) := by
  have hij : s.1 0 ≠ t.1 0 := fun h => hst (idx_zero_ext₂ K h)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨edge K _ _ h, Or.inl ⟨(face_edge_zero K _ _ h).trans (eq_vertex K t).symm,
      (face_edge_one K _ _ h).trans (eq_vertex K s).symm⟩⟩
  · exact ⟨edge K _ _ h, Or.inr ⟨(face_edge_zero K _ _ h).trans (eq_vertex K s).symm,
      (face_edge_one K _ _ h).trans (eq_vertex K t).symm⟩⟩

lemma inter_face_inf_le (σ : K.Idx 1) :
    K.inter (K.face σ 0) ⊓ K.inter (K.face σ 1) ≤ K.inter σ := by
  refine le_iInf fun k => ?_
  fin_cases k
  · refine inf_le_right.trans ((K.inter_le (K.face σ 1) 0).trans (le_of_eq ?_))
    simp [Scheme.OrderedAffineCover.face_val]
  · refine inf_le_left.trans ((K.inter_le (K.face σ 0) 0).trans (le_of_eq ?_))
    simp [Scheme.OrderedAffineCover.face_val]

lemma res_congr_idx {s₁ s₂ : K.Idx 0} (e : s₁ = s₂) {W : P.Opens} (h₁ : W ≤ K.inter s₁)
    (h₂ : W ≤ K.inter s₂) (z : F.cochain K 0) : F.res h₁ (z s₁) = F.res h₂ (z s₂) := by
  subst e; rfl

lemma res_face_eq_of_d_eq_zero (z : F.cochain K 0) (hz : F.d K 0 z = 0) (σ : K.Idx 1) :
    F.res (K.inter_le_inter_face σ 0) (z (K.face σ 0)) =
      F.res (K.inter_le_inter_face σ 1) (z (K.face σ 1)) := by
  have h := congrFun (congrArg (fun c : F.cochain K 1 => c) hz) σ
  simp only [Pi.zero_apply] at h
  rw [F.d_apply] at h
  rw [Fin.sum_univ_two] at h
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, one_smul] at h
  exact add_neg_eq_zero.mp h

lemma res_eq_res_of_d_eq_zero (z : F.cochain K 0) (hz : F.d K 0 z = 0) (s t : K.Idx 0)
    {W : P.Opens} (hs : W ≤ K.inter s) (ht : W ≤ K.inter t) :
    F.res hs (z s) = F.res ht (z t) := by
  by_cases hst : s = t
  · subst hst; rfl
  obtain ⟨σ, hσ⟩ := exists_edge K hst
  have key : ∀ (a b : K.Idx 0), K.face σ 0 = a → K.face σ 1 = b →
      ∀ (ha : W ≤ K.inter a) (hb : W ≤ K.inter b), F.res ha (z a) = F.res hb (z b) := by
    rintro a b rfl rfl ha hb
    have hW : W ≤ K.inter σ := (le_inf ha hb).trans (inter_face_inf_le K σ)
    rw [← F.res_res hW (K.inter_le_inter_face σ 0), ← F.res_res hW (K.inter_le_inter_face σ 1),
      res_face_eq_of_d_eq_zero F K z hz σ]
  rcases hσ with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact (key t s h0 h1 ht hs).symm
  · exact key s t h0 h1 hs ht

lemma mem_basicOpen_iff_notMem {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : U)
    (f : Γ(X, U)) : x.1 ∈ X.basicOpen f ↔ f ∉ (hU.primeIdealOf x).asIdeal := by
  rw [← PrimeSpectrum.mem_basicOpen, show PrimeSpectrum.basicOpen f =
    hU.fromSpec ⁻¹ᵁ X.basicOpen f from (hU.fromSpec_preimage_basicOpen f).symm]
  change _ ↔ hU.fromSpec (hU.primeIdealOf x) ∈ X.basicOpen f
  rw [hU.fromSpec_primeIdealOf]

lemma res_basicOpen_eq_zero_of_smul_eq_zero {U : P.Opens} (r : Γ(P, U)) (m : F.obj U)
    (h : r • m = 0) : F.res (P.basicOpen_le r) m = 0 := by
  have hu : IsUnit (P.presheaf.map (homOfLE (P.basicOpen_le r)).op r) :=
    RingedSpace.isUnit_res_basicOpen _ r
  have := congrArg (F.res (P.basicOpen_le r)) h
  rw [F.res_smul, map_zero] at this
  exact (hu.smul_left_cancel).mp (this.trans (smul_zero _).symm)

end FormalGAGASeparatedness
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_OModulePresheaf_eq_zero_of_d_eq_zero_of_forall_mem_pow_smul_of_isProper.FormalGAGASeparatedness"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_OModulePresheaf_eq_zero_of_d_eq_zero_of_forall_mem_pow_smul_of_isProper.FormalGAGASeparatedness"

open FormalGAGASeparatedness in
theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [IsAdicComplete I A]
    {P : Scheme.{u}} {q : P ⟶ Spec (CommRingCat.of A)} [IsProper q]
    (F : OModulePresheaf q) (hc : F.IsCoherent) (hq : F.IsQuasicoherent)
    (K : P.OrderedAffineCover) (z : F.cochain K 0) (hz : F.d K 0 z = 0)
    (h : ∀ (k : ℕ) (s : K.Idx 0), z s ∈ I ^ k • (⊤ : Submodule A (F.obj (K.inter s)))) :
    z = 0 := by
  classical
  have hLN : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian q

  letI alg : ∀ U : P.Opens, Algebra A Γ(P, U) := fun U => Scheme.TwoAffineOpenCover.algebraOfHom q U

  have step1 : ∀ s : K.Idx 0, ∃ r : Γ(P, K.inter s),
      r - 1 ∈ I.map (algebraMap A Γ(P, K.inter s)) ∧ r • z s = 0 := by
    intro s
    have hU := isAffineOpen_inter_zero K s
    haveI : IsNoetherianRing Γ(P, K.inter s) := hLN.component_noetherian ⟨_, hU⟩
    haveI : Module.Finite Γ(P, K.inter s) (F.obj (K.inter s)) := hc ⟨_, hU⟩
    set J : Ideal Γ(P, K.inter s) := I.map (algebraMap A Γ(P, K.inter s)) with hJ
    have hzJ : z s ∈ (⨅ i : ℕ, J ^ i • ⊤ : Submodule Γ(P, K.inter s) (F.obj (K.inter s))) := by
      refine (Submodule.mem_iInf _).mpr fun k => ?_
      have hle : (I ^ k • (⊤ : Submodule A (F.obj (K.inter s)))) ≤
          (J ^ k • (⊤ : Submodule Γ(P, K.inter s) (F.obj (K.inter s)))).restrictScalars A := by
        refine Submodule.smul_le.mpr fun a ha m _ => ?_
        rw [Submodule.restrictScalars_mem, ← algebraMap_smul Γ(P, K.inter s) a m]
        exact Submodule.smul_mem_smul (by rw [hJ, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha)
          Submodule.mem_top
      exact hle (h k s)
    obtain ⟨⟨r, hr⟩, hrz⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff J (z s)).mp hzJ
    refine ⟨1 - r, by simpa using J.neg_mem hr, ?_⟩
    rw [sub_smul, one_smul, hrz, sub_self]
  choose r hrJ hrz using step1

  let W : P.Opens := ⨆ t : K.Idx 0, ⨆ g : Γ(P, K.inter t),
    ⨆ (_ : F.res (P.basicOpen_le g) (z t) = 0), P.basicOpen g
  have memW : ∀ {x : P} (t : K.Idx 0) (g : Γ(P, K.inter t)),
      F.res (P.basicOpen_le g) (z t) = 0 → x ∈ P.basicOpen g → x ∈ W := by
    intro x t g hg hx
    refine Opens.mem_iSup.mpr ⟨t, Opens.mem_iSup.mpr ⟨g, Opens.mem_iSup.mpr ⟨hg, hx⟩⟩⟩

  have step3 : ∀ x : P, I ≤ (q x).asIdeal → x ∈ W := by
    intro x hxI
    obtain ⟨i, hxi⟩ : ∃ i, x ∈ K.U i := by
      have : x ∈ (⨆ i, K.U i) := by rw [K.iSup_eq_top]; trivial
      exact Opens.mem_iSup.mp this
    let s : K.Idx 0 := vertex K i
    have hxs : x ∈ K.inter s := by rw [inter_zero]; exact hxi
    have hU := isAffineOpen_inter_zero K s
    refine memW s (r s) (res_basicOpen_eq_zero_of_smul_eq_zero F (r s) (z s) (hrz s)) ?_
    rw [mem_basicOpen_iff_notMem hU ⟨x, hxs⟩]
    intro hrmem

    have hJle : I.map (algebraMap A Γ(P, K.inter s)) ≤ (hU.primeIdealOf ⟨x, hxs⟩).asIdeal := by
      refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
      have hax : a ∈ (q x).asIdeal := hxI ha

      have htop : IsAffineOpen (⊤ : (Spec (CommRingCat.of A)).Opens) := isAffineOpen_top _
      have hcomap := IsAffineOpen.comap_primeIdealOf_appLE (f := q) (x := x) ⊤ htop (K.inter s) hU
        le_top hxs
      have hqx : q x ∉ (Spec (CommRingCat.of A)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by
        rw [basicOpen_eq_of_affine]
        exact fun hh => (PrimeSpectrum.mem_basicOpen _ _).mp hh hax
      rw [mem_basicOpen_iff_notMem htop ⟨q x, trivial⟩, not_not, ← hcomap] at hqx
      exact hqx
    have h1 : (r s - 1) ∈ (hU.primeIdealOf ⟨x, hxs⟩).asIdeal := hJle (hrJ s)
    have : (1 : Γ(P, K.inter s)) ∈ (hU.primeIdealOf ⟨x, hxs⟩).asIdeal := by
      simpa using Ideal.sub_mem _ hrmem h1
    exact (hU.primeIdealOf ⟨x, hxs⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)

  have step4 : W = ⊤ := by
    let Z : Set P := (W : Set P)ᶜ
    have hZ : IsClosed Z := W.isOpen.isClosed_compl
    have hqZ : IsClosed (q.base '' Z) := q.isClosedMap _ hZ
    let J' : Ideal A := PrimeSpectrum.vanishingIdeal (q.base '' Z)
    have hJ'Z : PrimeSpectrum.zeroLocus (J' : Set A) = q.base '' Z := by
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
      exact hqZ.closure_eq
    have hsup : J' ⊔ I = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
      let y : PrimeSpectrum A := ⟨m, hm.isPrime⟩
      have hyZ : y ∈ q.base '' Z := by
        rw [← hJ'Z]; exact fun a ha => hle (Ideal.mem_sup_left ha)
      obtain ⟨x, hxZ, hxy⟩ := hyZ
      have hxW : x ∈ W := step3 x (fun a ha => by
        change a ∈ (q.base x).asIdeal
        rw [hxy]; exact hle (Ideal.mem_sup_right ha))
      exact hxZ hxW
    obtain ⟨j, hj, i, hi, hji⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hsup)
    have hju : IsUnit j := by
      refine Ideal.isUnit_of_sub_one_mem_jacobson_bot j ?_
      have : j - 1 = -i := by rw [← hji]; ring
      rw [this]
      exact Submodule.neg_mem _ (IsAdicComplete.le_jacobson_bot I hi)
    have hJ'top : J' = ⊤ := Ideal.eq_top_of_isUnit_mem _ hj hju
    have hZe : q.base '' Z = ∅ := by
      rw [← hJ'Z, hJ'top]
      exact PrimeSpectrum.zeroLocus_empty_of_one_mem (Submodule.mem_top : (1 : A) ∈ (⊤ : Ideal A))
    have : Z = ∅ := Set.image_eq_empty.mp hZe
    apply Opens.ext
    simpa [Z, Set.compl_empty_iff] using this

  funext s
  have hU := isAffineOpen_inter_zero K s
  have hloc : ∀ x : K.inter s, ∃ f : Γ(P, K.inter s),
      x.1 ∈ P.basicOpen f ∧ F.res (P.basicOpen_le f) (z s) = 0 := by
    rintro ⟨x, hxs⟩
    have hxW : x ∈ W := by rw [step4]; trivial
    obtain ⟨t, hxt⟩ := Opens.mem_iSup.mp hxW
    obtain ⟨g, hxg⟩ := Opens.mem_iSup.mp hxt
    obtain ⟨hg, hxg⟩ := Opens.mem_iSup.mp hxg
    have hUt := isAffineOpen_inter_zero K t
    obtain ⟨f, g', hfg, hxf⟩ := exists_basicOpen_le_affine_inter hU (hUt.basicOpen g) x ⟨hxs, hxg⟩
    refine ⟨f, hxf, ?_⟩
    have hfg' : P.basicOpen f ≤ P.basicOpen g := hfg ▸ P.basicOpen_le g'
    have hft : P.basicOpen f ≤ K.inter t := hfg'.trans (P.basicOpen_le g)
    rw [res_eq_res_of_d_eq_zero F K z hz s t (P.basicOpen_le f) hft,
      ← F.res_res hfg' (P.basicOpen_le g), hg, map_zero]
  choose f hxf hfz using hloc
  obtain ⟨T, hT⟩ := hU.isCompact.elim_finite_subcover (fun x : K.inter s => (P.basicOpen (f x) : Set P))
    (fun x => (P.basicOpen (f x)).isOpen) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxf ⟨x, hx⟩⟩)
  have hcov : K.inter s ≤ ⨆ j : T, P.basicOpen (f j.1) := by
    intro x hx
    have := hT hx
    simp only [Set.mem_iUnion] at this
    obtain ⟨y, hyT, hy⟩ := this
    exact Opens.mem_iSup.mpr ⟨⟨y, hyT⟩, hy⟩
  exact AlgebraicGeometry.OModulePresheaf.eq_zero_of_forall_res_basicOpen_eq_zero hq ⟨_, hU⟩
    (fun j : T => f j.1) hcov (z s) (fun j => hfz j.1)
end S_AlgebraicGeometry_OModulePresheaf_eq_zero_of_d_eq_zero_of_forall_mem_pow_smul_of_isProper
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.eq_zero_of_d_eq_zero_of_forall_mem_pow_smul_of_isProper
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [IsAdicComplete I A]
    {P : Scheme.{u}} {q : P ⟶ Spec (CommRingCat.of A)} [IsProper q]
    (F : OModulePresheaf q) (hc : F.IsCoherent) (hq : F.IsQuasicoherent)
    (K : P.OrderedAffineCover) (z : F.cochain K 0) (hz : F.d K 0 z = 0)
    (h : ∀ (k : ℕ) (s : K.Idx 0), z s ∈ I ^ k • (⊤ : Submodule A (F.obj (K.inter s)))) :
    z = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_eq_zero_of_d_eq_zero_of_forall_mem_pow_smul_of_isProper.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_existsUnique_affHom_comp_eq_of_isAdicComplete_of_isProper
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero
attribute [-instance] ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

noncomputable section

namespace HomCompleteAux

p2m_open "AlgebraicGeometry.OModulePresheaf~ker~zero"

section Generic

variable {A : Type*} [CommRing A]

theorem map_mem_smul_top {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    (J : Ideal A) (g : M →ₗ[A] M') {x : M} (hx : x ∈ J • (⊤ : Submodule A M)) :
    g x ∈ J • (⊤ : Submodule A M') := by
  have h := Submodule.mem_map_of_mem (f := g) hx
  rw [Submodule.map_smul''] at h
  exact Submodule.smul_mono le_rfl le_top h

theorem mem_smul_top_iff_of_linearEquiv {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M']
    [Module A M'] (J : Ideal A) (e : M ≃ₗ[A] M') (x : M) :
    x ∈ J • (⊤ : Submodule A M) ↔ e x ∈ J • (⊤ : Submodule A M') := by
  constructor
  · intro hx
    exact map_mem_smul_top J e.toLinearMap hx
  · intro hx
    have h := map_mem_smul_top J e.symm.toLinearMap hx
    rwa [LinearEquiv.coe_coe, e.symm_apply_apply] at h

theorem pi_mem_smul_top {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module A (M i)] (J : Ideal A) (w : ∀ i, M i) (hw : ∀ i, w i ∈ J • (⊤ : Submodule A (M i))) :
    w ∈ J • (⊤ : Submodule A (∀ i, M i)) := by
  rw [← Finset.univ_sum_single w]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact map_mem_smul_top J (LinearMap.single A M i) (hw i)

theorem apply_mem_smul_top {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    (J : Ideal A) {w : ∀ i, M i} (hw : w ∈ J • (⊤ : Submodule A (∀ i, M i))) (i : ι) :
    w i ∈ J • (⊤ : Submodule A (M i)) :=
  map_mem_smul_top J (LinearMap.proj i) hw

theorem mem_smul_top_of_coe_mem {M : Type*} [AddCommGroup M] [Module A M] (J : Ideal A) (p : Submodule A M)
    (y : p) (hy : (y : M) ∈ J • p) : y ∈ J • (⊤ : Submodule A p) := by
  have h : (J • (⊤ : Submodule A p)).map p.subtype = J • p := by
    rw [Submodule.map_smul'', Submodule.map_subtype_top]
  rw [← h] at hy
  obtain ⟨y', hy', hyy⟩ := Submodule.mem_map.mp hy
  have : y' = y := Subtype.ext hyy
  exact this ▸ hy'

theorem coe_mem_of_mem_smul_top {M : Type*} [AddCommGroup M] [Module A M] (J : Ideal A) (p : Submodule A M)
    (y : p) (hy : y ∈ J • (⊤ : Submodule A p)) : (y : M) ∈ J • (⊤ : Submodule A M) :=
  map_mem_smul_top J p.subtype hy

theorem affHom_ext {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} {F G : OModulePresheaf π}
    (a b : AffHom F G) (h : ∀ (W : V.affineOpens) (x : F.obj W.1), a.app W x = b.app W x) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  have : a1 = b1 := funext fun W => LinearMap.ext (h W)
  subst this
  rfl

theorem d_zero_apply {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (H : OModulePresheaf π)
    (K : V.OrderedAffineCover) (c : H.cochain K 0) (t : K.Idx 1) :
    H.d K 0 c t = H.res (K.inter_le_inter_face t 0) (c (K.face t 0)) -
      H.res (K.inter_le_inter_face t 1) (c (K.face t 1)) := by
  rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, one_smul]
  rw [sub_eq_add_neg]

theorem d_zero_res_eq_zero {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
    (H : OModulePresheaf π) (K : V.OrderedAffineCover) (x : H.obj ⊤) :
    H.d K 0 (fun s => H.res (le_top : K.inter s ≤ ⊤) x) = 0 := by
  funext t
  rw [d_zero_apply]
  change H.res _ (H.res _ x) - H.res _ (H.res _ x) = 0
  rw [H.res_res, H.res_res, sub_self]

def coverOfCompact (X : Scheme.{u}) [CompactSpace X] : X.OrderedAffineCover :=
  let 𝒰 := X.affineCover.finiteSubcover
  { ι := 𝒰.I₀
    instFintype := inferInstance
    instLinearOrder := LinearOrder.lift' (Fintype.equivFin 𝒰.I₀) (Fintype.equivFin 𝒰.I₀).injective
    U := fun i => (𝒰.f i).opensRange
    isAffineOpen := fun i => isAffineOpen_opensRange (𝒰.f i)
    iSup_eq_top := 𝒰.iSup_opensRange }

end Generic

structure Sys {R : Type u} [CommRing R] (I : Ideal R) {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) where
  F : OModulePresheaf f
  G : OModulePresheaf f
  hFc : F.IsCoherent
  hFq : F.IsQuasicoherent
  hGc : G.IsCoherent
  hGq : G.IsQuasicoherent
  Gn : ℕ → OModulePresheaf f
  τ : ∀ n : ℕ, AffHom (Gn (n + 1)) (Gn n)
  ρ : ∀ n : ℕ, AffHom G (Gn n)
  hρs : ∀ (n : ℕ) (U : X.affineOpens), Function.Surjective ((ρ n).app U)
  hρk : ∀ (n : ℕ) (U : X.affineOpens), LinearMap.ker ((ρ n).app U) = I ^ (n + 1) • (⊤ : Submodule R (G.obj U.1))
  hρc : ∀ n : ℕ, (τ n).comp (ρ (n + 1)) = ρ n
  ψ : ∀ n : ℕ, AffHom F (Gn n)
  hψ : ∀ n : ℕ, (τ n).comp (ψ (n + 1)) = ψ n

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R} [IsAdicComplete I R]
  {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} [IsProper f]

abbrev A (U : X.affineOpens) : Type u := X.presheaf.obj (op U.1)

namespace Sys

theorem isLocallyNoetherian_of_sys (S : Sys I f) : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f

theorem noeth (S : Sys I f) (U : X.affineOpens) : IsNoetherianRing (A U) := by
  haveI := S.isLocallyNoetherian_of_sys
  exact IsLocallyNoetherian.component_noetherian U

theorem compactSpace (S : Sys I f) : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f

def K (S : Sys I f) : X.OrderedAffineCover :=
  haveI := S.compactSpace
  coverOfCompact X

def IU (S : Sys I f) (U : X.affineOpens) : Ideal (A U) :=
  I.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U.1 le_top).hom

end Sys

variable (S : Sys I f)

namespace Sys

abbrev H : OModulePresheaf f := internalHom S.F S.G

theorem H_coh_qc : S.H.IsCoherent ∧ S.H.IsQuasicoherent := by
  haveI := S.isLocallyNoetherian_of_sys
  have h := AlgebraicGeometry.OModulePresheaf.isCoherent_internalHom_and_existsUnique_eval_eq f S.F S.G S.hFc S.hFq
    S.hGc S.hGq
  exact ⟨h.1, h.2.1⟩

theorem hρc_app (n : ℕ) (U : X.affineOpens) (y : S.G.obj U.1) :
    (S.τ n).app U ((S.ρ (n + 1)).app U y) = (S.ρ n).app U y := by
  rw [← AffHom.comp_app, S.hρc n]

theorem hψ_app (n : ℕ) (U : X.affineOpens) (x : S.F.obj U.1) :
    (S.τ n).app U ((S.ψ (n + 1)).app U x) = (S.ψ n).app U x := by
  rw [← AffHom.comp_app, S.hψ n]

theorem smul_adicLevel_eq_zero_of_mem_pow (n : ℕ) (U : X.affineOpens) (i : R) (hi : i ∈ I ^ (n + 1)) (y : (S.Gn n).obj U.1) :
    i • y = 0 := by
  obtain ⟨g, rfl⟩ := S.hρs n U y
  rw [← map_smul, ← LinearMap.mem_ker, S.hρk n U]
  exact Submodule.smul_mem_smul hi Submodule.mem_top

theorem sections_smul_mem (M : OModulePresheaf f) (U : X.Opens) (J : Ideal R) (a : Γ(X, U)) {y : M.obj U}
    (hy : y ∈ J • (⊤ : Submodule R (M.obj U))) : a • y ∈ J • (⊤ : Submodule R (M.obj U)) := by
  induction hy using Submodule.smul_induction_on' with
  | smul i hi m hm =>
    rw [← smul_comm_sections M U i a m]
    exact Submodule.smul_mem_smul hi Submodule.mem_top
  | add x hx y hy h₁ h₂ =>
    rw [smul_add]
    exact Submodule.add_mem _ h₁ h₂

theorem isQuasicoherent_adicLevel (n : ℕ) : (S.Gn n).IsQuasicoherent := by
  intro U r

  let D : X.affineOpens := ⟨X.basicOpen r, U.2.basicOpen r⟩
  have hD : D.1 ≤ U.1 := X.basicOpen_le r
  let rr : ℕ → A D := fun N => (X.presheaf.map (homOfLE hD).op).hom (r ^ N)
  have hrr : ∀ N, rr N = (rr 1) ^ N := fun N => by simp only [rr, pow_one, map_pow]
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨g, rfl⟩ := S.hρs n D x
    obtain ⟨N, y, hy⟩ := (S.hGq U r).1 g
    refine ⟨N, (S.ρ n).app U y, ?_⟩
    have nat := (S.ρ n).naturality_apply (U := D) (U' := U) hD y
    change (S.Gn n).res hD ((S.ρ n).app U y) = rr N • (S.ρ n).app D g
    rw [← nat, hy, (S.ρ n).app_smul]
  · obtain ⟨g, rfl⟩ := S.hρs n U y

    have hker : S.G.res hD g ∈ I ^ (n + 1) • (⊤ : Submodule R (S.G.obj D.1)) := by
      rw [← S.hρk n D, LinearMap.mem_ker, (S.ρ n).naturality_apply (U := D) (U' := U) hD g]
      exact hy

    have key : ∀ x ∈ I ^ (n + 1) • (⊤ : Submodule R (S.G.obj D.1)), ∃ (N : ℕ) (y₀ : S.G.obj U.1),
        y₀ ∈ I ^ (n + 1) • (⊤ : Submodule R (S.G.obj U.1)) ∧ S.G.res hD y₀ = rr N • x := by
      intro x hx
      induction hx using Submodule.smul_induction_on' with
      | smul i hi m hm =>
        obtain ⟨N, y₁, hy₁⟩ := (S.hGq U r).1 m
        refine ⟨N, i • y₁, Submodule.smul_mem_smul hi Submodule.mem_top, ?_⟩
        rw [map_smul, hy₁, smul_comm_sections S.G D.1 i (rr N) m]
      | add x hx y hy h₁ h₂ =>
        obtain ⟨N₁, y₁, hy₁, e₁⟩ := h₁
        obtain ⟨N₂, y₂, hy₂, e₂⟩ := h₂
        refine ⟨N₁ + N₂, (r ^ N₂) • y₁ + (r ^ N₁) • y₂,
          Submodule.add_mem _ (sections_smul_mem S.G U.1 _ _ hy₁) (sections_smul_mem S.G U.1 _ _ hy₂), ?_⟩
        rw [map_add, S.G.res_smul, S.G.res_smul, e₁, e₂, smul_add]
        change rr N₂ • rr N₁ • x + rr N₁ • rr N₂ • y = rr (N₁ + N₂) • x + rr (N₁ + N₂) • y
        rw [hrr N₁, hrr N₂, hrr (N₁ + N₂), smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm N₂ N₁]
    obtain ⟨N, y₀, hy₀, e₀⟩ := key _ hker

    have hz : S.G.res hD ((r ^ N) • g - y₀) = 0 := by
      rw [map_sub, S.G.res_smul, e₀, sub_self]
    obtain ⟨N', hN'⟩ := (S.hGq U r).2 _ hz
    refine ⟨N' + N, ?_⟩
    rw [← (S.ρ n).app_smul, ← LinearMap.mem_ker, S.hρk n U]
    have e : (r ^ (N' + N)) • g = (r ^ N') • y₀ := by
      rw [smul_sub, smul_smul, ← pow_add, sub_eq_zero] at hN'
      exact hN'
    rw [e]
    exact sections_smul_mem S.G U.1 _ _ hy₀

section Local

variable (U : X.affineOpens)

theorem mem_localIdeal_pow_smul_top_iff (M : OModulePresheaf f) (k : ℕ) (x : M.obj U.1) :
    x ∈ S.IU U ^ k • (⊤ : Submodule (A U) (M.obj U.1)) ↔ x ∈ I ^ k • (⊤ : Submodule R (M.obj U.1)) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f U.1
  haveI := M.isScalarTower U.1
  have e : S.IU U = I.map (algebraMap R (A U)) := rfl
  rw [← Submodule.restrictScalars_mem R, e, ← Ideal.map_pow, Ideal.smul_restrictScalars,
    Submodule.restrictScalars_top]

abbrev HomU : Type u := S.F.obj U.1 →ₗ[A U] S.G.obj U.1

theorem res_refl_fun (a : A U) : (X.presheaf.map (homOfLE (le_refl U.1)).op).hom a = a := by
  rw [Subsingleton.elim (homOfLE (le_refl U.1)).op (𝟙 (op U.1)), X.presheaf.map_id]
  rfl

def internalHomEvalLinear : S.H.obj U.1 →ₗ[A U] S.HomU U where
  toFun φ :=
    { toFun := fun x => φ.1 ⟨U, le_rfl⟩ x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun a x => φ.2.1 ⟨U, le_rfl⟩ a x }
  map_add' φ ψ := rfl
  map_smul' a φ := by
    refine LinearMap.ext fun x => ?_
    change (a • φ).1 ⟨U, le_rfl⟩ x = a • φ.1 ⟨U, le_rfl⟩ x
    rw [internalHom_smul_apply]
    exact congrArg (· • φ.1 ⟨U, le_rfl⟩ x) (res_refl_fun U a)

theorem internalHomEvalLinear_apply (φ : S.H.obj U.1) (x : S.F.obj U.1) : S.internalHomEvalLinear U φ x = φ.1 ⟨U, le_rfl⟩ x := rfl

theorem internalHomEvalLinear_bijective : Function.Bijective (S.internalHomEvalLinear U) := by
  haveI := S.isLocallyNoetherian_of_sys
  constructor
  · intro φ ψ h
    exact AlgebraicGeometry.OModulePresheaf.internalHom_ext_of_apply_self_eq S.hFq S.hGq U φ ψ
      fun x => by rw [← internalHomEvalLinear_apply, ← internalHomEvalLinear_apply, h]
  · intro g
    obtain ⟨φ, hφ, -⟩ :=
      (AlgebraicGeometry.OModulePresheaf.isCoherent_internalHom_and_existsUnique_eval_eq f S.F S.G S.hFc S.hFq
        S.hGc S.hGq).2.2 U g
    exact ⟨φ, LinearMap.ext hφ⟩

def internalHomEvalEquiv : S.H.obj U.1 ≃ₗ[A U] S.HomU U := LinearEquiv.ofBijective (S.internalHomEvalLinear U) (S.internalHomEvalLinear_bijective U)

theorem internalHomEvalEquiv_apply (φ : S.H.obj U.1) (x : S.F.obj U.1) : S.internalHomEvalEquiv U φ x = φ.1 ⟨U, le_rfl⟩ x := rfl

theorem sub_mem_iff_internalHomEvalEquiv (k : ℕ) (φ φ' : S.H.obj U.1) :
    φ - φ' ∈ I ^ k • (⊤ : Submodule R (S.H.obj U.1)) ↔
      S.internalHomEvalEquiv U φ - S.internalHomEvalEquiv U φ' ∈ S.IU U ^ k • (⊤ : Submodule (A U) (S.HomU U)) := by
  rw [← S.mem_localIdeal_pow_smul_top_iff U S.H k, mem_smul_top_iff_of_linearEquiv _ (S.internalHomEvalEquiv U), map_sub]

abbrev PU (n : ℕ) : Submodule (A U) (S.G.obj U.1) := S.IU U ^ (n + 1) • ⊤

theorem PU_eq_ker_appSections (n : ℕ) : S.PU U n = LinearMap.ker ((S.ρ n).appSections U) := by
  ext x
  rw [S.mem_localIdeal_pow_smul_top_iff U S.G, LinearMap.mem_ker, AffHom.appSections_apply, ← LinearMap.mem_ker,
    S.hρk n U]

def eQ (n : ℕ) : (S.G.obj U.1 ⧸ S.PU U n) ≃ₗ[A U] (S.Gn n).obj U.1 :=
  (Submodule.quotEquivOfEq _ _ (S.PU_eq_ker_appSections U n)).trans
    (LinearMap.quotKerEquivOfSurjective ((S.ρ n).appSections U) (S.hρs n U))

theorem eQ_mk (n : ℕ) (y : S.G.obj U.1) : S.eQ U n (Submodule.Quotient.mk y) = (S.ρ n).app U y := by
  rw [eQ, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

theorem eQ_symm_apply (n : ℕ) (y : S.G.obj U.1) : (S.eQ U n).symm ((S.ρ n).app U y) = Submodule.Quotient.mk y := by
  rw [← eQ_mk, LinearEquiv.symm_apply_apply]

def psiT (n : ℕ) : S.F.obj U.1 →ₗ[A U] S.G.obj U.1 ⧸ S.PU U n :=
  (S.eQ U n).symm.toLinearMap ∘ₗ (S.ψ n).appSections U

theorem psiT_apply (n : ℕ) (x : S.F.obj U.1) : S.psiT U n x = (S.eQ U n).symm ((S.ψ n).app U x) := rfl

theorem PU_le (n : ℕ) : S.PU U (n + 1) ≤ S.PU U n :=
  show S.IU U ^ (n + 1 + 1) • (⊤ : Submodule (A U) (S.G.obj U.1)) ≤ S.IU U ^ (n + 1) • ⊤ from
    Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))

theorem factor_psiT (n : ℕ) : Submodule.factor (S.PU_le U n) ∘ₗ S.psiT U (n + 1) = S.psiT U n := by
  refine LinearMap.ext fun x => (S.eQ U n).injective ?_
  rw [LinearMap.comp_apply, psiT_apply, psiT_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨y, hy⟩ := S.hρs (n + 1) U ((S.ψ (n + 1)).app U x)
  rw [← hy, eQ_symm_apply, ← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply, eQ_mk,
    ← S.hρc_app, hy, S.hψ_app]

theorem mkQ_comp_eq_psiT_iff (n : ℕ) (g : S.HomU U) :
    Submodule.mkQ (S.PU U n) ∘ₗ g = S.psiT U n ↔ ∀ x : S.F.obj U.1, (S.ρ n).app U (g x) = (S.ψ n).app U x := by
  constructor
  · intro h x
    have hx := LinearMap.congr_fun h x
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, psiT_apply] at hx
    have := congrArg (S.eQ U n) hx
    rwa [eQ_mk, LinearEquiv.apply_symm_apply] at this
  · intro h
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, psiT_apply, ← h x, eQ_symm_apply]

theorem hal :
    ∃! Φ : ∀ n : ℕ, S.HomU U ⧸ (S.IU U ^ (n + 1) • (⊤ : Submodule (A U) (S.HomU U))),
      (∀ n : ℕ, Submodule.factor (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))))
        (Φ (n + 1)) = Φ n) ∧
      (∀ (n : ℕ) (g : S.HomU U), Submodule.Quotient.mk g = Φ n →
        (Submodule.mkQ (S.IU U ^ (n + 1) • (⊤ : Submodule (A U) (S.G.obj U.1)))) ∘ₗ g = S.psiT U n) := by
  haveI := S.noeth U
  haveI : Module.Finite (A U) (S.F.obj U.1) := S.hFc U
  haveI : Module.Finite (A U) (S.G.obj U.1) := S.hGc U
  exact Module.Finite.existsUnique_forall_mkQ_comp_eq_of_forall_factor_comp_eq (S.IU U) (S.psiT U)
    (S.factor_psiT U)

def Phi : ∀ n : ℕ, S.HomU U ⧸ (S.IU U ^ (n + 1) • (⊤ : Submodule (A U) (S.HomU U))) := (S.hal U).exists.choose

theorem factor_Phi_succ (n : ℕ) :
    Submodule.factor (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))) (S.Phi U (n + 1)) =
      S.Phi U n :=
  (S.hal U).exists.choose_spec.1 n

theorem Phi_alpha (n : ℕ) (g : S.HomU U) (hg : Submodule.Quotient.mk g = S.Phi U n) :
    ∀ x : S.F.obj U.1, (S.ρ n).app U (g x) = (S.ψ n).app U x :=
  (S.mkQ_comp_eq_psiT_iff U n g).mp ((S.hal U).exists.choose_spec.2 n g hg)

theorem Phi_unique (Φ' : ∀ n : ℕ, S.HomU U ⧸ (S.IU U ^ (n + 1) • (⊤ : Submodule (A U) (S.HomU U))))
    (h1 : ∀ n : ℕ, Submodule.factor (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))))
        (Φ' (n + 1)) = Φ' n)
    (h2 : ∀ (n : ℕ) (g : S.HomU U), Submodule.Quotient.mk g = Φ' n →
        ∀ x : S.F.obj U.1, (S.ρ n).app U (g x) = (S.ψ n).app U x) :
    Φ' = S.Phi U :=
  (S.hal U).unique ⟨h1, fun n g hg => (S.mkQ_comp_eq_psiT_iff U n g).mpr (h2 n g hg)⟩
    (S.hal U).exists.choose_spec

theorem classes_eq_Phi (h : ℕ → S.H.obj U.1)
    (hcomp : ∀ n : ℕ, h (n + 1) - h n ∈ I ^ (n + 1) • (⊤ : Submodule R (S.H.obj U.1)))
    (halpha : ∀ (n : ℕ) (x : S.F.obj U.1), (S.ρ n).app U ((h n).1 ⟨U, le_rfl⟩ x) = (S.ψ n).app U x) :
    (fun n => Submodule.Quotient.mk (S.internalHomEvalEquiv U (h n))) = S.Phi U := by
  refine S.Phi_unique U _ (fun n => ?_) (fun n g hg x => ?_)
  · change Submodule.factor _ (Submodule.mkQ _ (S.internalHomEvalEquiv U (h (n + 1)))) = Submodule.mkQ _ (S.internalHomEvalEquiv U (h n))
    rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact (S.sub_mem_iff_internalHomEvalEquiv U (n + 1) _ _).mp (hcomp n)
  ·
    have hg' : g - S.internalHomEvalEquiv U (h n) ∈ S.IU U ^ (n + 1) • (⊤ : Submodule (A U) (S.HomU U)) :=
      (Submodule.Quotient.eq _).mp hg
    have hgx : g x - (h n).1 ⟨U, le_rfl⟩ x ∈ I ^ (n + 1) • (⊤ : Submodule R (S.G.obj U.1)) := by
      rw [← S.mem_localIdeal_pow_smul_top_iff U S.G, ← internalHomEvalEquiv_apply, ← LinearMap.sub_apply]
      exact map_mem_smul_top _ (LinearMap.applyₗ x) hg'
    have hzero : (S.ρ n).app U (g x - (h n).1 ⟨U, le_rfl⟩ x) = 0 := by
      rw [← LinearMap.mem_ker, S.hρk n U]
      exact hgx
    rw [map_sub, sub_eq_zero] at hzero
    rw [hzero, halpha]

theorem alpha_of_class (n : ℕ) (h : S.H.obj U.1) (hh : Submodule.Quotient.mk (S.internalHomEvalEquiv U h) = S.Phi U n)
    (x : S.F.obj U.1) : (S.ρ n).app U (h.1 ⟨U, le_rfl⟩ x) = (S.ψ n).app U x :=
  S.Phi_alpha U n (S.internalHomEvalEquiv U h) hh x

def rep (n : ℕ) : S.H.obj U.1 :=
  (S.internalHomEvalEquiv U).symm (Submodule.Quotient.mk_surjective _ (S.Phi U n)).choose

theorem internalHomEvalEquiv_rep (n : ℕ) : S.internalHomEvalEquiv U (S.rep U n) = (Submodule.Quotient.mk_surjective _ (S.Phi U n)).choose :=
  LinearEquiv.apply_symm_apply _ _

theorem mk_internalHomEvalEquiv_rep (n : ℕ) : Submodule.Quotient.mk (S.internalHomEvalEquiv U (S.rep U n)) = S.Phi U n := by
  rw [internalHomEvalEquiv_rep]
  exact (Submodule.Quotient.mk_surjective _ (S.Phi U n)).choose_spec

theorem rep_alpha (n : ℕ) (x : S.F.obj U.1) : (S.ρ n).app U ((S.rep U n).1 ⟨U, le_rfl⟩ x) = (S.ψ n).app U x :=
  S.alpha_of_class U n (S.rep U n) (S.mk_internalHomEvalEquiv_rep U n) x

theorem rep_succ_sub_rep (n : ℕ) : S.rep U (n + 1) - S.rep U n ∈ I ^ (n + 1) • (⊤ : Submodule R (S.H.obj U.1)) := by
  rw [S.sub_mem_iff_internalHomEvalEquiv U, ← Submodule.Quotient.eq]
  have h := S.factor_Phi_succ U n
  rw [← mk_internalHomEvalEquiv_rep, ← mk_internalHomEvalEquiv_rep] at h
  change Submodule.factor _ (Submodule.mkQ _ (S.internalHomEvalEquiv U (S.rep U (n + 1)))) =
    Submodule.mkQ _ (S.internalHomEvalEquiv U (S.rep U n)) at h
  rw [Submodule.factor_mk] at h
  exact h

theorem rep_sub_rep_of_le {n m : ℕ} (hnm : n ≤ m) :
    S.rep U m - S.rep U n ∈ I ^ (n + 1) • (⊤ : Submodule R (S.H.obj U.1)) := by
  induction m, hnm using Nat.le_induction with
  | base => rw [sub_self]; exact Submodule.zero_mem _
  | succ m hnm ih =>
    have e : S.rep U (m + 1) - S.rep U n = (S.rep U (m + 1) - S.rep U m) + (S.rep U m - S.rep U n) := by abel
    rw [e]
    have hle : n + 1 ≤ m + 1 := by omega
    exact Submodule.add_mem _
      (Submodule.smul_mono_left (Ideal.pow_le_pow_right hle) (S.rep_succ_sub_rep U m)) ih

theorem sub_rep_mem_of_classes (h : ℕ → S.H.obj U.1)
    (hcomp : ∀ n : ℕ, h (n + 1) - h n ∈ I ^ (n + 1) • (⊤ : Submodule R (S.H.obj U.1)))
    (halpha : ∀ (n : ℕ) (x : S.F.obj U.1), (S.ρ n).app U ((h n).1 ⟨U, le_rfl⟩ x) = (S.ψ n).app U x) (n : ℕ) :
    h n - S.rep U n ∈ I ^ (n + 1) • (⊤ : Submodule R (S.H.obj U.1)) := by
  rw [S.sub_mem_iff_internalHomEvalEquiv U, ← Submodule.Quotient.eq, mk_internalHomEvalEquiv_rep]
  exact congrFun (S.classes_eq_Phi U h hcomp halpha) n

theorem alpha_of_sub_rep_mem (n : ℕ) (h : S.H.obj U.1)
    (hh : h - S.rep U n ∈ I ^ (n + 1) • (⊤ : Submodule R (S.H.obj U.1))) (x : S.F.obj U.1) :
    (S.ρ n).app U (h.1 ⟨U, le_rfl⟩ x) = (S.ψ n).app U x := by
  refine S.alpha_of_class U n h ?_ x
  rw [← mk_internalHomEvalEquiv_rep, Submodule.Quotient.eq]
  exact (S.sub_mem_iff_internalHomEvalEquiv U (n + 1) _ _).mp hh

end Local

def pushFam (n : ℕ) {U : X.Opens} (h : S.H.obj U) : (internalHom S.F (S.Gn n)).obj U :=
  ⟨fun W => (S.ρ n).app W.1 ∘ₗ h.1 W,
    ⟨fun W a x => by
      change (S.ρ n).app W.1 (h.1 W (a • x)) = a • (S.ρ n).app W.1 (h.1 W x)
      rw [h.2.1 W a x, (S.ρ n).app_smul],
    fun W W' hW x => by
      change (S.ρ n).app W.1 (h.1 W (S.F.res hW x)) = (S.Gn n).res hW ((S.ρ n).app W'.1 (h.1 W' x))
      rw [h.2.2 W W' hW x, (S.ρ n).naturality_apply (U := W.1) (U' := W'.1) hW]⟩⟩

theorem pushFam_apply (n : ℕ) {U : X.Opens} (h : S.H.obj U) (W : AffBelow U) (x : S.F.obj W.1.1) :
    (S.pushFam n h).1 W x = (S.ρ n).app W.1 (h.1 W x) := rfl

def psiFam (n : ℕ) (U : X.Opens) : (internalHom S.F (S.Gn n)).obj U :=
  (internalHom S.F (S.Gn n)).res (le_top : U ≤ ⊤) (internalHom.ofAffHom S.F (S.Gn n) (S.ψ n))

theorem psiFam_apply (n : ℕ) (U : X.Opens) (W : AffBelow U) (x : S.F.obj W.1.1) :
    (S.psiFam n U).1 W x = (S.ψ n).app W.1 x := rfl

theorem alpha_below (n : ℕ) (U : X.affineOpens) (h : S.H.obj U.1)
    (halpha : ∀ x : S.F.obj U.1, (S.ρ n).app U (h.1 ⟨U, le_rfl⟩ x) = (S.ψ n).app U x)
    (W : AffBelow U.1) (x : S.F.obj W.1.1) : (S.ρ n).app W.1 (h.1 W x) = (S.ψ n).app W.1 x := by
  have key : S.pushFam n h = S.psiFam n U.1 :=
    AlgebraicGeometry.OModulePresheaf.internalHom_ext_of_apply_self_eq S.hFq (S.isQuasicoherent_adicLevel n) U _ _
      fun x => halpha x
  have := congrArg (fun θ : (internalHom S.F (S.Gn n)).obj U.1 => θ.1 W x) key
  exact this

theorem res_rep_sub_rep_mem (U : X.affineOpens) (W : X.affineOpens) (hW : W.1 ≤ U.1) (n : ℕ) :
    S.H.res hW (S.rep U n) - S.rep W n ∈ I ^ (n + 1) • (⊤ : Submodule R (S.H.obj W.1)) := by
  refine S.sub_rep_mem_of_classes W (fun n => S.H.res hW (S.rep U n)) (fun n => ?_) (fun n x => ?_) n
  · rw [← map_sub]
    exact map_mem_smul_top _ (S.H.res hW) (S.rep_succ_sub_rep U n)
  · exact S.alpha_below n U (S.rep U n) (S.rep_alpha U n) ⟨W, hW⟩ x

theorem res_rep_sub_res_rep_mem (U U' W : X.affineOpens) (hW : W.1 ≤ U.1) (hW' : W.1 ≤ U'.1) (n : ℕ) :
    S.H.res hW (S.rep U n) - S.H.res hW' (S.rep U' n) ∈ I ^ (n + 1) • (⊤ : Submodule R (S.H.obj W.1)) := by
  have e : S.H.res hW (S.rep U n) - S.H.res hW' (S.rep U' n) =
      (S.H.res hW (S.rep U n) - S.rep W n) - (S.H.res hW' (S.rep U' n) - S.rep W n) := by abel
  rw [e]
  exact Submodule.sub_mem _ (S.res_rep_sub_rep_mem U W hW n) (S.res_rep_sub_rep_mem U' W hW' n)

abbrev Us {i : ℕ} (s : S.K.Idx i) : X.affineOpens := S.K.affineInter f s

def homCochain (n : ℕ) : S.H.cochain S.K 0 := fun s => S.rep (S.Us s) n

theorem d_homCochain_mem (n : ℕ) (t : S.K.Idx 1) :
    S.H.d S.K 0 (S.homCochain n) t ∈ I ^ (n + 1) • (⊤ : Submodule R (S.H.obj (S.K.inter t))) := by
  rw [d_zero_apply]
  exact S.res_rep_sub_res_rep_mem (S.Us (S.K.face t 0)) (S.Us (S.K.face t 1)) (S.Us t)
    (S.K.inter_le_inter_face t 0) (S.K.inter_le_inter_face t 1) n

theorem exists_cocycle (m : ℕ) :
    ∃ z : S.H.cochain S.K 0, S.H.d S.K 0 z = 0 ∧
      ∀ s : S.K.Idx 0, z s - S.rep (S.Us s) m ∈ I ^ (m + 1) • (⊤ : Submodule R (S.H.obj (S.K.inter s))) := by
  obtain ⟨c, hc⟩ := AlgebraicGeometry.OModulePresheaf.exists_d_eq_d_of_forall_d_mem_pow_smul_of_isProper I S.H
    S.H_coh_qc.1 S.H_coh_qc.2 S.K (m + 1)
  obtain ⟨w', hw'mem, hw'd⟩ := hc (S.homCochain (m + c)) fun t => by
    have e : m + 1 + c = m + c + 1 := by omega
    rw [e]
    exact S.d_homCochain_mem (m + c) t
  refine ⟨S.homCochain (m + c) - w', ?_, fun s => ?_⟩
  · rw [map_sub, hw'd, sub_self]
  · have e : (S.homCochain (m + c) - w') s - S.rep (S.Us s) m =
        (S.rep (S.Us s) (m + c) - S.rep (S.Us s) m) - w' s := by
      change (S.rep (S.Us s) (m + c) - w' s) - S.rep (S.Us s) m = _
      abel
    rw [e]
    exact Submodule.sub_mem _ (S.rep_sub_rep_of_le (S.Us s) (by omega)) (hw'mem s)

def zc (m : ℕ) : S.H.cochain S.K 0 := (S.exists_cocycle m).choose

theorem differential_levelCocycle_eq_zero (m : ℕ) : S.H.d S.K 0 (S.zc m) = 0 := (S.exists_cocycle m).choose_spec.1

theorem zc_sub_rep_mem_pow_smul_top (m : ℕ) (s : S.K.Idx 0) :
    S.zc m s - S.rep (S.Us s) m ∈ I ^ (m + 1) • (⊤ : Submodule R (S.H.obj (S.K.inter s))) :=
  (S.exists_cocycle m).choose_spec.2 s

theorem zc_mem_cech_H0 (m : ℕ) : S.zc m ∈ S.H.H0 S.K := LinearMap.mem_ker.mpr (S.differential_levelCocycle_eq_zero m)

theorem zc_succ_sub_zc_mem_H0_inf (m : ℕ) :
    S.zc (m + 1) - S.zc m ∈ S.H.H0 S.K ⊓ I ^ (m + 1) • (⊤ : Submodule R (S.H.cochain S.K 0)) := by
  refine ⟨Submodule.sub_mem _ (S.zc_mem_cech_H0 (m + 1)) (S.zc_mem_cech_H0 m), ?_⟩
  classical
  refine pi_mem_smul_top _ _ fun s => ?_
  have e : (S.zc (m + 1) - S.zc m) s = (S.zc (m + 1) s - S.rep (S.Us s) (m + 1)) +
      (S.rep (S.Us s) (m + 1) - S.rep (S.Us s) m) - (S.zc m s - S.rep (S.Us s) m) := by
    change S.zc (m + 1) s - S.zc m s = _
    abel
  rw [e]
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ (S.rep_succ_sub_rep (S.Us s) m)) (S.zc_sub_rep_mem_pow_smul_top m s)
  exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (S.zc_sub_rep_mem_pow_smul_top (m + 1) s)

def cAR (k : ℕ) : ℕ :=
  (AlgebraicGeometry.OModulePresheaf.exists_H0_inf_pow_smul_le_pow_smul_H0_of_isProper I f S.H S.H_coh_qc.1
    S.H_coh_qc.2 S.K k).choose

theorem H0_inf_pow_smul_top_le_artinRees (k : ℕ) :
    S.H.H0 S.K ⊓ I ^ (k + S.cAR k) • (⊤ : Submodule R (S.H.cochain S.K 0)) ≤ I ^ k • S.H.H0 S.K :=
  (AlgebraicGeometry.OModulePresheaf.exists_H0_inf_pow_smul_le_pow_smul_H0_of_isProper I f S.H S.H_coh_qc.1
    S.H_coh_qc.2 S.K k).choose_spec

def Nm (k : ℕ) : ℕ := (Finset.range (k + 1)).sup fun j => j + S.cAR j

theorem le_Nm (k : ℕ) : k + S.cAR k ≤ S.Nm k :=
  Finset.le_sup (f := fun j => j + S.cAR j) (Finset.mem_range.mpr (Nat.lt_succ_self k))

theorem monotone_Nm : Monotone S.Nm := fun k l hkl =>
  Finset.sup_mono (Finset.range_subset_range.mpr (by omega))

theorem zc_sub_zc_mem_pow_smul_H0 (k a b : ℕ) (ha : S.Nm k ≤ a) (hab : a ≤ b) :
    S.zc b - S.zc a ∈ I ^ k • S.H.H0 S.K := by
  induction b, hab using Nat.le_induction with
  | base => rw [sub_self]; exact Submodule.zero_mem _
  | succ b hab ih =>
    have e : S.zc (b + 1) - S.zc a = (S.zc (b + 1) - S.zc b) + (S.zc b - S.zc a) := by abel
    rw [e]
    refine Submodule.add_mem _ (S.H0_inf_pow_smul_top_le_artinRees k ⟨(S.zc_succ_sub_zc_mem_H0_inf b).1, ?_⟩) ih
    have hle : k + S.cAR k ≤ b + 1 := by have := S.le_Nm k; omega
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right hle) (S.zc_succ_sub_zc_mem_H0_inf b).2

def gseq (k : ℕ) : S.H.H0 S.K := ⟨S.zc (S.Nm k), S.zc_mem_cech_H0 _⟩

theorem cauchy_gseq_smodEq_of_le {k l : ℕ} (hkl : k ≤ l) :
    S.gseq k ≡ S.gseq l [SMOD I ^ k • (⊤ : Submodule R (S.H.H0 S.K))] := by
  rw [SModEq.sub_mem]
  have h : (S.gseq l - S.gseq k : S.H.H0 S.K) ∈ I ^ k • (⊤ : Submodule R (S.H.H0 S.K)) :=
    mem_smul_top_of_coe_mem _ _ _ (S.zc_sub_zc_mem_pow_smul_H0 k (S.Nm k) (S.Nm l) le_rfl (S.monotone_Nm hkl))
  rw [← neg_sub]
  exact Submodule.neg_mem _ h

scoped instance finite_H0 : Module.Finite R (S.H.H0 S.K) :=
  (AlgebraicGeometry.OModulePresheaf.cechFinite_of_isProper S.H S.H_coh_qc.1 S.H_coh_qc.2 S.K).1

scoped instance isAdicComplete_H0 : IsAdicComplete I (S.H.H0 S.K) :=
  IsAdicComplete.of_finite_of_isNoetherianRing I (S.H.H0 S.K)

theorem exists_limit :
    ∃ L : S.H.H0 S.K, ∀ k : ℕ, S.gseq k ≡ L [SMOD I ^ k • (⊤ : Submodule R (S.H.H0 S.K))] :=
  IsPrecomplete.prec' S.gseq fun {k l} hkl => S.cauchy_gseq_smodEq_of_le hkl

def L : S.H.H0 S.K := S.exists_limit.choose

theorem gseq_sub_L_mem_pow_smul_top (k : ℕ) : S.gseq k - S.L ∈ I ^ k • (⊤ : Submodule R (S.H.H0 S.K)) :=
  SModEq.sub_mem.mp (S.exists_limit.choose_spec k)

set_option maxHeartbeats 3200000 in

theorem L_sub_rep_mem (n : ℕ) (s : S.K.Idx 0) :
    (S.L : S.H.cochain S.K 0) s - S.rep (S.Us s) n ∈ I ^ (n + 1) • (⊤ : Submodule R (S.H.obj (S.K.inter s))) := by

  have h0 : ((S.gseq (n + 1) - S.L : S.H.H0 S.K) : S.H.cochain S.K 0) ∈
      I ^ (n + 1) • (⊤ : Submodule R (S.H.cochain S.K 0)) :=
    coe_mem_of_mem_smul_top (I ^ (n + 1)) (S.H.H0 S.K) _ (S.gseq_sub_L_mem_pow_smul_top (n + 1))
  have h1 : ((S.gseq (n + 1) - S.L : S.H.H0 S.K) : S.H.cochain S.K 0) s ∈
      I ^ (n + 1) • (⊤ : Submodule R (S.H.obj (S.K.inter s))) :=
    apply_mem_smul_top (M := fun s : S.K.Idx 0 => S.H.obj (S.K.inter s)) (I ^ (n + 1)) h0 s
  have hN : n ≤ S.Nm (n + 1) := by have := S.le_Nm (n + 1); omega
  have h2 : S.zc (S.Nm (n + 1)) s - S.rep (S.Us s) (S.Nm (n + 1)) ∈
      I ^ (n + 1) • (⊤ : Submodule R (S.H.obj (S.K.inter s))) :=
    Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (S.zc_sub_rep_mem_pow_smul_top (S.Nm (n + 1)) s)
  have h3 := S.rep_sub_rep_of_le (S.Us s) hN
  have e : (S.L : S.H.cochain S.K 0) s - S.rep (S.Us s) n =
      -(((S.gseq (n + 1) - S.L : S.H.H0 S.K) : S.H.cochain S.K 0) s) +
        (S.zc (S.Nm (n + 1)) s - S.rep (S.Us s) (S.Nm (n + 1))) +
        (S.rep (S.Us s) (S.Nm (n + 1)) - S.rep (S.Us s) n) := by
    change (S.L : S.H.cochain S.K 0) s - S.rep (S.Us s) n =
      -((S.zc (S.Nm (n + 1)) s - (S.L : S.H.cochain S.K 0) s)) + _ + _
    abel
  rw [e]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.neg_mem _ h1) h2) h3

theorem d_L : S.H.d S.K 0 (S.L : S.H.cochain S.K 0) = 0 := LinearMap.mem_ker.mp S.L.2

theorem exists_glued : ∃! Lt : S.H.obj ⊤, ∀ s : S.K.Idx 0, (S.L : S.H.cochain S.K 0) s = S.H.res le_top Lt :=
  (AlgebraicGeometry.OModulePresheaf.internalHom_d_zero_eq_zero_iff_existsUnique S.hGq S.K _).mp S.d_L

def Lt : S.H.obj ⊤ := S.exists_glued.exists.choose

theorem res_Lt (s : S.K.Idx 0) : S.H.res (le_top : S.K.inter s ≤ ⊤) S.Lt = (S.L : S.H.cochain S.K 0) s :=
  (S.exists_glued.exists.choose_spec s).symm

theorem Lt_unique (M : S.H.obj ⊤) (hM : ∀ s : S.K.Idx 0, S.H.res (le_top : S.K.inter s ≤ ⊤) M =
    (S.L : S.H.cochain S.K 0) s) : M = S.Lt :=
  S.exists_glued.unique (fun s => (hM s).symm) S.exists_glued.exists.choose_spec

def phi : AffHom S.F S.G := internalHom.toAffHom S.F S.G S.Lt

theorem Lt_alpha (n : ℕ) (W : X.affineOpens) (x : S.F.obj W.1) :
    (S.ρ n).app W (S.Lt.1 ⟨W, le_top⟩ x) = (S.ψ n).app W x := by

  have hglue := (AlgebraicGeometry.OModulePresheaf.internalHom_d_zero_eq_zero_iff_existsUnique
    (F := S.F) (S.isQuasicoherent_adicLevel n) S.K
    (fun s => (internalHom S.F (S.Gn n)).res (le_top : S.K.inter s ≤ ⊤) (S.psiFam n ⊤))).mp
    (d_zero_res_eq_zero (internalHom S.F (S.Gn n)) S.K (S.psiFam n ⊤))
  have key : S.pushFam n S.Lt = S.psiFam n ⊤ := by
    refine hglue.unique (fun s => ?_) (fun s => rfl)

    refine (AlgebraicGeometry.OModulePresheaf.internalHom_ext_of_apply_self_eq S.hFq (S.isQuasicoherent_adicLevel n)
      (S.Us s) _ _ fun y => ?_).symm
    change (S.ρ n).app (S.Us s) (S.Lt.1 ⟨S.Us s, le_top⟩ y) = (S.ψ n).app (S.Us s) y
    have e : S.Lt.1 ⟨S.Us s, le_top⟩ y = ((S.L : S.H.cochain S.K 0) s).1 ⟨S.Us s, le_rfl⟩ y := by
      rw [← S.res_Lt s]; rfl
    rw [e]
    exact S.alpha_of_sub_rep_mem (S.Us s) n _ (S.L_sub_rep_mem n s) y
  exact congrArg (fun θ : (internalHom S.F (S.Gn n)).obj ⊤ => θ.1 ⟨W, le_top⟩ x) key

theorem phi_spec (n : ℕ) : (S.ρ n).comp S.phi = S.ψ n :=
  affHom_ext _ _ fun W x => S.Lt_alpha n W x

theorem phi_unique (φ' : AffHom S.F S.G) (hφ' : ∀ n : ℕ, (S.ρ n).comp φ' = S.ψ n) : φ' = S.phi := by
  let M : S.H.obj ⊤ := internalHom.ofAffHom S.F S.G φ'

  let δ : S.H.cochain S.K 0 := fun s => S.H.res (le_top : S.K.inter s ≤ ⊤) M - (S.L : S.H.cochain S.K 0) s
  have hδmem : ∀ (n : ℕ) (s : S.K.Idx 0),
      δ s ∈ I ^ (n + 1) • (⊤ : Submodule R (S.H.obj (S.K.inter s))) := by
    intro n s
    have hM : S.H.res (le_top : S.K.inter s ≤ ⊤) M - S.rep (S.Us s) n ∈
        I ^ (n + 1) • (⊤ : Submodule R (S.H.obj (S.K.inter s))) := by
      refine S.sub_rep_mem_of_classes (S.Us s) (fun _ => S.H.res (le_top : S.K.inter s ≤ ⊤) M)
        (fun k => by rw [sub_self]; exact Submodule.zero_mem _) (fun k x => ?_) n
      change (S.ρ k).app (S.Us s) (φ'.app (S.Us s) x) = (S.ψ k).app (S.Us s) x
      rw [← AffHom.comp_app, hφ' k]
    have e : δ s = (S.H.res (le_top : S.K.inter s ≤ ⊤) M - S.rep (S.Us s) n) -
        ((S.L : S.H.cochain S.K 0) s - S.rep (S.Us s) n) := by
      change S.H.res le_top M - (S.L : S.H.cochain S.K 0) s = _
      abel
    rw [e]
    exact Submodule.sub_mem _ hM (S.L_sub_rep_mem n s)
  have hδ0 : S.H.d S.K 0 δ = 0 := by
    have e : δ = (fun s => S.H.res (le_top : S.K.inter s ≤ ⊤) M) - (S.L : S.H.cochain S.K 0) := rfl
    rw [e, map_sub, d_zero_res_eq_zero, S.d_L, sub_self]
  have hδ : δ = 0 := by
    refine AlgebraicGeometry.OModulePresheaf.eq_zero_of_d_eq_zero_of_forall_mem_pow_smul_of_isProper I S.H
      S.H_coh_qc.1 S.H_coh_qc.2 S.K δ hδ0 fun k s => ?_
    cases k with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      exact Submodule.mem_top
    | succ n => exact hδmem n s
  have hM : M = S.Lt := S.Lt_unique M fun s => by
    have := congrFun hδ s
    rwa [Pi.zero_apply, sub_eq_zero] at this
  calc φ' = internalHom.toAffHom S.F S.G M := (internalHom.toAffHom_ofAffHom S.F S.G φ').symm
    _ = S.phi := by rw [hM]; rfl

theorem main :
    ∃ φ : AffHom S.F S.G, (∀ n : ℕ, (S.ρ n).comp φ = S.ψ n) ∧
      ∀ φ' : AffHom S.F S.G, (∀ n : ℕ, (S.ρ n).comp φ' = S.ψ n) → φ' = φ :=
  ⟨S.phi, S.phi_spec, S.phi_unique⟩

end Sys
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_OModulePresheaf_existsUnique_affHom_comp_eq_of_isAdicComplete_of_isProper.HomCompleteAux.Sys"

end HomCompleteAux
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_OModulePresheaf_existsUnique_affHom_comp_eq_of_isAdicComplete_of_isProper.HomCompleteAux.Sys FermatProofs.S_AlgebraicGeometry_OModulePresheaf_existsUnique_affHom_comp_eq_of_isAdicComplete_of_isProper.HomCompleteAux"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_OModulePresheaf_existsUnique_affHom_comp_eq_of_isAdicComplete_of_isProper.HomCompleteAux.Sys FermatProofs.S_AlgebraicGeometry_OModulePresheaf_existsUnique_affHom_comp_eq_of_isAdicComplete_of_isProper.HomCompleteAux"

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (F G : OModulePresheaf f)
    (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent) (hGc : G.IsCoherent) (hGq : G.IsQuasicoherent)
    (Gn : ℕ → OModulePresheaf f) (τ : ∀ n : ℕ, OModulePresheaf.AffHom (Gn (n + 1)) (Gn n))
    (ρ : ∀ n : ℕ, OModulePresheaf.AffHom G (Gn n))
    (hρs : ∀ (n : ℕ) (U : X.affineOpens), Function.Surjective ((ρ n).app U))
    (hρk : ∀ (n : ℕ) (U : X.affineOpens),
      LinearMap.ker ((ρ n).app U) = I ^ (n + 1) • (⊤ : Submodule R (G.obj U.1)))
    (hρc : ∀ n : ℕ, (τ n).comp (ρ (n + 1)) = ρ n)
    (ψ : ∀ n : ℕ, OModulePresheaf.AffHom F (Gn n)) (hψ : ∀ n : ℕ, (τ n).comp (ψ (n + 1)) = ψ n) :
    ∃ φ : OModulePresheaf.AffHom F G, (∀ n : ℕ, (ρ n).comp φ = ψ n) ∧
      ∀ φ' : OModulePresheaf.AffHom F G, (∀ n : ℕ, (ρ n).comp φ' = ψ n) → φ' = φ :=
  HomCompleteAux.Sys.main
    { F := F, G := G, hFc := hFc, hFq := hFq, hGc := hGc, hGq := hGq, Gn := Gn, τ := τ, ρ := ρ,
      hρs := hρs, hρk := hρk, hρc := hρc, ψ := ψ, hψ := hψ }
end S_AlgebraicGeometry_OModulePresheaf_existsUnique_affHom_comp_eq_of_isAdicComplete_of_isProper
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.moduleSectionsHomSub AlgebraicGeometry.OModulePresheaf.smulSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule
attribute [-instance] ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.internalHom.ofAffHom_apply AlgebraicGeometry.OModulePresheaf.internalHom.toAffHom_app AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

theorem AlgebraicGeometry.OModulePresheaf.existsUnique_affHom_comp_eq_of_isAdicComplete_of_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (F G : OModulePresheaf f)
    (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent) (hGc : G.IsCoherent) (hGq : G.IsQuasicoherent)
    (Gn : ℕ → OModulePresheaf f) (τ : ∀ n : ℕ, OModulePresheaf.AffHom (Gn (n + 1)) (Gn n))
    (ρ : ∀ n : ℕ, OModulePresheaf.AffHom G (Gn n))
    (hρs : ∀ (n : ℕ) (U : X.affineOpens), Function.Surjective ((ρ n).app U))
    (hρk : ∀ (n : ℕ) (U : X.affineOpens),
      LinearMap.ker ((ρ n).app U) = I ^ (n + 1) • (⊤ : Submodule R (G.obj U.1)))
    (hρc : ∀ n : ℕ, (τ n).comp (ρ (n + 1)) = ρ n)
    (ψ : ∀ n : ℕ, OModulePresheaf.AffHom F (Gn n)) (hψ : ∀ n : ℕ, (τ n).comp (ψ (n + 1)) = ψ n) :
    ∃ φ : OModulePresheaf.AffHom F G, (∀ n : ℕ, (ρ n).comp φ = ψ n) ∧
      ∀ φ' : OModulePresheaf.AffHom F G, (∀ n : ℕ, (ρ n).comp φ' = ψ n) → φ' = φ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_existsUnique_affHom_comp_eq_of_isAdicComplete_of_isProper.solution
end
