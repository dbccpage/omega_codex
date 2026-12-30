import Gln.ArtinConjecture.AllFields.SphereSpectrum.FiniteLevelPoints
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LinearDiagrams
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.LatticeSpaceDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open CategoryTheory Ch ArtinAllFields.Cx

section
variable {p N : ℕ} {K R G J : Type} [Field K] [NumberField K] [CommRing R] [Group G] [MulSemiringAction G K] [SmallCategory J]
  {X : Side p K} {S : Set (Pl K)} (W : J → Type) [∀ j, AddCommGroup (W j)] [∀ j, Module R (W j)]

variable (N K R G) in
structure Vals where
  π : ∀ j, Submodule R (GA K N → W j)
  σ : ∀ {i j : J}, (i ⟶ j) → G
  map : ∀ {i j}, (i ⟶ j) → W i →ₗ[R] W j
  σ_comp : ∀ {i j k} (φ : i ⟶ j) (ψ : j ⟶ k), σ (φ ≫ ψ) = σ ψ * σ φ
  map_id : ∀ j w, map (𝟙 j) w = w
  map_comp : ∀ {i j k} (φ : i ⟶ j) (ψ : j ⟶ k) w, map (φ ≫ ψ) w = map ψ (map φ w)
  mem : ∀ {i j} (φ : i ⟶ j), ∀ f ∈ π i, galFn (σ φ) (map φ) f ∈ π j

namespace Vals
variable {W} (V : Vals N K R G W)

@[simp] theorem σ_id (j : J) : V.σ (𝟙 j) = 1 := by simpa using V.σ_comp (𝟙 j) (𝟙 j)

abbrev fn {i j : J} (φ : i ⟶ j) : (GA K N → W i) → GA K N → W j := galFn (V.σ φ) (V.map φ)

theorem fn_id (j : J) (f) : V.fn (𝟙 j) f = f := funext fun _ => by simp [galFn, V.map_id]

theorem fn_comp {i j k : J} (φ : i ⟶ j) (ψ : j ⟶ k) (f) : V.fn (φ ≫ ψ) f = V.fn ψ (V.fn φ f) :=
  funext fun _ => by simp only [galFn, V.map_comp, V.σ_comp, mul_inv_rev, gal_mul, adelicGeneralLinearMap_comp]

abbrev systemLinearComplexDiagram {Γ I : Type} [Group Γ] (Φ : ∀ j, Sys R Γ I (GA K N → W j)) (v : ∀ j, (Φ j).Valid) {q : G → Γ → Γ} (a : G → I → I) (one : ∀ x, a 1 x = x)
    (mul : ∀ σ τ x, a (σ * τ) x = a σ (a τ x)) (m : ∀ {i j} (φ : i ⟶ j), (Φ i).IsMap (Φ j) (q (V.σ φ)) (a (V.σ φ)) (V.fn φ)) : Pat.LinearComplexDiagram R J where
  obj j := .of (v j).isDifferentialGraded₂
  map {i j} φ := (Φ i).map (Φ j) (a (V.σ φ)) (V.fn φ)
  isHom φ := (m φ).isHom (v _) (v _)
  map_id j x := by
    induction x using Sys.Ch.ind with
    | add x y h k => rw [map_add, h, k]
    | of s f h => rw [(m _).map_of h, fn_id, σ_id, List.map_id'' one]
  map_comp φ ψ x := by
    induction x using Sys.Ch.ind with
    | add x y h k => simp only [map_add, h, k]
    | of s f h =>
      obtain rfl | ne := eq_or_ne s []
      · simp
      rw [(m _).map_of h, (m _).map_of h, (m _).map_of ((m φ).sub _ ne _ h), fn_comp, σ_comp, List.map_map, funext (mul _ _)]; rfl

variable [Fact p.Prime] [NeZero N] (h : IsGalLev G X S)

abbrev chains (A : Set (Pos K)) (hA : A = ∅ ∨ A = .univ := by simp) : Pat.LinearComplexDiagram R J :=
  V.systemLinearComplexDiagram (fun j => X.sys (coef S (cong p K N) (V.π j)) A) (fun _ => X.valid_sys) (q := fun σ => generalLinearEmbeddingMap (gal K σ)) (fun σ => vertexEmbeddingMap (gal K σ)) (by simp)
    (by simp [gal_mul, vertexEmbeddingMap_comp]) fun φ => h.isMap_sys (V.mem φ) hA

omit [NeZero N] [Fact p.Prime] [Group G] [MulSemiringAction G K] [SmallCategory J] in
theorem valid_src {j} {𝒮 : Submodule R (GA K N → W j)} (v : (X.sys 𝒮 ∅).Valid) : (srcSys G X 𝒮).Valid :=
  ⟨fun _ => Prod.ext (v.act_one _) rfl, fun _ _ _ => Prod.ext (v.act_mul ..) rfl, fun _ i e => v.free _ i.1 (congrArg Prod.fst e), v.lin, v.ρ_one, v.ρ_mul,
    by simp, by simp, fun γ _ => v.sub_act γ [], by rintro γ _ _ rfl; rfl⟩

abbrev src : Pat.LinearComplexDiagram R J :=
  V.systemLinearComplexDiagram (fun j => srcSys G X (coef S (cong p K N) (V.π j))) (fun _ => valid_src X.valid_sys) (q := fun σ => generalLinearEmbeddingMap (gal K σ)) galoisActVertex (by simp [galoisActVertex])
    (by simp [galoisActVertex, gal_mul, vertexEmbeddingMap_comp, mul_assoc]) fun φ => h.isMap_src (V.mem φ)

end Vals
end

namespace Stage
open Multiplicative
variable {p N n c₀ k : ℕ} [Fact p.Prime] {K : ℕ → Type} [∀ k, Field (K k)] [∀ k, NumberField (K k)] {X : ∀ k, Side p (K k)} {S : ∀ k, Set (Pl (K k))}
  {E D Q Y B C R : Type} [Preorder C] [CommGroup D] [CommGroup Q] [CommRing R] {ι : ∀ k, E → K k} {g : MulAut Q} {τ : ∀ k, Torus (K k) N →* D × Q}
  {la : ∀ k, (Af (K k))ˣ → Y} (T : Stage n X S ι g c₀ τ la) (l : k ≤ n) (U : Levels C g)

def toPts (c : C) : Torus (K k) N →* Pts p U k c :=
  ((QuotientGroup.mk' _).comp ((MonoidHom.snd _ _).comp (τ k))).codRestrict _ fun t => mk_mem_pts <| by
    refine (congrArg Prod.snd (T.τ_gal k l (p ^ k) t)).symm.trans (congrArg (fun t => (τ k t).2) (funext fun i => Units.ext ?_))
    rw [ZMod.natCast_self]; simp

def θ (c : C) : Torus (K k) N →* Equiv.Perm (Pts p U k c) := (MulAction.toPermHom _ _).comp (T.toPts l U c)⁻¹

theorem θ_apply (c t q) : T.θ l U c t q = (T.toPts l U c t)⁻¹ * q := rfl

theorem perm_θ (V : LatMap p B g k) (c w t q) : letI := T.act
    V.perm U c w (T.θ l U c (part (S k) ∘ t) q) = T.θ l U c (part (S k) ∘ ideleMap (gal (K k) w.right) ∘ t) (V.perm U c w q) := by
  let _ := T.act
  have e : T.toPts l U c (part (S k) ∘ ideleMap (gal (K k) w.right) ∘ t) = w.right • T.toPts l U c (part (S k) ∘ t) := by
    rw [show part (S k) ∘ ideleMap (gal (K k) w.right) ∘ t = ideleMap (gal (K k) w.right) ∘ part (S k) ∘ t from
      funext fun i => by simp only [Function.comp, ideleMap_part, (T.galLev k l).stable]]
    obtain ⟨j, e⟩ := Cyc.exists_nat w.right
    exact Subtype.ext (by rw [← e, Pts.coe_smul]; exact congrArg (QuotientGroup.mk ∘ Prod.snd) (T.τ_gal k l j _))
  simp only [LatMap.perm_apply, θ_apply, e, smul_mul', smul_inv', mul_left_comm]

variable [NeZero N]

abbrev vals (V : LatMap p B g n) (χ : D →* Rˣ) : letI := T.act
    Vals N (K k) R (Cyc p k) fun j : C × SingleObj (GammaSpaceModel.LayerGroup B (p ^ k)) => Pts p U k j.1 → R :=
  letI := T.act
  { π j := ind (X k) (S k) (SmithTheory.permRep (T.θ l U j.1) (χ.comp ((MonoidHom.fst _ _).comp (τ k))))
    σ φ := SemidirectProduct.right φ.2
    map φ := .funLeft R R fun q => Pts.proj φ.1.le (((V.lower l).perm U _ φ.2).symm q)
    σ_comp _ _ := rfl
    map_id j w := funext fun q => congrArg w ((Pts.proj_self _).trans congr($(((V.lower l).perm U j.1).map_one).symm q))
    map_comp φ ψ w := funext fun q => congrArg w (by
      have (a b : GammaSpaceModel.LayerGroup B (p ^ k)) := (V.lower l).proj_perm ψ.1.le a⁻¹ (((V.lower l).perm U _ b).symm q)
      simp only [map_inv, Equiv.Perm.inv_def] at this
      simp [← this φ.2 ψ.2, SingleObj.comp_as_mul, Equiv.Perm.mul_def])
    mem {i j} φ := (T.galLev k l).galFn_ind _ _ fun t f => funext fun q => by
      obtain ⟨u, (w : GammaSpaceModel.LayerGroup B (p ^ k))⟩ := φ
      have e : (τ k (part (S k) ∘ ideleMap (gal (K k) w.right) ∘ t)).1 = (τ k (part (S k) ∘ t)).1 := by
        rw [show part (S k) ∘ ideleMap (gal (K k) w.right) ∘ t = ideleMap (gal (K k) w.right) ∘ part (S k) ∘ t from
          funext fun i => by simp only [Function.comp, ideleMap_part, (T.galLev k l).stable]]
        obtain ⟨j, e⟩ := Cyc.exists_nat w.right
        rw [← e, T.τ_gal k l]
      refine congrArg₂ (fun a b => (χ a : R) * f b) e.symm ?_
      obtain ⟨q, rfl⟩ := ((V.lower l).perm U _ w).surjective q
      obtain ⟨q, rfl⟩ := (T.θ l U _ (part (S k) ∘ t)).surjective q
      dsimp only
      rw [Equiv.symm_apply_apply, perm_θ, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_eq]
      obtain ⟨⟨q⟩, _⟩ := q; rfl }

abbrev chains (V : LatMap p B g n) (χ : D →* Rˣ) (A : Set (Pos (K k))) (hA : A = ∅ ∨ A = .univ := by simp) :
    Pat.LinearComplexDiagram R (C × SingleObj (GammaSpaceModel.LayerGroup B (p ^ k))) := letI := T.act; (T.vals l U V χ).chains (T.galLev k l) A hA

end ArtinAllFields.SphereSpectrum.Stage
