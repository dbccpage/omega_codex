import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Transfer.LocalForms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA IsLocalRing Gal

section Mat
variable {G ι ι₁ ι₂ A A' : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [DecidableEq ι₂] [CommRing A] [CommRing A']

theorem c3_int_map {ρ : MatRep G ι A} {ρ₁ : MatRep G ι₁ A} {M : Matrix ι ι₁ A} (h : ∀ g, ρ g * M = M * ρ₁ g) (φ : A →+* A') :
    ∀ g, ρ.map φ g * M.map φ = M.map φ * ρ₁.map φ g := fun g => by
  rw [MatRep.map_apply, MatRep.map_apply, ← Matrix.map_mul, ← Matrix.map_mul, h g]

theorem c3_int_twist {ρ : MatRep G ι A} {ρ₁ : MatRep G ι₁ A} {M : Matrix ι ι₁ A} (h : ∀ g, ρ g * M = M * ρ₁ g) (χ : G →* Aˣ) :
    ∀ g, ρ.twist χ g * M = M * ρ₁.twist χ g := fun g => by
  rw [MatRep.twist_apply, MatRep.twist_apply, Matrix.smul_mul, Matrix.mul_smul, h g]

variable {X : Matrix ι ι₁ A} {N : Matrix ι₂ ι A} {R : Matrix ι₁ ι A} {s : Matrix ι ι₂ A}

theorem c3_split_map (h : MC.Det.Split X N R s) (φ : A →+* A') : MC.Det.Split (X.map φ) (N.map φ) (R.map φ) (s.map φ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, h.RX]; exact Matrix.map_one _ (map_zero φ) (map_one φ)
  · rw [← Matrix.map_mul, h.Rs]; exact Matrix.map_zero _ (map_zero φ)
  · rw [← Matrix.map_mul, h.NMulX]; exact Matrix.map_zero _ (map_zero φ)
  · rw [← Matrix.map_mul, h.Ns]; exact Matrix.map_one _ (map_zero φ) (map_one φ)
  · rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ), h.sum]
    exact Matrix.map_one _ (map_zero φ) (map_one φ)

theorem c3_split_inj (h : MC.Det.Split X N R s) : Function.Injective X.mulVec := fun v w e => by
  have e' := congrArg R.mulVec e
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h.RX, Matrix.one_mulVec, Matrix.one_mulVec] at e'

theorem c3_split_surj (h : MC.Det.Split X N R s) : Function.Surjective N.mulVec := fun y =>
  ⟨s.mulVec y, by rw [Matrix.mulVec_mulVec, h.Ns, Matrix.one_mulVec]⟩

theorem c3_split_exact (h : MC.Det.Split X N R s) : Function.Exact X.mulVec N.mulVec := fun y =>
  ⟨fun hy => ⟨R.mulVec y, by
      have e1 : (X * R + s * N).mulVec y = y := by rw [h.sum, Matrix.one_mulVec]
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero, add_zero] at e1
      exact e1⟩,
   by rintro ⟨v, rfl⟩; rw [Matrix.mulVec_mulVec, h.NMulX, Matrix.zero_mulVec]⟩
end Mat

theorem c3_Xi_split {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (B : L.Base p) (t : Bool) {K : Fld E} [B.Over K.G]
    {R : Type} [CommRing R] [IsCNL R] [PComplete p R] (j : L.Blk.Unr p →+* R) {ι ι₁ ι₂ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {ρ : MatRep K.G ι R} {ρ₁ : MatRep K.G ι₁ R}
    {ρ₂ : MatRep K.G ι₂ R} {S : K.Lev} (h : MC.Small S ρ) (h₁ : MC.Small S ρ₁) (h₂ : MC.Small S ρ₂)
    {M : Matrix ι ι₁ R} {N : Matrix ι₂ ι R} (hM : ∀ g, ρ g * M = M * ρ₁ g) (hN : ∀ g, ρ₂ g * N = N * ρ g)
    (inj : Function.Injective M.mulVec) (ex : Function.Exact M.mulVec N.mulVec) (surj : Function.Surjective N.mulVec) :
    Associated (MC.Xi B t j ρ S) (MC.Xi B t j ρ₁ S * MC.Xi B t j ρ₂ S) := by
  haveI : IsCNL (MC.𝔸 R S.LevelClassGroup) := IsCNL.mk
  have h1 : ((p : ℕ) : PowerSeries R) ∈ nonunits _ := fun hu =>
    (IsLocalRing.mem_maximalIdeal _).1 (PComplete.mem_maximalIdeal p R) (by simpa using hu.map (PowerSeries.constantCoeff (R := R)))
  haveI : PComplete p (MC.𝕀 R S.LevelClassGroup) := .of_mem (maximalIdeal _)
    (by simpa using map_nonunit (algebraMap (PowerSeries R) (MC.𝕀 R S.LevelClassGroup)) _ h1)
  obtain ⟨Rm, s, sp⟩ := MC.Det.exists_split inj ex surj
  have sp' := c3_split_map (c3_split_map sp (algebraMap R (PowerSeries R))) (algebraMap (PowerSeries R) (MC.𝕀 R S.LevelClassGroup))
  have hM' : ∀ g, MC.universalTwist K.ε S.toCl.toMonoidHom ρ g * (M.map (algebraMap R (PowerSeries R))).map (algebraMap (PowerSeries R) (MC.𝕀 R S.LevelClassGroup)) =
      (M.map (algebraMap R (PowerSeries R))).map (algebraMap (PowerSeries R) (MC.𝕀 R S.LevelClassGroup)) * MC.universalTwist K.ε S.toCl.toMonoidHom ρ₁ g :=
    c3_int_twist (c3_int_map (c3_int_twist (c3_int_map hM _) _) _) _
  have hN' : ∀ g, MC.universalTwist K.ε S.toCl.toMonoidHom ρ₂ g * (N.map (algebraMap R (PowerSeries R))).map (algebraMap (PowerSeries R) (MC.𝕀 R S.LevelClassGroup)) =
      (N.map (algebraMap R (PowerSeries R))).map (algebraMap (PowerSeries R) (MC.𝕀 R S.LevelClassGroup)) * MC.universalTwist K.ε S.toCl.toMonoidHom ρ g :=
    c3_int_twist (c3_int_map (c3_int_twist (c3_int_map hN _) _) _) _
  exact MC.xi_mul h.isRep_universalTwist₂ h.tame (fun v => h.atEdge B v) hM' hN' (c3_split_inj sp') (c3_split_exact sp') (c3_split_surj sp')
    (fun v => h.isPos B t j v) (fun v => h₁.isPos B t j v) (fun v => h₂.isPos B t j v)
end ArtinAllFieldsProofs.KuranishiAtP
