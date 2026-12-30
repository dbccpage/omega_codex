import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.CharacterSubspace

noncomputable section

namespace PadicSections
namespace G
namespace KummerConstantField

open HE LFunctionModPrime KummerReductionSourceData
open Classical

variable {K : Type} [Field K] {p : ℕ}

theorem KAut_ext_of_apply_eq {k F : Type} [Field k] [Field F] [Algebra k F] (g g' : B.ConstantPreservingAut₃ k F)
    (h : ∀ x, g.σ x = g'.σ x) : g = g' := by
  obtain ⟨σ, k1, k2⟩ := g
  obtain ⟨σ', k1', k2'⟩ := g'
  have : σ = σ' := RingEquiv.ext h
  subst this
  rfl

theorem nsmul_mod {A : Type} [AddCommGroup A] {l : ℕ} {x : A} (hx : l • x = 0) (n : ℕ) :
    (n % l) • x = n • x := by
  conv_rhs => rw [← Nat.mod_add_div n l, add_nsmul, mul_nsmul, hx, nsmul_zero, add_zero]

theorem zmod_nsmul {A : Type} [AddCommGroup A] {l : ℕ} [NeZero l] {x : A} (hx : l • x = 0)
    (Q : ℕ) (c : ZMod l) : (((Q : ZMod l) * c).val) • x = c.val • Q • x := by
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, smul_smul, mul_comm c.val Q, nsmul_mod hx]

section Kbar
variable {kk : Type} [Field kk] [Fact p.Prime] [CharP (Cl K) p]

def iA {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep) (y : Cl K) :
    AlgebraicClosure kk →+* ConstantsAndKummerRootField p y :=
  (Subfield.inclusion (closureConstantField_le₂ p y)).comp ((epR Fact.out hE).symm : AlgebraicClosure kk →+* ClosureConstantField (K := K) p)

theorem incl_coe {F : Type} [Field F] {S T : Subfield F} (h : S ≤ T) (a : S) :
    ((Subfield.inclusion h a : T) : F) = a := rfl

theorem constantsEmbedding_apply₃ {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep) (y : Cl K)
    (a : AlgebraicClosure kk) : ((iA hE y a : ConstantsAndKummerRootField p y) : Cl K) = ((epR Fact.out hE).symm a : Cl K) := by
  rw [iA, RingHom.comp_apply]
  exact incl_coe _ _

def kummerFieldConstantsAlgebra {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep) (y : Cl K) :
    Algebra (AlgebraicClosure kk) (ConstantsAndKummerRootField p y) :=
  (iA hE y).toAlgebra

theorem kummerFieldConstantsAlgebra_algebraMap {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep) (y : Cl K)
    (a : AlgebraicClosure kk) :
    ((@algebraMap _ _ _ _ (kummerFieldConstantsAlgebra hE y) a : ConstantsAndKummerRootField p y) : Cl K) = ((epR Fact.out hE).symm a : Cl K) := by
  rw [← constantsEmbedding_apply₃ hE y a]
  rfl

theorem hψA {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep) (y : Cl K)
    (a : ClosureConstantField (K := K) p) :
    @algebraMap _ (ConstantsAndKummerRootField p y) _ _ (kummerFieldConstantsAlgebra hE y) (epR Fact.out hE a) =
      algebraMap (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y) a := by
  apply Subtype.ext
  rw [kummerFieldConstantsAlgebra_algebraMap, RingEquiv.symm_apply_apply]
  exact (incl_coe _ _).symm

end Kbar


section Geo
variable {kk : Type} [Field kk] [Fact p.Prime] [CharP (Cl K) p]

def ιL (p : ℕ) (y : Cl K) : K →+* ConstantsAndKummerRootField p y :=
  (algebraMap K (Cl K)).codRestrict (ConstantsAndKummerRootField p y) (K_mem p y)

theorem ιL_coe (y : Cl K) (r : K) : ((ιL p y r : ConstantsAndKummerRootField p y) : Cl K) = algebraMap K (Cl K) r := rfl

theorem sub_coe_mul {F : Type} [Field F] {S : Subfield F} (a b : S) :
    ((a * b : S) : F) = (a : F) * (b : F) := rfl

theorem chL_eq {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep) {Q : ℕ} {b : K}
    {y : Cl K} (hY : IsKummerRootData p Q b y) (g : @B.ConstantPreservingAut₃ (AlgebraicClosure kk) (ConstantsAndKummerRootField p y) _ _ (kummerFieldConstantsAlgebra hE y))
    (s : GK K) : letI := kummerFieldConstantsAlgebra hE y
    (∀ x : ConstantsAndKummerRootField p y, ((g.σ x : ConstantsAndKummerRootField p y) : Cl K) = s x) →
    chL (kk := kk) (⟨y, y_mem p y⟩ : ConstantsAndKummerRootField p y) g = ep (s y / y) := by
  letI := kummerFieldConstantsAlgebra hE y
  intro hs
  obtain ⟨m, hm, hQm⟩ := hY.m_ex
  have hy0 := y_ne hY.hQ hY.hb hY.hy
  obtain ⟨hc, -⟩ := ratio_mem m hm hQm hY.hQ hY.hb hY.hy s
  have hcb : s y / y ∈ ClosureConstantField (K := K) p := (mem_closureConstantField_iff Fact.out _).2 hc
  set a0 := epR Fact.out hE ⟨s y / y, hcb⟩ with ha0
  have hex : algebraMap (AlgebraicClosure kk) (ConstantsAndKummerRootField p y) a0 * ⟨y, y_mem p y⟩ = g.σ ⟨y, y_mem p y⟩ := by
    apply Subtype.ext
    rw [sub_coe_mul, kummerFieldConstantsAlgebra_algebraMap, ha0, RingEquiv.symm_apply_apply, hs]
    show s y / y * y = s y
    field_simp
  have hinj : ∀ a1 : AlgebraicClosure kk,
      algebraMap (AlgebraicClosure kk) (ConstantsAndKummerRootField p y) a1 * ⟨y, y_mem p y⟩ = g.σ ⟨y, y_mem p y⟩ → a1 = a0 := by
    intro a1 h1
    have hyL : (⟨y, y_mem p y⟩ : ConstantsAndKummerRootField p y) ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
    have := mul_right_cancel₀ hyL (h1.trans hex.symm)
    exact (algebraMap (AlgebraicClosure kk) (ConstantsAndKummerRootField p y)).injective this
  unfold chL
  have h : ∃ a : AlgebraicClosure kk,
      algebraMap (AlgebraicClosure kk) (ConstantsAndKummerRootField p y) a * ⟨y, y_mem p y⟩ = g.σ ⟨y, y_mem p y⟩ := ⟨a0, hex⟩
  rw [dif_pos h]
  exact (hinj _ (Classical.choose_spec h)).trans (by rw [ha0]; rfl)

end Geo


section Ext
variable {kk : Type} [Field kk] [Fact p.Prime] [CharP (Cl K) p]

theorem ext_geo {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep) (y : Cl K)
    (g : @B.ConstantPreservingAut₃ (AlgebraicClosure kk) (ConstantsAndKummerRootField p y) _ _ (kummerFieldConstantsAlgebra hE y)) :
    letI := kummerFieldConstantsAlgebra hE y
    IsGeometricAut (kk := kk) (ιL p y) g →
    ∃ s : GK K, (∀ x : ConstantsAndKummerRootField p y, s x = ((g.σ x : ConstantsAndKummerRootField p y) : Cl K)) ∧ ∀ x ∈ kSet (K := K) p, s x = x := by
  letI := kummerFieldConstantsAlgebra hE y
  intro hg
  let LI : IntermediateField K (Cl K) := (ConstantsAndKummerRootField p y).toIntermediateField (K_mem p y)
  let ρ1 : LI →+* ConstantsAndKummerRootField p y := (IntermediateField.val LI).toRingHom.codRestrict (ConstantsAndKummerRootField p y) (fun x => x.2)
  let ρ : LI →+* Cl K := (ConstantsAndKummerRootField p y).subtype.comp (g.σ.toRingHom.comp ρ1)
  have hρ1 : ∀ r : K, ρ1 (algebraMap K LI r) = ιL p y r := fun r => Subtype.ext rfl
  let σA : LI →ₐ[K] Cl K :=
    { ρ with
      commutes' := fun r => by
        show ((g.σ (ρ1 (algebraMap K LI r)) : ConstantsAndKummerRootField p y) : Cl K) = algebraMap K (Cl K) r
        rw [hρ1, hg.1]; rfl }
  haveI : Algebra.IsAlgebraic LI (Cl K) := Algebra.IsAlgebraic.tower_top (K := K) LI
  obtain ⟨φ, hφ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := K) (L := LI)
    (M := Cl K) (E := Cl K) σA
  have hb : Function.Bijective φ := Algebra.IsAlgebraic.algHom_bijective φ
  have hval : ∀ x : ConstantsAndKummerRootField p y, φ x = ((g.σ x : ConstantsAndKummerRootField p y) : Cl K) := fun x => by
    have h1 : φ x = σA ⟨x, x.2⟩ := by rw [← hφ]; rfl
    rw [h1]
    show ((g.σ (ρ1 ⟨x, x.2⟩) : ConstantsAndKummerRootField p y) : Cl K) = _
    rfl
  refine ⟨AlgEquiv.ofBijective φ hb, fun x => hval x, fun x hx => ?_⟩
  have hxb : x ∈ ClosureConstantField (K := K) p := (mem_closureConstantField_iff Fact.out x).2 hx
  have hz : algebraMap (AlgebraicClosure kk) (ConstantsAndKummerRootField p y) (epR Fact.out hE ⟨x, hxb⟩) =
      ⟨x, closureConstantField_le₂ p y hxb⟩ := by
    apply Subtype.ext
    rw [kummerFieldConstantsAlgebra_algebraMap, RingEquiv.symm_apply_apply]
  show φ x = x
  have := hval ⟨x, closureConstantField_le₂ p y hxb⟩
  rw [← hz, hg.2, hz] at this
  exact this

end Ext

end KummerConstantField
end G
end PadicSections
