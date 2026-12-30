import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacter.Sign
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Involution
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterTotallyReal
open ArtinGaloisProofs.F8B_cen

section gen
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ}

def om (h : RamanujanSelberg.IsCuspForm φ) {g0 : RamanujanSelberg.G F n} (h0 : φ g0 ≠ 0) : (RamanujanSelberg.Ad F)ˣ →* ℂ where
  toFun := cc φ g0
  map_one' := cc_one h0
  map_mul' := cc_mul h h0

theorem centralCharacter_inv (h : RamanujanSelberg.IsCuspForm φ) {g0 : RamanujanSelberg.G F n} (h0 : φ g0 ≠ 0) (z : (RamanujanSelberg.Ad F)ˣ) :
    om h h0 z⁻¹ = (om h h0 z)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel, map_one])

theorem centralCharacter_ne_zero (h : RamanujanSelberg.IsCuspForm φ) {g0 : RamanujanSelberg.G F n} (h0 : φ g0 ≠ 0) (z : (RamanujanSelberg.Ad F)ˣ) : om h h0 z ≠ 0 := fun e => by
  have := congrArg (om h h0) (mul_inv_cancel z)
  rw [map_mul, e, zero_mul, map_one] at this
  exact zero_ne_one this

theorem centralCharacter_uniformizer_eq_satake_prod (h : RamanujanSelberg.IsCuspForm φ) {g0 : RamanujanSelberg.G F n} (h0 : φ g0 ≠ 0) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ}
    (hsat : RamanujanSelberg.Sat v φ a) (ϖ : (v.adicCompletion F)ˣ) (hϖ : RamanujanSelberg.Unif v ϖ) : om h h0 (loc v ϖ) = a.prod := by
  show cc φ g0 (loc v ϖ) = a.prod
  rw [cc, apply_dia_uniformizer_mul_of_satake hsat ϖ hϖ, mul_div_cancel_right₀ _ h0]

theorem prod_ne (h : RamanujanSelberg.IsCuspForm φ) {g0 : RamanujanSelberg.G F n} (h0 : φ g0 ≠ 0) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ}
    (hsat : RamanujanSelberg.Sat v φ a) : a.prod ≠ 0 := by
  obtain ⟨ϖ, hϖ⟩ := (RamanujanSelberg.HeckeCosetSatake.localHeckeOperators_holds F n v).2.2.1
  rw [← centralCharacter_uniformizer_eq_satake_prod h h0 hsat ϖ hϖ]
  exact centralCharacter_ne_zero h h0 _

theorem centralCharacter_loc_eq_satake_prod_zpow (h : RamanujanSelberg.IsCuspForm φ) {g0 : RamanujanSelberg.G F n} (h0 : φ g0 ≠ 0) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ}
    (hsat : RamanujanSelberg.Sat v φ a) (x : (v.adicCompletion F)ˣ) (m : ℤ) (hm : Valued.v (x : v.adicCompletion F) = WithZero.exp m) :
    om h h0 (loc v x) = a.prod ^ (-m) := by
  obtain ⟨ϖ, hϖ⟩ := (RamanujanSelberg.HeckeCosetSatake.localHeckeOperators_holds F n v).2.2.1
  have hu' : RamanujanSelberg.Unif v (ϖ ^ (m + 1) * x) := by
    show Valued.v ((ϖ ^ (m + 1) * x : (v.adicCompletion F)ˣ) : v.adicCompletion F) = _
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, show Valued.v ϖ.val = _ from hϖ, hm,
      ← WithZero.exp_zsmul, ← WithZero.exp_add]
    congr 1
    rw [smul_eq_mul]
    ring
  have e : loc v x = (loc v ϖ) ^ (-(m + 1)) * loc v (ϖ ^ (m + 1) * x) := by
    rw [map_mul, map_zpow, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  rw [e, map_mul, map_zpow' _ (centralCharacter_inv h h0), centralCharacter_uniformizer_eq_satake_prod h h0 hsat _ hϖ, centralCharacter_uniformizer_eq_satake_prod h h0 hsat _ hu',
    ← zpow_add_one₀ (prod_ne h h0 hsat)]
  congr 1
  ring
end gen

section conj
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]
open ArtinGalois.PW ArtinGaloisProofs.a12_conj

theorem conjOf_ne {v w : RamanujanSelberg.Pl k} (hw : w ≠ conjOf v) : conjOf w ≠ v := fun e =>
  hw (by rw [← e, ArtinGaloisProofs.g1true.conjOf_conjOf])

theorem sig_zero (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) {v : RamanujanSelberg.Pl k} {Y : FiniteAdeleRing (𝓞 k) k}
    (hY : ∀ u, u ≠ v → Y u = 0) {w : RamanujanSelberg.Pl k} (hw : w ≠ conjOf v) : (c (inF Y)).2 w = 0 := by
  have h := c_norm c hc (inF Y) w
  have h2 : ‖(c (inF Y)).2 w‖ = 0 := by
    rw [h]
    show ‖Y (conjOf w)‖ = 0
    rw [hY _ (conjOf_ne hw), norm_zero]
  exact norm_eq_zero.1 h2

theorem conj_locA (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (v : RamanujanSelberg.Pl k) (x : v.adicCompletion k) :
    c (localToAdele v x) = localToAdele (conjOf v) ((c (localToAdele v x)).2 (conjOf v)) := by
  let e : FiniteAdeleRing (𝓞 k) k := RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v 1
  let X : FiniteAdeleRing (𝓞 k) k := RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v x
  have he : ∀ u, u ≠ v → e u = 0 := fun u hu => RestrictedProduct.single_eq_of_ne _ _ hu
  have hX : ∀ u, u ≠ v → X u = 0 := fun u hu => RestrictedProduct.single_eq_of_ne _ _ hu
  have hz : localToAdele v x + inF e = 1 + inF X := by
    refine Prod.ext ?_ ?_
    · show (1 : InfiniteAdeleRing k) + 0 = 1 + 0
      rfl
    · apply RestrictedProduct.ext
      intro u
      show RestrictedProduct.mulSingle (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v x u + e u = 1 + X u
      by_cases hu : u = v
      · subst hu
        rw [RestrictedProduct.mulSingle_eq_same]
        show x + RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) u 1 u =
          1 + RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) u x u
        rw [RestrictedProduct.single_eq_same, RestrictedProduct.single_eq_same, add_comm]
      · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hu, he u hu, hX u hu]
  have hc' := congrArg c hz
  rw [map_add, map_add, map_one, map_inF c hc, map_inF c hc] at hc'
  refine Prod.ext ?_ ?_
  · have := congrArg Prod.fst hc'
    change (c (localToAdele v x)).1 + 0 = 1 + 0 at this
    rw [add_zero, add_zero] at this
    exact this
  apply RestrictedProduct.ext
  intro w
  · show (c (localToAdele v x)).2 w = RestrictedProduct.mulSingle (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) (conjOf v)
      ((c (localToAdele v x)).2 (conjOf v)) w
    by_cases hw : w = conjOf v
    · subst hw
      rw [RestrictedProduct.mulSingle_eq_same]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
      have := congrArg (fun t : RamanujanSelberg.Ad k => t.2 w) hc'
      change (c (localToAdele v x)).2 w + (c (inF e)).2 w = 1 + (c (inF X)).2 w at this
      rwa [sig_zero c hc he hw, sig_zero c hc hX hw, add_zero, add_zero] at this

theorem c_loc (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (v : RamanujanSelberg.Pl k) (x : (v.adicCompletion k)ˣ) :
    ∃ y : ((conjOf v).adicCompletion k)ˣ, Units.map c.toMonoidHom (loc v x) = loc (conjOf v) y ∧
      ‖(y : (conjOf v).adicCompletion k)‖ = ‖(x : v.adicCompletion k)‖ := by
  have hn : ‖(c (localToAdele v (x : v.adicCompletion k))).2 (conjOf v)‖ = ‖(x : v.adicCompletion k)‖ := by
    rw [c_norm c hc, ArtinGaloisProofs.g1true.conjOf_conjOf]
    show ‖RestrictedProduct.mulSingle (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v (x : v.adicCompletion k) v‖ = _
    rw [RestrictedProduct.mulSingle_eq_same]
  have h0 : (c (localToAdele v (x : v.adicCompletion k))).2 (conjOf v) ≠ 0 := fun e => by
    rw [e, norm_zero] at hn
    exact x.ne_zero (norm_eq_zero.1 hn.symm)
  refine ⟨Units.mk0 _ h0, Units.ext ?_, hn⟩
  show c (localToAdele v (x : v.adicCompletion k)) = localToAdele (conjOf v) _
  exact conj_locA c hc v _

end conj

end ArtinGaloisProofs.CentralCharacterTotallyReal
