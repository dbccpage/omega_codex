import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.PrimePowerRoots

noncomputable section

namespace PadicSections
namespace G
namespace KummerTwistRatio

open KummerCharacterFamilies

variable {K : Type} [Field K]

def famMap (l : ℕ) (φ : LR K l →* LR K l) : Fam K l →* Fam K l where
  toFun f := fun b g => φ (f b g)
  map_one' := by funext b g; simp
  map_mul' f f' := by funext b g; simp

theorem famMap_mem (p l : ℕ) (φ : LR K l →* LR K l) {f : Fam K l} (hf : f ∈ LocallyTorsionFamilies K p l) :
    famMap l φ f ∈ LocallyTorsionFamilies K p l := by
  obtain ⟨n, hn, U, hU, h1, h⟩ := hf
  exact ⟨n, hn, U, hU, h1, fun b hb g hg hgb => by
    show φ (f b g) ^ n = 1
    rw [← map_pow, h b hb g hg hgb, map_one]⟩

def famConj (l : ℕ) (s : HE.GK K) : Fam K l →* Fam K l where
  toFun f := fun b g => f b (s⁻¹ * g * s)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem conj_bar (p : ℕ) (s : HE.GK K) {g : HE.GK K} (hg : g ∈ HE.barPart (K := K) p ⊤) :
    s⁻¹ * g * s ∈ HE.barPart (K := K) p ⊤ := by
  refine ⟨trivial, fun x hx => ?_⟩
  have hsx : s x ∈ HE.kSet (K := K) p := by
    obtain ⟨N, hN, hxN⟩ := hx
    exact ⟨N, hN, by rw [← map_pow, hxN]⟩
  show s⁻¹ (g (s x)) = x
  rw [hg.2 _ hsx]
  exact s.symm_apply_apply x

theorem famConj_mem (p l : ℕ) (s : HE.GK K) {f : Fam K l} (hf : f ∈ LocallyTorsionFamilies K p l) :
    famConj l s f ∈ LocallyTorsionFamilies K p l := by
  obtain ⟨n, hn, U, hU, h1, h⟩ := hf
  have hc : Continuous fun g : HE.GK K => s⁻¹ * g * s := by fun_prop
  refine ⟨n, hn, (fun g : HE.GK K => s⁻¹ * g * s) ⁻¹' U, hU.preimage hc, by simpa using h1,
    fun b hb g hg hgb => h b hb _ hg (conj_bar p s hgb)⟩

def primePowerRootsOfUnityAction (l : ℕ) (s : HE.GK K) : LR K l →* LR K l where
  toFun u := ⟨Units.map (s : HE.Cl K →+* HE.Cl K).toMonoidHom u, by
    obtain ⟨j, hj⟩ := u.2
    exact ⟨j, by rw [← map_pow, hj, map_one]⟩⟩
  map_one' := by ext; simp
  map_mul' a c := by ext; simp

theorem sLR_val (l : ℕ) (s : HE.GK K) (u : LR K l) :
    (((primePowerRootsOfUnityAction l s u : LR K l) : (HE.Cl K)ˣ) : HE.Cl K) = s ((u : (HE.Cl K)ˣ) : HE.Cl K) := rfl

def famAct (l : ℕ) (s : HE.GK K) : Fam K l →* Fam K l := (famMap l (primePowerRootsOfUnityAction l s)).comp (famConj l s)

theorem famAct_mem₂ (p l : ℕ) (s : HE.GK K) {f : Fam K l} (hf : f ∈ LocallyTorsionFamilies K p l) :
    famAct l s f ∈ LocallyTorsionFamilies K p l :=
  show famMap l (primePowerRootsOfUnityAction l s) (famConj l s f) ∈ LocallyTorsionFamilies K p l from famMap_mem p l _ (famConj_mem p l s hf)

def dAct (p l : ℕ) (s : HE.GK K) : FamiliesModLocallyTorsion K p l →* FamiliesModLocallyTorsion K p l :=
  QuotientGroup.map _ _ (famAct l s) (fun _ hf => famAct_mem₂ p l s hf)

def dMap (p l : ℕ) (φ : LR K l →* LR K l) : FamiliesModLocallyTorsion K p l →* FamiliesModLocallyTorsion K p l :=
  QuotientGroup.map _ _ (famMap l φ) (fun _ hf => famMap_mem p l φ hf)

theorem mk_eq_of (p l : ℕ) {f f' : Fam K l} (n : ℕ) (hn : 1 ≤ n) (U : Set (HE.GK K)) (hU : IsOpen U)
    (h1 : (1 : HE.GK K) ∈ U)
    (h : ∀ b, 1 ≤ b → ∀ g ∈ U, g ∈ HE.barPart (K := K) p ⊤ → f b g ^ n = f' b g ^ n) :
    (QuotientGroup.mk f : FamiliesModLocallyTorsion K p l) = QuotientGroup.mk f' := by
  rw [QuotientGroup.eq]
  refine ⟨n, hn, U, hU, h1, fun b hb g hg hgb => ?_⟩
  show ((f b g)⁻¹ * f' b g) ^ n = 1
  rw [mul_pow, inv_pow, h b hb g hg hgb, inv_mul_cancel]

theorem mk_one_iff (p l : ℕ) (f : Fam K l) :
    (QuotientGroup.mk f : FamiliesModLocallyTorsion K p l) = 1 ↔ f ∈ LocallyTorsionFamilies K p l := QuotientGroup.eq_one_iff f

theorem DD0_eq_zero_of_nsmul_eq_zero (p l : ℕ) (n : ℕ) (d : Additive (FamiliesModLocallyTorsion K p l)) (hn : n ≠ 0) (h : n • d = 0) :
    d = 0 := by
  obtain ⟨f, hf0⟩ := QuotientGroup.mk_surjective (Additive.toMul d)
  have hd : d = Additive.ofMul (QuotientGroup.mk f : FamiliesModLocallyTorsion K p l) := by rw [hf0]; rfl
  subst hd
  have h' : (QuotientGroup.mk f : FamiliesModLocallyTorsion K p l) ^ n = 1 := by
    have := congrArg Additive.toMul h
    rwa [toMul_nsmul, toMul_ofMul, toMul_zero] at this
  rw [← QuotientGroup.mk_pow] at h'
  obtain ⟨n', hn', U, hU, h1, hf⟩ := (mk_one_iff p l _).1 h'
  have hm : (QuotientGroup.mk f : FamiliesModLocallyTorsion K p l) = 1 :=
    (mk_one_iff p l f).2 ⟨n * n', Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hn (by omega)),
      U, hU, h1, fun b hb g hg hgb => by rw [pow_mul]; exact hf b hb g hg hgb⟩
  rw [hm]; rfl

end KummerTwistRatio
end G
end PadicSections
