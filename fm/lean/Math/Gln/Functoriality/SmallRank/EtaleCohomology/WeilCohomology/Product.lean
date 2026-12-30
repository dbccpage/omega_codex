import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.AdicCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ConstantCoefficients
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.SkyscraperProducts
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct
noncomputable section
namespace EtaleCohomologyTheory
variable (l : ℕ) [Fact l.Prime] {X Y : SmallScheme₂}
instance (n : ℕ) : Coef (ZMod (l ^ (n + 1))) l (n + 1) := ⟨Fact.out, n.succ_pos, ⟨RingEquiv.refl _⟩⟩
abbrev ZModSheafCohomology (X : SmallScheme₂) (n i : ℕ) : Type := ConstantSheafCohomology X (ModuleCat.of (ZMod (l ^ n)) (ZMod (l ^ n))) i
def zmodPowRestrictScalars (n : ℕ) : RestrictScalarsIdentification (PadicInt.toZModPow n) (Zn l n) (ModuleCat.of (ZMod (l ^ n)) (ZMod (l ^ n))) :=
  ⟨AddEquiv.refl _, fun _ _ => rfl⟩
variable {l}
def cmp (X : SmallScheme₂) (n i : ℕ) : ZModSheafCohomology l X n i ≃+ TorsionEtaleCohomology l X n i := (zmodPowRestrictScalars l n).chg X i
theorem cmp_toZModPow_smul (X : SmallScheme₂) (n i : ℕ) (c : ℤ_[l]) (z : ZModSheafCohomology l X n i) :
    cmp X n i (PadicInt.toZModPow n c • z) = c • cmp X n i z := (zmodPowRestrictScalars l n).chg_smul i c z
theorem cmp_symm_smul_toZModPow (X : SmallScheme₂) (n i : ℕ) (c : ℤ_[l]) (x : TorsionEtaleCohomology l X n i) :
    (cmp X n i).symm (c • x) = PadicInt.toZModPow n c • (cmp X n i).symm x := by
  apply (cmp X n i).injective
  rw [cmp_toZModPow_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
def mulN {n i j : ℕ} (k : ℕ) (h : i + j = k) : TorsionEtaleCohomology l X n i →ₗ[ℤ_[l]] TorsionEtaleCohomology l X n j →ₗ[ℤ_[l]] TorsionEtaleCohomology l X n k :=
  LinearMap.mk₂ ℤ_[l] (fun x y => cmp X n k (((cmp X n i).symm x).comp ((cmp X n j).symm y) h))
    (fun _ _ _ => by simp only [map_add, Ext.add_comp])
    (fun _ _ _ => by simp only [cmp_symm_smul_toZModPow, Ext.smul_comp, cmp_toZModPow_smul])
    (fun _ _ _ => by simp only [map_add, Ext.comp_add])
    (fun _ _ _ => by simp only [cmp_symm_smul_toZModPow, Ext.comp_smul, cmp_toZModPow_smul])
theorem mulN_def {n i j k : ℕ} (h : i + j = k) (x : TorsionEtaleCohomology l X n i) (y : TorsionEtaleCohomology l X n j) :
    mulN k h x y = cmp X n k (((cmp X n i).symm x).comp ((cmp X n j).symm y) h) := rfl
theorem zn_r_trans {n m k : ℕ} (h : m ≤ n) (h' : k ≤ m) : Zn.r (l := l) h ≫ Zn.r h' = Zn.r (h'.trans h) := by
  ext x
  change ZMod.castHom (pow_dvd_pow l h') (ZMod (l ^ k)) (ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)) x) =
    ZMod.castHom (pow_dvd_pow l (h'.trans h)) (ZMod (l ^ k)) x
  exact RingHom.congr_fun (Subsingleton.elim ((ZMod.castHom (pow_dvd_pow l h') (ZMod (l ^ k))).comp
    (ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)))) (ZMod.castHom _ _)) x
theorem red_red {n m k : ℕ} (h : m ≤ n) (h' : k ≤ m) (i : ℕ) (x : TorsionEtaleCohomology l X n i) :
    red X h' i (red X h i x) = red X (h'.trans h) i x := by
  unfold red; rw [← LinearMap.comp_apply, ← ConstantSheafCohomology.map_comp, zn_r_trans]
theorem red_self (n i : ℕ) (x : TorsionEtaleCohomology l X n i) : red X le_rfl i x = x := by
  have : Zn.r (l := l) (le_refl n) = 𝟙 _ := by
    ext x
    change ZMod.castHom (pow_dvd_pow l (le_refl n)) (ZMod (l ^ n)) x = x
    exact RingHom.congr_fun (Subsingleton.elim (ZMod.castHom _ (ZMod (l ^ n))) (RingHom.id _)) x
  unfold red; rw [this, ConstantSheafCohomology.map_id]; rfl
theorem TorsionEtaleCohomology.pow_smul (n i : ℕ) (x : TorsionEtaleCohomology l X n i) : (l : ℤ_[l]) ^ n • x = 0 := by
  rw [← AddEquiv.apply_symm_apply (cmp X n i) x, ← cmp_toZModPow_smul]
  have : PadicInt.toZModPow n ((l : ℤ_[l]) ^ n) = 0 := by
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  rw [this, zero_smul, map_zero]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct
noncomputable section
namespace EtaleCohomologyTheory
variable (l : ℕ) [Fact l.Prime] {X Y : SmallScheme₂}
variable {l}
theorem etaleExt_map_eq_comp_mk {Λ : Type} [CommRing Λ] {M N : ModuleCat.{0} Λ} (a : M ⟶ N) (i : ℕ) (x : ConstantSheafCohomology X M i) :
    ConstantSheafCohomology.map X a i x = x.comp (Ext.mk₀ ((cst Λ X).map a)) (add_zero i) := rfl
theorem chg_congr {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ₁ σ₂ : Λ →+* Λ'} (hσ : σ₁ = σ₂)
    {N : ModuleCat.{0} Λ} {M : ModuleCat.{0} Λ'} (r₁ : RestrictScalarsIdentification σ₁ N M) (r₂ : RestrictScalarsIdentification σ₂ N M) (he : ∀ x, r₁.e x = r₂.e x)
    (i : ℕ) (x : ConstantSheafCohomology X M i) : r₁.chg X i x = r₂.chg X i x := by
  subst hσ
  obtain ⟨e₁, s₁⟩ := r₁
  obtain ⟨e₂, s₂⟩ := r₂
  have : e₁ = e₂ := AddEquiv.ext he
  subst this
  rfl
variable (l)
def zmodPowReduction {n m : ℕ} (e : m ≤ n) : ZMod (l ^ n) →+* ZMod (l ^ m) := ZMod.castHom (pow_dvd_pow l e) (ZMod (l ^ m))
def zmodPowRestrictModule {n m : ℕ} (e : m ≤ n) : ModuleCat.{0} (ZMod (l ^ n)) :=
  (ModuleCat.restrictScalars (zmodPowReduction l e)).obj (ModuleCat.of (ZMod (l ^ m)) (ZMod (l ^ m)))
def zmodPowRestrictIdent {n m : ℕ} (e : m ≤ n) : RestrictScalarsIdentification (zmodPowReduction l e) (zmodPowRestrictModule l e) (ModuleCat.of (ZMod (l ^ m)) (ZMod (l ^ m))) :=
  ⟨AddEquiv.refl _, fun _ _ => rfl⟩
def zmodPowReductionMap {n m : ℕ} (e : m ≤ n) : ModuleCat.of (ZMod (l ^ n)) (ZMod (l ^ n)) ⟶ zmodPowRestrictModule l e :=
  letI : Module (ZMod (l ^ n)) (ZMod (l ^ m)) := Module.compHom _ (zmodPowReduction l e)
  ModuleCat.ofHom (Y := ZMod (l ^ m)) (X := ZMod (l ^ n))
    { toFun := zmodPowReduction l e
      map_add' := map_add _
      map_smul' := fun a x => map_mul (zmodPowReduction l e) a x }
def zmodPowPadicIdent {n m : ℕ} (e : m ≤ n) : RestrictScalarsIdentification (PadicInt.toZModPow n) (Zn l m) (zmodPowRestrictModule l e) :=
  ⟨AddEquiv.refl (ZMod (l ^ m)), fun r x => by
    change (zmodPowReduction l e (PadicInt.toZModPow n r) * (show ZMod (l ^ m) from x) : ZMod (l ^ m)) =
      PadicInt.toZModPow m r * (show ZMod (l ^ m) from x)
    rw [← PadicInt.zmod_cast_comp_toZModPow m n e]; rfl⟩
variable {l}
theorem cmp_red {n m : ℕ} (e : m ≤ n) (j : ℕ) (z : ZModSheafCohomology l X n j) :
    cmp X m j (((zmodPowRestrictIdent l e).chg X j).symm (ConstantSheafCohomology.map X (zmodPowReductionMap l e) j z)) = red X e j (cmp X n j z) := by
  unfold cmp
  rw [chg_congr (show PadicInt.toZModPow m = (zmodPowReduction l e).comp (PadicInt.toZModPow n) from
      (PadicInt.zmod_cast_comp_toZModPow m n e).symm) (zmodPowRestrictScalars l m)
    ((zmodPowPadicIdent l e).trans (zmodPowRestrictIdent l e)) (fun _ => rfl), RestrictScalarsIdentification.chg_trans, AddEquiv.apply_symm_apply]
  exact RestrictScalarsIdentification.chg_map (zmodPowRestrictScalars l n) (zmodPowPadicIdent l e) (zmodPowReductionMap l e) (Zn.r e) (fun _ => rfl) j z
theorem symm_red {n m : ℕ} (e : m ≤ n) (j : ℕ) (x : TorsionEtaleCohomology l X n j) : (cmp X m j).symm (red X e j x) =
    ((zmodPowRestrictIdent l e).chg X j).symm (ConstantSheafCohomology.map X (zmodPowReductionMap l e) j ((cmp X n j).symm x)) := by
  apply (cmp X m j).injective
  rw [AddEquiv.apply_symm_apply, cmp_red, AddEquiv.apply_symm_apply]
theorem chg_symm_reduction_comp {n m i j k : ℕ} (e : m ≤ n) (h : i + j = k) (x' : ZModSheafCohomology l X n i) (y' : ZModSheafCohomology l X n j) :
    ((zmodPowRestrictIdent l e).chg X k).symm (ConstantSheafCohomology.map X (zmodPowReductionMap l e) k (x'.comp y' h)) =
      (((zmodPowRestrictIdent l e).chg X i).symm (ConstantSheafCohomology.map X (zmodPowReductionMap l e) i x')).comp
        (((zmodPowRestrictIdent l e).chg X j).symm (ConstantSheafCohomology.map X (zmodPowReductionMap l e) j y')) h := by
  apply ((zmodPowRestrictIdent l e).chg X k).injective
  rw [AddEquiv.apply_symm_apply, RestrictScalarsIdentification.chg_comp (zmodPowRestrictIdent l e) (zmodPowRestrictIdent l e), AddEquiv.apply_symm_apply]
  have h1 : ConstantSheafCohomology.map X (zmodPowReductionMap l e) k (x'.comp y' h) = x'.comp (ConstantSheafCohomology.map X (zmodPowReductionMap l e) j y') h := by
    rw [etaleExt_map_eq_comp_mk, etaleExt_map_eq_comp_mk, Ext.comp_assoc_of_third_deg_zero]
  have ha : (zmodPowReductionMap l e) (1 : ZMod (l ^ n)) = (zmodPowRestrictIdent l e).e (1 : ZMod (l ^ m)) := by
    change zmodPowReduction l e 1 = (1 : ZMod (l ^ m)); exact map_one _
  generalize hw0 : ((zmodPowRestrictIdent l e).chg X j).symm (ConstantSheafCohomology.map X (zmodPowReductionMap l e) j y') = w
  have hw : ConstantSheafCohomology.map X (zmodPowReductionMap l e) j y' =
      (Ext.mk₀ ((cst _ X).map (zmodPowReductionMap l e))).comp ((zmodPowRestrictIdent l e).ext (zmodPowRestrictIdent l e) w) (zero_add j) := by
    rw [← RestrictScalarsIdentification.chg_eq_ext (zmodPowRestrictIdent l e) (zmodPowRestrictIdent l e) (zmodPowReductionMap l e) ha j w, ← hw0, AddEquiv.apply_symm_apply]
  rw [h1, hw, etaleExt_map_eq_comp_mk, Ext.comp_assoc_of_second_deg_zero]
theorem red_mul {n m i j k : ℕ} (e : m ≤ n) (h : i + j = k) (x : TorsionEtaleCohomology l X n i) (y : TorsionEtaleCohomology l X n j) :
    red X e k (mulN k h x y) = mulN k h (red X e i x) (red X e j y) := by
  rw [mulN_def, mulN_def, symm_red, symm_red, ← chg_symm_reduction_comp, cmp_red]
end EtaleCohomologyTheory
end
end
