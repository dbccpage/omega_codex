import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.FiniteEtaleTrace
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.FiniteLevel
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.CoefficientChange
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.DegreeZero
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Continuity
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Product
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.AdicCohomology
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime]
abbrev padicLinearSum {A B : ModuleCat.{0} ℚ_[l]} {I : Type} [Fintype I] (v : I → (A →ₗ[ℚ_[l]] B)) : A →ₗ[ℚ_[l]] B :=
  ∑ j, v j
theorem additive_map_sum_linearMap {A B : ModuleCat.{0} ℚ_[l]} {Q : Type} [AddCommMonoid Q] {I : Type} [Fintype I]
    (Φ : Q → (A →ₗ[ℚ_[l]] B)) (h0 : Φ 0 = 0) (hadd : ∀ p q, Φ (p + q) = Φ p + Φ q) (v : I → Q) :
    Φ (∑ j, v j) = ∑ j, Φ (v j) :=
  map_sum ({ toFun := Φ, map_zero' := h0, map_add' := hadd } : Q →+ (A →ₗ[ℚ_[l]] B)) v Finset.univ
section abs
variable {M N P : Type} [AddCommMonoid M] [Module ℤ_[l] M] [AddCommMonoid N] [Module ℤ_[l] N]
  [AddCommMonoid P] [Module ℤ_[l] P]
variable (l) in
abbrev padicBaseChangeObj (M : Type) [AddCommMonoid M] [Module ℤ_[l] M] : ModuleCat.{0} ℚ_[l] :=
  ModuleCat.of ℚ_[l] (ℚ_[l] ⊗[ℤ_[l]] M)
abbrev padicBaseChangeMap (f : M →ₗ[ℤ_[l]] N) : padicBaseChangeObj l M →ₗ[ℚ_[l]] padicBaseChangeObj l N := f.baseChange ℚ_[l]
theorem padicBaseChangeMap_id {h : M →ₗ[ℤ_[l]] M} (e : h = LinearMap.id) : padicBaseChangeMap h = LinearMap.id := by
  subst e; exact LinearMap.baseChange_id
theorem padicBaseChangeMap_comp {h : M →ₗ[ℤ_[l]] P} {g : N →ₗ[ℤ_[l]] P} {f : M →ₗ[ℤ_[l]] N} (e : h = g ∘ₗ f) :
    padicBaseChangeMap h = padicBaseChangeMap g ∘ₗ padicBaseChangeMap f := by
  subst e; exact LinearMap.baseChange_comp f g
theorem padicBaseChangeMap_comp_eq_sum {I : Type} [Fintype I] {g : N →ₗ[ℤ_[l]] P} {f : M →ₗ[ℤ_[l]] N} {h : I → (M →ₗ[ℤ_[l]] P)}
    (e : ∀ x, g (f x) = ∑ j, h j x) : padicBaseChangeMap g ∘ₗ padicBaseChangeMap f = padicLinearSum (A := padicBaseChangeObj l M) (B := padicBaseChangeObj l P) fun j => padicBaseChangeMap (h j) := by
  have e' : g ∘ₗ f = ∑ j, h j := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, e, LinearMap.sum_apply]
  rw [← padicBaseChangeMap_comp rfl, e']
  exact map_sum (LinearMap.baseChangeHom ℤ_[l] ℚ_[l] M P) h Finset.univ
theorem padicBaseChangeMap_comp_eq_natCast_smul {g : N →ₗ[ℤ_[l]] M} {f : M →ₗ[ℤ_[l]] N} (m : ℕ) (e : g ∘ₗ f = (m : ℤ_[l]) • LinearMap.id) :
    padicBaseChangeMap g ∘ₗ padicBaseChangeMap f = (m : ℚ_[l]) • LinearMap.id := by
  rw [← padicBaseChangeMap_comp rfl, e]
  refine LinearMap.ext fun u => ?_
  change LinearMap.baseChange ℚ_[l] ((m : ℤ_[l]) • (LinearMap.id : M →ₗ[ℤ_[l]] M)) u = (m : ℚ_[l]) • u
  rw [LinearMap.baseChange_smul, LinearMap.baseChange_id, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  rfl
theorem padicBaseChangeObj_finite [Module.Finite ℤ_[l] M] : Module.Finite ℚ_[l] (padicBaseChangeObj l M) :=
  inferInstanceAs (Module.Finite ℚ_[l] (ℚ_[l] ⊗[ℤ_[l]] M))
theorem padicBaseChangeObj_subsingleton [Subsingleton M] : Subsingleton (padicBaseChangeObj l M) :=
  inferInstanceAs (Subsingleton (ℚ_[l] ⊗[ℤ_[l]] M))
end abs
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime] {X Y : SmallScheme₂}
theorem levelCohomologyEquiv_apply (n i : ℕ) (x : TorsionEtaleCohomology l X n i) :
    levelCohomologyEquiv X n i x = extCohomologyEquiv X (ModuleCat.of (ZMod (l ^ n)) (ZMod (l ^ n))) i ((cmp X n i).symm x) := rfl
theorem cmp_symm_padicInt_smul (n i : ℕ) (r : ℤ_[l]) (x : TorsionEtaleCohomology l X n i) :
    (cmp X n i).symm (r • x) = (PadicInt.toZModPow n r : ZMod (l ^ n)) • (cmp X n i).symm x := by
  apply (cmp X n i).injective
  rw [AddEquiv.apply_symm_apply]
  have := RestrictScalarsIdentification.chg_smul (zmodPowRestrictScalars l n) (X := X) i r ((cmp X n i).symm x)
  exact (this.trans (congrArg (r • ·) ((cmp X n i).apply_symm_apply x))).symm
theorem levelCohomologyEquiv_smul (n i : ℕ) (r : ℤ_[l]) (x : TorsionEtaleCohomology l X n i) :
    levelCohomologyEquiv X n i (r • x) = (PadicInt.toZModPow n r : ZMod (l ^ n)) • levelCohomologyEquiv X n i x := by
  rw [levelCohomologyEquiv_apply, levelCohomologyEquiv_apply, cmp_symm_padicInt_smul, map_smul]
theorem finiteLevel_cmp_pull (f : X ⟶ Y) (n i : ℕ) (x : TorsionEtaleCohomology l Y n i) :
    (cmp X n i).symm (ConstantSheafCohomology.pull f _ i x) = ConstantSheafCohomology.pull f _ i ((cmp Y n i).symm x) := by
  apply (cmp X n i).injective
  rw [AddEquiv.apply_symm_apply]
  have := RestrictScalarsIdentification.chg_pull (zmodPowRestrictScalars l n) f i ((cmp Y n i).symm x)
  exact (this.trans (congrArg _ ((cmp Y n i).apply_symm_apply x))).symm
theorem levelCohomologyEquiv_pull (f : X ⟶ Y) (n i : ℕ) (x : TorsionEtaleCohomology l Y n i) :
    levelCohomologyEquiv X n i (ConstantSheafCohomology.pull f _ i x) = puL _ f i (levelCohomologyEquiv Y n i x) := by
  rw [levelCohomologyEquiv_apply, levelCohomologyEquiv_apply, finiteLevel_cmp_pull, extCohomologyEquiv_pull]; rfl
theorem cmp_symm_tr (c : X ⟶ Y) [IsFinite c] [Etale c] (n i : ℕ) (x : TorsionEtaleCohomology l X n i) :
    (cmp Y n i).symm (ConstantSheafCohomology.tr c _ i x) = ConstantSheafCohomology.tr c _ i ((cmp X n i).symm x) := by
  apply (cmp Y n i).injective
  rw [AddEquiv.apply_symm_apply]
  have := RestrictScalarsIdentification.chg_tr (zmodPowRestrictScalars l n) c (exists_isTrSh_one c) i ((cmp X n i).symm x)
  exact (this.trans (congrArg _ ((cmp X n i).apply_symm_apply x))).symm
theorem levelCohomologyEquiv_tr (c : X ⟶ Y) [IsFinite c] [Etale c] (n i : ℕ) {P : D (ZMod (l ^ n)) Y}
    {φ : DerivedArrowOver c 0 (done _ X) P} (hφ : φ.IsPush) {τ : DerivedArrowOver (𝟙 Y) 0 (done _ Y) P} (hτ : IsTr φ τ) (x : TorsionEtaleCohomology l X n i) :
    levelCohomologyEquiv Y n i (ConstantSheafCohomology.tr c _ i x) = trL hφ τ i (levelCohomologyEquiv X n i x) := by
  rw [levelCohomologyEquiv_apply, levelCohomologyEquiv_apply, cmp_symm_tr]
  set w := (LinearEquiv.ofBijective (φ.actLinearMap i i) (hφ.acyc i i (zero_add _))).symm (extCohomologyEquiv X _ i ((cmp X n i).symm x))
  have hw : φ.act w i = extCohomologyEquiv X _ i ((cmp X n i).symm x) :=
    (LinearEquiv.ofBijective (φ.actLinearMap i i) (hφ.acyc i i (zero_add _))).apply_symm_apply _
  rw [extCohomologyEquiv_tr₂ c hφ hτ i _ w hw]; rfl
theorem levelCohomologyEquiv_mul {n i j k : ℕ} (h : i + j = k) (x : TorsionEtaleCohomology l X n i) (y : TorsionEtaleCohomology l X n j) :
    levelCohomologyEquiv X n k (mulN k h x y) = (levelCohomologyEquiv X n j y).comp (levelCohomologyEquiv X n i x) (𝟙 X) k := by
  rw [levelCohomologyEquiv_apply, levelCohomologyEquiv_apply, levelCohomologyEquiv_apply]
  simp only [mulN, LinearMap.mk₂_apply, AddEquiv.symm_apply_apply]
  rw [extCohomologyEquiv_mul]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime] {X Y : SmallScheme₂}
def poincareFunctional (l : ℕ) [Fact l.Prime] (d N : ℕ) : ∀ ⦃X : SmallScheme₂⦄ (_ : X ⟶ Sp Qb),
    EtaleHypercohomology (done (ZMod (l ^ (N + 1))) X) (2 * d) →ₗ[ZMod (l ^ (N + 1))] ZMod (l ^ (N + 1)) :=
  (poincare_gal (Λ := ZMod (l ^ (N + 1))) (κ := Qb) (natCast_Qb_ne_zero (l := l)) d).choose
theorem poincareFunctional_spec (l : ℕ) [Fact l.Prime] (d N : ℕ) :
    (∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp Qb), Good (ZMod (l ^ (N + 1))) d f → Perfect (poincareFunctional l d N f)) ∧
    (∀ ⦃X Y : SmallScheme₂⦄ (f : Y ⟶ Sp Qb) (c : X ⟶ Y) [IsFinite c] [Etale c], Good (ZMod (l ^ (N + 1))) d f →
      ∀ ⦃P : D (ZMod (l ^ (N + 1))) Y⦄ (φ : DerivedArrowOver c 0 (done _ X) P) (τ : DerivedArrowOver (𝟙 Y) 0 (done _ Y) P), φ.IsPush → IsTr φ τ →
      ∀ w : EtaleHypercohomology P (2 * d), poincareFunctional l d N f (τ.act w _) = poincareFunctional l d N (c ≫ f) (φ.act w _)) ∧
    ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp Qb), Good (ZMod (l ^ (N + 1))) d f → ∀ (σ : Qb ≃+* Qb) (γ : X ⟶ X),
      IsPullback γ f f (specMapOfRingHom₂ σ.toRingHom) → ∀ a : ℕ, (∀ ζ : Qb, ζ ^ (l ^ (N + 1)) = 1 → σ ζ = ζ ^ a) →
      ∀ w : EtaleHypercohomology (done (ZMod (l ^ (N + 1))) X) (2 * d),
        (a : ZMod (l ^ (N + 1))) ^ d * poincareFunctional l d N f ((DerivedArrowOver.u γ).act w _) = poincareFunctional l d N f w :=
  (poincare_gal (Λ := ZMod (l ^ (N + 1))) (κ := Qb) (natCast_Qb_ne_zero (l := l)) d).choose_spec
def poincareFunctionalPadic (d N : ℕ) (f : X ⟶ Sp Qb) : TorsionEtaleCohomology l X (N + 1) (2 * d) →ₗ[ℤ_[l]] Zn l (N + 1) where
  toFun x := poincareFunctional l d N f (levelCohomologyEquiv X (N + 1) (2 * d) x)
  map_add' x y := by rw [map_add, map_add]; rfl
  map_smul' r x := by rw [levelCohomologyEquiv_smul, map_smul]; rfl
theorem poincareFunctionalPadic_apply (d N : ℕ) (f : X ⟶ Sp Qb) (x : TorsionEtaleCohomology l X (N + 1) (2 * d)) :
    poincareFunctionalPadic d N f x = poincareFunctional l d N f (levelCohomologyEquiv X (N + 1) (2 * d) x) := rfl
theorem neZero_prime_pow₄ (n : ℕ) : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
theorem pow_smul_zn_eq_zero {n : ℕ} (z : Zn l n) : (l : ℤ_[l]) ^ n • z = 0 := by
  have : ∀ z : ZMod (l ^ n), PadicInt.toZModPow n ((l : ℤ_[l]) ^ n) * z = 0 := fun z => by
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  exact this z
theorem zn_r_r {n m k : ℕ} (h : m ≤ n) (h' : k ≤ m) (z : Zn l n) : Zn.r h' (Zn.r h z) = Zn.r (h'.trans h) z :=
  DFunLike.congr_fun (ZMod.castHom_comp (pow_dvd_pow l h') (pow_dvd_pow l h)) z
theorem exists_zn_r_section {M K : ℕ} (h : M ≤ K) : ∃ s : Zn l M → Zn l K,
    ∀ a, Zn.r h (s a) = a ∧ ((l : ℤ_[l]) ^ (K - M) • s a = 0 → a = 0) := by
  have := neZero_prime_pow₄ (l := l) M
  have key : ∀ a : ZMod (l ^ M), ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ M)) (a.val : ZMod (l ^ K)) = a ∧
      (PadicInt.toZModPow K ((l : ℤ_[l]) ^ (K - M)) * (a.val : ZMod (l ^ K)) = 0 → a = 0) := fun a => by
    refine ⟨by rw [map_natCast, ZMod.natCast_zmod_val], fun h0 => ?_⟩
    rw [map_pow, map_natCast, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
    have h2 : l ^ (K - M) * l ^ M = l ^ K := by rw [← pow_add, Nat.sub_add_cancel h]
    have h3 := Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : l.Prime).pos _) ((dvd_of_eq h2).trans h0)
    exact (ZMod.val_eq_zero a).1 (Nat.eq_zero_of_dvd_of_lt h3 (ZMod.val_lt a))
  exact ⟨fun a => ((ZMod.val (n := l ^ M) a : ℕ) : ZMod (l ^ K)), key⟩
theorem pow_smul_eq_zero_of_zn_r_eq_zero {M K : ℕ} (h : M ≤ K) (z : Zn l K) (hz : Zn.r h z = 0) : (l : ℤ_[l]) ^ (K - M) • z = 0 := by
  have := neZero_prime_pow₄ (l := l) K
  have key : ∀ z : ZMod (l ^ K), ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ M)) z = 0 →
      PadicInt.toZModPow K ((l : ℤ_[l]) ^ (K - M)) * z = 0 := fun z hz => by
    obtain ⟨v, rfl⟩ : ∃ v : ℕ, (v : ZMod (l ^ K)) = z := ⟨_, ZMod.natCast_zmod_val z⟩
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at hz
    rw [map_pow, map_natCast, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have h2 : l ^ K = l ^ (K - M) * l ^ M := by rw [← pow_add, Nat.sub_add_cancel h]
    exact (dvd_of_eq h2).trans (Nat.mul_dvd_mul_left _ hz)
  exact key z hz
open Classical in
def inducedPoincareFunctional (d N m : ℕ) (f : X ⟶ Sp Qb) (y : TorsionEtaleCohomology l X m (2 * d)) : Zn l m :=
  if h : m ≤ N + 1 then (if hs : ∃ x, red X h _ x = y then Zn.r h (poincareFunctionalPadic d N f hs.choose) else 0) else 0
theorem torsionCohomology_subsingleton_two_mul_add_one {d : ℕ} {f : X ⟶ Sp Qb} (hf : UnitarySimilitudeShimura.SP d f) : ∀ n, Subsingleton (TorsionEtaleCohomology l X n (2 * d + 1)) :=
  fun n => TorsionEtaleCohomology.torsionCohomology_subsingleton_of_SP hf n _ (by omega)
theorem inducedPoincareFunctional_red {d N m : ℕ} {f : X ⟶ Sp Qb} (hf : UnitarySimilitudeShimura.SP d f) (h : m ≤ N + 1) (x : TorsionEtaleCohomology l X (N + 1) (2 * d)) :
    inducedPoincareFunctional d N m f (red X h _ x) = Zn.r h (poincareFunctionalPadic d N f x) := by
  have hs : ∃ x', red X h _ x' = red X h _ x := ⟨x, rfl⟩
  unfold inducedPoincareFunctional
  rw [dif_pos h, dif_pos hs]
  obtain ⟨z, hz⟩ := red_ker (2 * d) (torsionCohomology_subsingleton_two_mul_add_one hf) h (hs.choose - x) (by rw [map_sub, hs.choose_spec, sub_self])
  rw [sub_eq_iff_eq_add.mp hz, map_add, map_smul, map_add, map_smul, pow_smul_zn_eq_zero, zero_add]
def atTopUltrafilter : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
theorem eventually_ge_atTopUltrafilter (k : ℕ) : ∀ᶠ N in (atTopUltrafilter : Filter ℕ), k ≤ N :=
  Ultrafilter.of_le _ (Filter.eventually_ge_atTop k)
theorem exists_eventually_eq_atTopUltrafilter {α : Type} [Finite α] (g : ℕ → α) : ∃ a, ∀ᶠ N in (atTopUltrafilter : Filter ℕ), g N = a := by
  obtain ⟨a, ha⟩ := (atTopUltrafilter.map g).eq_pure_of_finite
  refine ⟨a, ?_⟩
  have : ({a} : Set α) ∈ (atTopUltrafilter.map g) := by rw [ha]; exact Ultrafilter.mem_pure.2 rfl
  exact Ultrafilter.mem_map.1 this
def ultrafilterLimit₂ {α : Type} [Finite α] (g : ℕ → α) : α := (exists_eventually_eq_atTopUltrafilter g).choose
theorem ultrafilterLimit₂_spec {α : Type} [Finite α] (g : ℕ → α) : ∀ᶠ N in (atTopUltrafilter : Filter ℕ), g N = ultrafilterLimit₂ g :=
  (exists_eventually_eq_atTopUltrafilter g).choose_spec
instance finite_zn (n : ℕ) : Finite (Zn l n) := by
  have := neZero_prime_pow₄ (l := l) n
  exact inferInstanceAs (Finite (ZMod (l ^ n)))
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime] {X Y : SmallScheme₂}
theorem ultrafilterLimit_eq_of_eventually {α : Type} [Finite α] {g : ℕ → α} {a : α} (h : ∀ᶠ N in (atTopUltrafilter : Filter ℕ), g N = a) :
    ultrafilterLimit₂ g = a := by
  obtain ⟨N, h1, h2⟩ := (h.and (ultrafilterLimit₂_spec g)).exists
  rw [← h1, h2]
section
variable {d N m : ℕ} {f : X ⟶ Sp Qb} (hf : UnitarySimilitudeShimura.SP d f)
include hf
theorem inducedPoincareFunctional_add (h : m ≤ N + 1) (y y' : TorsionEtaleCohomology l X m (2 * d)) :
    inducedPoincareFunctional d N m f (y + y') = inducedPoincareFunctional d N m f y + inducedPoincareFunctional d N m f y' := by
  obtain ⟨x, rfl⟩ := red_surj (2 * d) (torsionCohomology_subsingleton_two_mul_add_one hf) h y
  obtain ⟨x', rfl⟩ := red_surj (2 * d) (torsionCohomology_subsingleton_two_mul_add_one hf) h y'
  rw [← map_add, inducedPoincareFunctional_red hf h, inducedPoincareFunctional_red hf h, inducedPoincareFunctional_red hf h, map_add, map_add]
theorem inducedPoincareFunctional_smul (h : m ≤ N + 1) (r : ℤ_[l]) (y : TorsionEtaleCohomology l X m (2 * d)) :
    inducedPoincareFunctional d N m f (r • y) = r • inducedPoincareFunctional d N m f y := by
  obtain ⟨x, rfl⟩ := red_surj (2 * d) (torsionCohomology_subsingleton_two_mul_add_one hf) h y
  rw [← map_smul, inducedPoincareFunctional_red hf h, inducedPoincareFunctional_red hf h, map_smul, map_smul]
end
open Classical in
def limitPoincareFunctional (l : ℕ) [Fact l.Prime] (d : ℕ) ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp Qb) (m : ℕ) :
    TorsionEtaleCohomology l X m (2 * d) →ₗ[ℤ_[l]] Zn l m :=
  if hf : UnitarySimilitudeShimura.SP d f then
    { toFun := fun y => ultrafilterLimit₂ fun N => inducedPoincareFunctional d N m f y
      map_add' := fun y y' => ultrafilterLimit_eq_of_eventually (((eventually_ge_atTopUltrafilter m).and ((ultrafilterLimit₂_spec fun N => inducedPoincareFunctional d N m f y).and
        (ultrafilterLimit₂_spec fun N => inducedPoincareFunctional d N m f y'))).mono fun N ⟨hN, h1, h2⟩ => by
          rw [inducedPoincareFunctional_add hf (by omega), h1, h2])
      map_smul' := fun r y => ultrafilterLimit_eq_of_eventually (((eventually_ge_atTopUltrafilter m).and
        (ultrafilterLimit₂_spec fun N => inducedPoincareFunctional d N m f y)).mono fun N ⟨hN, h1⟩ => by
          rw [inducedPoincareFunctional_smul hf (by omega), h1]; rfl) }
  else 0
section
variable {d m : ℕ} {f : X ⟶ Sp Qb} (hf : UnitarySimilitudeShimura.SP d f)
include hf
theorem limitPoincareFunctional_apply (y : TorsionEtaleCohomology l X m (2 * d)) : limitPoincareFunctional l d f m y = ultrafilterLimit₂ fun N => inducedPoincareFunctional d N m f y := by
  rw [limitPoincareFunctional, dif_pos hf]; rfl
theorem limitPoincareFunctional_ev (m : ℕ) : ∀ᶠ N in (atTopUltrafilter : Filter ℕ), ∃ h : m ≤ N + 1,
    ∀ x : TorsionEtaleCohomology l X (N + 1) (2 * d), limitPoincareFunctional l d f m (red X h _ x) = Zn.r h (poincareFunctionalPadic d N f x) := by
  have := allFin_of_smoothProper (l := l) hf m (2 * d)
  have hall : ∀ᶠ N in (atTopUltrafilter : Filter ℕ), ∀ y : TorsionEtaleCohomology l X m (2 * d), inducedPoincareFunctional d N m f y = limitPoincareFunctional l d f m y :=
    Filter.eventually_all.2 fun y => by rw [limitPoincareFunctional_apply hf]; exact ultrafilterLimit₂_spec _
  refine ((eventually_ge_atTopUltrafilter m).and hall).mono fun N ⟨hN, h1⟩ => ⟨by omega, fun x => ?_⟩
  rw [← h1, inducedPoincareFunctional_red hf]
end
theorem limitPoincareFunctional_red {d : ℕ} {f : X ⟶ Sp Qb} (hf : UnitarySimilitudeShimura.SP d f) (n m : ℕ) (e : m ≤ n) (x : TorsionEtaleCohomology l X n (2 * d)) :
    Zn.r e (limitPoincareFunctional l d f n x) = limitPoincareFunctional l d f m (red X e _ x) := by
  obtain ⟨N, ⟨h1, k1⟩, ⟨h2, k2⟩⟩ := ((limitPoincareFunctional_ev (l := l) hf n).and (limitPoincareFunctional_ev (l := l) hf m)).exists
  obtain ⟨x, rfl⟩ := red_surj (2 * d) (torsionCohomology_subsingleton_two_mul_add_one hf) h1 x
  rw [k1, red_red, k2, zn_r_r]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime] {X Y : SmallScheme₂}
structure TrFam (l : ℕ) [Fact l.Prime] (d : ℕ) where
  t : ∀ ⦃X : SmallScheme₂⦄ (_ : X ⟶ Sp Qb) (n : ℕ), TorsionEtaleCohomology l X n (2 * d) →ₗ[ℤ_[l]] Zn l n
  perf : ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp Qb), UnitarySimilitudeShimura.SP d f → ∀ n, ∃ t' : EtaleHypercohomology (done (ZMod (l ^ (n + 1))) X) (2 * d) →ₗ[_] ZMod (l ^ (n + 1)),
    Perfect t' ∧ ∀ x, t' (levelCohomologyEquiv X (n + 1) (2 * d) x) = t f (n + 1) x
  red : ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp Qb), UnitarySimilitudeShimura.SP d f → ∀ n m (e : m ≤ n) x, Zn.r e (t f n x) = t f m (red X e _ x)
  tr : ∀ ⦃X Y : SmallScheme₂⦄ (f : Y ⟶ Sp Qb) (c : X ⟶ Y), UnitarySimilitudeShimura.SP d f → UnitarySimilitudeShimura.IsFiniteEtale c → ∀ n x,
    t f n (ConstantSheafCohomology.tr c _ _ x) = t (c ≫ f) n x
  gal : ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp Qb), UnitarySimilitudeShimura.SP d f → ∀ (g : G) (γ : X ⟶ X), IsPullback γ f f (specMapOfRingHom₂ (g : Qb →+* Qb)) →
    ∀ n x, ((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) ^ d • t f n (ConstantSheafCohomology.pull γ _ _ x) = t f n x
section perf
variable {Λ : Type} [CommRing Λ]
theorem perf_inj {e : ℤ} {t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ} (ht : Perfect t) (i j : ℤ) (h : j + i = e)
    (v : EtaleHypercohomology (done Λ X) j) (hv : ∀ w : EtaleHypercohomology (done Λ X) i, t (v.comp w (𝟙 X) e) = 0) : v = 0 := by
  have hb := (ht (done Λ X) 0 0 i j h).1
  apply hb
  ext w
  change t (v.act w e) = t ((0 : EtaleHypercohomology (done Λ X) j).act w e)
  rw [DerivedArrowOver.act_id_map v w h, DerivedArrowOver.act_id_map _ w h, DerivedArrowOver.zero_comp, hv w, map_zero]
theorem exists_H0_eq_smul_id_of_isIntegral [IsIntegral X] (w : EtaleHypercohomology (done Λ X) 0) : ∃ r : Λ, w = r • DerivedArrowOver.id (done Λ X) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  set L := lcEquiv X (ModuleCat.of Λ Λ)
  have h1 : L (DerivedArrowOver.id (done Λ X)) = 1 := by
    ext q
    have := he0_one (Λ := Λ) q
    simp only [he0, LinearEquiv.trans_apply] at this
    rw [extCohomologyEquiv, extEquiv_mk₀, CategoryTheory.Functor.map_id] at this
    exact this
  refine ⟨L w p, L.injective ?_⟩
  ext q
  rw [map_smul, h1, LocallyConstant.coe_smul, Pi.smul_apply, LocallyConstant.coe_one, Pi.one_apply]
  rw [LocallyConstant.apply_eq_of_preconnectedSpace (L w) q p]
  exact (mul_one _).symm
end perf
namespace TrFam
variable {d : ℕ} (T : TrFam l d) {f : X ⟶ Sp Qb} (hf : UnitarySimilitudeShimura.SP d f)
include hf
theorem nondeg₂ {n i j : ℕ} (h : i + j = 2 * d) (y : TorsionEtaleCohomology l X n j) (hy : ∀ x : TorsionEtaleCohomology l X n i, T.t f n (mulN _ h x y) = 0) :
    y = 0 := by
  cases n with
  | zero => exact (TorsionEtaleCohomology.sub_zero j).elim _ _
  | succ n =>
    obtain ⟨t', hp, ht'⟩ := T.perf f hf n
    have : levelCohomologyEquiv X (n + 1) j y = 0 := by
      refine perf_inj hp (i : ℤ) (j : ℤ) (by push_cast; omega) _ fun w => ?_
      have := hy ((levelCohomologyEquiv X (n + 1) i).symm w)
      rw [← ht', levelCohomologyEquiv_mul, AddEquiv.apply_symm_apply] at this
      exact this
    simpa using this
theorem nondeg₁ {n i j : ℕ} (h : i + j = 2 * d) (x : TorsionEtaleCohomology l X n i) (hx : ∀ y : TorsionEtaleCohomology l X n j, T.t f n (mulN _ h x y) = 0) :
    x = 0 := by
  refine T.nondeg₂ hf (i := j) (j := i) (by omega) x fun y => ?_
  have := hx y
  rw [mulN_comm, map_smul] at this
  have h2 := congrArg (((-1 : ℤ_[l]) ^ (i * j)) • ·) this
  simp only [smul_zero, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h2
  rw [← h2]
theorem inj_of_integral [IsIntegral X] (n : ℕ) : Function.Injective (T.t f n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  cases n with
  | zero => exact (TorsionEtaleCohomology.sub_zero _).elim _ _
  | succ n =>
    obtain ⟨t', hp, ht'⟩ := T.perf f hf n
    have : levelCohomologyEquiv X (n + 1) (2 * d) x = 0 := by
      refine perf_inj hp 0 (2 * (d : ℤ)) (by omega) _ fun w => ?_
      obtain ⟨r, rfl⟩ := exists_H0_eq_smul_id_of_isIntegral w
      rw [DerivedArrowOver.comp_smul, DerivedArrowOver.comp_id, map_smul, ht', hx]
      exact smul_zero (A := ZMod (l ^ (n + 1))) r
    simpa using this
end TrFam
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime]
theorem W_tmul_pull {X Y : SmallScheme₂} (f : X ⟶ Y) (i : ℕ) (a : ℚ_[l]) (x : IntegralAdicCohomology l Y i) :
    (W l).pull f i (a ⊗ₜ x) = a ⊗ₜ (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull f (Zn l n) i) x := rfl
theorem W_tmul_tr {X Y : SmallScheme₂} (c : X ⟶ Y) (i : ℕ) (a : ℚ_[l]) (x : IntegralAdicCohomology l X i) :
    (W l).tr c i (a ⊗ₜ x) = a ⊗ₜ (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.tr c (Zn l n) i) x := rfl
def bilinearBaseChangePadic {M N : Type} [AddCommGroup M] [Module ℤ_[l] M] [AddCommGroup N] [Module ℤ_[l] N]
    (B : M →ₗ[ℤ_[l]] N →ₗ[ℤ_[l]] ℤ_[l]) :
    (ℚ_[l] ⊗[ℤ_[l]] M) →ₗ[ℚ_[l]] (ℚ_[l] ⊗[ℤ_[l]] N) →ₗ[ℚ_[l]] ℚ_[l] :=
  LinearMap.liftBaseChange ℚ_[l]
    (((LinearMap.liftBaseChangeEquiv ℚ_[l]).toLinearMap.restrictScalars ℤ_[l]) ∘ₗ
      (B.compr₂ (Algebra.linearMap ℤ_[l] ℚ_[l])))
theorem bilinearBaseChangePadic_tmul {M N : Type} [AddCommGroup M] [Module ℤ_[l] M] [AddCommGroup N] [Module ℤ_[l] N]
    (B : M →ₗ[ℤ_[l]] N →ₗ[ℤ_[l]] ℤ_[l]) (x : M) (y : N) :
    bilinearBaseChangePadic B (1 ⊗ₜ x) (1 ⊗ₜ y) = (B x y : ℚ_[l]) := by
  simp [bilinearBaseChangePadic]
theorem padic_bilinear_ext_one_tmul {M N : Type} [AddCommGroup M] [Module ℤ_[l] M] [AddCommGroup N] [Module ℤ_[l] N]
    (B B' : (ℚ_[l] ⊗[ℤ_[l]] M) →ₗ[ℚ_[l]] (ℚ_[l] ⊗[ℤ_[l]] N) →ₗ[ℚ_[l]] ℚ_[l])
    (h : ∀ x y, B (1 ⊗ₜ x) (1 ⊗ₜ y) = B' (1 ⊗ₜ x) (1 ⊗ₜ y)) : B = B' := by
  have key : ∀ (a : ℚ_[l]) (x : M) , (a ⊗ₜ[ℤ_[l]] x : ℚ_[l] ⊗[ℤ_[l]] M) = a • (1 ⊗ₜ x) := fun a x => by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have key' : ∀ (a : ℚ_[l]) (x : N) , (a ⊗ₜ[ℤ_[l]] x : ℚ_[l] ⊗[ℤ_[l]] N) = a • (1 ⊗ₜ x) := fun a x => by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a x =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add c e hc he => simp only [map_add, hc, he]
    | tmul b y =>
      rw [key a x, key' b y]
      simp only [map_smul, LinearMap.smul_apply, h]
theorem exists_limit_pairing {M N : Type} [AddCommGroup M] [Module ℤ_[l] M] [AddCommGroup N] [Module ℤ_[l] N]
    (t : ∀ n, M →ₗ[ℤ_[l]] N →ₗ[ℤ_[l]] Zn l n) (ht : ∀ n m (e : m ≤ n) x y, Zn.r e (t n x y) = t m x y) :
    ∃! B : (M →ₗ[ℤ_[l]] N →ₗ[ℤ_[l]] ℤ_[l]) × ((ℚ_[l] ⊗[ℤ_[l]] M) →ₗ[ℚ_[l]] (ℚ_[l] ⊗[ℤ_[l]] N) →ₗ[ℚ_[l]] ℚ_[l]),
      (∀ n x y, (PadicInt.toZModPow n (B.1 x y) : ZMod (l ^ n)) = t n x y) ∧
      ∀ x y, B.2 (1 ⊗ₜ x) (1 ⊗ₜ y) = (B.1 x y : ℚ_[l]) := by
  have hc : ∀ n m (e : m ≤ n) z, Zn.r e (TensorProduct.lift (t n) z) = TensorProduct.lift (t m) z := by
    intro n m e z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simpa using ht n m e x y
    | add a b ha hb => simp only [map_add, ha, hb]
  obtain ⟨L, hL, -⟩ := exists_lim_fun (fun n => TensorProduct.lift (t n)) hc
  have h1 : ∀ n x y, (PadicInt.toZModPow n ((TensorProduct.mk ℤ_[l] M N).compr₂ L x y) : ZMod (l ^ n)) = t n x y :=
    fun n x y => by
      have e := hL n (x ⊗ₜ y)
      rw [TensorProduct.lift.tmul] at e
      exact e
  refine ⟨((TensorProduct.mk ℤ_[l] M N).compr₂ L, bilinearBaseChangePadic ((TensorProduct.mk ℤ_[l] M N).compr₂ L)),
    ⟨h1, fun x y => bilinearBaseChangePadic_tmul _ x y⟩, ?_⟩
  rintro ⟨B₁, B₂⟩ ⟨e₁, e₂⟩
  have : B₁ = (TensorProduct.mk ℤ_[l] M N).compr₂ L := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => PadicInt.ext_of_toZModPow.1 fun n => ?_
    exact (e₁ n x y).trans (h1 n x y).symm
  subst this
  refine Prod.ext rfl (padic_bilinear_ext_one_tmul _ _ fun x y => ?_)
  exact (e₂ x y).trans (bilinearBaseChangePadic_tmul _ x y).symm
def adicLimitEval (X : SmallScheme₂) (i n : ℕ) : IntegralAdicCohomology l X i →ₗ[ℤ_[l]] TorsionEtaleCohomology l X n i :=
  LinearMap.proj n ∘ₗ (IntegralAdicCohomology l X i).subtype
theorem adicLimitEval_apply (X : SmallScheme₂) (i n : ℕ) (x : IntegralAdicCohomology l X i) : adicLimitEval X i n x = x.1 n := rfl
def adicLevelPairing {d : ℕ} (T : TrFam l d) {X : SmallScheme₂} (f : X ⟶ Sp Qb) {i j : ℕ} (h : i + j = 2 * d) (n : ℕ) :
    IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l X j →ₗ[ℤ_[l]] Zn l n :=
  ((mulN _ h).compl₁₂ (adicLimitEval X i n) (adicLimitEval X j n)).compr₂ (T.t f n)
theorem adicLevelPairing_apply {d : ℕ} (T : TrFam l d) {X : SmallScheme₂} (f : X ⟶ Sp Qb) {i j : ℕ} (h : i + j = 2 * d) (n : ℕ)
    (x : IntegralAdicCohomology l X i) (y : IntegralAdicCohomology l X j) : adicLevelPairing T f h n x y = T.t f n (mulN _ h (x.1 n) (y.1 n)) := rfl
theorem zn_r_adicLevelPairing {d : ℕ} (T : TrFam l d) {X : SmallScheme₂} {f : X ⟶ Sp Qb} (hf : UnitarySimilitudeShimura.SP d f) {i j : ℕ}
    (h : i + j = 2 * d) (n m : ℕ) (e : m ≤ n) (x : IntegralAdicCohomology l X i) (y : IntegralAdicCohomology l X j) :
    Zn.r e (adicLevelPairing T f h n x y) = adicLevelPairing T f h m x y := by
  rw [adicLevelPairing_apply, adicLevelPairing_apply, T.red f hf n m e, red_mul, x.2 n m e, y.2 n m e]
theorem TrFam.exists_pairing {d : ℕ} (T : TrFam l d) {X : SmallScheme₂} {f : X ⟶ Sp Qb} (hf : UnitarySimilitudeShimura.SP d f) {i j : ℕ}
    (h : i + j = 2 * d) : ∃! B : (IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l X j →ₗ[ℤ_[l]] ℤ_[l]) ×
      (RationalAdicCohomology l X i →ₗ[ℚ_[l]] RationalAdicCohomology l X j →ₗ[ℚ_[l]] ℚ_[l]),
      (∀ n x y, (PadicInt.toZModPow n (B.1 x y) : ZMod (l ^ n)) = T.t f n (mulN _ h (x.1 n) (y.1 n))) ∧
      ∀ x y, B.2 (1 ⊗ₜ x) (1 ⊗ₜ y) = (B.1 x y : ℚ_[l]) :=
  exists_limit_pairing (adicLevelPairing T f h) (zn_r_adicLevelPairing T hf h)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime]
abbrev adicPullback {X Y : SmallScheme₂} (f : X ⟶ Y) (i : ℕ) : IntegralAdicCohomology l Y i →ₗ[ℤ_[l]] IntegralAdicCohomology l X i :=
  IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull f (Zn l n) i
abbrev adicTrace {X Y : SmallScheme₂} (c : X ⟶ Y) (i : ℕ) : IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l Y i :=
  IntegralAdicCohomology.map fun n => ConstantSheafCohomology.tr c (Zn l n) i
theorem locallyOfFiniteType_of_sp {d : ℕ} {R : Type} [CommRing R] {X : SmallScheme₂} {f : X ⟶ Sp R} (h : UnitarySimilitudeShimura.SP d f) :
    LocallyOfFiniteType f := by
  have := h.1
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  infer_instance
theorem adicPullback_id (X : SmallScheme₂) (i : ℕ) : adicPullback (l := l) (𝟙 X) i = LinearMap.id := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun n => ?_)
  rw [IntegralAdicCohomology.pull_apply, ConstantSheafCohomology.pull_id]; rfl
theorem adicPullback_comp {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (i : ℕ) :
    adicPullback (l := l) (a ≫ b) i = adicPullback a i ∘ₗ adicPullback b i := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun n => ?_)
  rw [LinearMap.comp_apply, IntegralAdicCohomology.pull_apply, IntegralAdicCohomology.pull_apply, IntegralAdicCohomology.pull_apply, ConstantSheafCohomology.pull_comp]; rfl
theorem adicPullback_trace {X Y Y' : SmallScheme₂} (y' : Y' ⟶ Sp Qb) [LocallyOfFiniteType y'] (c : X ⟶ Y) [IsFinite c] [Etale c]
    (b : Y' ⟶ Y) (I : Type) [Fintype I] (a : I → (Y' ⟶ X)) (ha : ∀ j, a j ≫ c = b)
    (hp : ∀ (p : Sp Qb ⟶ Y') (x : Sp Qb ⟶ X), p ≫ y' = 𝟙 _ → x ≫ c = p ≫ b → ∃! j, p ≫ a j = x) (i : ℕ)
    (x : IntegralAdicCohomology l X i) : adicPullback (l := l) b i (adicTrace c i x) = ∑ j, adicPullback (a j) i x := by
  refine Subtype.ext (funext fun n => ?_)
  have e := LinearMap.congr_fun (ConstantSheafCohomology.pull_tr y' c (exists_traceMap_finiteEtale_zmod (l := l) c n) b I a ha hp i) (x.1 n)
  have e' : (∑ j, adicPullback (l := l) (a j) i x).1 n = ∑ j, (adicPullback (l := l) (a j) i x).1 n := by
    rw [← adicLimitEval_apply, map_sum]; rfl
  rw [e', IntegralAdicCohomology.pull_apply, IntegralAdicCohomology.tr_apply]
  simp only [IntegralAdicCohomology.pull_apply]
  rw [LinearMap.sum_apply] at e
  exact e
theorem adicTrace_comp_adicPullback {X Y : SmallScheme₂} (y : Y ⟶ Sp Qb) [LocallyOfFiniteType y] (c : X ⟶ Y) [IsFinite c] [Etale c] (m : ℕ)
    (hp : ∀ p : Sp Qb ⟶ Y, p ≫ y = 𝟙 _ → Nat.card {x : Sp Qb ⟶ X // x ≫ c = p} = m) (i : ℕ) :
    adicTrace (l := l) c i ∘ₗ adicPullback c i = (m : ℤ_[l]) • LinearMap.id := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun n => ?_)
  have e := LinearMap.congr_fun (ConstantSheafCohomology.tr_pull y c (exists_traceMap_finiteEtale_zmod (l := l) c n) m hp i) (x.1 n)
  rw [LinearMap.comp_apply, IntegralAdicCohomology.tr_apply, IntegralAdicCohomology.pull_apply]
  exact e
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime]
theorem W_pull_id (X : SmallScheme₂) (i : ℕ) : (W l).pull (𝟙 X) i = LinearMap.id :=
  padicBaseChangeMap_id (adicPullback_id X i)
theorem W_pull_comp {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (i : ℕ) :
    (W l).pull (a ≫ b) i = (W l).pull a i ∘ₗ (W l).pull b i :=
  padicBaseChangeMap_comp (adicPullback_comp a b i)
theorem mkCoh_sum (T : SmallScheme₂ → ℕ → Type) [∀ X i, AddCommMonoid (T X i)] [∀ X i, Module ℤ_[l] (T X i)]
    (P : ∀ {X Y : SmallScheme₂}, (X ⟶ Y) → ∀ i, T Y i →ₗ[ℤ_[l]] T X i) (R : ∀ {X Y : SmallScheme₂}, (X ⟶ Y) → ∀ i, T X i →ₗ[ℤ_[l]] T Y i)
    {X Y Y' : SmallScheme₂} (c : X ⟶ Y) (b : Y' ⟶ Y) {I : Type} [Fintype I] (a : I → (Y' ⟶ X)) (i : ℕ)
    (e : ∀ x, P b i (R c i x) = ∑ j, P (a j) i x) :
    (mkCoh T P R).pull b i ∘ₗ (mkCoh T P R).tr c i = ∑ j, (mkCoh T P R).pull (a j) i := padicBaseChangeMap_comp_eq_sum e
theorem W_pull_tr {X Y Y' : SmallScheme₂} (y : Y ⟶ Sp Qb) (c : X ⟶ Y) (b : Y' ⟶ Y) (I : Type) [Fintype I]
    (a : I → (Y' ⟶ X)) (d : ℕ) (_hy : UnitarySimilitudeShimura.SP d y) (hb : UnitarySimilitudeShimura.SP d (b ≫ y)) (hc : UnitarySimilitudeShimura.IsFiniteEtale c) (ha : ∀ j, a j ≫ c = b)
    (hp : ∀ (p : Sp Qb ⟶ Y') (x : Sp Qb ⟶ X), p ≫ b ≫ y = 𝟙 _ → x ≫ c = p ≫ b → ∃! j, p ≫ a j = x) (i : ℕ) :
    (W l).pull b i ∘ₗ (W l).tr c i = ∑ j, (W l).pull (a j) i := by
  have := locallyOfFiniteType_of_sp hb
  have := hc.1
  have := hc.2
  have key : ∀ V : UnitarySimilitudeShimura.Coh l, V = W l → V.pull b i ∘ₗ V.tr c i = ∑ j, V.pull (a j) i := by
    intro V hV
    rw [W_eq_mkCoh] at hV
    subst hV
    exact mkCoh_sum _ _ _ c b a i (adicPullback_trace (b ≫ y) c b I a ha hp i)
  exact key _ rfl
theorem W_tr_pull {X Y : SmallScheme₂} (y : Y ⟶ Sp Qb) (c : X ⟶ Y) (d m : ℕ) (hy : UnitarySimilitudeShimura.SP d y) (hc : UnitarySimilitudeShimura.IsFiniteEtale c)
    (hp : ∀ p : Sp Qb ⟶ Y, p ≫ y = 𝟙 _ → Nat.card {x : Sp Qb ⟶ X // x ≫ c = p} = m) (i : ℕ) :
    (W l).tr c i ∘ₗ (W l).pull c i = (m : ℚ_[l]) • LinearMap.id := by
  have := locallyOfFiniteType_of_sp hy
  have := hc.1
  have := hc.2
  exact padicBaseChangeMap_comp_eq_natCast_smul m (adicTrace_comp_adicPullback y c m hp i)
theorem W_fin {X : SmallScheme₂} (f : X ⟶ Sp Qb) (d : ℕ) (hf : UnitarySimilitudeShimura.SP d f) :
    (∀ i, Module.Finite ℚ_[l] ((W l).H X i)) ∧ ∀ i, 2 * d < i → Subsingleton ((W l).H X i) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · have := (allFin_of_smoothProper (l := l) hf).fg i
    exact padicBaseChangeObj_finite (M := IntegralAdicCohomology l X i)
  · have : Subsingleton (IntegralAdicCohomology l X i) :=
      ⟨fun x y => Subtype.ext (funext fun n => (TorsionEtaleCohomology.torsionCohomology_subsingleton_of_SP hf n i hi).elim _ _)⟩
    exact padicBaseChangeObj_subsingleton (M := IntegralAdicCohomology l X i)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime] {X Y : SmallScheme₂}
theorem trL_act {Λ : Type} [CommRing Λ] {c : X ⟶ Y} {P : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) P} (hφ : φ.IsPush)
    (τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P) (n : ℤ) (w : EtaleHypercohomology P n) : trL hφ τ n (φ.act w n) = τ.act w n :=
  congrArg (τ.actLinearMap n n) ((LinearEquiv.ofBijective (φ.actLinearMap n n) (hφ.acyc n n (zero_add n))).symm_apply_apply w)
theorem poincareFunctionalPadic_tr {d N : ℕ} {f : Y ⟶ Sp Qb} (hf : UnitarySimilitudeShimura.SP d f) (c : X ⟶ Y) [IsFinite c] [Etale c]
    (x : TorsionEtaleCohomology l X (N + 1) (2 * d)) : poincareFunctionalPadic d N f (ConstantSheafCohomology.tr c _ _ x) = poincareFunctionalPadic d N (c ≫ f) x := by
  obtain ⟨P, φ, -, hφ⟩ := DerivedArrowOver.exists_push (Λ := ZMod (l ^ (N + 1))) c (done _ X) 0
  obtain ⟨τ, hτ, -⟩ := exists_isTr c hφ
  rw [poincareFunctionalPadic_apply, poincareFunctionalPadic_apply, levelCohomologyEquiv_tr c (N + 1) _ hφ hτ]
  obtain ⟨w, hw⟩ := (hφ.acyc ((2 * d : ℕ) : ℤ) ((2 * d : ℕ) : ℤ) (zero_add _)).2 (levelCohomologyEquiv X (N + 1) (2 * d) x)
  have key := (poincareFunctional_spec l d N).2.1 f c (good_of_smoothProper (natCast_Qb_ne_zero (l := l)).isUnit hf N) φ τ hφ hτ w
  rw [← hw, trL_act]
  exact key
theorem cyclotomicCharacter_toZModPow_spec (g : G) (N : ℕ) : ∀ ζ : Qb, ζ ^ (l ^ (N + 1)) = 1 →
    g.toRingEquiv ζ = ζ ^ (PadicInt.toZModPow (N + 1) ((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l])).val :=
  fun ζ hζ => cyclotomicCharacter.spec l g.toRingEquiv ζ hζ
theorem poincareFunctionalPadic_gal {d N : ℕ} {f : X ⟶ Sp Qb} (hf : UnitarySimilitudeShimura.SP d f) (g : G) (γ : X ⟶ X)
    (hγ : IsPullback γ f f (specMapOfRingHom₂ (g : Qb →+* Qb))) (x : TorsionEtaleCohomology l X (N + 1) (2 * d)) :
    ((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) ^ d • poincareFunctionalPadic d N f (ConstantSheafCohomology.pull γ _ _ x) = poincareFunctionalPadic d N f x := by
  have hg : (g : Qb →+* Qb) = g.toRingEquiv.toRingHom := rfl
  rw [hg] at hγ
  have key := (poincareFunctional_spec l d N).2.2 f (good_of_smoothProper (natCast_Qb_ne_zero (l := l)).isUnit hf N) g.toRingEquiv γ hγ _
    (cyclotomicCharacter_toZModPow_spec (l := l) g N) (levelCohomologyEquiv X (N + 1) (2 * d) x)
  have := neZero_prime_pow₄ (l := l) (N + 1)
  rw [ZMod.natCast_zmod_val, ← map_pow] at key
  rw [poincareFunctionalPadic_apply, poincareFunctionalPadic_apply, levelCohomologyEquiv_pull]
  exact key
theorem limitPoincareFunctional_tr {d : ℕ} (f : Y ⟶ Sp Qb) (c : X ⟶ Y) (hf : UnitarySimilitudeShimura.SP d f) (hc : UnitarySimilitudeShimura.IsFiniteEtale c) (n : ℕ)
    (x : TorsionEtaleCohomology l X n (2 * d)) : limitPoincareFunctional l d f n (ConstantSheafCohomology.tr c _ _ x) = limitPoincareFunctional l d (c ≫ f) n x := by
  obtain ⟨c1, c2⟩ := hc
  have hf' := sp_comp_of_fe hf c ⟨c1, c2⟩
  obtain ⟨N, ⟨h1, k1⟩, ⟨h2, k2⟩⟩ := ((limitPoincareFunctional_ev (l := l) hf n).and (limitPoincareFunctional_ev (l := l) hf' n)).exists
  obtain ⟨x, rfl⟩ := red_surj (2 * d) (torsionCohomology_subsingleton_two_mul_add_one hf') h1 x
  have ht := ConstantSheafCohomology.tr_map c (exists_traceMap_finiteEtale_zmod (l := l) c (N + 1)) (exists_traceMap_finiteEtale_zmod c n) (Zn.r h1) (2 * d) x
  change limitPoincareFunctional l d f n (ConstantSheafCohomology.tr c _ _ (red X h1 _ x)) = _
  rw [show ConstantSheafCohomology.tr c (Zn l n) (2 * d) (red X h1 _ x) = red Y h1 _ (ConstantSheafCohomology.tr c _ _ x) from ht, k1, k2, poincareFunctionalPadic_tr hf c]
theorem limitPoincareFunctional_gal {d : ℕ} (f : X ⟶ Sp Qb) (hf : UnitarySimilitudeShimura.SP d f) (g : G) (γ : X ⟶ X)
    (hγ : IsPullback γ f f (specMapOfRingHom₂ (g : Qb →+* Qb))) (n : ℕ) (x : TorsionEtaleCohomology l X n (2 * d)) :
    ((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) ^ d • limitPoincareFunctional l d f n (ConstantSheafCohomology.pull γ _ _ x) =
      limitPoincareFunctional l d f n x := by
  obtain ⟨N, h1, k1⟩ := (limitPoincareFunctional_ev (l := l) hf n).exists
  obtain ⟨x, rfl⟩ := red_surj (2 * d) (torsionCohomology_subsingleton_two_mul_add_one hf) h1 x
  have hp := ConstantSheafCohomology.pull_map γ (Zn.r h1) (2 * d) x
  change _ • limitPoincareFunctional l d f n (ConstantSheafCohomology.pull γ _ _ (red X h1 _ x)) = _
  rw [show ConstantSheafCohomology.pull γ (Zn l n) (2 * d) (red X h1 _ x) = red X h1 _ (ConstantSheafCohomology.pull γ _ _ x) from hp, k1, k1,
    ← map_smul, poincareFunctionalPadic_gal hf g γ hγ]
end EtaleCohomologyTheory
end
end
