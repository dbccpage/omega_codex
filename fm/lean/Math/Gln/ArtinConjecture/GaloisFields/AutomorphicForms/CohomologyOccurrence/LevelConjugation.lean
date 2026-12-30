import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.TotallyComplex
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.StableLattice
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RegularWeightCohomologyOccurrence
open ArtinGalois.ZCoh ArtinGaloisProofs.HeckeLevelConjugation
variable {D : NumberFieldOddRank}
def ev0 (w : RamanujanSelberg.Pl D.K) : FiniteAdeleRing (𝓞 D.K) D.K →+* w.adicCompletion D.K where
  toFun x := x w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def cw (w : RamanujanSelberg.Pl D.K) : FiniteAdelicGL₁₂ D →* GL (Fin D.N) (w.adicCompletion D.K) := Matrix.GeneralLinearGroup.map (ev0 w)

theorem componentGL_val (g : FiniteAdelicGL₁₂ D) (w : RamanujanSelberg.Pl D.K) : (cw w g).val = comp D g w := rfl

theorem componentGL_eq_one {g : FiniteAdelicGL₁₂ D} {w : RamanujanSelberg.Pl D.K} (h : comp D g w = 1) : cw w g = 1 := Units.ext ((componentGL_val g w).trans h)

theorem finiteAdelicGL_ext_componentGL {g h : FiniteAdelicGL₁₂ D} (e : ∀ w, cw w g = cw w h) : g = h :=
  Units.ext (Matrix.ext fun a b => RestrictedProduct.ext _ _ fun w =>
    congrArg (fun q : GL (Fin D.N) (w.adicCompletion D.K) => q.val a b) (e w))

theorem glue (gw : ∀ w : RamanujanSelberg.Pl D.K, GL (Fin D.N) (w.adicCompletion D.K)) (h : ∀ᶠ w in cofinite, gw w = 1) :
    ∃ g : FiniteAdelicGL₁₂ D, ∀ w, cw w g = gw w := by
  have hint : ∀ (m : ∀ w : RamanujanSelberg.Pl D.K, Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)),
      (∀ᶠ w in cofinite, m w = 1) → ∀ a b, ∀ᶠ w in cofinite, m w a b ∈ w.adicCompletionIntegers D.K := by
    intro m hm a b
    filter_upwards [hm] with w hw
    rw [hw, Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have h1 : ∀ᶠ w in cofinite, (gw w).val = 1 := h.mono fun w hw => by rw [hw]; rfl
  have h2 : ∀ᶠ w in cofinite, ((gw w)⁻¹).val = 1 := h.mono fun w hw => by rw [hw, inv_one]; rfl
  let M : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K) :=
    fun a b => ⟨fun w => (gw w).val a b, hint _ h1 a b⟩
  let M' : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K) :=
    fun a b => ⟨fun w => ((gw w)⁻¹).val a b, hint _ h2 a b⟩
  have hM : ∀ (X Y : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)),
      (∀ w : RamanujanSelberg.Pl D.K, X.map (ev0 w) * Y.map (ev0 w) = 1) → X * Y = 1 := by
    intro X Y e
    refine Matrix.ext fun a b => RestrictedProduct.ext _ _ fun w => ?_
    have e' : (X * Y).map (ev0 w) = (1 : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)).map (ev0 w) := by
      rw [Matrix.map_mul, e w, Matrix.map_one _ (map_zero _) (map_one _)]
    exact congrFun (congrFun e' a) b
  exact ⟨⟨M, M', hM M M' fun w => (gw w).mul_inv, hM M' M fun w => (gw w).inv_mul⟩, fun w => Units.ext rfl⟩

theorem mem_conjugateLevel_iff_local {U : Subgroup (FiniteAdelicGL₁₂ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    (hU : ∀ x : FiniteAdelicGL₁₂ D, x ∈ U ↔ ∀ w, ∃ h ∈ Uw w, h.val = comp D x w) (g x : FiniteAdelicGL₁₂ D) :
    x ∈ cj g U ↔ ∀ w, ∃ h ∈ cj (cw w g) (Uw w), h.val = comp D x w := by
  rw [mem_conjSubgroup_iff₁₃, hU]
  refine forall_congr' fun w => ⟨?_, ?_⟩
  · rintro ⟨h, hh, e⟩
    have e' : h = cw w (g⁻¹ * x * g) := Units.ext (e.trans (componentGL_val _ w).symm)
    refine ⟨cw w x, mem_conjSubgroup_iff₁₃.2 ?_, componentGL_val x w⟩
    simpa only [e', map_mul, map_inv] using hh
  · rintro ⟨h, hh, e⟩
    have e' : h = cw w x := Units.ext (e.trans (componentGL_val _ w).symm)
    refine ⟨cw w (g⁻¹ * x * g), ?_, componentGL_val _ w⟩
    simpa only [map_mul, map_inv, e'] using mem_conjSubgroup_iff₁₃.1 hh

section tr
variable {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
variable (U : Subgroup (FiniteAdelicGL₁₂ D)) (g : FiniteAdelicGL₁₂ D)

def RightTranslationHom₅ (s : FiniteAdelicGL₁₂ D) (U U' : Subgroup (FiniteAdelicGL₁₂ D)) (hs : ∀ u ∈ U', s⁻¹ * u * s ∈ U) :
    Rep.of (LevelFunctionsRep D U σ) ⟶ Rep.of (LevelFunctionsRep D U' σ) :=
  Rep.ofHom
    ⟨{ toFun := fun f => ⟨fun x => f.1 (x * s), fun u hu x => by
          show f.1 (x * u * s) = f.1 (x * s)
          rw [show x * u * s = x * s * (s⁻¹ * u * s) by group]
          exact f.2 _ (hs u hu) _⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl },
     fun γ => LinearMap.ext fun f => Subtype.ext (funext fun x => by
        show σ γ (f.1 ((iK D γ)⁻¹ * (x * s))) = σ γ (f.1 ((iK D γ)⁻¹ * x * s))
        rw [mul_assoc])⟩

theorem rightTranslationHom_comp_eq_id (s s' : FiniteAdelicGL₁₂ D) (U U' : Subgroup (FiniteAdelicGL₁₂ D)) (h : s' * s = 1) (hs : ∀ u ∈ U', s⁻¹ * u * s ∈ U)
    (hs' : ∀ u ∈ U, s'⁻¹ * u * s' ∈ U') : RightTranslationHom₅ σ s U U' hs ≫ RightTranslationHom₅ σ s' U' U hs' = 𝟙 _ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun x => by
    show f.1 (x * s' * s) = f.1 x
    rw [mul_assoc, h, mul_one])))

def ConjugateLevelIso₂ : Rep.of (LevelFunctionsRep D U σ) ≅ Rep.of (LevelFunctionsRep D (cj g U) σ) where
  hom := RightTranslationHom₅ σ g U (cj g U) fun _ hu => mem_conjSubgroup_iff₁₃.1 hu
  inv := RightTranslationHom₅ σ g⁻¹ (cj g U) U fun u hu => mem_conjSubgroup_iff₁₃.2 (by simpa [mul_assoc] using hu)
  hom_inv_id := rightTranslationHom_comp_eq_id σ _ _ _ _ (inv_mul_cancel g) _ _
  inv_hom_id := rightTranslationHom_comp_eq_id σ _ _ _ _ (mul_inv_cancel g) _ _

def eg (i : ℕ) : HcV D U σ i ≃ₗ[ℂ] HcV D (cj g U) σ i :=
  ((groupCohomology.functor ℂ (GL (Fin D.N) D.K) i).mapIso (ConjugateLevelIso₂ σ U g)).toLinearEquiv

variable {σ U}

theorem sum_tr (t : FiniteAdelicGL₁₂ D) (f : LevelFunctions₂ D (R := ℂ) (M := V) U) (x : FiniteAdelicGL₁₂ D) :
    (∑ᶠ h ∈ MulAction.orbit (cj g U) ((g * t * g⁻¹ : FiniteAdelicGL₁₂ D) : FiniteAdelicGL₁₂ D ⧸ cj g U), f.1 (x * Quotient.out h * g)) =
      ∑ᶠ h ∈ MulAction.orbit U (t : FiniteAdelicGL₁₂ D ⧸ U), f.1 (x * g * Quotient.out h) := by
  rw [← finsum_orbit_conj U g t (fun a => f.1 (x * g * a)) fun u hu a => by rw [← mul_assoc]; exact f.2 u hu _]
  refine finsum_congr fun h => finsum_congr fun _ => congrArg f.1 ?_
  group

theorem isHeckeOperator_conjugateLevel {t : FiniteAdelicGL₁₂ D} {φ : Rep.of (LevelFunctionsRep D U σ) ⟶ Rep.of (LevelFunctionsRep D U σ)} (h : IsHeckeOperator D U σ t φ) :
    IsHeckeOperator D (cj g U) σ (g * t * g⁻¹) ((ConjugateLevelIso₂ σ U g).inv ≫ φ ≫ (ConjugateLevelIso₂ σ U g).hom) := by
  intro f x
  let f0 : LevelFunctions₂ D (R := ℂ) (M := V) U := (ConjugateLevelIso₂ σ U g).inv.hom f
  show ((φ.hom f0 : LevelFunctions₂ D (R := ℂ) (M := V) U) : FiniteAdelicGL₁₂ D → V) (x * g) = _
  rw [h, ← sum_tr g t f0 x]
  refine finsum_congr fun q => finsum_congr fun _ => ?_
  show f.1 (x * Quotient.out q * g * g⁻¹) = _
  rw [mul_inv_cancel_right]

theorem isHeckeOperator_unique {U : Subgroup (FiniteAdelicGL₁₂ D)} {t : FiniteAdelicGL₁₂ D} {φ φ' : Rep.of (LevelFunctionsRep D U σ) ⟶ Rep.of (LevelFunctionsRep D U σ)}
    (h : IsHeckeOperator D U σ t φ) (h' : IsHeckeOperator D U σ t φ') : φ = φ' :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun x =>
    (h f x).trans (h' f x).symm)))

theorem isHeckeOperator_of_conjugateLevel {t : FiniteAdelicGL₁₂ D} {φ' : Rep.of (LevelFunctionsRep D (cj g U) σ) ⟶ Rep.of (LevelFunctionsRep D (cj g U) σ)}
    (h : IsHeckeOperator D (cj g U) σ (g * t * g⁻¹) φ') :
    IsHeckeOperator D U σ t ((ConjugateLevelIso₂ σ U g).hom ≫ φ' ≫ (ConjugateLevelIso₂ σ U g).inv) := by
  intro f x
  let f1 : LevelFunctions₂ D (R := ℂ) (M := V) (cj g U) := (ConjugateLevelIso₂ σ U g).hom.hom f
  show ((φ'.hom f1 : LevelFunctions₂ D (R := ℂ) (M := V) (cj g U)) : FiniteAdelicGL₁₂ D → V) (x * g⁻¹) = _
  rw [h]
  show (∑ᶠ q ∈ MulAction.orbit (cj g U) ((g * t * g⁻¹ : FiniteAdelicGL₁₂ D) : FiniteAdelicGL₁₂ D ⧸ cj g U), f.1 (x * g⁻¹ * Quotient.out q * g)) = _
  rw [sum_tr g t f (x * g⁻¹)]
  simp only [inv_mul_cancel_right]

theorem conjugateLevel_cohomologyEnd_comm {φ : Rep.of (LevelFunctionsRep D U σ) ⟶ Rep.of (LevelFunctionsRep D U σ)}
    {φ' : Rep.of (LevelFunctionsRep D (cj g U) σ) ⟶ Rep.of (LevelFunctionsRep D (cj g U) σ)}
    (h : φ ≫ (ConjugateLevelIso₂ σ U g).hom = (ConjugateLevelIso₂ σ U g).hom ≫ φ') (i : ℕ) (x) :
    eg σ U g i (CohomologyEndomorphism₃ D U σ φ i x) = CohomologyEndomorphism₃ D (cj g U) σ φ' i (eg σ U g i x) := by
  have e := congrArg (fun k => ((groupCohomology.functor ℂ (GL (Fin D.N) D.K) i).map k).hom x) h
  simp only [Functor.map_comp] at e
  exact e

theorem map_ker_pow {H H' : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup H'] [Module ℂ H'] (e : H ≃ₗ[ℂ] H')
    (P : Module.End ℂ H) (P' : Module.End ℂ H') (h : ∀ x, e (P x) = P' (e x)) (k : ℕ) (y : H') :
    (P' ^ k) y = 0 ↔ (P ^ k) (e.symm y) = 0 := by
  have hk : ∀ x, e ((P ^ k) x) = (P' ^ k) (e x) := by
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]
  rw [← e.apply_symm_apply y, ← hk, e.map_eq_zero_iff, e.symm_apply_apply]

theorem map_gen {H H' : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup H'] [Module ℂ H'] (e : H ≃ₗ[ℂ] H')
    (P : Module.End ℂ H) (P' : Module.End ℂ H') (h : ∀ x, e (P x) = P' (e x)) (y : H') :
    y ∈ (⨆ k : ℕ, LinearMap.ker (P' ^ k)) ↔ e.symm y ∈ ⨆ k : ℕ, LinearMap.ker (P ^ k) := by
  have : (⨆ k : ℕ, LinearMap.ker (P ^ k)).map (e : H →ₗ[ℂ] H') = ⨆ k : ℕ, LinearMap.ker (P' ^ k) := by
    rw [Submodule.map_iSup]
    refine iSup_congr fun k => Submodule.ext fun z => ?_
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
    exact (map_ker_pow e P P' h k z).symm
  rw [← this, Submodule.mem_map_equiv]

theorem map_GE (S : Set (RamanujanSelberg.Pl D.K)) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hg : ∀ w ∉ S, comp D g w = 1) (i : ℕ) :
    (GeneralisedEigenspace D U σ S A i).map (eg σ U g i : HcV D U σ i →ₗ[ℂ] HcV D (cj g U) σ i) = GeneralisedEigenspace D (cj g U) σ S A i := by
  have hfix : ∀ w ∉ S, ∀ (j : ℕ) ϖ (t : FiniteAdelicGL₁₂ D), IsLoc D w j ϖ t → g * t * g⁻¹ = t := by
    intro w hw j ϖ t ht
    refine finiteAdelicGL_ext_componentGL fun w' => ?_
    by_cases e : w' = w
    · subst e
      rw [map_mul, map_mul, map_inv, componentGL_eq_one (hg _ hw), one_mul, inv_one, mul_one]
    · have : cw w' t = 1 := componentGL_eq_one (Matrix.ext fun a b => by
        rw [ht a b w', dif_neg (fun c => e c.1), Matrix.one_apply])
      rw [map_mul, map_mul, map_inv, this, mul_one, mul_inv_cancel]
  ext y
  simp only [Submodule.mem_map_equiv, GeneralisedEigenspace, Submodule.mem_iInf]
  constructor
  · intro H w hw j ϖ hϖ t ht φ' hφ'
    have hp := isHeckeOperator_of_conjugateLevel g (U := U) (σ := σ) (t := t) (φ' := φ') (by rw [hfix w hw j ϖ t ht]; exact hφ')
    refine (map_gen (eg σ U g i) _ _ (fun x => ?_) y).2 (H w hw j ϖ hϖ t ht _ hp)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
    rw [conjugateLevel_cohomologyEnd_comm g (φ' := φ') (by rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]) i x]
  · intro H w hw j ϖ hϖ t ht φ hφ
    have hp := isHeckeOperator_conjugateLevel g hφ
    rw [hfix w hw j ϖ t ht] at hp
    refine (map_gen (eg σ U g i) _ _ (fun x => ?_) y).1 (H w hw j ϖ hϖ t ht _ hp)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
    rw [conjugateLevel_cohomologyEnd_comm g (φ := φ) (by rw [Iso.hom_inv_id_assoc]) i x]

end tr
theorem lev_conj {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V) (U : Subgroup (FiniteAdelicGL₁₂ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K))
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hL : Lev D U Uw S) :
    ∃ g : FiniteAdelicGL₁₂ D, (∀ w ∉ S, cw w g = 1) ∧ Lev D (cj g U) (fun w => cj (cw w g) (Uw w)) S ∧
      (∀ w, cj (cw w g) (Uw w) ≤ RamanujanSelberg.KO w D.N) ∧
      ((∃ i, GeneralisedEigenspace D (cj g U) σ S A i ≠ ⊥) → ∃ i, GeneralisedEigenspace D U σ S A i ≠ ⊥) := by
  obtain ⟨⟨hU, hev⟩, hS, hout, hoc, w₀, hw₀⟩ := hL
  choose g₀ hg₀ using fun w => exists_conj w D.N (Uw w) (hoc w).2
  let gc : ∀ w : RamanujanSelberg.Pl D.K, GL (Fin D.N) (w.adicCompletion D.K) := fun w => if w ∈ S then g₀ w else 1
  have hgc : ∀ w ∉ S, gc w = 1 := fun w hw => if_neg hw
  obtain ⟨g, hg⟩ := glue gc (Filter.eventually_cofinite.2 (hS.subset fun w hw => by_contra fun c => hw (hgc w c)))
  have hcj : ∀ w ∉ S, cj (cw w g) (Uw w) = Uw w := fun w hw => by
    ext z
    rw [mem_conjSubgroup_iff₁₃, hg, hgc w hw]
    simp
  have hgS : ∀ w ∉ S, comp D g w = 1 := fun w hw => by rw [← componentGL_val, hg, hgc w hw]; rfl
  refine ⟨g, fun w hw => (hg w).trans (hgc w hw), ⟨⟨mem_conjugateLevel_iff_local hU g, ?_⟩, hS, fun w hw => (hcj w hw).trans (hout w hw),
    fun w => ?_, w₀, ?_⟩, fun w => ?_, fun ⟨i, hi⟩ => ⟨i, fun h => hi ?_⟩⟩
  · refine Filter.eventually_cofinite.2 (hS.subset fun w hw => by_contra fun c => hw ((hcj w c).trans (hout w c)))
  · have e : (cj (cw w g) (Uw w) : Set (GL (Fin D.N) (w.adicCompletion D.K))) =
        ((Homeomorph.mulLeft (cw w g)).trans (Homeomorph.mulRight (cw w g)⁻¹)) '' (Uw w : Set _) := rfl
    rw [e]
    exact ⟨(Homeomorph.isOpenMap _) _ (hoc w).1, (hoc w).2.image (Homeomorph.continuous _)⟩
  · rintro _ ⟨k, hk, rfl⟩ m hm hp
    rw [← map_pow] at hp
    rw [hw₀ k hk m hm ((MulAut.conj (cw w₀ g)).injective (hp.trans (map_one _).symm)), map_one]
  · by_cases hw : w ∈ S
    · intro z hz
      refine hg₀ w ?_
      rwa [show g₀ w = cw w g by rw [hg]; exact (if_pos hw).symm]
    · exact ((hcj w hw).trans (hout w hw)).le
  · rw [← map_GE (σ := σ) (U := U) g S A hgS i, h, Submodule.map_bot]

end ArtinGaloisProofs.RegularWeightCohomologyOccurrence
