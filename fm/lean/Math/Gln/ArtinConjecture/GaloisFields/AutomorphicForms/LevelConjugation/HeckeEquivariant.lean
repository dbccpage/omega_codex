import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.LevelConjugation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.StableLattice
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeLevelConjugation
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} {D : Datum B}

def ev0 (w : RamanujanSelberg.Pl D.K) : FiniteAdeleRing (𝓞 D.K) D.K →+* w.adicCompletion D.K where
  toFun x := x w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def cw (w : RamanujanSelberg.Pl D.K) : FiniteAdelicGL₁₁ D →* GL (Fin D.N) (w.adicCompletion D.K) := Matrix.GeneralLinearGroup.map (ev0 w)

theorem val_localComponent (g : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) : (cw w g).val = comp D g w := rfl

theorem localComponent_eq_one {g : FiniteAdelicGL₁₁ D} {w : RamanujanSelberg.Pl D.K} (h : comp D g w = 1) : cw w g = 1 := Units.ext ((val_localComponent g w).trans h)

theorem ext_localComponent₃ {g h : FiniteAdelicGL₁₁ D} (e : ∀ w, cw w g = cw w h) : g = h :=
  Units.ext (Matrix.ext fun a b => RestrictedProduct.ext _ _ fun w =>
    congrArg (fun q : GL (Fin D.N) (w.adicCompletion D.K) => q.val a b) (e w))

theorem glue (gw : ∀ w : RamanujanSelberg.Pl D.K, GL (Fin D.N) (w.adicCompletion D.K)) (h : ∀ᶠ w in cofinite, gw w = 1) :
    ∃ g : FiniteAdelicGL₁₁ D, ∀ w, cw w g = gw w := by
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

theorem mem_conj_iff_forall_component {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    (hU : ∀ x : FiniteAdelicGL₁₁ D, x ∈ U ↔ ∀ w, ∃ h ∈ Uw w, h.val = comp D x w) (g x : FiniteAdelicGL₁₁ D) :
    x ∈ cj g U ↔ ∀ w, ∃ h ∈ cj (cw w g) (Uw w), h.val = comp D x w := by
  rw [mem_conjSubgroup_iff₁₃, hU]
  refine forall_congr' fun w => ⟨?_, ?_⟩
  · rintro ⟨h, hh, e⟩
    have e' : h = cw w (g⁻¹ * x * g) := Units.ext (e.trans (val_localComponent _ w).symm)
    refine ⟨cw w x, mem_conjSubgroup_iff₁₃.2 ?_, val_localComponent x w⟩
    simpa only [e', map_mul, map_inv] using hh
  · rintro ⟨h, hh, e⟩
    have e' : h = cw w x := Units.ext (e.trans (val_localComponent _ w).symm)
    refine ⟨cw w (g⁻¹ * x * g), ?_, val_localComponent _ w⟩
    simpa only [map_mul, map_inv, e'] using mem_conjSubgroup_iff₁₃.1 hh

section tr
variable {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
variable (U : Subgroup (FiniteAdelicGL₁₁ D)) (g : FiniteAdelicGL₁₁ D)

def LevelRightTranslation (s : FiniteAdelicGL₁₁ D) (U U' : Subgroup (FiniteAdelicGL₁₁ D)) (hs : ∀ u ∈ U', s⁻¹ * u * s ∈ U) :
    Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ) :=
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

theorem levelRightTranslation_comp_eq_id (s s' : FiniteAdelicGL₁₁ D) (U U' : Subgroup (FiniteAdelicGL₁₁ D)) (h : s' * s = 1) (hs : ∀ u ∈ U', s⁻¹ * u * s ∈ U)
    (hs' : ∀ u ∈ U, s'⁻¹ * u * s' ∈ U') : LevelRightTranslation σ s U U' hs ≫ LevelRightTranslation σ s' U' U hs' = 𝟙 _ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun x => by
    show f.1 (x * s' * s) = f.1 x
    rw [mul_assoc, h, mul_one])))

def ConjugateLevelIso : Rep.of (DiagonalInvariantFunctionsRep D U σ) ≅ Rep.of (DiagonalInvariantFunctionsRep D (cj g U) σ) where
  hom := LevelRightTranslation σ g U (cj g U) fun _ hu => mem_conjSubgroup_iff₁₃.1 hu
  inv := LevelRightTranslation σ g⁻¹ (cj g U) U fun u hu => mem_conjSubgroup_iff₁₃.2 (by simpa [mul_assoc] using hu)
  hom_inv_id := levelRightTranslation_comp_eq_id σ _ _ _ _ (inv_mul_cancel g) _ _
  inv_hom_id := levelRightTranslation_comp_eq_id σ _ _ _ _ (mul_inv_cancel g) _ _

def eg (i : ℕ) : HcV D U σ i ≃ₗ[ℂ] HcV D (cj g U) σ i :=
  ((groupCohomology.functor ℂ (GL (Fin D.N) D.K) i).mapIso (ConjugateLevelIso σ U g)).toLinearEquiv

variable {σ U}

theorem sum_tr (t : FiniteAdelicGL₁₁ D) (f : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) (x : FiniteAdelicGL₁₁ D) :
    (∑ᶠ h ∈ MulAction.orbit (cj g U) ((g * t * g⁻¹ : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ cj g U), f.1 (x * Quotient.out h * g)) =
      ∑ᶠ h ∈ MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U), f.1 (x * g * Quotient.out h) := by
  rw [← finsum_orbit_conj U g t (fun a => f.1 (x * g * a)) fun u hu a => by rw [← mul_assoc]; exact f.2 u hu _]
  refine finsum_congr fun h => finsum_congr fun _ => congrArg f.1 ?_
  group

theorem isHecke_conjugateLevelIso_push {t : FiniteAdelicGL₁₁ D} {φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)} (h : IsDoubleCosetHeckeOperator₃ D U σ t φ) :
    IsDoubleCosetHeckeOperator₃ D (cj g U) σ (g * t * g⁻¹) ((ConjugateLevelIso σ U g).inv ≫ φ ≫ (ConjugateLevelIso σ U g).hom) := by
  intro f x
  let f0 : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U := (ConjugateLevelIso σ U g).inv.hom f
  show ((φ.hom f0 : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) : FiniteAdelicGL₁₁ D → V) (x * g) = _
  rw [h, ← sum_tr g t f0 x]
  refine finsum_congr fun q => finsum_congr fun _ => ?_
  show f.1 (x * Quotient.out q * g * g⁻¹) = _
  rw [mul_inv_cancel_right]

theorem isHecke_unique₂ {U : Subgroup (FiniteAdelicGL₁₁ D)} {t : FiniteAdelicGL₁₁ D} {φ φ' : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)}
    (h : IsDoubleCosetHeckeOperator₃ D U σ t φ) (h' : IsDoubleCosetHeckeOperator₃ D U σ t φ') : φ = φ' :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun x =>
    (h f x).trans (h' f x).symm)))

theorem isHecke_conjugateLevelIso_pull {t : FiniteAdelicGL₁₁ D} {φ' : Rep.of (DiagonalInvariantFunctionsRep D (cj g U) σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D (cj g U) σ)}
    (h : IsDoubleCosetHeckeOperator₃ D (cj g U) σ (g * t * g⁻¹) φ') :
    IsDoubleCosetHeckeOperator₃ D U σ t ((ConjugateLevelIso σ U g).hom ≫ φ' ≫ (ConjugateLevelIso σ U g).inv) := by
  intro f x
  let f1 : LevelInvariantFunctions₂ D (R := ℂ) (M := V) (cj g U) := (ConjugateLevelIso σ U g).hom.hom f
  show ((φ'.hom f1 : LevelInvariantFunctions₂ D (R := ℂ) (M := V) (cj g U)) : FiniteAdelicGL₁₁ D → V) (x * g⁻¹) = _
  rw [h]
  show (∑ᶠ q ∈ MulAction.orbit (cj g U) ((g * t * g⁻¹ : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ cj g U), f.1 (x * g⁻¹ * Quotient.out q * g)) = _
  rw [sum_tr g t f (x * g⁻¹)]
  simp only [inv_mul_cancel_right]

theorem conjugateLevel_cohomologyEnd {φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)}
    {φ' : Rep.of (DiagonalInvariantFunctionsRep D (cj g U) σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D (cj g U) σ)}
    (h : φ ≫ (ConjugateLevelIso σ U g).hom = (ConjugateLevelIso σ U g).hom ≫ φ') (i : ℕ) (x) :
    eg σ U g i (CohomologyEndomorphism₂ D U σ φ i x) = CohomologyEndomorphism₂ D (cj g U) σ φ' i (eg σ U g i x) := by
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
    (GeneralisedHeckeEigenspace₂ D U σ S A i).map (eg σ U g i : HcV D U σ i →ₗ[ℂ] HcV D (cj g U) σ i) = GeneralisedHeckeEigenspace₂ D (cj g U) σ S A i := by
  have hfix : ∀ w ∉ S, ∀ (j : ℕ) ϖ (t : FiniteAdelicGL₁₁ D), IsLoc D w j ϖ t → g * t * g⁻¹ = t := by
    intro w hw j ϖ t ht
    refine ext_localComponent₃ fun w' => ?_
    by_cases e : w' = w
    · subst e
      rw [map_mul, map_mul, map_inv, localComponent_eq_one (hg _ hw), one_mul, inv_one, mul_one]
    · have : cw w' t = 1 := localComponent_eq_one (Matrix.ext fun a b => by
        rw [ht a b w', dif_neg (fun c => e c.1), Matrix.one_apply])
      rw [map_mul, map_mul, map_inv, this, mul_one, mul_inv_cancel]
  ext y
  simp only [Submodule.mem_map_equiv, GeneralisedHeckeEigenspace₂, Submodule.mem_iInf]
  constructor
  · intro H w hw j ϖ hϖ t ht φ' hφ'
    have hp := isHecke_conjugateLevelIso_pull g (U := U) (σ := σ) (t := t) (φ' := φ') (by rw [hfix w hw j ϖ t ht]; exact hφ')
    refine (map_gen (eg σ U g i) _ _ (fun x => ?_) y).2 (H w hw j ϖ hϖ t ht _ hp)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
    rw [conjugateLevel_cohomologyEnd g (φ' := φ') (by rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]) i x]
  · intro H w hw j ϖ hϖ t ht φ hφ
    have hp := isHecke_conjugateLevelIso_push g hφ
    rw [hfix w hw j ϖ t ht] at hp
    refine (map_gen (eg σ U g i) _ _ (fun x => ?_) y).1 (H w hw j ϖ hϖ t ht _ hp)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
    rw [conjugateLevel_cohomologyEnd g (φ := φ) (by rw [Iso.hom_inv_id_assoc]) i x]

end tr

section loc
variable {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (Uw : Subgroup (GL (Fin n) x.K)) (gw : GL (Fin n) x.K)

theorem mem_fix {U : Subgroup (GL (Fin n) x.K)} {v : σ.V} : v ∈ Fix σ U ↔ ∀ h ∈ U, σ.π h v = v := by
  simp only [ArtinGalois.CohomologicalHeckeSystems.Fix, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]

theorem pi_mul (a b : GL (Fin n) x.K) (v : σ.V) : σ.π (a * b) v = σ.π a (σ.π b v) := by
  rw [map_mul]; rfl

def ew : Fix σ Uw ≃ₗ[ℂ] Fix σ (cj gw Uw) where
  toFun v := ⟨σ.π gw v, (mem_fix σ).2 fun h hh => by
    rw [← pi_mul, show h * gw = gw * (gw⁻¹ * h * gw) by group, pi_mul]
    exact congrArg (σ.π gw) ((mem_fix σ).1 v.2 _ (mem_conjSubgroup_iff₁₃.1 hh))⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun v := ⟨σ.π gw⁻¹ v, (mem_fix σ).2 fun h hh => by
    rw [← pi_mul, show h * gw⁻¹ = gw⁻¹ * (gw * h * gw⁻¹) by group, pi_mul]
    exact congrArg (σ.π gw⁻¹) ((mem_fix σ).1 v.2 _ (mem_conjSubgroup_iff₁₃.2 (by simpa [mul_assoc] using hh)))⟩
  left_inv v := Subtype.ext (by show σ.π gw⁻¹ (σ.π gw v) = v; rw [← pi_mul, inv_mul_cancel, map_one]; rfl)
  right_inv v := Subtype.ext (by show σ.π gw (σ.π gw⁻¹ v) = v; rw [← pi_mul, mul_inv_cancel, map_one]; rfl)

theorem ew_hecke_equivariant (tw : GL (Fin n) x.K) (T : Fix σ Uw →ₗ[ℂ] Fix σ Uw) (T' : Fix σ (cj gw Uw) →ₗ[ℂ] Fix σ (cj gw Uw))
    (h : IsLocalHeckeOperator σ Uw tw T) (h' : IsLocalHeckeOperator σ (cj gw Uw) (gw * tw * gw⁻¹) T') (v : Fix σ Uw) :
    ew σ Uw gw (T v) = T' (ew σ Uw gw v) := by
  apply Subtype.ext
  show σ.π gw (T v : σ.V) = (T' (ew σ Uw gw v) : σ.V)
  rw [h, h']
  have key := finsum_orbit_conj Uw gw tw (fun a => σ.π gw (σ.π a v)) fun u hu a => by
    simp only [pi_mul]
    rw [(mem_fix σ).1 v.2 u hu]
  have e : ∀ q : GL (Fin n) x.K ⧸ cj gw Uw, σ.π gw (σ.π (gw⁻¹ * Quotient.out q * gw) v) =
      σ.π (Quotient.out q) (ew σ Uw gw v : σ.V) := fun q => by
    show _ = σ.π (Quotient.out q) (σ.π gw v)
    rw [← pi_mul, ← pi_mul]
    congr 1
    group
  simp only [e] at key
  rw [key]
  let E := AddEquiv.ofBijective (σ.π gw).toAddMonoidHom
    ⟨fun a b hab => by simpa [← pi_mul] using congrArg (σ.π gw⁻¹) hab,
      fun a => ⟨σ.π gw⁻¹ a, by simp [← pi_mul]⟩⟩
  exact (E.map_finsum _).trans (finsum_congr fun q => E.map_finsum _)

end loc

end ArtinGaloisProofs.HeckeLevelConjugation

open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.HeckeLevelConjugation in
theorem ArtinGalois.HarmonicCochainModel.levConjH_holds : ArtinGalois.HarmonicCochainModel.LevConjH := by
  unfold ArtinGalois.HarmonicCochainModel.LevConjH
  intro B D V _ _ σ U Uw S A hL
  obtain ⟨⟨hU, hev⟩, hS, hout, hoc, w₀, hw₀⟩ := hL
  choose g₀ hg₀ using fun w => exists_conj w D.N (Uw w) (hoc w).2
  let gc : ∀ w : RamanujanSelberg.Pl D.K, GL (Fin D.N) (w.adicCompletion D.K) := fun w => if w ∈ S then g₀ w else 1
  have hgc : ∀ w ∉ S, gc w = 1 := fun w hw => if_neg hw
  obtain ⟨g, hg⟩ := glue gc (Filter.eventually_cofinite.2 (hS.subset fun w hw => by_contra fun c => hw (hgc w c)))
  have hcj : ∀ w ∉ S, cj (cw w g) (Uw w) = Uw w := fun w hw => by
    ext z
    rw [mem_conjSubgroup_iff₁₃, hg, hgc w hw]
    simp
  have hgS : ∀ w ∉ S, comp D g w = 1 := fun w hw => by rw [← val_localComponent, hg, hgc w hw]; rfl
  refine ⟨g, cj g U, fun w => cj (cw w g) (Uw w), hgS, ⟨⟨mem_conj_iff_forall_component hU g, ?_⟩, hS, fun w hw => (hcj w hw).trans (hout w hw),
    fun w => ?_, w₀, ?_⟩, fun w => ?_, hcj, ⟨eg σ U g, map_GE g S A hgS, ?_⟩, ?_⟩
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
  · intro i t φ φ' h h' x
    refine conjugateLevel_cohomologyEnd g ?_ i x
    rw [isHecke_unique₂ h' (isHecke_conjugateLevelIso_push g h), Iso.hom_inv_id_assoc]
  · intro w σw gw hgw
    have e : cw w g = gw := Units.ext ((val_localComponent g w).trans hgw)
    subst e
    exact ⟨ew σw (Uw w) (cw w g), fun tw Tw Tw' h h' v => ew_hecke_equivariant σw (Uw w) (cw w g) tw Tw Tw' h h' v⟩
