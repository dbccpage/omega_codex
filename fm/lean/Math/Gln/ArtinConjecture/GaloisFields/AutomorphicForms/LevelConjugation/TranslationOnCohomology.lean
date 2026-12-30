import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelConjugation₂
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
variable {B : Base} (D : Datum B)

theorem finiteAdelicGL_ext₃ {g h : FiniteAdelicGL₁₁ D} (e : ∀ w, ArithmeticGroupCohomology.localComponentGL w g = ArithmeticGroupCohomology.localComponentGL w h) : g = h :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL (Fin D.N) (w.adicCompletion D.K) => x.val a b) (e w))

theorem cmp_loc (w : RamanujanSelberg.Pl D.K) (x : GL (Fin D.N) (w.adicCompletion D.K)) : ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)

theorem cmp_loc_ne {w w' : RamanujanSelberg.Pl D.K} (h : w' ≠ w) (x : GL (Fin D.N) (w.adicCompletion D.K)) :
    ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))

theorem exists_glue (T : Finset (RamanujanSelberg.Pl D.K)) (x : ∀ w : RamanujanSelberg.Pl D.K, GL (Fin D.N) (w.adicCompletion D.K)) :
    ∃ g : FiniteAdelicGL₁₁ D, ∀ w, ArithmeticGroupCohomology.localComponentGL w g = if w ∈ T then x w else 1 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, fun w => by simp⟩
  | insert a T ha ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨g * ArithmeticGroupCohomology.localToAdelicGL a (x a), fun w => ?_⟩
    rw [map_mul, hg]
    by_cases e : w = a
    · subst e; simp [ha, cmp_loc]
    · simp [e, cmp_loc_ne D e]

theorem loc_comm {w : RamanujanSelberg.Pl D.K} {j : ℕ} {ϖ : (w.adicCompletion D.K)ˣ} {t g : FiniteAdelicGL₁₁ D} (ht : IsLoc D w j ϖ t)
    (hg : ArithmeticGroupCohomology.localComponentGL w g = 1) : g * t = t * g := by
  refine finiteAdelicGL_ext₃ D fun w' => ?_
  rw [map_mul, map_mul]
  by_cases e : w' = w
  · subst e; rw [hg, one_mul, mul_one]
  · have : ArithmeticGroupCohomology.localComponentGL w' t = 1 := by
      refine Units.ext (Matrix.ext fun a b => ?_)
      refine (ht a b w').trans ?_
      by_cases hab : a = b
      · rw [if_pos hab, dif_neg fun h => e h.1, hab, Units.val_one, Matrix.one_apply_eq]
      · rw [if_neg hab, Units.val_one, Matrix.one_apply_ne hab]
    rw [this, mul_one, one_mul]

variable {M : Type} [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin D.N) D.K) M)

def tr {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (g : FiniteAdelicGL₁₁ D) (h : ∀ u ∈ U', g⁻¹ * u * g ∈ U) :
    Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ) :=
  Rep.ofHom ⟨{ toFun := fun f => ⟨fun x => (f : FiniteAdelicGL₁₁ D → M) (x * g), fun u hu x => by
      have := f.2 _ (h u hu) (x * g)
      simpa [mul_assoc] using this⟩
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl },
    fun γ => LinearMap.ext fun f => Subtype.ext (funext fun x => by
      show σ γ ((f : FiniteAdelicGL₁₁ D → M) ((iK D γ)⁻¹ * (x * g))) = σ γ ((f : FiniteAdelicGL₁₁ D → M) ((iK D γ)⁻¹ * x * g))
      rw [mul_assoc])⟩

theorem tr_val {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (g : FiniteAdelicGL₁₁ D) (h : ∀ u ∈ U', g⁻¹ * u * g ∈ U) (f : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) (x : FiniteAdelicGL₁₁ D) :
    (((tr D σ g h).hom f : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U') : FiniteAdelicGL₁₁ D → M) x = (f : FiniteAdelicGL₁₁ D → M) (x * g) := rfl

theorem tr_inv {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (g : FiniteAdelicGL₁₁ D) (h : ∀ u ∈ U', g⁻¹ * u * g ∈ U) (h' : ∀ u ∈ U, g⁻¹⁻¹ * u * g⁻¹ ∈ U') :
    tr D σ g h ≫ tr D σ g⁻¹ h' = 𝟙 _ := by
  refine Rep.hom_ext ?_
  ext f x
  show (f : FiniteAdelicGL₁₁ D → M) (x * g⁻¹ * g) = (f : FiniteAdelicGL₁₁ D → M) x
  rw [inv_mul_cancel_right]

theorem isHecke_conj_translation {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (g : FiniteAdelicGL₁₁ D) (h : ∀ u ∈ U', g⁻¹ * u * g ∈ U)
    (h' : ∀ u ∈ U, g⁻¹⁻¹ * u * g⁻¹ ∈ U') (t : FiniteAdelicGL₁₁ D) (htg : g * t = t * g)
    (φ' : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)) (hφ : IsDoubleCosetHeckeOperator₃ D U' σ t φ') :
    IsDoubleCosetHeckeOperator₃ D U σ t (tr D σ g h ≫ φ' ≫ tr D σ g⁻¹ h') := by
  intro f x
  refine (hφ ((tr D σ g h).hom f) (x * g⁻¹)).trans ?_
  have inj : ∀ a b : FiniteAdelicGL₁₁ D, (a : FiniteAdelicGL₁₁ D ⧸ U') = b → ((g⁻¹ * a * g : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = (g⁻¹ * b * g : FiniteAdelicGL₁₁ D) := by
    intro a b e
    rw [QuotientGroup.eq] at e ⊢
    convert h _ e using 1
    group
  have inj' : ∀ a b : FiniteAdelicGL₁₁ D, (a : FiniteAdelicGL₁₁ D ⧸ U) = b → ((g * a * g⁻¹ : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U') = (g * b * g⁻¹ : FiniteAdelicGL₁₁ D) := by
    intro a b e
    rw [QuotientGroup.eq] at e ⊢
    have := h' _ e
    rw [inv_inv] at this
    convert this using 1
    group
  let c : FiniteAdelicGL₁₁ D ⧸ U' → FiniteAdelicGL₁₁ D ⧸ U := fun q => ((g⁻¹ * q.out * g : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U)
  have hc : ∀ a : FiniteAdelicGL₁₁ D, c (a : FiniteAdelicGL₁₁ D ⧸ U') = ((g⁻¹ * a * g : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) := fun a =>
    inj _ _ (QuotientGroup.out_eq' _)
  have et : g⁻¹ * t * g = t := by rw [mul_assoc, ← htg, inv_mul_cancel_left]
  have et' : g * t * g⁻¹ = t := by rw [htg, mul_inv_cancel_right]
  refine finsum_mem_eq_of_bijOn c ⟨?_, ?_, ?_⟩ fun q hq => ?_
  · rintro _ ⟨u, rfl⟩
    refine ⟨⟨_, h u.1 u.2⟩, ?_⟩
    show ((g⁻¹ * u.1 * g * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = c ((u.1 * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U')
    rw [hc]
    congr 1
    rw [mul_assoc (g⁻¹ * u.1) g t, htg]
    group
  · intro a _ b _ e
    induction a using QuotientGroup.induction_on
    induction b using QuotientGroup.induction_on
    rw [hc, hc] at e
    simpa [mul_assoc] using inj' _ _ e
  · rintro _ ⟨u, rfl⟩
    have hu := h' u.1 u.2
    rw [inv_inv] at hu
    refine ⟨((g * u.1 * g⁻¹ * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U'), ⟨⟨_, hu⟩, rfl⟩, ?_⟩
    show c _ = ((u.1 * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U)
    rw [hc]
    congr 1
    conv_rhs => rw [← et]
    group
  · show (f : FiniteAdelicGL₁₁ D → M) (x * g⁻¹ * q.out * g) = (f : FiniteAdelicGL₁₁ D → M) (x * (c q).out)
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (g⁻¹ * q.out * g)
    show _ = (f : FiniteAdelicGL₁₁ D → M) (x * Quotient.out ((g⁻¹ * q.out * g : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U))
    rw [hk, ← mul_assoc x, f.2 _ k.2]
    simp [mul_assoc]

theorem cohomologyEnd_naturality {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (Φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ))
    (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (φ' : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ))
    (e : φ ≫ Φ = Φ ≫ φ') (i : ℕ) (x : HcV D U σ i) :
    ((groupCohomology.functor ℂ (GL (Fin D.N) D.K) i).map Φ).hom (CohomologyEndomorphism₂ D U σ φ i x) =
      CohomologyEndomorphism₂ D U' σ φ' i (((groupCohomology.functor ℂ (GL (Fin D.N) D.K) i).map Φ).hom x) := by
  have h := congrArg (fun ψ => ((groupCohomology.functor ℂ (GL (Fin D.N) D.K) i).map ψ).hom x) e
  simp only [Functor.map_comp] at h
  exact h

theorem ker_nat {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (E : V →ₗ[ℂ] V')
    (T : Module.End ℂ V) (T' : Module.End ℂ V') (h : ∀ x, E (T x) = T' (E x)) :
    (⨆ k : ℕ, LinearMap.ker (T ^ k)) ≤ Submodule.comap E (⨆ k : ℕ, LinearMap.ker (T' ^ k)) := by
  refine iSup_le fun k x hx => ?_
  refine Submodule.mem_iSup_of_mem k ?_
  have hk : ∀ m y, E ((T ^ m) y) = (T' ^ m) (E y) := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ih => intro y; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← hk, hx, map_zero]

theorem ge_ne {U U' : Subgroup (FiniteAdelicGL₁₁ D)} (g : FiniteAdelicGL₁₁ D) (h : ∀ u ∈ U', g⁻¹ * u * g ∈ U)
    (h' : ∀ u ∈ U, g⁻¹⁻¹ * u * g⁻¹ ∈ U') (S : Set (RamanujanSelberg.Pl D.K)) (hg : ∀ w ∉ S, ArithmeticGroupCohomology.localComponentGL w g = 1)
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (i : ℕ) (hne : GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) : GeneralisedHeckeEigenspace₂ D U' σ S A i ≠ ⊥ := by
  let E : HcV D U σ i →ₗ[ℂ] HcV D U' σ i := ((groupCohomology.functor ℂ (GL (Fin D.N) D.K) i).map (tr D σ g h)).hom
  have hE : Function.Injective E := by
    refine Function.LeftInverse.injective (g := ((groupCohomology.functor ℂ (GL (Fin D.N) D.K) i).map (tr D σ g⁻¹ h')).hom) fun x => ?_
    have e := congrArg (fun ψ => ((groupCohomology.functor ℂ (GL (Fin D.N) D.K) i).map ψ).hom x) (tr_inv D σ g h h')
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at e
    exact e
  have hle : GeneralisedHeckeEigenspace₂ D U σ S A i ≤ Submodule.comap E (GeneralisedHeckeEigenspace₂ D U' σ S A i) := by
    intro x hx
    unfold GeneralisedHeckeEigenspace₂ at hx ⊢
    simp only [Submodule.mem_comap, Submodule.mem_iInf] at hx ⊢
    intro w hw j ϖ hϖ t ht φ' hφ'
    have hx' := hx w hw j ϖ hϖ t ht _ (isHecke_conj_translation D σ g h h' t (loc_comm D ht (hg w hw)) φ' hφ')
    refine ker_nat E _ _ (fun y => ?_) hx'
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
    congr 1
    refine cohomologyEnd_naturality D σ _ _ _ ?_ i y
    refine Rep.hom_ext ?_
    ext f x
    show ((φ'.hom ((tr D σ g h).hom f) : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U') : FiniteAdelicGL₁₁ D → M) (x * g * g⁻¹) = _
    rw [mul_inv_cancel_right]
    rfl
  intro hb
  exact hne ((Submodule.eq_bot_iff _).2 fun x hx => hE (((Submodule.eq_bot_iff _).1 hb _ (hle hx)).trans E.map_zero.symm))
end ArtinGaloisProofs.LevelConjugation₂
