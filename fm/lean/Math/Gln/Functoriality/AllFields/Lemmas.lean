import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.EulerFactorInduction
import Gln.Functoriality.AdmissibleClasses.StrongArtin.Dedekind
open NumberField IsDedekindDomain Matrix
open scoped Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace FunctorialityAllFields.DedekindConjecture₂
open ArtinSatoTate
def Hol (F : Type) [Field F] [NumberField F] : Prop := ∀ (N : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ), Continuous ρ →
  (rep ρ).IsIrreducible → ρ ≠ 1 → ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ IsArtinLFunction ρ Λ
def NoInv (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (τ : Representation ℂ Gal(L/F) V), τ.invariants = ⊥ → ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ IsArtinR τ Λ
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
theorem exists_entire_artin_of_irreducible (hS : Hol F) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] (τ : Representation ℂ Gal(L/F) V)
    (hI : τ.IsIrreducible) (hinv : τ.invariants = ⊥) : ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ IsArtinR τ Λ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : V)
  obtain ⟨N, ρ, e, he⟩ := ArtinSatoTate.InvariantComplement₂.exists_rep τ
  have hI' := ArtinSatoTate.InvariantComplement₂.irr_transport e he hI
  have hfin := ArtinSatoTate.InvariantComplement₂.finiteDimensional_of_numberField (F := F) (L := L)
  let i : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ : Algebra L (AlgebraicClosure F) := i.toRingHom.toAlgebra
  have : IsScalarTower F L (AlgebraicClosure F) :=
    .of_algebraMap_eq fun a => (i.commutes a).symm
  let r : Gal(AlgebraicClosure F/F) →* Gal(L/F) := AlgEquiv.restrictNormalHom L
  have hs : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective _
  have hc0 : Continuous ρ := ArtinSatoTate.Ok.cont_of_finLev ρ ⟨⊤, inferInstance, fun σ hσ => by
    rw [IntermediateField.fixingSubgroup_top] at hσ
    rw [(Subgroup.mem_bot.1 hσ), map_one]⟩
  have hc : Continuous (ρ.comp r) := hc0.comp (ArtinSatoTate.Up.cont_restrict F L _)
  have hirr : (rep (ρ.comp r)).IsIrreducible := ArtinSatoTate.Up.irred_of_surj r hs (rep ρ) _ (fun g => rfl) hI'
  have hne : ρ.comp r ≠ 1 := by
    intro h1
    apply hy
    have hyI : y ∈ τ.invariants := fun g => by
      obtain ⟨u, rfl⟩ := hs g
      apply e.injective
      rw [he]
      have : ρ (r u) = 1 := DFunLike.congr_fun h1 u
      simp [rep, this]
    rw [hinv] at hyI
    exact (Submodule.mem_bot ℂ).1 hyI
  obtain ⟨Λ, hd, hL⟩ := hS N (ρ.comp r) hc hirr hne
  refine ⟨Λ, hd, fun Φ s hs1 => ?_⟩
  let Φ' : ∀ v : Pl F, FrobAt (AlgebraicClosure F) v := fun v => (ArtinSatoTate.sanFrob F _ v).some
  have hp := hL Φ' s hs1
  have e' : (fun v : Pl F => ((Φ v).eulerR τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
      fun v : Pl F => ((Φ' v).euler (ρ.comp r) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ := by
    funext v
    obtain ⟨Ψ, hΨ⟩ := ArtinSatoTate.infl ArtinSatoTate.profiniteHilbertTheory_holds F L _ N ρ v (Φ' v)
    rw [(ArtinSatoTate.form F L v (Φ v) V τ _).1 _ (rep ρ) e he, ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds F L _ (rep ρ) v (Φ v) Ψ, ← FrobAt.euler_eq]
    exact congrArg _ (hΨ _)
  rw [e']
  exact hp
theorem noInv (hS : Hol F) (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (τ : Representation ℂ Gal(L/F) V),
    Module.finrank ℂ V = n → τ.invariants = ⊥ → ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ IsArtinR τ Λ := by
  have hfin := ArtinSatoTate.InvariantComplement₂.finiteDimensional_of_numberField (F := F) (L := L)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ τ hn hinv
  by_cases h0 : n = 0
  · exact ⟨fun _ => 1, differentiable_const _, ArtinSatoTate.InvariantComplement₂.artin_zero ArtinSatoTate.form τ (hn.trans h0)⟩
  have hnt : Nontrivial V := by
    apply Module.nontrivial_of_finrank_pos (R := ℂ)
    omega
  by_cases hI : τ.IsIrreducible
  · exact exists_entire_artin_of_irreducible hS τ hI hinv
  have hnt' : (⊥ : Subrepresentation τ) ≠ ⊤ := fun h => by
    have h1 : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top h1
  have hex : ∃ U : Subrepresentation τ, U ≠ ⊥ ∧ U ≠ ⊤ := by
    by_contra hcon
    push Not at hcon
    have hs : ∀ U : Subrepresentation τ, U = ⊥ ∨ U = ⊤ := fun U =>
      (em (U = ⊥)).imp_right (hcon U)
    exact hI { exists_pair_ne := ⟨⊥, ⊤, hnt'⟩, eq_bot_or_eq_top := hs }
  obtain ⟨U, hU0, hU1⟩ := hex
  obtain ⟨U', hc⟩ := exists_isCompl U
  have hU'1 : U' ≠ ⊤ := fun h => hU0 (by simpa [h] using hc.inf_eq_bot)
  have lt : ∀ W : Subrepresentation τ, W ≠ ⊤ → Module.finrank ℂ W.toSubmodule < n := fun W hW => by
    rw [← hn]
    apply Submodule.finrank_lt
    intro h
    exact hW (Subrepresentation.toSubmodule_injective h)
  have sub : ∀ W : Subrepresentation τ, W ≠ ⊤ → ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ IsArtinR W.toRepresentation Λ :=
    fun W hW => ih _ (lt W hW) W.toSubmodule W.toRepresentation rfl (ArtinSatoTate.InvariantComplement₂.inv_sub hinv W)
  obtain ⟨Λ₁, d₁, h₁⟩ := sub U hU1
  obtain ⟨Λ₂, d₂, h₂⟩ := sub U' hU'1
  exact ⟨_, d₁.mul d₂, ArtinSatoTate.InvariantComplement₂.artin_split ArtinSatoTate.form U U' (ArtinSatoTate.InvariantComplement₂.compl_sub hc) h₁ h₂⟩
theorem dedekindZeta_quotient_entire (hN : NoInv F L) (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K L] [IsScalarTower F K L] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → dedekindZeta K s = g s * dedekindZeta F s := by
  have hfinL := InvariantComplement₂.finiteDimensional_of_numberField (F := F) (L := L)
  have hfinK := InvariantComplement₂.finiteDimensional_of_numberField (F := F) (L := K)
  have hX : Finite (K →ₐ[F] L) := inferInstance
  let τ := perm Gal(L/F) (K →ₐ[F] L)
  obtain ⟨hz, h1⟩ := ArtinSatoTate.dedekindZetaEqInducedL_of_permDet ArtinSatoTate.permDet (ArtinSatoTate.permAr ArtinSatoTate.profiniteHilbertTheory_holds) ArtinSatoTate.eulerZ F K L
  let I : Subrepresentation τ := ⟨τ.invariants, fun g v hv h => by
    rw [hv g, hv h]⟩
  obtain ⟨W, hc⟩ := exists_isCompl I
  have hinv : W.toRepresentation.invariants = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hyI : (y : (K →ₐ[F] L) → ℂ) ∈ I.toSubmodule := fun g => congrArg Subtype.val (hy g)
    have hyW : (y : (K →ₐ[F] L) → ℂ) ∈ W.toSubmodule := y.2
    have hd := (InvariantComplement₂.compl_sub hc).disjoint
    exact Subtype.ext ((Submodule.disjoint_def.1 hd) _ hyI hyW)
  obtain ⟨Λ, hd, hΛ⟩ := hN _ W.toRepresentation hinv
  refine ⟨Λ, hd, fun s hs => ?_⟩
  let Φ : ∀ v, FrobAt L v := fun v => (ArtinSatoTate.sanFrob F L v).some
  have hprod := (hΛ Φ s hs).mul (ArtinSatoTate.eulerZ F s hs)
  have e' : (fun v : Pl F => ((Φ v).eulerR τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) = fun v =>
      ((Φ v).eulerR W.toRepresentation ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
      (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
    funext v
    have hf := ArtinSatoTate.form F L v (Φ v) _ τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
    rw [hf.2.1 I W (InvariantComplement₂.compl_sub hc)]
    have hI1 := (ArtinSatoTate.form F L v (Φ v) _ I.toRepresentation ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))).2.2.1
      h1 (fun g => LinearMap.ext fun y => Subtype.ext (y.2 g))
    rw [hI1, mul_inv, mul_comm]
  have hzs := hz Φ s hs
  rw [show (fun v => ((Φ v).eulerR (perm Gal(L/F) (K →ₐ[F] L)) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
    = _ from e'] at hzs
  exact hzs.unique hprod
theorem noInv' (hS : Hol F) : NoInv F L := fun V _ _ _ τ h => noInv hS _ V τ rfl h
end
theorem exists_galois_overfield (K : Type) [Field K] [NumberField K] : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M), IsGalois ℚ M := by
  have : IsAlgClosure ℚ (AlgebraicClosure K) := IsAlgClosure.ofAlgebraic ℚ K _
  let M := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
  have : FiniteDimensional ℚ M := inferInstance
  have : NumberField M := {}
  have : Normal ℚ M := normalClosure.normal ℚ K (AlgebraicClosure K)
  exact ⟨M, inferInstance, inferInstance, inferInstance, {}⟩
theorem down (h : Hol ℚ) {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] [IsGalois ℚ M] :
    NoInv F M := fun V _ _ _ τ hτ => by
  obtain ⟨W, _, _, _, σ, hσ, hL⟩ := SolubleTowers.indL ℚ F M V τ
  obtain ⟨Λ, hd, hΛ⟩ := noInv' (L := M) h W σ (hσ hτ)
  exact ⟨Λ, hd, hL Λ hΛ⟩
theorem dedekind_conjecture_relative_of_hol (h : Hol ℚ) (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → dedekindZeta K s = g s * dedekindZeta F s := by
  obtain ⟨M, _, _, _, g⟩ := exists_galois_overfield K
  let _ : Algebra F M := ((algebraMap K M).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K M := .of_algebraMap_eq fun _ => rfl
  have : IsGalois F M := IsGalois.tower_top_of_isGalois ℚ F M
  exact dedekindZeta_quotient_entire (L := M) (down h) K
theorem artin_holomorphy_of_rat (h : Hol ℚ) (F : Type) [Field F] [NumberField F] : Hol F := by
  intro N ρ hc hI hne
  obtain ⟨E, fd, hE⟩ := Ok.finLev_of_cont ρ hc
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨M, _, _, _, g⟩ := exists_galois_overfield E
  let _ : Algebra F M := ((algebraMap E M).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E M := .of_algebraMap_eq fun _ => rfl
  have : IsGalois F M := IsGalois.tower_top_of_isGalois ℚ F M
  have : Algebra.IsAlgebraic E M := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let j : M →ₐ[E] AlgebraicClosure F := IsAlgClosed.lift
  let _ : Algebra M (AlgebraicClosure F) := j.toRingHom.toAlgebra
  have : IsScalarTower F M (AlgebraicClosure F) := .of_algebraMap_eq fun a => (j.commutes (algebraMap F E a)).symm
  let r : Gal(AlgebraicClosure F/F) →* Gal(M/F) := AlgEquiv.restrictNormalHom M
  have hs : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective _
  have hk : r.ker ≤ ρ.ker := fun u hu => hE u fun x => by
    have e := AlgEquiv.restrictNormal_commutes u M (algebraMap E M x)
    rw [show u.restrictNormal M = 1 from hu] at e
    have e2 : algebraMap M (AlgebraicClosure F) (algebraMap E M x) = x := j.commutes x
    rw [AlgEquiv.one_apply, e2] at e
    exact e.symm
  let ρ₀ := r.liftOfRightInverse (Function.surjInv hs) (Function.rightInverse_surjInv hs) ⟨ρ, hk⟩
  have e : ρ₀.comp r = ρ := r.liftOfRightInverse_comp _ _ _
  have er : ∀ w, rep ρ₀ (r w) = rep ρ w := fun w => by rw [← e]; rfl
  have hI₀ : (rep ρ₀).IsIrreducible := by
    let o : Subrepresentation (rep ρ₀) ≃o Subrepresentation (rep ρ) :=
      { toFun := fun U => ⟨U.toSubmodule, fun u v hv => by rw [← er]; exact U.apply_mem_toSubmodule (r u) hv⟩
        invFun := fun U => ⟨U.toSubmodule, fun u v hv => by
          obtain ⟨w, rfl⟩ := hs u
          rw [er]
          exact U.apply_mem_toSubmodule w hv⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact o.isSimpleOrder_iff.2 hI
  obtain ⟨Λ, hd, hΛ⟩ := down h (F := F) (M := M) _ (rep ρ₀) (SolubleTowers.SolubleImageInduction.rep_ne hI₀ fun q => hne (by rw [← e, q]; rfl))
  refine ⟨Λ, hd, fun Φ s hs1 => ?_⟩
  choose Ψ hΨ using fun v => ArtinSatoTate.infl ArtinSatoTate.profiniteHilbertTheory_holds F M _ N ρ₀ v (Φ v)
  have hp := hΛ Ψ s hs1
  simp only [← FrobAt.euler_eq, hΨ] at hp
  rw [← e]
  exact hp
end FunctorialityAllFields.DedekindConjecture₂
