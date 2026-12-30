import Gln.Functoriality.AdmissibleClasses.Statements.ArtinDedekind
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.PermutationLFunction
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.PermutationDeterminant
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.EmbeddingsAndPrimes
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.FormalEulerProduct
open NumberField IsDedekindDomain Matrix
open scoped Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleClasses.V.G
open ArtinSatoTate
theorem sec_surj {Γ Γ' : Type} [Group Γ] [Group Γ'] (p : Γ →* Γ') (hp : Function.Surjective p) (s : AutomorphicRepresentation.HasCyclicOrA5Sections Γ) :
    AutomorphicRepresentation.HasCyclicOrA5Sections Γ' := fun H' N' _ st => by
  let q : H'.comap p →* H' ⧸ N' := (QuotientGroup.mk' N').comp (p.subgroupComap H')
  have sq : Function.Surjective q := (QuotientGroup.mk'_surjective N').comp (p.subgroupComap_surjective_of_surjective H' hp)
  let e := QuotientGroup.quotientKerEquivOfSurjective q sq
  have : IsSimpleGroup (H'.comap p ⧸ q.ker) := e.isSimpleGroup
  exact (s (H'.comap p) q.ker this).imp (fun c => e.isCyclic.1 c) fun ⟨f⟩ => ⟨e.symm.trans f⟩
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
  (hS : SolubleTowers.ArtinIf F fun _ ρ => AutomorphicRepresentation.HasCyclicOrA5Sections ρ.range) (h5 : AutomorphicRepresentation.HasCyclicOrA5Sections Gal(L/F))
include hS h5
theorem exists_entire_artinL_of_irreducible {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] (τ : Representation ℂ Gal(L/F) V)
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
  have hsec : AutomorphicRepresentation.HasCyclicOrA5Sections (ρ.comp r).range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 hs, ← MonoidHom.range_eq_map]
    exact sec_surj _ ρ.rangeRestrict_surjective h5
  obtain ⟨Λ, hd, hL⟩ := (hS N (ρ.comp r) hc hirr hsec).2 hne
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
theorem noInv (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (τ : Representation ℂ Gal(L/F) V),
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
  · exact exists_entire_artinL_of_irreducible hS h5 τ hI hinv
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
theorem dedekindZeta_quotient_entire₂ (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K L] [IsScalarTower F K L] :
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
  obtain ⟨Λ, hd, hΛ⟩ := noInv hS h5 _ _ W.toRepresentation rfl hinv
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
omit hS h5 in
theorem g2_of {Ad : ∀ (K : Type) [Field K], Prop} (h : AutomorphicRepresentation.ArtinForCyclicA5Sections Ad) : AutomorphicRepresentation.DedekindForCyclicA5Sections Ad :=
  fun F K M _ _ _ _ _ _ _ _ _ _ a _ s => dedekindZeta_quotient_entire₂ (h F a) s K
end AdmissibleClasses.V.G
