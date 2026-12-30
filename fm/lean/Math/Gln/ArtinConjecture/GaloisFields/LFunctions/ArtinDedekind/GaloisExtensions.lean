import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.EulerFactorInduction
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.ArtinDedekind
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.StrongArtinDedekind
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.ArtinRepLocalWeilGroups
open DworkFamily.St (Qb Fld)

def Core (k : Fld) [NumberField k] : Prop := ∀ (N : ℕ) (ρ : Gal(Qb/k) →* GL (Fin N) ℂ), Continuous ρ →
  (ArtinSatoTate.rep ρ).IsIrreducible → ρ ≠ 1 → ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ArtinSatoTate.IsArtinLFunction ρ Λ

variable {F C M : Type} [Field F] [NumberField F] [Field C] [Field M] [Algebra F C] [Algebra F M] [Algebra C M]
  [IsScalarTower F C M] [IsGalois F C] [IsGalois F M] {N : ℕ} (ρ : Gal(C/F) →* GL (Fin N) ℂ) {Λ : ℂ → ℂ}

theorem l_down (h : ArtinSatoTate.IsArtinLFunction (ρ.comp (AlgEquiv.restrictNormalHom C : Gal(M/F) →* Gal(C/F))) Λ) :
    ArtinSatoTate.IsArtinLFunction ρ Λ := by
  intro Φ s hs
  let Φ' : ∀ v : ArtinSatoTate.Pl F, ArtinSatoTate.FrobAt M v := fun v => (ArtinSatoTate.sanFrob F M v).some
  convert h Φ' s hs using 1
  funext v
  obtain ⟨Ψ, hΨ⟩ := ArtinSatoTate.infl ArtinSatoTate.profiniteHilbertTheory_holds F C M N ρ v (Φ' v)
  rw [ArtinSatoTate.FrobAt.euler_eq, ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds F C _ (ArtinSatoTate.rep ρ) v (Φ v) Ψ, ← ArtinSatoTate.FrobAt.euler_eq]
  exact congrArg _ (hΨ _)

theorem l_up (h : ArtinSatoTate.IsArtinLFunction ρ Λ) :
    ArtinSatoTate.IsArtinLFunction (ρ.comp (AlgEquiv.restrictNormalHom C : Gal(M/F) →* Gal(C/F))) Λ := by
  intro Φ s hs
  choose Ψ hΨ using fun v => ArtinSatoTate.infl ArtinSatoTate.profiniteHilbertTheory_holds F C M N ρ v (Φ v)
  convert h Ψ s hs using 1
  funext v
  exact congrArg _ (hΨ v _).symm

theorem irred_down {G H : Type} [Group G] [Group H] (r : G →* H) (hr : Function.Surjective r) {V : Type}
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H V) (τ : Representation ℂ G V) (h : ∀ g, τ g = σ (r g))
    (hI : τ.IsIrreducible) : σ.IsIrreducible := by
  have up : Subrepresentation σ → Subrepresentation τ := fun U => ⟨U.toSubmodule, fun g v hv => h g ▸ U.apply_mem_toSubmodule (r g) hv⟩
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun U => ?_ }
  · have e' : (⊥ : Subrepresentation τ) = ⊤ :=
      Subrepresentation.toSubmodule_injective (congrArg Subrepresentation.toSubmodule e :)
    exact hI.toNontrivial.exists_pair_ne.elim fun a ⟨b, hab⟩ => hab (by
      rcases hI.eq_bot_or_eq_top a with rfl | rfl <;> rcases hI.eq_bot_or_eq_top b with rfl | rfl <;>
        first | rfl | exact e' | exact e'.symm)
  · let U' : Subrepresentation τ := ⟨U.toSubmodule, fun g v hv => h g ▸ U.apply_mem_toSubmodule (r g) hv⟩
    rcases hI.eq_bot_or_eq_top U' with e | e
    · exact .inl (Subrepresentation.toSubmodule_injective (congrArg Subrepresentation.toSubmodule e :))
    · exact .inr (Subrepresentation.toSubmodule_injective (congrArg Subrepresentation.toSubmodule e :))

section base
variable {k : Fld} [NumberField k] (h : Core k) {M : Type} [Field M] [NumberField M] [Algebra k M] [IsGalois k M]
include h

theorem artin_mat {N : ℕ} (ρ : Gal(M/k) →* GL (Fin N) ℂ) (hI : (ArtinSatoTate.rep ρ).IsIrreducible) (hne : ρ ≠ 1) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ArtinSatoTate.IsArtinLFunction ρ Λ := by
  have hfin := ArtinSatoTate.InvariantComplement₂.finiteDimensional_of_numberField (F := k) (L := M)
  have hq : IsGalois k Qb := inferInstance
  have hcont : Continuous ρ := ((ArtinSatoTate.openKer k M N ρ).1).2 ⟨⊤, inferInstance, fun σ hσ => by
    rw [IntermediateField.fixingSubgroup_top] at hσ
    rw [(Subgroup.mem_bot.1 hσ), map_one]⟩
  let i : M →ₐ[k] Qb := IsAlgClosed.lift
  let _ : Algebra M Qb := i.toRingHom.toAlgebra
  have : IsScalarTower k M Qb := .of_algebraMap_eq fun a => (i.commutes a).symm
  let r : Gal(Qb/k) →* Gal(M/k) := AlgEquiv.restrictNormalHom M
  have hsu : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective _
  obtain ⟨Λ, hd, hL⟩ := h N (ρ.comp r) (hcont.comp (ArtinSatoTate.Up.cont_restrict k M Qb))
    (ArtinSatoTate.Up.irred_of_surj r hsu (ArtinSatoTate.rep ρ) _ (fun g => rfl) hI)
    (fun e => hne (MonoidHom.ext fun x => by
      obtain ⟨g, rfl⟩ := hsu x
      exact DFunLike.congr_fun e g))
  exact ⟨Λ, hd, l_down ρ hL⟩

theorem noInv_aux (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ Gal(M/k) V), Module.finrank ℂ V = n →
    τ.invariants = ⊥ → ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ArtinSatoTate.IsArtinR τ Λ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ τ hn hinv
  by_cases h0 : n = 0
  · exact ⟨fun _ => 1, differentiable_const _, ArtinSatoTate.InvariantComplement₂.artin_zero ArtinSatoTate.form τ (hn.trans h0)⟩
  by_cases hI : τ.IsIrreducible
  · obtain ⟨N, ρ, e, he⟩ := ArtinSatoTate.InvariantComplement₂.exists_rep τ
    obtain ⟨Λ, hd, hΛ⟩ := artin_mat h ρ (ArtinSatoTate.InvariantComplement₂.irr_transport e he hI) (SolubleTowers.SolubleImageInduction.ne_one e he hinv hI)
    refine ⟨Λ, hd, fun Φ s hs1 => ?_⟩
    convert hΛ Φ s hs1 using 1
    funext v
    rw [ArtinSatoTate.FrobAt.euler_eq, (ArtinSatoTate.form k M v (Φ v) V τ _).1 _ (ArtinSatoTate.rep ρ) e he]
  have hfin := ArtinSatoTate.InvariantComplement₂.finiteDimensional_of_numberField (F := k) (L := M)
  have hnt : Nontrivial V := by
    apply Module.nontrivial_of_finrank_pos (R := ℂ)
    omega
  have hnt' : (⊥ : Subrepresentation τ) ≠ ⊤ := fun h =>
    bot_ne_top (congrArg Subrepresentation.toSubmodule h : (⊥ : Submodule ℂ V) = ⊤)
  have hex : ∃ U : Subrepresentation τ, U ≠ ⊥ ∧ U ≠ ⊤ := by
    by_contra hcon
    push Not at hcon
    exact hI { exists_pair_ne := ⟨⊥, ⊤, hnt'⟩, eq_bot_or_eq_top := fun U => (em (U = ⊥)).imp_right (hcon U) }
  obtain ⟨U, hU0, hU1⟩ := hex
  obtain ⟨U', hc⟩ := exists_isCompl U
  have hU'1 : U' ≠ ⊤ := fun h => hU0 (by simpa [h] using hc.inf_eq_bot)
  have lt : ∀ W : Subrepresentation τ, W ≠ ⊤ → Module.finrank ℂ W.toSubmodule < n := fun W hW => by
    rw [← hn]
    apply Submodule.finrank_lt
    intro h
    exact hW (Subrepresentation.toSubmodule_injective h)
  obtain ⟨Λ₁, d₁, h₁⟩ := ih _ (lt U hU1) U.toSubmodule U.toRepresentation rfl (ArtinSatoTate.InvariantComplement₂.inv_sub hinv U)
  obtain ⟨Λ₂, d₂, h₂⟩ := ih _ (lt U' hU'1) U'.toSubmodule U'.toRepresentation rfl (ArtinSatoTate.InvariantComplement₂.inv_sub hinv U')
  exact ⟨_, d₁.mul d₂, ArtinSatoTate.InvariantComplement₂.artin_split ArtinSatoTate.form U U' (ArtinSatoTate.InvariantComplement₂.compl_sub hc) h₁ h₂⟩

variable (K : Type) [Field K] [NumberField K] [Algebra k K] [Algebra K M] [IsScalarTower k K M] [IsGalois K M]

theorem artin_in {N : ℕ} (ρ : Gal(M/K) →* GL (Fin N) ℂ) (hI : (ArtinSatoTate.rep ρ).IsIrreducible) (hne : ρ ≠ 1) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ArtinSatoTate.IsArtinLFunction ρ Λ := by
  obtain ⟨W, _, _, _, σ, hσ, hL⟩ := SolubleTowers.indL k K M _ (ArtinSatoTate.rep ρ)
  obtain ⟨Λ, hd, hΛ⟩ := noInv_aux h _ W σ rfl (hσ (SolubleTowers.SolubleImageInduction.rep_ne hI hne))
  exact ⟨Λ, hd, hL Λ hΛ⟩

theorem dedekind_in (K' : Type) [Field K'] [NumberField K'] [Algebra K K'] [Algebra K' M] [IsScalarTower K K' M] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → dedekindZeta K' s = g s * dedekindZeta K s := by
  have hfinM := ArtinSatoTate.InvariantComplement₂.finiteDimensional_of_numberField (F := K) (L := M)
  have hfinK := ArtinSatoTate.InvariantComplement₂.finiteDimensional_of_numberField (F := K) (L := K')
  have hX : Finite (K' →ₐ[K] M) := inferInstance
  let τ := ArtinSatoTate.perm Gal(M/K) (K' →ₐ[K] M)
  obtain ⟨hz, h1⟩ := SolubleTowers.SolubleImageInduction.permAll K K' M
  let I : Subrepresentation τ := ⟨τ.invariants, fun g v hv h => by rw [hv g, hv h]⟩
  obtain ⟨W, hc⟩ := exists_isCompl I
  have hinv : W.toRepresentation.invariants = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hyI : (y : (K' →ₐ[K] M) → ℂ) ∈ I.toSubmodule := fun g => congrArg Subtype.val (hy g)
    exact Subtype.ext ((Submodule.disjoint_def.1 (ArtinSatoTate.InvariantComplement₂.compl_sub hc).disjoint) _ hyI y.2)
  obtain ⟨W', _, _, _, σ, hσ, hL⟩ := SolubleTowers.indL k K M _ W.toRepresentation
  obtain ⟨Λ, hd, hΛ'⟩ := noInv_aux h _ W' σ rfl (hσ hinv)
  refine ⟨Λ, hd, fun s hs1 => ?_⟩
  let Φ : ∀ v, ArtinSatoTate.FrobAt M v := fun v => (ArtinSatoTate.sanFrob K M v).some
  have hprod := ((hL Λ hΛ') Φ s hs1).mul (ArtinSatoTate.eulerZ K s hs1)
  have e' : (fun v : ArtinSatoTate.Pl K => ((Φ v).eulerR τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) = fun v =>
      ((Φ v).eulerR W.toRepresentation ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
      (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
    funext v
    rw [(ArtinSatoTate.form K M v (Φ v) _ τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))).2.1 I W (ArtinSatoTate.InvariantComplement₂.compl_sub hc),
      (ArtinSatoTate.form K M v (Φ v) _ I.toRepresentation ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))).2.2.1
        h1 (fun g => LinearMap.ext fun y => Subtype.ext (y.2 g)), mul_inv, mul_comm]
  have hzs := hz Φ s hs1
  rw [show (fun v => ((Φ v).eulerR (ArtinSatoTate.perm Gal(M/K) (K' →ₐ[K] M)) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
    = _ from e'] at hzs
  exact hzs.unique hprod
end base
end ArtinGaloisProofs.ArtinRepLocalWeilGroups
