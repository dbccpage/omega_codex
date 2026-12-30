import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.QuadraticRoot
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.Existence
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace TotallyRealFunctoriality.V4
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La

section
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem unrIn_of (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k)
    (H : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → Ine P ⊓ Gal k ≤ Gal k') : AutomorphicTensorProduct.UnrIn h v := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower k k' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine (BaseChangeAndInduction.Q.ramification_inertia_unramified_place h v).2 fun q hq => ?_
  obtain ⟨P, hP, rfl, e⟩ := BaseChangeAndInduction.Q.exists_max h hq
  exact (CharactersWithLocalConditions.dict k k' P).1.2 (by rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]; exact H P hP e)

theorem unr_iff (C : CycExt k k' 2 s σ η) (v : AutomorphicTensorProduct.Pl k) : η.Unr v ↔ AutomorphicTensorProduct.UnrIn C.le v := by
  rw [(AutomorphicTensorProduct.places k k' 2 s σ η C Nat.prime_two v).2.2.2.1, ClassFieldsTheory.H.cond_zero (Hecke.loc_cont η v)]
  refine ⟨fun h => BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.1 (BaseChangeAndInduction.QuadraticCharacterInduction.unr_of_hecke h), fun h x hx => ?_⟩
  exact h x (F.mem_completionUnits_iff_ord.2 (LocalCoefficients.Loc.od_eq_of_norm_eq₂ (x := ptV k v) (k := 0) (by rw [neg_zero, zpow_zero]; exact hx)))

theorem triv_iff (C : CycExt k k' 2 s σ η) (v : AutomorphicTensorProduct.Pl k) : BaseChangeAndInduction.lch η v = 1 ↔ AutomorphicTensorProduct.SplitIn C.le v :=
  ((AutomorphicTensorProduct.places k k' 2 s σ η C Nat.prime_two v).2.1).symm
end

section
variable {k M k₁ L : Fld} [NumberField k] [NumberField M] [NumberField k₁] [NumberField L]
  {s s₁ : G} {σ : M ≃+* M} {σ₁ : k₁ ≃+* k₁} {η η₁ : Hecke k}

theorem exists_cycExt_two_of_disjoint (C : CycExt k M 2 s σ η) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁)
    (hL : Gal L = Gal M ⊓ Gal k₁) (hk₁L : k₁ ≤ L) {t : G} (ht1 : t ∈ Gal k₁) (htM : t ∉ Gal M) :
    ∃ τ : L ≃+* L, CycExt k₁ L 2 t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C₁.le η) := by
  obtain ⟨ξ, hξ, -⟩ := C.hom
  obtain ⟨χ, hχ, hη⟩ := C.eta
  have inc := CharactersWithLocalConditions.Gal_anti C₁.le
  have htk : t ∈ Gal k := inc ht1
  have hG : GalOver k L := by
    have g1 := AutomorphicTensorProduct.galOver_of_cyc C
    have g2 := AutomorphicTensorProduct.galOver_of_cyc C₁
    refine ⟨C₁.le.trans hk₁L, fun g hg h hh => ?_⟩
    rw [hL] at hh ⊢
    exact ⟨g1.2 g hg h hh.1, g2.2 g hg h hh.2⟩
  let τ : L ≃+* L :=
    { toFun := fun a => ⟨t a, ClassFieldsTheory.I.map_mem hG ⟨t, htk⟩ a⟩
      invFun := fun a => ⟨t⁻¹ a, ClassFieldsTheory.I.map_mem hG ⟨t, htk⟩⁻¹ a⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  refine ⟨τ, hk₁L, ht1, fun a => rfl, ⟨ξ.comp (Subgroup.inclusion inc), fun g => ?_, ?_⟩,
    ⟨χ.comp (Subgroup.inclusion inc), fun g => ?_, AutomorphicTensorProduct.isArt_res C₁.le (AutomorphicTensorProduct.chi_cont hχ) hη⟩⟩
  · rw [MonoidHom.comp_apply, hξ, hL]
    exact ⟨fun h => ⟨h, g.2⟩, fun h => h.1⟩
  · have : ξ ⟨t, htk⟩ ≠ 1 := fun e => htM ((hξ _).1 e)
    show ξ ⟨t, htk⟩ = _
    generalize ξ ⟨t, htk⟩ = z at this
    revert z; decide
  · rw [MonoidHom.comp_apply, hχ, hL]
    exact ⟨fun h => ⟨h, g.2⟩, fun h => h.1⟩
end

structure Good (K : Fld) : Prop where
  same : ∀ c c', IsCx c → IsCx c' → c⁻¹ * c' ∈ Gal K
  stab : ∀ c, IsCx c → ∀ a ∈ K, c a ∈ K

theorem Good.sup {K K' : Fld} (h : Good K) (h' : Good K') : Good (K ⊔ K') where
  same c c' hc hc' := by
    rw [CharactersWithLocalConditions.Gal_sup]; exact ⟨h.same c c' hc hc', h'.same c c' hc hc'⟩
  stab c hc := by
    have : (K ⊔ K' : Fld) ≤ (K ⊔ K' : Fld).comap c.toAlgHom := sup_le
      (fun x hx => (le_sup_left : K ≤ K ⊔ K') (h.stab c hc x hx))
      (fun x hx => (le_sup_right : K' ≤ K ⊔ K') (h'.stab c hc x hx))
    exact fun a ha => this ha

theorem good_Q {t : ℕ} {X : Zb} (hX : X ^ 2 - X + (t : Zb) = 0) (ht : 0 < t) : Good (RootQuadraticField X) where
  same c c' hc hc' := by
    rw [mem_gal_rootQuadraticField_iff, mul_smul, complexConj_smul_root hX ht hc', inv_smul_eq_iff, complexConj_smul_root hX ht hc]
  stab c hc := by
    have : RootQuadraticField X ≤ (RootQuadraticField X).comap c.toAlgHom := IntermediateField.adjoin_simple_le_iff.2 (by
      show c (X : Qb) ∈ RootQuadraticField X
      have e : c (X : Qb) = ((1 - X : Zb) : Qb) := congrArg (fun y : Zb => (y : Qb)) (complexConj_smul_root hX ht hc)
      rw [e, show ((1 - X : Zb) : Qb) = 1 - (X : Qb) from (map_sub (algebraMap Zb Qb) 1 X).trans (by rw [map_one])]
      exact sub_mem (one_mem _) root_mem_rootQuadraticField)
    exact fun a ha => this ha

theorem good_F (F : Fld) [NumberField F] (h : IsTotallyReal F ∨ IsCMField F) : Good F := by
  rcases h with t | cm
  · have hc : ∀ c, IsCx c → c ∈ Gal F := fun c hc => P.cx (plus_self inferInstance t) hc
    exact ⟨fun c c' a b => mul_mem (inv_mem (hc c a)) (hc c' b), fun c a x hx => by
      rw [mem_Gal.1 (hc c a) x hx]; exact hx⟩
  · refine ⟨fun c c' hc hc' => mem_Gal.2 fun x hx => ?_, fun c hc a ha => ?_⟩
    · rw [AlgEquiv.mul_apply, show x = ((⟨x, hx⟩ : F) : Qb) from rfl, ← cc_eq hc', cc_eq hc]
      exact c.symm_apply_apply _
    · rw [show a = ((⟨a, ha⟩ : F) : Qb) from rfl, ← cc_eq hc]
      exact SetLike.coe_mem _

theorem cm_of_good (K : Fld) [NumberField K] (hg : Good K) {c : G} (hc : IsCx c) (hn : c ∉ Gal K) : IsCMField K := by
  have cc : ∀ x, c (c x) = x := fun x => congr($(complexConjugation_sq hc) x)
  let σ : K ≃ₐ[ℚ] K :=
    { toFun := fun a => ⟨c a, hg.stab c hc a a.2⟩
      invFun := fun a => ⟨c a, hg.stab c hc a a.2⟩
      left_inv := fun a => Subtype.ext (cc a)
      right_inv := fun a => Subtype.ext (cc a)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp)
      commutes' := fun q => Subtype.ext (by simp) }
  refine AutomorphicTensorProduct.isCMField_of_isConj _ (σ := σ) ?_ ?_
  · intro h
    apply hn
    refine mem_Gal.2 fun x hx => ?_
    exact congrArg (fun f : K ≃ₐ[ℚ] K => ((f ⟨x, hx⟩ : K) : Qb)) h
  · intro ψ
    obtain ⟨ψ', hψ'⟩ := CharactersWithLocalConditions.exists_ext K ψ
    obtain ⟨c', hc'⟩ := CharactersWithLocalConditions.exists_conj ψ'
    have e := hg.same c c' hc ⟨ψ', hc'⟩
    refine RingHom.ext fun x => ?_
    have e1 : c' (x : Qb) = c x := by
      have := CharactersWithLocalConditions.mem_Gal.1 e x x.2
      rw [AlgEquiv.mul_apply] at this
      have := congrArg c this
      rwa [show c (c⁻¹ (c' x)) = c' x from c.apply_symm_apply _] at this
    show starRingEnd ℂ (ψ x) = ψ (σ x)
    rw [← hψ', ← hψ', ← hc', e1]
    rfl

end TotallyRealFunctoriality.V4
