import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.ArtinDedekind
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.FiniteHeightFields
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.PermutationLFunction
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.EmbeddingsAndPrimes
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.PermutationDeterminant
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.FormalEulerProduct
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace SolubleTowers
open ArtinSatoTate
def ArtinLFunctionInduction : Prop := ∀ (F K M : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M] [IsGalois F M] (V : Type) [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (τ : Representation ℂ Gal(M/K) V), ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
    (σ : Representation ℂ Gal(M/F) W), (τ.invariants = ⊥ → σ.invariants = ⊥) ∧ ∀ Λ, IsArtinR σ Λ → IsArtinR τ Λ
def NoInvR : Prop := ∀ (F M : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field M] [NumberField M] [Algebra F M] [IsGalois F M],
  Group.IsSolvable (Subgroup.normalClosure {c : Gal(M/F) | ∃ φ : M →+* ℂ, ComplexEmbedding.IsConj φ c}) →
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (τ : Representation ℂ Gal(M/F) V), τ.invariants = ⊥ →
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ IsArtinR τ Λ
end SolubleTowers
end
end
section
open NumberField IsDedekindDomain IntermediateField
noncomputable section
namespace SolubleTowers.TowerEquivalences

def eqv {F K : Type} [Field F] [Field K] [Algebra F K] {E E' : IntermediateField F K} (h : E ≤ E') :
    E' ≃+* extendScalars h where
  toFun x := ⟨x.1, (mem_extendScalars h).2 x.2⟩
  invFun x := ⟨x.1, (mem_extendScalars h).1 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem step {F K : Type} [Field F] [Field K] [Algebra F K] {E E' : IntermediateField F K}
    (s : SolubleArtinTransfer.Step F K E E') : ∃ h : E ≤ E', IsGalois E (extendScalars h) ∧
      (Module.finrank E (extendScalars h)).Prime := by
  obtain ⟨h, hs⟩ := s
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  obtain ⟨hg, -, hp⟩ : SolubleArtinTransfer.CycPrime E E' := hs
  have hc : (algebraMap E (extendScalars h)).comp (RingEquiv.refl E : E →+* E) =
      ((eqv h : E' ≃+* extendScalars h) : E' →+* extendScalars h).comp (algebraMap E E') := by
    ext x; rfl
  refine ⟨h, IsGalois.of_equiv_equiv (f := RingEquiv.refl E) (g := eqv h) hc, ?_⟩
  rwa [← Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl E) (eqv h) hc]

theorem tower {F K : Type} [Field F] [Field K] [Algebra F K] (h : SolubleArtinTransfer.FinHt F K) : IsTower F K :=
  Relation.ReflTransGen.mono (r := SolubleArtinTransfer.Step F K) (fun _ _ s => step s) _ _ h

def topEqv (A B : Type) [Field A] [Field B] [Algebra A B] :
    B ≃+* extendScalars (bot_le : (⊥ : IntermediateField A B) ≤ ⊤) where
  toFun x := ⟨x, (mem_extendScalars _).2 (mem_top)⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem one {A B : Type} [Field A] [Field B] [Algebra A B] (hg : IsGalois A B)
    (hp : (Module.finrank A B).Prime) : IsTower A B := by
  have hc : (algebraMap (⊥ : IntermediateField A B)
        (extendScalars (bot_le : (⊥ : IntermediateField A B) ≤ ⊤))).comp
        (((botEquiv A B).symm.toRingEquiv : A ≃+* (⊥ : IntermediateField A B)) :
          A →+* (⊥ : IntermediateField A B)) =
      ((topEqv A B : B ≃+* _) : B →+* _).comp (algebraMap A B) := by
    ext x
    simp [topEqv]
  refine Relation.ReflTransGen.single ⟨bot_le, IsGalois.of_equiv_equiv
    (f := (botEquiv A B).symm.toRingEquiv) (g := topEqv A B) hc, ?_⟩
  rwa [← Algebra.finrank_eq_of_equiv_equiv (botEquiv A B).symm.toRingEquiv (topEqv A B) hc]

theorem adm {F K L : Type} [Field F] [IsTotallyReal F] [Field K] [Algebra F K] [Field L]
    [NumberField L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] [IsGalois F L]
    (hs : Group.IsSolvable Gal(L/F)) : Admissible K := by
  let e : F ≃+* (algebraMap F K).fieldRange := (algebraMap F K).rangeRestrictFieldEquiv
  have hc : (algebraMap (algebraMap F K).fieldRange L).comp (e : F →+* _) =
      ((RingEquiv.refl L : L ≃+* L) : L →+* L).comp (algebraMap F L) := by
    ext x
    exact (IsScalarTower.algebraMap_apply F K L x).symm
  have hx : ∀ x : F, algebraMap (algebraMap F K).fieldRange L (e x) = algebraMap F L x :=
    fun x => congrArg (fun g : F →+* L => g x) hc
  refine ⟨(algebraMap F K).fieldRange, L, inferInstance, inferInstance, inferInstance,
    IsTotallyReal.ofRingEquiv e, IsGalois.of_equiv_equiv (f := e) (g := RingEquiv.refl L) hc, ?_⟩
  let r : Gal(L/(algebraMap F K).fieldRange) →* Gal(L/F) :=
    { toFun := fun σ => AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x => by
        rw [← hx x]; exact σ.commutes _
      map_one' := by ext; rfl
      map_mul' := fun _ _ => by ext; rfl }
  exact Group.isSolvable_of_isSolvable_injective (f := r) fun a b h => by
    ext x
    exact DFunLike.congr_fun h x

theorem conj {K : Type} [Field K] [NumberField K] {N : ℕ}
    (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ) (h : SolubleArtinTransfer.ConjSoluble ρ) :
    Group.IsSolvable ((Subgroup.normalClosure
      {c | ∃ φ : AlgebraicClosure K →+* ℂ, ComplexEmbedding.IsConj φ c}).map ρ) := by
  set S : Set Gal(AlgebraicClosure K/K) :=
    {c | ∃ φ : AlgebraicClosure K →+* ℂ, ComplexEmbedding.IsConj φ c} with hS
  set T : Set ρ.range := {g : ρ.range | ∃ (c : Gal(AlgebraicClosure K/K))
    (ι : AlgebraicClosure K →+* ℂ), (∀ z, ι (c z) = star (ι z)) ∧ g.1 = ρ c} with hT
  have hi : ρ.rangeRestrict '' S = T := by
    ext g
    constructor
    · rintro ⟨c, ⟨φ, hφ⟩, rfl⟩
      exact ⟨c, φ, fun z => (congrArg (fun g : AlgebraicClosure K →+* ℂ => g z) hφ).symm, rfl⟩
    · rintro ⟨c, ι, hι, hg⟩
      exact ⟨c, ⟨ι, RingHom.ext fun z => (hι z).symm⟩, Subtype.ext hg.symm⟩
  have e : (Subgroup.normalClosure S).map ρ.rangeRestrict = Subgroup.normalClosure T := by
    rw [Subgroup.map_normalClosure _ _ ρ.rangeRestrict_surjective, hi]
  have e2 : (Subgroup.normalClosure S).map ρ = (Subgroup.normalClosure T).map ρ.range.subtype := by
    rw [← e, Subgroup.map_map]
    rfl
  rw [e2]
  have : Group.IsSolvable (Subgroup.normalClosure T) := h
  let m := Subgroup.equivMapOfInjective (Subgroup.normalClosure T) ρ.range.subtype
    ρ.range.subtype_injective
  exact Group.isSolvable_of_surjective (f := m.toMonoidHom) m.surjective

theorem modular {K : Type} [Field K] [NumberField K] {N : ℕ}
    {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ} (h : Automorphic ρ) : SolubleArtinTransfer.Modular ρ := by
  obtain ⟨f, hn, hs, -⟩ := h
  exact ⟨f, hn, fun v Φ hu => hs v Φ.P Φ.σ.1 Φ.prime Φ.lies.over.symm hu Φ.frob⟩

end SolubleTowers.TowerEquivalences

theorem SolubleTowers.solubleArtinTransfer_of_baseChange_towers_radical (h1 : SolubleTowers.BaseChange) (h2 : SolubleTowers.Towers) (h3 : SolubleTowers.Radical) :
    SolubleArtinTransfer.SolubleArtinFiniteHeight ∧ SolubleArtinTransfer.ArtinSolubleConjugationClosure ∧ SolubleArtinTransfer.TensorProductFiniteHeight ∧ SolubleArtinTransfer.CyclicBaseChangeAndInduction := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F K _ _ _ _ _ _ hf N ρ hc hi hs
    obtain ⟨hA, hL⟩ := (h2 F K (SolubleTowers.TowerEquivalences.tower hf)).2.2 N ρ hc hi hs
    exact ⟨SolubleTowers.TowerEquivalences.modular hA, hL⟩
  · intro K _ _ _ N ρ hc hi hs
    obtain ⟨hA, hL⟩ := h3 K N ρ hc hi (SolubleTowers.TowerEquivalences.conj ρ hs)
    exact ⟨SolubleTowers.TowerEquivalences.modular hA, hL⟩
  · intro F K _ _ _ _ _ _ hf f f'
    obtain ⟨S, hr, he, -⟩ := (h2 F K (SolubleTowers.TowerEquivalences.tower hf)).1 f f'
    exact ⟨S, hr, fun w a a' => he w a a'⟩
  · intro F K L K' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hc
    obtain ⟨h, -⟩ := h1 K K' (SolubleTowers.TowerEquivalences.adm (F := F) (L := L) hs)
    obtain ⟨a, b⟩ := h (SolubleTowers.TowerEquivalences.one hc.1 hc.2.2)
    exact ⟨b, a⟩

end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace SolubleTowers
open ArtinSatoTate
namespace SolubleImageInduction

theorem permAll : ArtinSatoTate.DedekindZetaEqInducedL := ArtinSatoTate.dedekindZetaEqInducedL_of_permDet ArtinSatoTate.permDet (ArtinSatoTate.permAr ArtinSatoTate.profiniteHilbertTheory_holds) ArtinSatoTate.eulerZ

theorem conj_le (F M Ω : Type) [Field F] [Field M] [Field Ω] [Algebra F M] [Algebra F Ω]
    [Algebra M Ω] [IsScalarTower F M Ω] [Normal F M] [Normal F Ω] :
    (Subgroup.normalClosure {c : Gal(Ω/F) | ∃ φ : Ω →+* ℂ, ComplexEmbedding.IsConj φ c}).map
        (AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) M) ≤
      Subgroup.normalClosure {c : Gal(M/F) | ∃ φ : M →+* ℂ, ComplexEmbedding.IsConj φ c} := by
  rw [Subgroup.map_normalClosure _ _ (AlgEquiv.restrictNormalHom_surjective Ω)]
  apply Subgroup.normalClosure_mono
  rintro _ ⟨c, ⟨φ, hcj⟩, rfl⟩
  refine ⟨φ.comp (algebraMap M Ω), RingHom.ext fun x => ?_⟩
  have e1 := RingHom.congr_fun hcj (algebraMap M Ω x)
  have e2 : algebraMap M Ω ((AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) M c) x) =
      c (algebraMap M Ω x) := AlgEquiv.restrictNormal_commutes c M x
  calc _ = (ComplexEmbedding.conjugate φ) (algebraMap M Ω x) := rfl
    _ = φ (c (algebraMap M Ω x)) := e1
    _ = φ (algebraMap M Ω ((AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) M c) x)) := by rw [e2]

theorem solv_map {G H : Type} [Group G] [Group H] (A B : Subgroup G) (hAB : B ≤ A) (f : G →* H)
    (hA : Group.IsSolvable A) : Group.IsSolvable (B.map f) := by
  have h1 : Group.IsSolvable (A.map f) :=
    Group.isSolvable_of_surjective (f := f.subgroupMap A) (f.subgroupMap_surjective A)
  exact Group.isSolvable_of_isSolvable_injective
    (f := Subgroup.inclusion (Subgroup.map_mono hAB)) (Subgroup.inclusion_injective _)

theorem rep_ne {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {N : ℕ}
    {ρ : Gal(L/F) →* GL (Fin N) ℂ} (hI : (rep ρ).IsIrreducible) (hne : ρ ≠ 1) :
    (rep ρ).invariants = ⊥ := by
  let I : Subrepresentation (rep ρ) := ⟨(rep ρ).invariants, fun g v hv h => by
    rw [hv g, hv h]⟩
  rcases hI.eq_bot_or_eq_top I with h | h
  · exact congrArg Subrepresentation.toSubmodule h
  · exfalso
    apply hne
    refine MonoidHom.ext fun g => Units.ext ?_
    have hall : ∀ y, rep ρ g y = y := fun y => by
      have hy : y ∈ I.toSubmodule := by
        rw [congrArg Subrepresentation.toSubmodule h]; trivial
      exact hy g
    apply (Matrix.toLinAlgEquiv' : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] _).injective
    refine LinearMap.ext fun y => ?_
    have e : (Matrix.toLinAlgEquiv' : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] _) (ρ g).val y = rep ρ g y := rfl
    rw [e, hall y]
    simp

theorem ne_one {F L V : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ Gal(L/F) V} {N : ℕ}
    {ρ : Gal(L/F) →* GL (Fin N) ℂ} (e : V ≃ₗ[ℂ] (Fin N → ℂ))
    (he : ∀ g y, e (τ g y) = rep ρ g (e y)) (hinv : τ.invariants = ⊥) (hI : τ.IsIrreducible) :
    ρ ≠ 1 := by
  rintro rfl
  have htop : ∀ y : V, y ∈ τ.invariants := fun y g => by
    apply e.injective
    rw [he]
    simp [rep]
  have hs : Subsingleton V := ⟨fun a b => by
    have ha := htop a; have hb := htop b
    rw [hinv] at ha hb
    rw [(Submodule.mem_bot ℂ).1 ha, (Submodule.mem_bot ℂ).1 hb]⟩
  have h0 : (⊥ : Subrepresentation τ) = ⊤ := by
    apply Subrepresentation.toSubmodule_injective
    exact Subsingleton.elim _ _
  exact bot_ne_top h0

theorem artin_mat (h : Radical) {F M : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field M]
    [NumberField M] [Algebra F M] [IsGalois F M]
    (hs : Group.IsSolvable (Subgroup.normalClosure {c : Gal(M/F) | ∃ φ : M →+* ℂ, ComplexEmbedding.IsConj φ c}))
    {N : ℕ} (ρ : Gal(M/F) →* GL (Fin N) ℂ) (hI : (rep ρ).IsIrreducible) (hne : ρ ≠ 1) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ IsArtinLFunction ρ Λ := by
  have hfin := ArtinSatoTate.InvariantComplement₂.finiteDimensional_of_numberField (F := F) (L := M)
  have hcont : Continuous ρ := ((ArtinSatoTate.openKer F M N ρ).1).2 ⟨⊤, inferInstance, fun σ hσ => by
    rw [IntermediateField.fixingSubgroup_top] at hσ
    rw [(Subgroup.mem_bot.1 hσ), map_one]⟩
  let i : M →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ : Algebra M (AlgebraicClosure F) := i.toRingHom.toAlgebra
  have : IsScalarTower F M (AlgebraicClosure F) :=
    .of_algebraMap_eq fun a => (i.commutes a).symm
  let r : Gal(AlgebraicClosure F/F) →* Gal(M/F) := AlgEquiv.restrictNormalHom M
  have hsu : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective _
  have hc' : Continuous (ρ.comp r) := hcont.comp (Up.cont_restrict F M (AlgebraicClosure F))
  have hirr' : (rep (ρ.comp r)).IsIrreducible :=
    Up.irred_of_surj r hsu (rep ρ) _ (fun g => rfl) hI
  have hne' : ρ.comp r ≠ 1 := fun h => hne (MonoidHom.ext fun k => by
    obtain ⟨g, rfl⟩ := hsu k
    exact DFunLike.congr_fun h g)
  have hsol : Group.IsSolvable ((Subgroup.normalClosure {c : Gal(AlgebraicClosure F/F) |
      ∃ φ : AlgebraicClosure F →+* ℂ, ComplexEmbedding.IsConj φ c}).map (ρ.comp r)) := by
    rw [← Subgroup.map_map]
    exact solv_map _ _ (conj_le F M (AlgebraicClosure F)) ρ hs
  obtain ⟨Λ, hd, hL⟩ := (h F (ρ := ρ.comp r) N hc' hirr' hsol).2 hne'
  refine ⟨Λ, hd, fun Φ s hs1 => ?_⟩
  let Φ' : ∀ v : Pl F, FrobAt (AlgebraicClosure F) v := fun v => (ArtinSatoTate.sanFrob F _ v).some
  have hp := hL Φ' s hs1
  have e : (fun v : Pl F => ((Φ v).euler ρ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
      fun v : Pl F => ((Φ' v).euler (ρ.comp r) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ := by
    funext v
    obtain ⟨Ψ, hΨ⟩ := ArtinSatoTate.infl ArtinSatoTate.profiniteHilbertTheory_holds F M (AlgebraicClosure F) N ρ v (Φ' v)
    rw [FrobAt.euler_eq, ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds F M _ (rep ρ) v (Φ v) Ψ, ← FrobAt.euler_eq]
    exact congrArg _ (hΨ _)
  rw [e]
  exact hp

theorem noInv_irr (h : Radical) {F M V : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field M]
    [NumberField M] [Algebra F M] [IsGalois F M]
    (hs : Group.IsSolvable (Subgroup.normalClosure {c : Gal(M/F) | ∃ φ : M →+* ℂ, ComplexEmbedding.IsConj φ c}))
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (τ : Representation ℂ Gal(M/F) V)
    (hinv : τ.invariants = ⊥) (hI : τ.IsIrreducible) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ IsArtinR τ Λ := by
  obtain ⟨N, ρ, e, he⟩ := ArtinSatoTate.InvariantComplement₂.exists_rep τ
  obtain ⟨Λ, hd, hΛ⟩ := artin_mat h hs ρ (ArtinSatoTate.InvariantComplement₂.irr_transport e he hI) (ne_one e he hinv hI)
  refine ⟨Λ, hd, fun Φ s hs1 => ?_⟩
  have e' : (fun v => ((Φ v).eulerR τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
      fun v => ((Φ v).euler ρ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ := by
    funext v
    rw [FrobAt.euler_eq, (ArtinSatoTate.form F M v (Φ v) V τ _).1 _ (rep ρ) e he]
  rw [e']
  exact hΛ Φ s hs1

theorem noInv_aux (h : Radical) {F M : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field M]
    [NumberField M] [Algebra F M] [IsGalois F M]
    (hs : Group.IsSolvable (Subgroup.normalClosure {c : Gal(M/F) | ∃ φ : M →+* ℂ, ComplexEmbedding.IsConj φ c}))
    (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (τ : Representation ℂ Gal(M/F) V), Module.finrank ℂ V = n →
    τ.invariants = ⊥ → ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ IsArtinR τ Λ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ τ hn hinv
  by_cases h0 : n = 0
  · exact ⟨fun _ => 1, differentiable_const _, ArtinSatoTate.InvariantComplement₂.artin_zero ArtinSatoTate.form τ (hn.trans h0)⟩
  by_cases hI : τ.IsIrreducible
  · exact noInv_irr h hs τ hinv hI
  have hfin := ArtinSatoTate.InvariantComplement₂.finiteDimensional_of_numberField (F := F) (L := M)
  have hnt : Nontrivial V := by
    apply Module.nontrivial_of_finrank_pos (R := ℂ)
    omega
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
  obtain ⟨Λ₁, d₁, h₁⟩ := ih _ (lt U hU1) U.toSubmodule U.toRepresentation rfl (ArtinSatoTate.InvariantComplement₂.inv_sub hinv U)
  obtain ⟨Λ₂, d₂, h₂⟩ := ih _ (lt U' hU'1) U'.toSubmodule U'.toRepresentation rfl (ArtinSatoTate.InvariantComplement₂.inv_sub hinv U')
  exact ⟨_, d₁.mul d₂, ArtinSatoTate.InvariantComplement₂.artin_split ArtinSatoTate.form U U' (ArtinSatoTate.InvariantComplement₂.compl_sub hc) h₁ h₂⟩
end SolubleImageInduction

theorem noInvR (h : Radical) : NoInvR := by
  intro F M _ _ _ _ _ _ _ hs V _ _ _ τ hinv
  exact SolubleImageInduction.noInv_aux h hs _ V τ rfl hinv

theorem artinInside (h : NoInvR) (i : ArtinLFunctionInduction) : ArtinInside := by
  intro F K M _ _ _ _ _ _ _ _ _ _ _ _ hs N ρ hI hne
  obtain ⟨W, _, _, _, σ, hσ, hL⟩ := i F K M _ (rep ρ)
  obtain ⟨Λ, hd, hΛ⟩ := h F M hs W σ (hσ (SolubleImageInduction.rep_ne hI hne))
  exact ⟨Λ, hd, hL Λ hΛ⟩

theorem dedekindInside (h : NoInvR) (i : ArtinLFunctionInduction) : DedekindInside := by
  intro F K M _ _ _ _ _ _ _ _ _ _ _ _ hs K' _ _ _ _ _
  have : IsGalois K M := IsGalois.tower_top_of_isGalois F K M
  have hfinM := ArtinSatoTate.InvariantComplement₂.finiteDimensional_of_numberField (F := K) (L := M)
  have hfinK := ArtinSatoTate.InvariantComplement₂.finiteDimensional_of_numberField (F := K) (L := K')
  have hX : Finite (K' →ₐ[K] M) := inferInstance
  let τ := perm Gal(M/K) (K' →ₐ[K] M)
  obtain ⟨hz, h1⟩ := SolubleImageInduction.permAll K K' M
  let I : Subrepresentation τ := ⟨τ.invariants, fun g v hv h => by
    rw [hv g, hv h]⟩
  obtain ⟨W, hc⟩ := exists_isCompl I
  have hinv : W.toRepresentation.invariants = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hyI : (y : (K' →ₐ[K] M) → ℂ) ∈ I.toSubmodule := fun g => congrArg Subtype.val (hy g)
    have hyW : (y : (K' →ₐ[K] M) → ℂ) ∈ W.toSubmodule := y.2
    have hd := (ArtinSatoTate.InvariantComplement₂.compl_sub hc).disjoint
    exact Subtype.ext ((Submodule.disjoint_def.1 hd) _ hyI hyW)
  obtain ⟨W', _, _, _, σ, hσ, hL⟩ := i F K M _ W.toRepresentation
  obtain ⟨Λ, hd, hΛ'⟩ := h F M hs W' σ (hσ hinv)
  have hΛ := hL Λ hΛ'
  refine ⟨Λ, hd, fun s hs1 => ?_⟩
  let Φ : ∀ v, FrobAt M v := fun v => (ArtinSatoTate.sanFrob K M v).some
  have hprod := (hΛ Φ s hs1).mul (ArtinSatoTate.eulerZ K s hs1)
  have e' : (fun v : Pl K => ((Φ v).eulerR τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) = fun v =>
      ((Φ v).eulerR W.toRepresentation ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
      (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
    funext v
    have hf := ArtinSatoTate.form K M v (Φ v) _ τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
    rw [hf.2.1 I W (ArtinSatoTate.InvariantComplement₂.compl_sub hc)]
    have hI1 := (ArtinSatoTate.form K M v (Φ v) _ I.toRepresentation ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))).2.2.1
      h1 (fun g => LinearMap.ext fun y => Subtype.ext (y.2 g))
    rw [hI1, mul_inv, mul_comm]
  have hzs := hz Φ s hs1
  rw [show (fun v => ((Φ v).eulerR (perm Gal(M/K) (K' →ₐ[K] M)) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
    = _ from e'] at hzs
  exact hzs.unique hprod
end SolubleTowers
end
end
