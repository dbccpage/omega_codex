import Gln.Functoriality.Statements.Statements.Cuspidality.PrimeBaseChange
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.ArtinKernels
import Gln.Functoriality.Statements.NumberFields.Places.Fibres
section
open NumberField IntermediateField
noncomputable section
namespace TransferCuspidality
namespace SolubleAdmissibleTowers

theorem exists_soluble_galois_closure_aux (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (hG : IsGalois F K) (hs : Group.IsSolvable Gal(K/F))
    (L : Type) [Field L] [NumberField L] [Algebra K L] (hL : IsGalois K L) (hsL : Group.IsSolvable Gal(L/K)) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra F M) (_ : Algebra K M) (_ : Algebra L M) (_ : IsScalarTower F K M)
      (_ : IsScalarTower K L M), IsGalois F M ∧ Group.IsSolvable Gal(M/F) := by
  let _ : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have t0 : IsScalarTower F K L := .of_algebraMap_eq fun _ => rfl
  let Ω := AlgebraicClosure L
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F L Ω
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K L Ω
  have : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  have : Normal F Ω := IsAlgClosure.normal F Ω
  have : Normal K Ω := IsAlgClosure.normal K Ω
  obtain ⟨T, _, _, hT, hm⟩ := AdmissibleField.SolubleGaloisTower.tower_sol (F := F) (K := K) (L := K) (M := L) (Ω := Ω) hs hsL
  have : NumberField T := by
    have : Module.Finite ℚ T := Module.Finite.trans F T
    exact ⟨⟩
  let f : L →+* T := (algebraMap L Ω).codRestrict T.toSubfield fun y => hm y
  let _ : Algebra L T := f.toAlgebra
  let _ : Algebra K T := (f.comp (algebraMap K L)).toAlgebra
  have t1 : IsScalarTower K L T := .of_algebraMap_eq fun _ => rfl
  have t2 : IsScalarTower F K T := .of_algebraMap_eq fun x => by
    apply Subtype.ext
    show algebraMap F Ω x = algebraMap L Ω (algebraMap K L (algebraMap F K x))
    exact IsScalarTower.algebraMap_apply F L Ω x
  exact ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, t2, t1, inferInstance, hT⟩

theorem admissible_of_galois_prime_degree (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (hG : IsGalois F K) (hp : (Module.finrank F K).Prime) (hA : SolubleTowers.Admissible F) : SolubleTowers.Admissible K := by
  refine AdmissibleField.SolubleGaloisTower.adm_step F K ⟨K, inferInstance, inferInstance, inferInstance, hG, ?_, ⟨AlgHom.id F K⟩⟩ hA
  have : Fact (Nat.card Gal(K/F)).Prime := ⟨by rwa [IsGalois.card_aut_eq_finrank]⟩
  have : IsCyclic Gal(K/F) := isCyclic_of_prime_card rfl
  let _ : CommGroup Gal(K/F) := IsCyclic.commGroup
  exact inferInstance

section cm
variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem trSub [IsTotallyReal L] : IsTotallyReal F := by
  refine ⟨fun v => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨ψ, hψ⟩ := AdmissibleField.SolubleGaloisTower.ext_emb (M := L) v.embedding
  have h := IsTotallyReal.isReal (InfinitePlace.mk ψ)
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff] at h
  ext x
  have e := RingHom.congr_fun h (algebraMap F L x)
  rw [ComplexEmbedding.conjugate_coe_eq, hψ] at e
  rw [ComplexEmbedding.conjugate_coe_eq]
  exact e

variable [IsCMField L]

theorem conjMem (x : F) : ∃ y : F, algebraMap F L y = IsCMField.complexConj L (algebraMap F L x) := by
  let Ω := AlgebraicClosure L
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F L Ω
  have : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  have : Normal F Ω := IsAlgClosure.normal F Ω
  have : IsGalois F Ω := ⟨⟩
  obtain ⟨τ, -⟩ := AdmissibleField.SolubleGaloisTower.ext_emb (E := ℚ) (M := L) (algebraMap ℚ ℂ)
  obtain ⟨j, hj⟩ := AdmissibleField.SolubleGaloisTower.ext_emb (M := Ω) τ
  set a := algebraMap F L x with ha
  set y := algebraMap L Ω (IsCMField.complexConj L a) with hy
  have hb : y ∈ (⊥ : IntermediateField F Ω) := by
    rw [InfiniteGalois.mem_bot_iff_fixed]
    intro σ
    apply j.injective
    have h1 := IsCMField.complexEmbedding_complexConj (K := L) ((j.comp σ.toRingEquiv.toRingHom).comp (algebraMap L Ω)) a
    have h2 := IsCMField.complexEmbedding_complexConj (K := L) (j.comp (algebraMap L Ω)) a
    have h3 : σ (algebraMap L Ω a) = algebraMap L Ω a := by
      rw [ha, ← IsScalarTower.algebraMap_apply F L Ω]
      exact σ.commutes x
    simp only [RingHom.comp_apply] at h1 h2
    have h4 : σ.toRingEquiv.toRingHom (algebraMap L Ω a) = algebraMap L Ω a := h3
    rw [h4, ← h2] at h1
    exact h1
  obtain ⟨z, hz⟩ := IntermediateField.mem_bot.1 hb
  refine ⟨z, (algebraMap L Ω).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply F L Ω]
  exact hz

def kap : F →ₐ[ℚ] F :=
  RingHom.toRatAlgHom
    { toFun := fun x => (conjMem F L x).choose
      map_one' := by
        apply (algebraMap F L).injective
        rw [(conjMem F L 1).choose_spec]
        simp
      map_mul' := fun x y => by
        apply (algebraMap F L).injective
        rw [(conjMem F L _).choose_spec, map_mul (algebraMap F L) x y, map_mul, map_mul (algebraMap F L), (conjMem F L x).choose_spec, (conjMem F L y).choose_spec]
      map_zero' := by
        apply (algebraMap F L).injective
        rw [(conjMem F L 0).choose_spec]
        simp
      map_add' := fun x y => by
        apply (algebraMap F L).injective
        rw [(conjMem F L _).choose_spec, map_add (algebraMap F L) x y, map_add, map_add (algebraMap F L), (conjMem F L x).choose_spec, (conjMem F L y).choose_spec] }

theorem kap_spec (x : F) : algebraMap F L (kap F L x) = IsCMField.complexConj L (algebraMap F L x) :=
  (conjMem F L x).choose_spec

theorem admissible_of_isCMField (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsCMField L] :
    SolubleTowers.Admissible F := by
  let κ : Gal(F/ℚ) := (Algebra.IsAlgebraic.algEquivEquivAlgHom ℚ F).symm (kap F L)
  have hκ : ∀ x, κ x = kap F L x := fun x =>
    DFunLike.congr_fun ((Algebra.IsAlgebraic.algEquivEquivAlgHom ℚ F).apply_symm_apply (kap F L)) x
  let H : Subgroup Gal(F/ℚ) := Subgroup.zpowers κ
  let E : IntermediateField ℚ F := fixedField H
  have hfix : ∀ x : E, κ (x : F) = x := fun x => x.2 ⟨κ, Subgroup.mem_zpowers κ⟩
  have hr : IsTotallyReal E := by
    refine ⟨fun v => ?_⟩
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    obtain ⟨φ, hφ⟩ := AdmissibleField.SolubleGaloisTower.ext_emb (M := F) v.embedding
    obtain ⟨ψ, hψ⟩ := AdmissibleField.SolubleGaloisTower.ext_emb (M := L) φ
    ext x
    have h1 := IsCMField.complexEmbedding_complexConj (K := L) ψ (algebraMap F L (x : F))
    rw [← kap_spec, ← hκ, hfix, hψ] at h1
    have h2 : φ (x : F) = v.embedding x := hφ x
    rw [h2] at h1
    rw [ComplexEmbedding.conjugate_coe_eq]
    exact h1.symm
  have hG : IsGalois E F := IsGalois.of_fixed_field F H
  have hc : IsCyclic Gal(F/E) :=
    isCyclic_of_surjective (IntermediateField.subgroupEquivAlgEquiv H) (MulEquiv.surjective _)
  let _ : CommGroup Gal(F/E) := IsCyclic.commGroup
  have hs : Group.IsSolvable Gal(F/E) := inferInstance
  exact SolubleTowers.TowerEquivalences.adm (F := E) (K := F) (L := F) hs

end cm

end SolubleAdmissibleTowers
end TransferCuspidality
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TransferCuspidality
namespace TransferTransitivity
open TransferCuspidality.PlacesOfExtension

theorem roots_bind (f g : ℕ) (hf : 0 < f) (hg : 0 < g) (z : ℂ) :
    (nthRoots g z).bind (nthRoots f) = nthRoots (f * g) z := by
  have hm : (X ^ g - C z : ℂ[X]).Monic := monic_X_pow_sub_C z hg.ne'
  have h1 : (X ^ g - C z : ℂ[X]) = ((nthRoots g z).map fun y => X - C y).prod :=
    (IsAlgClosed.splits _).eq_prod_roots_of_monic hm
  have h2 : (X ^ (f * g) - C z : ℂ[X]) = ((nthRoots g z).map fun y => X ^ f - C y).prod := by
    have h3 := congrArg (fun p : ℂ[X] => p.comp (X ^ f)) h1
    simp only [multiset_prod_comp, Multiset.map_map] at h3
    simpa [Function.comp_def, pow_mul] using h3
  have hn : (0 : ℂ[X]) ∉ (nthRoots g z).map fun y => X ^ f - C y := by
    intro h
    obtain ⟨y, -, hy⟩ := Multiset.mem_map.1 h
    exact (monic_X_pow_sub_C y hf.ne').ne_zero hy
  show _ = (X ^ (f * g) - C z : ℂ[X]).roots
  rw [h2, roots_multiset_prod _ hn, Multiset.bind_map]
  rfl

theorem sum_bind {ι : Type} (s : Finset ι) (m : ι → Multiset ℂ) (g : ℂ → Multiset ℂ) :
    (∑ i ∈ s, m i).bind g = ∑ i ∈ s, (m i).bind g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.add_bind, ih]

section
variable {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]

theorem under2 (w : Pl L) : (w.under (𝓞 K)).under (𝓞 F) = w.under (𝓞 F) := by
  apply HeightOneSpectrum.ext
  exact Ideal.under_under _

theorem deg2 (w : Pl L) : w.asIdeal.inertiaDeg (𝓞 F) =
    (w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 K) := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := liesOver_under w
  exact Ideal.inertiaDeg_tower (R := 𝓞 F) (S := 𝓞 K) _ _

theorem bcT (a : Fam F) : bc L (bc K a) = bc L a := by
  funext w
  simp only [bc, Multiset.map_map, under2]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply]
  rw [deg2 (F := F) (K := K) w, pow_mul]

theorem aiT (b : Fam L) : automorphicInductionSatake F (automorphicInductionSatake K b) = automorphicInductionSatake F b := by
  funext v
  rw [aiE (K := K), aiE (K := L)]
  have h : ∀ u ∈ fib K v, ((automorphicInductionSatake K b u).bind (nthRoots (u.asIdeal.inertiaDeg (𝓞 F)))) =
      ∑ w ∈ (fib L v).filter (fun w => w.under (𝓞 K) = u), (b w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 F))) := by
    intro u hu
    have hv := mem_fib.1 hu
    have e : fib L u = (fib L v).filter (fun w => w.under (𝓞 K) = u) := by
      ext w
      simp only [Finset.mem_filter, mem_fib]
      constructor
      · intro hw
        exact ⟨by rw [← under2 (K := K), hw, hv], hw⟩
      · exact fun hw => hw.2
    rw [aiE (K := L), sum_bind, ← e]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw' := mem_fib.1 hw
    rw [Multiset.bind_assoc, deg2 (F := F) (K := K) w, hw']
    congr 1
    funext z
    exact roots_bind _ _ (degPos (F := F) u) (degPos (F := K) w) z
  rw [Finset.sum_congr rfl h]
  exact Finset.sum_fiberwise_of_maps_to (fun w hw => mem_fib.2 (by rw [under2, mem_fib.1 hw])) _
end
end TransferTransitivity
end TransferCuspidality
end
end
section
open NumberField
noncomputable section
namespace TransferCuspidality

theorem soluble_tower_closure : SolubleTowerClosure := fun F K _ _ _ _ _ hG hs L _ _ _ hL hsL => SolubleAdmissibleTowers.exists_soluble_galois_closure_aux F K hG hs L hL hsL

theorem admissibleOfPrimeCyclic_holds : AdmissibleOfPrimeCyclic := fun F K _ _ _ _ _ hG hp hA => SolubleAdmissibleTowers.admissible_of_galois_prime_degree F K hG hp hA

theorem suba : SubfieldAdmissible := fun F L _ _ _ _ _ h => by
  rcases h with h | h
  · have := SolubleAdmissibleTowers.trSub F L
    exact AdmissibleField.SolubleGaloisTower.adm_tr F
  · exact SolubleAdmissibleTowers.admissible_of_isCMField F L

theorem baseChangeInductionTransitive_holds : BaseChangeInductionTransitive := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨TransferTransitivity.bcT, TransferTransitivity.aiT⟩

end TransferCuspidality
end
end
