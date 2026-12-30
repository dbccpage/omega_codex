import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianCharacters.InducedTrivial
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CharacterInduction.RankOneForms
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.GaloisEmbedding
set_option autoImplicit false
open NumberField
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.CyclicStepCharacters
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat Qb)

theorem comm_transfer {F K M N : Type} [Field F] [Field K] [Algebra F K] [Field M] [Field N] [Algebra M N]
    (e : F ≃+* M) (e' : K ≃+* N) (hc : ∀ x, algebraMap M N (e x) = e' (algebraMap F K x))
    (hcomm : ∀ a b : K ≃ₐ[F] K, a * b = b * a) (a b : N ≃ₐ[M] N) : a * b = b * a := by
  let cj : (N ≃ₐ[M] N) → (K ≃ₐ[F] K) := fun σ =>
    AlgEquiv.ofRingEquiv (f := (e'.trans σ.toRingEquiv).trans e'.symm) fun x => by
      show e'.symm (σ (e' (algebraMap F K x))) = algebraMap F K x
      rw [← hc, AlgEquiv.commutes, hc, RingEquiv.symm_apply_apply]
  have h := hcomm (cj a) (cj b)
  refine AlgEquiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ := e'.surjective y
  have := congrArg (fun τ : K ≃ₐ[F] K => e' (τ x)) h
  simpa [cj] using this

theorem finrank_surj {A B : Type} [Field A] [Field B] [Algebra A B] (h : Function.Surjective (algebraMap A B)) :
    Module.finrank A B = 1 := by
  have := (AlgEquiv.ofBijective (Algebra.ofId A B) ⟨(algebraMap A B).injective, h⟩).toLinearEquiv.finrank_eq
  rw [Module.finrank_self] at this
  exact this.symm

theorem distinct (hB : Base) (hM : Main) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℕ} (α : Fin d → RamanujanSelberg.Form F) (u : RamanujanSelberg.Form K) (hun : u.n = 1) (hus : Sph u.φ)
    (hu1 : EqAtAlmostAllPlaces (cuspFormDatum u) 1) (hαn : ∀ j, (α j).n = 1) (hαs : ∀ j, Sph (α j).φ) (hres : ∀ j, EqAtAlmostAllPlaces (res K (cuspFormDatum (α j))) 1)
    (hind : EqAtAlmostAllPlaces (isobaricSumDatum ⟨d, α, fun _ => 0⟩) (ind F (cuspFormDatum u))) : ∀ i j, ArtinGalois.Pair.Near (α i) (α j) → i = j := by
  have hI := hB.ip
  have hO := hM.orth
  have hLr := hM.lrs
  have hk := hB.hk
  have hSS : IsSum (⟨d, α, fun _ => 0⟩ : RamanujanSelberg.RealIsobaricSum F) := ⟨fun _ => rfl, hαs⟩
  have Gu := ArtinGaloisProofs.AutomorphicInductionCharacters.form_g hI hO hLr u hus
  have key : ∀ j, (ArtinGaloisProofs.AutomorphicInductionCharacters.cnt α (α j) : ℂ) = 1 := fun j => by
    have Gα := ArtinGaloisProofs.AutomorphicInductionCharacters.form_g hI hO hLr (α j) (hαs j)
    rw [← ArtinGaloisProofs.AutomorphicInductionCharacters.ip_datS_datF_eq_cnt hI hO hLr hSS (α j) (hαs j)]
    have GS := ArtinGaloisProofs.AutomorphicInductionCharacters.sum_g hI hO hLr Gα hSS
    have HBind : ArtinGaloisProofs.AutomorphicInductionCharacters.HasPositiveBound (ind F (cuspFormDatum u)) :=
      ArtinGaloisProofs.AutomorphicInductionCharacters.hb_ind_of_bounded zero_le_one fun w m => ArtinGaloisProofs.AutomorphicInductionCharacters.char_le hk u hun w m
    rw [← ArtinGaloisProofs.AutomorphicInductionCharacters.ip_congr_ae_left hI GS HBind hind Gα, ((hI F K).2.2.2.2 (cuspFormDatum (α j)) (cuspFormDatum u) Gα.1 Gu.1).2.2.1]
    have HBres : ArtinGaloisProofs.AutomorphicInductionCharacters.HasPositiveBound (res K (cuspFormDatum (α j))) :=
      ⟨1 / 2, by norm_num, ArtinGaloisProofs.AutomorphicInductionCharacters.bd_of_le fun w m _ => ArtinGaloisProofs.AutomorphicInductionCharacters.char_le hk (α j) (hαn j) _ _⟩
    rw [ArtinGaloisProofs.AutomorphicInductionCharacters.ip_congr_ae_right hI Gu HBres (ArtinGaloisProofs.AutomorphicInductionCharacters.ae_trans hu1 (ArtinGaloisProofs.AutomorphicInductionCharacters.ae_symm (hres j))) Gu,
      ArtinGaloisProofs.AutomorphicInductionCharacters.ip_datF_datF_eq_ite_near hI hO u u hus hus, if_pos (ArtinGaloisProofs.AutomorphicInductionCharacters.near_refl u)]
  intro i j hij
  by_contra hne
  have h1 : ArtinGaloisProofs.AutomorphicInductionCharacters.cnt α (α j) = 1 := by exact_mod_cast key j
  have h2 := Finset.add_le_sum (f := fun k => if ArtinGalois.Pair.Near (α k) (α j) then 1 else 0) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i) (Finset.mem_univ j) hne
  simp only [if_pos hij, if_pos (ArtinGaloisProofs.AutomorphicInductionCharacters.near_refl (α j))] at h2
  unfold ArtinGaloisProofs.AutomorphicInductionCharacters.cnt at h1
  omega

theorem step (hM : Main) (hB : Base) (hO : Ops) (hAI : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) : ArtinGalois.AbelianExtensionCharacters.StepChars := by
  intro F K _ _ _ _ _ hAb
  obtain ⟨k, k', nk, nk', hle, e, e', hcomm, -, -⟩ := ArtinGalois.TopJ.nEmb_holds F K
  letI : Algebra k k' := ArtinGalois.Top.alg hle
  letI : Algebra k F := e.symm.toRingHom.toAlgebra
  letI : Algebra k' K := e'.symm.toRingHom.toAlgebra
  letI : Algebra k K := ((algebraMap k' K).comp (algebraMap k k')).toAlgebra
  haveI : IsScalarTower k k' K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcx : ∀ x : F, algebraMap k k' (e x) = e' (algebraMap F K x) := fun x => Subtype.ext (hcomm x).symm
  haveI : IsScalarTower k F K := IsScalarTower.of_algebraMap_eq fun x => by
    show e'.symm (algebraMap k k' x) = algebraMap F K (e.symm x)
    have := hcx (e.symm x)
    rw [RingEquiv.apply_symm_apply] at this
    rw [this, RingEquiv.symm_apply_apply]
  have hk1 : Module.finrank k F = 1 := finrank_surj e.symm.surjective
  have hk1' : Module.finrank k' K = 1 := finrank_surj e'.symm.surjective
  have hd : Module.finrank k k' = Module.finrank F K :=
    (Algebra.finrank_eq_of_equiv_equiv e e' (RingHom.ext hcx)).symm
  haveI : IsGalois k k' := IsGalois.of_equiv_equiv (F := F) (E := K) (f := e) (g := e') (RingHom.ext hcx)
  haveI : FiniteDimensional k k' := Module.finite_of_finrank_pos (by rw [hd]; exact Module.finrank_pos)
  have hc' : ∀ a b : k' ≃ₐ[k] k', a * b = b * a :=
    comm_transfer e e' hcx fun a b => hAb.toIsMulCommutative.is_comm.comm a b
  have hal : ∀ x : k, ((algebraMap k k' x : k') : Qb) = (x : Qb) := fun _ => rfl
  obtain ⟨χ, hχ⟩ := fld_chars hal hc'
  set d := Module.finrank F K with hdd
  have hχ' : ∀ σ, ∑ j : Fin d, (χ (Fin.cast hd.symm j) σ : ℂ) = if σ = 1 then (d : ℂ) else 0 := fun σ => by
    have := Equiv.sum_comp (finCongr hd.symm) (fun j => (χ j σ : ℂ))
    simp only [finCongr_apply] at this
    rw [this, hχ, hd]
  let ρ : Fin d → AbsGaloisRat → GL (Fin 1) ℂ := fun j => rho hal (χ (Fin.cast hd.symm j))
  have hρ : ∀ j, ArtinRep k (ρ j) := fun j => rho_artin hal _
  choose α' hα'n hα's hα'A using fun j => (hM.cft k).1 (ρ j) (hρ j)
  obtain ⟨u', hu'n, hu's, hu'A⟩ := (hM.cft k').1 triv (triv_artin k')
  choose α hα using fun j => hM.one k F hk1 (α' j) (hα's j)
  obtain ⟨u, hu⟩ := hM.one k' K hk1' u' hu's
  have htr : ∀ g ∈ DworkFamily.St.Gal k, (∑ j, (ρ j g).val.trace) = if g ∈ DworkFamily.St.Gal k' then (d : ℂ) else 0 := fun g hg => by
    simp only [ρ, rho_tr hal _ g hg]
    rw [hχ']
    by_cases h : g ∈ DworkFamily.St.Gal k'
    · rw [if_pos ((R_eq_one hal ⟨g, hg⟩).2 h), if_pos h]
    · rw [if_neg (fun e => h ((R_eq_one hal ⟨g, hg⟩).1 e)), if_neg h]
  have hreps : ∃ s : Finset AbsGaloisRat, (∀ t ∈ s, t ∈ DworkFamily.St.Gal k) ∧ (∀ g ∈ DworkFamily.St.Gal k, ∃! t, t ∈ s ∧ t⁻¹ * g ∈ DworkFamily.St.Gal k') ∧
      ∀ g ∈ DworkFamily.St.Gal k, (∑ t ∈ s, if t⁻¹ * g * t ∈ DworkFamily.St.Gal k' then (1 : ℂ) else 0) =
        if g ∈ DworkFamily.St.Gal k' then (d : ℂ) else 0 := by
    obtain ⟨s, s1, s2, s3⟩ := reps hal
    exact ⟨s, s1, s2, fun g hg => by rw [s3 g hg, hd]⟩
  have hpow : ∀ j, ∀ g ∈ k.fixingSubgroup, (ρ j g).val.trace ^ d = 1 := fun j g hg => by
    rw [← hd]; exact rho_pow hal _ g hg
  have hgal : ∀ j, ∀ g ∈ k'.fixingSubgroup, (ρ j g).val.trace = 1 := fun j g hg => trace_rho_eq_one_of_mem_fixingSubgroup hal _ g hg
  have hD : ArtinGalois.AbelianUnramifiedComparison.Deg := ArtinGalois.AbelianUnramifiedComparison.nDeg_holds hM.llc
  have h21 : SmallIsoOfTraceEq := ArtinGalois.E.smallIsoOfTraceEq_holds
  obtain ⟨a₀, ε₀, r₀, hL₀⟩ := hM.llc.2.2.1
  obtain ⟨hu1, hαd⟩ := data hL₀ hM hO hle rfl α' α ρ hρ hα'A hα hpow hgal u' u hu'A hu
  obtain ⟨-, θ, -, -, -, hd1, hd2⟩ :=
    core hL₀ hM hB hO hAI hR hD h21 hle rfl hk1 hk1' hd α' α ρ hρ hα'A hα htr hreps u' u hu'A hu
  have hind : EqAtAlmostAllPlaces (isobaricSumDatum ⟨d, α, fun _ => 0⟩) (ind F (cuspFormDatum u)) :=
    (((hO.2.1 a₀ ε₀ r₀ hL₀ F F).2.2.2.2.2 θ θ _ _ hd2 hd1).1 (Filter.Eventually.of_forall fun _ => rfl)).2
  have hIu := (hB.dict k' K).2.2.2 u' (single u) hu.1
  have hus : Sph u.φ := hIu.2 ⟨0, Nat.zero_lt_one⟩
  have hun : u.n = 1 := by
    have := hu.1.2.2.1
    change (∑ _i : Fin 1, u.n) = u'.n at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at this
    rw [this, hu'n]
  have hαs : ∀ j, Sph (α j).φ := fun j => ((hB.dict k F).2.2.2 (α' j) (single (α j)) (hα j).1).2 ⟨0, Nat.zero_lt_one⟩
  have hαn : ∀ j, (α j).n = 1 := fun j => by
    have := (hα j).1.2.2.1
    change (∑ _i : Fin 1, (α j).n) = (α' j).n at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at this
    rw [this, hα'n]
  have hSS : IsSum (⟨d, α, fun _ => 0⟩ : RamanujanSelberg.RealIsobaricSum F) := ⟨fun _ => rfl, hαs⟩
  refine ⟨u, α, hun, hus, hu1, fun j => ⟨⟨hαn j, hαs j, d, Module.finrank_pos, (hαd j).1⟩, (hαd j).2⟩,
    distinct hB hM α u hun hus hu1 hαn hαs (fun j => (hαd j).2) hind, ((hB.dict F K).1 u _ hus hSS).2 hind,
    fun a ε r hL => ?_⟩
  obtain ⟨ψ, θ, h1, h2, h3, -, -⟩ :=
    core hL hM hB hO hAI hR hD h21 hle rfl hk1 hk1' hd α' α ρ hρ hα'A hα htr hreps u' u hu'A hu
  exact ⟨ψ, θ, h1, h2, h3⟩

end ArtinGaloisProofs.CyclicStepCharacters
