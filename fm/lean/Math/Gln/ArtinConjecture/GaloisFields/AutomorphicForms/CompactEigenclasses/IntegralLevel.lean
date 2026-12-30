import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CompactEigenclasses.EigensystemAssemblyLemmas
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.LevelConjugation
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.core2b
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel ArtinGaloisProofs.core2
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem integral (h1 : ModelExistsIntegralLevel) (h2a : C2a) (h2b : C2b) (h3 : C3z) (h4 : C4z) (hP : CuspidalCohomologyHypothesesFlath) {B : Base} (D : Datum B)
    (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (hσ : ArtinGalois.RCt.IsWt wt σ)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K))
    (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N) (hS : S.Finite) (hLev : Lev D U Uw S)
    (hK : ∀ w, Uw w ≤ RamanujanSelberg.KO w D.N) (hSph : Sph f.φ) (hSat : ∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w))
    (hocc : ∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) :
    (∀ i < D.β, GeneralisedHeckeEigenspace₂ D U σ S A i = ⊥) ∧
      ∀ σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, (∀ w, Loc w (hn ▸ f.φ) (σw w)) →
        ∃ e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] (⨂[ℂ] w : hS.toFinset, Fix (σw w) (Uw w)), ArtinGalois.CuspidalOccurrence.IsHeckeCompatibleFactorisation D σ U Uw S hS A σw e := by
  obtain ⟨M, hex, hE⟩ := h1 hP D wt σ hσ U Uw S f A hn hLev hK hSph hSat hocc
  obtain ⟨hlow, hstab, hiso⟩ := h3 hP D U Uw S A M f hn hS hex hLev hSph hSat
  have low : ∀ i < D.β, GeneralisedHeckeEigenspace₂ D U σ S A i = ⊥ := fun i hi => by
    obtain ⟨E, Einj, -, Eiff, -, -⟩ := hE i
    have hX := van h2a h2b h4 hP D M hex i (hlow i hi)
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have h := (Eiff x).1 hx
    rw [hX, Submodule.mem_bot] at h
    exact Einj (h.trans E.map_zero.symm)
  refine ⟨low, fun σw hloc => ?_⟩
  obtain ⟨E, Einj, Esm, Eiff, Esurj, Ehk⟩ := hE D.β
  obtain ⟨infl, iinj, imap, isurj, ihk⟩ := h4 hP D Uw S A M hex D.β
  obtain ⟨cl, hr, hcl, hhr, hlin, hinj3, hmap3, hhk3⟩ := h2a hP D Uw S A M D.β
  have hsurj3 := h2b hP D Uw S A M D.β cl hr hcl hhr
  obtain ⟨e3, he3⟩ := hiso σw hloc
  have isurj' : ∀ y ∈ X2 M D.β, ∃ x ∈ X1 M D.β, infl x = y := isurj (by
    rcases Nat.eq_zero_or_pos D.β with h | h
    · exact Or.inl h
    · exact Or.inr (van h2a h2b h4 hP D M hex _ (hlow _ (Nat.sub_lt h one_pos))))
  have h0 : cl (hr 0) = 0 := by
    have h := hlin 0 (zero_mem _) 0 (zero_mem _) 1
    rw [smul_zero, add_zero, map_one, one_smul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have ex : ∀ x : GeneralisedHeckeEigenspace₂ D U σ S A D.β, ∃ y : X3 M D.β, cl (hr y) = infl (E x) := fun x => by
    obtain ⟨y, hy, h⟩ := hsurj3 _ (imap _ ((Eiff x).1 x.2))
    exact ⟨⟨y, hy⟩, h⟩
  let Φ0 : GeneralisedHeckeEigenspace₂ D U σ S A D.β → X3 M D.β := fun x => Classical.choose (ex x)
  have hΦ : ∀ x, cl (hr (Φ0 x)) = infl (E x) := fun x => Classical.choose_spec (ex x)
  have uniq : ∀ y y' : X3 M D.β, cl (hr y) = cl (hr y') → y = y' := fun y y' h =>
    Subtype.ext (hinj3 y.2 y'.2 h)
  let Φ : GeneralisedHeckeEigenspace₂ D U σ S A D.β →ₗ[ℂ] X3 M D.β :=
    { toFun := Φ0
      map_add' := fun x x' => uniq _ _ (by
        have h := hlin _ (Φ0 x).2 _ (Φ0 x').2 1
        rw [one_smul, map_one, one_smul] at h
        rw [hΦ]
        simp only [Submodule.coe_add]
        rw [h, hΦ, hΦ, map_add, map_add])
      map_smul' := fun c x => uniq _ _ (by
        have h := hlin _ (Φ0 x).2 0 (zero_mem _) c
        rw [add_zero, h0, add_zero] at h
        rw [hΦ, RingHom.id_apply]
        simp only [Submodule.coe_smul]
        rw [h, hΦ, Esm, map_smul]) }
  have inj : Function.Injective Φ := fun x x' h => by
    have h' : infl (E x) = infl (E x') := by rw [← hΦ, ← hΦ]; exact congrArg (fun y : X3 M D.β => cl (hr y)) h
    exact Subtype.ext (Einj (iinj ((Eiff x).1 x.2) ((Eiff x').1 x'.2) h'))
  have surj : Function.Surjective Φ := fun y => by
    obtain ⟨z, hz, hzy⟩ := isurj' _ (hmap3 y y.2)
    obtain ⟨x0, rfl⟩ := Esurj z hz
    refine ⟨⟨x0, (Eiff x0).2 hz⟩, uniq _ _ ?_⟩
    show cl (hr (Φ0 _)) = _
    rw [hΦ, hzy]
  let e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] (⨂[ℂ] w : hS.toFinset, Fix (σw w) (Uw w)) :=
    (LinearEquiv.ofBijective Φ ⟨inj, surj⟩).trans e3
  refine ⟨e, fun w t tw φ Tw hone hcomp hHk hTw y => ?_⟩
  have hwS : w.1 ∈ S := (Set.Finite.mem_toFinset hS).1 w.2
  obtain ⟨ψ, hψ, hEψ⟩ := Ehk w.1 hwS t tw φ hone hcomp hHk
  obtain ⟨ψ', hψ', hiψ⟩ := ihk w.1 hwS tw ψ hψ
  have hEx : E (e.symm y) ∈ X1 M D.β := (Eiff _).1 (e.symm y).2
  have hmem : CohomologyEndomorphism₂ D U σ φ D.β (e.symm y) ∈ GeneralisedHeckeEigenspace₂ D U σ S A D.β := by
    rw [Eiff, hEψ]; exact map_mem_generalisedEigenspace _ _ hEx
  have hy1 : M.u.M.π.asAlgebraHom (hkG M w.1 tw) (Φ0 (e.symm y)) ∈ X3 M D.β :=
    hstab w.1 hwS tw _ (Φ0 (e.symm y)).2
  obtain ⟨y1, hy1v⟩ : ∃ y1 : X3 M D.β, (y1 : M.u.M.Y) = M.u.M.π.asAlgebraHom (hkG M w.1 tw) (Φ0 (e.symm y)) :=
    ⟨⟨_, hy1⟩, rfl⟩
  have a1 : cl (hr (M.u.M.π.asAlgebraHom (hkG M w.1 tw) (Φ0 (e.symm y)))) =
      opG M ψ' D.β (cl (hr (Φ0 (e.symm y)))) := hhk3 w.1 hwS tw ψ' hψ' _ (Φ0 (e.symm y)).2
  have a2 : cl (hr (Φ0 (e.symm y))) = infl (E (e.symm y)) := hΦ _
  have a3 : E (CohomologyEndomorphism₂ D U σ φ D.β (e.symm y)) = opW M ψ D.β (E (e.symm y)) := hEψ _
  have a4 : infl (opW M ψ D.β (E (e.symm y))) = opG M ψ' D.β (infl (E (e.symm y))) := hiψ _ hEx
  have a5 : cl (hr (Φ0 ⟨_, hmem⟩)) = infl (E (CohomologyEndomorphism₂ D U σ φ D.β (e.symm y))) := hΦ _
  have hΦ1 : Φ0 ⟨_, hmem⟩ = y1 := uniq _ _
    (a5.trans ((congrArg infl a3).trans (a4.trans ((congrArg (opG M ψ' D.β) a2.symm).trans
      (a1.symm.trans (congrArg (fun z => cl (hr z)) hy1v.symm))))))
  have key : e ⟨_, hmem⟩ = PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw) y := by
    have he : ∀ z, e z = e3 (Φ z) := fun z => by
      simp only [e, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply] <;> rfl
    have k2 : e3 (Φ0 (e.symm y)) = y := (he _).symm.trans (e.apply_symm_apply y)
    have he3' := he3 w tw Tw hTw (Φ0 (e.symm y)) y1 hy1v
    refine (he _).trans ((congrArg e3 hΦ1).trans (he3'.trans ?_))
    exact congrArg _ k2
  have h2 : e.symm (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw) y) = ⟨_, hmem⟩ := by
    rw [← key]; exact e.symm_apply_apply _
  exact (congrArg Subtype.val h2).symm

end ArtinGaloisProofs.core2b
