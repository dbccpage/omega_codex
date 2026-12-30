import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.OrdinaryEigenvalue
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LevelComparison
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.Ordinary.LocalValue
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.PatchedFamilies.Ord
open Filter CategoryTheory ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {W0 : BasicWeightData D} {n cc i : ℕ} {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql J.p}
  {φ : RamanujanSelberg.G D.K D.N → ℂ} {w : RamanujanSelberg.Pl D.K} {ϖ : w.adicCompletion D.K}

open ArtinGalois.CohomologicalHeckeSystems ArtinGaloisProofs.ProductLevelLocalAction Classical in
variable (W0) in
theorem value (hD : D.SatisfiesStandingConditions) (fin : IsOfFinOrder χ.μ) (hφ : ArtinGalois.Fam.IsForm n χ φ) (hw : D.LiesAbovePlaceSet₂ D.P w) (hp) (hϖ : IsUnif ϖ) :
    ∃ a, Roots φ w a ∧ ∀ f : AbstractLevelHeckeAlgebra D c n →+* Ql J.p, EvF n χ φ f → ∀ᶠ cc in atTop, ∀ U, IsUpOperator D _ (twistedLevelRepAtPoint₂ W0 f cc) w ϖ (zF W0 w ϖ) U →
    ∀ x ∈ unitPart (cohomologyEndomorphism D.β (cochainMapOfHom D U)), (∀ (u : PlaceOutsideLevel D n) (j : Fin D.N), ∃ ψ, ArtinGalois.Fam.IsTop D _ (twistedLevelRepAtPoint₂ W0 f cc) u.1 (j.1 + 1) ψ ∧
      x ∈ (cohomologyEndomorphism D.β (cochainMapOfHom D ψ)).maxGenEigenspace (f (ArtinGalois.Fam.T D c n u (j.1 + 1)))) →
    ∀ i ψ, 0 < i → i < D.N → IsPartialUpOperator D _ (twistedLevelRepAtPoint₂ W0 f cc) w i ϖ
      (scAct D (DescendedBasicLattice c W0) (Ql J.p) (lowestWeightEigenvalueAt (basic D) ⟨w, hp⟩ i ϖ)⁻¹ (Classical.epsilon (IsPartialUniformiserDiagonal ⟨w, hp⟩ i ϖ))) ψ →
    cohomologyEndomorphism D.β (cochainMapOfHom D ψ) x =
      ((lowestWeightEigenvalueAt (basic D) ⟨w, hp⟩ i ϖ)⁻¹ * Ideal.absNorm w.asIdeal ^ (i * (D.N - i) / 2) * J.iC.symm (a.esymm i)) • x := by
  have sph : ArtinGalois.Aut.Sph φ := by_contra fun k => by
    obtain ⟨ψ, m, ne, -⟩ := hφ.2.2.2.2.1
    simp [ArtinGalois.Aut.SatakeSpan, k, ne] at m
  have hm := muZero_holds J D χ fin
  obtain ⟨m, σ, hσ⟩ := ArtinGaloisProofs.ProductLevelGenEigenspace.exists_sig W0
  have ϖ0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hϖ
  let Φ : RamanujanSelberg.Form D.K := ⟨D.N, (lastIndex₂ D).pos, φ, hφ.1⟩
  choose σw hσw using fun v => ArtinGaloisProofs.LocalComponentExistence₂.loc_ex' Φ (N := D.N) rfl sph v
  obtain ⟨S, hS, bad, hA⟩ : ∃ S : Set (RamanujanSelberg.Pl D.K), S.Finite ∧ ArtinGaloisProofs.ProductLevelLocalAction.Bad D n ⊆ S ∧ ∀ v ∉ S, ∃ a, RamanujanSelberg.Sat v φ a :=
    ⟨_, bad_fin.union (eventually_cofinite.1 sph), Set.subset_union_left, fun v h => of_not_not fun k => h (.inr k)⟩
  choose! A hA using hA
  obtain ⟨a, roots, lv⟩ := local_value (c := c) hD fin hm hφ hw hp hϖ (hσw w)
  refine ⟨a, roots, fun f hf => ?_⟩
  have hyp : CmpHypS n χ f := ⟨hD.2, hD.1, fin, hm, hφ.2.1, hf.1⟩
  filter_upwards [IsCmp.eventually W0 hyp hf hw hp ϖ0 hσ, lv f hf,
    eventually_atTop.2 (ArtinGaloisProofs.ProductLevelLocalAction.lev hyp.2.2.1 hf hyp.1), eventually_ge_atTop 1] with cc ⟨U, Uw, ok, eH, cmp⟩ lv lev c1
  obtain ⟨hL, -⟩ := lev.2 U Uw ok.1 ok.2.1 S hS bad
  obtain ⟨e, (he : IntertwinesLocalHecke (hS := hS) e)⟩ := ((SphericalTraceIntegrality.Partner.p2 D).2 (basic D) σ hσ U Uw S Φ A rfl hS hL sph hA).2.2 σw hσw
    ((show lamOf χ = basic D by simp [lamOf, hyp.2.2.2.1]) ▸ hφ.2.2.1 : ArtinGalois.Fam.HasWt (basic D) φ)
  have := ArtinGaloisProofs.FlathLocalFixedLines.fd_fix (σw w) (Uw w) (hL.2.2.2.1 w).1
  intro ψU hU x unit eig i ψ i0 lt hψ
  have mem : eH x ∈ ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ S A D.β := ArtinGaloisProofs.ProductLevelGenEigenspace.mem_GE fun v hv j π hπ t ht E hE => by
    let u : PlaceOutsideLevel D n := ⟨v, fun h => hv (bad h)⟩
    obtain ⟨ψ, top, m⟩ := eig u j
    refine ((Module.End.mem_maxGenEigenspace _ _ _).1 m).imp fun k hk => ?_
    refine (ArtinGaloisProofs.ProductLevelGenEigenspace.semi_pow J.iC.toRingHom eH cmp.smul _ _ (cmp.top u j π t ψ hπ ht top E hE) (f (ArtinGalois.Fam.T D c n u (j.1 + 1))) _ ?_ k x).trans
      (by rw [one_smul, hk, eH.map_zero])
    obtain ⟨a, ha⟩ := ArtinGaloisProofs.f6_kt3.exists_satake_of_isForm hφ u
    rw [hf.2 u _ a j.1.succ_pos j.2 ha]
    obtain ⟨_, h1, h2, h3⟩ := ha
    rw [← ArtinGaloisProofs.IsobaricFromComparison.satake_eq_of_mem_span Φ sph h1 h2 h3 (hA v hv)]
    exact (J.iC.apply_symm_apply _).symm
  choose T hT using ArtinGaloisProofs.LocalIrreducibility.exists_isLocalHeckeOperator (σw w) (Uw w) (hL.2.2.2.1 w).1 (hL.2.2.2.1 w).2
  choose E hE using ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U Uw S hL
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Module.End ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix (σw w) (Uw w)) →ₐ[ℂ] Module.End ℂ (ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ S A D.β),
      ∀ g u, IsLocAt D w (Units.val g) u → ∀ y : ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ S A D.β, CohomologyEndomorphism₂ D U σ (E u) D.β y = ρ (T g) y := by
    let w' : hS.toFinset := ⟨w, hS.mem_toFinset.2 (bad (ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun _ h => Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub h)) hw))⟩
    refine ⟨phi e w', fun g u h => ?_⟩
    obtain rfl := Units.ext h.1
    exact cohomologyEnd_eq_localOperator e he w' (fun v ne => congrArg Units.val (h.2 v ne)) (hE u) (hT _)
  have loc (g) : IsLocAt D w (Units.val g) (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) :=
    ⟨by rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self], fun _ h => by rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h]⟩
  choose t ht using fun i : ℕ => (Matrix.isUnit_diagonal (v := fun j : Fin D.N => if j.1 < i then (if Str D w then ϖ else ϖ⁻¹) else 1)).2
    (Pi.isUnit_iff.2 fun j => by split_ifs <;> simp [ϖ0])
  have last : (t (D.N - 1)).1 = .diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w ϖ) := (ht _).trans (congrArg _ (funext fun j => by
    have : j.1 < D.N - 1 ↔ ¬ j = lastIndex₂ D := by rw [Fin.ext_iff, show (lastIndex₂ D).1 = D.N - 1 from rfl]; omega
    simp only [ArtinGaloisProofs.UOperatorCommutation.zd, this, ite_not]))
  have key := OrdinaryTensorProduct.eigen ρ ⟨_, mem⟩ (hρ _ _ (loc (t (D.N - 1))))
    (OrdinaryTensorProduct.map_part J.iC eH cmp.smul (cmp.uw ψU _ hU (last ▸ loc _) _ (hE (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (t (D.N - 1))))) unit) fun v m h =>
    lv _ (ok.2.1 w) t (fun i => T (t i)) ht (fun _ => hT _) v m (fun g u hg hu => by
      have mu : u ∈ LevelSubgroup D n cc := ArtinGaloisProofs.OperatorTransferNebentypus.levelSubgroup_mem.2 fun v => by
        rcases eq_or_ne v w with rfl | ne
        · rwa [Units.ext hu.1]
        · rw [hu.2 v ne, ← (atW D v).map_one]; exact ArtinGaloisProofs.OperatorTransferNebentypus.levelSubgroup_mem.1 (one_mem _) v
      have nm (x) (hx : x ∈ U) : u⁻¹ * x * u ∈ U := by simpa using ok.2.2.2.1 u⁻¹ (inv_mem mu) x hx
      refine (OrdinaryTensorProduct.localHeckeOperator_apply_of_normalizes (hT g) (fun k hk => ?_) v).symm.trans (congrArg Subtype.val
        (h _ _ ((hρ g u hu _).symm.trans (cmp.rt u mu _ (isRightTranslation_of_isHecke_of_normalises nm (hE u)) x))))
      have := (ArtinGaloisProofs.GlobalHeckeOperator.mem_U D ok.1 _).1 (nm _ (loc_mem_U ok.1 w hk)) w
      rwa [map_mul, map_mul, map_inv, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, Units.ext hu.1] at this) i i0 lt
  rw [mul_assoc, mul_smul, eq_inv_smul_iff₀ (IsCmp.lam_ne _ _ _ ϖ0)]
  refine cmp.inj ((cmp.isPartialUpOperator₂ i ψ _ i0 lt hψ (ht i ▸ loc (t i)) _ (hE _) x).symm.trans (((hρ _ _ (loc _) _).trans key).trans ?_))
  rw [cmp.smul, map_mul, map_pow, map_natCast, J.iC.apply_symm_apply]

end ArtinSoluble.L.PatchedFamilies.Ord
