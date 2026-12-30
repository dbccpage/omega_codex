import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CoefficientField
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.th3 RegularTypeLocalLiftingData

theorem raise (hP : PatchingLocalProducts) (hS : IharaSystemAnyWeight) (hU : TameInertiaUnipotent) (hR : PatchedSupportRaising) (hB : HodgeBoxRingLocalType) (hTD : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension) (hChi : TameTaylorWilesSystems.T.Chi)
    (hTG : TameTaylorWilesSystems.T.TameGal) (hG : E.GaloisRepresentationExistsEveryRank) : AutomorphyLifting.X.LevelRaisingWithDrift := by
  intro a
  obtain ⟨C, hC⟩ := setup hP hS hU hB hTD hChi hTG hG a
  refine ⟨C, fun l _ K _ ι wt π' R' Y T₁ lo hi R hl hk hR1 hl1 hc1 hBx hRep hIso hEx => ?_⟩
  obtain ⟨γ₀, hγ₀⟩ := lift_iso hIso
  obtain ⟨-, ⟨⟨E, fE, d, M₀, Rv, ρv, Jf, Jt, Dd, gv, e, Ex, lc, g, h, R₁, f, x, φ, ψ, cop, sum, mod, loF, loT, kill,
    cong, pts, kn, out⟩⟩⟩ := hC l K ι wt π' R' Y T₁ lo hi (cj γ₀ R) hl hk ⟨hR1, hl1, hc1⟩ hBx (isRep_conjRep₂ hRep γ₀) hγ₀
    (exactType_conj γ₀ hEx)
  by_contra hno
  have hne : (T₁ ∪ Y.T).Nonempty := by
    obtain ⟨P, hP', hlP⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
    obtain ⟨P', h', -⟩ := hc1 P hP' hlP
    exact ⟨P', Finset.mem_union_left _ h'⟩
  have hker := kill gv fun σ hL hSx γ y hy => by
    by_contra h0
    apply hno
    obtain ⟨P₀, h₀⟩ := hne
    obtain ⟨π, a1, a2, a3, a4⟩ := (hSx P₀ h₀).2.2 rfl
    refine ⟨π, σ, a1, a2, a3, hL, a4, fun P hYP => ?_⟩
    have hPT : P ∈ T₁ ∪ Y.T := Finset.mem_union_right _ hYP
    have hty : TameTaylorWilesSystems.JordanTypeEquations (Y.n P) (fun _ => 1) (gen σ (Y.τ P)).val := by
      simpa using (hSx P hPT).2.1 hYP
    obtain ⟨-, hu, -, hch⟩ := (lc ⟨P, hPT⟩).ty hYP
    have c := hch (y ⟨P, hPT⟩) _ (hy ⟨P, hPT⟩)
    have hV := c.1.2 (jordanTypeEquations_conj₂ (H := ⊤) (γ ⟨P, hPT⟩) (Subgroup.mem_top _) hty)
    have hne' : y ⟨P, hPT⟩ (gv ⟨P, hPT⟩) ≠ 0 := Finset.prod_ne_zero_iff.1 h0 _ (Finset.mem_univ _)
    exact ⟨hty, (exact_conj_iff (H := ⊤) (γ ⟨P, hPT⟩) (Subgroup.mem_top _)).1
      (c.2.1 ((hu.2.2.2.2.1 _ hV).1 hne'))⟩
  refine hR l E _ Rv g R₁ f x h d φ (ψ true) (ψ false) (fun P => P.1 ∈ Y.T) Jt Jf Dd gv Ex e fE cop (mod true)
    (mod false) cong sum loF (fun P => (lc P).kdF) (fun P hP' => ?_)
    (fun P hP' => ⟨((lc P).ty hP').1, ((lc P).ty hP').2.1⟩) hker
  exact ((lc P).ell (hl1 _ ((Finset.mem_union.1 P.2).resolve_right hP'))).1

theorem l1U (hP : PatchingLocalProducts) (hS : IharaSystemAnyWeight) (hU : TameInertiaUnipotent) (hB : HodgeBoxRingLocalType) (hSV : AutomorphyLifting.T.SuppV) (hTD : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension) (hChi : TameTaylorWilesSystems.T.Chi)
    (hTG : TameTaylorWilesSystems.T.TameGal) (hG : E.GaloisRepresentationExistsEveryRank) (hDL : PerfectRingCohomology.T.DimLe) : AutomorphyLifting.X.L1U := by
  intro a
  obtain ⟨C, hC⟩ := setup hP hS hU hB hTD hChi hTG hG a
  refine ⟨C, fun l _ K _ ι wt π' R' Y T₁ lo hi hl hk hDualResolutionExact hRp hBx R hTg hExR hsim => ?_⟩
  obtain ⟨hCov, ⟨⟨E, fE, d, M₀, Rv, ρv, Jf, Jt, Dd, gv, e, Ex, lc, g, h, R₁, f, x, φ, ψ, cop, sum, mod, loF, loT, kill,
    cong, pts, kn, out⟩⟩⟩ := hC l K ι wt π' R' Y T₁ lo hi R' hl hk hRp hBx hk.att.1 (fun _ _ => rfl) hDualResolutionExact
  have fK : FiniteDimensional ℚ K := hk.rg.fd.1.fd
  obtain ⟨polarization_condition, hunr⟩ := galois_polarisation_and_unramified_of_Kn hG hk
  obtain ⟨hT1, hT2, hT3⟩ := hRp
  have gR' : GPt (kp K) K (T₁ ∪ Y.T) (red R') (Fin.elim0 : Fin 0 → Ideal Zb) R' :=
    ⟨⟨hk.att.1, fun _ _ => rfl⟩, polarization_condition, fun P hP' hO _ g hg =>
      hunr P hP' ((hCov P hP').1 hO).1 ((hCov P hP').1 hO).2 g hg⟩
  obtain ⟨y', py', ey'⟩ := pts R' gR'
  have yV : y' ∈ V R₁ (RingHom.ker (ψ true)) := ey'.2 kn
  have yJ : ∀ v, y'.comp (f v) ∈ V (Rv v) (Jt v) := fun v r hr =>
    yV (loT ((le_iSup (fun v => (Jt v).map (f v)) v) (Ideal.mem_map_of_mem _ hr)))
  have inT : ∀ v : ↥(T₁ ∪ Y.T), (l : Zb) ∈ v.1 → v.1 ∈ T₁ := fun v hlv =>
    (Finset.mem_union.1 v.2).resolve_right fun h => hk.ok.dv.ne _ (T_U h) hlv
  have inY : ∀ v : ↥(T₁ ∪ Y.T), (l : Zb) ∉ v.1 → v.1 ∈ Y.T := fun v hlv =>
    (Finset.mem_union.1 v.2).resolve_left fun h => hlv (hT2 _ h)
  have hI : ∀ v, ∃ I : Ideal (Rv v).R, (∀ 𝔭 : Ideal (Rv v).R, 𝔭.IsPrime → Jt v ≤ 𝔭 → (l : (Rv v).R) ∉ 𝔭 →
      y'.comp (f v) ∈ V _ 𝔭 → I ≤ 𝔭) ∧ quotientKrullDim _ (I ⊔ lam _) ≤ e v ∧
      ((l : Zb) ∈ v.1 → ∃ h₀, IsQuot (loc K v.1) (Rv v) (ρv v) (PadicHodge.D.S K K v.1 h₀) I) ∧
      (v.1 ∈ Y.T → I = Dd v) := fun v => by
    by_cases hlv : (l : Zb) ∈ v.1
    · obtain ⟨-, he, -, hz⟩ := (lc v).ell hlv
      obtain ⟨h₀, I, q, -, kdI, hp⟩ := hz _ (yJ v)
      exact ⟨I, hp, by rw [he]; exact kdI, fun _ => ⟨h₀, q⟩, fun h => (hk.ok.dv.ne _ (T_U h) hlv).elim⟩
    · have hYv := inY v hlv
      obtain ⟨-, hu, k1, hch⟩ := (lc v).ty hYv
      have hEx := (hch (y'.comp (f v)) R' (py' v)).2.2 (hDualResolutionExact _ hYv).2
      exact ⟨Dd v, fun 𝔭 hp hJ _ hy => ((hu.2.2.2.2.1 _ (yJ v)).2 hEx).2 𝔭 hp hJ hy,
        (ca1.quotientKrullDim_antitone (sup_le_sup_right hu.2.1 _)).trans k1, fun h => (hlv h).elim, fun _ => rfl⟩
  choose I hI1 hI2 hI3 hI4 using hI
  have SL := hSV l E _ Rv g R₁ f x h d φ (ψ true) Jt I e y' fE cop (mod true) sum loT yV
    (fun v 𝔭 hp hJ hl' hy => .inl (hI1 v 𝔭 hp hJ hl' hy)) hI2
  have reg : ∀ v, (l : Zb) ∈ v.1 → ∀ h₀, IsQuot (loc K v.1) (Rv v) (ρv v) (PadicHodge.D.S K K v.1 h₀) (I v) →
      Regular a v.1 h₀ := fun v hlv h₀ q => by
    obtain ⟨-, he, St, -⟩ := (lc v).ell hlv
    have t : At l K v.1 := ⟨fK, hT1.1 _ (inT v hlv), hlv⟩
    have rp : IsRep (loc K v.1) R' := hk.att.1.mono inf_le_right
    have S' := (q.pts (y'.comp (f v)) R' (py' v)).1 (SL.1 v)
    refine regular_of_typeDimension_maximal fK (fun j hj => PolarisedDeformation.kf.card_clause S'.1 j hj) (BreuilKisin.deformationRing_hypotheses_holds.L.dep a l K v.1 R' h₀ t rp S'.1) ?_
    by_contra hlt
    push Not at hlt
    have bad := (hSV l E _ Rv g R₁ f x h d φ (ψ true) Jt (Function.update I v ⊤) e y' fE cop (mod true) sum loT yV
      (fun w 𝔭 hp hJ hl' hy => ?_) (fun w => ?_)).1 v
    · rw [Function.update_self] at bad
      have : (1 : (Rv v).R) ∈ RingHom.ker (y'.comp (f v) : (Rv v).R →+* Ql l) := bad Submodule.mem_top
      exact one_ne_zero ((map_one (y'.comp (f v) : (Rv v).R →+* Ql l)).symm.trans (RingHom.mem_ker.1 this))
    · by_cases hw : w = v
      · subst hw
        refine .inr (lt_of_le_of_lt ((hDL a l K w.1 E (red R') (Rv w) (ρv w) h₀ (I w) St q).2 𝔭 hp
          (hI1 w 𝔭 hp hJ hl' hy) hl').2 ?_)
        rw [he]; exact_mod_cast hlt
      · rw [Function.update_of_ne hw]
        exact .inl (hI1 w 𝔭 hp hJ hl' hy)
    · by_cases hw : w = v
      · subst hw
        rw [Function.update_self, top_sup_eq]
        have : Subsingleton ((Rv w).R ⧸ (⊤ : Ideal (Rv w).R)) := Ideal.Quotient.subsingleton_iff.2 rfl
        rw [quotientKrullDim, ringKrullDim_eq_bot_of_subsingleton]
        exact bot_le
      · rw [Function.update_of_ne hw]
        exact hI2 w
  obtain ⟨γ, hγ⟩ := lift_iso hTg.iso
  have gR := gpt_cj_of_red_eq hTg hCov hγ
  obtain ⟨yt, pyt, eyt⟩ := pts _ gR
  have yV' : yt ∈ V R₁ (RingHom.ker (ψ true)) := SL.2 yt fun v => by
    by_cases hlv : (l : Zb) ∈ v.1
    · obtain ⟨h₀, q⟩ := hI3 v hlv
      have t : At l K v.1 := ⟨fK, hT1.1 _ (inT v hlv), hlv⟩
      have rp : IsRep (loc K v.1) R' := hk.att.1.mono inf_le_right
      have S' := (q.pts (y'.comp (f v)) R' (py' v)).1 (SL.1 v)
      refine ⟨th2.compIrr t fE (lc v).univ q _ (SL.1 v), mem_comp_of_connected_same_type t fE (lc v).univ q (reg v hlv h₀ q)
        ⟨(isRep_conjRep₂ hTg.rep γ).mono inf_le_right, fun g hg => hγ g hg.2⟩ ⟨rp, fun _ _ => rfl⟩ (pyt v) (py' v) S'.2 S'.1 ?_⟩
      exact BreuilKisin.deformationRing_hypotheses_holds.res fK le_rfl ((iso_conjRep₂ γ R).mono inf_le_right) (Iso.refl _ _) (hsim v.1 (inT v hlv))
    · have hYv := inY v hlv
      rw [hI4 v hYv]
      obtain ⟨-, hu, -, hch⟩ := (lc v).ty hYv
      have yD := ((hu.2.2.2.2.1 _ (yJ v)).2 ((hch (y'.comp (f v)) R' (py' v)).2.2 (hDualResolutionExact _ hYv).2)).1
      have c := hch (yt.comp (f v)) (cj γ R) (pyt v)
      have hty := jordanTypeEquations_conj₂ (H := ⊤) γ (Subgroup.mem_top _) (hExR _ hYv).1
      have hex := (exact_conj_iff (H := ⊤) (n := Y.n v.1) γ (Subgroup.mem_top _)).2 (hExR _ hYv).2
      have yD' := ((hu.2.2.2.2.1 _ (c.1.2 hty)).2 (c.2.2 hex)).1
      have gi := hu.2.2.1
      have eq : Comp _ (Dd v) (y'.comp (f v)) = V _ (Dd v) := Set.Subset.antisymm
        (fun z ⟨Z, zI, _, _, hz⟩ => zI hz) (fun z hz => ⟨V _ (Dd v), subset_rfl, gi, yD, hz⟩)
      rw [eq]
      exact ⟨gi, yD'⟩
  obtain ⟨z, hz⟩ := eyt.1 yV'
  obtain ⟨π, c1, c2, c3⟩ := out z
  exact ⟨π, c1, c2, LiftingCoefficientField.isAttachedHalfExponent_congr_iso c3 hTg.rep ((Iso.gen (iso_conjRep₂ γ R)).trans hz).symm⟩

end AutomorphyLifting.X
