import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.IsobaricSums
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ParameterFamilies.WeilDeligneInductionCongruence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicAdmissibilityWeights
open ArtinGalois.Par ArtinGalois.Pair ArtinGalois.Aut
open LocalCorrespondence (lf)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}

theorem res_fam (hI : ArtinGalois.AutomorphicParameterComparison.InductionRestrictionComparison) {φ : AutomorphicRepresentation.Fam F n} {ψ : AutomorphicRepresentation.Fam K n} {φ0 : Fam F} {θ : Fam K}
    (h0 : n = φ0.n) (h : n = θ.n) (h1 : IsSameParameterFamily φ0 (h0 ▸ φ)) (h2 : IsSameParameterFamily θ (h ▸ ψ)) (hR : φ.Res ψ) : Res φ0 θ := by
  subst h0
  exact ((hI F K).2 φ0 θ h φ ψ h1 h2).2 hR

theorem ind_fam (hI : ArtinGalois.AutomorphicParameterComparison.InductionRestrictionComparison) {l : ℕ} {φ : AutomorphicRepresentation.Fam K n} {ψ : AutomorphicRepresentation.Fam F l} {φ0 : Fam K} {θ : Fam F}
    (h0 : n = φ0.n) (h : l = θ.n) (h1 : IsSameParameterFamily φ0 (h0 ▸ φ)) (h2 : IsSameParameterFamily θ (h ▸ ψ)) (hR : φ.Ind ψ) : Ind φ0 θ := by
  subst h0
  subst h
  exact ((hI F K).1 φ0 θ φ ψ h1 h2).2 hR

theorem deg_v {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (h : w.under (𝓞 F) = v) {e : LocalCorrespondence.Ext (lf v) (lf w)} (he : e.Over) :
    e.deg = w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) ∧
      (lf w).q = (lf v).q ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  subst h; exact ArtinGaloisProofs.e_deg.deg_eq w e he

theorem exists_local_ext_over {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (h : w.under (𝓞 F) = v) : ∃ e : LocalCorrespondence.Ext (lf v) (lf w), e.Over := by
  subst h; exact (WeilDeligneDictionary.gExt F K).1 w

theorem fib_fin (v : RamanujanSelberg.Pl F) : {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v}.Finite := RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v

theorem ae_over {P : RamanujanSelberg.Pl K → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → P w := by
  rw [eventually_cofinite] at h ⊢
  refine (h.image fun w : RamanujanSelberg.Pl K => w.under (𝓞 F)).subset fun v hv => ?_
  simp only [Set.mem_setOf_eq, not_forall] at hv
  obtain ⟨w, hw, hP⟩ := hv
  exact ⟨w, hP, hw⟩

theorem ae_under {P : RamanujanSelberg.Pl F → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, P (w.under (𝓞 F)) := by
  rw [eventually_cofinite] at h ⊢
  exact h.preimage' fun v _ => fib_fin v

theorem ae_form (hfl : AutomorphicRepresentation.FormLink) (hsat : AutomorphicRepresentation.SatLink) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (f : RamanujanSelberg.Form F) {π : AutomorphicRepresentation.Rep F f.n} (hπ : RepOf f π) {φ : AutomorphicRepresentation.Fam F f.n} (hr : π.RecFin r φ) :
    ∀ᶠ v in cofinite, (φ.fin v).Unr ∧ ∀ b Φ, RamanujanSelberg.Sat v f.φ b → LocalCorrespondence.LF.deg Φ = -1 → ((φ.fin v).ρ Φ).charpoly.roots = b := by
  filter_upwards [hπ.2.2] with v ⟨c, hc1, hc2⟩
  have := hsat a ε r hL F f.n π φ hr v
  refine ⟨this.1.2 ⟨c, hc2⟩, fun b Φ hb hΦ => ?_⟩
  rw [this.2 c hc2 Φ hΦ]
  exact ArtinGaloisProofs.WeakTransferDataEquality.sat_unique f.cusp.ne hc1 hb

theorem exists_baseChange₂ (L2 : ArtinGalois.LocalGlobalInputs.Lent2) (hE : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison) (hI : ArtinGalois.AutomorphicParameterComparison.InductionRestrictionComparison) (hfl : AutomorphicRepresentation.FormLink) (hsat : AutomorphicRepresentation.SatLink)
    (hLLC : LocalCorrespondence.LLC) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (hB : AutomorphicRepresentation.BaseChange F r (fun {G} [Field G] [NumberField G] {m} => AutomorphicRepresentation.Automorphic r (fun rec _ _ _ _ => AutomorphicRepresentation.Rep.Rec rec) (F := G) (n := m)) K)
    (f : RamanujanSelberg.Form F) (hs : Sph f.φ) : ∃ S : RamanujanSelberg.RealIsobaricSum K, ExB f S := by
  obtain ⟨π, hc, hu, hπs⟩ := (hfl F).2 f
  have hπ : RepOf f π := ⟨hc, hu, hs.mono fun v ⟨a, ha⟩ => ⟨a, ha, hπs v a ha⟩⟩
  obtain ⟨φ, ψ, hr, hres, hA⟩ := hB f.n π 0 hc (expo_zero_of_unitary hu)
  obtain ⟨S, θ, h, hX, hSu, hSr, hS, hun, hSat⟩ := sum_of L2 hE hfl hsat hLLC hL ψ hA
  obtain ⟨φ0, h0, hX0⟩ := mkFam hE φ π hr.2 (ae_roots hfl hsat hL hc hu hr.1) (hasConjugateParameters_of_cuspidal L2 hL π hc φ hr)
  have hR : Res φ0 θ := res_fam hI h0 h hX0 hX hres
  refine ⟨S, ⟨hs, hSu, hSr, ?_⟩, fun a' ε' r' hL' =>
    ⟨φ0, θ, ofForm_any hLLC hL hL' ⟨h0, π, φ, hπ, hr, hX0⟩, hR, hS a' ε' r' hL'⟩⟩
  filter_upwards [ae_under (K := K) (ae_form hfl hsat hL f hπ hr.1), hun, hSat] with w hw hwu hws b hb
  obtain ⟨e, he⟩ := exists_local_ext_over (F := F) (rfl : w.under (𝓞 F) = w.under (𝓞 F))
  obtain ⟨Φ, hΦ⟩ := deg_frob (lf (w.under (𝓞 F)))
  obtain ⟨Ψ, hΨ⟩ := deg_frob (lf w)
  have := roots_res e _ _ (hres.1 _ w e he) hw.1 (deg_v rfl he).2 Φ hΦ Ψ hΨ
  rw [hw.2 b Φ hb hΦ] at this
  exact this ▸ hws Ψ hΨ

theorem ind_ex' (L2 : ArtinGalois.LocalGlobalInputs.Lent2) (hE : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison) (hI : ArtinGalois.AutomorphicParameterComparison.InductionRestrictionComparison) (hfl : AutomorphicRepresentation.FormLink) (hsat : AutomorphicRepresentation.SatLink)
    (hLLC : LocalCorrespondence.LLC) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (hB : AutomorphicRepresentation.Induction F r (fun {G} [Field G] [NumberField G] {m} => AutomorphicRepresentation.Automorphic r (fun rec _ _ _ _ => AutomorphicRepresentation.Rep.Rec rec) (F := G) (n := m)) K)
    (f : RamanujanSelberg.Form K) (hs : Sph f.φ) : ∃ S : RamanujanSelberg.RealIsobaricSum F, ExI f S := by
  obtain ⟨π, hc, hu, hπs⟩ := (hfl K).2 f
  have hπ : RepOf f π := ⟨hc, hu, hs.mono fun v ⟨a, ha⟩ => ⟨a, ha, hπs v a ha⟩⟩
  obtain ⟨φ, ψ, hr, hind, hA⟩ := hB f.n π 0 hc (expo_zero_of_unitary hu)
  obtain ⟨S, θ, h, hX, hSu, hSr, hS, hun, hSat⟩ := sum_of L2 hE hfl hsat hLLC hL ψ hA
  obtain ⟨φ0, h0, hX0⟩ := mkFam hE φ π hr.2 (ae_roots hfl hsat hL hc hu hr.1) (hasConjugateParameters_of_cuspidal L2 hL π hc φ hr)
  have hR : Ind φ0 θ := ind_fam hI h0 h hX0 hX hind
  refine ⟨S, ⟨hs, hSu, hSr, ?_⟩, fun a' ε' r' hL' =>
    ⟨φ0, θ, ofForm_any hLLC hL hL' ⟨h0, π, φ, hπ, hr, hX0⟩, hR, hS a' ε' r' hL'⟩⟩
  filter_upwards [ae_over (F := F) (ae_form hfl hsat hL f hπ hr.1), hSat] with v hv hvs b hb
  have : Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := (fib_fin v).fintype
  choose e he using fun w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} => exists_local_ext_over w.2
  have h' := ArtinGaloisProofs.ParameterInductionRestriction.ind_reindex (Fintype.equivFin {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}).symm (hind.1 v e he)
  let σ := (Fintype.equivFin {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}).symm
  have hdeg : ∀ i, (e (σ i)).deg = (σ i).1.asIdeal.inertiaDeg (𝓞 F) := fun i => by
    rw [(deg_v (σ i).2 (he _)).1, (hb _ (σ i).2).1, one_mul]
  have hf : ∀ i, 0 < (σ i).1.asIdeal.inertiaDeg (𝓞 F) := fun i => by
    have h1 := q_one (lf (σ i).1)
    rw [(deg_v (σ i).2 (he _)).2] at h1
    rcases Nat.eq_zero_or_pos ((σ i).1.asIdeal.inertiaDeg (𝓞 F)) with e0 | e0
    · rw [e0, pow_zero] at h1; omega
    · exact e0
  obtain ⟨Φ, hΦ⟩ := deg_frob (lf v)
  choose Ψ hΨ using fun i => deg_frob (lf (σ i).1)
  have := roots_ind hLLC (ArtinGalois.EL.weilRepFirstReduction_holds hLLC) (fun i => e (σ i)) (fun i => φ.fin (σ i).1) (ψ.fin v) h'
    (fun i => (hv _ (σ i).2).1) (fun i => (σ i).1.asIdeal.inertiaDeg (𝓞 F)) hf (fun i => (deg_v (σ i).2 (he _)).2)
    (h'.1.trans (Finset.sum_congr rfl fun i _ => by rw [show (e (σ i)).deg = _ from hdeg i])) Φ hΦ Ψ hΨ
  have e1 : ∑ᶠ (w : RamanujanSelberg.Pl K) (_ : w.under (𝓞 F) = v), (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))) =
      ∑ i, (b (σ i).1).bind (Polynomial.nthRoots ((σ i).1.asIdeal.inertiaDeg (𝓞 F))) := by
    rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
    exact (σ.sum_comp fun w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} =>
      (b w.1).bind (Polynomial.nthRoots (w.1.asIdeal.inertiaDeg (𝓞 F)))).symm
  have h3 := hvs Φ hΦ
  simp only [this, fun i => (hv _ (σ i).2).2 _ (Ψ i) (hb _ (σ i).2).2 (hΨ i)] at h3
  rw [e1]
  exact h3

end ArtinGaloisProofs.CyclicAdmissibilityWeights
