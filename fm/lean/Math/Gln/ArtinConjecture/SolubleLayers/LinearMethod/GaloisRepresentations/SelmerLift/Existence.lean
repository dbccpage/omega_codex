import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerLift.Construction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerLift.StrictCondition
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Stalk
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.Existence
namespace ArtinSoluble.L.Rep
open R hiding Setting
open R.Main
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D.toR} [X.Principal]

theorem SelmerModules.nonempty_lift (Y : SelmerModules X) : Nonempty Y.Lift := by
  obtain ⟨ℭ, _, _, _⟩ := (Big.hasBigCM D.toR X.toSliceRing).out
  obtain ⟨K, hK⟩ := Sect.exists_cover (exists_linePoint X).choose_spec.2.2 le_rfl
  have := nn_complete (Iwasawa X.Λ D.Γ) ℭ
  have := Big.torsionFree (Iwasawa X.Λ D.Γ) ℭ
  have hp := p_mem_nn (Iwasawa X.Λ D.Γ) ℭ p
  have hk := nn_nilpotent (Iwasawa X.Λ D.Γ) ℭ
  have h := Y.bundles.glue_hyp K Y.relabel.lam
  have hS := Big.ringHyp D.toR X.toSliceRing ℭ
  have hM := Y.glue_models K ℭ
  let Z := Y.pair K ℭ
  obtain ⟨V, ⟨I⟩⟩ := exists_input Z hp hk Y.lam_ne (nn_ne_top _ ℭ)
  have fine {M} (g : R.Sys.Good (D.frame X.n Y.relabel.lam) (nn (Iwasawa X.Λ D.Γ) ℭ) M) : SelmerComparison.Fine M := ⟨g.flat, g.fix⟩
  have e : ∀ T : Dir (D.Adm X.n), (∀ L, L ∈ T.set) → T = (D.fullTower X.n).dir := fun ⟨s, _, _⟩ h => by
    obtain rfl : s = (D.fullTower X.n).dir.set := Set.ext fun L => iff_of_true (h L) fun _ h => h.elim
    rfl
  refine Y.lift_of (eq_zero_of_forms X ℭ) (Z.lam_eq_one hp hk Y.lam_ne (nn_ne_top _ ℭ)) (loc := Z.loc true) I.isLift
    ⟨fine Z.goodX.g0, fine Z.goodX.g1, fine Z.goodX.g2, fine (Z.goodY _).g0, fine (Z.goodY _).g1, I.isLift.unr, I.T, I.all, I.rep,
      I.acyclic, I.forbid, I.retr true, fun L => ?_, prodInj h hS hM⟩ fun L y Q hy hQ => ?_
  · have rep := I.rep
    rw [e _ I.all] at rep ⊢
    exact (SelmerComparison.exists_desc (T := D.fullTower X.n) (L := L) Z hp hk rep fun _ h => h.elim).imp fun _ h => h.2
  obtain ⟨i, hi⟩ : ∃ i, K.f i ∉ y.asIdeal := hy.elim (fun h => K.exists_notMem (h.trans_lt (by norm_num))) fun h => ⟨0, h ▸ hK 0⟩
  obtain ⟨Q', hQ'⟩ := (K.probing X.n).exists_good L
  have le : .powers (K.lift i) ≤ denoms y := Submonoid.powers_le.2 (show (X.reduction D.Γ).π _ ∉ y.asIdeal by rwa [K.π_lift])
  refine Y.stalk_congr L.adm (hQ'.suff i y hi) hQ fun E _ _ _ _ m l => ?_
  obtain ⟨a, b, c⟩ := stalk h hS hM true ⟨L, Q', hQ'⟩ i E m ⟨l.1, fun t ht => l.2 t (le ht)⟩
  exact ⟨a, b, fun v h1 h2 => (c v h1 h2).imp fun x k => ⟨k.1, k.2.1, fun E' _ _ _ _ l => k.2.2 E' ⟨l.1, fun t ht => l.2 t (le ht)⟩⟩⟩

end ArtinSoluble.L.Rep
