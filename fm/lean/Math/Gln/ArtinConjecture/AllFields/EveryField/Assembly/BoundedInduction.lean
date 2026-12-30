import Gln.ArtinConjecture.AllFields.EveryField.Assembly.SolubleTotallyRealField
import Gln.ArtinConjecture.AllFields.EveryField.Assembly.UnramifiedCharacters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.PlacesAbovePrime
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.RestrictionMembers
open NumberField
namespace ArtinAllFields.EF.Top
open ArtinSoluble.Main.Wide ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction

namespace Bd
open ArtinGaloisProofs
variable (I : Nodes) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
theorem ae_trans {b c d : Dat K} (h : EqAtAlmostAllPlaces b c) (h' : EqAtAlmostAllPlaces c d) : EqAtAlmostAllPlaces b d := (h.and h').mono fun _ k m p => (k.1 m p).trans (k.2 m p)
theorem ae_symm {b c : Dat K} (h : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces c b := h.mono fun _ k m p => (k m p).symm
include I hL

theorem perm [IsTotallyComplex F] [Algebra F K] (h : IsGalois F K ∧ Group.IsSolvable Gal(K/F)) : ∃ T : RamanujanSelberg.RealIsobaricSum F, IsSum T ∧
    EqAtAlmostAllPlaces (isobaricSumDatum T) (ind F (1 : Dat K)) ∧ ∀ i, ∃ θ, OfForm r (T.f i) θ ∧ ∀ v, Bdd (θ.fin v) := by
  obtain ⟨g, s⟩ := h
  obtain ⟨χ, n, sp, one⟩ := AbelianParameterLocalExtension.triv hL I.ops.1 I.main.comp I.main.llc.2.1 I.main I.base K
  have u : IsSum (single χ) := ⟨fun _ => rfl, fun _ => sp⟩
  obtain ⟨T, hT, d⟩ := ((I.base.solC F K (.inl ‹_›)).1 ((I.base.towers F F K).2 s)).2 (cuspFormDatum χ) ⟨_, u, by simp [AbelianParameterLocalExtension.sumDatum_single_eq, EqAtAlmostAllPlaces]⟩
  obtain ⟨c, hc⟩ := (I.main.comp a ε r hL K _ u.2).1
  obtain ⟨X, hX⟩ := (I.main.comp a ε r hL F T hT.2).1
  have oc := ((I.ops.1 a ε r hL K K).2.2.2.2.2 χ c).1 hc
  have n : c.n = 1 := oc.1.symm.trans n
  have := is_simple_module_of_finrank_eq_one (K := ℂ) (A := ℂ) (V := Fin c.n → ℂ) (by simpa)
  have b := fun v => LayerTemperedness.l1c I.toIn a ε r hL F K g χ T c X v (((I.base.dict F K).1 χ T sp hT).2 (ae_symm d)) oc hX fun w _ =>
    ((I.wdb _).2.2.2.2.2.1 _ _ ((I.main.small a ε r hL K _ c u hc).1 w)).1 ⟨by omega, fun S _ => eq_bot_or_eq_top S⟩
  obtain ⟨θ, hθ, fin, -⟩ := hX
  simp only [hT.1 _, Complex.ofReal_zero] at fin
  exact ⟨T, hT, ae_trans (ae_symm d) (BaseChangeFibres.ind_ae' one), fun i => ⟨_, hθ i, fun v => ((I.wdb _).2.2.2.2.2.2 _ _ _ _ _ (fin v)).1 (b v) i⟩⟩

variable (F K) in
theorem res_perm [IsTotallyComplex K] [IsGalois ℚ F] [Group.IsSolvable Gal(F/ℚ)] : ∃ (T : RamanujanSelberg.RealIsobaricSum K) (τ : Fam K), IsSum T ∧ OfSum r T τ ∧
    EqAtAlmostAllPlaces (isobaricSumDatum T) (res K (ind ℚ (1 : Dat F))) ∧ ∀ w, Bdd (τ.fin w) := by
  obtain ⟨⟨d⟩, mk⟩ := I.base.mackey ℚ F K
  have := d.nf; let := d.a₁; let := d.a₂
  choose T hT e θ hθ b using fun i => perm I hL (comp_sol K F (d.M i) fun _ _ => AbelianParameterLocalExtension.dec_uniq d i)
  have u := AbelianParameterLocalExtension.cat_sum hT
  obtain ⟨τ, hτ⟩ := (I.main.comp a ε r hL K _ u.2).1
  refine ⟨_, τ, u, hτ, ae_trans ?_ (ae_symm (mk d 1)), fun w => bdd_of_sum I (AbelianParameterLocalExtension.sum_tr hL I.ranks I.ops.1 I.main.comp hτ u.1 u.2
    (fun j => θ (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2) (fun _ => hθ _ _) w) fun _ => b _ _ w⟩
  filter_upwards [Filter.eventually_all.2 e] with w h m p
  rw [AbelianParameterLocalExtension.cat_dat hT, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => h i m p
end Bd

open Bd ArtinGaloisProofs in
theorem bdd_ind (I : Nodes) {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {a ε r} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {σ : RamanujanSelberg.Form K} {A : RamanujanSelberg.RealIsobaricSum ℚ} {ψ X} (v : RamanujanSelberg.Pl ℚ) (w : WeakInd σ A) (hψ : OfForm r σ ψ) (hX : OfSum r A X)
    (b : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) = v → Bdd (ψ.fin w)) : Bdd (X.fin v) := by
  have S := I.main.llc.2.1
  obtain ⟨H, o, f, test⟩ := exists_subgroup I (X.fin v)
  obtain ⟨C, _, _, _, ⟨_, sol⟩, u, rfl, hH⟩ := exists_field I.toIn v H o f
  have uA := (I.base.dict ℚ K).2.2.1 σ A w
  have comp := I.main.comp a ε r hL
  have ex := I.ops.1 a ε r hL
  have keep := I.ops.2.1 a ε r hL
  obtain ⟨B, uB, dB, tr⟩ := AbelianParameterLocalExtension.invariant_of_isSolvable hL I.ranks I.ops.1 I.ops.2.2.1 I.main.comp I.base.dict S I.main I.base.towers sol uA hX
  obtain ⟨R, hR⟩ := (comp C B uB.2).1
  obtain ⟨R', hR'⟩ := ((ex ℚ C).1 X X).2.2.2.2
  obtain ⟨e, he⟩ := S.2.2 ℚ C u
  refine test _ e _ (R.fin u) (fun w' w i => ⟨hH e _ _ i, by rw [tr R R' hR hR' u trivial, AbelianParameterLocalExtension.res_tr_fam hR' u e he i]⟩) fun t ht => ?_
  obtain ⟨T, τ, uT, hτ, dT, bτ⟩ := res_perm I C K hL
  obtain ⟨η, hη⟩ := ((ex K K).1 ψ τ).1
  obtain ⟨Y, hY⟩ := (ex ℚ C).2.1 R
  obtain ⟨Z, hZ⟩ := (ex ℚ K).2.1 η
  have uσ : IsSum (single σ) := ⟨fun _ => rfl, fun _ => w.1⟩
  have sψ := ((ex K K).2.2.2.2.2 σ ψ).2 hψ
  obtain ⟨-, dψ, oψ, -⟩ := (comp K _ uσ.2).2 ψ sψ
  obtain ⟨-, dτ, oτ, -⟩ := (comp K _ uT.2).2 τ hτ
  obtain ⟨-, dR, oR, -⟩ := (comp C _ uB.2).2 R hR
  rw [AbelianParameterLocalExtension.sumDatum_single_eq] at dψ
  have kη := (keep K K).2.2.1 _ _ _ hη
  have kY := (keep ℚ C).1 _ _ hY
  have kZ := (keep ℚ K).1 _ _ hZ
  have dY := kY.2.2.2 _ dR
  have dZ := kZ.2.2.2 _ (kη.2.2 _ _ dψ dτ)
  have ae : EqAtAlmostAllPlaces (ind ℚ (isobaricSumDatum B)) (ind ℚ (cuspFormDatum σ * isobaricSumDatum T)) := by
    have : EqAtAlmostAllPlaces (cuspFormDatum σ * isobaricSumDatum T) (cuspFormDatum σ * res K (ind ℚ (1 : Dat C))) := dT.mono fun v h m p => congrArg (cuspFormDatum σ v m * ·) (h m p)
    filter_upwards [BaseChangeFibres.ind_ae' (F := ℚ) dB, BaseChangeFibres.ind_ae' (F := ℚ) this, ((I.base.dict ℚ K).1 σ A w.1 uA).1 w] with v h1 h2 h3 m p
    rw [h1 m p, h2 m p, ← one_mul (res C _), (I.base.adj ℚ C).2.2.2.1 _ _ v m p, (I.base.adj ℚ K).2.2.2.1 _ _ v m p, h3 m p, mul_comm]
  have near := ((keep ℚ K).2.2.2.2.2 Y Z _ _ dY dZ).2 ⟨e_e51.n_eq_of_dat I.main _ _ _ _ dY dZ ae, ae⟩
  have gam := I.funGam a ε r hL ℚ Y Z near ((I.funSum a ε r hL ℚ C B B R R R uB uB hR hR).2.2 Y hY)
    (((I.funSum a ε r hL ℚ K _ T ψ τ η uσ uT sψ hτ).2.1 hη).2 Z hZ) (((keep ℚ K).2.2.2.2.1 Y Y).2.2 (kY.1 (I.main.small a ε r hL C B R uB hR)))
  have := (has_ind I hY _ t).2 ⟨⟨u, rfl⟩, ht⟩
  rw [Has, ((I.e22 a ε r hL ℚ Y Z near (kY.2.1 oR) (kZ.2.1 (kη.1 oψ oτ)) gam).1 _).2.1 _ (e_l1c.isOpen_ker_normQuasiCharacter t)] at this
  obtain ⟨w, h⟩ := (has_ind I hZ _ t).1 this
  exact re_of_has I (e_l1c.bounded_tensor_family hη _ (b _ w.2) (bτ _)) h

end ArtinAllFields.EF.Top
