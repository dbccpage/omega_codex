import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.SelmerSpaces
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.Isotropy.BilinearForm
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr
open Charts Function
open Rep (Chain Indep GModel LModel)
open ArtinSoluble.R.Red (marksK baseFieldRows)
attribute [local instance] R.Moduli.isCompleteNoetherianLocal_iwasawa
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} [X.Principal] {B : D.Layer} {Q Q' : Finset D.Probe} {S : Set (Place p)}
  {κ A : Type} [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ]
  [CommRing A] [IsLocalRing A] [Algebra κ A] [Module.Finite κ A] [Algebra (Iwasawa X.Λbar D.Γ) A] [IsScalarTower (Iwasawa X.Λbar D.Γ) κ A]
  (inj : Injective (algebraMap (Iwasawa X.Λbar D.Γ) κ)) (a : Adm B S) {η : B.Gal →* A} {c : Bool × Fin (rK D) → Chain D.K A (ZMod p)}
  (hc : Indep (Iwasawa X.Λbar D.Γ) (rep X η) c) (t : Bool)
include inj

variable (A) in
theorem Iso.gauss : Iso.Gauss X A := fun x n => by
  rw [IsScalarTower.algebraMap_apply _ κ]; exact ((map_ne_zero_iff _ inj).2 n).isUnit.map _

include a hc

theorem exists_chart (s : B.Splits Q) : ∃ Q' ⊇ Q, B.Splits Q' ∧ ∀ Q'' ⊇ Q', B.Splits Q'' → ∀ N : Mod X Q'' S η,
    N.num (marksK Q'') (baseFieldRows A Q'') (fun i => c (t, i)) ≠ 0 := by
  obtain ⟨Q', le, s, h⟩ := (Iso.gauss A inj).chart a (Iso.indep_comp (Prod.mk_right_injective t) hc) s
  exact ⟨Q', le, s, fun Q le s N => ne_iff.2 ((h Q le s N).imp fun _ => IsUnit.ne_zero)⟩

theorem iso (par : ∀ Q, B.Splits Q → ∃ Q' ⊇ Q, B.Splits Q' ∧ ∃ N : Mod X Q' S η, ∀ J J' : Finset Q', Odd (J.card + J'.card) →
      N.num (marksK Q') (baseFieldRows A Q') (fun i => c (t, i)) J * N.num (marksK Q') (baseFieldRows A Q') (fun i => c (t, i)) J' = 0)
    (s : B.Sufficient (⊥ : D.Pt X) Q) : ∀ u ∈ sp X Q S η fun i => c (t, i), ∀ v ∈ sp X Q S η fun i => c (t, i), form id u v = 0 := by
  have G := Iso.gauss A inj
  have := IsNoetherianRing.of_finite κ A
  obtain ⟨Q₁, le₁, s₁, chart⟩ := G.chart a (Iso.indep_comp (Prod.mk_right_injective t) hc) s.splits
  obtain ⟨Q', ⟨le, s'⟩, max⟩ := exists_maximalFor_of_wellFoundedGT (fun Q => Q₁ ⊆ Q ∧ B.Splits Q) (fun Q => (Iso.C X Q S η).map (Iso.lc c)) ⟨Q₁, subset_rfl, s₁⟩
  have L := G.lined η a s'
  obtain ⟨N⟩ := Rep.nonempty_lModel (hS := Iso.tame a) (hQ := L.new) (hW := L.rep) (hℓ := L.line)
  obtain ⟨J, unit⟩ := chart Q' le s' N
  have zero := Iso.bilinearForm_eq_zero_on_ker a G hc t par s' (fun Q l s => max ⟨le.trans l, s⟩ (Submodule.map_mono (Iso.C_mono l))) N unit
  replace le := le₁.trans le
  obtain ⟨F, w, span, -, num⟩ := exists_frame inj a (s.mono le s' fun q _ => R.Setting.simple_bot q) hc t N
  choose v mem du _ using fun i => Iso.solve (Rep.PluckerModels.stable_tame a.level) N unit (.inr i)
  have strict : ∀ u ∈ sp X Q' S η fun i => c (t, i), ∃ x : ↥(Iso.C X Q' S η ⊓ (Iso.lc fun i => c (t, i)).ker),
      Lines.sf D.K.toSubgroup (marksK Q') (baseFieldRows A Q') x.1 = u := fun u m => by
    obtain ⟨k, hk, z, e⟩ : ∃ k ∈ Iso.C X Q' S η, (∀ i, Rep.Point.ev (c (t, i)) k = 0) ∧
        ∀ i, Lines.sf D.K.toSubgroup (marksK Q') (baseFieldRows A Q') k (sel J i) = u (sel J i) := by
      refine ⟨∑ r, u (sel J r) • v r, sum_mem fun r _ => Submodule.smul_mem _ _ (mem r), fun i => ?_, fun i => ?_⟩
      · have e (r) : Rep.Point.ev (c (t, i)) (v r) = 0 := by simpa using du r (.inl i)
        simp [e]
      · have e (r) : Lines.sf D.K.toSubgroup (marksK Q') (baseFieldRows A Q') (v r) (sel J i) = if i = r then 1 else 0 := by
          by_cases m : i ∈ J <;> simpa [sel, m] using du r (.inr i)
        simp [e]
    obtain ⟨x, rfl⟩ := span.ge m
    obtain ⟨y, hy⟩ := span.ge ⟨k, ⟨hk.1, (Submodule.mem_iInf _).2 z⟩, rfl⟩
    rw [← hy] at e
    rw [num] at unit
    exact ⟨⟨k, hk, funext z⟩, hy.symm.trans (congrArg _ (Matrix.mulVec_injective_of_isUnit (A := F.submatrix (sel J) id)
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right unit)) (funext e)))⟩
  rintro _ ⟨h, hh, rfl⟩ _ ⟨k, hk, rfl⟩
  obtain ⟨x, hx⟩ := strict _ ⟨h, ⟨MatRep.cocycles_mono (Iso.level_mono le) hh.1, hh.2⟩, rfl⟩
  obtain ⟨y, hy⟩ := strict _ ⟨k, ⟨MatRep.cocycles_mono (Iso.level_mono le) hk.1, hk.2⟩, rfl⟩
  rw [Iso.form_sf_eq_bf, Iso.bf_eq_of_subset a s' le hh.1 hk.1, ← Iso.form_sf_eq_bf, ← hx, ← hy, Iso.form_sf_eq_bf, zero]

end ArtinSoluble.L.LagrangianBundles.Tr
