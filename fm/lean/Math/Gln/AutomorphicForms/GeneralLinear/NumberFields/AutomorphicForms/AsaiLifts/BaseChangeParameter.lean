import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.SatakeLemmas
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.InfinitePlacesArtin

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open SemidirectProduct (inl inr)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open AsaiFrobeniusLemmas
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

namespace Infty
variable {E N : Type} [Field E] [NumberField E] [Field N] [NumberField N]

theorem ev_under [Algebra E N] {P : Pl E → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ Q : Pl N in cofinite, P (Q.under (𝓞 E)) := by
  obtain ⟨T, hT⟩ := (numberFieldPlaces_aux_holds E N).1 (eventually_cofinite.1 h).toFinset
  filter_upwards [T.eventually_cofinite_notMem] with w hw
  simpa [hT w] using hw

theorem hl (M : Model) [Algebra E N] {γ : Sys E} {l} (h : HasIsobaricInfinitesimalCharacter₂ γ l) : HasIsobaricInfinitesimalCharacter₂ (res N γ) fun τ => l (τ.comp (algebraMap E N)) := by
  have pr := (M.ev E).2.2.1
  have H := exact_transfers_aux_one E
  obtain ⟨L, hL, e⟩ := s_ExactTransfers_St_hlR E N (M.wt E N).2 γ l h
  refine funext (e (fun c d hc hd => ?_) (fun c d W τ l l' L w hl hl' hL => ?_) (M.wt E N).1) ▸ hL
  · obtain ⟨S, -, -, s, -⟩ := pr c d
    exact ⟨S, (hc.and hd).mono fun v ⟨⟨a, ha⟩, b, hb⟩ => ⟨a, b, ha, hb, s v a b ha hb⟩⟩
  · obtain ⟨S, -, -, s, i⟩ := pr c d
    obtain ⟨γ, hγ⟩ := Eventually.choice (r := fun v a => W.HasIsobaricSatakeParameters v a ∧ S.HasIsobaricSatakeParameters v a) (w.mono fun v ⟨a, b, ha, hb, k⟩ => ⟨_, k, s v a b ha hb⟩)
    obtain ⟨L₁, h₁, e₁⟩ := H.2.2.1 W γ (hγ.mono fun _ => And.left)
    obtain ⟨L₂, h₂, e₂⟩ := H.2.2.1 S γ (hγ.mono fun _ => And.right)
    rw [e₁ _ _ hL, e₂ _ _ (i τ l l' hl hl'), H.1 _ _ _ _ h₁ h₂ EventuallyEq.rfl]

theorem par (F : Frame4) {M : Model} (liftingCondition : AsaiModelHypotheses M) (φ : E →+* N) {f : RealIsobaricSum E} {δ : Sys E} {l} (h : Has f δ) (hl : HasIsobaricInfinitesimalCharacter₂ δ l) :
    ∃ (ρ : Param (F.sub N) f.rank) (γ : Sys N), HasEig (F.Frob N) ρ γ ∧ (HasIsobaricInfinitesimalCharacter₂ γ fun τ => l (τ.comp φ)) ∧
      ∀ Q k e, placeAbsNorm₂ Q ^ k = placeAbsNorm₂ (below φ Q) ^ e → FunctorialLifts₂.ps k (γ Q) = FunctorialLifts₂.ps e (δ (below φ Q)) := by
  let := φ.toAlgebra
  have := (numberFieldPlaces_residueCard_holds N).2.1
  obtain ⟨d, ρ, hρ⟩ := (F.repIff N _).1 ((((endAll F.toFrame3 N).1 (M.wt ℚ N).1 (M.wt ℚ N).2).1 _).2 (liftingCondition.base E N δ ((liftingCondition.rules E).1.sat f δ h).1).1)
  obtain ⟨v, ⟨u, hu⟩, e, s⟩ := ((F.exK N).and (hρ.and (ev_under h.2))).exists
  obtain rfl : d = f.rank := by rw [← uni_card (ρ u), e u hu, res, Multiset.card_map, card s]
  refine ⟨ρ, _, hρ, Infty.hl M hl, fun Q k e he => ?_⟩
  rw [placeAbsNorm₂, cross_norm (K := E), ← pow_mul] at he
  obtain rfl := Nat.pow_right_injective (one_lt (below φ Q)) he
  simp only [FunctorialLifts₂.ps, res, Multiset.map_map, Function.comp_def, pow_mul]
  rfl

theorem fr_one [Algebra E N] (Q : Pl N) : IsFr Q (placeAbsNorm₂ Q) (1 : Gal(N/E)) := by
  obtain ⟨g, hg⟩ := (s_fr N N).ex Q
  obtain rfl := Subsingleton.elim g 1
  intro x
  have := hg x
  rw [one_smul] at this ⊢
  convert this
  exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun y => Iff.rfl)
end Infty
open Infty

theorem s_inf : St_inf := by
  intro F M liftingCondition K N _ _ _ _ _ _ D cl m r Y γ c hY sat l l' hl hl' τ ζ
  choose ρ δ hρ hδ e using fun i (x : D.X i) => par F liftingCondition (D.em i x) (D.has i) (hl i)
  let U : F.sub N →* CompactFormOfDual D.X fun i => (D.f i).rank := ⟨⟨fun u i x => ρ i x u, funext₂ fun i x => map_one _⟩, fun u w => funext₂ fun i x => map_mul _ u w⟩
  let π : Param (F.sub N) m := ⟨r.comp (inl.comp U), c.comp (continuous_pi fun i => continuous_pi fun x => (ρ i x).continuous)⟩
  have hπ : HasEig (F.Frob N) π (res N γ) := by
    filter_upwards [ev_under cl.ae, ev_under hY.2, eventually_all.2 fun i => eventually_all.2 (hρ i)] with Q ae s h u hu
    obtain ⟨good, unr⟩ := ae Q rfl
    have fr := s_fr K N
    obtain ⟨σ, hσ⟩ := fr.ex Q
    obtain ⟨G, cls, -⟩ := cl.ex Q _ 1 σ good (by rwa [pow_one])
    have c₁ := cl.pow Q _ _ _ (Q.asIdeal.inertiaDeg (𝓞 K)) cls
    rw [one_mul] at c₁
    have c₂ : D.Cls Q (fun i x => D.δ i (below (D.em i x) Q)) (Q.asIdeal.inertiaDeg (𝓞 K)) (inl (U u)) := by
      have n : placeAbsNorm₂ (Q.under (𝓞 K)) ^ _ = placeAbsNorm₂ Q := (cross_norm Q).symm
      refine ⟨by rw [n]; exact fr_one Q, fun i x k j _ hj => ?_⟩
      rw [pow_mul, n] at hj
      rw [cycleEntryTrace, ← map_pow, SemidirectProduct.left_inl, ← e i x Q k j hj, ← h i x u hu, FunctorialLifts₂.ps, uni_pow]
      rfl
    obtain ⟨W, hW⟩ := isConj_iff.1 (cl.conj Q _ _ _ _ good c₁ c₂ (mul_inv_eq_one.1 (unr _ (fr.div Q _ _ _ c₁.1 c₂.1))))
    refine Rules.ps_inj fun j => ?_
    have : π u = r W * r G ^ Q.asIdeal.inertiaDeg (𝓞 K) * (r W)⁻¹ := by rw [← map_pow, ← map_inv, ← map_mul, ← map_mul, hW]; rfl
    rw [this, Submonoid.coe_mul, charpoly_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left, FunctorialLifts₂.ps, uni_pow, ← pow_mul, ← uni_pow, res, ((sat Q _ G good cls _).1 s).1]
    simp only [FunctorialLifts₂.ps, Multiset.map_map, Function.comp_def, pow_mul]
  obtain ⟨b, hb⟩ := ((endInf F N).1 (M.wt ℚ N).1 (M.wt ℚ N).2).1
  obtain ⟨g, rfl⟩ := (b.surjective.comp QuotientGroup.mk_surjective) τ
  let u : F.sub N := ⟨g⁻¹ * F.ι (toWeil (expUnit₃ ζ)) * g, by simpa only [inv_inv] using F.conj_mem N g⁻¹ (expUnit₃ ζ)⟩
  exact ⟨U u, fun i x => hb _ _ _ _ (hρ i x) (hδ i x) g ζ u rfl, hb _ _ _ _ hπ (Infty.hl M hl') g ζ u rfl⟩

end GeneralLinearForms.Twisted
