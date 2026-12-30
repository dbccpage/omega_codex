import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Models.BoundedDegreePoints
import Gln.AnabelianGeometry.Foundations.Curves.Models.GenusInvariance
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ScalingToUnit
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFields.FiniteExtensionForm
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.DivisorReduction02
import Gln.AnabelianGeometry.Foundations.EllipticCurves.SupersingularFrobenius.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
noncomputable section
open Classical
namespace PadicSections.G.LtL_XS3_B
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)

variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem red_ne (M : GaussModel b F) (i : Fin M.n) {x : F} (hx : M.red i x ≠ 0) :
    ∃ h : x ∈ M.V i, (M.V i).valuation x = 1 ∧ M.red i x = M.R i ⟨x, h⟩ := by
  unfold GaussModel.red at hx ⊢
  by_cases h : x ∈ M.V i
  · rw [dif_pos h] at hx ⊢
    refine ⟨h, ?_, rfl⟩
    have : IsLocalHom (M.R i) := (M.rd i).2.1
    have hu : IsUnit (M.R i ⟨x, h⟩) := isUnit_iff_ne_zero.2 hx
    have hu' : IsUnit (⟨x, h⟩ : M.V i) := isUnit_of_map_unit (M.R i) _ hu
    exact ((M.V i).valuation_eq_one_iff ⟨x, h⟩).1 hu'
  · rw [dif_neg h] at hx; exact absurd rfl hx

theorem red_mul (M : GaussModel b F) (i : Fin M.n) {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x * y) = M.red i x * M.red i y := by
  unfold GaussModel.red
  rw [dif_pos hx, dif_pos hy, dif_pos ((M.V i).mul_mem _ _ hx hy), ← map_mul]
  rfl

theorem gs (M : GaussModel b F) (i : Fin M.n) : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩

theorem red_const (M : GaussModel b F) (i : Fin M.n) (u : b.O) :
    M.red i (algebraMap Ω F u) = algebraMap κ (M.Fb i) (b.r u) := by
  have h : algebraMap Ω F u ∈ M.V i := ((gs M i).1 u).2 u.2
  unfold GaussModel.red
  rw [dif_pos h]
  exact (M.rd i).2.2.2 u h

theorem val_const {L : Type} [Field L] [Algebra κ L] (W : HPlace κ L) {k : κ} (hk : k ≠ 0) :
    W.1.valuation (algebraMap κ L k) = 1 := by
  have hu : IsUnit (⟨algebraMap κ L k, W.2.1 k⟩ : W.1) :=
    isUnit_iff_exists_inv.2 ⟨⟨algebraMap κ L k⁻¹, W.2.1 _⟩, Subtype.ext (by
      show algebraMap κ L k * algebraMap κ L k⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hk, map_one])⟩
  exact (W.1.valuation_eq_one_iff _).1 hu

theorem div_const {L : Type} [Field L] [Algebra κ L] {k : κ} (hk : k ≠ 0) {y : L} {E : HDiv κ L}
    (h : IsDivOf κ L (algebraMap κ L k * y) E) : IsDivOf κ L y E := by
  intro V t ht
  have := h V t ht
  rwa [map_mul, val_const V hk, one_mul] at this

theorem divisor_red_scaled_eq (M : GaussModel b F) (i : Fin M.n) {f : F} {c c' : Ω} {E E' : HDiv κ (M.Fb i)}
    (h : IsPrincipalDivisorOf (M.red i (algebraMap Ω F c * f)) E) (h' : IsPrincipalDivisorOf (M.red i (algebraMap Ω F c' * f)) E') : E = E' := by
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨hx, vx, -⟩ := red_ne M i h.1
  obtain ⟨hx', vx', -⟩ := red_ne M i h'.1
  have hx'0 : algebraMap Ω F c' * f ≠ 0 := by
    intro h0; rw [h0, map_zero] at vx'; exact zero_ne_one vx'
  have hc' : c' ≠ 0 := by rintro rfl; simp at hx'0
  have hxu : algebraMap Ω F c * f = algebraMap Ω F (c / c') * (algebraMap Ω F c' * f) := by
    rw [← mul_assoc, ← map_mul, div_mul_cancel₀ c hc']
  have huV : algebraMap Ω F (c / c') ∈ M.V i := by
    have e1 : algebraMap Ω F (c / c') = (algebraMap Ω F c * f) / (algebraMap Ω F c' * f) := by
      rw [hxu, mul_div_assoc, div_self hx'0, mul_one]
    rw [e1, ← (M.V i).valuation_le_one_iff, map_div₀, vx, vx', div_one]
  have hO : c / c' ∈ b.O := ((gs M i).1 _).1 huV
  have hred : M.red i (algebraMap Ω F c * f) =
      algebraMap κ (M.Fb i) (b.r ⟨c / c', hO⟩) * M.red i (algebraMap Ω F c' * f) := by
    rw [hxu, red_mul M i huV hx']
    congr 1
    exact red_const M i ⟨c / c', hO⟩
  have hk : b.r ⟨c / c', hO⟩ ≠ 0 := by
    intro h0; apply h.1; rw [hred, h0, map_zero, zero_mul]
  have h2 : IsDivOf κ (M.Fb i) (M.red i (algebraMap Ω F c' * f)) E := by
    have := h.2; rw [hred] at this; exact div_const hk this
  exact PadicSections.G.LocalCurveModels.DivisorConstantReduction.div_uniq (M.rd i).1 h2 h'.2


theorem or_unique (M : GaussModel b F) {f : F} {s s' : M.SpecialFibrePlace → ℤ} (h : M.IsResidueOrder f s) (h' : M.IsResidueOrder f s') : s = s' := by
  funext w
  obtain ⟨i, W⟩ := w
  obtain ⟨c, E, hE, hs⟩ := h i
  obtain ⟨c', E', hE', hs'⟩ := h' i
  rw [hs, hs', divisor_red_scaled_eq M i hE hE']

theorem or_exists (M : GaussModel b F) {f : F} (hf : f ≠ 0) : ∃ s, M.IsResidueOrder f s := by
  have : IsAlgClosed κ := b.ok.1.2.1
  have key : ∀ i, ∃ (c : Ω) (E : HDiv κ (M.Fb i)), IsPrincipalDivisorOf (M.red i (algebraMap Ω F c * f)) E := by
    intro i
    obtain ⟨c, hc⟩ := LtL_holds M i f hf
    have hx : algebraMap Ω F c * f ∈ M.V i := (M.V i).valuation_le_one_iff _ |>.1 (le_of_eq hc)
    have hu : IsUnit (⟨_, hx⟩ : M.V i) := ((M.V i).valuation_eq_one_iff _).2 hc
    have hne : M.red i (algebraMap Ω F c * f) ≠ 0 := by
      unfold GaussModel.red; rw [dif_pos hx]; exact (hu.map (M.R i)).ne_zero
    obtain ⟨E, hE⟩ := (PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1).2.2.1 _ hne
    exact ⟨c, E, hne, hE⟩
  choose c E hE using key
  exact ⟨fun w => E w.1 w.2, fun i => ⟨c i, E i, hE i, fun W => rfl⟩⟩

theorem or_tr (M M' : GaussModel b F) (i : Fin M.n) (i' : Fin M'.n) (e : M'.Fb i' ≃ₐ[κ] M.Fb i)
    (he : ∀ a, M.red i a = e (M'.red i' a)) {f : F} {s : M.SpecialFibrePlace → ℤ} {s' : M'.SpecialFibrePlace → ℤ}
    (h : M.IsResidueOrder f s) (h' : M'.IsResidueOrder f s') (W : HPlace κ (M.Fb i)) :
    s ⟨i, W⟩ = s' ⟨i', PadicSections.G.LtL_XS3_A.pl e.symm W⟩ := by
  obtain ⟨c, E, hE, hs⟩ := h i
  obtain ⟨c', E', hE', hs'⟩ := h' i'
  have h1 : IsPrincipalDivisorOf (M'.red i' (algebraMap Ω F c * f)) (PadicSections.G.LtL_XS3_A.dm e.symm E) := by
    refine ⟨fun h0 => hE.1 (by rw [he, h0, map_zero]), ?_⟩
    have := (PadicSections.G.LtL_XS3_A.isDivOf e.symm _ E).1 hE.2
    rwa [he, AlgEquiv.symm_apply_apply] at this
  rw [hs, hs', ← divisor_red_scaled_eq M' i' h1 hE', PadicSections.G.LtL_XS3_A.divisorMap_apply_placeMap]

theorem mk_e (M M' : GaussModel b F) (i : Fin M.n) (i' : Fin M'.n) (q' : M'.Fb i' →ₐ[κ] M.Fb i)
    (hq : ∀ a, M.red i a = q' (M'.red i' a)) : ∃ e : M'.Fb i' ≃ₐ[κ] M.Fb i, ∀ a, M.red i a = e (M'.red i' a) := by
  have hs : Function.Surjective q' := by
    intro y
    obtain ⟨⟨a, ha⟩, rfl⟩ := (M.rd i).2.2.1 y
    refine ⟨M'.red i' a, ?_⟩
    rw [← hq]; unfold GaussModel.red; rw [dif_pos ha]
  exact ⟨AlgEquiv.ofBijective q' ⟨(q' : M'.Fb i' →+* M.Fb i).injective, hs⟩, fun a => hq a⟩

theorem part_e (hM7 : M7) (M M' : GaussModel b F) (i : Fin M.n) (i' : Fin M'.n) (hii : M'.V i' = M.V i) :
    ∃ e : M'.Fb i' ≃ₐ[κ] M.Fb i, ∀ a, M.red i a = e (M'.red i' a) := by
  have hc : (M.V i).comap (AlgHom.id Ω F).toRingHom = M'.V i' := by
    rw [hii]; ext x; rfl
  obtain ⟨q', hq', -⟩ := (hM7 l Ω κ F b M F M' (AlgHom.id Ω F) i).2 i' hc
  exact mk_e M M' i i' q' (fun a => by simpa using hq' a)


section Fl
variable (N : GaussModel b F) (hbad : {w | ¬ N.Gd w}.Finite)
include hbad

omit hbad in
theorem support_subset_not_gd_of_fl {A : Type} [AddCommGroup A] {s : N.SpecialFibrePlace → A} (h : N.IsFlow₂ s) :
    Function.support s ⊆ {w | ¬ N.Gd w} :=
  fun w hw hg => hw (h.1 w hg)

theorem part_fin {A : Type} [AddCommGroup A] {s : N.SpecialFibrePlace → A} (h : Function.support s ⊆ {w | ¬ N.Gd w})
    (i : Fin N.n) : (Function.support fun (W : HPlace κ (N.Fb i)) => s ⟨i, W⟩).Finite :=
  (hbad.preimage (fun _ _ _ _ h' => sigma_mk_injective h')).subset (fun W hW => h hW)

def flG (A : Type) [AddCommGroup A] : AddSubgroup (N.SpecialFibrePlace → A) where
  carrier := {s | N.IsFlow₂ s}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => by simp, fun _ => by simp⟩
  add_mem' := by
    intro s s' hs hs'
    have h1 := support_subset_not_gd_of_fl N hs
    have h2 := support_subset_not_gd_of_fl N hs'
    refine ⟨fun w hw => by simp [hs.1 w hw, hs'.1 w hw], fun w => ?_, fun i => ?_⟩
    · show ∑ᶠ w' ∈ _, (s w' + s' w') = 0
      rw [finsum_mem_add_distrib' (hbad.subset (Set.inter_subset_right.trans h1))
        (hbad.subset (Set.inter_subset_right.trans h2)), hs.2.1 w, hs'.2.1 w, add_zero]
    · show ∑ᶠ W, (s ⟨i, W⟩ + s' ⟨i, W⟩) = 0
      rw [finsum_add_distrib (part_fin N hbad h1 i) (part_fin N hbad h2 i), hs.2.2 i, hs'.2.2 i, add_zero]
  neg_mem' := by
    intro s hs
    refine ⟨fun w hw => by simp [hs.1 w hw], fun w => ?_, fun i => ?_⟩
    · show ∑ᶠ w' ∈ _, (-s) w' = 0
      rw [finsum_mem_def, Set.indicator_neg', Pi.neg_def, finsum_neg_distrib, ← finsum_mem_def, hs.2.1 w, neg_zero]
    · show ∑ᶠ W, (-s ⟨i, W⟩) = 0
      rw [finsum_neg_distrib, hs.2.2 i, neg_zero]

theorem finite_flows (p : ℕ) [Fact p.Prime] : Finite {s : N.SpecialFibrePlace → ZMod p // N.IsFlow₂ s} := by
  have : Finite {w | ¬ N.Gd w} := hbad.to_subtype
  refine Finite.of_injective (fun s : {s : N.SpecialFibrePlace → ZMod p // N.IsFlow₂ s} => fun w : {w | ¬ N.Gd w} => s.1 w.1) ?_
  intro s s' h
  apply Subtype.ext; funext w
  by_cases hw : N.Gd w
  · rw [s.2.1 w hw, s'.2.1 w hw]
  · exact congrFun h ⟨w, hw⟩

theorem card_flows_eq_pow (p : ℕ) [Fact p.Prime] : ∃ t : ℕ, Nat.card {s : N.SpecialFibrePlace → ZMod p // N.IsFlow₂ s} = p ^ t := by
  let V := AddSubgroup.toZModSubmodule p (flG N hbad (ZMod p))
  have e : {s : N.SpecialFibrePlace → ZMod p // N.IsFlow₂ s} ≃ V := Equiv.subtypeEquivRight (fun s => Iff.rfl)
  have : Finite V := by have := finite_flows N hbad p; exact Finite.of_equiv _ e
  have := Fintype.ofFinite V
  refine ⟨Module.finrank (ZMod p) V, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]

end Fl


theorem sum_sig (N : GaussModel b F) (E : ∀ i, HDiv κ (N.Fb i)) (P : N.SpecialFibrePlace → Prop) :
    (∑ i, (E i).sum fun W m => if P ⟨i, W⟩ then m else 0) = ∑ᶠ w ∈ {w | P w}, E w.1 w.2 := by
  let T : Finset N.SpecialFibrePlace := Finset.univ.sigma fun i => (E i).support
  have hsup : Function.support ({w | P w}.indicator fun w => E w.1 w.2) ⊆ T := by
    intro w hw
    rw [Set.support_indicator] at hw
    have h1 := hw.2
    simp only [T, Finset.coe_sigma, Finset.coe_univ, Set.mem_sigma_iff, Set.mem_univ, true_and,
      Finset.mem_coe, Finsupp.mem_support_iff]
    exact h1
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ hsup, Finset.sum_sigma]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold Finsupp.sum
  refine Finset.sum_congr rfl (fun W _ => ?_)
  simp [Set.indicator_apply]

theorem cast_fin {X : Type} (p : ℕ) (S : Set X) (g : X → ℤ) (h : (S ∩ Function.support g).Finite) :
    ((∑ᶠ x ∈ S, g x : ℤ) : ZMod p) = ∑ᶠ x ∈ S, (g x : ZMod p) :=
  (Int.castAddHom (ZMod p)).map_finsum_mem' h

theorem or_flow (hM2 : M2) (hCn : ModelConstantsStatement) (N : GaussModel b F) (p : ℕ) [Fact p.Prime]
    {f : F} (hk : PadicSections.G.LocalCurveModels.HasDivisibleDivisor₂ Ω p f) {s : N.SpecialFibrePlace → ℤ} (hs : N.IsResidueOrder f s) : N.IsFlow₂ (fun w => (s w : ZMod p)) := by
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨E0, hE0⟩ := hk
  choose c E' hE' hsE using hs
  have hsw : ∀ w, s w = E' w.1 w.2 := fun w => hsE w.1 w.2
  have hsupp : Function.support s ⊆ ⋃ i, Sigma.mk i '' ((E' i).support : Set _) := by
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Finsupp.mem_support_iff]
    exact ⟨w.1, w.2, by rw [← hsw]; exact hw, rfl⟩
  have hsf : (Function.support s).Finite :=
    (Set.finite_iUnion fun i => ((E' i).support.finite_toSet.image _)).subset hsupp
  have hcl : ∀ w, ∃ X : ℤ, ∑ᶠ w' ∈ {w' | N.SameChartValues w w'}, s w' = (p : ℤ) * X := by
    intro w
    have h := hCn l Ω κ F b N f (p • E0) c E' w hE0 hE'
    rw [sum_sig N E' (fun w' => N.SameChartValues w w')] at h
    refine ⟨E0.sum fun Q m => if N.PlaceReducesTo₂ Q w then m else 0, ?_⟩
    have e1 : ∑ᶠ w' ∈ {w' | N.SameChartValues w w'}, s w' = ∑ᶠ w' ∈ {w' | N.SameChartValues w w'}, E' w'.1 w'.2 :=
      finsum_mem_congr rfl (fun w' _ => hsw w')
    rw [e1, ← h, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    dsimp only
    split_ifs <;> simp
  have hcz : ∀ w, ∑ᶠ w' ∈ {w' | N.SameChartValues w w'}, (s w' : ZMod p) = 0 := by
    intro w
    obtain ⟨X, hX⟩ := hcl w
    rw [← cast_fin p _ s (hsf.subset Set.inter_subset_right), hX]
    simp
  refine ⟨fun w hw => ?_, hcz, fun i => ?_⟩
  · have hS : {w' | N.SameChartValues w w'} = {w} := by
      ext w'
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨hw.1 w', fun h => h ▸ (hM2 l Ω κ F b N).1.refl w⟩
    have := hcz w
    rwa [hS, finsum_mem_singleton] at this
  · have hdeg := PadicSections.G.LocalCurveModels.deg_principalDivisor_eq_zero (N.rd i).1 (hE' i)
    have hd1 := (PadicSections.V.CBaseT_base κ (N.Fb i) (N.rd i).1).2.2.2.2.2.1
    have e2 : ∑ᶠ W, s ⟨i, W⟩ = ∑ W ∈ (E' i).support, E' i W := by
      rw [finsum_eq_sum_of_support_subset _ (s := (E' i).support)]
      · exact Finset.sum_congr rfl (fun W _ => hsw ⟨i, W⟩)
      · intro W hW
        simp only [Finset.mem_coe, Finsupp.mem_support_iff]
        rw [← hsw ⟨i, W⟩]; exact hW
    have e3 : ∑ W ∈ (E' i).support, E' i W = 0 := by
      rw [← hdeg]; unfold HDiv.deg Finsupp.sum
      refine Finset.sum_congr rfl (fun W _ => ?_)
      dsimp only
      rw [hd1 W]; simp
    have hfin : (Function.support fun W => s ⟨i, W⟩).Finite :=
      (hsf.preimage (fun _ _ _ _ h' => sigma_mk_injective h')).subset (fun W hW => hW)
    show ∑ᶠ W, ((s ⟨i, W⟩ : ℤ) : ZMod p) = 0
    have h5 := (Int.castAddHom (ZMod p)).map_finsum hfin
    simp only [Int.coe_castAddHom] at h5
    rw [← h5, e2, e3, Int.cast_zero]

theorem gen_uniq {K L : Type} [Field K] [Field L] [Algebra K L] {g g' : ℤ} (h : IsGenus K L g) (h' : IsGenus K L g') :
    g = g' := by
  obtain ⟨D, hD⟩ := h.2
  obtain ⟨D', hD'⟩ := h'.2
  have a1 := (h'.1 D).2
  have a2 := (h.1 D').2
  omega

theorem gen_nonneg {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (hL : IsFunField K L) {g : ℤ}
    (h : IsGenus K L g) : 0 ≤ g := by
  obtain ⟨-, -, -, hL0, -, -, -⟩ := PadicSections.V.CBaseT_base K L hL
  have h1 := (h.1 0).2
  rw [hL0] at h1
  have e : HDiv.deg (0 : HDiv K L) = 0 := by simp [HDiv.deg]
  rw [e] at h1
  omega

theorem gen_ex {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (hL : IsFunField K L) :
    ∃ g : ℤ, IsGenus K L g := by
  obtain ⟨⟨g, hg⟩, -⟩ := PadicSections.V.CBaseT_base K L hL
  exact ⟨g, hg⟩

theorem gen_F (N : GaussModel b F) : ∃ g : ℤ, IsGenus Ω F g := by
  have := PadicSections.G.LocalCurveModels.isAlgClosed_of_Bs b
  exact gen_ex N.ff.1

theorem exists_isGenus_component (N : GaussModel b F) (i : Fin N.n) : ∃ g : ℤ, IsGenus κ (N.Fb i) g := by
  have : IsAlgClosed κ := b.ok.1.2.1
  exact gen_ex (N.rd i).1

theorem deg1 (N : GaussModel b F) (i : Fin N.n) (V : HPlace κ (N.Fb i)) : V.deg = 1 := by
  have : IsAlgClosed κ := b.ok.1.2.1
  exact (PadicSections.V.CBaseT_base κ (N.Fb i) (N.rd i).1).2.2.2.2.2.1 V

end PadicSections.G.LtL_XS3_B
