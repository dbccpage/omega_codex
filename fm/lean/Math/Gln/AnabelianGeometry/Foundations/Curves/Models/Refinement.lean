import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Models.ComponentPlaces
noncomputable section
open Classical
namespace PadicSections.G.LtL_XS3_C
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels PadicSections.G.LtL_XS3_B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)

variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

structure ModelRefinement (M M' : GaussModel b F) where
  j : Fin M.n → Fin M'.n
  hj : ∀ i, M'.V (j i) = M.V i
  e : ∀ i, M'.Fb (j i) ≃ₐ[κ] M.Fb i
  he : ∀ i a, M.red i a = e i (M'.red (j i) a)

theorem nonempty_modelRefinement (hM7 : M7) (M M' : GaussModel b F) (h : M.ValuationRangeLe M') : Nonempty (ModelRefinement M M') := by
  have hj : ∀ i, ∃ j : Fin M'.n, M'.V j = M.V i := fun i => h ⟨i, rfl⟩
  choose j hj using hj
  choose e he using fun i => part_e hM7 M M' i (j i) (hj i)
  exact ⟨⟨j, hj, e, he⟩⟩

variable {M M' : GaussModel b F}

def ModelRefinement.c (C : ModelRefinement M M') (w : M.SpecialFibrePlace) : M'.SpecialFibrePlace := ⟨C.j w.1, PadicSections.G.LtL_XS3_A.pl (C.e w.1).symm w.2⟩

def ModelRefinement.rho (C : ModelRefinement M M') (A : Type) [Zero A] (s : M'.SpecialFibrePlace → A) : M.SpecialFibrePlace → A :=
  fun w => if M.Gd w then 0 else s (C.c w)

theorem ModelRefinement.old (C : ModelRefinement M M') (w : M.SpecialFibrePlace) (hw : ¬ M.Gd w) : M.IsInheritedBadPlace M' (C.c w) := by
  refine ⟨w, hw, (C.hj w.1).symm, fun x => ?_⟩
  show M.red w.1 x ∈ w.2.1 ↔ M'.red (C.j w.1) x ∈ (PadicSections.G.LtL_XS3_A.pl (C.e w.1).symm w.2).1
  rw [C.he w.1 x]
  have := PadicSections.G.LtL_XS3_A.map_mem_placeMap_iff (C.e w.1).symm w.2 ((C.e w.1) (M'.red (C.j w.1) x))
  rw [AlgEquiv.symm_apply_apply] at this
  exact this.symm

theorem j_inj (C : ModelRefinement M M') : Function.Injective C.j := by
  intro i i' h
  apply M.ff.2.2.1
  rw [← C.hj i, ← C.hj i', h]

theorem j_new (C : ModelRefinement M M') (i' : Fin M'.n) : M'.V i' ∉ Set.range M.V ↔ i' ∉ Set.range C.j := by
  constructor
  · rintro h ⟨i, rfl⟩; exact h ⟨i, (C.hj i).symm⟩
  · rintro h ⟨i, hi⟩
    apply h
    refine ⟨i, M'.ff.2.2.1 ?_⟩
    rw [C.hj i, hi]

theorem ne_zero_of_kk {p : ℕ} {f : F} (hk : PadicSections.G.LocalCurveModels.HasDivisibleDivisor₂ Ω p f) : f ≠ 0 := hk.choose_spec.1

theorem ModelRefinement.rho_or (hM2 : M2) (hCn : ModelConstantsStatement) (C : ModelRefinement M M') (p : ℕ) [Fact p.Prime] {f : F}
    (hk : PadicSections.G.LocalCurveModels.HasDivisibleDivisor₂ Ω p f) {s : M.SpecialFibrePlace → ℤ} {s' : M'.SpecialFibrePlace → ℤ} (hs : M.IsResidueOrder f s) (hs' : M'.IsResidueOrder f s') :
    C.rho (ZMod p) (fun w => (s' w : ZMod p)) = fun w => (s w : ZMod p) := by
  funext w
  obtain ⟨i, W⟩ := w
  unfold ModelRefinement.rho
  split_ifs with hw
  · exact ((or_flow hM2 hCn M p hk hs).1 _ hw).symm
  · show ((s' (C.c ⟨i, W⟩) : ℤ) : ZMod p) = ((s ⟨i, W⟩ : ℤ) : ZMod p)
    rw [or_tr M M' i (C.j i) (C.e i) (C.he i) hs hs' W]
    rfl


theorem kc (hKc2 : ValuationRingModelStatement) (hM3 : M3) (N : GaussModel b F) (p : ℕ) [hp : Fact p.Prime] (hpl : p ≠ l) (hRu : N.HasLocalUnitUpToPowers p)
    (g : ℤ) (hg : IsGenus Ω F g) (g' : Fin N.n → ℤ) (hg' : ∀ i, IsGenus κ (N.Fb i) (g' i)) :
    ∃ t : ℕ, Nat.card {s : N.SpecialFibrePlace → ZMod p // N.IsFlow₂ s} = p ^ t ∧ (t : ℤ) + ∑ i, g' i = g ∧
      ∀ s : N.SpecialFibrePlace → ZMod p, N.IsFlow₂ s → ∃ f s', PadicSections.G.LocalCurveModels.HasDivisibleDivisor₂ Ω p f ∧ N.IsResidueOrder f s' ∧ ∀ w, s w = s' w := by
  obtain ⟨t, ht⟩ := card_flows_eq_pow N (hM3 l Ω κ F b N).1 p
  have h := hKc2 l Ω κ F b N p t g g' hp.out hpl hg hg' hRu ht
  exact ⟨t, ht, h.1, h.2⟩

theorem ModelRefinement.rho_maps (hM2 : M2) (hCn : ModelConstantsStatement) (hKc2 : ValuationRingModelStatement) (hM3 : M3) (C : ModelRefinement M M') (p : ℕ) [Fact p.Prime]
    (hpl : p ≠ l) (hRu' : M'.HasLocalUnitUpToPowers p) (s : M'.SpecialFibrePlace → ZMod p) (hs : M'.IsFlow₂ s) : M.IsFlow₂ (C.rho (ZMod p) s) := by
  obtain ⟨g, hg⟩ := gen_F M'
  choose g' hg' using exists_isGenus_component M'
  obtain ⟨-, -, -, hall⟩ := kc hKc2 hM3 M' p hpl hRu' g hg g' hg'
  obtain ⟨f, s'', hk, hor, hss⟩ := hall s hs
  obtain ⟨s0, hs0⟩ := or_exists M (ne_zero_of_kk hk)
  have e1 : s = fun w => (s'' w : ZMod p) := funext hss
  rw [e1, ModelRefinement.rho_or hM2 hCn C p hk hs0 hor]
  exact or_flow hM2 hCn M p hk hs0

theorem ModelRefinement.rho_onto (hM2 : M2) (hCn : ModelConstantsStatement) (hKc2 : ValuationRingModelStatement) (hM3 : M3) (C : ModelRefinement M M') (p : ℕ) [Fact p.Prime]
    (hpl : p ≠ l) (hRu : M.HasLocalUnitUpToPowers p) (s : M.SpecialFibrePlace → ZMod p) (hs : M.IsFlow₂ s) :
    ∃ s' : M'.SpecialFibrePlace → ZMod p, M'.IsFlow₂ s' ∧ C.rho (ZMod p) s' = s := by
  obtain ⟨g, hg⟩ := gen_F M
  choose g' hg' using exists_isGenus_component M
  obtain ⟨-, -, -, hall⟩ := kc hKc2 hM3 M p hpl hRu g hg g' hg'
  obtain ⟨f, s0, hk, hor, hss⟩ := hall s hs
  obtain ⟨s', hs'⟩ := or_exists M' (ne_zero_of_kk hk)
  refine ⟨fun w => (s' w : ZMod p), or_flow hM2 hCn M' p hk hs', ?_⟩
  rw [ModelRefinement.rho_or hM2 hCn C p hk hor hs']
  exact (funext hss).symm

def ModelRefinement.rF (hM2 : M2) (hCn : ModelConstantsStatement) (hKc2 : ValuationRingModelStatement) (hM3 : M3) (C : ModelRefinement M M') (p : ℕ) [Fact p.Prime]
    (hpl : p ≠ l) (hRu' : M'.HasLocalUnitUpToPowers p) : {s : M'.SpecialFibrePlace → ZMod p // M'.IsFlow₂ s} → {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} :=
  fun s => ⟨C.rho (ZMod p) s.1, ModelRefinement.rho_maps hM2 hCn hKc2 hM3 C p hpl hRu' s.1 s.2⟩

theorem ModelRefinement.count (hM2 : M2) (hCn : ModelConstantsStatement) (hKc2 : ValuationRingModelStatement) (hM3 : M3) (C : ModelRefinement M M') (p : ℕ) [hp : Fact p.Prime]
    (hpl : p ≠ l) (hRu : M.HasLocalUnitUpToPowers p) (hRu' : M'.HasLocalUnitUpToPowers p) :
    (∀ i', M'.V i' ∉ Set.range M.V → IsGenus κ (M'.Fb i') 0) ∧
      Function.Injective (C.rF hM2 hCn hKc2 hM3 p hpl hRu') := by
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨g, hg⟩ := gen_F M
  choose gM hgM using exists_isGenus_component M
  choose gM' hgM' using exists_isGenus_component M'
  obtain ⟨t, ht, hE, -⟩ := kc hKc2 hM3 M p hpl hRu g hg gM hgM
  obtain ⟨t', ht', hE', -⟩ := kc hKc2 hM3 M' p hpl hRu' g hg gM' hgM'
  have hsurj : Function.Surjective (C.rF hM2 hCn hKc2 hM3 p hpl hRu') := by
    rintro ⟨s, hs⟩
    obtain ⟨s', hs', h⟩ := ModelRefinement.rho_onto hM2 hCn hKc2 hM3 C p hpl hRu s hs
    exact ⟨⟨s', hs'⟩, Subtype.ext h⟩
  have hfin : Finite {s : M'.SpecialFibrePlace → ZMod p // M'.IsFlow₂ s} := finite_flows M' (hM3 l Ω κ F b M').1 p
  have hle := Nat.card_le_card_of_surjective _ hsurj
  rw [ht, ht'] at hle
  have htt : t ≤ t' := by
    by_contra h
    rw [not_le] at h
    have := Nat.pow_lt_pow_right hp.out.one_lt h
    omega
  have hold : ∀ i, gM' (C.j i) = gM i := fun i =>
    gen_uniq (PadicSections.G.LtL_XS3_A.isGenus (C.e i) (deg1 M' (C.j i)) (deg1 M i) _ (hgM' (C.j i))) (hgM i)
  have hsplit := Finset.sum_add_sum_compl (Finset.univ.image C.j) gM'
  rw [Finset.sum_image (fun i _ i' _ h => j_inj C h)] at hsplit
  simp only [hold] at hsplit
  have hnn : ∀ i' ∈ (Finset.univ.image C.j)ᶜ, 0 ≤ gM' i' := fun i' _ => gen_nonneg (M'.rd i').1 (hgM' i')
  have hsum0 := Finset.sum_nonneg hnn
  have htt' : t = t' := by omega
  have hz : ∑ i' ∈ (Finset.univ.image C.j)ᶜ, gM' i' = 0 := by omega
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hz
  refine ⟨fun i' hi' => ?_, ?_⟩
  · have h1 : i' ∈ (Finset.univ.image C.j)ᶜ := by
      rw [Finset.mem_compl, Finset.mem_image]
      rintro ⟨i, -, rfl⟩
      exact (j_new C _).1 hi' ⟨i, rfl⟩
    have := hgM' i'
    rwa [hz i' h1] at this
  · have hc : Nat.card {s : M'.SpecialFibrePlace → ZMod p // M'.IsFlow₂ s} = Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} := by
      rw [ht, ht', htt']
    exact ((Nat.bijective_iff_surjective_and_card _).2 ⟨hsurj, hc⟩).1

section G
variable (N : GaussModel b F) (O : N.SpecialFibrePlace → Prop)

def ExceptionalBadPlaces : Set N.SpecialFibrePlace := {w | ¬ N.Gd w ∧ ¬ O w}

theorem H {A : Type} [AddCommGroup A] [Fintype (ExceptionalBadPlaces N O)] (g : N.SpecialFibrePlace → A) (hg : Function.support g ⊆ ExceptionalBadPlaces N O)
    (S : Set N.SpecialFibrePlace) : ∑ᶠ w ∈ S, g w = ∑ e ∈ Finset.univ.filter (fun e : ExceptionalBadPlaces N O => e.1 ∈ S), g e.1 := by
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := (Finset.univ : Finset (ExceptionalBadPlaces N O)).map (Function.Embedding.subtype fun w => w ∈ ExceptionalBadPlaces N O))]
  · rw [Finset.sum_map, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp [Set.indicator_apply]
  · intro w hw
    rw [Set.support_indicator] at hw
    have h1 := hg hw.2
    simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range, Function.Embedding.coe_subtype]
    exact ⟨⟨w, h1⟩, rfl⟩

theorem mem_range_mk (i : Fin N.n) (w : N.SpecialFibrePlace) : w ∈ Set.range (Sigma.mk i) ↔ w.1 = i := by
  obtain ⟨i', W⟩ := w
  constructor
  · rintro ⟨W', h⟩; exact (congrArg Sigma.fst h).symm
  · rintro rfl; exact ⟨W, rfl⟩

theorem part_H {A : Type} [AddCommGroup A] [Fintype (ExceptionalBadPlaces N O)] (g : N.SpecialFibrePlace → A) (hg : Function.support g ⊆ ExceptionalBadPlaces N O)
    (i : Fin N.n) : ∑ᶠ W, g ⟨i, W⟩ = ∑ e ∈ Finset.univ.filter (fun e : ExceptionalBadPlaces N O => e.1.1 = i), g e.1 := by
  rw [← finsum_mem_range (f := g) sigma_mk_injective, H N O g hg]
  exact Finset.sum_congr (Finset.filter_congr (fun e _ => mem_range_mk N i e.1)) (fun _ _ => rfl)

theorem cls_eq (hq : Equivalence N.SameChartValues) (x y : N.SpecialFibrePlace) : {w' | N.SameChartValues x w'} = {w' | N.SameChartValues y w'} ↔ N.SameChartValues y x := by
  constructor
  · intro h
    have : x ∈ {w' | N.SameChartValues x w'} := hq.refl x
    rw [h] at this; exact this
  · intro h
    ext z
    exact ⟨fun hz => hq.trans h hz, fun hz => hq.trans (hq.symm h) hz⟩

end G

theorem sum_filter_congr_of_iff {α A : Type} [AddCommMonoid A] (s : Finset α) (P Q : α → Prop) {dP : DecidablePred P}
    {dQ : DecidablePred Q} (h : ∀ a, P a ↔ Q a) (f g : α → A) (hfg : ∀ a, P a → f a = g a) :
    ∑ a ∈ @Finset.filter α P dP s, f a = ∑ a ∈ @Finset.filter α Q dQ s, g a := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : P a
  · rw [if_pos hp, if_pos ((h a).1 hp), hfg a hp]
  · rw [if_neg hp, if_neg fun hq => hp ((h a).2 hq)]

theorem fl_zmod_eq_zero_of_vanishing (N : GaussModel b F) (O : N.SpecialFibrePlace → Prop) (hq : Equivalence N.SameChartValues) (hbad : {w | ¬ N.Gd w}.Finite) (hFL : GraphFlowStatement)
    (p : ℕ) [Fact p.Prime] (hp0 : ∀ s : N.SpecialFibrePlace → ZMod p, N.IsFlow₂ s → (∀ w, O w → s w = 0) → s = 0)
    (K : ℕ) (s : N.SpecialFibrePlace → ZMod K) (hs : N.IsFlow₂ s) (hO : ∀ w, O w → s w = 0) : s = 0 := by
  have hfinE : Finite (ExceptionalBadPlaces N O) := (hbad.subset (fun w hw => hw.1)).to_subtype
  let _ : Fintype (ExceptionalBadPlaces N O) := Fintype.ofFinite _
  let cl : ExceptionalBadPlaces N O → Set N.SpecialFibrePlace := fun e => {w' | N.SameChartValues e.1 w'}
  have hfin' : Finite (Set.range cl) := (Set.finite_range cl).to_subtype
  let _ : Fintype (Set.range cl) := Fintype.ofFinite _
  let a : ExceptionalBadPlaces N O → Fin N.n := fun e => e.1.1
  let a' : ExceptionalBadPlaces N O → Set.range cl := fun e => ⟨cl e, e, rfl⟩
  have hcf : ∀ (e0 e : ExceptionalBadPlaces N O), a' e = a' e0 ↔ e.1 ∈ {w' | N.SameChartValues e0.1 w'} := by
    intro e0 e
    exact Subtype.ext_iff.trans (cls_eq N hq e.1 e0.1)
  obtain ⟨-, h2⟩ := hFL p (ExceptionalBadPlaces N O) (Fin N.n) (Set.range cl) a a'
  have hsupp : Function.support s ⊆ ExceptionalBadPlaces N O := fun w hw => ⟨fun hg => hw (hs.1 w hg), fun ho => hw (hO w ho)⟩
  have hsE : (fun e : ExceptionalBadPlaces N O => s e.1) = 0 := by
    refine (h2 ?_ (ZMod K) (fun e => s e.1)).2 (fun v => ?_) (fun v => ?_)
    · intro t hv hv'
      let t' : N.SpecialFibrePlace → ZMod p := fun w => if h : w ∈ ExceptionalBadPlaces N O then t ⟨w, h⟩ else 0
      have ht'e : ∀ e : ExceptionalBadPlaces N O, t' e.1 = t e := fun e => by simp [t', e.2]
      have hsup : Function.support t' ⊆ ExceptionalBadPlaces N O := by
        intro w hw; by_contra h; apply hw; simp [t', h]
      have hfl : N.IsFlow₂ t' := by
        refine ⟨fun w hw => ?_, fun w => ?_, fun i => ?_⟩
        · have : w ∉ ExceptionalBadPlaces N O := fun h => h.1 hw
          simp [t', this]
        · rw [H N O t' hsup]
          by_cases hex : ∃ e0 : ExceptionalBadPlaces N O, N.SameChartValues w e0.1
          · obtain ⟨e0, he0⟩ := hex
            refine (sum_filter_congr_of_iff _ _ _ (fun e => ?_) _ _ (fun e _ => ht'e e)).trans (hv' (a' e0))
            rw [hcf]
            exact ⟨fun h => hq.trans (hq.symm he0) h, fun h => hq.trans he0 h⟩
          · apply Finset.sum_eq_zero
            intro e he
            rw [Finset.mem_filter] at he
            exact absurd ⟨e, he.2⟩ hex
        · rw [part_H N O t' hsup]
          exact (sum_filter_congr_of_iff _ _ _ (fun e => Iff.rfl) _ _ (fun e _ => ht'e e)).trans (hv i)
      have h0 := hp0 t' hfl (fun w hw => by
        have : w ∉ ExceptionalBadPlaces N O := fun h => h.2 hw
        simp [t', this])
      funext e
      rw [← ht'e e, h0]
      rfl
    · exact (sum_filter_congr_of_iff _ _ _ (fun e => Iff.rfl) _ _ (fun _ _ => rfl)).trans ((part_H N O s hsupp v).symm.trans (hs.2.2 v))
    · obtain ⟨C, e0, rfl⟩ := v
      exact (sum_filter_congr_of_iff _ _ _ (fun e => hcf e0 e) _ _ (fun _ _ => rfl)).trans ((H N O s hsupp _).symm.trans (hs.2.1 e0.1))
  funext w
  by_cases hw : w ∈ ExceptionalBadPlaces N O
  · exact congrFun hsE ⟨w, hw⟩
  · by_contra h
    exact hw (hsupp h)

end PadicSections.G.LtL_XS3_C

namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LtL_XS3_B PadicSections.G.LtL_XS3_C

theorem S3_of (hLm2 : ModelExistenceStatement) (hKc2 : ValuationRingModelStatement) (hFL : GraphFlowStatement) (hM7 : M7) (hCn : ModelConstantsStatement) (hM2 : M2) (hM3 : M3) : S3 := by
  intro l _ Ω κ F _ _ _ _ b hF
  obtain ⟨p, hp, hpl, M, hRu⟩ := hLm2 l Ω κ F b hF
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨M, fun M' hLe => ?_⟩
  obtain ⟨C⟩ := nonempty_modelRefinement hM7 M M' hLe
  have hRu0 := hRu M (Set.Subset.refl _)
  have hRu' := hRu M' hLe
  obtain ⟨hnew, hinj⟩ := ModelRefinement.count hM2 hCn hKc2 hM3 C p hpl hRu0 hRu'
  refine ⟨?_, hnew, ?_⟩
  · obtain ⟨g, hg⟩ := gen_F M'
    choose g' hg' using exists_isGenus_component M'
    obtain ⟨t, ht, hE, -⟩ := kc hKc2 hM3 M' p hpl hRu' g hg g' hg'
    exact ⟨p, t, g, g', hp, hg, hg', ht, hE⟩
  · intro K s hs hO
    refine fl_zmod_eq_zero_of_vanishing M' (M.IsInheritedBadPlace M') (hM2 l Ω κ F b M').1 (hM3 l Ω κ F b M').1 hFL p ?_ K s hs hO
    intro s0 hs0 hO0
    have h0 : C.rF hM2 hCn hKc2 hM3 p hpl hRu' ⟨s0, hs0⟩ =
        C.rF hM2 hCn hKc2 hM3 p hpl hRu' ⟨0, (flG M' (hM3 l Ω κ F b M').1 (ZMod p)).zero_mem⟩ := by
      apply Subtype.ext
      show C.rho (ZMod p) s0 = C.rho (ZMod p) 0
      funext w
      unfold ModelRefinement.rho
      split_ifs with hw
      · rfl
      · rw [hO0 _ (C.old w hw)]; rfl
    exact congrArg Subtype.val (hinj h0)

end PadicSections.G.LocalCurveModels.X
