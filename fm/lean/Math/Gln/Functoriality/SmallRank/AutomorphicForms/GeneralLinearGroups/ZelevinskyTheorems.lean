import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalStatements
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.ModelComparison.CuspidalTransport
open NumberField Matrix Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer hiding IndS dualP
open WeilDeligneTheory hiding shift
open SymmetricPowerDeduction.Loc
open Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
open Red Ld
open CM (good_iso)
namespace Lt
def SegmentPoints {α : Type} (a : α) (s : ℝ) (k : ℕ) : Set (α × ℝ) := {p | ∃ i : ℕ, i ≤ k ∧ p = (a, s + i)}
def SegmentPrecedes₃ {α : Type} (a : α) (s : ℝ) (k : ℕ) (b : α) (s' : ℝ) (k' : ℕ) : Prop :=
  a = b ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k + 1 ∧ s' = s + j ∧ k + 1 < j + (k' + 1)
section
variable {α : Type} {a b c : α} {s s' u : ℝ} {k k' l : ℕ}
theorem add_mem_segmentPoints_iff {i : ℕ} : (a, s + i) ∈ SegmentPoints a s k ↔ i ≤ k :=
  ⟨fun ⟨j, h, e⟩ => by simp at e; omega, fun h => ⟨i, h, rfl⟩⟩
theorem mem_Iv' {i j : ℕ} : (a, s + i) ∈ SegmentPoints a (s + j) k ↔ j ≤ i ∧ i ≤ j + k := ⟨fun ⟨m, h, e⟩ => by
  have : (i : ℝ) = (j + m : ℕ) := by simp at e; push_cast; linarith
  have := Nat.cast_injective this
  omega, fun h => ⟨i - j, by omega, by rw [Nat.cast_sub h.1]; simp⟩⟩
theorem segmentPoints_linked_of_precedes (h : SegmentPrecedes₃ a s k b s' k') : ¬ SegmentPoints a s k ⊆ SegmentPoints b s' k' ∧ ¬ SegmentPoints b s' k' ⊆ SegmentPoints a s k ∧
    ∃ l, SegmentPoints a s l = SegmentPoints a s k ∪ SegmentPoints b s' k' := by
  obtain ⟨rfl, j, h1, h2, rfl, h3⟩ := h
  refine ⟨fun h => ?_, fun h => ?_, j + k', Set.ext fun p => ⟨?_, ?_⟩⟩
  · have := mem_Iv'.1 (h (add_mem_segmentPoints_iff.2 k.zero_le)); omega
  · have := add_mem_segmentPoints_iff.1 (h ((mem_Iv' (i := j + k')).2 (by omega))); omega
  · rintro ⟨i, hi, rfl⟩
    rw [Set.mem_union, add_mem_segmentPoints_iff, mem_Iv']; omega
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    exacts [⟨i, by omega, rfl⟩, ⟨j + i, by omega, by simp [add_assoc]⟩]
theorem of_start (h1 : ¬ SegmentPoints a s k ⊆ SegmentPoints b s' k') (h2 : ¬ SegmentPoints b s' k' ⊆ SegmentPoints a s k)
    (e : SegmentPoints c u l = SegmentPoints a s k ∪ SegmentPoints b s' k') (m : (c, u + (0 : ℕ)) ∈ SegmentPoints a s k) : SegmentPrecedes₃ a s k b s' k' := by
  obtain ⟨i, -, m⟩ := m
  obtain ⟨p, -, hp⟩ := e.ge (.inl (add_mem_segmentPoints_iff.2 k.zero_le))
  obtain ⟨j, -, hj⟩ := e.ge (.inr (add_mem_segmentPoints_iff.2 k'.zero_le))
  simp only [Prod.mk.injEq, Nat.cast_zero, add_zero] at m hp hj
  obtain ⟨rfl, m⟩ := m
  obtain ⟨rfl, rfl⟩ := hj
  obtain rfl : u = s := by linarith [hp.2, Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) p]
  have A : k < j + k' := lt_of_not_ge fun h => h2 fun _ ⟨i, hi, e⟩ => ⟨j + i, by omega, by simp [e, add_assoc]⟩
  have B : 1 ≤ j := Nat.pos_of_ne_zero fun h => h1 fun _ ⟨i, hi, e⟩ => e ▸ mem_Iv'.2 (by omega)
  have C := add_mem_segmentPoints_iff.1 (e.ge (.inr ((mem_Iv' (i := j + k')).2 (by omega))))
  have D := e.le ((add_mem_segmentPoints_iff (i := k + 1)).2 (by omega))
  rw [Set.mem_union, add_mem_segmentPoints_iff, mem_Iv'] at D
  exact ⟨rfl, j, B, by omega, rfl, by omega⟩
end
variable {x : Pt} {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (W : WeilGroupTheorems) (P : LocalLanglandsGL)
theorem prec_iff {a b : IrrF x × ℝ} : ZelevinskySegmentPrecedes (l := locOf x) a b ↔
    SegmentPrecedes₃ a.1.1 (a.2 - a.1.2 / 2) a.1.2 b.1.1 (b.2 - b.1.2 / 2) b.1.2 := by
  simp [ZelevinskySegmentPrecedes, SegmentPrecedes₃, locOf]
theorem good_fin {ρ : Rp (GLv ι x.v)} (g : (reindexToFin ρ).Good) : ρ.Good :=
  good_iso (ρ' := reidx (Fintype.equivFin ι) (reindexToFin ρ)) ⟨LinearEquiv.refl _ _, fun h y => by
    show ρ.π h y = ρ.π (rx (Fintype.equivFin ι).symm (rx (Fintype.equivFin ι) h)) y
    exact congrArg (ρ.π · y) (rx_rx_symm (Fintype.equivFin ι).symm h).symm⟩ (good_reidx (Fintype.equivFin ι) g)
theorem exists_isLocalCentralCharacter {ρ : Rp (GLv ι x.v)} (g : ρ.Good) : ∃ ω, IsLocalCentralCharacter ρ ω := by
  choose c hc using ex_cc g
  have := g.2.1
  have i := smul_left_injective ℂ (one_ne_zero (α := Module.End ℂ ρ.Y))
  exact ⟨MonoidHom.toHomUnits ⟨⟨c, i (by simp [← hc])⟩, fun a b => i (by
    simp only [← hc, map_mul]; simp [hc, smul_smul, mul_comm])⟩, hc⟩
include P
theorem seg_rec {σ : Rp (GLv (Fin m) x.v)} {k} {Δ : Rp (GLv (Fin n) x.v)} {a t} (h : IsSeg σ k Δ)
    (e : rec' x _ σ = {((a, 0), t)}) : rec' x _ Δ = {((a, k), t)} := by
  obtain ⟨s, g, β, π, d, f, q⟩ := h
  obtain ⟨b, -⟩ := β.surj ⟨0, by omega⟩
  rw [(isRec P x).seg n β π a t Δ b.pos (fun i => by
    obtain ⟨f, hf⟩ := f i; rw [hf]; exact ⟨good_reidx _ s.2.1, (rec_reidx P _ s.2.1).trans e⟩) g q, d]; rfl
theorem sc_rec (Δ : Sg x.v) : ∃ a t, rec' x _ Δ.σ = {((a, 0), t)} :=
  ((isRec P x).sc _ _ ⟨⟨0, Δ.sc.1⟩⟩ Δ.sc.2.1).1 Δ.sc.2.2
include W
theorem exists_segment_with_parameter (a t k) : ∃ Δ : Sg x.v, Δ.k = k ∧ Δ.m = (locOf x).dim (a, 0) ∧ rec' x _ Δ.σ = {((a, 0), t)} := by
  obtain ⟨σ, g, e⟩ := (isRec P x).surj (Fin ((locOf x).dim (a, 0))) {((a, 0), t)} (by simp [parameterDim])
  have := (W.laws x).dim_pos (a, 0)
  exact ⟨⟨_, σ, k, this, g, ((isRec P x).sc _ σ ⟨⟨0, this⟩⟩ g).2 ⟨a, t, e⟩⟩, rfl, rfl, e⟩
theorem seg_ex {ρ : Rp (GLv ι x.v)} (g : ρ.Good) {a : IrrF x × ℝ} (e : rec' x _ ρ = {a}) :
    ∃ Δ : Sg x.v, IsSeg Δ.σ Δ.k (reindexToFin ρ) ∧ Δ.k = a.1.2 ∧ rec' x _ Δ.σ = {((a.1.1, 0), a.2)} := by
  obtain ⟨⟨a, k⟩, t⟩ := a
  have R := isRec P x
  obtain ⟨β, u, e1, c, -⟩ := AutomorphicComparison.exists_blocks (n := Fintype.card ι) (Multiset.replicate (k + 1) ())
    (fun _ => (locOf x).dim (a, 0)) (fun _ => 0) (fun _ _ => (W.laws x).dim_pos _) (by
      rw [← R.dim _ ρ g, e]; simp [parameterDim, locOf, mul_comm]; ring)
  have hr : β.r = k + 1 := by simpa using (congrArg Multiset.card e1).symm
  obtain ⟨Δ, rfl, d, h⟩ := exists_segment_with_parameter W P a t k
  let f := fun i => Fintype.equivFinOfCardEq ((c i).trans d.symm)
  obtain ⟨τ, gτ, q⟩ := ex_quo (π := fun i => reidx (f i) Δ.σ) (z := fun i => -rhoB β.r i)
    fun i => good_reidx _ Δ.sc.2.1
  have k1 : ∀ τ, Rp.Good τ → Quo _ τ → IsSeg Δ.σ Δ.k τ := fun τ g q => ⟨Δ.sc, g, β, _, hr, fun i => ⟨f i, rfl⟩, q⟩
  have g' := good_reidx (Fintype.equivFin ι).symm g
  exact ⟨Δ, k1 _ g' (quo_iso q (R.inj _ _ _ gτ g' ((seg_rec P (k1 _ gτ q) h).trans
    ((rec_reidx P _ g).trans e).symm))), rfl, h⟩
theorem expo {σ : Rp (GLv (Fin n) x.v)} (g : σ.Good) {a t} (e : rec' x _ σ = {((a, 0), t)}) : HasCentralExponent₄ σ t := fun ω c z => by
  have R := isRec P x
  obtain ⟨w, rfl⟩ := W.rc.surj x z
  obtain ⟨d, ρ, s, -, b, hρ⟩ := a.2
  have hd : n = d := by
    have := (IsSmoothCharacterBounded.one (b := False) ⟨ρ, s, False.elim, hρ⟩)
    simpa [e, parameterDim, locOf, this] using (R.dim _ σ g).symm
  rw [← R.cc _ σ ω d _ g c (s.tw weil t) (by simp [e, character_twist_weilNormHom, chP, seg, hρ]) w, twistRep_apply₅, det_smul, norm_mul,
    det_bdd b, norm_pow, SymplecticTransfer.norm_of_val _ (W.rc.val x w), q_eq, show weilNormHom weil x t w = nrm x.k x.P t w from rfl,
    norm_nrm weil, mul_one, ← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_mul (Nat.cast_nonneg _), hd]
  simp only [Fintype.card_fin, Complex.ofReal_re]; congr 1; ring
theorem mem_iff {Δ : Sg x.v} {a t} (e : rec' x _ Δ.σ = {((a, 0), t)}) {d} {τ : Rp (GLv (Fin d) x.v)} :
    Δ.Mem d τ ↔ τ.Good ∧ ∃ p ∈ SegmentPoints a (t - Δ.k / 2) Δ.k, rec' x _ τ = {((p.1, 0), p.2)} := by
  have g := fun z => good_tw Δ.sc.2.1 z
  have k : ∀ i : ℕ, rec' x _ (Δ.σ.tw (i - Δ.k / 2)) = {((a, 0), t - Δ.k / 2 + i)} := fun i => by
    rw [rec_tw W P Δ.sc.2.1, e, show (i - Δ.k / 2 : ℂ) = ((i - Δ.k / 2 : ℝ) : ℂ) by simp, twistParameter_singleton, tw1,
      Complex.ofReal_im, Complex.ofReal_re, twistIrr_zero]
    congr 2; ring
  constructor
  · rintro ⟨f, i, hi, h⟩
    exact ⟨good_iso (RIso.symm h) (good_reidx f (g _)), _, ⟨i, hi, rfl⟩,
      (rec_iso P (good_reidx f (g _)) h).symm.trans ((rec_reidx P f (g _)).trans (k i))⟩
  · rintro ⟨h, _, ⟨i, hi, rfl⟩, r⟩
    let f := Fintype.equivOfCardEq (((isRec P x).dim _ _ h).symm.trans
      ((congrArg parameterDim (r.trans (k i).symm)).trans ((isRec P x).dim _ _ (g _))))
    exact ⟨f, i, hi, (isRec P x).inj _ _ _ (good_reidx f (g _)) h ((rec_reidx P f (g _)).trans ((k i).trans r.symm))⟩
theorem sub_iff {Δ Δ' Δ'' : Sg x.v} {a t a' t' a'' t''} (e : rec' x _ Δ.σ = {((a, 0), t)})
    (e' : rec' x _ Δ'.σ = {((a', 0), t')}) (e'' : rec' x _ Δ''.σ = {((a'', 0), t'')}) :
    (∀ d τ, Δ''.Mem d τ → Δ.Mem d τ ∨ Δ'.Mem d τ) ↔
      SegmentPoints a'' (t'' - Δ''.k / 2) Δ''.k ⊆ SegmentPoints a (t - Δ.k / 2) Δ.k ∪ SegmentPoints a' (t' - Δ'.k / 2) Δ'.k := by
  simp only [mem_iff W P e, mem_iff W P e', mem_iff W P e'']
  refine ⟨fun h p hp => ?_, fun h d τ ⟨g, p, hp, r⟩ => (h hp).imp (⟨g, p, ·, r⟩) (⟨g, p, ·, r⟩)⟩
  obtain ⟨D, -, -, r⟩ := exists_segment_with_parameter W P p.1 p.2 0
  have k : ∀ q : BoundedIrreducibleWeilCharacter x.k x.P × ℝ, rec' x _ D.σ = {((q.1, 0), q.2)} → q = p := fun q h => by
    have := Multiset.singleton_inj.1 (h.symm.trans r)
    simp only [Prod.mk.injEq, and_true] at this
    exact Prod.ext this.1 this.2
  exact (h _ _ ⟨D.sc.2.1, p, hp, r⟩).imp (fun ⟨_, q, hq, s⟩ => k q s ▸ hq) fun ⟨_, q, hq, s⟩ => k q s ▸ hq
theorem linked_iff {Δ Δ' : Sg x.v} {a b : IrrF x × ℝ} (k : Δ.k = a.1.2 ∧ rec' x _ Δ.σ = {((a.1.1, 0), a.2)})
    (k' : Δ'.k = b.1.2 ∧ rec' x _ Δ'.σ = {((b.1.1, 0), b.2)}) :
    Δ.Linked Δ' ↔ ZelevinskySegmentPrecedes (l := locOf x) a b ∨ ZelevinskySegmentPrecedes (l := locOf x) b a := by
  have s : ∀ {D D' : Sg x.v} {a t a' t'}, rec' x _ D.σ = {((a, 0), t)} → rec' x _ D'.σ = {((a', 0), t')} →
      (D.Sub D' ↔ SegmentPoints a (t - D.k / 2) D.k ⊆ SegmentPoints a' (t' - D'.k / 2) D'.k) := fun e e' => by
    simpa [Sg.Sub] using sub_iff W P e' e' e
  have u : ∀ {D : Sg x.v} {c t}, rec' x _ D.σ = {((c, 0), t)} → ((∀ d τ, D.Mem d τ ↔ Δ.Mem d τ ∨ Δ'.Mem d τ) ↔
      SegmentPoints c (t - D.k / 2) D.k = SegmentPoints a.1.1 (a.2 - Δ.k / 2) Δ.k ∪ SegmentPoints b.1.1 (b.2 - Δ'.k / 2) Δ'.k) := fun e => by
    rw [Set.Subset.antisymm_iff, Set.union_subset_iff, ← sub_iff W P k.2 k'.2 e, ← s k.2 e, ← s k'.2 e]
    exact ⟨fun h => ⟨fun d τ => (h d τ).1, fun d τ m => (h d τ).2 (.inl m), fun d τ m => (h d τ).2 (.inr m)⟩,
      fun h d τ => ⟨h.1 d τ, fun m => m.elim (h.2.1 d τ) (h.2.2 d τ)⟩⟩
  have v : ∀ c t l, SegmentPoints c t l = SegmentPoints a.1.1 (a.2 - Δ.k / 2) Δ.k ∪ SegmentPoints b.1.1 (b.2 - Δ'.k / 2) Δ'.k →
      ∃ D : Sg x.v, ∀ d τ, D.Mem d τ ↔ Δ.Mem d τ ∨ Δ'.Mem d τ := fun c t l h => by
    obtain ⟨D, rfl, -, r⟩ := exists_segment_with_parameter W P c (t + l / 2) l
    exact ⟨D, (u r).2 (by simpa using h)⟩
  rw [Sg.Linked, s k.2 k'.2, s k'.2 k.2, prec_iff, prec_iff, ← k.1, ← k'.1]
  constructor
  · rintro ⟨h1, h2, D, h⟩
    obtain ⟨c, t, r⟩ := sc_rec P D
    have h := (u r).1 h
    exact (h.le (add_mem_segmentPoints_iff.2 (Nat.zero_le _))).imp (of_start h1 h2 h) (of_start h2 h1 (h.trans (Set.union_comm _ _)))
  · rintro (h | h) <;> obtain ⟨h1, h2, l, h3⟩ := segmentPoints_linked_of_precedes h
    exacts [⟨h1, h2, v _ _ _ h3⟩, ⟨h2, h1, v _ _ _ (h3.trans (Set.union_comm _ _))⟩]
theorem not_linked_iff_unlinked {r} {Δ : Fin r → Sg x.v} {a : Fin r → IrrF x × ℝ}
    (k : ∀ i, (Δ i).k = (a i).1.2 ∧ rec' x _ (Δ i).σ = {(((a i).1.1, 0), (a i).2)}) :
    (∀ i j, ¬ (Δ i).Linked (Δ j)) ↔ Unlinked (l := locOf x) (∑ i, {a i}) := by
  simp only [linked_iff W P (k _) (k _), Unlinked, AutomorphicComparison.sum_sing, Multiset.forall_mem_map_iff, Finset.mem_val,
    Finset.mem_univ, true_imp_iff, not_or]
  exact ⟨fun h i j => (h i j).1, fun h i j => ⟨h i j, h j i⟩⟩
end Lt
open Lt
theorem zelevinskySegmentProducts_of_genericity (W : WeilGroupTheorems) (P : LocalLanglandsGL) (Z : SegmentProductGenericity) : ZelevinskySegmentProducts := fun x n β π =>
  ⟨fun _ _ h => ex_quo fun i => (h i).1, fun a h _ => ⟨ex_quo fun i => (h i).1, by
    choose Δ s k using fun i => Lt.seg_ex W P (h i).1 (h i).2
    rw [(Z x n β π Δ s).2, not_linked_iff_unlinked W P k]⟩⟩
theorem zelevinskySquareIntegrable_of_classification (W : WeilGroupTheorems) (P : LocalLanglandsGL) (Z : ZelevinskyDiscreteSeriesSegmentClassification) : ZelevinskySquareIntegrable := fun x ι _ _ ρ ne g => by
  rw [Z x ι ρ ne g]
  constructor
  · rintro ⟨Δ, s, u⟩
    obtain ⟨a, t, r⟩ := Lt.sc_rec P Δ
    obtain ⟨ω, c⟩ := exists_isLocalCentralCharacter Δ.sc.2.1
    obtain ⟨z, z0, z1⟩ : ∃ z : x.K, 0 < ‖z‖ ∧ ‖z‖ < 1 := NormedField.exists_norm_lt_one _
    have := (Lt.expo W P Δ.sc.2.1 r ω c (Units.mk0 z (norm_pos_iff.1 z0))).symm.trans
      ((u ω c _).trans (Real.rpow_zero ‖z‖).symm)
    obtain rfl : t = 0 := by simpa [Δ.sc.1.ne'] using (Real.rpow_right_inj z0 z1.ne).1 this
    exact ⟨_, (rec_reidx P _ g).symm.trans (Lt.seg_rec P s r)⟩
  · rintro ⟨a, e⟩
    obtain ⟨Δ, s, -, r⟩ := Lt.seg_ex W P g e
    exact ⟨Δ, s, fun ω c z => by simpa using Lt.expo W P Δ.sc.2.1 r ω c z⟩
theorem zelevinskyGenericUnlinked_of_genericity (W : WeilGroupTheorems) (P : LocalLanglandsGL) (Z : SegmentProductGenericity) (Z' : GenericEqUnlinkedSegmentProduct) : ZelevinskyGenericUnlinked := fun x n ρ ψ g gp => by
  have R := isRec P x
  have np : ∀ {r} {a : Fin r → IrrF x × ℝ}, Unlinked (l := locOf x) (∑ i, {a i}) → ∀ i j, i < j →
      ¬ ZelevinskySegmentPrecedes (l := locOf x) (a i) (a j) := fun u i j _ => u _ (by simp) _ (by simp)
  constructor
  · intro w
    rcases n.eq_zero_or_pos with rfl | hn
    · intro a ha
      have := (W.laws x).dim_pos a.1
      have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem (fun a => (locOf x).dim a.1) ha)
      have := R.dim _ ρ g
      simp only [parameterDim, Fintype.card_fin] at this
      omega
    obtain ⟨β, π, Δ, s, u, e, he⟩ := Z' x n ρ ψ hn g gp w
    choose a t r using fun i => Lt.sc_rec P (Δ i)
    have u := (not_linked_iff_unlinked W P (a := fun i => ((a i, (Δ i).k), t i)) fun i => ⟨rfl, r i⟩).1 u
    have gi := fun i => good_fin (s i).2.1
    rwa [R.lang n β π _ ρ (fun i => ⟨gi i, (rec_reidx P _ (gi i)).symm.trans (Lt.seg_rec P (s i) (r i))⟩) (np u) g
      (AutomorphicComparison.quo_of _ e.toLinearMap e.surjective he)]
  · intro u
    obtain ⟨β, a, π, e, h, -⟩ := Red.std W P ((R.dim _ ρ g).trans (Fintype.card_fin n))
    choose Δ s k using fun i => Lt.seg_ex W P (h i).1 (h i).2
    rw [e] at u
    obtain ⟨w, i⟩ := Z x n β π Δ s
    have i := i.2 ((not_linked_iff_unlinked W P k).2 u)
    have gi : (parabolicProduct β π).Good := AutomorphicComparison.good_sub _ (fun f hf => (mem_I.1 hf).1) i.1 i.2
    exact gen_iso (R.inj _ _ _ gi g ((R.lang n β π a _ h (np u) gi (AutomorphicComparison.quo_self _)).trans e.symm))
      (gen_iff.2 (w ψ gp))
end AutomorphicRepresentationsGL
