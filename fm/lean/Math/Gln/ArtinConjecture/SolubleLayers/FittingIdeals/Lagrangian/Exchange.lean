import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.Pfaffians
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Exchange

namespace ArtinSoluble.R.LagrangianExchange
open Matrix Lines Charts Setting Finset
open scoped symmDiff

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} {y : D.Pt X.toSliceRing} {Q J : Finset D.Probe}
  {A κ : Type} [CommRing A] [Field κ] [Algebra A κ] {S Z : Set (Place p)} {E : ImagQuad p}
  {ρ : MatRep D.GK (ZMod p) κ}

theorem safeAt_union (h : X.SafeAt ⊤ Q y) (hJ : (⊤ : D.Layer).Splits J)
    (hP : ∀ q ∈ J, D.Simple y q ∧ q.w ∉ primesUnderProbes Q) : X.SafeAt ⊤ (J ∪ Q) y := by
  refine ⟨h.safe, ⟨fun a ha b hb hab => ?_, fun q _ => q.split_of_isAnticyclotomic Layer.isAnticyclotomic_top⟩, h.inU,
    fun q hq => (mem_union.1 hq).elim (fun k => (hP q k).1) (h.simple q)⟩
  rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
  · exact hJ.distinct a ha b hb hab
  · exact ((hP a ha).2 ⟨b, hb, Place.prime_eq_of_mem hab ▸ Place.mem_prime_self _ _⟩).elim
  · exact ((hP b hb).2 ⟨a, ha, hab⟩).elim
  · exact h.splits.distinct a ha b hb hab

theorem dualLines (hn : D.Near y ρ) (h : ρ.Lined A E S Z (fun q : Q => q.1.toMarked) fun _ => Pi.single 0 1) :
    ρ.IsDualLines A (fun q : Q => q.1.toMarked) (fun _ => Pi.single 0 1) fun _ => Pi.single 0 1 where
  unram q g hg := D.K_fixed g (q.1.isDeep.moving.toAbsoluteGalois_eq_one_of_mem_inertia hg)
  pair q ψ := by simp [q.1.tame_τ]
  fixed q := by
    have h1 := (h.line q).vecMul_φ
    rw [sub_zero, one_smul, ← mulVec_transpose] at h1
    refine Eq.trans (congrArg (· *ᵥ Pi.single 0 1) ?_) h1
    obtain ⟨θ, η, rfl, -⟩ := hn
    rw [MatRep.twist_apply, D.V_K1 θ (by rw [coe_φ q.1.isDeep]; exact q.1.φ_mem_K1)]
    simp

variable [CA.IsCNL A] {x : D.W} {𝓕 : Filter D.Probe}

theorem eventually_sees (h𝓕 : D.Generic X.toSliceRing x 𝓕) (hy : D.MemOpenSet y) (hn : D.Near y ρ)
    (h : ρ.Lined A E S Z (fun q : Q => q.1.toMarked) fun _ => Pi.single 0 1)
    (reg : ∀ v ∈ Z, localInv ρ.lin v = ⊥) {I : Finset D.Probe} (hI : I ⊆ Q) {i : D.Probe} (hi : i ∈ Q) :
    ∀ᶠ q in 𝓕, ∃ v ∈ ρ.lineSpace A S Z (fun a : ↥(insert q Q) => a.1.toMarked) fun _ => Pi.single 0 1,
      (∀ j ≠ ⟨i, mem_insert_of_mem hi⟩, v (sel (I.subtype _) j) = 0) ∧ v (.inr ⟨q, mem_insert_self _ _⟩) ≠ 0 := by
  obtain ⟨k, hk, h0, hs⟩ := h.exists_relaxed reg (I.subtype _) ⟨i, hi⟩
  have hT := (balanced_relaxed h.bal fun q : Q => q.1.toMarked).level.toIsPrimeSet
  filter_upwards [h𝓕.detectK hy hn hT hk.1 h0, h𝓕.notMem hT] with q hq hqT
  refine ⟨_, ⟨k, ⟨MatRep.cocycles_mono ?_ hk.1, hk.2⟩, rfl⟩, ?_, ?_⟩
  · exact Set.union_subset_union_right _ (Set.iUnion_mono' fun a => ⟨⟨a, mem_insert_of_mem a.2⟩, subset_rfl⟩)
  · rintro ⟨j, hj⟩ hji
    by_cases hjQ : j ∈ Q
    · by_cases hjI : j ∈ I <;> simpa [sel, hjI] using hs ⟨j, hjQ⟩ (by simpa using hji)
    · obtain rfl := (mem_insert.1 hj).resolve_right hjQ
      simp [sel, mt (@hI _) hjQ, IsContCocycle.unr hk.1 _ (τ_mem_inertiaOff j.isDeep hqT)]
  · simpa [show inK D.K q.φ = q.φK from inK_of_mem _] using hq

theorem exchange [CharP A p] (hy : D.MemOpenSet y) (hn : D.Near y ρ)
    (reg : ∀ v ∈ S, localInv ρ.lin v = ⊥ ∧ localInv (ρ.tate A).lin v = ⊥)
    (hl : ∀ Q, X.SafeAt ⊤ Q y → ρ.Lined A E S (S \ E.P) (fun q : Q => q.1.toMarked) fun _ => Pi.single 0 1)
    {base : Finset D.Probe → Prop} (hb : ∀ Q, X.SafeAt ⊤ Q y → ∀ I ⊆ Q, (base I ↔
      ρ.galVec A S (S \ E.P) (fun q : Q => q.1.toMarked) (fun _ => Pi.single 0 1) (sel (I.subtype _)) ≠ 0)) :
    Exchange (X.SafeAt ⊤ · y) base := by
  obtain ⟨x, 𝓕, h𝓕, hsim⟩ := hy.exists_generic
  have new (Q : Finset D.Probe) : ∀ᶠ q in 𝓕, D.Simple y q ∧ q.w ∉ primesUnderProbes Q :=
    hsim.and (h𝓕.notMem ((D.isPrimeSet_primesUnderProbes Q).mono D.setting_le_conjugationFixedField))
  refine ⟨fun Q hQ => ?_, fun Q hQ => ?_⟩ <;> have l := hl Q hQ
  · obtain ⟨J, h1, h2, -, h3⟩ := h𝓕.exists_galVec_ne_zero hy hsim (new Q) hn l.rep l.bal
      (fun v hv => (reg v hv.1).1) fun v hv => (reg v hv.1).2
    refine ⟨_, subset_union_right, safeAt_union hQ h1 h2, J, subset_union_left, ?_⟩
    rwa [hb J ⟨hQ.safe, h1, hy, fun q hq => (h2 q hq).1⟩ J subset_rfl,
      show J.subtype (· ∈ J) = Finset.univ by ext; simp]
  · obtain ⟨q, hq, H⟩ := h𝓕.exists <| (new Q).and <| Filter.eventually_all.2 fun a : Q.powerset × Q =>
      (eventually_sees h𝓕 hy hn l (fun v hv => (reg v hv.1).1) (mem_powerset.1 a.1.2) a.2.2).and
      (eventually_sees h𝓕 hy (hn.tate A) (l.tate (dualLines hn l)) (fun v hv => (reg v hv.1).2)
        (mem_powerset.1 a.1.2) a.2.2)
    have hqQ : q ∉ Q := fun h => hq.2 ⟨q, h, Place.mem_prime_self _ _⟩
    have ok : X.SafeAt ⊤ (insert q Q) y := safeAt_union (J := {q}) hQ
      ⟨by simp, fun q _ => q.split_of_isAnticyclotomic Layer.isAnticyclotomic_top⟩ (by simpa using hq)
    refine ⟨q, hqQ, ok, fun I hI i hi h1 h2 => ?_⟩
    have hs : I ∆ {i} ⊆ Q := symmDiff_subset_union.trans (union_subset hI (by simpa))
    rw [hb _ ok _ (hI.trans (subset_insert _ _))] at h1
    rw [hb _ ok _ (hs.trans (subset_insert _ _)), not_not] at h2
    rw [hb _ ok _ (insert_subset_insert _ hs)]
    have e1 : (I ∆ {i}).subtype (· ∈ insert q Q) = I.subtype _ ∆ {⟨i, mem_insert_of_mem hi⟩} := by
      ext ⟨a, ha⟩; simp [mem_symmDiff]
    have e2 : (insert q (I ∆ {i})).subtype (· ∈ insert q Q) =
        I.subtype _ ∆ {⟨i, mem_insert_of_mem hi⟩, ⟨q, mem_insert_self _ _⟩} := by
      ext ⟨a, ha⟩; simp [mem_symmDiff]
      clear * - hI hi hqQ; grind
    rw [e1] at h2
    rw [e2]
    specialize H (⟨I, mem_powerset.2 hI⟩, ⟨i, hi⟩)
    exact (hl _ ok).exchange (dualLines hn (hl _ ok)) (by simpa using ne_of_mem_of_not_mem hi hqQ)
      (by simpa using mt (@hI _) hqQ) h1 h2 H.1 H.2

end ArtinSoluble.R.LagrangianExchange
