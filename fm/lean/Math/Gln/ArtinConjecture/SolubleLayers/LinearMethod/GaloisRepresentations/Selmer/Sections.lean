import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Selmer.StalkDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerLift.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.BundleFamily
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Selmer.SectionsCover
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Main
noncomputable section
namespace ArtinSoluble.L.Rep
open R Bundle
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : Slice D} [X.Principal] (Y : SelmerModules X) {y : D.Pt X.toSliceRing}
  {L : D.Layer} {Q Q' : Finset D.Probe}

theorem exists_cover (hy : D.MemOpenSet y) (h : (y.asIdeal.comap (algebraMap X.Λbar _)).height ≤ 1) :
    ∃ (K : D.Cover X.toSliceRing 5) (i : _), K.f i ∉ y.asIdeal :=
  (Sect.exists_cover hy le_rfl).imp fun _ h => ⟨0, h 0⟩

variable (y) in
abbrev denoms : Submonoid (Iwasawa X.Λ D.Γ) := (y.asIdeal.comap (X.reduction D.Γ).π).primeCompl

theorem Sect.split_enlarge (w : Bool) (hL : L.Admissible X.n) (hQ : L.Sufficient y Q) :
    Q ⊆ Q' → (∀ q ∈ Q', D.Simple y q) → L.Splits Q' → (Y.W w).EnlargeOn L.sub Q Q' (denoms y) := fun h hq hs => by
  obtain ⟨B, hB⟩ := hL
  have k := hQ.of_le hB.le
  obtain ⟨Z, a⟩ := Y.atlas w ⟨hB.bottom.isAnticyclotomic.safe, k.splits, k.inU, k.simple⟩ hB.bottom.isAnticyclotomic (.inl hB.bottom.clean) k
  exact a.enlargeOn h hq ⟨hB.le, hs, fun w hw => hB.unram w fun h => hw (.inl h)⟩

theorem Sect.stalk_enlarge {O ℭ P G ι : Type} [CommRing O] [CommRing ℭ] [Algebra O ℭ] [Group G] [Preorder ι] {u : O}
    {A B : Cplx ℭ G ι} {loc : A.Hom B} {a : ι} {W Z : R.Bundle u P G} {N Q Q' T} (le : Z ≤ W) (h : W.EnlargeOn N Q Q' T)
    (k : Z.EnlargeOn N Q Q' T) : Stalk loc a W Z N Q T ↔ Stalk loc a W Z N Q' T := by
  constructor <;> refine fun H E _ _ _ _ m hE => ⟨(H E m hE).1, (H E m hE).2.1, fun v hv s => ?_⟩
  · obtain ⟨x, d, e, r⟩ := (H E m hE).2.2 _ (h.mem_cut hE hv fun q _ => s q) (by simp [cut, s])
    refine ⟨x, d, fun g σ a => e g σ (by rw [← cut_act, ← cut_push σ.map_zero, a]), fun E' _ _ _ _ hE' φ => ?_⟩
    have s' : ∀ q ∉ Q, ∀ g, Bundle.push φ v (.inl q) g = 0 := by simp [s]
    have r := r E' hE' φ
    rw [← cut_push φ.map_zero] at r
    exact ⟨fun L l c => h.eq_zero hE' (hv.push (φ.restrictScalars O)) s' (r.1 L l c), fun c => r.2 (k.mem_cut hE' c s')⟩
  · obtain ⟨x, d, e, r⟩ := (H E m hE).2.2 _ (h.extend_mem hE hv) fun q g => (h.extend_inl hE hv q g).trans (s q g)
    refine ⟨x, d, fun g σ a => e g σ ?_, fun E' _ _ _ _ hE' φ => ⟨fun L l c => ?_, fun c => (r E' hE' φ).2 ?_⟩⟩
    · rw [← h.extend_act hE hv]
      exact (h.extend_push hE h hE le_rfl le_rfl (σ.restrictScalars O) (hv.act g)).symm.trans (congrArg _ a)
    · rw [← h.cut_extend hE hv, ← cut_push φ.map_zero, (r E' hE' φ).1 L l c, cut_zero]
    · exact (congrArg _ ((k.extend_push hE' h hE' le le_rfl .id c).symm.trans
        (h.extend_push hE h hE' le_rfl le_rfl (φ.restrictScalars O) hv))).mp (k.extend_mem hE' c)

theorem SelmerModules.stalk_congr {ℭ ι : Type} [CommRing ℭ] [Algebra (Iwasawa X.Λ D.Γ) ℭ] [Preorder ι] {A B : Cplx ℭ D.GK ι}
    {loc : A.Hom B} {a : ι} (hL : L.Admissible X.n) (hQ : L.Sufficient y Q) (hQ' : L.Sufficient y Q')
    (h : Stalk loc a (Y.W true) (Y.W false) L.sub Q (denoms y)) : Stalk loc a (Y.W true) (Y.W false) L.sub Q' (denoms y) := by
  wlog hd : ∀ q ∈ Q', q.w ∉ Setting.primesUnderProbes Q generalizing Q Q'
  · obtain ⟨Q'', h'', hd⟩ := hQ.inU.exists_sufficient L
      (((D.isPrimeSet_primesUnderProbes Q).union (D.isPrimeSet_primesUnderProbes Q')).mono D.setting_le_conjugationFixedField)
    exact this h'' hQ' (this hQ h'' h fun q hq e => (hd q hq).1 (.inl e)) fun q hq ⟨q', a, e⟩ =>
      (hd q' a).1 (.inr ⟨q, hq, Place.prime_eq_of_mem e ▸ Place.mem_prime_self _ _⟩)
  have e (w) {P} (k : L.Sufficient y P) (s) := Sect.split_enlarge Y w hL k s (Finset.forall_mem_union.2 ⟨hQ.simple, hQ'.simple⟩)
    (R.Divides.splits_union hQ.splits hQ'.splits hd)
  have le : Y.W false ≤ Y.W true := Family.bundle_mono fun L Q v hv => ⟨hv.1, Y.le L Q hv.2.1, hv.2.2⟩
  rwa [Sect.stalk_enlarge le (e _ hQ' Finset.subset_union_right) (e _ hQ' Finset.subset_union_right),
    ← Sect.stalk_enlarge le (e _ hQ Finset.subset_union_left) (e _ hQ Finset.subset_union_left)]

variable {C E : Type} [CommRing C] [Algebra (Iwasawa X.Λ D.Γ) C] [AddCommGroup E] [Module C E] [Module (Iwasawa X.Λ D.Γ) E]
  [IsScalarTower (Iwasawa X.Λ D.Γ) C E]

def eqSec (η : D.GK →* Cˣ) (φ : (Q → C) →ₗ[C] E) : D.Probe ⊕ D.Probe → D.GK → E :=
  Sum.elim 0 fun q g => (η g : C) • φ fun i => if i.1 = q then 1 else 0

theorem SelmerModules.mem_eqSec (w : Bool) (hL : L.Admissible X.n) (hQ : L.Sufficient y Q) {m : ℕ}
    (hE : Lives (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u) m (denoms y) E) {η : D.GK →* Cˣ} (hη : ∀ g ∈ L.sub, η g = 1)
    {φ : (Q → C) →ₗ[C] E} (h : Y.rels w L Q m η ≤ LinearMap.ker φ) : (Y.W w).Mem L.sub Q (eqSec η φ) := by
  let _ := Fintype.ofFinite (D.GK ⧸ L.sub)
  refine R.Divides.mem_of_annihilates (Sect.split_enlarge Y w hL hQ subset_rfl hQ.simple hQ.splits).split hE ⟨?_, ?_⟩ fun x hx => ?_
  · rintro (q | q) hq g
    · rfl
    have (i : Q) : i.1 ≠ q := fun e => hq (by simp [← e])
    simp [eqSec, this, ← Pi.zero_def]
  · rintro (q | q) g n hn <;> simp [eqSec, hη n hn]
  have : φ _ = 0 := h (Submodule.subset_span ⟨x, hx, rfl⟩)
  rw [← this, φ.pi_apply_eq_sum_univ]
  simp [eqSec, Finset.sum_smul, eq_comm]

end ArtinSoluble.L.Rep
