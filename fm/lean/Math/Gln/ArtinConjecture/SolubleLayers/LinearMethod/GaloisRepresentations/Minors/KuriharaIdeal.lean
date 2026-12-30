import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Minors.SimplePrimes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Minors.SerreCondition
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.PrincipalRing
namespace ArtinSoluble.L.Rep.Minors
open R hiding Setting
open IsLocalRing Iwasawa System
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D.toR} [X.Principal] {S S₀ : Set (Place p)}

theorem kurihara_mem {K : LimitField p} {A B ι : Type} [CommRing A] [CommRing B] [PComplete p A] [Fintype ι] [DecidableEq ι]
    {θ : System K.toSubgroup A} {Q : ι → Marked p} {f : _ →+* B} (t : θ.Through S Q f) (h : θ.NormRel S₀) (le : S₀ ⊆ S) {q : Marked p}
    (hq : q.IsDeep K) (hw : q.w ∈ S \ S₀) {I : Ideal _} (h1 : of A (cl K S q.τ) - 1 ∈ I) (h2 : θ.euler S q.w q.φ ∈ I) (J) :
    θ.kurihara S Q f J ∈ I.map f := by
  have z {a} (h : a ∈ I) : (Ideal.Quotient.mk (I.map f)).comp f a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ h)
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← t.kurihara_map, ← zero_dvd_iff, ← z h2]
  refine (t.map _).dvd_kurihara hq hw.1 (δ := 1) (by simpa [sub_eq_zero] using z h1) (fun T hT k _ => ?_) J
  have hU := isLevel_sdiff (Q := fun _ : Unit => q) h.level hT (le.trans k) (fun _ => hw.2) {()}
  have e := (h.mono hU (subset_sdiff (Q := fun _ : Unit => q) h.level (le.trans k) (fun _ => hw.2) {()})).lower_eq' (w := q.w)
    (by simp [Place.mem_prime_self]) hq.isFrob Set.diff_subset (by
      rw [Finset.set_biUnion_singleton, Set.diff_union_of_subset (prime_subset hT.stable (k hw.1))])
  obtain ⟨y, hy⟩ := lower_surjective (A := A) hT hU Set.diff_subset (θ.meas _)
  have := ker_lower_le (A := A) (Q := fun _ : Unit => q) hT (fun _ => hq) {()} hU (x := θ.meas T - θ.euler T q.w q.φ * y) (by
    rw [RingHom.sub_mem_ker_iff, e, map_mul, hy, lower_euler])
  exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right y _ (Ideal.subset_span (.inr rfl)))).1
    (augIdeal_le.2 (by rintro _ ⟨_, _, rfl⟩; exact Ideal.subset_span (by simp)) this)

theorem exists_maximal {A B : Type} [CommRing A] [CommRing B] [PComplete p A] [IsNoetherianRing B] {θ : System D.K.toSubgroup A}
    {f : _ →+* B} {C : D.Probe → Prop}
    (th : ∀ {Q}, (⊤ : D.Layer).Splits Q → (∀ q ∈ Q, C q) → θ.Through S (fun q : Q => q.1.toMarked) f) :
    ∃ Q₀, (⊤ : D.Layer).Splits Q₀ ∧ (∀ q ∈ Q₀, C q) ∧ ∀ {Q J}, Q₀ ⊆ Q → (⊤ : D.Layer).Splits Q → (∀ q ∈ Q, C q) →
      (⊤ : D.Layer).Splits J → (∀ q ∈ J, q.w ∉ R.Setting.primesUnderProbes Q₀ ∧ C q) →
      ∀ I, θ.kurihara S (fun q : J => q.1.toMarked) f I ∈ Ideal.span (.range (θ.kurihara S (fun q : Q => q.1.toMarked) f)) := by
  let N (Q : Finset D.Probe) := Ideal.span (.range (θ.kurihara S (fun q : Q => q.1.toMarked) f))
  have mono {J Q} (le : J ⊆ Q) (a : (⊤ : D.Layer).Splits Q) (b : ∀ q ∈ Q, C q) : N J ≤ N Q :=
    Ideal.span_mono (Set.range_subset_iff.2 fun I => ⟨_, ((th a b).kurihara_comp (Subtype.impEmbedding _ _ le) I).symm⟩)
  obtain ⟨Q₀, ⟨h1, h2⟩, max⟩ := exists_maximalFor_of_wellFoundedGT (fun Q => (⊤ : D.Layer).Splits Q ∧ ∀ q ∈ Q, C q) N
    ⟨∅, ⟨by simp, by simp⟩, by simp⟩
  refine ⟨Q₀, h1, h2, fun {Q J} le a b hJ k I => ?_⟩
  have u := R.Divides.splits_union h1 hJ fun q h => (k q h).1
  have v := Finset.forall_mem_union.2 ⟨h2, fun q h => (k q h).2⟩
  exact mono le a b (max ⟨u, v⟩ (mono Finset.subset_union_left u v) (mono Finset.subset_union_right u v (Ideal.subset_span ⟨I, rfl⟩)))

variable [IsFiniteZpModule p (Cl D.K.toSubgroup S)]

structure KuriharaNumerators {A B : Type} [CommRing A] [CommRing B] (π : A →+* B) (θ : System D.K.toSubgroup A) (x : Ideal B) {Q : Finset D.Probe}
    (d : Finset Q → Iwasawa A (Cl D.K.toSubgroup S)) : Prop where
  height : ∀ q : Ideal _, q.IsPrime → q ≤ x.comap (aug B (Cl D.K.toSubgroup S)) → (∀ J, mapCoeff _ π (d J) ∈ q) → ¬ q.height ≤ 1
  kurihara₂ : ∀ (C : Type) [CommRing C] (f : _ →+* C), (∀ r, π (aug A (Cl D.K.toSubgroup S) r) ∉ x → IsUnit (f r)) →
    ∃ K e, θ.IsKurihara S (fun q : Q => q.1.toMarked) f K ∧ ∀ J, f (d J) = e * K J
  empty : ∀ I : Ideal _, θ.meas S ∈ I → ∃ s, π (aug A _ s) ∉ x ∧ s * d ∅ ∈ I
  euler : ∀ q : Marked p, q.IsDeep D.K → q.w ∈ S \ D.pR → ∀ I : Ideal _, of A (cl D.K S q.τ) - 1 ∈ I → θ.euler S q.w q.φ ∈ I →
    ∀ J, ∃ s, π (aug A _ s) ∉ x ∧ s * d J ∈ I

theorem exists_numer {A B : Type} [CommRing A] [CommRing B] [PComplete p A] [IsNoetherianRing A] (π : A →+* B)
    {θ : System D.K.toSubgroup A} (hθ : θ.NormRel D.pR) (le : D.pR ⊆ S) (x : Ideal B) [x.IsPrime] {C : D.Probe → Prop}
    (th : ∀ (O : Type) [CommRing O] (f : _ →+* O), (∀ r, π (aug A (Cl D.K.toSubgroup S) r) ∉ x → IsUnit (f r)) →
      ∀ {Q}, (⊤ : D.Layer).Splits Q → (∀ q ∈ Q, C q) → θ.Through S (fun q : Q => q.1.toMarked) f)
    (hk : ∀ (k : Type) [Field k] (f : Iwasawa B (Cl D.K.toSubgroup S) →+* k), (RingHom.ker f).height ≤ 1 →
      RingHom.ker f ≤ x.comap (aug _ _) → ∀ Z, IsPrimeSet D.K.toSubgroup Z → ∃ J, (⊤ : D.Layer).Splits J ∧ (∀ q ∈ J, q.w ∉ Z ∧ C q) ∧
      ∀ d, θ.IsKurihara S (fun q : J => q.1.toMarked) (f.comp (mapCoeff _ π)) d → d ≠ 0) :
    ∃ Q₀, (⊤ : D.Layer).Splits Q₀ ∧ (∀ q ∈ Q₀, C q) ∧ ∀ {Q}, Q₀ ⊆ Q → (⊤ : D.Layer).Splits Q → (∀ q ∈ Q, C q) →
      ∃ d, KuriharaNumerators (S := S) (Q := Q) π θ x d := by
  let T := ((x.comap π).comap (aug A (Cl D.K.toSubgroup S))).primeCompl
  obtain ⟨O, _, _, _⟩ : ∃ (O : Type) (_ : CommRing O) (_ : Algebra (Iwasawa A (Cl D.K.toSubgroup S)) O),
    IsLocalization T O := ⟨Localization T, inferInstance, inferInstance, inferInstance⟩
  have := IsLocalization.isNoetherianRing T O inferInstance
  replace th := @th O _ (algebraMap _ O) fun r hr => IsLocalization.map_units (M := T) O ⟨r, hr⟩
  obtain ⟨Q₀, h1, h2, max⟩ := exists_maximal @th
  refine ⟨Q₀, h1, h2, fun {Q} hQ a b => ?_⟩
  obtain ⟨e, hd⟩ := IsLocalization.exist_integer_multiples_of_finite T (θ.kurihara S (fun q : Q => q.1.toMarked) (algebraMap _ O))
  simp only [Algebra.smul_def] at hd
  choose d hd using hd
  have lift : ∀ (C : Type) [CommRing C] (f : Iwasawa A (Cl D.K.toSubgroup S) →+* C), (∀ s : T, IsUnit (f s)) →
    ∃ g : O →+* C, g.comp (algebraMap _ O) = f := fun B _ f h => ⟨_, IsLocalization.lift_comp h⟩
  refine ⟨d, fun q _ hq h0 hh => ?_, fun C _ f hf => ?_, fun I h => ?_, fun q hq hw I u v J => ?_⟩
  · obtain ⟨k, _, f, rfl⟩ : ∃ (k : Type) (_ : Field k) (f : _ →+* k), RingHom.ker f = q :=
      ⟨q.ResidueField, inferInstance, _, q.ker_algebraMap_residueField⟩
    obtain ⟨J, j1, j2, ne⟩ := hk k f hh hq _ ((D.isPrimeSet_primesUnderProbes Q₀).mono D.setting_le_conjugationFixedField)
    obtain ⟨g, hg⟩ := lift k (f.comp (mapCoeff _ π)) fun s => isUnit_iff_ne_zero.2 fun h => s.2 (by simpa [aug_mapCoeff] using hq h)
    refine ne _ (hg ▸ (th j1 fun q h => (j2 q h).2).isKurihara.map g) (funext fun I =>
      (Ideal.span_le (I := RingHom.ker g)).2 (Set.range_subset_iff.2 fun J => ?_) (max hQ a b j1 j2 I))
    rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units O e), ← hd]
    exact congr($hg (d J)).trans (h0 J)
  · obtain ⟨g, rfl⟩ := lift C f fun s => hf _ s.2
    exact ⟨_, _, (th a b).isKurihara.map g, fun J => (congrArg g (hd J)).trans (map_mul ..)⟩
  all_goals refine (IsLocalization.algebraMap_mem_map_algebraMap_iff T O I _).1 ?_; rw [hd]; refine Ideal.mul_mem_left _ _ ?_
  · exact (th a b).kurihara_empty ▸ Ideal.mem_map_of_mem _ h
  · exact kurihara_mem (th a b) hθ le hq hw u v J

theorem exists_kuriharaNumerators (hX : HeckeLaws X) {b θ} (h : IsSys X b θ) (hk : Kills θ) (hS : D.IsLarge S) (hc : D.CStable S)
    {x : PrimeSpectrum (BoundaryRing D X.Λbar)} (hx : D.MemOpenSet (under x)) :
    ∃ Q d, KuriharaNumerators (S := S) (Q := Q) (boundaryRingReduction X).π θ x.asIdeal d ∧ (∀ q ∈ Q, toCl _ S q.φK = 1) ∧
      ∀ L : D.Layer, R.Divides.Inside S L → L.Sufficient (under x) Q := by
  obtain ⟨Q₀, h1, h2, H⟩ := exists_numer (boundaryRingReduction X).π h.normRel (Set.union_subset hS.pPlaces_subset hS.R_subset) x.asIdeal
    (C := fun q => D.Simple (under x) q ∧ toCl _ S q.φK = 1) (fun _ _ _ hf _ => h.through hX hS.toIsGoodModulus hx hf) (hk hS hc x hx)
  obtain ⟨_, 𝓕, h𝓕, hsim⟩ := hx.exists_generic
  obtain ⟨Q, le, hQ, hP, suf⟩ := h𝓕.exists_sufficient_level hx hS.toIsLevel (hsim.and (h𝓕.cl hS.toIsPrimeSet)) (fun _ h => h.1) h1 h2
  obtain ⟨d, hd⟩ := H le hQ hP
  exact ⟨Q, d, hd, fun q h => (hP q h).2, fun L hL => suf L (hL.splits hQ fun q h => (cl_coe q.φK).trans (hP q h).2).split hL.unram⟩

theorem KuriharaNumerators.grade {θ Q d} {x : PrimeSpectrum (BoundaryRing D X.Λbar)} (h : KuriharaNumerators (D := D) (S := S) (Q := Q) (boundaryRingReduction X).π θ x.asIdeal d)
    (hh : ((under x).asIdeal.comap (algebraMap X.Λbar _)).height ≤ 1) :
    Grade (x.asIdeal.comap (aug _ _)) fun J => mapCoeff _ (boundaryRingReduction X).π (d J) := by
  have : IsAlgClosed (ResidueField X.Λbar) := .of_ringEquiv _ _ (.ofBijective (ResidueField.map (Ideal.Quotient.mk X.𝔓))
    ⟨RingHom.injective _, .of_comp (g := residue X.Λ) (residue_surjective.comp Ideal.Quotient.mk_surjective)⟩)
  obtain ⟨c, hc, H⟩ := exists_serre (edgeΓ D) (Cl D.K.toSubgroup S) _ hh
  refine fun q hq le k => H q hq (fun e => hc ?_) (h.height q hq le k)
  have := le e
  rwa [Ideal.mem_comap, AlgHom.commutes, Algebra.algebraMap_self_apply, IsScalarTower.algebraMap_apply X.Λbar (Iwasawa X.Λbar D.Γ)] at this

end ArtinSoluble.L.Rep.Minors
