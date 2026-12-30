import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.KuriharaUnit
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.MatrixRestriction
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.ArithmeticReduction
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bundles.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.PrimitiveMeasures
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Frame
namespace ArtinSoluble.R.Divides
open Setting Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Set (Place p)} {X : Slice D} [X.Principal] (C : X.LagrangianModules)
  {ℭ : Type} [CommRing ℭ] [Algebra (Iwasawa X.Λ D.Γ) ℭ] {Z : Cplx ℭ D.GK (D.Adm X.n)} {t : Bool}
  {Q Q' : Finset D.Probe} {y : D.Pt X.toSliceRing}

theorem splits_union {L : D.Layer} (h : L.Splits Q) (h' : L.Splits Q') (hd : ∀ q ∈ Q', q.w ∉ primesUnderProbes Q) :
    L.Splits (Q ∪ Q') := by
  refine ⟨fun q hq q' hq' e => ?_, Finset.forall_mem_union.2 ⟨h.split, h'.split⟩⟩
  rcases Finset.mem_union.1 hq with a | a <;> rcases Finset.mem_union.1 hq' with b | b
  · exact h.distinct q a q' b e
  · exact (hd q' b ⟨q, a, e⟩).elim
  · exact (hd q a ⟨q', b, Place.prime_eq_of_mem e ▸ Place.mem_prime_self _ _⟩).elim
  · exact h'.distinct q a q' b e

theorem exists_charted {L : D.Adm X.n} (h : L.L.Sufficient y Q) :
    ∃ B, C.Charted B Q y ∧ ∀ {Q'}, L.L.Splits Q' → L.L ∈ Cube.layers B Q' (Cube.harmlessSet y) := by
  obtain ⟨B, hB⟩ := L.adm
  exact ⟨B, C.charted hB.bottom.isAnticyclotomic (.inl hB.bottom.clean) (h.of_le hB.le),
    fun hs => ⟨hB.le, hs, fun w hw => hB.unram w fun h => hw (.inl h)⟩⟩

theorem restricts_congr {L : D.Adm X.n} (M : Z.Matrix L) (h : L.L.Sufficient y Q) (h' : L.L.Sufficient y Q') :
    Restricts M (C.W (some t)) L.L.sub Q (y.asIdeal.comap (X.reduction D.Γ).π).primeCompl ↔
    Restricts M (C.W (some t)) L.L.sub Q' (y.asIdeal.comap (X.reduction D.Γ).π).primeCompl := by
  wlog hd : ∀ q ∈ Q', q.w ∉ primesUnderProbes Q generalizing Q Q'
  · obtain ⟨Q'', h'', hd⟩ := h.inU.exists_sufficient L.L
      (((D.isPrimeSet_primesUnderProbes Q).union (D.isPrimeSet_primesUnderProbes Q')).mono D.setting_le_conjugationFixedField)
    exact (this h h'' fun q hq e => (hd q hq).1 (.inl e)).trans (this h' h'' fun q hq e => (hd q hq).1 (.inr e)).symm
  have hs := splits_union h.splits h'.splits hd
  have hq := Finset.forall_mem_union.2 ⟨h.simple, h'.simple⟩
  obtain ⟨B, hB, hL⟩ := exists_charted C h
  obtain ⟨B', hB', hL'⟩ := exists_charted C h'
  exact (restricts_enlarge (hB.enlargeOn _ Finset.subset_union_left hq (hL hs))).trans
    (restricts_enlarge (hB'.enlargeOn _ Finset.subset_union_right hq (hL' hs))).symm

variable (t) in
def Extends {L : D.Adm X.n} (M : Z.Matrix L) : Prop :=
  ∀ y : D.Pt X.toSliceRing, y.asIdeal.height ≤ 1 → ∃ Q, L.L.Sufficient y Q ∧
    Restricts M (C.W (some t)) L.L.sub Q (y.asIdeal.comap (X.reduction D.Γ).π).primeCompl

theorem theta_dvd (C : X.Graphs) [IsFiniteZpModule p (Cl D.K.toSubgroup S)] [IsAdicComplete (maximalIdeal (Iwasawa X.Λ D.Γ)) ℭ]
    (hsep : ∀ c : ℭ, (∀ ℓ : ℭ →ₗ[Iwasawa X.Λ D.Γ] Iwasawa X.Λ D.Γ, ℓ c = 0) → c = 0)
    (hlam : C.M.lam = 1) (M : ∀ L, Z.Matrix L) (hM : ∀ L, Extends C.mods t (M L)) (b : Bool) (hS : D.IsLarge S)
    (hc : D.CStable S) {n : Ideal (Iwasawa X.Λ D.Γ)} (hn : n ≠ ⊤) {Ξ : Iwasawa ℭ (Cl D.K.toSubgroup S)}
    (hΞ : ∀ (m : ℕ) (U : OpenSubgroup (Cl D.K.toSubgroup S)) (L : D.Adm X.n), UnramOutside D.K L.L.U S →
      (∀ g : D.GK, ↑g ∈ L.L.U → toCl _ S g ∈ U) →
      proj U Ξ ∈ (M L).fittT (algebraMap ℭ _) (eta ℭ b U) ⊔ (n ^ m).map (algebraMap _ _)) :
    mapCoeff _ (algebraMap _ ℭ) (shear X.Λ (D.clToΓ hS.pPlaces_subset) (X.Θ t b S)) ∣ Ξ := by
  have hπ : Function.Surjective (D.clToΓ hS.pPlaces_subset) := fun a => by
    obtain ⟨g, -, -, rfl⟩ := D.exists_toΓ_eq a
    exact ⟨_, D.clToΓ_toCl _ g⟩
  have := D.zpFinite_T hS.toIsPrimeSet
  refine dvd_of_approx (B := X.Λbar) (π := D.clToΓ hS.pPlaces_subset) Ideal.Quotient.mk_surjective
    (Ideal.mk_ker.trans X.span_u) X.u_ne_zero hπ
    hsep hn (hS.isPrimitive_Θ C.laws t b) fun y x hy hx hy1 hx1 hxy => ?_
  obtain ⟨y, rfl⟩ : ∃ y' : D.Pt X.toSliceRing, y'.asIdeal = y := ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨Q, I, d, e, hd, hdx, hcl, hsuf⟩ :=
    exists_auxiliaryPrimes_kurihara_notMem C.laws t b hS hc (memOpenSet_of_height_lt_five (hy1.trans_lt (by norm_num))) x hx1 hxy
  refine ⟨d, hdx, fun m U hm => ?_⟩
  obtain ⟨L, hL, -, hun, hU, hin⟩ :=
    exists_admissible hS.toIsGoodModulus hc (fun _ hw hp _ => hS.eq_one_of_mem_inertia_of_toT_eq_one hc hw hp) X.n U
  obtain ⟨f, hf, r, hr, hfr⟩ := Submodule.mem_sup.1 (hΞ m U ⟨L, hL⟩ hun hU)
  refine ⟨f, by rwa [← hfr, add_sub_cancel_left], ?_⟩
  obtain ⟨Q', hQ', hres⟩ := hM ⟨L, hL⟩ y hy1
  obtain ⟨B, hB, hLB⟩ := exists_charted C.mods (L := ⟨L, hL⟩) (hsuf L hin)
  have ch := C.mods.charted Layer.isAnticyclotomic_top (.inr rfl) (((hsuf L hin).of_le le_top).anti bot_le)
  let _ := Fintype.ofFinite (D.GK ⧸ L.sub)
  obtain ⟨j, hj⟩ : ∃ j : Level (Iwasawa X.Λ D.Γ) U →ₐ[Iwasawa X.Λ D.Γ] Level ℭ U,
      ∀ z, j z = MonoidAlgebra.mapRingHom _ (algebraMap _ ℭ) z :=
    ⟨⟨MonoidAlgebra.mapRingHom _ (algebraMap _ ℭ), by simp⟩, fun _ => rfl⟩
  simp only [proj_mapCoeff, ← hj]
  exact ((restricts_congr C.mods _ hQ' (hsuf L hin)).1 hres).exists_mul_mem (hB.splitOn _ (hLB (hsuf L hin).splits)) j
    (eta _ b U) (fun _ => eta_eq_one hU) (fun _ hx => mul_det_mem hlam hS hc ch hcl hd hin hU hx hm)
    (by simpa only [hj, map_eta] using hf)

end ArtinSoluble.R.Divides
