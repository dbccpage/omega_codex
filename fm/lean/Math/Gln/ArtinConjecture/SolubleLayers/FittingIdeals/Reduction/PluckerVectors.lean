import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.GenericPoint
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.SelmerBundles
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Main
noncomputable section
namespace ArtinSoluble.R.Red
open Setting Lines Charts Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A A' R R' κ : Type} [CommRing A] [CommRing A'] [CommRing R] [CommRing R']
  [Field κ] {S S₀ : Set (Place p)} {L : D.Layer} {Q : Finset D.Probe}

variable (A S L Q) in
def layerPluckerVector [Algebra A R] (t : Bool) (ρ : MatRep D.GK (ZMod p) R) : (L.Places Q → L.Places Q ⊕ L.Places Q) → R :=
  (up L ρ).galVec A S (S \ (D.side t).P) (marksL L Q) (layerRows L Q ρ)

namespace IsTw
variable [Algebra A R] [CA.IsCNL A] [CA.IsCNL A'] {ρ : MatRep D.GK (ZMod p) R} {θ : D.W →* R} (h : IsTw A ρ S θ) (t : Bool)
  (hQ : L.Splits Q) (hs : SimpleFor θ Q)
include h hQ hs

theorem vec_map [Algebra A' R'] [IsLocalRing R'] (f : R →+* R') (j : A →+* A') (_ : IsLocalHom j)
    (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (j a)) :
    ∃ u : R'ˣ, ∀ a, layerPluckerVector A' S L Q t (ρ.map f) a = u * f (layerPluckerVector A S L Q t ρ a) := by
  have := (h.lined_over_layer t hQ hs).galVec_map f j hf
  rwa [up_map, show (fun i => f ∘ layerRows L Q ρ i) = layerRows L Q (ρ.map f) from rfl] at this

theorem vec_level [IsLocalRing R] (k : S ⊆ S₀) (hS : IsLevel D.K S₀) (hq : ∀ q : D.Probe, q.w ∉ S₀) :
    ∃ (n : ℕ) (v : Fin n → Place p) (φ : Fin n → L.U.toSubgroup) (u : Rˣ), IsReps L.U (S₀ \ S) v ∧
      (∀ i, (v i).IsFrob L.U (φ i)) ∧
      ∀ a, layerPluckerVector A S₀ L Q t ρ a = u * ((∏ i, (1 - ρ ⟨φ i, L.le_K (φ i).2⟩).det) * layerPluckerVector A S L Q t ρ a) := by
  have hT : IsPrimeSet L.U (S₀ \ S) := (hS.toIsPrimeSet.diff h.level.stable).mono L.le_K
  obtain ⟨n, v, hv⟩ := hT.exists_reps
  choose φ hφ using fun i => (v i).exists_isFrob L.U
  obtain ⟨u, hu⟩ := (h.lined_over_layer t hQ hs).galVec_union hT.stable hv (φ := fun i => ⟨φ i, (hφ i).mem⟩) (fun i e =>
    e.elim (hv.mem i).2 fun e => by
      obtain ⟨z, g, e⟩ := mem_primes.1 e
      have := (hv.mem i).1
      rw [← e] at this
      exact hq z.1 ((hS.stable.smul_mem_iff (L.lift z.2).2).1 ((hS.stable.smul_mem_iff (L.le_K g.2)).1 this))) hφ
  rw [Set.union_diff_cancel k, Set.union_comm,
    Set.diff_union_diff_cancel k ((D.side t).P_subset.trans h.level.pPlaces_subset)] at hu
  exact ⟨n, v, fun i => ⟨φ i, (hφ i).mem⟩, u, hv, hφ, hu⟩

theorem vec_green [IsDomain R] [Algebra A κ] (i : R →ₐ[A] κ) {ρ' : MatRep D.GK (ZMod p) κ} (e : ρ.map i.toRingHom = ρ') {θ'}
    (h' : IsTw A ρ' S θ') (hs' : SimpleFor θ' Q) (hΞ : IsUnit ((up L ρ').SelmerDeterminant A (D.side t) S)) {x : R}
    (hx : (up L ρ).selmerDetIdeal A S (S \ (D.side t).P) = Ideal.span {x}) :
    ∃ u : Rˣ, ∀ a, i (layerPluckerVector A S L Q t ρ a) = i (x * u) * pluckerVector₂ (frame ∅ (greenL A S L Q t ρ')) a := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 (hx.symm.trans (h.lined_over_layer t hQ hs).selIdeal_eq)
  obtain ⟨c, hc⟩ := h.vec_map t hQ hs i.toRingHom (RingHom.id A) inferInstance i.commutes
  refine ⟨u, fun a => ?_⟩
  have g := congrFun ((h'.lined_over_layer t hQ hs').galVec_eq_green hΞ) a
  rw [e, layerPluckerVector] at hc
  rw [Pi.smul_apply, hc, hc, smul_eq_mul, mul_assoc, c.mul_right_inj] at g
  rw [hu]; exact g

end IsTw

theorem det_base [Algebra A R] (ρ : MatRep D.GK (ZMod p) A) (g) : (1 - ρ.base R g).det = algebraMap A R (1 - ρ g).det := by
  rw [RingHom.map_det, map_sub, map_one]; rfl

variable {X : Slice D} {y : D.Pt X.toSliceRing}

theorem vec_eul [IsLocalRing R] [Algebra (IwasawaAlgebraOfT X (pPlaces p)) R] (hX : X.Laws) (t : Bool) (h : X.SafeAt L Q y)
    (hy : L.Clean X.n ∨ y = ⊥) (h0 : D.IsGoodModulus S₀) (hR : ∀ a ∉ y.asIdeal, IsUnit (algebraMap (IwasawaAlgebraOfT X (pPlaces p)) R a)) :
    ∃ u : Rˣ, ∀ a, layerPluckerVector (IwasawaAlgebraOfT X (pPlaces p)) S₀ L Q t ((TwistedRepOverT X (pPlaces p)).base R) a =
      u * (algebraMap _ R (ev X L.le_K (X.subset_level L) ((X.layerMeasureSystem t L).eul (X.level L) (S₀ \ X.level L))) *
        layerPluckerVector (IwasawaAlgebraOfT X (pPlaces p)) (pPlaces p) L Q t ((TwistedRepOverT X (pPlaces p)).base R) a) := by
  have lp : IsLevel D.K (pPlaces p) := isLevel_pPlaces _
  have lv : IsLevel D.K (X.level L) ∧ (D.R ⊆ X.level L ∨ L.Clean X.n) := by
    unfold Slice.level; split
    exacts [⟨lp, .inr ‹_›⟩, ⟨D.isGoodModulus_basePlaces.toIsLevel, .inl Set.subset_union_right⟩]
  have sub : X.level L ⊆ S₀ := (X.level_subset L).trans (Set.union_subset h0.pPlaces_subset h0.R_subset)
  have tw := isTw_base R X lp fun q => q.notMem_pPlaces
  have tw' : IsTw (IwasawaAlgebraOfT X (pPlaces p)) ((TwistedRepOverT X (pPlaces p)).base R) (X.level L) (θR R (pPlaces p) X) :=
    { tw with rep := tw.rep.mono (X.subset_level L), level := lv.1, notMem := fun q hq => q.notMem h0 (sub hq) }
  have hs : SimpleFor (θR R (pPlaces p) X) Q := fun q hq j hj => by
    have := hR _ (simple_iff.1 (h.simple q hq) j hj)
    rwa [RingHom.map_sub, RingHom.map_one] at this
  obtain ⟨n, v, φ, u, hv, hφ, hu⟩ := tw.vec_level t h.splits hs (X.subset_level L) lv.1 tw'.notMem
  obtain ⟨n', v', φ', u', hv', hφ', hu'⟩ := tw'.vec_level t h.splits hs sub h0.toIsLevel fun q => q.notMem h0
  obtain ⟨c, hc⟩ : IsUnit (∏ i, (1 - (TwistedRepOverT X (pPlaces p)).base R ⟨φ i, L.le_K (φ i).2⟩).det) := IsUnit.prod_univ_iff.2 fun i => by
    obtain rfl := hy.resolve_left fun c => by simpa [Slice.level, c] using hv.mem i
    rw [det_base]
    exact hR _ (det_ne_zero subset_rfl L.le_K (h0.good _ (sub (hv.mem i).1) (hv.mem i).2) (hφ i))
  refine ⟨u' * u * c, fun a => ?_⟩
  rw [hu', hu, ← hc, (hX.normRelL t h.safe (lv.1.mono L.le_K) lv.2).eul_eq_prod
    ((h0.toIsPrimeSet.diff lv.1.stable).mono L.le_K).stable hv' hφ' fun i => (hv'.mem i).2, map_prod, map_prod]
  simp only [det_base, fun i => ev_euler hX t h.safe (X.subset_level L) (hv'.mem i).2 (hφ' i), Units.val_mul]
  ring

theorem vec_bundle (t : Bool) (h : L.Sufficient y Q) :
    (∃ a, IsUnit (layerPluckerVector (IwasawaAlgebraOfT X (pPlaces p)) (pPlaces p) L Q t ((TwistedRepOverT X (pPlaces p)).base (Localization.AtPrime y.asIdeal)) a)) ∧
    space (layerPluckerVector (IwasawaAlgebraOfT X (pPlaces p)) (pPlaces p) L Q t ((TwistedRepOverT X (pPlaces p)).base (Localization.AtPrime y.asIdeal))) =
      L.selmerBundle X.toSliceRing Q (Localization.AtPrime y.asIdeal) (D.side t).ConjugatePlaces := by
  have : IsLocalHom (algebraMap (Localization.AtPrime y.asIdeal) y.asIdeal.ResidueField) :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue (Localization.AtPrime y.asIdeal)))
  obtain ⟨F, -, ⟨a, ha⟩, ⟨u, hu⟩, e, -⟩ := (h.lined (E := D.side t) (by simpa using D.K_le_E)).bundle_L
    (k := y.asIdeal.ResidueField) D.p_ne_two (h.isBundlePoint _)
  rw [layerPluckerVector, show pPlaces p \ (D.side t).P = (D.side t).ConjugatePlaces from rfl, funext hu, Layer.selmerBundle, e]
  exact ⟨⟨a, u.isUnit.mul ha⟩, space_smul_pluckerVector₂ u.isUnit ha⟩

variable [IsFiniteZpModule p (D.T S₀)] {𝔬 : Type} [CommRing 𝔬] {e : Iwasawa X.Λ (D.T S₀) →+* 𝔬} [Algebra (IwasawaAlgebraOfT X S₀) κ] {π : 𝔬 →+* κ}

theorem Gauss.vec_eq [IsDomain R] [Algebra (IwasawaAlgebraOfT X S₀) R] [IsLocalRing R'] [Algebra (IwasawaAlgebraOfT X (pPlaces p)) R'] (H : Gauss e π)
    (M : Matrices X S₀ e) (t : Bool) (hL : L.IsAnticyclotomic₂) (hQ : L.Splits Q) (hs : SimpleFor (θR R S₀ X) Q)
    (i : R →ₐ[IwasawaAlgebraOfT X S₀] κ) (hi : Function.Injective i) (f : R →+* R')
    (hf : ∀ a, f (algebraMap (IwasawaAlgebraOfT X S₀) R a) = algebraMap _ R' (push X.Λbar (D.TorusToGamma H.good.pPlaces_subset) a))
    (w : _ → R) (hw : ∀ a, i (w a) = π (e (push X.Λ (D.toTorus L.le_K subset_rfl) (X.ΘL t L S₀)) *
      pluckerVector₂ (frame ∅ (L.on Q (M.G t L))) a)) :
    ∃ u : R'ˣ, ∀ a, layerPluckerVector (IwasawaAlgebraOfT X (pPlaces p)) S₀ L Q t ((TwistedRepOverT X (pPlaces p)).base R') a =
      u * SignedPerm.vec (M.relabel.perm L Q) (M.relabel.signs L Q) (fun a => f (w a)) a := by
  obtain ⟨u, hu⟩ := (H.isTw R).vec_green t hQ hs i (by ext; exact i.commutes _) (H.isTw κ) (H.simple κ Q)
    (H.isUnit_Xi_layer M t hL) (x := algebraMap _ R (ev X L.le_K (subset_refl S₀) (X.ΘL t L S₀))) (by
      rw [← up_map, ((isRep_VT_of_pPlaces_subset X H.good.pPlaces_subset).res _).selmerDetIdeal_base R (bal t L.le_K H.good.toIsLevel),
        span_ev_ΘL H.laws t hL.safe H.good.toIsModulus, Ideal.map_span, Set.image_singleton])
  obtain ⟨s, hs'⟩ := SignedPerm.pluck_graph (Equiv.prodCongrRight fun q : Q => M.relabel.fibre L (.inl q))
    (Equiv.prodCongrRight fun q : Q => M.relabel.fibre L (.inr q)) (M.relabel.signs L Q) ((L.on Q (M.G t L)).map π)
    (greenL (IwasawaAlgebraOfT X S₀) S₀ L Q t ((TwistedRepOverT X S₀).base κ)) fun z w => H.green_eq M t hL hQ z.1 w.1 z.2 w.2
  obtain ⟨c, hc⟩ := (H.isTw R).vec_map t hQ hs f (push X.Λbar (D.TorusToGamma H.good.pPlaces_subset)).toRingHom
    ⟨(isLocalHom_push _).1⟩ hf
  rw [show ((TwistedRepOverT X S₀).base R).map f = (TwistedRepOverT X (pPlaces p)).base R' by
    rw [← map_push_VT H.good.pPlaces_subset]; ext; exact hf _] at hc
  refine ⟨s • (c * Units.map f.toMonoidHom u), fun a => ?_⟩
  have : layerPluckerVector (IwasawaAlgebraOfT X S₀) S₀ L Q t ((TwistedRepOverT X S₀).base R) a =
      (s : ℤ) * u * (((∏ i, M.relabel.signs L Q (a i) : ℤˣ) : ℤ) * w (M.relabel.perm L Q ∘ a)) := hi (by
    rw [hu, hs', ← frame_map, pluckerVector₂_map]
    simp only [map_mul, map_intCast, hw, H.comm, i.commutes, SignedPerm.vec, Units.smul_def, zsmul_eq_mul, Relabel.perm,
      Function.comp_apply, ev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring)
  rw [hc, this]
  change _ = (s • ((c : R') * f u)) * _
  simp only [map_mul, map_intCast, SignedPerm.vec, Units.smul_def, zsmul_eq_mul]
  ring

end ArtinSoluble.R.Red
