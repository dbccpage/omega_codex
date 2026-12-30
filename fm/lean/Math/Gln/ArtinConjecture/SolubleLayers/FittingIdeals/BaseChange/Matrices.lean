import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BaseChange.Measures
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.TwistAtCharacter
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.GaussRingEmbedding

noncomputable section
namespace ArtinSoluble.R.Slice.Ext
open Iwasawa IsLocalRing Charts

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A B : Type} [CommRing A] [CommRing B]

theorem map_block (F : A →+* B) (L : D.Layer) (Q G η q q') :
    F (L.block Q G η q q') = L.block Q (G.map F) (fun g => F (η g)) q q' := by
  simp [Setting.Layer.block]

theorem green_change [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [IsLocalRing B]
    [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] {κ ι ν : Type} [CommRing κ] [Algebra A κ] [Algebra B κ]
    [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] {K : LimitField p} {ρ : MatRep K.toSubgroup ν A} {S}
    (hρ : ρ.IsRep A S) (hS : IsPrimeSet K S) (j : A →+* B) [hj : IsLocalHom j] (h : algebraMap A κ = (algebraMap B κ).comp j)
    (Z) (Q : ι → Marked p) (ℓ) : ((ρ.map j).base κ).green B S Z Q ℓ = (ρ.base κ).green A S Z Q ℓ := by
  have e : (ρ.map j).base κ = ρ.base κ := by rw [MatRep.base, MatRep.base, h]; rfl
  let _ := j.toAlgebra
  have : IsLocalHom (algebraMap A B) := hj
  have : IsScalarTower A B κ := .of_algebraMap_eq' h
  have : (ρ.base κ).lineSpace B S Z Q ℓ = (ρ.base κ).lineSpace A S Z Q ℓ := by
    unfold MatRep.lineSpace MatRep.selmerCocyclesTrivialOn
    rw [((hρ.base κ).mono Set.subset_union_left).cocycles_extend B (hS.union (System.isPrimeSet_iUnion _))]
  rw [e]
  unfold MatRep.green
  rw [this]

variable {X X' : Slice D} (E : Ext X X') {𝔬 𝔬' : Type} [CommRing 𝔬] [CommRing 𝔬'] {S₀ : Set (Place p)}
  {e : Iwasawa X.Λ (D.T S₀) →+* 𝔬} {e' : Iwasawa X'.Λ (D.T S₀) →+* 𝔬'}

def matrices (M : Matrices X S₀ e) (h0 : IsLevel D.K S₀) (F : 𝔬 →+* 𝔬') (hF : Function.Injective F)
    (he : ∀ a, e' (mapCoeff _ E.f a) = F (e a)) : Matrices X' S₀ e' where
  G t L := (M.G t L).map F
  lam := M.lam
  sign := M.sign
  gauge := M.gauge
  regular t b := by rw [E.Θ, push_mapCoeff, he]; exact (M.regular t b).map F
  G1_unit t L hL := by rw [E.ΘL, push_mapCoeff, he]; exact (M.G1_unit t L hL).map F
  G1 t L Q hL hQ := by
    rw [E.layerMeasureSystem_baseChange, E.ΘL, push_mapCoeff, he]
    refine System.IsKurihara.mapCoeff ?_ (h0.mono L.le_K)
    convert (M.G1 t L Q hL hQ).map F using 1
    · exact RingHom.ext fun a => by simp [push_mapCoeff, he]
    · funext J
      rw [map_mul, pminor, pminor, RingHom.map_det]; rfl
  G2_skew t L Q hL hQ z w := (congrArg F (M.G2_skew t L Q hL hQ z w)).trans (map_neg F _)
  G2_inv t L Q hL hQ q hq q' hq' h g g' := congrArg F (M.G2_inv t L Q hL hQ q hq q' hq' h g g')
  G3 t L L' h Q hL hQ q hq q' hq' g k := (congrArg F (M.G3 t L L' h Q hL hQ q hq q' hq' g k)).trans (map_sum F _ _)
  G4 L Q hL hQ ι _ _ a a' h := by
    rw [← map_zero F, ← M.G4 L Q hL hQ ι a a' h, RingHom.map_det]
    congr 1; ext i j; simp
  G5 κ _ _ π hπ t b Q hQ q q' := by
    have := D.zpFinite_T h0.toIsPrimeSet
    obtain ⟨_, ha⟩ : ∃ _ : Algebra (Iwasawa X.Λbar (D.T S₀)) κ, algebraMap (Iwasawa X.Λbar (D.T S₀)) κ =
      (algebraMap (Iwasawa X'.Λbar (D.T S₀)) κ).comp (mapCoeff _ E.bar) := ⟨RingHom.toAlgebra _, RingHom.algebraMap_toAlgebra _⟩
    have h := M.G5 κ (π.comp F) (fun a => by rw [RingHom.comp_apply, ← he, hπ, E.meas_bar, ha, RingHom.comp_apply]) t b Q hQ q q'
    have hV : (X'.V.twist (D.branch _ b)).twistBy (D.toT S₀) =
        ((X.V.twist (D.branch _ b)).twistBy (D.toT S₀)).map (mapCoeff _ E.bar) := by
      rw [E.V]
      refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
      simp [MatRep.twistBy_apply]
    have hρ : ((X.V.twist (D.branch _ b)).twistBy (D.toT S₀)).IsRep (Iwasawa X.Λbar (D.T S₀)) S₀ := by
      rw [twistBy_eq_Vtw]
      exact Main.isRep_branch D (Setting.Vtw_isRep _ h0.pPlaces_subset fun g ⟨w, hw, hg⟩ => toTor_inertia hw hg) b
    rw [hV, green_change hρ h0.toIsPrimeSet _ ha, ← h, RingHom.comp_apply, map_block F]
    simp only [map_intCast]
  G6 t b L Q hL ha hQ S hS _ _ hl hg B _ j η k m hη hm ν U hU hν := by
    have h := M.G6 t b L Q hL ha hQ S hS hl hg B (j.comp F) η k m hη hm ν U hU hν
    have h1 : (j.comp e').comp (mapCoeff _ E.f) = (j.comp F).comp e := RingHom.ext fun a => congrArg j (he a)
    have h2 : (twistAt (D.toTorus le_rfl hS) (j.comp e') ν U hU).comp (mapCoeff _ E.f) =
        twistAt (D.toTorus le_rfl hS) ((j.comp F).comp e) ν U hU :=
      RingHom.ext fun a => by rw [RingHom.comp_apply, twistAt_mapCoeff, h1]
    rw [E.sys, E.Θ, twistAt_mapCoeff, h1]
    refine System.IsKurihara.mapCoeff ?_ hl
    rw [h2]
    exact h
  G7 L Q hL hQ q hq := by
    obtain ⟨Q', h1, h2, h3, h4⟩ := M.G7 L Q hL hQ q hq
    refine ⟨Q', h1, h2, fun q' a b => by rw [E.H, E.H, E.poly_bar, E.poly_bar, h3 q' a b], fun O hO hG t z w => ?_⟩
    obtain ⟨d, a, b, c⟩ := h4 (O.comap F) (fun a => by rw [Subring.mem_comap, ← he]; exact hO _)
      (fun z w => by simpa [Setting.Layer.block] using hG z w) t z w
    exact ⟨F d, a, (map_ne_zero_iff F hF).2 b, by simpa using c⟩

include E in
theorem imports (h : X.Imports) : X'.Imports := by
  refine ⟨E.laws h.laws, fun S hS => ?_⟩
  obtain ⟨S₀, i, h1, h2, h3, ⟨M⟩⟩ := h.matrices S hS
  obtain ⟨F, -, hF, he⟩ := X.exists_𝔬_lift (D.T S₀) (B := X'.𝔬 (D.T S₀)) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    ((algebraMap (Iwasawa X'.Λ (D.T S₀)) _).comp (mapCoeff _ E.f)) fun a => by
      rw [RingHom.comp_apply, CompletedLocal.isUnit_iff, SliceRing.gaussPrime, RingHom.mem_ker, E.meas_bar]
      exact map_ne_zero_iff _ (mapCoeff_injective E.bar_injective)
  exact ⟨S₀, i, h1, h2, h3, ⟨E.matrices M h2.toIsLevel F hF fun a => by rw [he, RingHom.comp_apply]⟩⟩

end ArtinSoluble.R.Slice.Ext
