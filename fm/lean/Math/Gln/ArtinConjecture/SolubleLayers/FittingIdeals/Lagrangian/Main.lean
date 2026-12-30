import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MatrixExistence
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Existence
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.FractionRange
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.LocalCompletionNormal
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Specialization
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Rank

theorem ArtinSoluble.Charts.comp_mem_graph {ι ι' O : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [CommRing O] (φ : ι' ↪ ι) {J : Finset ι'} {B : Matrix ι ι O} {v} (hv : v ∈ graph (J.map φ) B)
    (h0 : ∀ i ∉ Set.range φ, v (.inl i) = 0) : v ∘ Sum.map φ φ ∈ graph J (B.submatrix φ φ) := by
  have hs (i) : Sum.map φ φ (sel J i) = sel (J.map φ) (φ i) := by by_cases h : i ∈ J <;> simp [sel, h]
  have hc (i) : Sum.map φ φ (complementCoordinate J i) = complementCoordinate (J.map φ) (φ i) := by by_cases h : i ∈ J <;> simp [complementCoordinate, h]
  rw [mem_graph'] at hv ⊢
  simp only [Function.comp_apply, hs, hc, hv]
  refine fun i => (Fintype.sum_of_injective φ φ.injective _ _ (fun j hj => ?_) fun _ => rfl).symm
  rw [sel, if_neg fun h => hj ((Finset.mem_map.1 h).imp fun _ => And.right), h0 j hj, mul_zero]

namespace ArtinSoluble.R.Slice
open Iwasawa Charts Setting
open scoped symmDiff

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} {t : Bool} {L B : D.Layer}
  {Q Q' : Finset D.Probe} {y y' : D.Pt X.toSliceRing}

theorem SafeAt.bot (hL : L.Safe) (hQ : L.Splits Q) : X.SafeAt L Q ⊥ := ⟨hL, hQ, memOpenSet_bot, fun q _ => simple_bot q⟩

variable [X.Principal]

theorem Imports.nonempty_graphs (h : X.Imports) : Nonempty X.Graphs := by
  obtain ⟨S, -, hS, -⟩ := D.isGoodModulus_basePlaces.exists_large
  obtain ⟨S₀, h1, h2, h3, H⟩ := h.exists_matrices hS.toIsGoodModulus
  have := D.zpFinite_T h2.toIsPrimeSet
  let r := X.reduction (D.T S₀)
  have : IsAdicComplete (IsLocalRing.maximalIdeal (r.O ⊥)) (r.O ⊥) := by
    rw [(r.prime_elementOverIntegers ⊥).irreducible.maximalIdeal_eq]; infer_instance
  obtain ⟨M, hM⟩ := H (r.O ⊥) (algebraMap _ _) (by
    rw [← map_natCast (algebraMap (Iwasawa X.Λ (D.T S₀)) _), map_ne_zero_iff _ (r.algebraMap_injective ⊥)]
    exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (r.isUnit_algebraMap_iff ⊥)
  exact ⟨⟨h.laws, S₀, hS.mono h2 h1, h3, M, hM⟩⟩

theorem Laws.specialise_layerKuriharaNumber (hX : X.Laws) (t : Bool) (h : X.SafeAt L Q y) (hle : y' ≤ y) (J) :
    (X.reduction D.Γ).spec hle (X.DL t L Q y J) = X.DL t L Q y' J := by
  rw [DL, DL, ← spec_comp_twistO _ _ hle, (hX.layerSystem_through_level t h).kurihara_map]; rfl

namespace Graphs
variable (C : X.Graphs)

theorem spec_eul (t : Bool) (L : D.Layer) (h : y' ≤ y) : (X.reduction D.Γ).spec h (C.eul t L y) = C.eul t L y' :=
  AlgHom.commutes _ _

theorem isUnit_eul (t : Bool) (hL : L.Safe) : IsUnit (C.eul t L ⊥) :=
  System.isUnit_eul _ _ fun w hw _ hφ => C.laws.isUnit_euler_twistO t hL _ hw.2
    (harmless_bot.2 (C.large.good w hw.1 fun h => hw.2 (X.subset_level L h))) hφ

theorem incl_universalKuriharaNumbers (t : Bool) (h : X.SafeAt L Q y) (J) :
    C.incl y (C.UniversalKuriharaNumbers t L Q y J) = X.twistO L.le_K subset_rfl ⊥ (X.ΘL t L C.S₀) * pminor (C.G t L Q) J := by
  have h1 := (C.layerSystem_through_universal_level t h).map (C.incl y)
  have h2 := (C.layerSystem_through_universal_level t h).isKurihara.map (C.incl y)
  rw [spec_comp_twistO] at h1 h2
  exact congrFun (h1.unique h2 (C.M.G1 t L Q h.safe h.splits)) J

theorem res_universalKuriharaNumbers (t : Bool) (h : X.SafeAt L Q y) (J) : C.res y (C.UniversalKuriharaNumbers t L Q y J) = C.eul t L y * X.DL t L Q y J := by
  rw [UniversalKuriharaNumbers, ← (C.layerSystem_through_universal_level t h).kurihara_map,
    C.res_comp_twistO L.le_K (X.subset_level L) ((X.level_subset L).trans C.basePlaces_subset)]
  exact (C.laws.layerSystem_through_level t h).kurihara_level (C.layerSystem_through_universal_level t h).normRel.level _ (C.layerSystem_through_universal_level t h).notMem J

theorem isLagrangianPlucker_frame (t : Bool) (hL : L.Safe) (hQ : L.Splits Q) :
    IsLagrangianPlucker (fun z : L.Places Q => (z.1, L.cGal z.2)) (pluckerVector₂ (frame ∅ (C.G t L Q))) :=
  isLagr_graph (fun z => by simp) (C.M.G2_skew t L Q hL hQ) fun z =>
    ⟨(Equiv.refl _).prodCongr (.mulLeft (L.cGal z.2 * z.2⁻¹)), Prod.ext rfl (inv_mul_cancel_right _ _),
      fun a b => C.M.G2_inv t L Q hL hQ _ a.1.2 _ b.1.2 _ _ _⟩

theorem red_eul_ne_zero (t : Bool) (hL : L.Safe) (y : D.Pt X.toSliceRing) :
    (X.reduction D.Γ).red y (C.eul t L y) ≠ 0 := fun h => by
  have := C.isUnit_eul t hL
  rw [← C.spec_eul t L (bot_le : ⊥ ≤ y), Reduction.isUnit_bot_iff, Reduction.red_spec, h] at this
  exact this (map_zero _)

theorem exists_isVec (t : Bool) (h : X.SafeAt L Q y) : ∃ wT w, C.IsVec t L Q y wT w := by
  have h0 := C.incl_universalKuriharaNumbers t h ∅
  rw [pminor_empty, mul_one] at h0
  obtain ⟨wT, h1, h2, h3⟩ := exists_vec (C.incl_injective y) (C.isLagrangianPlucker_frame t h.safe h.splits) (C.mem_fracRange t h)
    (D := C.UniversalKuriharaNumbers t L Q y) fun J => by rw [h0, C.incl_universalKuriharaNumbers t h]
  obtain ⟨w, h4, h5, h6⟩ := (h2.map (C.res y)).exists_div (e := C.eul t L y) (D := X.DL t L Q y)
    (ne_zero_of_map (C.red_eul_ne_zero t h.safe y)) fun J => by rw [Function.comp_apply, h3, C.res_universalKuriharaNumbers t h]
  exact ⟨wT, w, by rw [h1, h0], h3, h4, h6, h5⟩

variable {C} in
theorem IsVec.spec {wT w} (hw : C.IsVec t L Q y wT w) (h : X.SafeAt L Q y) (hle : y' ≤ y) :
    C.IsVec t L Q y' ((X.reduction _).spec (C.inflate_le hle) ∘ wT) ((X.reduction D.Γ).spec hle ∘ w) where
  incl_wT := (funext fun a => Reduction.spec_spec _ _ _ (wT a)).trans hw.incl_wT
  wT_select J := by
    rw [Function.comp_apply, hw.wT_select, UniversalKuriharaNumbers, UniversalKuriharaNumbers, ← spec_comp_twistO _ _ (C.inflate_le hle),
      (C.layerSystem_through_universal_level t h).kurihara_map]; rfl
  res_wT := funext fun a => (C.res_spec hle _).trans (by
    rw [show C.res y (wT a) = C.eul t L y * w a from congrFun hw.res_wT a, map_mul, spec_eul]; rfl)
  w_select J := by rw [Function.comp_apply, hw.w_select, C.laws.specialise_layerKuriharaNumber t h]
  isLagr := hw.isLagr.map ((X.reduction D.Γ).spec hle).toRingHom

variable {J J' : Finset (L.Places Q)}

variable {C} in
theorem IsVec.exists_lift {wT w} (hw : C.IsVec t L Q y wT w) (hL : L.Safe) (hJ : IsUnit (X.DL t L Q y J)) :
    ∃ A : Matrix (L.Places Q) (L.Places Q) (C.InflatedPointRing ⊥), graph ∅ (C.G t L Q) = graph J (A.map (C.incl ⊥)) ∧
      A.map (C.res ⊥) = (chart w J).map ((X.reduction D.Γ).spec bot_le) := by
  rw [← hw.w_select] at hJ
  let s := ((X.reduction D.Γ).spec (bot_le : ⊥ ≤ y)).toRingHom
  obtain ⟨v, h1, h2⟩ : ∃ v, C.incl ⊥ ∘ v = C.incl y ∘ wT ∧ C.res ⊥ ∘ v = C.eul t L ⊥ • (s ∘ w) :=
    ⟨(X.reduction _).spec (C.inflate_le bot_le) ∘ wT, funext fun a => Reduction.spec_spec _ _ _ (wT a),
      funext fun a => (C.res_spec bot_le _).trans (by
        rw [show C.res y (wT a) = C.eul t L y * w a from congrFun hw.res_wT a, map_mul, spec_eul]; rfl)⟩
  have hv : IsUnit (v (sel J)) := C.isUnit_of_res (by
    rw [show C.res ⊥ (v (sel J)) = _ from congrFun h2 _]; exact (C.isUnit_eul t hL).mul (hJ.map s))
  refine ⟨_, graph_eq_of_vec (h1.trans hw.incl_wT) hv, ?_⟩
  rw [← chart_map _ hv, h2, chart_smul (C.isUnit_eul t hL), chart_map s hJ]; rfl

variable {C} in
theorem IsVec.𝓛_eq {wT w} (hw : C.IsVec t L Q y wT w) (hL : L.Safe) (hJ : IsUnit (X.DL t L Q y J)) :
    C.𝓛 t L Q = graph J ((chart w J).map ((X.reduction D.Γ).spec bot_le)) := by
  obtain ⟨A, h1, h2⟩ := hw.exists_lift hL hJ
  rw [𝓛, h1, specialize_graph (C.incl_injective ⊥), h2]

theorem exists_chart (h : X.SafeAt L Q y) (hJ : IsUnit (X.DL t L Q y J)) :
    ∃ A : Matrix (L.Places Q) (L.Places Q) (X.O y), C.𝓛 t L Q = graph J (A.map ((X.reduction D.Γ).spec bot_le)) ∧
      ∀ I, X.DL t L Q y J * pminor A I = X.DL t L Q y (J ∆ I) := by
  obtain ⟨wT, w, hw⟩ := C.exists_isVec t h
  refine ⟨_, hw.𝓛_eq h.safe hJ, ?_⟩
  simp only [← hw.w_select] at hJ ⊢
  exact hw.isLagr.isPlucker.mul_principalMinor_chart hJ

theorem exists_lift (hL : L.Safe) (hQ : L.Splits Q) (hJ : IsUnit (X.DL t L Q ⊥ J)) :
    ∃ A : Matrix (L.Places Q) (L.Places Q) (C.InflatedPointRing ⊥), graph ∅ (C.G t L Q) = graph J (A.map (C.incl ⊥)) ∧
      C.𝓛 t L Q = graph J (A.map (C.res ⊥)) := by
  obtain ⟨wT, w, hw⟩ := C.exists_isVec t (.bot hL hQ)
  obtain ⟨A, h1, -⟩ := hw.exists_lift hL hJ
  exact ⟨A, h1, by rw [𝓛, h1, specialize_graph (C.incl_injective ⊥)]⟩

theorem act_mem (hL : L.Safe) (hQ : L.Splits Q) (g : L.Gal) {v} (hv : v ∈ C.𝓛 t L Q) :
    v ∘ Sum.map (Prod.map id (g * ·)) (Prod.map id (g * ·)) ∈ C.𝓛 t L Q := by
  refine comp_mem_specialize _ (fun v hv => ?_) hv
  rw [mem_graph', chartCoordinate_empty, complementCoordinate_empty] at hv ⊢
  refine fun a => (hv _).trans (Fintype.sum_equiv ((Equiv.refl _).prodCongr (.mulLeft g)) _ _ fun b => ?_).symm
  exact congrArg (· * _) (C.M.G2_inv t L Q hL hQ _ a.1.2 _ b.1.2 g a.2 b.2).symm

theorem pull_mem (hL : L.Safe) (hQ : L.Splits Q) (h : L ≤ B) {v} (hv : v ∈ C.𝓛 t B Q) :
    v ∘ Sum.map (Prod.map id (Layer.res h)) (Prod.map id (Layer.res h)) ∈ C.𝓛 t L Q := by
  refine comp_mem_specialize _ (fun v hv => ?_) hv
  rw [mem_graph', chartCoordinate_empty, complementCoordinate_empty] at hv ⊢
  refine fun a => (hv _).trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_fiberwise _ (Layer.res h)]
  refine Finset.sum_congr rfl fun k _ => (congrArg (· * _) (C.M.G3 t L B h Q hL hQ _ a.1.2 _ q.2 a.2 k)).trans ?_
  refine (Finset.sum_mul ..).trans (Finset.sum_congr rfl fun g hg => ?_)
  rw [← (Finset.mem_filter.1 hg).2]; rfl

include C in
theorem layerKuriharaNumber_map_placesEmb (t : Bool) (h : X.SafeAt L Q' y) (hQ : Q ⊆ Q') (J : Finset (L.Places Q)) :
    X.DL t L Q' y (J.map (L.placesEmb hQ)) = X.DL t L Q y J := by
  have h' : X.SafeAt L Q y := ⟨h.safe, h.splits.subset hQ, h.inU, fun q hq => h.simple q (hQ hq)⟩
  refine mul_left_cancel₀ (ne_zero_of_map (C.red_eul_ne_zero t h.safe y)) ?_
  rw [← C.res_universalKuriharaNumbers t h, ← C.res_universalKuriharaNumbers t h']
  refine congrArg _ (C.incl_injective y ?_)
  rw [C.incl_universalKuriharaNumbers t h, C.incl_universalKuriharaNumbers t h', ← principalMinor_submatrix]; rfl

theorem 𝓛_shrink (hL : L.Safe) (hQ' : L.Splits Q') (hQ : Q ⊆ Q') (hJ : IsUnit (X.DL t L Q ⊥ J)) {A}
    (hA : C.𝓛 t L Q' = graph (J.map (L.placesEmb hQ)) A) :
    C.𝓛 t L Q = graph J (A.submatrix (L.placesEmb hQ) (L.placesEmb hQ)) := by
  rw [← C.layerKuriharaNumber_map_placesEmb t (.bot hL hQ') hQ] at hJ
  obtain ⟨A', h1, h2⟩ := C.exists_lift hL hQ' hJ
  obtain rfl := graph_injective _ (hA.symm.trans h2)
  have : graph ∅ (C.G t L Q) = graph J ((A'.submatrix (L.placesEmb hQ) (L.placesEmb hQ)).map (C.incl ⊥)) :=
    graph_submatrix (L.placesEmb hQ) (I := ∅) (G := C.G t L Q') h1
  rw [𝓛, this, specialize_graph (C.incl_injective ⊥)]; rfl

theorem cut_mem (hL : L.Safe) (hQ' : L.Splits Q') (hQ : Q ⊆ Q') (hJ : IsUnit (X.DL t L Q ⊥ J)) {v}
    (hv : v ∈ C.𝓛 t L Q') (h0 : ∀ z : L.Places Q', z.1.1 ∉ Q → v (.inl z) = 0) :
    v ∘ Sum.map (L.placesEmb hQ) (L.placesEmb hQ) ∈ C.𝓛 t L Q := by
  obtain ⟨A, -, hA⟩ := C.exists_lift hL hQ' ((C.layerKuriharaNumber_map_placesEmb t (.bot hL hQ') hQ J).symm ▸ hJ)
  rw [C.𝓛_shrink hL hQ' hQ hJ hA]
  exact comp_mem_graph _ (hA ▸ hv) fun z hz => h0 z fun h => hz ⟨(⟨_, h⟩, z.2), rfl⟩

theorem finrank_le (hL : L.Safe) (hQ : L.Splits Q) (hJ : IsUnit (X.DL false L Q ⊥ J))
    (hJ' : IsUnit (X.DL true L Q ⊥ J')) :
    Module.finrank (X.O (⊥ : D.Pt X.toSliceRing)) ↥(C.𝓛 false L Q ⊔ C.𝓛 true L Q) ≤
      Fintype.card (L.Places Q) + L.r := by
  obtain ⟨A, h1, h2⟩ := C.exists_lift hL hQ hJ
  obtain ⟨A', h1', h2'⟩ := C.exists_lift hL hQ hJ'
  rw [sup_comm, h2, h2']
  refine (finrank_sup_le (C.incl_injective ⊥) (C.res ⊥) h1' h1).trans (Nat.add_le_add_left ?_ _)
  exact (Charts.rank_le_iff _ _).2 fun a b => C.M.G4 L Q hL hQ _ a b (by simp)

end Graphs
end ArtinSoluble.R.Slice
