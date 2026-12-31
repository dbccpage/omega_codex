import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.PatchedComplexDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.ReadingOneComplex
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.ReadingAnalyticForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.EulerLFunction
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Loc
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {Λ R A : Type} [CommRing Λ]
  [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] {X : Forms B W L Λ}
  [CommRing R] [Algebra ℂ_[p] R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [Algebra R A]
  [IsScalarTower ℂ_[p] R A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [IsLocalRing A]

theorem Jet.hasAnalyticScalars_of_patched (𝔰 : Source B) (hW : 0 < W.κ) (J : Jet X R A) (max : ∀ v, (J.line v).IsMax) (h : X.Patched X.S₀)
    (countable : X.pts.Countable)
    (euler : ∀ v, Place.ofSeq p v ∉ X.S₀ → ∀ i, ∃ a, J.Has (fun x m => ((X.π x m).H B.ι (v m)).coeff i) a)
    (cen : ∀ ω : X.pts → ℕ → GQ → ℂ_[p], (∀ x : X.pts, ∀ᶠ m in NatHyperfilter, Fam.IsCC B (X.π x m) (ω x m)) → ∀ s, ofSeq p s ∈ L.toSubgroup →
      ∃ a, J.Has (fun x m => ω x m (s m)) a) : J.HasAnalyticScalars 𝔰 := by
  refine ⟨countable, euler, cen, fun st T fld ok sub => ?_⟩
  obtain _ | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty X.pts
  · exact ⟨0, isEmptyElim, isEmptyElim, fun _ _ _ _ _ => J.closed fun _ _ => ⟨_, _, J.const 0, isEmptyElim⟩⟩
  obtain ⟨G, h⟩ := h
  obtain ⟨_, -, lim⟩ := X.lim x₀ x₀.2
  have wts : ∀ᶠ m in NatHyperfilter, ArtinGalois.Z.HasWeights₂ (X.π x₀ m) G.K G.k := by
    obtain ⟨S, hS⟩ := Filter.skolem.mp ((ok.and (fld.unique lim.field)).mono fun m h => (Op.ZetaEigenvalues.isFinPl_above (p := p) h.2 h.1.2.1).finite.exists_finset)
    obtain ⟨_, _, _, _, -, occ, -⟩ := h (fun m => {v | v.char ∈ insert p (S m)}) _ (fun m => B.toZ.isModulus false G.le
      ⟨fun g _ v h => by simpa using h, (insert p (S m)).finite_toSet.subset (Set.image_subset_iff.mpr subset_rfl)⟩ fun v e => by simp [e]) fun v i => by
        filter_upwards [hS, sub v i] with m a b using Finset.mem_insert_of_mem ((a _).mpr ⟨_, b, rfl⟩)
    exact (occ x₀).mono fun m h => h.2.1.1
  have eK : ∀ᶠ m in NatHyperfilter, (st m).K = G.K := by
    filter_upwards [wts, fld.unique lim.field] with m a b
    rw [← InfiniteGalois.fixedField_fixingSubgroup G.K, ← a.1, b, InfiniteGalois.fixedField_fixingSubgroup]
  have (m : ℕ) : ∃ S T', B.toZ.IsModulus false G.G S T' ∧ ((st m).K = G.K ∧ (T m).Finite → S = Op.above p (T m)) := by
    by_cases k : (st m).K = G.K ∧ (T m).Finite
    · exact ⟨Op.above p (T m), _, B.toZ.isModulus false G.le (wts.exists.elim fun _ h => by rw [ArtinGalois.Z.Geo.G, ← h.1]; exact Op.ZetaEigenvalues.isFinPl_above (by rw [k.1, h.1]) k.2) fun _ => .inl, fun _ => rfl⟩
    · exact ⟨_, _, G.mod, k.elim⟩
  choose S T' mod eS using this
  obtain ⟨rk, j, D, y, ej, occ, an⟩ := h S T' mod fun v i => by filter_upwards [eK, ok, sub v i] with m a b c; rwa [eS m ⟨a, b.2.1⟩]
  obtain ⟨m₀, a, b⟩ := (wts.and lim.basic).exists
  obtain ⟨s, fin, H⟩ := GermScalars.exists_coords 𝔰 (fun v : B.PrimesAboveP L => 𝔰.F v.K) G a (Op.hasWts_of_isBasic (𝔰 := 𝔰) hW b a.1) max
  obtain ⟨c, -, hc⟩ := (Ultrafilter.eventually_exists_mem_iff fin).mp (show ∀ᶠ m in NatHyperfilter, ∃ c ∈ s, ∃ U ℓ, GermScalars.Stage U (T m) (st m).Z J.line (D m) c ℓ by
    filter_upwards [eK, ok, ej] with m a b e
    exact H (st m).Z a _ b.1 _ b.2.1 b.2.2.2 _ _ _ _ (D m) (by rw [e, eS m ⟨a, b.2.1⟩]))
  obtain ⟨U, hc⟩ := Filter.skolem.mp hc
  obtain ⟨ℓ, hc⟩ := Filter.skolem.mp hc
  have key (w : ∀ m, GermScalars.KernelEvaluationPoint (st m).K W.N × Fin G.nd × Fin G.nd → Op.Witt p) : ∃ a, ∀ x : X.pts, Ultra.HasLim (fun m => ℓ m (y x m) (X.π x m) (w m ·)) (x.1 a) := by
    obtain ⟨e, he⟩ := Filter.skolem.mp (hc.mono fun m h => h.scal (w m))
    exact (an e (he.mono fun _ => And.left)).imp fun a h x => h x _ (by filter_upwards [he, occ x] with m a b using a.2 _ _ b)
  refine ⟨2 * ‖c‖, fun x m => ⟨U m, 1, (ℓ m (y x m) (X.π x m)).comp (GermScalars.flat c)⟩, fun x => ?_, fun 𝔞 f t hf val => ?_⟩
  · filter_upwards [hc, occ x, GermScalars.ev_le key x] with m h o le
    have := (st m).X.totallyComplex
    obtain ⟨η, cl, ne⟩ := h.ne _ _ o
    obtain ⟨z, one, zero⟩ := GermScalars.exists_cycle h.fitsHolds cl ne
    refine ⟨h.neat, h.fitsHolds, fun k M pos b => ?_, η, z, cl, one, zero, fun k T fin a b l => ?_⟩
    · rw [mul_assoc]
      exact GermScalars.norm_le _ le (by positivity) fun i => (norm_le_pi_norm (c _) _).trans (c.le_opNorm_of_le
        ((pi_norm_le_iff_of_nonneg pos).mpr fun _ => (pi_norm_le_iff_of_nonneg pos).mpr (b _ _ _ _)))
    have := zero _ (h.eq _ _ o k ⟨⟨T, fin, a⟩, b, l⟩ η cl)
    rw [map_sub, map_smul, one, smul_eq_mul, mul_one, sub_eq_zero] at this
    exact this.symm
  refine GermScalars.has_tsum key J (t := fun α => c (KernelTranslationLemmas.tv t α)) ((c.continuous.tendsto' 0 0 c.map_zero).comp (KernelTranslationLemmas.null_tensorVector t))
    (fun m => GermScalars.flat c (kerOf (1 : U m →* ℂ_[p]ˣ) (st m).Z (𝔞 m) (f m) t)) ?_
  filter_upwards [hc, hf] with m h hf using GermScalars.exists_hasSum h.fitsHolds hf.1 hf.2.ray (val m) c t

end ArtinSoluble.L.Multivectors
