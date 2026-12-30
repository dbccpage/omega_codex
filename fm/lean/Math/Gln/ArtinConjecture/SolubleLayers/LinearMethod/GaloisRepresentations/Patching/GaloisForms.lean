import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.OpenDetection
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
namespace ArtinSoluble.L.Rep.Patch
open Matrix Lines IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A A' R R' k ν ι κ : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [CommRing A'] [CA.IsCNL A'] [CommRing R'] [Algebra A' R'] [Field k] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {S T Z : Set (Place p)} {Q : ι → Marked p} {W W' : MatRep K.toSubgroup ν R}
  {e : Fin (2 * half K ν) → Chain K R ν}

theorem delta_pluckerVector_eq_num (M : LModel A W S Q) (ℓ a) : M.delta ℓ e (plucker₂ a) = M.num Q ℓ fun k => ∑ i, a k i • e i := (Vec.num_sum M e a).symm

theorem inv_map [IsLocalRing R] {v : Place p} (h : localInv (W.base (ResidueField R)).lin v = ⊥) (f : R →+* k) :
    localInv (W.map f).lin v = ⊥ := by
  let m : Matrix ({g : K.toSubgroup // g • v = v} × ν) ν R := .of fun t => (W t.1 - 1) t.2
  have key {k : Type} [Field k] (f : R →+* k) (x) : x ∈ localInv (W.map f).lin v ↔ m.map f *ᵥ x = 0 := by
    have e (t) : (m.map f *ᵥ x) t = (f.mapMatrix (W t.1 - 1) *ᵥ x) t.2 := rfl
    simp only [funext_iff, e, map_sub, map_one, sub_mulVec, one_mulVec, mem_localInv, Prod.forall, Subtype.forall, Pi.sub_apply,
      Pi.zero_apply, sub_eq_zero]
    rfl
  obtain ⟨s, hs⟩ := MatRep.Spread.exists_minor (m.map (residue R)) fun x hx => h.le ((key _ x).2 hx)
  have u : IsUnit (m.submatrix s id).det := (residue_ne_zero_iff_isUnit _).1 (by rwa [RingHom.map_det])
  exact bot_unique fun x hx => eq_zero_of_mulVec_eq_zero (f.map_det (m.submatrix s id) ▸ (u.map f).ne_zero) (funext fun i => congrFun ((key f x).1 hx) (s i))

section map
variable (hW : W.IsRep A S) (j : A →+* A') [IsLocalHom j] (f : R →+* R') (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (j a))
include hW hf

theorem rep_map : (W.map f).IsRep A' S ∧ (W.map f).tate A' = (W.tate A).map f := by
  let _ := j.toAlgebra
  let _ := f.toAlgebra
  let _ := (f.comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R R' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A A' R' := .of_algebraMap_eq hf
  have : IsLocalHom (algebraMap A A') := ‹_›
  exact ⟨(hW.base R').extend A', .trans (by rw [MatRep.tate, epsChar_extend hW.p_mem]; rfl) (MatRep.tate_base R')⟩

theorem hasNoResidualInvariantsAboveP_map [IsLocalRing R] [IsLocalRing R'] (h : HasNoResidualInvariantsAboveP A W) : HasNoResidualInvariantsAboveP A' (W.map f) := fun v hv => by
  obtain ⟨a, b⟩ := h v hv
  rw [MatRep.tate_base] at b ⊢
  rw [(rep_map hW j f hf).2]
  exact ⟨inv_map a ((residue R').comp f), inv_map b ((residue R').comp f)⟩

theorem exists_delta_map (hS : IsLevel K S) (M : LModel A W S Q) :
    ∃ M' : LModel A' (W.map f) S Q, ∀ l e v, M'.delta (fun _ => f ∘ l) (Chain.map f ∘ e) (f ∘ v) = f ∘ M.delta (fun _ => l) e v := by
  obtain ⟨M', h⟩ := GModel.exists_map (Z := S \ pPlaces p) (hS.union (System.isPrimeSet_iUnion _))
    (fun g hg w hw => ⟨hS.stable g hg w hw.1, by simpa using hw.2⟩) (fun _ h => .inl h.1) (hW.mono Set.subset_union_left) M j f hf
  refine ⟨M', fun l e v => funext fun J => ?_⟩
  simp only [GModel.delta, Fintype.linearCombination_apply, Function.comp_apply, Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul,
    map_mul, GModel.num, ← h]
  congr! 3
  funext i; cases i <;> simp [Chain.map]
end map

section conj
variable {P P' : Matrix ν ν R} (hP : P' * P = 1) (h : ∀ g, W' g * P = P * W g)
include hP h

theorem conj_symm (g) : W g * P' = P' * W' g := by
  rw [← mul_one (P' * W' g), ← mul_eq_one_comm.1 hP, ← mul_assoc, mul_assoc P', h, ← mul_assoc, hP, one_mul]

theorem indep_conj {c : κ → Chain K R ν} (hc : Indep A W' c) : Indep A W fun i => (c i).mapRange (· ᵥ* P) (zero_vecMul _) := by
  obtain ⟨v, h1, h2, h3⟩ := hc
  refine ⟨v, fun i => ⟨(h1 i).1, fun g hg => (h1 i).2.mem g (Finsupp.support_mapRange hg), ?_⟩, h2, fun i => ?_⟩
  · rw [Finsupp.sum_mapRange_index (by simp)]
    simpa [Finsupp.sum, sum_vecMul, sub_mul, mul_sub, h] using congrArg (· ᵥ* P) (h1 i).2.zero
  obtain ⟨x, hx, e⟩ := h3 i
  refine ⟨fun g => P' *ᵥ x g, IsContCocycle.map hx (P'.mulVecLin.restrictScalars A) fun g y => ?_, fun j hj => ?_⟩
  · change P' *ᵥ W' _ *ᵥ y = W _ *ᵥ P' *ᵥ y
    rw [mulVec_mulVec, mulVec_mulVec, conj_symm hP h]
  rw [← e j hj, Finsupp.sum_mapRange_index (by simp)]
  simp [dotProduct_mulVec, mul_eq_one_comm.1 hP]

theorem exists_num_conj (M : LModel A W S Q) : ∃ M' : LModel A W' S Q, ∀ l c,
    M'.num Q (fun _ => l ᵥ* P') c = M.num Q (fun _ => l) fun i => (c i).mapRange (· ᵥ* P) (zero_vecMul _) := by
  refine ⟨⟨M.z, M.mem, M.n, M.B, fun t => P * M.u t, fun E _ _ _ _ => ?_⟩, fun l c => funext fun J => ?_⟩
  · simp only [matVec_mul]
    refine .comp (t := (W.H1 A (S ∪ primes K Q) (S \ pPlaces p) E : Set (_ → ν → E))) (g := fun b t => mvec P (b t)) (Set.InvOn.bijOn (f' := fun b t => mvec P' (b t))
      ⟨fun b _ => ?_, fun b _ => ?_⟩ (fun b hb => IsSymbol.map hb ((matVecLin E P).restrictScalars A) fun g x => ?_)
      fun b hb => IsSymbol.map hb ((matVecLin E P').restrictScalars A) fun g x => ?_) (M.presents E) <;>
      simp [← matVec_mul, hP, mul_eq_one_comm.1 hP, h, conj_symm hP h]
  simp only [GModel.num, GModel.det]
  congr 3
  funext i; cases i
  · simp [Finsupp.sum_mapRange_index]
  · simp [← Matrix.mul_assoc, hP]
end conj

open Density in
theorem seesPairs [Algebra A k] {W : MatRep K.toSubgroup ν k} {H γ l} (hp : p ≠ 2) (hW : W.IsRep A S) (hH : IsDeepCoset S H γ)
    (h1 : SahLemmaHypotheses W.lin H) (h2 : SahLemmaHypotheses (W.tate A).lin H) (hl : ∀ g, γ⁻¹ * g ∈ H → W g = W γ) (hℓ : IsLineMat 1 (W γ) l 0 0) :
    W.SeesPairs A S {q | q.w.D ≤ K ∧ γ⁻¹ * inK K.toSubgroup q.φ ∈ H} l := by
  intro T hT hST h hh h' hh' h0 h0'
  obtain ⟨e, he, hf⟩ := hℓ.exists_fixed
  obtain ⟨g, hg, a, a'⟩ := h1.exists_two_ne_zero (Bundle.two_ne hp hW.p_mem) h2 (IsContCocycle.mul hh) (IsContCocycle.mul hh') h0 h0'
    (ℓ := dotProductBilin k k l) (ℓ' := dotProductBilin k k e) (fun a => one_ne_zero (he.symm.trans (LinearMap.congr_fun a e)))
    (fun a => one_ne_zero ((he.symm.trans (dotProduct_comm _ _)).trans (LinearMap.congr_fun a l))) γ
  obtain ⟨q, hq, hD, -, hn, hr, he, -⟩ := chebotarev hT.toIsPrimeSet (g * γ).2 Set.countable_empty
  replace hr : ↑((g * γ)⁻¹ * inK K.toSubgroup q.φ) ∈ ramKer K T := by rwa [inK_of_mem hq.isFrob.mem]
  have hv (W : MatRep K.toSubgroup ν k) (h) (hh : h ∈ W.cocycles A S) : h (inK K q.φ) = h (g * γ) := by
    have := IsContCocycle.mul hh (g * γ) ((g * γ)⁻¹ * inK _ q.φ)
    rwa [mul_inv_cancel_left, IsContCocycle.ramKer (MatRep.cocycles_mono hST hh) hT.stable hr, map_zero, add_zero] at this
  have m : γ⁻¹ * inK K.toSubgroup q.φ ∈ H := by
    simpa [mul_assoc] using H.mul_mem (h1.normal.conj_mem' g hg γ) (hH.ramKer_le _ (ramKer_mono le_rfl hST hr))
  refine ⟨q, ⟨hD, m⟩, ⟨hq, (hq.isFrob.isDeep_iff hq.moving.not_mem_pPlaces).2 (by simp [he, hH.eps_H g hg, hH.eps_g])⟩,
    by simpa using hn 1, ?_⟩
  rw [hl _ m, hv _ h hh, hv _ h' hh']
  exact ⟨hℓ, a, e, hf, a'⟩

end ArtinSoluble.L.Rep.Patch
