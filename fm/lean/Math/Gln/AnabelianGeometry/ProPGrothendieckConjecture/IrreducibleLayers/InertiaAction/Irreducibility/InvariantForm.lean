import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Layers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.RankAndTraces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.GeneratedRelation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.PowerSeriesRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.CongruenceSubgroups

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix Module Submodule
open scoped commutatorElement
section
variable {R : Type} [CommRing R] {h : ℕ} (ξ : FreeGeneratorIndex h → R) (o : FreeGeneratorIndex h) (a : R)
def iP : (FreeGeneratorIndex h → R) →ₗ[R] Fin h → R where
  toFun w k := w (o.succAbove k) - w o * a * ξ (o.succAbove k)
  map_add' v w := by ext k; simp; ring
  map_smul' c w := by ext k; simp; ring
def iQ (J : Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) R) : Matrix (Fin h) (Fin h) R := of fun k l => J (o.succAbove k) (o.succAbove l) - J o (o.succAbove l) * a * ξ (o.succAbove k)
theorem quotientProjection_insertNth_zero (v) : iP ξ o a (o.insertNth 0 v) = v := funext fun k => by simp [iP]
variable {ξ o a} (e : a * ξ o = 1)
include e
theorem quotientProjection_eq_zero_iff_smul (w) : iP ξ o a w = 0 ↔ ∃ s : R, s • ξ = w := by
  refine ⟨fun z => ⟨w o * a, funext fun k => ?_⟩, fun ⟨c, z⟩ => z ▸ funext fun k => show c * _ - c * _ * a * _ = 0 by linear_combination (-c * ξ (o.succAbove k)) * e⟩
  rcases Fin.eq_self_or_eq_succAbove o k with rfl | ⟨k, rfl⟩
  exacts [by simp [mul_assoc, e], (sub_eq_zero.1 (congrFun z k)).symm]
theorem quotientMatrix_intertwines_and_trace_eq_sub_one {J : Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) R} (j : J *ᵥ ξ = ξ) : (∀ w, iP ξ o a (J *ᵥ w) = iQ ξ o a J *ᵥ iP ξ o a w) ∧ (iQ ξ o a J).trace = J.trace - 1 := by
  refine ⟨fun w => ?_, ?_⟩
  · obtain ⟨s, z⟩ := (quotientProjection_eq_zero_iff_smul e (w - o.insertNth 0 (iP ξ o a w))).1 (by rw [map_sub, quotientProjection_insertNth_zero, sub_self])
    generalize iP ξ o a w = v at z
    rw [← eq_sub_iff_add_eq.1 z, mulVec_add, mulVec_smul, j, map_add, (quotientProjection_eq_zero_iff_smul e _).2 ⟨s, rfl⟩, zero_add]
    funext k
    simp [iP, iQ, mulVec, dotProduct, Fin.sum_univ_succAbove _ o, sub_mul, Finset.sum_mul, mul_right_comm _ (v _)]
  · have := congrFun j o
    simp only [mulVec, dotProduct, Fin.sum_univ_succAbove _ o] at this
    simp only [trace, diag, iQ, of_apply, Fin.sum_univ_succAbove _ o, Finset.sum_sub_distrib, mul_right_comm _ a, ← Finset.sum_mul]
    linear_combination -a * this + (J o o - 1) * e
end
theorem vecMulVec_mem_of_irreducible_part {K H : Type} [Field K] [AddCommGroup H] [Module K H] {r : ℕ} (ι : H →ₗ[K] Fin r → K) (i : Function.Injective ι) (A : Submodule K (Matrix (Fin r) (Fin r) K)) (m : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A)
    (T : Set (End K H × Matrix (Fin r) (Fin r) K)) (t : ∀ z ∈ T, z.2 ∈ A ∧ (∀ v, z.2 *ᵥ ι v = ι (z.1 v)) ∧ ∀ z' ∈ T, ∀ v, (z.2 * z'.2 - z'.2 * z.2) *ᵥ v ∈ ι.range) (sp : span K (Prod.fst '' T) = ⊤)
    (d : 2 ≤ finrank K H) (k : ∀ v ∉ ι.range, ∃ a ∈ A, (∀ w, a *ᵥ w ∈ ι.range) ∧ a *ᵥ v ≠ 0) (z w) : vecMulVec (ι z) w ∈ A := by
  have s : ∀ B : End K H, ∃ a ∈ A, ∀ v, a *ᵥ ι v = ι (B v) := fun B => by
    induction sp.ge (mem_top (x := B)) using span_induction with
    | mem _ o => obtain ⟨y, o, rfl⟩ := o; exact ⟨_, (t y o).1, (t y o).2.1⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add _ _ _ _ a b => exact let ⟨a, c, e⟩ := a; let ⟨b, c', e'⟩ := b; ⟨_, add_mem c c', by simp [add_mulVec, e, e']⟩
    | smul c _ _ a => exact let ⟨a, c', e⟩ := a; ⟨_, smul_mem _ c c', by simp [smul_mulVec, e]⟩
  replace k : ∀ v ≠ 0, ∃ a ∈ A, (∀ w, a *ᵥ w ∈ ι.range) ∧ a *ᵥ v ≠ 0 := fun v n => (em _).elim (fun ⟨y, e⟩ => by
    obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one K (show y ≠ 0 by rintro rfl; exact n (e.symm.trans ι.map_zero))
    by_contra! c
    have q : ∀ B C : End K H, Commute B C := fun B C => Commute.span_left (R := K) (s := Prod.fst '' T) (fun _ ⟨b, m1, e1⟩ => Commute.span_right (R := K) (s := Prod.fst '' T) (fun _ ⟨b', m2, e2⟩ => e1 ▸ e2 ▸ LinearMap.ext fun u => i (by
      obtain ⟨a, a1, a2⟩ := s (f.smulRight u)
      have := c _ (m _ (sub_mem (m _ (t b m1).1 _ (t b' m2).1) (m _ (t b' m2).1 _ (t b m1).1)) a a1) fun w => mulVec_mulVec w _ a ▸ (t b m1).2.2 b' m2 _
      simpa [← mulVec_mulVec, ← e, a2, hf, sub_mulVec, (t b m1).2.1, (t b' m2).2.1, sub_eq_zero] using this)) C (sp.ge trivial)) B (sp.ge trivial)
    exact (finrank_le_one y fun u => ⟨f u, by simpa [hf] using LinearMap.congr_fun (q (f.smulRight y) (f.smulRight u)) y⟩).not_gt d) (k v)
  let L : (Fin r → K) →ₗ[K] Matrix (Fin r) (Fin r) K := ⟨⟨vecMulVec (ι z), vecMulVec_add _⟩, fun c => vecMulVec_smul c _⟩
  by_contra n
  obtain ⟨f, f1, f2⟩ := exists_dual_map_eq_bot_of_notMem (p := A.comap L) n inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv K _).surjective f
  obtain ⟨a, a1, a2, a3⟩ := k v (by rintro rfl; simp at f1)
  obtain ⟨g, hg⟩ := Projective.exists_dual_eq_one K a3
  obtain ⟨b, b1, b2⟩ := s ((g ∘ₗ ι).smulRight z)
  obtain ⟨u, hu⟩ := (dotProductEquiv K _).surjective (g ∘ₗ toLin' a)
  replace hu : ∀ y, u ⬝ᵥ y = g (a *ᵥ y) := LinearMap.congr_fun hu
  have : L u = b * a := toLin'.injective (LinearMap.ext fun y => by
    obtain ⟨y', e⟩ := a2 y
    simp [L, vecMulVec_mulVec, hu, -mulVec_mulVec, (mulVec_mulVec y b a).symm, ← e, b2])
  exact one_ne_zero (hg.symm.trans ((hu v).symm.trans ((dotProduct_comm _ _).trans (f2.le ⟨u, show L u ∈ A from this ▸ m _ b1 _ a1, rfl⟩))))
section
variable {V R : Type} [Group V] [CommRing R] (χ : V →* R) (v c b : V → R)
def IsCupProductPrimitive : Prop := ∀ s t, b (s * t) = b s + b t + v s * χ s * c t
def iT (y : V) : R := (χ y - 1) * b y - v y * χ y * c y
variable {χ v c b} {χ' : V →* R}
theorem cupProductPrimitive_conj (k : χ * χ' = 1) (hv : g3c χ' v) (hc : g3c χ c) (hb : IsCupProductPrimitive χ v c b) (w y : V) : χ (w * y * w⁻¹) = χ y ∧ iT χ v c b (w * y * w⁻¹) = iT χ v c b y ∧
    (χ y = 1 → v y = 0 → b (w * y * w⁻¹) = b y + v w * χ w * c y) := by
  replace k : ∀ y, χ y * χ' y = 1 := DFunLike.congr_fun k
  have e : χ (w * y * w⁻¹) = χ y := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have q := hb (w * y * w⁻¹) w
  rw [inv_mul_cancel_right, hb, e, twisted_cocycle_conj hv] at q
  refine ⟨e, ?_, fun a z => ?_⟩
  · rw [iT, iT, e, twisted_cocycle_conj hv, twisted_cocycle_conj hc]
    linear_combination -(χ y - 1) * q + c y * v w * χ w * k y - c y * v y * χ y * k w
  · have := k y
    rw [a, z] at q
    rw [a] at this
    linear_combination -q + v w * c w * this
variable [TopologicalSpace V] [TopologicalSpace R] {N : Type} [Group N] (a : N →* MulAut V) {h : ℕ}
def Fr (θ : V →* R) (π : (V → R) →ₗ[R] Fin h → R) (ρ : N →* Matrix (Fin h) (Fin h) R) : Prop := Continuous θ ∧ (∀ v, ∃ c ∈ ContinuousTwistedCocycles θ, π c = v) ∧ (∀ c ∈ ContinuousTwistedCocycles θ, π c = 0 ↔ c ∈ TwistedCoboundaries θ) ∧
  ∀ u, (∀ y, θ (a u y) = θ y) ∧ ∀ c ∈ ContinuousTwistedCocycles θ, c ∘ a u ∈ ContinuousTwistedCocycles θ ∧ π (c ∘ a u) = ρ u⁻¹ *ᵥ π c
variable {a} [IsTopologicalRing R]
theorem exists_invariant_bilinear_form_matrix [IsDomain R] {J : Type} [Fintype J] {y : J → V} (sm : ∀ l : V → R, (∀ s t, l (s * t) = l s + l t) → ∑ j, l (y j) = 0) (per : ∀ u, ∃ σ : Equiv.Perm J, ∀ j, IsConj (y (σ j)) (a u (y j)))
    (k : χ * χ' = 1) {π π' : (V → R) →ₗ[R] Fin h → R} {ρ ρ'} (F : Fr a χ π ρ) (F' : Fr a χ' π' ρ') (pr : ∀ v ∈ ContinuousTwistedCocycles χ', ∀ c ∈ ContinuousTwistedCocycles χ, ∃ b, IsCupProductPrimitive χ v c b) {t : R} (t0 : t ≠ 0) {n : J → R} (hn : ∀ j, n j * (χ (y j) - 1) = t) :
    ∃ B : Matrix (Fin h) (Fin h) R, (∀ u, (ρ' u)ᵀ * B * ρ u = B) ∧ ∀ v ∈ ContinuousTwistedCocycles χ', ∀ c ∈ ContinuousTwistedCocycles χ, ∀ b, IsCupProductPrimitive χ v c b → π' v ⬝ᵥ B *ᵥ π c = ∑ j, n j * iT χ v c b (y j) := by
  have k' : ∀ y, χ y * χ' y = 1 := DFunLike.congr_fun k
  choose! β hβ using pr
  have uq : ∀ (v : ContinuousTwistedCocycles χ') (c : ContinuousTwistedCocycles χ) b, IsCupProductPrimitive χ v c b → ∑ j, n j * iT χ v c (β v c) (y j) = ∑ j, n j * iT χ v c b (y j) := fun v c b o => by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← mul_zero t, ← sm (β v c - b) fun s u => by simp only [Pi.sub_apply, hβ _ v.2 _ c.2 s u, o s u]; ring, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [iT, ← hn j, Pi.sub_apply]; ring
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ContinuousTwistedCocycles χ' →ₗ[R] ContinuousTwistedCocycles χ →ₗ[R] R, ∀ v c b, IsCupProductPrimitive χ v.1 c.1 b → Φ v c = ∑ j, n j * iT χ v c b (y j) := ⟨.mk₂ R (fun v c => ∑ j, n j * iT χ v c (β v c) (y j))
    (fun v w c => (uq (v + w) c (β v c + β w c) fun s u => by simp [hβ _ v.2 _ c.2 s u, hβ _ w.2 _ c.2 s u]; ring).trans (by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by simp [iT]; ring))
    (fun r v c => (uq (r • v) c (r • β v c) fun s u => by simp [hβ _ v.2 _ c.2 s u]; ring).trans (by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [iT]; ring))
    (fun v c d => (uq v (c + d) (β v c + β v d) fun s u => by simp [hβ _ v.2 _ c.2 s u, hβ _ v.2 _ d.2 s u]; ring).trans (by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by simp [iT]; ring))
    (fun r v c => (uq v (r • c) (r • β v c) fun s u => by simp [hβ _ v.2 _ c.2 s u]; ring).trans (by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [iT]; ring)), uq⟩
  have dc : ∀ {θ : V →* R} {π ρ} (F : Fr a θ π ρ), ∃ e : Fin h → ContinuousTwistedCocycles θ, ∀ c : ContinuousTwistedCocycles θ, ∃ s : R, c = s • ⟨_, character_sub_one_mem_Zc F.1⟩ + ∑ l, π c l • e l := fun {θ π ρ} F => by
    choose e e1 e2 using fun l => F.2.1 (Pi.single l 1)
    refine ⟨fun l => ⟨_, e1 l⟩, fun c => (mem_span_singleton.1 ((F.2.2.1 _ (c - ∑ l, π c l • ⟨_, e1 l⟩).2).1 ?_)).imp fun s o => (eq_sub_iff_add_eq.1 (Subtype.ext o)).symm⟩
    ext l
    simp [e2, Pi.single_apply]
  obtain ⟨e, he⟩ := dc F
  obtain ⟨e', he'⟩ := dc F'
  have z1 : ∀ v, Φ v ⟨_, character_sub_one_mem_Zc F.1⟩ = 0 := fun v => (hΦ v _ (fun s => v.1 s * χ s) fun s u => by
    simp only [(mem_Zc_iff_continuous_cocycle.1 v.2).2, map_mul]; linear_combination v.1 u * χ u * k' s).trans (Finset.sum_eq_zero fun j _ => by simp only [iT]; ring)
  have z2 : ∀ c, Φ ⟨_, character_sub_one_mem_Zc F'.1⟩ c = 0 := fun c => (hΦ _ c (-c.1) fun s u => by
    simp only [Pi.neg_apply, (mem_Zc_iff_continuous_cocycle.1 c.2).2]; linear_combination -c.1 u * k' s).trans (Finset.sum_eq_zero fun j _ => by simp only [iT, Pi.neg_apply]; linear_combination -n j * c.1 (y j) * k' (y j))
  have q : ∀ (v : ContinuousTwistedCocycles χ') (c : ContinuousTwistedCocycles χ), π' v ⬝ᵥ (of fun i l => Φ (e' i) (e l)) *ᵥ π c = Φ v c := fun v c => by
    obtain ⟨s, o⟩ := he c
    obtain ⟨s', o'⟩ := he' v
    generalize π c = w at o
    generalize π' v = w' at o'
    rw [o', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, z2, o, map_add, map_smul, z1]
    simpa [dotProduct, mulVec, Finset.mul_sum, mul_comm, mul_left_comm] using Finset.sum_comm
  refine ⟨_, fun u => Matrix.ext fun i l => ?_, fun v m c m' b o => (q ⟨v, m⟩ ⟨c, m'⟩).trans (hΦ _ _ b o)⟩
  obtain ⟨v, m, e1⟩ := F'.2.1 (Pi.single i 1)
  obtain ⟨c, m', e2⟩ := F.2.1 (Pi.single l 1)
  obtain ⟨a1, a2⟩ := (F'.2.2.2 u⁻¹).2 v m
  obtain ⟨b1, b2⟩ := (F.2.2.2 u⁻¹).2 c m'
  obtain ⟨σ, hσ⟩ := per u⁻¹
  have x := (F.2.2.2 u⁻¹).1
  have := (q ⟨_, a1⟩ ⟨_, b1⟩).trans ((hΦ _ _ (β v c ∘ a u⁻¹) fun s t => by simp only [Function.comp_apply, map_mul (a u⁻¹), hβ v m c m' _ _, x]).trans (((Finset.sum_congr rfl fun j _ => by
    obtain ⟨w, o⟩ := isConj_iff.1 (hσ j)
    obtain ⟨c1, c2, -⟩ := cupProductPrimitive_conj k (mem_Zc_iff_continuous_cocycle.1 m).2 (mem_Zc_iff_continuous_cocycle.1 m').2 (hβ v m c m') w (y (σ j))
    rw [o] at c1 c2
    rw [← c2, show n j = n (σ j) from mul_right_cancel₀ (right_ne_zero_of_mul (hn j ▸ t0)) ((hn j).trans (by rw [← hn (σ j), ← c1, x])), iT, iT, x]
    rfl).trans (Equiv.sum_comp σ fun j => n j * iT χ v c (β v c) (y j))).trans ((q ⟨v, m⟩ ⟨c, m'⟩).trans (hΦ _ _ _ (hβ v m c m'))).symm))
  dsimp only at this
  rw [a2, b2, e1, e2, inv_inv, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc] at this
  simpa using this
end
end ProPGrothendieck.IR.LogKillsPowerClasses
