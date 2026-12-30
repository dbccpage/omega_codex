import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.Selmer
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
namespace ArtinAllFields.EF.MC.GreenLemmaOverField.ChebotarevFrobenius
open ArtinSoluble Module MatRep Matrix Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {Λ k ι J : Type} [CommRing Λ] [CA.IsCNL Λ] [Field k] [Algebra Λ k] [Fintype ι] [DecidableEq ι]
  [Fintype J] {T : F.Lev} {r r' : MatRep F.G ι k} {g s φ : F.G} {a : k} {e ℓ : ι → k}

variable (T) in
def Near (φ g : F.G) : Prop := ∃ x n : F.G, ↑n ∈ ramKer F.G T.set ∧ φ * x = x * g * n

theorem exists_near (T : F.Lev) (e : F.ε g = 1) : ∃ q, Fresh q T ∧ Near T (frob q) g := by
  obtain ⟨q, o, d, -, n, r, e', -⟩ := chebotarev T.isLevel.1 g.2 Set.countable_empty
  obtain ⟨v, x, m, hx⟩ : ∃ v : F.Prime, ∃ x ∈ F.G, x • q.w = v.place := ⟨_, _, F.mover_mem q.w, F.mover_smul q.w⟩
  have fr := (isFrob_frob v).smul (inv_mem m)
  rw [← hx, inv_smul_smul, o.isFrob.isFrob_iff] at fr
  refine ⟨v, ⟨fun h => n x (hx ▸ T.mem_primes.1 h), ?_, fun y h => ?_⟩, ⟨x, m⟩, _, ?_, (mul_inv_cancel_left ..).symm⟩
  · rw [Deep, ← hx]; exact ((o.isFrob.isDeep_iff o.moving.not_mem_pPlaces).2 (e'.trans e)).smul m
  · rw [← hx, Place.mem_D_smul] at h
    exact (F.G.mul_mem_cancel_left (inv_mem m)).1 ((F.G.mul_mem_cancel_right m).1 (d h))
  · simpa [mul_assoc] using mul_mem r (I_le_ramKer F.G (S := T.set) (by simpa using n 1) fr)

theorem Near.isConj (h : Near T φ g) {G : Type} [Group G] (f : F.G →* G) (u : ∀ n : F.G, ↑n ∈ ramKer F.G T.set → f n = 1) : IsConj (f φ) (f g) := by
  obtain ⟨x, n, m, e⟩ := h
  exact (isConj_iff.2 ⟨f x, mul_inv_eq_of_eq_mul (by simpa [u n m] using congrArg f e.symm)⟩).symm

theorem Near.move (h : Near T φ g) (rep : r.IsRep Λ T.set) (ne : ℓ ≠ 0) (fix : ℓ ᵥ* r φ = ℓ) :
    ∃ l ≠ 0, l ᵥ* r g = l ∧ ∀ m ∈ r.cocycles Λ T.set, ℓ ⬝ᵥ m φ = l ⬝ᵥ m g := by
  obtain ⟨x, n, hn, e⟩ := h
  refine ⟨ℓ ᵥ* r x, fun z => ne ?_, ?_, fun m (hm : IsContCocycle _ _ _ _) => ?_⟩
  · simpa [← map_mul] using congrArg (· ᵥ* r x⁻¹) z
  · simpa only [map_mul, rep.ramKer T.isLevel.stable hn, mul_one, ← vecMul_vecMul, fix] using congrArg (ℓ ᵥ* r ·) e.symm
  · have := congrArg (ℓ ⬝ᵥ m ·) e
    simp only [hm.mul, hm.ramKer T.isLevel.stable hn, lin_apply, dotProduct_add, dotProduct_mulVec, fix, dotProduct_zero] at this
    linear_combination this

theorem line {M : Matrix ι ι k} (h : M.charpoly.derivative.eval 1 ≠ 0) (ne : e ≠ 0) (a : M *ᵥ e = e) (b : M *ᵥ ℓ = ℓ) : ∃ t : k, t • e = ℓ := by
  have le := LinearMap.finrank_eigenspace_le M.mulVecLin 1
  rw [charpoly_mulVecLin] at le
  replace le := le.trans (not_lt.1 fun l => h ((Polynomial.one_lt_rootMultiplicity_iff_isRoot M.charpoly_monic.ne_zero).1 l).2)
  rw [← Submodule.mem_span_singleton, Submodule.eq_of_le_of_finrank_le (by simpa using a) (le.trans (finrank_span_singleton (K := k) ne).ge)]
  simpa using b

omit [CA.IsCNL Λ] in
theorem tate_scalar (h : r s = a • 1) (ne : a ≠ 0) (e : eps p s = 1) : r.tate Λ s = a⁻¹ • 1 := by
  have : r s⁻¹ = a⁻¹ • 1 := (eq_inv_smul_iff₀ ne).2 (by rw [← smul_one_mul, ← h, ← map_mul, mul_inv_cancel, map_one])
  simp [tate_apply, epsChar_eq_one e, this]

omit [CA.IsCNL Λ] in
theorem tate_irr (irr : Submodule.span k (Set.range r) = ⊤) : Submodule.span k (Set.range (r.tate Λ)) = ⊤ := by
  suffices ⊤ ≤ (Submodule.span k (Set.range (r.tate Λ))).comap (transposeLinearEquiv ι ι k k).toLinearMap from
    eq_top_iff.2 fun M _ => this (x := Mᵀ) trivial
  refine irr.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ?_))
  exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ (epsChar F.G Λ k g⁻¹).ne_zero).1 (Submodule.subset_span ⟨g⁻¹, by rw [tate_apply, inv_inv]; rfl⟩))

omit [CA.IsCNL Λ] in
theorem tate_fix (ε : eps p g = 1) : e ᵥ* r.tate Λ g = e ↔ r g *ᵥ e = e := by
  rw [tate_apply, epsChar_eq_one ε, Units.val_one, one_smul, vecMul_transpose]
  exact ⟨fun h => by simpa [← map_mul] using congrArg (r g *ᵥ ·) h.symm, fun h => by simpa [← map_mul] using congrArg (r g⁻¹ *ᵥ ·) h.symm⟩

variable {H : Subgroup F.G} [nor : H.Normal] (comm : ∀ g, (g * s)⁻¹ * (s * g) ∈ H) (one : ∀ h ∈ H, r h = 1) (sc : r s = a • 1) (sq : a ^ 2 ≠ 1)
  (irr : Submodule.span k (Set.range r) = ⊤) (ne : ℓ ≠ 0)
include comm one sc sq irr ne

theorem detect {I m} (hm : IsContCocycle Λ r.lin I m) (z : ∀ h ∈ H, ℓ ⬝ᵥ m h = 0) : m ∈ LinearMap.range (cobd r.lin) := by
  suffices ∀ h ∈ H, m h = 0 from Annihilation.sah_lemma₃ hm sc (fun e => sq (by rw [e, one_pow])) fun g => this _ (comm g)
  intro h hh
  have all : ∀ M ∈ Submodule.span k (Set.range r), ℓ ⬝ᵥ M *ᵥ m h = 0 := fun M hM => by
    induction hM using Submodule.span_induction with
    | mem _ m => obtain ⟨g, rfl⟩ := m; rw [← lin_apply, ← hm.conj g (by simp [one h hh])]; exact z _ (nor.conj_mem h hh g)
    | zero => simp
    | add _ _ _ _ a b => simp [add_mulVec, a, b]
    | smul _ _ _ a => simp [smul_mulVec, a]
  obtain ⟨j, hj : ℓ j ≠ 0⟩ := Function.ne_iff.1 ne
  ext i
  simpa [single_mulVec, dotProduct, Function.update_apply, hj] using all (single j i 1) (irr.ge trivial)

theorem quadratic (ε : ∀ h ∈ H, eps p h = 1) (εs : eps p s = 1) (ne' : e ≠ 0) {I} {m y : J → F.G → ι → k}
    (hm : ∀ j, IsContCocycle Λ r.lin I (m j)) (hy : ∀ j, IsContCocycle Λ (r.tate Λ).lin I (y j))
    (li : ∀ t : J → k, ∑ j, t j • m j ∈ LinearMap.range (cobd r.lin) → ∀ j, t j = 0)
    (z : ∀ h ∈ H, ∑ j, e ⬝ᵥ y j (h * g) * ℓ ⬝ᵥ m j (h * g) = 0) (j) : y j ∈ LinearMap.range (cobd (r.tate Λ).lin) := by
  have a0 : a ≠ 0 := fun z => ne (by simpa [← map_mul, z] using congrArg (ℓ ᵥ* · ᵥ* r s⁻¹) sc)
  have one' (h) (hh : h ∈ H) : r.tate Λ h = 1 := by simpa using tate_scalar (Λ := Λ) ((one h hh).trans (one_smul k _).symm) one_ne_zero (ε h hh)
  have sc' := tate_scalar (Λ := Λ) sc a0 εs
  have alt {h h'} (a : h ∈ H) (b : h' ∈ H) : ∑ j, e ⬝ᵥ y j h * ℓ ⬝ᵥ m j h' + ∑ j, e ⬝ᵥ y j h' * ℓ ⬝ᵥ m j h = 0 := by
    have z₀ := z 1 (one_mem _)
    have z₁ := z h a
    have z₂ := z h' b
    have z₃ := z _ (mul_mem a b)
    rw [one_mul] at z₀
    rw [mul_assoc] at z₃
    simp only [(hm _).mul, (hy _).mul, lin_apply, one _ a, one _ b, one' _ a, one' _ b, one_mulVec, dotProduct_add, mul_add, add_mul,
      Finset.sum_add_distrib] at z₁ z₂ z₃
    linear_combination z₃ - z₁ - z₂ + z₀
  refine detect comm one' sc' (by rwa [inv_pow, inv_ne_one]) (tate_irr irr) ne' (hy j) fun h hh => li (e ⬝ᵥ y · h) ?_ j
  refine detect comm one sc sq irr ne ((contCocycles Λ r.lin I).sum_mem fun j _ => Submodule.smul_mem _ _ (hm j)) fun h' hh' => ?_
  have := alt hh (nor.conj_mem h' hh' s)
  simp only [(hm _).conj s (x := h') (by simp [one _ hh']), (hy _).conj s (x := h') (by simp [one' _ hh']), lin_apply, sc, sc', smul_mulVec, one_mulVec,
    dotProduct_smul, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum] at this
  rw [eq_neg_of_add_eq_zero_right (alt hh hh'), smul_neg, ← sub_eq_add_neg, ← sub_smul, smul_eq_zero] at this
  simpa [dotProduct_sum] using this.resolve_left fun z => sq (by linear_combination a * z + mul_inv_cancel₀ a0)

end ArtinAllFields.EF.MC.GreenLemmaOverField.ChebotarevFrobenius
