import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside
import Gln.AnabelianGeometry.CoveringTowers.First.Symplectic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Dichotomy

open Matrix Symplectic IsLocalRing

variable {l K : Type*} [Fintype l] [DecidableEq l] [Field K]

section SquareZero

variable {A : Type*} [Ring A] [Algebra K A] (h2 : (2 : K) ≠ 0) {S : Subalgebra K A} {N : A}
  (hN : N * N = 0)

include h2 in
theorem mem_of_add_self_mem {X : A} (h : X + X ∈ S) : X ∈ S :=
  (S.toSubmodule.smul_mem_iff h2).1 (by rwa [two_smul])

include h2 hN in
theorem bracket_mem (h : ∀ X ∈ S, ∃ Y ∈ S, (1 + N) * X = Y * (1 + N)) {X : A} (hX : X ∈ S) :
    N * X - X * N ∈ S := by
  have hN' (Y : A) : N * (N * Y) = 0 := by rw [← mul_assoc, hN, zero_mul]
  have hD : ∀ X ∈ S, N * X - X * N - N * X * N ∈ S := fun X hX => by
    obtain ⟨Y, hY, e⟩ := h X hX
    have : Y = (1 + N) * X * (1 - N) := by rw [e]; noncomm_ring [hN]
    convert S.sub_mem hY hX using 1
    rw [this]
    noncomm_ring
  have : N * X * N ∈ S := mem_of_add_self_mem h2 <| by
    convert S.neg_mem (hD _ (hD X hX)) using 1
    noncomm_ring [hN, hN']
  simpa using S.add_mem (hD X hX) this

include h2 hN in
theorem conj_mem (h : ∀ X ∈ S, N * X - X * N ∈ S) {X : A} (hX : X ∈ S) :
    (1 + N) * X * (1 + -N) ∈ S := by
  have hN' (Y : A) : N * (N * Y) = 0 := by rw [← mul_assoc, hN, zero_mul]
  have : N * X * N ∈ S := mem_of_add_self_mem h2 <| by
    convert S.neg_mem (h _ (h X hX)) using 1
    noncomm_ring [hN, hN']
  convert S.sub_mem (S.add_mem hX (h X hX)) this using 1
  noncomm_ring

end SquareZero

theorem of_intCast (h2 : (2 : K) ≠ 0) (S : Subalgebra K (Matrix (l ⊕ l) (l ⊕ l) K))
    (hS : ∀ v : l ⊕ l → ℤ, ∀ X ∈ S, ∃ Y ∈ S,
      Symplectic.transvection (fun i => (v i : K)) 1 * X = Y * Symplectic.transvection (fun i => (v i : K)) 1) :
    S = ⊥ ∨ S = ⊤ := by
  let B : (l ⊕ l → K) →ₗ[K] (l ⊕ l → K) →ₗ[K] Matrix (l ⊕ l) (l ⊕ l) K :=
    (vecMulVecBilin K K).compl₂ (J l K).vecMulLinear
  have hB (v : l ⊕ l → K) (a : K) : Symplectic.transvection v a = 1 + a • B v v := rfl
  have hsq (v : l ⊕ l → K) : B v v * B v v = 0 := by
    change vecMulVec v (v ᵥ* J l K) * vecMulVec v (v ᵥ* J l K) = 0
    rw [vecMulVec_mul_vecMulVec, ← dotProduct_mulVec, ← form, form_self]
    simp
  let L : Submodule K (Matrix (l ⊕ l) (l ⊕ l) K) :=
    ⨅ X ∈ S, S.toSubmodule.comap (LinearMap.mulRight K X - LinearMap.mulLeft K X)
  have hL (N) : N ∈ L ↔ ∀ X ∈ S, N * X - X * N ∈ S := by simp [L]
  have hint (w : l ⊕ l → K) (v : l ⊕ l → ℤ) (e : w = fun i => (v i : K)) : L.mkQ (B w w) = 0 :=
    (Submodule.Quotient.mk_eq_zero L).2 <| (hL _).2 fun X hX =>
      bracket_mem h2 (hsq w) (by simpa only [hB, one_smul, ← e] using hS v) hX
  have hzero : (B + B.flip).compr₂ L.mkQ = 0 := by
    refine LinearMap.ext_basis (Pi.basisFun K _) (Pi.basisFun K _) fun i j => ?_
    have h1 (i : l ⊕ l) := hint (Pi.single i 1) (Pi.single i 1) (by ext; simp [Pi.single_apply])
    have := hint (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 + Pi.single j 1)
      (by ext; simp [Pi.single_apply])
    simp only [map_add, LinearMap.add_apply, h1, zero_add, add_zero] at this
    simpa [add_comm] using this
  refine subalgebra_eq_bot_or_top h2 S fun v a X hX => ?_
  have hv : B v v ∈ L := (L.smul_mem_iff h2).1 <| by
    rw [two_smul]
    exact (Submodule.Quotient.mk_eq_zero L).1 (LinearMap.congr_fun₂ hzero v v)
  rw [hB, hB, neg_smul]
  exact conj_mem h2 (by simp [hsq]) ((hL _).1 (L.smul_mem a hv)) hX

section Reduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (V : ValuationSubring K)
  (S : Subalgebra K (Matrix ι ι K))

noncomputable def reduction : Subalgebra (ResidueField V) (Matrix ι ι (ResidueField V)) where
  toSubsemiring := (S.toSubsemiring.comap V.subtype.mapMatrix).map (residue V).mapMatrix
  algebraMap_mem' c := by
    obtain ⟨c, rfl⟩ := residue_surjective c
    refine ⟨diagonal fun _ => c, ?_, diagonal_map (map_zero _)⟩
    change (diagonal fun _ => c).map V.subtype ∈ S
    rw [diagonal_map (map_zero _)]
    exact S.algebraMap_mem c

variable {V S}

theorem mem_reduction {Y : Matrix ι ι (ResidueField V)} :
    Y ∈ reduction V S ↔ ∃ X : Matrix ι ι V, X.map V.subtype ∈ S ∧ X.map (residue V) = Y :=
  Iff.rfl

theorem eq_top_of_reduction (h : reduction V S = ⊤) : S = ⊤ := by
  choose X hS hX using fun Y => mem_reduction.1 (h ▸ Algebra.mem_top : Y ∈ reduction V S)
  have := Burnside.span_map_eq_top V.subtype
    ((Burnside.span_map_eq_top_iff (residue V) X).1 (by simp [hX]))
  rw [← Algebra.toSubmodule_eq_top, eq_top_iff, ← this, Submodule.span_le]
  exact Set.range_subset_iff.2 hS

theorem eq_bot_of_reduction (h : reduction V S = ⊥) : S = ⊥ := by
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · exact Subsingleton.elim _ _
  have : Nonempty ι := ⟨i⟩
  suffices key : ∀ X ∈ S, X i i = 0 → X = 0 from eq_bot_iff.2 fun X hX =>
    ⟨X i i, (sub_eq_zero.1 (key _ (S.sub_mem hX (S.algebraMap_mem (X i i)))
      (by simp [algebraMap_matrix_apply]))).symm⟩
  intro X hX hi
  obtain ⟨⟨a, b⟩, hab⟩ := Finite.exists_max fun x : ι × ι => V.valuation (X x.1 x.2)
  by_cases h0 : X a b = 0
  · ext j k
    simpa [h0] using hab (j, k)
  let Y : Matrix ι ι V := .of fun j k => ⟨(X a b)⁻¹ * X j k, V.mem_of_valuation_le_one _ <| by
    rw [map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hab (j, k)) zero_le⟩
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (h ▸ mem_reduction.2 ⟨Y, S.smul_mem hX (X a b)⁻¹, rfl⟩)
  have h1 : Y i i = 0 := Subtype.ext (by simp [Y, hi])
  have h2 : Y a b = 1 := Subtype.ext (by simp [Y, h0])
  obtain rfl : c = 0 := by simpa [algebraMap_matrix_apply, h1] using congr_fun₂ hc i i
  simpa [h2] using congr_fun₂ hc a b

end Reduction

theorem eq_bot_or_eq_top {R R₀ : Type*} [CommRing R] [IsLocalRing R] [CommRing R₀] [Nontrivial R₀]
    (π : R →+* R₀) (f : R →+* K) (h2 : IsUnit (2 : R)) (S : Subalgebra K (Matrix (l ⊕ l) (l ⊕ l) K))
    (hS : ∀ v : l ⊕ l → R₀, ∃ u : Matrix (l ⊕ l) (l ⊕ l) R, u.map π = Symplectic.transvection v 1 ∧
      ∀ X ∈ S, ∃ Y ∈ S, u.map f * X = Y * u.map f) : S = ⊥ ∨ S = ⊤ := by
  obtain ⟨V, φ, hφ, rfl⟩ : ∃ (V : ValuationSubring K) (φ : R →+* V), IsLocalHom φ ∧ f = V.subtype.comp φ := by
    obtain ⟨V, _, h⟩ := exists_factor_valuationRing f
    exact ⟨V, _, h, rfl⟩
  refine (of_intCast ?_ (reduction V S) fun v X hX => ?_).imp eq_bot_of_reduction eq_top_of_reduction
  · simpa only [map_ofNat] using (h2.map ((residue V).comp φ)).ne_zero
  obtain ⟨X, hXS, rfl⟩ := mem_reduction.1 hX
  obtain ⟨u, hu, h⟩ := hS fun i => v i
  obtain ⟨Y, hY, e⟩ := h _ hXS
  have hres : (u.map φ).map (residue V) = Symplectic.transvection (fun i => (v i : ResidueField V)) 1 := by
    have h₀ := transvection_map (Int.castRingHom R₀) v 1
    have h₁ := transvection_map (Int.castRingHom (ResidueField V)) v 1
    rw [map_one] at h₀ h₁
    refine .trans ?_ h₁
    ext i j
    have h₂ : π (u i j) = (Symplectic.transvection v 1 i j : ℤ) := congr_fun₂ (hu.trans h₀.symm) i j
    have := (residue_eq_zero_iff _).2 (map_nonunit φ (u i j - (Symplectic.transvection v 1 i j : ℤ))
      fun h => (h.map π).ne_zero (by simp [h₂]))
    simpa [sub_eq_zero] using this
  obtain ⟨w, hw⟩ : IsUnit (u.map φ) := by
    rw [isUnit_iff_isUnit_det, ← isUnit_map_iff (residue V), RingHom.map_det, RingHom.mapMatrix_apply, hres]
    exact SymplecticGroup.symplectic_det (transvection_mem _ _)
  rw [RingHom.coe_comp, ← Matrix.map_map, ← hw] at e
  refine ⟨_, mem_reduction.2 ⟨w.val * X * w⁻¹.val, ?_, rfl⟩, ?_⟩
  · rwa [Matrix.map_mul, Matrix.map_mul, e, mul_assoc, ← Matrix.map_mul, w.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · rw [← hres, ← hw, ← Matrix.map_mul, ← Matrix.map_mul, Units.inv_mul_cancel_right]

theorem scalar_or_span_eq_top {O R R₀ : Type*} [Monoid O] [CommRing R] [IsLocalRing R] [CommRing R₀]
    [Nontrivial R₀] (π : R →+* R₀) (f : R →+* K) (h2 : IsUnit (2 : R))
    (r : O →* Matrix (l ⊕ l) (l ⊕ l) R)
    (hr : ∀ v : l ⊕ l → R₀, ∃ u : Matrix (l ⊕ l) (l ⊕ l) R, u.map π = Symplectic.transvection v 1 ∧
      ∀ z, ∃ z', u * r z = r z' * u) :
    (∀ z, ∃ c : K, (r z).map f = c • 1) ∨ Submodule.span K (Set.range fun z => (r z).map f) = ⊤ := by
  have hspan : (Algebra.adjoin K (Set.range fun z => (r z).map f)).toSubmodule = _ :=
    Burnside.adjoin_range_toSubmodule (f.mapMatrix.toMonoidHom.comp r)
  refine (eq_bot_or_eq_top π f h2 (Algebra.adjoin K (Set.range fun z => (r z).map f))
    fun v => ?_).imp (fun h z => ?_) fun h => hspan.symm.trans (Algebra.toSubmodule_eq_top.2 h)
  · obtain ⟨u, hu, h⟩ := hr v
    refine ⟨u, hu, fun X hX => ?_⟩
    induction hX using Algebra.adjoin_induction with
    | mem X hX =>
      obtain ⟨z, rfl⟩ := hX
      obtain ⟨z', e⟩ := h z
      exact ⟨_, Algebra.subset_adjoin ⟨z', rfl⟩, by simp only [← Matrix.map_mul, e]⟩
    | algebraMap c => exact ⟨_, Subalgebra.algebraMap_mem _ c, (Algebra.commutes _ _).symm⟩
    | add _ _ _ _ h h' =>
      obtain ⟨⟨Y, hY, e⟩, Y', hY', e'⟩ := And.intro h h'
      exact ⟨_, add_mem hY hY', SemiconjBy.add_right e e'⟩
    | mul _ _ _ _ h h' =>
      obtain ⟨⟨Y, hY, e⟩, Y', hY', e'⟩ := And.intro h h'
      exact ⟨_, mul_mem hY hY', SemiconjBy.mul_right e e'⟩
  · obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (h.le (Algebra.subset_adjoin ⟨z, rfl⟩))
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Dichotomy
