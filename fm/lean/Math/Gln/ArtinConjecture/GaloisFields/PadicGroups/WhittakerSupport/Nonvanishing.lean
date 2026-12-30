import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.EigenFunctional
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TorusConjugationUnipotent
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem exists_inKm_of_one_le {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} (hm : 1 ≤ m) (X : IntegralLocalMatrix x n) :
    ∃ g : x.G n, InCongruenceSubgroup₂ ϖ m X g := by
  let M : IntegralLocalMatrix x n := 1 + (ϖO hϖ) ^ m • X
  have hdet : IsUnit M.det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
    have : (IsLocalRing.residue (OO x)).mapMatrix M = 1 := by
      simp only [M, map_add, map_one, RingHom.mapMatrix_apply]
      ext i j
      simp [residue_ϖO hϖ, zero_pow (by omega : m ≠ 0)]
    rw [this, det_one]; exact one_ne_zero
  refine ⟨⟨(ι x).mapMatrix M, (ι x).mapMatrix M⁻¹, by rw [← map_mul, Matrix.mul_nonsing_inv M hdet, map_one],
    by rw [← map_mul, Matrix.nonsing_inv_mul M hdet, map_one]⟩, ?_⟩
  show (ι x).mapMatrix M = _
  ext i j
  simp [M, RingHom.mapMatrix_apply, ι_apply, Matrix.one_apply, ϖO]
  split_ifs <;> simp

theorem inv_val_diag (t : Fin n → x.Kˣ) (Dg : x.G n) (hD : Dg.val = diagonal (fun i => (t i : x.K))) :
    (Dg⁻¹).val = diagonal (fun i => ((t i)⁻¹ : x.Kˣ) : Fin n → x.K) := by
  have e1 : Dg.val * diagonal (fun i => (((t i)⁻¹ : x.Kˣ) : x.K)) = 1 := by
    rw [hD, diagonal_mul_diagonal]
    convert diagonal_one using 2
    simp
  calc (Dg⁻¹).val = (Dg⁻¹).val * (Dg.val * diagonal (fun i => (((t i)⁻¹ : x.Kˣ) : x.K))) := by rw [e1, mul_one]
    _ = _ := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem exists_integral_lift_and_inverse {k0 : x.G n} (hk : k0 ∈ IntegralLinearSubgroup x n) : ∃ K0 K0i : IntegralLocalMatrix x n,
    (ι x).mapMatrix K0 = k0.val ∧ (ι x).mapMatrix K0i = (k0⁻¹).val ∧ K0i * K0 = 1 := by
  have h1 : ∀ i j, ‖k0.val i j‖ ≤ 1 := (SymplecticTransfer.mem_integralGLSubgroup.1 hk).1
  have h2 : ∀ i j, ‖(k0⁻¹).val i j‖ ≤ 1 := (SymplecticTransfer.mem_integralGLSubgroup.1 hk).2
  refine ⟨lift _ h1, lift _ h2, lift_map _ h1, lift_map _ h2, ?_⟩
  have e : (ι x).mapMatrix (lift _ h2 * lift _ h1) = (ι x).mapMatrix 1 := by
    rw [map_mul, map_one]
    change (lift _ h2).map (fun y => (y : x.K)) * (lift _ h1).map (fun y => (y : x.K)) = 1
    rw [lift_map, lift_map, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hinj : Function.Injective (ι x) := fun a b h => Subtype.ext h
  exact Matrix.map_injective hinj e

theorem conj_k0 {ϖ : x.Kˣ} {m : ℕ} {X : IntegralLocalMatrix x n} {h k0 : x.G n} (hh : InCongruenceSubgroup₂ ϖ m X h) {K0 K0i : IntegralLocalMatrix x n}
    (h1 : (ι x).mapMatrix K0 = k0.val) (h2 : (ι x).mapMatrix K0i = (k0⁻¹).val) :
    InCongruenceSubgroup₂ ϖ m (K0i * X * K0) (k0⁻¹ * h * k0) := by
  unfold InCongruenceSubgroup₂ at hh ⊢
  have e : (K0i * X * K0).map (fun y => (y : x.K)) = (k0⁻¹).val * X.map (fun y => (y : x.K)) * k0.val := by
    rw [← h1, ← h2]
    change (ι x).mapMatrix (K0i * X * K0) = _
    rw [map_mul, map_mul]; rfl
  rw [e, Units.val_mul, Units.val_mul, hh, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.mul_smul, Matrix.smul_mul]

theorem u_entry (t : Fin n → x.Kˣ) (Dg h : x.G n) (hD : Dg.val = diagonal (fun i => (t i : x.K))) (i j : Fin n) :
    (Dg * h * Dg⁻¹).val i j = (t i : x.K) * h.val i j * ((t j : x.K))⁻¹ := by
  rw [Units.val_mul, Units.val_mul, inv_val_diag t Dg hD, hD, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp

theorem not_irr_of_block {k : Type} [Field k] (M : Matrix (Fin n) (Fin n) k) (i : Fin n) (hi : i.val + 1 < n)
    (h : ∀ j l : Fin n, j ≤ i → i < l → M l j = 0) : ¬ Irreducible M.charpoly := by
  let b : Fin n → ℕ := fun l => if i < l then 1 else 0
  let i1 : Fin n := ⟨i.val + 1, hi⟩
  have hi1 : i < i1 := by rw [Fin.lt_iff_val_lt_val]; show i.val < i.val + 1; omega
  have bi : b i = 0 := by simp [b]
  have bi1 : b i1 = 1 := by simp only [b]; rw [if_pos hi1]
  have hb : M.BlockTriangular b := fun a c hca => by
    simp only [b] at hca
    by_cases hc : i < c
    · rw [if_pos hc] at hca; split_ifs at hca <;> omega
    · by_cases ha : i < a
      · exact h c a (not_lt.1 hc) ha
      · rw [if_neg hc, if_neg ha] at hca; omega
  have himg : Finset.image b Finset.univ = {0, 1} := by
    ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨l, rfl⟩; simp only [b]; split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨i, bi⟩
      · exact ⟨i1, bi1⟩
  rw [hb.charpoly, himg, Finset.prod_pair (by decide)]
  intro hirr
  have hne : ∀ a : ℕ, (∃ l, b l = a) → ¬ IsUnit (M.toSquareBlock b a).charpoly := by
    rintro a ⟨l, hl⟩ hu
    have hm := Matrix.charpoly_monic (M.toSquareBlock b a)
    have h1 := (Polynomial.Monic.isUnit_iff hm).1 hu
    have h2 := Matrix.charpoly_natDegree_eq_dim (M.toSquareBlock b a)
    rw [h1, Polynomial.natDegree_one] at h2
    have : Nonempty {x // b x = a} := ⟨⟨l, hl⟩⟩
    have := Fintype.card_pos (α := {x // b x = a})
    omega
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · exact hne 0 ⟨i, bi⟩ hu
  · exact hne 1 ⟨i1, bi1⟩ hu

theorem span_top (L : Lam x n) (a : L.V) (ha : a ≠ 0) :
    Submodule.span ℂ {w | ∃ g ∈ CenterMulIntegralPoints x n, w = L.ρ g a} = ⊤ := by
  set S := Submodule.span ℂ {w | ∃ g ∈ CenterMulIntegralPoints x n, w = L.ρ g a}
  have hS : ∀ g ∈ CenterMulIntegralPoints x n, ∀ w ∈ S, L.ρ g w ∈ S := by
    intro g hg w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨g', hg', rfl⟩ := hw
      apply Submodule.subset_span
      exact ⟨g * g', mul_mem_centreCompact hg hg', by rw [L.mul g hg g' hg']; rfl⟩
    | zero => rw [map_zero]; exact S.zero_mem
    | add w w' _ _ h1 h2 => rw [map_add]; exact S.add_mem h1 h2
    | smul c w _ h1 => rw [map_smul]; exact S.smul_mem c h1
  rcases L.irr S hS with h | h
  · exfalso; apply ha
    have : a ∈ S := Submodule.subset_span ⟨1, (ZKs x n).one_mem, by rw [L.one]; rfl⟩
    rw [h] at this; simpa using this
  · exact h

theorem exists_g0 (L : Lam x n) (a : L.V) (ha : a ≠ 0) (φ : L.V →ₗ[ℂ] ℂ) (hφ : φ ≠ 0) :
    ∃ g0 ∈ CenterMulIntegralPoints x n, φ (L.ρ g0 a) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hφ
  have : Submodule.span ℂ {w | ∃ g ∈ CenterMulIntegralPoints x n, w = L.ρ g a} ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro w ⟨g, hg, rfl⟩
    exact hc g hg
  rw [span_top L a ha, top_le_iff, LinearMap.ker_eq_top] at this
  exact this

end ArtinGaloisProofs.TorusConjugationUnipotent
