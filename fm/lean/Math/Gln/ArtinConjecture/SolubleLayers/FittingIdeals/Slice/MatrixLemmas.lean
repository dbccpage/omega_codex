import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.MatrixLines
namespace ArtinSoluble.R.Nine
open Polynomial Matrix Module

variable {κ ν Λ : Type} [Field κ] [Fintype ν] [DecidableEq ν] [CommRing Λ]

theorem span_of_smul {M N G G' : Type} [AddCommGroup M] [Module κ M] [AddCommGroup N] [Module κ N] (e : M ≃ₗ[κ] N)
    {u : G → M} {v : G' → N} (h : Submodule.span κ (Set.range u) = ⊤)
    (H : ∀ g, ∃ g', ∃ c : κ, c ≠ 0 ∧ v g' = c • e (u g)) : Submodule.span κ (Set.range v) = ⊤ := by
  rw [eq_top_iff, ← e.range, ← Submodule.map_top, ← h, Submodule.map_span_le]
  rintro _ ⟨g, rfl⟩
  obtain ⟨g', c, hc, h⟩ := H g
  exact (Submodule.smul_mem_iff _ hc).mp (Submodule.subset_span ⟨g', h⟩)

theorem exists_line {M : Matrix ν ν κ} (hM : M.charpoly.Separable) {β c : κ} (hβ : M.charpoly.IsRoot β) (hc : β * c = 1) :
    ∃ ℓ, IsLineMat 1 (c • M) ℓ 0 0 := by
  let φ : End κ (ν → κ) := toLin' M
  let T : End κ (ν → κ) := φ - β • 1
  have hT : ∀ v, toLin' (c • M) v - v = c • T v := fun v => by simp [T, φ, smul_sub, smul_smul, mul_comm c, hc]
  have hc0 : c ≠ 0 := right_ne_zero_of_mul_eq_one hc
  have h1 : finrank κ (φ.maxGenEigenspace β) ≤ 1 := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, charpoly_toLin']; exact rootMultiplicity_le_one_of_separable hM β
  have hle : LinearMap.ker T ≤ φ.maxGenEigenspace β := fun v hv => (End.mem_maxGenEigenspace _ _ _).mpr ⟨1, hv⟩
  have h2 : 1 ≤ finrank κ (LinearMap.ker T) := by
    rw [Submodule.one_le_finrank_iff, ← End.eigenspace_def]
    exact (End.hasEigenvalue_iff_isRoot_charpoly φ β).mpr (by rwa [charpoly_toLin'])
  have h3 := Submodule.finrank_mono hle
  have h4 := T.finrank_range_add_finrank_ker
  obtain ⟨l, hl0, hl⟩ := (LinearMap.range T).exists_le_ker_of_lt_top (Submodule.lt_top_of_finrank_lt_finrank (by omega))
  have h5 := Module.Dual.finrank_ker_add_one_of_ne_zero hl0
  have hr := Submodule.eq_of_le_of_finrank_le hl (by omega)
  have hk := Submodule.eq_of_le_of_finrank_le hle (by omega)
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : ν → κ, dotProductBilin κ κ ℓ = l := ⟨fun i => l (Pi.single i 1), by ext; simp⟩
  have hinj : ∀ v ∈ LinearMap.range T, T v = 0 → v = 0 := by
    rintro _ ⟨u, rfl⟩ e; exact hk.ge ((End.mem_maxGenEigenspace _ _ _).mpr ⟨2, e⟩)
  refine ⟨ℓ, isLineMat_iff.mpr ⟨LinearMap.surjective_of_ne_zero hl0, by simp, fun v => ?_, fun v hv e => ?_, fun v hv => ?_⟩⟩
  · rw [sub_zero, one_smul, ← sub_eq_zero, ← map_sub, hT, ← map_smul]; exact hl ⟨_, rfl⟩
  · rw [← sub_eq_zero, hT, smul_eq_zero_iff_right hc0] at e
    exact hinj v (hr.ge hv) e
  · obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective (f := T.restrict (p := LinearMap.range T) fun x _ => ⟨x, rfl⟩)
      ((injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext (hinj x x.2 (congrArg Subtype.val hx))) ⟨v, hr.ge hv⟩
    exact ⟨β • u.1, hl (β • u).2, by rw [hT, map_smul, smul_smul, mul_comm, hc, one_smul]; exact congrArg Subtype.val hu⟩

theorem isCoprime_of_map {k : Type} [Field k] {f g : Λ[X]} (hf : f.Monic) (π : Λ →+* k) (ι : Λ →+* κ)
    (hι : Function.Injective ι) (h : IsCoprime (f.map π) (g.map π)) : IsCoprime (f.map ι) (g.map ι) := by
  have key : ∀ (k : Type) [Field k] (π : Λ →+* k), IsCoprime (f.map π) (g.map π) ↔ π (f.resultant g) ≠ 0 := by
    intro k _ π
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := π) (p := g))
    rw [← isUnit_resultant_iff_isCoprime (hf.map π), ← resultant_map_map, hd, resultant_add_right_deg _ _ _ _ _ le_rfl,
      ← hf.natDegree_map π, (hf.map π).coeff_natDegree, one_pow, one_mul, isUnit_iff_ne_zero]
  rw [key] at h ⊢
  exact (map_ne_zero_iff ι hι).mpr fun e => h (by rw [e, map_zero])

theorem reverse_spec (π : Λ →+* κ) {H : Λ[X]} {k : ℕ} {e : κ} (he : e ≠ 0) (h0 : H.coeff 0 = 1) (hd : H.natDegree ≤ k)
    (h : H.map π = (1 - C e * X) ^ k) :
    H.natDegree = k ∧ H.reverse.Monic ∧ H.reverse.natDegree = k ∧ H.reverse.map π = (X - C e) ^ k := by
  have := π.domain_nontrivial
  have d1 : (1 - C e * X : κ[X]).natDegree = 1 := by compute_degree!
  have d : (H.map π).natDegree = k := by rw [h, natDegree_pow, d1, mul_one]
  have dH : H.natDegree = k := hd.antisymm (d ▸ natDegree_map_le)
  have t : H.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (.inr (by simp [h0]))
  refine ⟨dH, by rw [Monic, reverse_leadingCoeff, trailingCoeff, t, h0], by rw [reverse_natDegree, t, dH]; rfl, ?_⟩
  rw [reverse, ← reflect_map, dH.trans d.symm, ← reverse, h]
  clear d dH h hd
  induction k with
  | zero => simp [reverse]
  | succ k ih => rw [pow_succ, reverse_mul_of_domain, ih, reverse, d1, pow_succ]; simp

theorem eval₂_reflect_of_mul {R : Type} [CommRing R] (j : Λ →+* R) {x y : R} (h : y * x = 1) {H : Λ[X]} {k : ℕ}
    (hd : H.natDegree ≤ k) : (H.reflect k).eval₂ j y * x ^ k = H.eval₂ j x :=
  letI : Invertible x := ⟨y, h, by rwa [mul_comm]⟩
  eval₂_reflect_mul_pow j x k H hd

theorem reflect_charpolyRev [Nontrivial Λ] (M : Matrix ν ν Λ) : M.charpolyRev.reflect (Fintype.card ν) = M.charpoly := by
  rw [← reverse_charpoly, reverse, charpoly_natDegree_eq_dim, reflect_reflect]

theorem charpolyRev_lead [Nontrivial Λ] {M : Matrix ν ν Λ} (h : IsUnit M) :
    IsUnit M.charpolyRev.leadingCoeff ∧ M.charpolyRev.natDegree = Fintype.card ν := by
  have h0 : IsUnit (M.charpoly.coeff 0) :=
    isUnit_of_mul_isUnit_right (det_eq_sign_charpoly_coeff M ▸ (isUnit_iff_isUnit_det M).mp h)
  have t : M.charpoly.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (.inr h0.ne_zero)
  rw [← reverse_charpoly, reverse_leadingCoeff, trailingCoeff, reverse_natDegree, t]
  exact ⟨h0, by simp⟩

theorem charpoly_eq_of_inverse [IsDomain Λ] {M N N' : Matrix ν ν Λ} (hN : N' * N = 1) {c : Λ}
    (h : M.charpoly = C c * N.charpolyRev) : N'.charpoly = M.charpoly := by
  obtain ⟨c', h'⟩ : ∃ c', N'.charpoly = C c' * N.charpolyRev :=
    ⟨(-1) ^ Fintype.card ν * Ring.inverse N.det, by
      rw [← inv_eq_left_inv hN, charpoly_inv _ (IsUnit.of_mul_eq_one_right _ hN)]; simp⟩
  have a := congrArg leadingCoeff h
  have a' := congrArg leadingCoeff h'
  rw [(charpoly_monic _).leadingCoeff, leadingCoeff_mul, leadingCoeff_C] at a a'
  rw [h, h', show c = c' by linear_combination c * a' - c' * a]

end ArtinSoluble.R.Nine
