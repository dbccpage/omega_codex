import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Existence
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem eq_I_or_neg_I_of_mul_self {a : ℂ} (h : a * a = -1) : a = I ∨ a = -I := by
  have e : (a - I) * (a + I) = 0 := by
    have : (a - I) * (a + I) = a * a - I * I := by ring
    rw [this, h, I_mul_I]; ring
  rcases mul_eq_zero.1 e with e | e
  · exact Or.inl (sub_eq_zero.1 e)
  · exact Or.inr (eq_neg_of_add_eq_zero_left e)

theorem finite_commuting_sqrt_neg_one {B : Mat ℂ n} (h : B.charpoly.Separable) :
    {X : Mat ℂ n | B * X = X * B ∧ X * X = -1}.Finite := by
  classical
  have hsplit : B.charpoly.Splits := IsAlgClosed.splits _
  let s := B.charpoly.roots.toFinset
  have hcard : Fintype.card s = n := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots h),
      Polynomial.splits_iff_card_roots.1 hsplit, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hev : ∀ μ : s, Module.End.HasEigenvalue (Matrix.toLin' B) (μ : ℂ) := by
    intro μ
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact (Polynomial.mem_roots'.1 (Multiset.mem_toFinset.1 μ.2)).2
  choose v hv using fun μ : s => (hev μ).exists_hasEigenvector
  have hli : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' B) (fun μ : s => (μ : ℂ)) Subtype.coe_injective v hv
  let b := basisOfLinearIndependentOfCardEqFinrank' v hli (by rw [hcard, Module.finrank_fin_fun])
  have hb : ∀ μ, b μ = v μ := fun μ => by simp [b]
  have hfv : ∀ μ : s, B *ᵥ v μ = (μ : ℂ) • v μ := fun μ => by
    have := (hv μ).apply_eq_smul
    simpa [Matrix.toLin'_apply] using this
  have key : ∀ X : Mat ℂ n, B * X = X * B → X * X = -1 → ∀ μ : s,
      X *ᵥ v μ = I • v μ ∨ X *ᵥ v μ = -I • v μ := by
    intro X hX hX2 μ
    have hw : B *ᵥ (X *ᵥ v μ) = (μ : ℂ) • (X *ᵥ v μ) := by
      rw [Matrix.mulVec_mulVec, hX, ← Matrix.mulVec_mulVec, hfv, Matrix.mulVec_smul]
    have hsum : ∀ w : Fin n → ℂ, w = ∑ ν, b.repr w ν • v ν := fun w => by
      conv_lhs => rw [← b.sum_repr w]
      simp only [hb]
    have h1 : ∀ w : Fin n → ℂ, ⇑(b.repr (B *ᵥ w)) = fun ν => b.repr w ν * ν := fun w => by
      have : B *ᵥ w = ∑ ν, (b.repr w ν * ν) • b ν := by
        conv_lhs => rw [hsum w]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Matrix.mulVec_smul, hfv, smul_smul, hb]
      rw [this, b.repr_sum_self]
    have hc : ∀ ν, ν ≠ μ → b.repr (X *ᵥ v μ) ν = 0 := by
      intro ν hne
      have e := congrFun (h1 (X *ᵥ v μ)) ν
      rw [hw, map_smul, Finsupp.smul_apply, smul_eq_mul] at e
      have e2 : b.repr (X *ᵥ v μ) ν * ((ν : ℂ) - μ) = 0 := by
        rw [mul_sub, ← e]; ring
      rcases mul_eq_zero.1 e2 with e3 | e3
      · exact e3
      · exact absurd (Subtype.ext (sub_eq_zero.1 e3)) hne
    have hw1 : X *ᵥ v μ = b.repr (X *ᵥ v μ) μ • v μ := by
      calc X *ᵥ v μ = ∑ ν, b.repr (X *ᵥ v μ) ν • v ν := hsum _
        _ = b.repr (X *ᵥ v μ) μ • v μ :=
          Finset.sum_eq_single μ (fun ν _ hne => by rw [hc ν hne, zero_smul]) (by simp)
    obtain ⟨a, ha⟩ : ∃ a : ℂ, X *ᵥ v μ = a • v μ := ⟨_, hw1⟩
    have e : (fun c : ℂ => c • v μ) (a * a) = (fun c : ℂ => c • v μ) (-1) := by
      have e4 : X *ᵥ (X *ᵥ v μ) = (X * X) *ᵥ v μ := Matrix.mulVec_mulVec _ _ _
      rw [hX2, ha, Matrix.mulVec_smul, ha, smul_smul, Matrix.neg_mulVec, Matrix.one_mulVec] at e4
      simp only [e4, neg_one_smul]
    have ha2 : a * a = -1 := smul_left_injective ℂ (hv μ).2 e
    rcases eq_I_or_neg_I_of_mul_self ha2 with h3 | h3
    · left; rw [ha, h3]
    · right; rw [ha, h3]
  let Φ : Mat ℂ n → (s → Fin n → ℂ) := fun X μ => X *ᵥ v μ
  have hinj : Function.Injective Φ := by
    intro X Y hXY
    have : Matrix.toLin' X = Matrix.toLin' Y := b.ext fun μ => by
      rw [hb, Matrix.toLin'_apply, Matrix.toLin'_apply]; exact congrFun hXY μ
    exact Matrix.toLin'.injective this
  have hP : (Set.univ.pi fun μ : s => ({I • v μ, -I • v μ} : Set (Fin n → ℂ))).Finite :=
    Set.Finite.pi fun μ => (Set.finite_singleton _).insert _
  refine (hP.preimage hinj.injOn).subset fun X hX μ _ => ?_
  rcases key X hX.1 hX.2 μ with h3 | h3
  · exact Or.inl h3
  · exact Or.inr h3

theorem finite_commuting_sqrt {α : Mat ℚ n} (h : α.charpoly.Separable) :
    {ξ : Mat ℝ n | qr α * ξ = ξ * qr α ∧ ξ * ξ = -1}.Finite := by
  have hB : (α.map (Rat.castHom ℂ)).charpoly.Separable := by
    rw [Matrix.charpoly_map]; exact h.map
  have e : ∀ X : Mat ℝ n, cx X = (Complex.ofRealHom.mapMatrix : Mat ℝ n →+* Mat ℂ n) X :=
    fun X => rfl
  have hcx : Function.Injective (cx : Mat ℝ n → Mat ℂ n) := fun X Y h0 =>
    Matrix.map_injective Complex.ofReal_injective h0
  have hq : cx (qr α) = α.map (Rat.castHom ℂ) := by
    ext i j; simp [cx, qr]
  refine ((finite_commuting_sqrt_neg_one hB).preimage hcx.injOn).subset fun ξ hξ => ?_
  constructor
  · show α.map (Rat.castHom ℂ) * cx ξ = cx ξ * α.map (Rat.castHom ℂ)
    rw [← hq, e, e, ← map_mul, ← map_mul, hξ.1]
  · show cx ξ * cx ξ = -1
    rw [e, ← map_mul, hξ.2, map_neg, map_one]

theorem complexStructure_mul_self₃ {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) : FrameComplexStructure₅ k * FrameComplexStructure₅ k = -1 := by
  have hd : IsUnit k.det := (Matrix.isUnit_iff_isUnit_det k).1 hk.isUnit
  unfold FrameComplexStructure₅
  calc k⁻¹ * StandardAlternatingMatrix₂ ℝ g * k * (k⁻¹ * StandardAlternatingMatrix₂ ℝ g * k) = k⁻¹ * StandardAlternatingMatrix₂ ℝ g * (k * k⁻¹) * StandardAlternatingMatrix₂ ℝ g * k := by
        simp only [Matrix.mul_assoc]
    _ = -(k⁻¹ * k) := by
        rw [Matrix.mul_nonsing_inv _ hd, Matrix.mul_one, Matrix.mul_assoc k⁻¹, symplecticForm_mul_self]
        simp
    _ = -1 := by rw [Matrix.nonsing_inv_mul _ hd]

theorem finite_points {α : Mat ℚ (g + g)} (h : α.charpoly.Separable) :
    {Ω : Mat ℂ g | ∃ k : Mat ℝ (g + g), IsSymplecticMatrix k ∧ per (cx k) = Ω ∧ qr α * FrameComplexStructure₅ k = FrameComplexStructure₅ k * qr α}.Finite := by
  classical
  let F : Mat ℝ (g + g) → Mat ℂ g := fun J =>
    if hJ : ∃ k : Mat ℝ (g + g), IsSymplecticMatrix k ∧ FrameComplexStructure₅ k = J then per (cx hJ.choose) else 0
  refine ((finite_commuting_sqrt h).image F).subset ?_
  rintro Ω ⟨k, hk, rfl, hc⟩
  refine ⟨FrameComplexStructure₅ k, ⟨hc, complexStructure_mul_self₃ hk⟩, ?_⟩
  have hJ : ∃ k' : Mat ℝ (g + g), IsSymplecticMatrix k' ∧ FrameComplexStructure₅ k' = FrameComplexStructure₅ k := ⟨k, hk, rfl⟩
  simp only [F, dif_pos hJ]
  exact ((sim_complexify_iff_complexStructure_eq hJ.choose_spec.1 hk).2 hJ.choose_spec.2).per_eq

theorem charpoly_congr_of_intertwined_mod {α α' U : Mat ℤ n} (N : ℕ) (hU : IsCoprime U.det N)
    (hUα : ∀ i j, (N : ℤ) ∣ (U * α - α' * U) i j) :
    α.charpoly.map (Int.castRingHom (ZMod N)) = α'.charpoly.map (Int.castRingHom (ZMod N)) := by
  have hdet : IsUnit (U.map (Int.castRingHom (ZMod N))).det := by
    have e0 : (U.map (Int.castRingHom (ZMod N))).det = Int.castRingHom (ZMod N) U.det :=
      (RingHom.map_det _ U).symm
    rw [e0]
    obtain ⟨a, b, hab⟩ := hU
    refine isUnit_iff_exists_inv.2 ⟨Int.castRingHom (ZMod N) a, ?_⟩
    have e1 := congrArg (Int.castRingHom (ZMod N)) hab
    rw [map_add, map_mul, map_mul, map_one, map_natCast, ZMod.natCast_self, mul_zero,
      add_zero] at e1
    rw [mul_comm]; exact e1
  have hcomm : U.map (Int.castRingHom (ZMod N)) * α.map (Int.castRingHom (ZMod N)) =
      α'.map (Int.castRingHom (ZMod N)) * U.map (Int.castRingHom (ZMod N)) := by
    have e0 : (Int.castRingHom (ZMod N)).mapMatrix (U * α - α' * U) = 0 := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, eq_intCast]
      exact (CharP.intCast_eq_zero_iff (ZMod N) N _).2 (hUα i j)
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at e0
    simpa only [RingHom.mapMatrix_apply] using e0
  have e2 : α'.map (Int.castRingHom (ZMod N)) = U.map (Int.castRingHom (ZMod N)) *
      α.map (Int.castRingHom (ZMod N)) * (U.map (Int.castRingHom (ZMod N)))⁻¹ := by
    rw [hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, e2, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

theorem charpoly_eq_of_congr {α α' : Mat ℤ n} (h : ∀ N : ℕ, N ≠ 0 → ∃ U : Mat ℤ n,
    IsCoprime U.det N ∧ ∀ i j, (N : ℤ) ∣ (U * α - α' * U) i j) :
    (zq α).charpoly = (zq α').charpoly := by
  have hz : ∀ β : Mat ℤ n, (zq β).charpoly = β.charpoly.map (Int.castRingHom ℚ) := fun β => by
    rw [← Matrix.charpoly_map]; rfl
  suffices e : α.charpoly = α'.charpoly by rw [hz, hz, e]
  ext k
  have hd : ∀ N : ℕ, N ≠ 0 → (N : ℤ) ∣ α.charpoly.coeff k - α'.charpoly.coeff k := by
    intro N hN
    obtain ⟨U, hU, hUα⟩ := h N hN
    have e0 := congrArg (fun p => Polynomial.coeff p k) (charpoly_congr_of_intertwined_mod N hU hUα)
    simp only [Polynomial.coeff_map, eq_intCast] at e0
    rw [← CharP.intCast_eq_zero_iff (ZMod N) N, Int.cast_sub, e0, sub_self]
  have h5 := hd ((α.charpoly.coeff k - α'.charpoly.coeff k).natAbs + 1) (by omega)
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h5
    (by first | omega | (rw [Int.natAbs_natCast]; omega) | (rw [Int.natAbs_ofNat]; omega) | (simp only [Int.natAbs_cast]; omega))
  exact sub_eq_zero.1 h0

end MumfordTateTateForms
