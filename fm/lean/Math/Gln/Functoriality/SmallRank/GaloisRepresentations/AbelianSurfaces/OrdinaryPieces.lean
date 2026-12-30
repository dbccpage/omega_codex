import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.Defs
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.BigImage
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Matrix
open scoped Classical Matrix
noncomputable section
namespace AbelianSurfaceModularity.OrdinaryPiecesLinearAlgebra
variable {l : ℕ} [Fact l.Prime]

theorem cols (T : SquareMatrix₄ 4 ℤ_[l]) (j j' : Matrix (Fin 4) (Fin 2) ℤ_[l]) (β : ℤ_[l]) (hβ : β ≠ 0)
    (hj : Function.Injective j.mulVec) (hj' : Function.Injective j'.mulVec)
    (e : T * j = β • j) (e' : T * j' = (-β) • j') (z : Fin 4 → ℤ_[l])
    (h : z ᵥ* j = 0) (h' : z ᵥ* j' = 0) : z = 0 := by
  by_contra hz
  let J : SquareMatrix₄ 4 ℤ_[l] := Matrix.of fun a b => ![j a 0, j a 1, j' a 0, j' a 1] b
  have d0 : J.det = 0 := Matrix.exists_vecMul_eq_zero_iff.1 ⟨z, hz, by
    have a0 := congrFun h 0
    have a1 := congrFun h 1
    have b0 := congrFun h' 0
    have b1 := congrFun h' 1
    ext b
    fin_cases b
    · exact a0
    · exact a1
    · exact b0
    · exact b1⟩
  obtain ⟨v, hv, ev⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d0
  have s : j *ᵥ ![v 0, v 1] + j' *ᵥ ![v 2, v 3] = 0 := by
    ext a
    have := congrFun ev a
    simp only [J, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply, Pi.add_apply,
      Pi.zero_apply] at this ⊢
    simp at this ⊢
    linear_combination this
  have t : T *ᵥ (j *ᵥ ![v 0, v 1]) + T *ᵥ (j' *ᵥ ![v 2, v 3]) = 0 := by
    rw [← Matrix.mulVec_add, s, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e, e', Matrix.smul_mulVec, Matrix.smul_mulVec] at t
  have two : (2 : ℤ_[l]) * β ≠ 0 := mul_ne_zero two_ne_zero hβ
  have a1 : j *ᵥ ![v 0, v 1] = 0 := by
    ext c
    have s1 := congrFun s c
    have t1 := congrFun t c
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at s1 t1
    exact (mul_eq_zero.1 (show 2 * β * (j *ᵥ ![v 0, v 1]) c = 0 by linear_combination t1 + β * s1)).resolve_left two
  have a2 : j' *ᵥ ![v 2, v 3] = 0 := by rw [a1, zero_add] at s; exact s
  have u1 : ![v 0, v 1] = 0 := hj (by rw [a1, Matrix.mulVec_zero])
  have u2 : ![v 2, v 3] = 0 := hj' (by rw [a2, Matrix.mulVec_zero])
  refine hv ?_
  ext i
  fin_cases i
  · exact congrFun u1 0
  · exact congrFun u1 1
  · exact congrFun u2 0
  · exact congrFun u2 1

theorem two_rows {r : ℕ} (π : Matrix (Fin r) (Fin 4) ℤ_[l]) (hπ : Function.Surjective π.mulVec) (r2 : 2 ≤ r)
    (j j' : Matrix (Fin 4) (Fin 2) ℤ_[l]) (hz : ∀ z : Fin 4 → ℤ_[l], z ᵥ* j = 0 → z ᵥ* j' = 0 → z = 0)
    (h0 : π * j = 0) : ∃ f : Fin 2 → Fin r, ((π * j').submatrix f id).det ≠ 0 := by
  let f : Fin 2 → Fin r := fun i => ⟨i, by omega⟩
  have fi : Function.Injective f := fun a b e => Fin.ext (by simpa [f] using e)
  refine ⟨f, fun hd => ?_⟩
  obtain ⟨y, hy, ey⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd
  have hE : ∀ N : Matrix (Fin 4) (Fin 2) ℤ_[l], (y ᵥ* π.submatrix f id) ᵥ* N = y ᵥ* ((π * N).submatrix f id) := fun N => by
    rw [Matrix.vecMul_vecMul]; rfl
  have z0 := hz (y ᵥ* π.submatrix f id) (by rw [hE, h0]; ext c; simp [vecMul, dotProduct]) (by rw [hE, ey])
  refine hy (funext fun i => ?_)
  obtain ⟨w, hw⟩ := hπ (Pi.single (f i) 1)
  have e1 : (π.submatrix f id) *ᵥ w = Pi.single i 1 := by
    ext a
    have := congrFun hw (f a)
    have e2 : ((π.submatrix f id) *ᵥ w) a = (π *ᵥ w) (f a) := rfl
    rw [e2, this]
    simp [Pi.single_apply, fi.eq_iff]
  have e3 := Matrix.dotProduct_mulVec y (π.submatrix f id) w
  rw [e1, z0] at e3
  simpa using e3

theorem prim (a : Fin 2 → ℤ_[l]) (h : a ≠ 0) :
    ∃ (X : GL (Fin 2) ℤ_[l]) (d : ℤ_[l]), d ≠ 0 ∧ a = d • X.val 1 := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span {a 0, a 1})).principal
  have hd' : Ideal.span {a 0, a 1} = Ideal.span {d} := hd
  obtain ⟨v0, e0⟩ := Ideal.mem_span_singleton'.1 (hd' ▸ Ideal.subset_span (by simp) : a 0 ∈ Ideal.span {d})
  obtain ⟨v1, e1⟩ := Ideal.mem_span_singleton'.1 (hd' ▸ Ideal.subset_span (by simp) : a 1 ∈ Ideal.span {d})
  obtain ⟨p, q, e⟩ := Ideal.mem_span_pair.1 (hd' ▸ Ideal.mem_span_singleton_self d : d ∈ Ideal.span {a 0, a 1})
  have d0 : d ≠ 0 := by
    rintro rfl
    refine h (funext fun i => ?_)
    fin_cases i
    · simpa using e0.symm
    · simpa using e1.symm
  have one : p * v0 + q * v1 = 1 := mul_left_cancel₀ d0 (by
    linear_combination e + p * e0 + q * e1)
  obtain ⟨X, hX⟩ := (Matrix.isUnit_iff_isUnit_det !![q, -p; v0, v1]).2 (by
    rw [Matrix.det_fin_two_of]; convert isUnit_one using 1; linear_combination one)
  refine ⟨X, d, d0, ?_⟩
  ext i
  fin_cases i
  · simp [hX, ← e0, mul_comm]
  · simp [hX, ← e1, mul_comm]

theorem row (X M : GL (Fin 2) ℤ_[l]) (a : Fin 2 → ℤ_[l]) (d : ℤ_[l]) (d0 : d ≠ 0) (ea : a = d • X.val 1)
    (h : a ᵥ* M.val = a) : (X * M * X⁻¹).val 1 0 = 0 ∧ (X * M * X⁻¹).val 1 1 = 1 := by
  have hv : X.val 1 ᵥ* M.val = X.val 1 := by
    rw [ea, Matrix.smul_vecMul] at h
    exact smul_right_injective _ d0 h
  have hXM : ∀ t, (X.val * M.val) 1 t = X.val 1 t := fun t => congrFun hv t
  have key : ∀ c, (X * M * X⁻¹).val 1 c = (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) 1 c := fun c => by
    have e1 : (X * X⁻¹).val = 1 := by simp
    rw [← e1, Units.val_mul, Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [hXM]
  exact ⟨by rw [key]; simp, by rw [key]; simp⟩

theorem tri (Yg Y0 Y' : SquareMatrix₄ 2 ℤ_[l]) (h : Yg * Y0 = Y' * Yg) (a : Y0 1 0 = 0) (c : Y' 1 0 = 0) (d : Y' 1 1 = 1)
    (e : Y0 0 0 ≠ 1) : Yg 1 0 = 0 := by
  have := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, a, c, d] at this
  exact (mul_eq_zero.1 (show Yg 1 0 * (Y0 0 0 - 1) = 0 by linear_combination this)).resolve_right (sub_ne_zero.2 e)

theorem eig {r : ℕ} (A : Matrix (Fin r) (Fin 2) ℤ_[l]) (Φ : SquareMatrix₄ r ℤ_[l]) (X M0 Mφ : GL (Fin 2) ℤ_[l])
    (h0 : A * M0.val = A) (hφ : A * Mφ.val = Φ * A) (hA : A ≠ 0)
    (a : (X * M0 * X⁻¹).val 1 0 = 0) (e : (X * M0 * X⁻¹).val 0 0 ≠ 1) (b : (X * Mφ * X⁻¹).val 1 0 = 0) :
    ∃ c : Fin r → ℤ_[l], c ≠ 0 ∧ Φ *ᵥ c = (X * Mφ * X⁻¹).val 1 1 • c := by
  have c1 : X⁻¹.val * X.val = 1 := by simp
  have conj : ∀ M : GL (Fin 2) ℤ_[l], A * X⁻¹.val * (X * M * X⁻¹).val = A * M.val * X⁻¹.val := fun M => by
    rw [Units.val_mul, Units.val_mul]
    calc _ = A * (X⁻¹.val * X.val) * M.val * X⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [c1, Matrix.mul_one]
  set B := A * X⁻¹.val with hB
  have hB0 := conj M0
  rw [h0, ← hB] at hB0
  have hBφ := conj Mφ
  rw [hφ, Matrix.mul_assoc Φ, ← hB] at hBφ
  have z : ∀ t, B t 0 = 0 := fun t => by
    have := congrFun (congrFun hB0 t) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, a, mul_zero, add_zero] at this
    exact (mul_eq_zero.1 (show B t 0 * ((X * M0 * X⁻¹).val 0 0 - 1) = 0 by linear_combination this)).resolve_right
      (sub_ne_zero.2 e)
  refine ⟨fun t => B t 1, fun hc => hA ?_, ?_⟩
  · have b0 : B = 0 := by
      ext t i
      fin_cases i
      · exact z t
      · exact congrFun hc t
    have : A = B * X.val := by rw [hB, Matrix.mul_assoc, c1, Matrix.mul_one]
    rw [this, b0, Matrix.zero_mul]
  · ext t
    have := congrFun (congrFun hBφ t) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, z t, zero_mul, zero_add] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this]
    rfl
end AbelianSurfaceModularity.OrdinaryPiecesLinearAlgebra
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace PotentiallyAbelianModularity
variable {l : ℕ} [Fact l.Prime]

theorem tr_bot : TR (⊥ : Fld) :=
  ⟨inferInstance, IsTotallyReal.ofRingEquiv (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv⟩

theorem n_pos {n n' : ℕ} {k : Fld} {r : Rep n (Ql l)} {r' : Rep n' (Ql l)} (hn : 0 < n) (hr : IsContinuousFinitelyRamified ⊥ r)
    (h : IsInd ⊥ k r' r) : 0 < n' := by
  rcases Nat.eq_zero_or_pos n' with rfl | h'
  · exfalso
    obtain ⟨d, σ, -, -, h3⟩ := h
    have e := h3 1 (Gal_bot 1)
    have o : r 1 = 1 := by
      have := hr.hom 1 (Gal_bot 1) 1 (Gal_bot 1)
      simpa using this
    rw [o] at e
    simp at e
    omega
  · exact h'

theorem hasInertiaType_mul_inv_zero {k N : Fld} {χ ψ : G → (Ql l)ˣ} {m : Ideal Zb → ℤ} (hk : k ≤ N) (h : HasInertiaType N χ m)
    (h' : HasInertiaType k ψ m) : HasInertiaType N (fun g => χ g * (ψ g)⁻¹) 0 := fun P hP hl g hg => by
  have e : χ g = ψ g := Units.ext ((h P hP hl g hg).trans
    (h' P hP hl g ⟨hg.1, IntermediateField.fixingSubgroup_le hk hg.2⟩).symm)
  simp [e]

theorem irr_step (hC : T.CliffordInducedFromType) (hP : T.CMTypeCharacterExists) (hF : T.UnramifiedAtLFiniteOrder) (h1 : T.M1) (hS : T.ModularSumInduction) (hT : T.TensorProductModularity)
    (hA : T.SolubleArtinModularity) (hL : T.RationalProjTraceSoluble) (hR : T.RationalProjectiveTraces₂) {n : ℕ} (ι : Ql l ≃+* ℂ) (r : Rep n (Ql l)) (hn : 0 < n)
    (hr : IsContinuousFinitelyRamified ⊥ r) (hI : Irr (Gal ⊥) r) (ho : InertiaEigenvaluesOneOrCyclotomic ⊥ r) (hw : IsPureOfWeight₅ 1 ⊥ r) (hp : PAb ⊥ r)
    (hc : n ≤ 3 ∨ n = 4 ∧ ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ φ, IsFrob ⊥ P φ →
      ∃ f : ℤ[X], (r φ).val.charpoly = f.map (Int.castRingHom _)) : Mod 1 ι ⊥ r := by
  obtain ⟨k, N, n', r', m, χ, hk, h2, hq, -, hr', hi, hind, hm, hkN, hN, hχ, hd⟩ :=
    hC l n r hn hr hI ho hw hp
  have hfd : FiniteDimensional ℚ k := by
    obtain ⟨F, -, q, -⟩ := hk
    exact q.fd
  have : NumberField k := { to_finiteDimensional := hfd }
  obtain ⟨ψ, pr, pt, pw⟩ := hP l k m hk hm
  have hpos := n_pos hn hr hind
  have hψ := r1_hom.1 pr.hom
  let r₀ : Rep n' (Ql l) := TensorProductLifting.tw r' fun g => (ψ g)⁻¹
  have hz : IsOpenKernelHom (Gal k) r₀ := tw_fz hN hr'.hom hψ hd fun i =>
    (hF l N _ hN).1 (isContinuousFinitelyRamified_mul_inv (hχ i).1 (isContinuousFinitelyRamified_mono hkN pr)) (hasInertiaType_mul_inv_zero hkN (hχ i).2 pt)
  have hrel : ∀ g, (r' g).val = (ψ g : Ql l) • (r₀ g).val := fun g => by
    rw [tw_val, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  have hn4 : n ≤ 4 := by rcases hc with h | ⟨h, -⟩ <;> omega
  have hsol : Group.IsSolvable (Subgroup.closure (r₀ '' (Gal k : Set G))) := by
    have : n' = 1 ∨ n' = 2 := by omega
    rcases this with rfl | rfl
    · exact sol1 _
    · rcases hc with h | ⟨rfl, hB⟩
      · omega
      · exact fz_sol2 hL hz (hR l k r r₀ r' ψ m (hq (by norm_num)) hk hr hz pr pt pw
          (fun g _ => hrel g) hind hB)
  have m0 : Mod 0 ι k r₀ := hA l n' ι k r₀ (Or.inr hk) hpos hz (tw_irr hi) hsol
  have m1 : Mod 1 ι k (WeilDeligneTheory.r1 ψ) := h1 l ι k ψ m 1 pr pt pw
  have mt : Mod (0 + 1) ι k r' := hT l n' n' 1 ι 0 1 k r' r₀ (WeilDeligneTheory.r1 ψ) (Or.inr hk) hr'.hom hz.1 pr.hom pw
    (fun g _ => by rw [hrel, Matrix.trace_smul, r1_val]; simp [mul_comm]) m0 m1
  exact (hS l n n' ι 1 ⊥ r r').2.2 k tr_bot bot_le (Or.inr hk) hr hr' hind mt
end PotentiallyAbelianModularity
open PotentiallyAbelianModularity

theorem pa (hJ : T.JordanHolderCharpoly) (hC : T.CliffordInducedFromType) (hP : T.CMTypeCharacterExists) (hF : T.UnramifiedAtLFiniteOrder) (h1 : T.M1) (hS : T.ModularSumInduction) (hT : T.TensorProductModularity)
    (hA : T.SolubleArtinModularity) (hL : T.RationalProjTraceSoluble) (hR : T.RationalProjectiveTraces₂) : T.PotentiallyAbelianCase := by
  intro l n _ ι
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r hr ho hw hp hc
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (hS l 0 0 ι 1 ⊥ r r).1 rfl
  rcases hJ l n ⊥ r hr hn with hI | ⟨n₁, n₂, r₁, r₂, p₁, p₂, e, R₁, R₂, hch, hab⟩
  · exact irr_step hC hP hF h1 hS hT hA hL hR ι r hn hr hI ho hw hp hc
  · have hn4 : n ≤ 4 := by rcases hc with h | ⟨h, -⟩ <;> omega
    have hch' : ∀ g ∈ Gal ⊥, (r g).val.charpoly = (r₂ g).val.charpoly * (r₁ g).val.charpoly :=
      fun g hg => by rw [hch g hg, mul_comm]
    exact (hS l n n₁ ι 1 ⊥ r r₁).2.1 n₂ r₂
      (ih n₁ (by omega) r₁ R₁ (or_l hch ho) (wt_l hch hw) (hab hp).1 (Or.inl (by omega)))
      (ih n₂ (by omega) r₂ R₂ (or_l hch' ho) (wt_l hch' hw) (hab hp).2 (Or.inl (by omega))) hch

theorem i3 (hO : T.SystemConsequencesHold) (hs : T.OrdinaryDistinguishedPrimes) (hd : T.ORD) (hc : T.PotentiallyAbelianCriterion) (hP : T.PotentiallyAbelianCase) : T.I3 := by
  rintro S ok ⟨N, hN, hcm⟩
  have o2 := hO S ok
  obtain ⟨c, hc'⟩ := hs S N ∅ o2 hN
  obtain ⟨l, hl, -, -, -, hord, -⟩ := hc' 0
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨⟨R, W⟩, hor⟩ := hd S l o2
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  refine ⟨l, inferInstance, ι, hP l 4 ι _ R (hor hord).1 W
    ((hc l 4 ⊥ _ R inferInstance).1 ⟨N, hN, fun g hg h hh => ?_⟩)
    (Or.inr ⟨rfl, insert l S.B, fun P hP hO φ hφ => ?_⟩)⟩
  · have := hcm l g hg.1 h hh.1
    simp only [up, ← map_mul, this]
  · have hlP : (l : Zb) ∉ P := hO l (Finset.mem_insert_self _ _) hl
    have off : Off S.B P := fun p hp => hO p (Finset.mem_insert_of_mem hp)
    have e := (ok.frob l P hP off hlP).2 φ hφ
    have u : (up (S.ρ l) φ).val = (S.ρ l φ).val.map (zq l) := rfl
    refine ⟨S.Q P, ?_⟩
    rw [u, Matrix.charpoly_map, e, Polynomial.map_map]
    congr 1
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Matrix Kronecker
noncomputable section
namespace AbelianSurfaceModularity.TwoByTwoBlockMatrices
variable {K : Type} [Field K]

variable (K) in
def E (a : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2) K := Matrix.of fun k c => if k = (a, c) then 1 else 0
variable (K) in
def F (a : Fin 2) : Matrix (Fin 2) (Fin 2 × Fin 2) K := Matrix.of fun c k => if k = (a, c) then 1 else 0

theorem proj_mul_incl_zero : (F K 0 * E K 0 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext b d; fin_cases b <;> fin_cases d <;> simp [E, F, Matrix.mul_apply, Fintype.sum_prod_type]
theorem proj_mul_incl_one : (F K 1 * E K 1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext b d; fin_cases b <;> fin_cases d <;> simp [E, F, Matrix.mul_apply, Fintype.sum_prod_type]
theorem F_zero_mul_E_one : (F K 0 * E K 1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
  ext b d; fin_cases b <;> fin_cases d <;> simp [E, F, Matrix.mul_apply, Fintype.sum_prod_type]
theorem F_one_mul_E_zero : (F K 1 * E K 0 : Matrix (Fin 2) (Fin 2) K) = 0 := by
  ext b d; fin_cases b <;> fin_cases d <;> simp [E, F, Matrix.mul_apply, Fintype.sum_prod_type]
theorem EF : (E K 0 * F K 0 + E K 1 * F K 1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [E, F, Matrix.mul_apply, Fintype.sum_prod_type]
theorem one_kronecker_eq_add (m : SquareMatrix₄ 2 K) : (1 : SquareMatrix₄ 2 K) ⊗ₖ m = E K 0 * m * F K 0 + E K 1 * m * F K 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [E, F, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

def conjReindexEquiv {Q : Matrix (Fin 4) (Fin 2 × Fin 2) K} {Q' : Matrix (Fin 2 × Fin 2) (Fin 4) K}
    (h1 : Q * Q' = 1) (h2 : Q' * Q = 1) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K ≃ₐ[K] SquareMatrix₄ 4 K where
  toFun x := Q * x * Q'
  invFun y := Q' * y * Q
  left_inv x := by
    simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  right_inv y := by
    simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  map_mul' x y := by
    have e : Q' * (Q * (y * Q')) = y * Q' := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    simp only [Matrix.mul_assoc, e]
  map_add' x y := by simp only [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    change Q * _ * Q' = _
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, h1]

theorem conjReindexEquiv_apply {Q : Matrix (Fin 4) (Fin 2 × Fin 2) K} {Q' : Matrix (Fin 2 × Fin 2) (Fin 4) K}
    (h1 : Q * Q' = 1) (h2 : Q' * Q = 1) (x : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) :
    conjReindexEquiv h1 h2 x = Q * x * Q' := rfl

structure Split (j j' : Matrix (Fin 4) (Fin 2) K) (L L' : Matrix (Fin 2) (Fin 4) K) : Prop where
  a : L * j = (1 : Matrix (Fin 2) (Fin 2) K)
  b : L * j' = (0 : Matrix (Fin 2) (Fin 2) K)
  c : L' * j = (0 : Matrix (Fin 2) (Fin 2) K)
  d : L' * j' = (1 : Matrix (Fin 2) (Fin 2) K)
  e : j * L + j' * L' = (1 : Matrix (Fin 4) (Fin 4) K)

theorem mkPhi {j j' : Matrix (Fin 4) (Fin 2) K} {L L' : Matrix (Fin 2) (Fin 4) K} (S : Split j j' L L') :
    ∃ Φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K ≃ₐ[K] SquareMatrix₄ 4 K, (∀ x, (Φ x).trace = x.trace ∧ (Φ x).det = x.det) ∧
      ∀ m : SquareMatrix₄ 2 K, Φ ((1 : SquareMatrix₄ 2 K) ⊗ₖ m) = j * m * L + j' * m * L' := by
  have c0 : ∀ {n : Type} [Fintype n] (X : Matrix (Fin 2) n K), F K 0 * (E K 0 * X) = X := fun X => by
    rw [← Matrix.mul_assoc, proj_mul_incl_zero, Matrix.one_mul]
  have c1 : ∀ {n : Type} [Fintype n] (X : Matrix (Fin 2) n K), F K 1 * (E K 1 * X) = X := fun X => by
    rw [← Matrix.mul_assoc, proj_mul_incl_one, Matrix.one_mul]
  have c2 : ∀ {n : Type} [Fintype n] (X : Matrix (Fin 2) n K), F K 0 * (E K 1 * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, F_zero_mul_E_one, Matrix.zero_mul]
  have c3 : ∀ {n : Type} [Fintype n] (X : Matrix (Fin 2) n K), F K 1 * (E K 0 * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, F_one_mul_E_zero, Matrix.zero_mul]
  have d0 : ∀ {n : Type} [Fintype n] (X : Matrix (Fin 2) n K), L * (j * X) = X := fun X => by
    rw [← Matrix.mul_assoc, S.a, Matrix.one_mul]
  have d1 : ∀ {n : Type} [Fintype n] (X : Matrix (Fin 2) n K), L' * (j' * X) = X := fun X => by
    rw [← Matrix.mul_assoc, S.d, Matrix.one_mul]
  have d2 : ∀ {n : Type} [Fintype n] (X : Matrix (Fin 2) n K), L * (j' * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, S.b, Matrix.zero_mul]
  have d3 : ∀ {n : Type} [Fintype n] (X : Matrix (Fin 2) n K), L' * (j * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, S.c, Matrix.zero_mul]
  have h1 : (j * F K 0 + j' * F K 1) * (E K 0 * L + E K 1 * L') = 1 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, c0, c1, c2, c3, Matrix.mul_zero,
      add_zero, zero_add]
    exact S.e
  have h2 : (E K 0 * L + E K 1 * L') * (j * F K 0 + j' * F K 1) = 1 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, d0, d1, d2, d3, Matrix.mul_zero,
      add_zero, zero_add]
    exact EF
  refine ⟨conjReindexEquiv h1 h2, fun x => ⟨?_, ?_⟩, fun m => ?_⟩
  · rw [conjReindexEquiv_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  · rw [conjReindexEquiv_apply]
    exact Matrix.det_conj_of_mul_eq_one h1 h2
  · rw [conjReindexEquiv_apply, one_kronecker_eq_add]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, c0, c1, c2, c3, Matrix.mul_zero,
      add_zero, zero_add]

theorem split_ex [CharZero K] {j j' : Matrix (Fin 4) (Fin 2) K} {u : SquareMatrix₄ 4 K} {β : K} (hβ : β ≠ 0)
    (hj : Function.Injective j.mulVec) (hj' : Function.Injective j'.mulVec)
    (hu : u * j = β • j) (hu' : u * j' = (-β) • j') : ∃ L L', Split j j' L L' := by
  set Q : Matrix (Fin 4) (Fin 2 × Fin 2) K := j * F K 0 + j' * F K 1 with hQ
  have hz : ∀ x, Q *ᵥ x = 0 → x = 0 := by
    intro x hx
    have e0 : j *ᵥ (F K 0 *ᵥ x) + j' *ᵥ (F K 1 *ᵥ x) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, ← hx]
    have e1 : β • j *ᵥ (F K 0 *ᵥ x) + (-β) • j' *ᵥ (F K 1 *ᵥ x) = 0 := by
      have a1 : u *ᵥ (j *ᵥ (F K 0 *ᵥ x)) = β • j *ᵥ (F K 0 *ᵥ x) := by
        rw [Matrix.mulVec_mulVec _ u, hu, Matrix.smul_mulVec]
      have a2 : u *ᵥ (j' *ᵥ (F K 1 *ᵥ x)) = (-β) • j' *ᵥ (F K 1 *ᵥ x) := by
        rw [Matrix.mulVec_mulVec _ u, hu', Matrix.smul_mulVec]
      rw [← a1, ← a2, ← Matrix.mulVec_add, e0, Matrix.mulVec_zero]
    have h2 : (2 * β) • j *ᵥ (F K 0 *ᵥ x) = 0 := by
      have : (2 * β) • j *ᵥ (F K 0 *ᵥ x) = β • (j *ᵥ (F K 0 *ᵥ x) + j' *ᵥ (F K 1 *ᵥ x)) +
          (β • j *ᵥ (F K 0 *ᵥ x) + (-β) • j' *ᵥ (F K 1 *ᵥ x)) := by module
      rw [this, e0, e1]; simp
    have h3 : j *ᵥ (F K 0 *ᵥ x) = 0 := (smul_eq_zero.1 h2).resolve_left (by simpa using hβ)
    have h4 : j' *ᵥ (F K 1 *ᵥ x) = 0 := by rwa [h3, zero_add] at e0
    have h5 : F K 0 *ᵥ x = 0 := hj (by rw [h3, Matrix.mulVec_zero])
    have h6 : F K 1 *ᵥ x = 0 := hj' (by rw [h4, Matrix.mulVec_zero])
    have h7 : (E K 0 * F K 0 + E K 1 * F K 1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) *ᵥ x = x := by
      rw [EF, Matrix.one_mulVec]
    rw [← h7, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h5, h6]
    simp
  let e : Fin 4 ≃ Fin 2 × Fin 2 := Fintype.equivOfCardEq (by simp)
  have hQ0 : Function.Injective (Q.submatrix id e).mulVec := by
    intro y y' h
    rw [Matrix.submatrix_mulVec_equiv, Matrix.submatrix_mulVec_equiv] at h
    have h' : Q *ᵥ (y ∘ e.symm) = Q *ᵥ (y' ∘ e.symm) := by simpa using h
    have := sub_eq_zero.1 (hz (y ∘ e.symm - y' ∘ e.symm) (by rw [Matrix.mulVec_sub, h', sub_self]))
    exact e.symm.surjective.injective_comp_right this
  have hu0 := Matrix.mulVec_injective_iff_isUnit.1 hQ0
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hu0
  have h1 : Q * ((Q.submatrix id e)⁻¹).submatrix e.symm id = 1 := by
    have := Matrix.submatrix_mul_equiv (Q.submatrix id e) ((Q.submatrix id e)⁻¹) id e.symm id
    rw [Matrix.mul_nonsing_inv _ hd, Matrix.submatrix_id_id] at this
    simpa using this
  set Qi := ((Q.submatrix id e)⁻¹).submatrix e.symm id with hQi
  have h2 : Qi * Q = 1 := (Matrix.mul_eq_one_comm_of_equiv e).1 h1
  have j0 : Q * E K 0 = j := by
    rw [hQ, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, proj_mul_incl_zero, F_one_mul_E_zero]; simp
  have j1 : Q * E K 1 = j' := by
    rw [hQ, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, proj_mul_incl_one, F_zero_mul_E_one]; simp
  have g : ∀ a b : Fin 2, F K a * Qi * (Q * E K b) = (F K a * E K b : Matrix (Fin 2) (Fin 2) K) := fun a b => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qi, h2, Matrix.one_mul]
  refine ⟨F K 0 * Qi, F K 1 * Qi, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← j0, g, proj_mul_incl_zero]
  · rw [← j1, g, F_zero_mul_E_one]
  · rw [← j0, g, F_one_mul_E_zero]
  · rw [← j1, g, proj_mul_incl_one]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul]
    exact h1

end AbelianSurfaceModularity.TwoByTwoBlockMatrices
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Matrix Kronecker
noncomputable section
namespace AbelianSurfaceModularity.TwoByTwoBlockMatrices
variable {K : Type} [Field K]

theorem det_q {Γ : Type} {H : Set Γ} {s s' : Γ → SquareMatrix₄ 2 K} (hs : Submodule.span K (s '' H) = ⊤) {q : SquareMatrix₄ 2 K}
    (h : ∀ g ∈ H, q * s' g = s g * q) (hq : q ≠ 0) : q.det ≠ 0 := by
  intro hd
  have hz : q.adjugate * q = 0 := by rw [Matrix.adjugate_mul, hd, zero_smul]
  have key : ∀ m : SquareMatrix₄ 2 K, q.adjugate * m * q = 0 := by
    refine span_all hs (by simp) ?_ ?_ ?_
    · intro x y hx hy; rw [mul_add, add_mul, hx, hy, add_zero]
    · intro c x hx; rw [mul_smul_comm, smul_mul_assoc, hx, smul_zero]
    · rintro _ ⟨g, hg, rfl⟩
      rw [mul_assoc, ← h g hg, ← mul_assoc, hz, zero_mul]
  rcases sandwich key with h0 | h0
  · exact hq (adj_zero h0)
  · exact hq h0

theorem det_r {Γ : Type} {H : Set Γ} {s s' : Γ → SquareMatrix₄ 2 K} (hs : Submodule.span K (s '' H) = ⊤) {r : SquareMatrix₄ 2 K}
    (h : ∀ g ∈ H, r * s g = s' g * r) (hr : r ≠ 0) : r.det ≠ 0 := by
  intro hd
  have hz : r * r.adjugate = 0 := by rw [Matrix.mul_adjugate, hd, zero_smul]
  have key : ∀ m : SquareMatrix₄ 2 K, r * m * r.adjugate = 0 := by
    refine span_all hs (by simp) ?_ ?_ ?_
    · intro x y hx hy; rw [mul_add, add_mul, hx, hy, add_zero]
    · intro c x hx; rw [mul_smul_comm, smul_mul_assoc, hx, smul_zero]
    · rintro _ ⟨g, hg, rfl⟩
      rw [h g hg, mul_assoc, hz, mul_zero]
  rcases sandwich key with h0 | h0
  · exact hr h0
  · exact hr (adj_zero h0)

theorem t_scal [CharZero K] {t : SquareMatrix₄ 2 K} {c b : K} (h : t * t = b • (1 : SquareMatrix₄ 2 K)) (ht : t.trace = -(2 * c))
    (c0 : c ≠ 0) : t = (-c) • (1 : SquareMatrix₄ 2 K) := by
  rw [Matrix.trace_fin_two] at ht
  have e01 : t 0 0 * t 0 1 + t 0 1 * t 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun₂ h 0 1
  have e10 : t 1 0 * t 0 0 + t 1 1 * t 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun₂ h 1 0
  have e00 : t 0 0 * t 0 0 + t 0 1 * t 1 0 = b := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun₂ h 0 0
  have e11 : t 1 0 * t 0 1 + t 1 1 * t 1 1 = b := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun₂ h 1 1
  have n0 : -(2 * c) ≠ 0 := neg_ne_zero.2 (mul_ne_zero two_ne_zero c0)
  have a01 : t 0 1 = 0 := by
    have : t 0 1 * (-(2 * c)) = 0 := by rw [← ht]; linear_combination e01
    exact (mul_eq_zero.1 this).resolve_right n0
  have a10 : t 1 0 = 0 := by
    have : t 1 0 * (-(2 * c)) = 0 := by rw [← ht]; linear_combination e10
    exact (mul_eq_zero.1 this).resolve_right n0
  have a : t 0 0 - t 1 1 = 0 := by
    have : (t 0 0 - t 1 1) * (-(2 * c)) = 0 := by
      rw [← ht]; rw [a01] at e00; rw [a10] at e11; linear_combination e00 - e11
    exact (mul_eq_zero.1 this).resolve_right n0
  have a11 : t 1 1 = -c := by
    have : 2 * (t 1 1 + c) = 0 := by linear_combination ht - a
    have := (mul_eq_zero.1 this).resolve_left two_ne_zero
    linear_combination this
  have a00 : t 0 0 = -c := by linear_combination a + a11
  ext i k
  fin_cases i <;> fin_cases k <;> simp [a00, a01, a10, a11]

theorem inter {X : Matrix (Fin 2) (Fin 4) K} {Y : Matrix (Fin 4) (Fin 2) K} {ρ u' : SquareMatrix₄ 4 K} {a b : SquareMatrix₄ 2 K}
    (hX : X * ρ = a * X) (hY : ρ * Y = Y * b) (hu : u' * ρ = ρ * u') : X * u' * Y * b = a * (X * u' * Y) := by
  rw [Matrix.mul_assoc (X * u'), ← hY, ← Matrix.mul_assoc (X * u'), Matrix.mul_assoc X, hu,
    ← Matrix.mul_assoc X, hX]
  simp only [Matrix.mul_assoc]

theorem det_by {j j' : Matrix (Fin 4) (Fin 2) K} {L L' : Matrix (Fin 2) (Fin 4) K} (S : Split j j' L L')
    {w v : SquareMatrix₄ 4 K} (h1 : w * j = v * j) (h2 : w * j' = v * j') : w = v := by
  calc w = w * (j * L + j' * L') := by rw [S.e, Matrix.mul_one]
    _ = v * (j * L + j' * L') := by simp only [Matrix.mul_add, ← Matrix.mul_assoc, h1, h2]
    _ = v := by rw [S.e, Matrix.mul_one]

theorem finish {Γ : Type} {H : Set Γ} {ρ : Γ → SquareMatrix₄ 4 K} {s s' : Γ → SquareMatrix₄ 2 K} {j j' : Matrix (Fin 4) (Fin 2) K}
    {L L' : Matrix (Fin 2) (Fin 4) K} (S : Split j j' L L') (hρ : ∀ g ∈ H, ρ g = j * s g * L + j' * s' g * L')
    {T Ti : SquareMatrix₄ 2 K} (h1 : T * Ti = 1) (h2 : Ti * T = 1) (hT : ∀ g ∈ H, s' g * T = T * s g) :
    ∃ Φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K ≃ₐ[K] SquareMatrix₄ 4 K, (∀ x, (Φ x).trace = x.trace ∧ (Φ x).det = x.det) ∧
      ∀ h ∈ H, ρ h = Φ ((1 : SquareMatrix₄ 2 K) ⊗ₖ s h) := by
  have S' : Split j (j' * T) L (Ti * L') := by
    refine ⟨S.a, by rw [← Matrix.mul_assoc, S.b, Matrix.zero_mul], by rw [Matrix.mul_assoc, S.c, Matrix.mul_zero], ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc L', S.d, Matrix.one_mul, h2]
    · rw [Matrix.mul_assoc j', ← Matrix.mul_assoc T, h1, Matrix.one_mul]
      exact S.e
  obtain ⟨Φ, hΦ, hm⟩ := mkPhi S'
  refine ⟨Φ, hΦ, fun g hg => ?_⟩
  have e : T * s g * Ti = s' g := by rw [← hT g hg, mul_assoc, h1, mul_one]
  rw [hm, hρ g hg, ← e]
  simp only [Matrix.mul_assoc]

end AbelianSurfaceModularity.TwoByTwoBlockMatrices
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Matrix Kronecker
noncomputable section
namespace AbelianSurfaceModularity.IsIntegralPureCoefficients
open AbelianSurfaceModularity.TwoByTwoBlockMatrices

theorem st1 : RankTwoPiecesComparison := by
  intro K Γ _ _ H ρ s s' j j' u u' β hβ hj hj' huj huj' hρ hρ' hs hc hsq htr
  obtain ⟨L, L', S⟩ := split_ex hβ hj hj' huj huj'
  have hρe : ∀ g ∈ H, ρ g = j * s g * L + j' * s' g * L' := fun g hg => by
    calc ρ g = ρ g * (j * L + j' * L') := by rw [S.e, Matrix.mul_one]
      _ = _ := by rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hρ g hg, hρ' g hg]
  have hL : ∀ g ∈ H, L * ρ g = s g * L := fun g hg => by
    rw [hρe g hg, Matrix.mul_add]
    simp only [← Matrix.mul_assoc, S.a, S.b, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have hL' : ∀ g ∈ H, L' * ρ g = s' g * L' := fun g hg => by
    rw [hρe g hg, Matrix.mul_add]
    simp only [← Matrix.mul_assoc, S.c, S.d, Matrix.one_mul, Matrix.zero_mul, zero_add]
  obtain ⟨p, hpd⟩ : ∃ p : SquareMatrix₄ 2 K, p = L * u' * j := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : SquareMatrix₄ 2 K, q = L * u' * j' := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r : SquareMatrix₄ 2 K, r = L' * u' * j := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t : SquareMatrix₄ 2 K, t = L' * u' * j' := ⟨_, rfl⟩
  have hp : ∀ g ∈ H, p * s g = s g * p := fun g hg => hpd ▸ inter (hL g hg) (hρ g hg) (hc g hg)
  have hq : ∀ g ∈ H, q * s' g = s g * q := fun g hg => hqd ▸ inter (hL g hg) (hρ' g hg) (hc g hg)
  have hr : ∀ g ∈ H, r * s g = s' g * r := fun g hg => hrd ▸ inter (hL' g hg) (hρ g hg) (hc g hg)
  by_cases q0 : q = 0
  · by_cases r0 : r = 0
    · obtain ⟨c, hcp⟩ := central (p := p) (span_all hs (by simp)
        (fun x y hx hy => by rw [mul_add, add_mul, hx, hy])
        (fun c x hx => by rw [mul_smul_comm, smul_mul_assoc, hx])
        (by rintro _ ⟨g, hg, rfl⟩; exact hp g hg))
      have ex : ∀ Y : Matrix (Fin 4) (Fin 2) K, Y = j * (L * Y) + j' * (L' * Y) := fun Y => by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, S.e, Matrix.one_mul]
      have u1 : u' * j = c • j := by
        have := ex (u' * j)
        rw [← Matrix.mul_assoc L, ← Matrix.mul_assoc L', ← hpd, ← hrd, r0, hcp] at this
        simpa using this
      have u2 : u' * j' = j' * t := by
        have := ex (u' * j')
        rw [← Matrix.mul_assoc L, ← Matrix.mul_assoc L', ← hqd, ← htd, q0] at this
        simpa using this
      have cc : c ^ 2 = β ^ 2 := by
        have a : u' * u' * j = (c ^ 2) • j := by
          rw [Matrix.mul_assoc, u1, Matrix.mul_smul, u1, smul_smul, sq]
        have b : u' * u' * j = (β ^ 2) • j := by rw [hsq, Matrix.smul_mul, Matrix.one_mul]
        have e : L * ((c ^ 2) • j) = L * ((β ^ 2) • j) := by rw [← a, b]
        rw [Matrix.mul_smul, Matrix.mul_smul, S.a] at e
        simpa using congr_fun₂ e 0 0
      have tt : t * t = β ^ 2 • (1 : SquareMatrix₄ 2 K) := by
        have a : u' * u' * j' = j' * (t * t) := by
          rw [Matrix.mul_assoc, u2, ← Matrix.mul_assoc, u2, Matrix.mul_assoc]
        have b : u' * u' * j' = (β ^ 2) • j' := by rw [hsq, Matrix.smul_mul, Matrix.one_mul]
        have e : L' * (j' * (t * t)) = L' * ((β ^ 2) • j') := by rw [← a, b]
        rwa [← Matrix.mul_assoc, S.d, Matrix.one_mul, Matrix.mul_smul, S.d] at e
      have trt : t.trace = -(2 * c) := by
        have e1 : u'.trace = p.trace + t.trace := by
          calc u'.trace = (u' * (j * L + j' * L')).trace := by rw [S.e, Matrix.mul_one]
            _ = _ := by
              rw [Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
                Matrix.trace_mul_comm (u' * j) L, Matrix.trace_mul_comm (u' * j') L',
                ← Matrix.mul_assoc L, ← Matrix.mul_assoc L', ← hpd, ← htd]
        have e2 : p.trace = 2 * c := by
          rw [hcp, Matrix.trace_smul, Matrix.trace_one]; simp [mul_comm]
        rw [htr, e2] at e1
        linear_combination -e1
      have c0 : c ≠ 0 := by
        intro h0
        rw [h0] at cc
        exact hβ (by simpa using cc.symm)
      have u3 : u' * j' = (-c) • j' := by rw [u2, t_scal tt trt c0]; simp
      rcases eq_or_eq_neg_of_sq_eq_sq c β cc with h | h
      · exact Or.inl (det_by S (by rw [u1, huj, h]) (by rw [u3, huj', h]))
      · exact Or.inr (Or.inl (det_by S (by rw [u1, Matrix.neg_mul, huj, h]; simp)
          (by rw [u3, Matrix.neg_mul, huj', h]; simp)))
    · have hu : IsUnit r.det := isUnit_iff_ne_zero.2 (det_r hs hr r0)
      exact Or.inr (Or.inr (finish S hρe (Matrix.mul_nonsing_inv r hu) (Matrix.nonsing_inv_mul r hu)
        (fun g hg => (hr g hg).symm)))
  · have hu : IsUnit q.det := isUnit_iff_ne_zero.2 (det_q hs hq q0)
    refine Or.inr (Or.inr (finish S hρe (Matrix.nonsing_inv_mul q hu) (Matrix.mul_nonsing_inv q hu) fun g hg => ?_))
    calc s' g * q⁻¹ = q⁻¹ * (q * s' g) * q⁻¹ := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
      _ = q⁻¹ * (s g * q) * q⁻¹ := by rw [hq g hg]
      _ = q⁻¹ * s g := by rw [mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]

theorem st2 : TensorFactorization := by
  intro K Γ _ _ _ H ρ s Φ hN hs hρ
  have hinj := Φ.injective
  refine ⟨?_, ?_, fun r w m hw h => scalar_of_kronecker_eq_one_kronecker hw h⟩
  · intro x hx
    obtain ⟨A, rfl⟩ := Φ.surjective x
    have key : ∀ m : SquareMatrix₄ 2 K, A * ((1 : SquareMatrix₄ 2 K) ⊗ₖ m) = ((1 : SquareMatrix₄ 2 K) ⊗ₖ m) * A := by
      refine span_all hs ?_ ?_ ?_ ?_
      · simp
      · intro x y hx hy
        rw [Matrix.kronecker_add, mul_add, add_mul, hx, hy]
      · intro c x hx
        rw [Matrix.kronecker_smul, mul_smul_comm, smul_mul_assoc, hx]
      · rintro _ ⟨h, hh, rfl⟩
        apply hinj
        rw [map_mul, map_mul, ← hρ h hh]
        exact hx h hh
    choose y hy using fun a c => central (fun m => blk_rel (key m) a c)
    exact ⟨Matrix.of y, by rw [of_blk (R := Matrix.of y) (w := 1) hy]⟩
  · intro g
    obtain ⟨A, hA⟩ := Φ.surjective (ρ g).val
    have key : ∀ m : SquareMatrix₄ 2 K, ∃ m' : SquareMatrix₄ 2 K, A * ((1 : SquareMatrix₄ 2 K) ⊗ₖ m) = ((1 : SquareMatrix₄ 2 K) ⊗ₖ m') * A := by
      refine span_all hs ⟨0, by simp⟩ ?_ ?_ ?_
      · rintro x y ⟨x', hx⟩ ⟨y', hy⟩
        exact ⟨x' + y', by rw [Matrix.kronecker_add, Matrix.kronecker_add, mul_add, add_mul, hx, hy]⟩
      · rintro c x ⟨x', hx⟩
        exact ⟨c • x', by rw [Matrix.kronecker_smul, Matrix.kronecker_smul, mul_smul_comm, smul_mul_assoc, hx]⟩
      · rintro _ ⟨h, hh, rfl⟩
        have hh' : g * h * g⁻¹ ∈ H := hN.conj_mem h hh g
        refine ⟨s (g * h * g⁻¹), ?_⟩
        apply hinj
        rw [map_mul, map_mul, ← hρ h hh, ← hρ _ hh', hA, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
        congr 2
        group
    have hAu : IsUnit A := by
      have : IsUnit (Φ A) := hA ▸ (ρ g).isUnit
      simpa using this.map Φ.symm
    have hAd : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).1 hAu).ne_zero
    obtain ⟨a0, c0, hne⟩ : ∃ a c, blk A a c ≠ 0 := by
      by_contra hh
      push Not at hh
      refine hAu.ne_zero ?_
      ext ⟨a, b⟩ ⟨c, d⟩
      exact congr_fun₂ (hh a c) b d
    set w := blk A a0 c0 with hwd
    have hw : w.det ≠ 0 := unit_of (fun m => (key m).imp fun m' e => blk_rel e a0 c0) hne
    have hwu : IsUnit w.det := isUnit_iff_ne_zero.2 hw
    have cen : ∀ a c, ∃ r : K, blk A a c = r • w := fun a c => by
      obtain ⟨r, hr⟩ := central (p := w⁻¹ * blk A a c) (fun m => by
        obtain ⟨m', e⟩ := key m
        have e1 : w * m = m' * w := blk_rel e a0 c0
        have e2 := blk_rel e a c
        have e3 : w⁻¹ * m' = m * w⁻¹ := by
          calc w⁻¹ * m' = w⁻¹ * m' * (w * w⁻¹) := by rw [Matrix.mul_nonsing_inv _ hwu, mul_one]
            _ = w⁻¹ * (m' * w) * w⁻¹ := by simp only [mul_assoc]
            _ = w⁻¹ * (w * m) * w⁻¹ := by rw [e1]
            _ = m * w⁻¹ := by rw [← mul_assoc w⁻¹, Matrix.nonsing_inv_mul _ hwu, one_mul]
        rw [mul_assoc, e2, ← mul_assoc, e3, mul_assoc])
      refine ⟨r, ?_⟩
      calc blk A a c = w * (w⁻¹ * blk A a c) := by rw [← mul_assoc, Matrix.mul_nonsing_inv _ hwu, one_mul]
        _ = r • w := by rw [hr]; simp
    choose R hR using cen
    have hAR : A = Matrix.of R ⊗ₖ w := of_blk hR
    have hRd : (Matrix.of R : SquareMatrix₄ 2 K).det ≠ 0 := by
      intro h0
      apply hAd
      rw [hAR, Matrix.det_kronecker, h0]
      simp
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of R) hRd, Matrix.GeneralLinearGroup.mkOfDetNeZero w hw, ?_⟩
    rw [← hA, hAR]
    rfl

end AbelianSurfaceModularity.IsIntegralPureCoefficients
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Matrix
open EllipticTateModule (ez SplC IsComplexConjugation₄)
open scoped Classical Matrix
noncomputable section
namespace AbelianSurfaceModularity.OrdinaryPiecesLinearAlgebra
variable {l : ℕ} [Fact l.Prime]

theorem aeval_eigenvalue_eq_zero {r : ℕ} (Q : ℤ[X]) (Φ : SquareMatrix₄ r ℤ_[l]) (c : Fin r → ℤ_[l]) (c0 : c ≠ 0) (μ : ℤ_[l]) (e : Φ *ᵥ c = μ • c)
    (h : aeval Φ Q = 0) : aeval μ Q = 0 := by
  have pw : ∀ n : ℕ, (Φ ^ n) *ᵥ c = μ ^ n • c := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, e, smul_smul, pow_succ]
  have all : ∀ f : ℤ[X], (aeval Φ f) *ᵥ c = aeval μ f • c := fun f => by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Matrix.add_mulVec, hp, hq, add_smul]
    | monomial n a =>
      rw [aeval_monomial, aeval_monomial, eq_intCast, eq_intCast, ← zsmul_eq_mul, ← zsmul_eq_mul,
        Matrix.smul_mulVec, pw, smul_assoc]
  have := all Q
  rw [h, Matrix.zero_mulVec] at this
  exact (smul_eq_zero.1 this.symm).resolve_right c0

theorem unit_of (Q : ℤ[X]) (μ : ℤ_[l]) (hQ : aeval μ Q = 0) (hD : ¬ (l : ℤ) ∣ Q.eval 1 * Q.eval (-1)) :
    IsUnit (μ ^ 2 - 1) := by
  by_contra hn
  have h0 : PadicInt.toZMod (μ ^ 2 - 1) = 0 := by
    have : μ ^ 2 - 1 ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by
      rw [PadicInt.ker_toZMod]; exact (IsLocalRing.mem_maximalIdeal _).2 hn
    exact this
  have hm : PadicInt.toZMod μ * PadicInt.toZMod μ = 1 := by
    rw [map_sub, map_pow, map_one, sub_eq_zero] at h0
    rw [← sq, h0]
  have ev : (Q.map (Int.castRingHom (ZMod l))).eval (PadicInt.toZMod μ) = 0 := by
    have := congrArg (PadicInt.toZMod (p := l)) hQ
    rw [aeval_def, hom_eval₂, map_zero] at this
    rw [eval_map, ← this]
    congr 1
    exact Subsingleton.elim _ _
  have fin : ∀ i : ℤ, PadicInt.toZMod μ = (i : ZMod l) → (l : ℤ) ∣ Q.eval i := fun i e => by
    rw [e] at ev
    have := eval_intCast_map (Int.castRingHom (ZMod l)) Q i
    rw [ev] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 this.symm
  rcases mul_self_eq_one_iff.1 hm with e | e
  · exact hD (Dvd.dvd.mul_right (fin 1 (by simpa using e)) _)
  · exact hD (Dvd.dvd.mul_left (fin (-1) (by simpa using e)) _)

theorem rk (Q : ℤ[X]) (hc : ¬ (l : ℤ) ∣ Q.coeff 2) {r : ℕ}
    (h : 4 ≤ r + (Q.map (Int.castRingHom (ZMod l))).rootMultiplicity 0) : 2 ≤ r := by
  have c2 : (Q.map (Int.castRingHom (ZMod l))).coeff 2 ≠ 0 := by
    rw [coeff_map]
    exact fun e => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 e)
  have ne : Q.map (Int.castRingHom (ZMod l)) ≠ 0 := fun e => c2 (by rw [e, coeff_zero])
  have : (Q.map (Int.castRingHom (ZMod l))).rootMultiplicity 0 ≤ 2 := by
    rw [rootMultiplicity_le_iff ne]
    simp only [map_zero, sub_zero]
    exact fun d => c2 (X_pow_dvd_iff.1 d 2 (by omega))
  omega

theorem injective_padicInt_toAlgClosure : Function.Injective (zq l) :=
  (algebraMap ℚ_[l] (Ql l)).injective.comp (Subtype.val_injective)

theorem det_up {n : ℕ} (r : Rep n ℤ_[l]) (g : G) : (up r g).val.det = zq l (r g).val.det :=
  ((zq l).map_det _).symm

theorem det_s (hP : T.EndomorphismActionPieces) {S : Sys} {k : Fld} {x : S.E} {b : ℤ} {β : ℤ_[l]} {s s' : Rep 2 ℤ_[l]}
    (h : S.SystemConsequences) (hSq : S.IsTraceZeroSquareRoot x b) (hβ : β ^ 2 = b) (hfix : ∀ g ∈ Gal k, S.a g x = x)
    (p : S.IsEigenlatticeAction (Gal k) x β s) (p' : S.IsEigenlatticeAction (Gal k) x (-β) s') {g : G} (hg : g ∈ Gal k) :
    IsContinuousFinitelyRamified k (up s) ∧ (S.ρ l g).val.det = (s g).val.det * (s' g).val.det := by
  have A := (hP S h).2 l k x b hSq hfix
  have h1 := (A.2 β hβ).2 s p
  have h2 := (A.2 (-β) (by rw [neg_sq]; exact hβ)).2 s' p'
  have hb : (zq l β) ^ 2 = b := by rw [← map_pow, hβ]; simp
  rw [map_neg] at h2
  obtain ⟨R, h3, -⟩ := (A.1 (zq l β) hb).2 (up s) (up s') h1 h2
  refine ⟨R, injective_padicInt_toAlgClosure ?_⟩
  have h4 := congrArg (fun f => f.coeff 0) (h3 g hg).1
  simp only [mul_coeff_zero] at h4
  rw [map_mul, ← det_up, ← det_up, ← det_up, Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff (up s g).val,
    Matrix.det_eq_sign_charpoly_coeff (up s' g).val, h4]
  simp
  ring

theorem off_of {B : Finset ℕ} {P : Ideal Zb} (hP : P.IsMaximal) (hB : l ∉ B) (hl : (l : Zb) ∈ P) : Off B P := by
  intro q hq hqp hqP
  have ne : q ≠ l := fun e => hB (e ▸ hq)
  have co : IsCoprime (q : ℤ) (l : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hqp Fact.out).2 ne)
  obtain ⟨u, v, e⟩ := co
  refine hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have := congrArg (Int.castRingHom Zb) e
  simp only [map_add, map_mul, map_one, map_natCast, eq_intCast] at this
  rw [← this]
  exact P.add_mem (P.mul_mem_left _ hqP) (P.mul_mem_left _ hl)
end AbelianSurfaceModularity.OrdinaryPiecesLinearAlgebra
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open scoped Classical Matrix Pointwise nonZeroDivisors
open EllipticTateModule EllipticTateModule.ResidualFullImage TotallyRealModularity TotallyRealModularity.ResidualImagePowerSums
noncomputable section
namespace AbelianSurfaceModularity
theorem OrdinaryPiecesLinearAlgebra.big : T.SystemBigImage := by
  intro k M a B c hTR hCf hnD
  obtain ⟨hM, hint', hpure'⟩ := hCf
  have hint : ∀ P, IsIntegral ℤ (a P) := fun P => (hint' P).1
  have hpure : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ (σ : M →+* ℂ) (α : ℂ),
      α ^ 2 - σ (a P) * α + normOfPlaceUnder k P = 0 → ‖α‖ = √(normOfPlaceUnder k P) := fun P h1 h2 σ α e =>
    hpure' P h1 h2 σ α (by simpa [map_natCast] using e)
  have hI := EllipticTateModule.ine
  have hfd := hTR.1
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  obtain ⟨h, h0, hprin⟩ := principal' k hfd
  obtain ⟨n, n0, hMB⟩ := bound k hfd B c
  have hm0 : 0 < 2 * n * h := by positivity
  by_cases hmem : ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]) (ρ : Rep 2 ℤ_[l]), SplC l k ∧ LatticeSystemMember k M a B lam ρ
  swap
  · exact ⟨0, fun l _ lam ρ _ hs _ mb => (hmem ⟨l, _, lam, ρ, hs, mb⟩).elim⟩
  obtain ⟨P₀, hP₀, off₀, hne₀⟩ : ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧
      ps (a P) (normOfPlaceUnder k P) (2 * n * h) ^ 2 ≠ 4 * (normOfPlaceUnder k P : M) ^ (2 * n * h) := by
    obtain ⟨l, _, lam, ρ, s2, mb⟩ := hmem
    exact ex_P hfd mb s2 hm0
  obtain ⟨π, hspan⟩ := hprin (P₀.under (𝓞 k)) (by
    have := (WeilDeligneTheory.ptP k inferInstance P₀ hP₀).ov
    exact this ▸ (WeilDeligneTheory.ptP k inferInstance P₀ hP₀).v.ne_bot)
  obtain ⟨ba, hba⟩ := ResidualImagePowerSums.avoid k M hTR hM π (2 * n) (normOfPlaceUnder k P₀) (2 * n * h) (a P₀) (hint _) (hpure P₀ hP₀ off₀) hne₀
  obtain ⟨C, hC⟩ := EllipticTateModule.dck
  obtain ⟨NK, hNK, hher⟩ := WeilDeligneTheory.hermite k B 2 hfd
  have hb : ∀ K : Fld, ∃ b' : ℕ, IsQuadraticExtensionFld k K →
      ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) (r : G → GL (Fin 2) (ZMod l)), b' < l →
      ResidualImagePowerSums.ResidualRepBasisData k B (fun P => lam (a P)) r → (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) →
      (∀ g ∈ Gal k, g ∉ Gal K → ad (r g).val) → False := fun K => by
    by_cases h : IsQuadraticExtensionFld k K
    · obtain ⟨b', hb'⟩ := ResidualImagePowerSums.exists_bound_not_antidiagonal_off_subgroup hI hfd hM hint h.fd fun x => hnD ⟨K, h, B, x⟩
      exact ⟨b', fun _ => hb'⟩
    · exact ⟨0, fun a1 => (h a1).elim⟩
  choose bK hbK using hb
  obtain ⟨bm, hbm⟩ := ((fin_fld NK hNK).image bK).bddAbove
  obtain ⟨b0, hb0⟩ := nat_bound hP₀
  refine ⟨5 + ba + C + bm + b0, fun l _ lam ρ hlb hspk hcl mb => ?_⟩
  have hl : l.Prime := Fact.out
  obtain ⟨P, hP, hlP⟩ := AutomorphyLiftingStatement.exists_over hl
  obtain ⟨X, x1, x2⟩ := mb.ord P hP hlP
  let Z := Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := l)) X
  have pk := ResidualImagePowerSums.residualRepBasisData_of_member hfd mb Z
  have hv : ∀ g, (Z * md ρ g * Z⁻¹).val = (X * ρ g * X⁻¹).val.map PadicInt.toZMod := fun g => by
    have : Z * md ρ g * Z⁻¹ = Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := l)) (X * ρ g * X⁻¹) := by
      rw [map_mul, map_mul, map_inv]; rfl
    rw [this]; rfl
  have hcy : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ d : (ZMod l)ˣ, ∃ g ∈ Ine P, um l (ez l g) = d := by
    intro P hP hlP d
    obtain ⟨u, hu⟩ := um_surjective d
    obtain ⟨g, hg, e⟩ := hI.2.1 l P hP hlP u
    exact ⟨g, hg, by rw [show ez l g = u from e]; exact hu⟩
  have half : ∀ d : (ZMod l)ˣ, ∃ h ∈ img pk.hom, h.val 1 0 = 0 ∧ h.val 1 1 = 1 ∧ h.val 0 0 = d := by
    intro d
    obtain ⟨g, hg, e⟩ := hcy P hP hlP d
    have hk : g ∈ Gal k := (Ine_le_Dec P).trans (hspk P hP hlP) hg
    have v10 : (Z * md ρ g * Z⁻¹).val 1 0 = 0 := by
      rw [hv, Matrix.map_apply, x1 g ⟨Ine_le_Dec P hg, hk⟩, map_zero]
    have v11 : (Z * md ρ g * Z⁻¹).val 1 1 = 1 := by
      rw [hv, Matrix.map_apply, x2 g ⟨hg, hk⟩, map_one]
    have dd := pk.det g hk
    rw [e, Matrix.det_fin_two, v10, v11] at dd
    exact ⟨_, ⟨g, hk, rfl⟩, v10, v11, by simpa using dd⟩
  rcases (hC l (img pk.hom) (by omega)).1 half with hi | ⟨X', hX'⟩
  · exact ResidualImagePowerSums.full_of mb (Z := Z) fun s hs => by
      obtain ⟨g, hg, e⟩ := hi s hs
      exact ⟨g, hg, e⟩
  exfalso
  have pk' := ResidualImagePowerSums.residualRepBasisData_of_member hfd mb (X' * Z)
  let r' : G → GL (Fin 2) (ZMod l) := fun g => X' * Z * md ρ g * (X' * Z)⁻¹
  have hr' : ∀ g, r' g = X' * (Z * md ρ g * Z⁻¹) * X'⁻¹ := fun g => by
    simp only [r', mul_inv_rev, mul_assoc]
  have nB : ¬ ∀ g ∈ Gal k, (r' g).val 1 0 = 0 :=
    ResidualImagePowerSums.noB pk' hI EllipticTateModule.rec hfd hspk rfl hP₀ off₀ (hb0 l hl (by omega)) hspan (hba l (by omega) lam) hMB
      (fun p' h1 h2 => hcl p' h1 h2)
  rcases hX' with st | dd
  · exact nB fun g hg => by
      rw [hr']; exact st _ ⟨g, hg, rfl⟩
  · have hda : ∀ g ∈ Gal k, dg (r' g).val ∨ ad (r' g).val := fun g hg => by
      rw [hr']; exact (dd _ ⟨g, hg, rfl⟩).imp And.symm id
    have hne : ∃ g ∈ Gal k, ¬ dg (r' g).val := by
      by_contra hn
      simp only [not_exists, not_and, not_not] at hn
      exact nB fun g hg => (hn g hg).2
    obtain ⟨K, qK, h2, hun, had⟩ := ResidualImagePowerSums.exK pk' hfd hspk (by omega) hcy hda hne
    have hKN : K ≤ NK := hher K qK.fd qK.le h2.le hun
    have := hbm (Set.mem_image_of_mem bK hKN)
    exact hbK K qK l lam r' (by omega) pk' hun had
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Matrix
open EllipticTateModule (ez SplC IsComplexConjugation₄)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
theorem pord (hP : T.EndomorphismActionPieces) : T.PiecesOrdinary := by
  intro S l _ k x b β s s' h hO hD hSq hβ hfd hspl hfix p p' hdet P hPm hlP
  have hl : l.Prime := Fact.out
  have hI' := EllipticTateModule.ine
  obtain ⟨r, π, Φ, hπ, hr, hΦ, -, hI, hF⟩ := h.toOk.ord l P hPm (OrdinaryPiecesLinearAlgebra.off_of hPm hO.1 hlP) hlP
  have r2 := OrdinaryPiecesLinearAlgebra.rk _ (hO.2 P hPm hlP) hr
  have p0 := p
  have p0' := p'
  obtain ⟨j, hj, ej, cj⟩ := p
  obtain ⟨j', hj', ej', cj'⟩ := p'
  have hIk : ∀ g ∈ Ine P, g ∈ Gal k := fun g hg => hspl P hPm hlP (Ine_le_Dec P hg)
  have hR := (OrdinaryPiecesLinearAlgebra.det_s hP h hSq hβ hfix p0 p0' (Gal k).one_mem).1
  have hs : IsHom (Gal k) s := fun a ha c hc => Units.ext (Matrix.ext fun u v => OrdinaryPiecesLinearAlgebra.injective_padicInt_toAlgClosure (by
    have e : up s (a * c) = Matrix.GeneralLinearGroup.map (zq l) (s a * s c) := by
      rw [map_mul]; exact hR.hom a ha c hc
    exact congrFun (congrFun (congrArg (fun m : GL (Fin 2) (Ql l) => m.val) e) u) v))
  have hu : IsUnit ((l + 1 : ℕ) : ℤ_[l]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  obtain ⟨i0, hi0, e0⟩ := hI'.2.1 l P hPm hlP hu.unit
  have e0' : (ez l i0 : ℤ_[l]) = ((l + 1 : ℕ) : ℤ_[l]) := by rw [e0]; rfl
  have ne1 : ((l + 1 : ℕ) : ℤ_[l]) ≠ 1 := fun e => by
    have : (l : ℤ_[l]) = 0 := by push_cast at e; linear_combination e
    exact hl.ne_zero (by exact_mod_cast this)
  have β0 : β ≠ 0 := by
    rintro rfl
    refine hSq.1 ?_
    have := hβ
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact_mod_cast this.symm
  have hA : ∀ g ∈ Ine P, π * j * (s g).val = π * j := fun g hg => by
    rw [Matrix.mul_assoc, ← cj g (hIk g hg), ← Matrix.mul_assoc, hI g hg]
  have hA' : ∀ g ∈ Ine P, π * j' * (s' g).val = π * j' := fun g hg => by
    rw [Matrix.mul_assoc, ← cj' g (hIk g hg), ← Matrix.mul_assoc, hI g hg]
  have hAF : ∀ φ, IsFrob ⊥ P φ → φ ∈ Gal k → π * j * (s φ).val = Φ * (π * j) := fun φ hφ hk => by
    rw [Matrix.mul_assoc, ← cj φ hk, ← Matrix.mul_assoc, hF φ hφ, Matrix.mul_assoc]
  have ne : π * j ≠ 0 := by
    intro h0
    obtain ⟨f, hf⟩ := OrdinaryPiecesLinearAlgebra.two_rows π hπ r2 j j' (OrdinaryPiecesLinearAlgebra.cols _ j j' β β0 hj hj' ej ej') h0
    have e1 : ((π * j').submatrix f id) * (s' i0).val = (π * j').submatrix f id := by
      conv_rhs => rw [← hA' i0 hi0]
      rfl
    have d1 := congrArg Matrix.det e1
    rw [Matrix.det_mul] at d1
    have d2 : (s' i0).val.det = 1 := mul_left_cancel₀ hf (by rw [d1, mul_one])
    have d3 := (OrdinaryPiecesLinearAlgebra.det_s hP h hSq hβ hfix p0 p0' (hIk i0 hi0)).2
    rw [h.det l i0, hdet P hPm hlP i0 hi0, d2, mul_one, e0'] at d3
    exact ne1 (mul_left_cancel₀ hu.ne_zero (by rw [mul_one, ← sq, d3]))
  obtain ⟨t, ht⟩ : ∃ t, (π * j) t ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ne (Matrix.ext fun a c => congrFun (hn a) c)
  obtain ⟨X, d, d0, ea⟩ := OrdinaryPiecesLinearAlgebra.prim _ ht
  have hY : ∀ g ∈ Ine P, (X * s g * X⁻¹).val 1 0 = 0 ∧ (X * s g * X⁻¹).val 1 1 = 1 := fun g hg =>
    OrdinaryPiecesLinearAlgebra.row X (s g) _ d d0 ea (congrFun (hA g hg) t)
  have Y00 : (X * s i0 * X⁻¹).val 0 0 ≠ 1 := by
    intro e
    have d1 : (X * s i0 * X⁻¹).val.det = (s i0).val.det := Matrix.det_units_conj X (s i0).val
    rw [Matrix.det_fin_two, e, (hY i0 hi0).1, (hY i0 hi0).2, hdet P hPm hlP i0 hi0, e0'] at d1
    exact ne1 (by simpa using d1.symm)
  have hL : ∀ g ∈ loc k P, (X * s g * X⁻¹).val 1 0 = 0 := fun g hg => by
    obtain ⟨g1, g2⟩ := Subgroup.mem_inf.1 hg
    have hi : g * i0 * g⁻¹ ∈ Ine P := by
      have := EllipticTateModule.BigImagePersistence.conj_mem_inertia_smul₉ g hi0
      rwa [show g • P = P from g1] at this
    have e : s g * s i0 = s (g * i0 * g⁻¹) * s g := by
      rw [← hs g g2 i0 (hIk i0 hi0), ← hs _ (hIk _ hi) g g2]; congr 1; group
    have e2 : X * s g * X⁻¹ * (X * s i0 * X⁻¹) = X * s (g * i0 * g⁻¹) * X⁻¹ * (X * s g * X⁻¹) := by
      generalize s (g * i0 * g⁻¹) = w at e ⊢
      simp only [mul_assoc, inv_mul_cancel_left]
      rw [← mul_assoc (s g), e, mul_assoc]
    exact OrdinaryPiecesLinearAlgebra.tri _ _ _ (congrArg Units.val e2) (hY i0 hi0).1 (hY _ hi).1 (hY _ hi).2 Y00
  refine ⟨X, hL, fun g hg => (hY g hg.1).2, fun φ hφ hk => ?_⟩
  have hd := (Subgroup.mem_inf.1 (hI'.2.2.2 ⊥ ⊥ P φ inferInstance inferInstance hPm hφ).1).1
  obtain ⟨c, c0, ec⟩ := OrdinaryPiecesLinearAlgebra.eig (π * j) Φ X (s i0) (s φ) (hA i0 hi0) (hAF φ hφ hk) ne (hY i0 hi0).1 Y00
    (hL φ ⟨hd, hk⟩)
  exact OrdinaryPiecesLinearAlgebra.unit_of _ _ (OrdinaryPiecesLinearAlgebra.aeval_eigenvalue_eq_zero _ Φ c c0 _ ec hΦ) (hD P hPm hlP)
theorem big : T.SystemBigImage := OrdinaryPiecesLinearAlgebra.big
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace BetaCaseModularity

theorem ex_h (φ φ' : Qb →+* ℂ) : ∃ h : G, ∀ z, φ' z = φ (h z) := by
  let f := φ.toRatAlgHom
  let f' := φ'.toRatAlgHom
  let e := AlgEquiv.ofInjectiveField f
  have : Normal ℚ f.fieldRange := Normal.of_algEquiv (show Qb ≃ₐ[ℚ] f.fieldRange from e)
  let g : f.fieldRange →ₐ[ℚ] ℂ := f'.comp (show f.fieldRange ≃ₐ[ℚ] Qb from e.symm).toAlgHom
  have r : g.fieldRange = f.fieldRange := @AlgHom.fieldRange_of_normal ℚ ℂ _ _ _ f.fieldRange this g
  have m : ∀ z, f' z ∈ f.range := fun z => by
    have u : f' z ∈ g.fieldRange := ⟨e z, show f' (e.symm (e z)) = f' z by rw [e.symm_apply_apply]⟩
    exact (show f' z ∈ f.fieldRange from r ▸ u)
  let h' : Qb →ₐ[ℚ] Qb := (e.symm : _ →ₐ[ℚ] Qb).comp (f'.codRestrict f.range m)
  refine ⟨AlgEquiv.ofBijective h' (Algebra.IsAlgebraic.algHom_bijective h'), fun z => ?_⟩
  exact (congrArg Subtype.val (e.apply_symm_apply (f'.codRestrict f.range m z))).symm

theorem gb (g : G) : g ∈ Gal ⊥ := mem_Gal.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes q

theorem inj_mul {R : Type} [CommRing R] {m n p : ℕ} {j : Matrix (Fin m) (Fin n) R} (hj : Function.Injective j.mulVec)
    {A B : Matrix (Fin n) (Fin p) R} (h : j * A = j * B) : A = B := by
  ext a b
  have : j.mulVec (fun i => A i b) = j.mulVec (fun i => B i b) := funext fun r => congrFun (congrFun h r) b
  exact congrFun (hj this) a

variable {l : ℕ} [Fact l.Prime]

theorem padicIntCast_algClosure_injective : Function.Injective (zq l) :=
  fun _ _ e => Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective e)

theorem tr_map {K K' : Type} [CommRing K] [CommRing K'] {n : ℕ} (f : K →+* K') (A : SquareMatrix₄ n K) :
    (A.map f).trace = f A.trace := by simp [Matrix.trace, map_sum]

theorem sqrt_natCast_pow (q e : ℕ) : √((q ^ e : ℕ) : ℝ) = √(q : ℝ) ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), ih, pow_succ]

variable {S : Sys}

theorem rho_eq (h : S.Ok) {k : Fld} (fk : FiniteDimensional ℚ k) {P : Ideal Zb} (hm : P.IsMaximal) (ho : Off S.B P)
    (hl : (l : Zb) ∉ P) {φ ψ : G} (f : IsFrob k P φ) (f' : IsFrob k P ψ) : S.ρ l ψ = S.ρ l φ := by
  have := PerfectRingCohomology.Z.nf k
  have i := ClassFieldsTheory.A.frob_eq f f'
  have u := (h.frob l P hm ho hl).1 _ ⟨i, gb _⟩
  have := h.hom l φ trivial (φ⁻¹ * ψ) trivial
  rwa [mul_inv_cancel_left, u, mul_one] at this

theorem ex_int (h : S.SystemConsequences) {k : Fld} (fk : FiniteDimensional ℚ k) {P : Ideal Zb} (hm : P.IsMaximal) (ho : Off S.B P)
    {φ : G} (f : IsFrob k P φ) (x : S.E) (m : ℕ) (m0 : 0 < m) : ∃ t : ℤ, ∀ (l : ℕ) [Fact l.Prime], (l : Zb) ∉ P →
      (S.τ l x * (S.ρ l φ).val ^ m).trace = t := by
  obtain ⟨e, φ₀, e0, f0, -, E⟩ := h.frk k P φ fk hm ho f
  obtain ⟨t, ht⟩ := h.rat x P φ₀ (e * m - 1) hm ho f0
  refine ⟨t, fun l _ hl => ?_⟩
  rw [← ht l hl, E l hl, Units.val_pow_eq_pow_val, ← pow_mul, Nat.sub_add_cancel (Nat.mul_pos e0 m0)]

def HasFrobeniusIntegersAt (S : Sys) (t : S.E) (F : Fld) (P : Ideal Zb) (w : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∀ φ, IsFrob F P φ → ∀ (l : ℕ) [Fact l.Prime], (l : Zb) ∉ P → (S.ρ l φ).val.trace = w.1 ∧
    (S.τ l t * (S.ρ l φ).val).trace = w.2.1 ∧ ((S.ρ l φ).val ^ 2).trace = w.2.2.1 ∧
    (S.τ l t * (S.ρ l φ).val ^ 2).trace = w.2.2.2

theorem exists_frobenius_data_at_good_prime (h : S.SystemConsequences) (t : S.E) {F : Fld} (fk : FiniteDimensional ℚ F) {P : Ideal Zb} (hm : P.IsMaximal)
    (ho : Off S.B P) : ∃ w, HasFrobeniusIntegersAt S t F P w := by
  have := hm
  obtain ⟨φ, f⟩ := WeilDeligneTheory.ex_frob F P
  obtain ⟨w0, h0⟩ := ex_int h fk hm ho f 1 1 (by simp)
  obtain ⟨w1, h1⟩ := ex_int h fk hm ho f t 1 (by simp)
  obtain ⟨w2, h2⟩ := ex_int h fk hm ho f 1 2 (by simp)
  obtain ⟨w3, h3⟩ := ex_int h fk hm ho f t 2 (by simp)
  refine ⟨(w0, w1, w2, w3), fun ψ f' l _ hl => ?_⟩
  rw [rho_eq h.toOk fk hm ho hl f f']
  have a0 := h0 l hl
  have a1 := h1 l hl
  have a2 := h2 l hl
  have a3 := h3 l hl
  simp only [map_one, one_mul, pow_one] at a0 a1 a2 a3
  exact ⟨a0, a1, a2, a3⟩

def Gd (S : Sys) (t : S.E) (F : Fld) (P : Ideal Zb) (w : ℤ × ℤ × ℤ × ℤ) : Prop :=
  (P.IsMaximal ∧ Off S.B P ∧ HasFrobeniusIntegersAt S t F P w) ∨ (¬ (P.IsMaximal ∧ Off S.B P) ∧ w = 0)
def wt (S : Sys) (t : S.E) (F : Fld) (P : Ideal Zb) : ℤ × ℤ × ℤ × ℤ := Classical.epsilon (Gd S t F P)
theorem wt_spec (h : S.SystemConsequences) (t : S.E) {F : Fld} (fk : FiniteDimensional ℚ F) (P : Ideal Zb) : Gd S t F P (wt S t F P) := by
  refine Classical.epsilon_spec ?_
  by_cases q : P.IsMaximal ∧ Off S.B P
  · obtain ⟨w, hw⟩ := exists_frobenius_data_at_good_prime h t fk q.1 q.2
    exact ⟨w, .inl ⟨q.1, q.2, hw⟩⟩
  · exact ⟨0, .inr ⟨q, rfl⟩⟩

theorem eig (h : S.SystemConsequences) {F : Fld} (fk : FiniteDimensional ℚ F) {P : Ideal Zb} (hm : P.IsMaximal) (ho : Off S.B P)
    {φ : G} (f : IsFrob F P φ) (hl : (l : Zb) ∉ P) (ι : Ql l ≃+* ℂ) {z : Ql l}
    (hz : (up (S.ρ l) φ).val.charpoly.IsRoot z) : IsIntegral ℤ (ι z) ∧ ‖ι z‖ = √(normOfPlaceUnder F P) := by
  obtain ⟨e, φ₀, e0, f0, q, E⟩ := h.frk F P φ fk hm ho f
  have cp := (h.frob l P hm ho hl).2 φ₀ f0
  obtain ⟨mo, -, pu, -⟩ := h.pol P hm ho
  have hA : (up (S.ρ l) φ).val = (up (S.ρ l) φ₀).val ^ e := by
    show ((S.ρ l φ).val).map (zq l) = ((S.ρ l φ₀).val).map (zq l) ^ e
    rw [E l hl, Units.val_pow_eq_pow_val]
    exact map_pow (zq l).mapMatrix _ e
  have sp := Matrix.mem_spectrum_of_isRoot_charpoly hz
  rw [hA, spectrum.map_pow_of_pos _ e0] at sp
  obtain ⟨z₀, m₀, rfl⟩ := sp
  have r₀ : (up (S.ρ l) φ₀).val.charpoly.IsRoot z₀ := Matrix.mem_spectrum_iff_isRoot_charpoly.1 m₀
  have c2 : (up (S.ρ l) φ₀).val.charpoly = (S.Q P).map (Int.castRingHom _) := by
    show (((S.ρ l φ₀).val).map (zq l)).charpoly = _
    rw [Matrix.charpoly_map, cp, Polynomial.map_map]
    congr 1
  rw [c2, IsRoot.def, eval_map] at r₀
  have r1 : aeval (ι z₀) (S.Q P) = 0 := by
    have := congrArg (ι : Ql l →+* ℂ) r₀
    rw [map_zero, hom_eval₂] at this
    rwa [aeval_def, ← (RingHom.ext_int _ _ : (ι : Ql l →+* ℂ).comp (Int.castRingHom _) = algebraMap ℤ ℂ)]
  refine ⟨?_, ?_⟩
  · rw [map_pow]
    exact IsIntegral.pow ⟨S.Q P, mo, by rwa [aeval_def] at r1⟩ e
  · rw [map_pow, norm_pow, pu _ r1, q, sqrt_natCast_pow]

end BetaCaseModularity
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace BetaCaseModularity
variable {M : Fld}
def aw (δ : M) (w : ℤ × ℤ × ℤ × ℤ) : M := ((w.1 : M) + (w.2.1 : M) / δ) / 2
def a2 (δ : M) (w : ℤ × ℤ × ℤ × ℤ) : M := ((w.2.2.1 : M) + (w.2.2.2 : M) / δ) / 2
def dw (δ : M) (w : ℤ × ℤ × ℤ × ℤ) : M := (aw δ w ^ 2 - a2 δ w) / 2
def aP (S : Sys) (t : S.E) (F : Fld) (δ : M) (P : Ideal Zb) : M := aw δ (wt S t F P)
def dP (S : Sys) (t : S.E) (F : Fld) (δ : M) (P : Ideal Zb) : M := dw δ (wt S t F P)

theorem two_mul_det_eq_trace_sq_sub_trace_mul_self {K : Type} [CommRing K] (A : SquareMatrix₄ 2 K) : 2 * A.det = A.trace ^ 2 - (A * A).trace := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

variable {l : ℕ} [Fact l.Prime] {S : Sys}

theorem up_tr (ρ : Rep 4 ℤ_[l]) (g : G) : (up ρ g).val.trace = zq l (ρ g).val.trace := tr_map (zq l) _
theorem up_mul_tr (x : S.E) (g : G) : (S.tq l x * (up (S.ρ l) g).val).trace = zq l (S.τ l x * (S.ρ l g).val).trace := by
  show ((S.τ l x).map (zq l) * (S.ρ l g).val.map (zq l)).trace = _
  rw [← Matrix.map_mul, tr_map]

theorem piece (h : S.Ok) {t : S.E} {F : Fld} {P : Ideal Zb} {w} (hw : HasFrobeniusIntegersAt S t F P w) {φ : G} (f : IsFrob F P φ)
    (hl : (l : Zb) ∉ P) {δ : M} (e : M →+* Ql l) {β : Ql l} (eδ : e δ = β) (b0 : β ≠ 0) {s : Rep 2 (Ql l)}
    (hs : IsHom (Gal F) s) (T : ∀ g ∈ Gal F, 2 * β * (s g).val.trace =
      β * (up (S.ρ l) g).val.trace + (S.tq l t * (up (S.ρ l) g).val).trace) :
    (s φ).val.trace = e (aw δ w) ∧ (s φ).val.det = e (dw δ w) := by
  obtain ⟨w0, w1, w2, w3⟩ := hw φ f l hl
  have e2 : (S.ρ l (φ * φ)).val = (S.ρ l φ).val ^ 2 := by rw [h.hom l φ trivial φ trivial, Units.val_mul, sq]
  have t1 := T φ f.1
  have t2 := T (φ * φ) (mul_mem f.1 f.1)
  rw [up_mul_tr, up_tr, w0, w1, map_intCast, map_intCast] at t1
  rw [up_mul_tr, up_tr, e2, w2, w3, map_intCast, map_intCast, hs φ f.1 φ f.1, Units.val_mul] at t2
  have hA : (s φ).val.trace = e (aw δ w) := by
    simp only [aw, map_div₀, map_add, map_intCast, eδ, map_ofNat]
    field_simp
    linear_combination t1
  have hB : ((s φ).val * (s φ).val).trace = e (a2 δ w) := by
    simp only [a2, map_div₀, map_add, map_intCast, eδ, map_ofNat]
    field_simp
    linear_combination t2
  refine ⟨hA, ?_⟩
  have := two_mul_det_eq_trace_sq_sub_trace_mul_self (s φ).val
  simp only [dw, map_div₀, map_sub, map_pow, map_ofNat, ← hA, ← hB]
  field_simp
  linear_combination this

theorem two_roots {K : Type} [Field K] [IsAlgClosed K] (A : SquareMatrix₄ 2 K) : ∃ z₁ z₂, A.charpoly.IsRoot z₁ ∧
    A.charpoly.IsRoot z₂ ∧ A.trace = z₁ + z₂ ∧ A.det = z₁ * z₂ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root A.charpoly (by rw [Matrix.charpoly_degree_eq_dim]; simp)
  have e : ∀ y, A.charpoly.IsRoot y ↔ y ^ 2 - A.trace * y + A.det = 0 := fun y => by
    rw [Matrix.charpoly_fin_two, IsRoot.def]
    simp
  rw [e] at hz
  refine ⟨z, A.trace - z, (e _).2 hz, (e _).2 (by linear_combination hz), by ring, by linear_combination hz⟩

theorem ex_l (P : Ideal Zb) (hm : P.IsMaximal) : ∃ l : ℕ, l.Prime ∧ (l : Zb) ∉ P := by
  by_cases h : ((2 : ℕ) : Zb) ∈ P
  · refine ⟨3, Nat.prime_three, fun h' => hm.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
    have := P.sub_mem h' h
    rwa [show ((3 : ℕ) : Zb) - ((2 : ℕ) : Zb) = 1 by norm_num] at this
  · exact ⟨2, Nat.prime_two, h⟩

theorem pts (hP : T.EndomorphismActionPieces) (h : S.SystemConsequences) {t : S.E} {b : ℤ} (q : S.IsTraceZeroSquareRoot t b) {F : Fld} (fk : FiniteDimensional ℚ F)
    (hf : ∀ g ∈ Gal F, S.a g t = t) {δ : M} (hδ : δ ^ 2 = b) {P : Ideal Zb} (hm : P.IsMaximal) (ho : Off S.B P)
    (σ : M →+* ℂ) : ∃ z₁ z₂ : ℂ, IsIntegral ℤ z₁ ∧ IsIntegral ℤ z₂ ∧ ‖z₁‖ = √(normOfPlaceUnder F P) ∧ ‖z₂‖ = √(normOfPlaceUnder F P) ∧
      σ (aP S t F δ P) = z₁ + z₂ ∧ σ (dP S t F δ P) = z₁ * z₂ := by
  obtain ⟨l, lp, hl⟩ := ex_l P hm
  have : Fact l.Prime := ⟨lp⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  let e : M →+* Ql l := (ι.symm : ℂ →+* Ql l).comp σ
  have hβ : (e δ) ^ 2 = b := by rw [← map_pow, hδ, map_intCast]
  have b0 : e δ ≠ 0 := fun z => q.1 (by
    rw [z] at hβ
    exact_mod_cast (by simpa using hβ.symm : (b : Ql l) = 0))
  have C := ((hP S h).2 l F t b q hf).1
  obtain ⟨⟨s, hs⟩, A⟩ := C _ hβ
  obtain ⟨⟨s', hs'⟩, -⟩ := C (-(e δ)) (by rwa [neg_sq])
  obtain ⟨R, T, -⟩ := A s s' hs hs'
  have := hm
  obtain ⟨φ, f⟩ := WeilDeligneTheory.ex_frob F P
  rcases wt_spec h t fk P with ⟨-, -, hw⟩ | ⟨n, -⟩
  swap
  · exact absurd ⟨hm, ho⟩ n
  obtain ⟨p1, p2⟩ := piece h.toOk hw f hl e rfl b0 R.hom (fun g hg => (T g hg).2)
  obtain ⟨z₁, z₂, r₁, r₂, e₁, e₂⟩ := two_roots (s φ).val
  have cp := (T φ f.1).1
  have r : ∀ z, (s φ).val.charpoly.IsRoot z → (up (S.ρ l) φ).val.charpoly.IsRoot z := fun z hz => by
    rw [cp, IsRoot.def, eval_mul, hz.eq_zero, zero_mul]
  obtain ⟨i₁, n₁⟩ := eig h fk hm ho f hl ι (r _ r₁)
  obtain ⟨i₂, n₂⟩ := eig h fk hm ho f hl ι (r _ r₂)
  refine ⟨ι z₁, ι z₂, i₁, i₂, n₁, n₂, ?_, ?_⟩
  · rw [← map_add, ← e₁, p1]; simp [e, aP]
  · rw [← map_mul, ← e₂, p2]; simp [e, dP]

theorem cf (hP : T.EndomorphismActionPieces) (h : S.SystemConsequences) {t : S.E} {b : ℤ} (q : S.IsTraceZeroSquareRoot t b) {F : Fld} (fk : FiniteDimensional ℚ F)
    (hf : ∀ g ∈ Gal F, S.a g t = t) (fM : FiniteDimensional ℚ M) {δ : M} (hδ : δ ^ 2 = b) :
    IsIntegralPureCoefficients F M (aP S t F δ) (dP S t F δ) S.B := by
  refine ⟨fM, fun P => ?_, fun P hm ho σ α ha => ?_⟩
  · rcases wt_spec h t fk P with ⟨hm, ho, -⟩ | ⟨-, e⟩
    · let σ : M →+* ℂ := ((IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ) : Qb →+* ℂ).comp (algebraMap M Qb)
      obtain ⟨z₁, z₂, i₁, i₂, -, -, e₁, e₂⟩ := pts hP h q fk hf hδ hm ho σ
      have d : ∀ x : M, IsIntegral ℤ (σ x) → IsIntegral ℤ x := fun x =>
        (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).1
      exact ⟨d _ (e₁ ▸ i₁.add i₂), d _ (e₂ ▸ i₁.mul i₂)⟩
    · simp [aP, dP, aw, dw, a2, e, isIntegral_zero]
  · obtain ⟨z₁, z₂, -, -, n₁, n₂, e₁, e₂⟩ := pts hP h q fk hf hδ hm ho σ
    rw [e₁, e₂] at ha
    have : (α - z₁) * (α - z₂) = 0 := by linear_combination ha
    rcases mul_eq_zero.1 this with e | e
    · rw [sub_eq_zero.1 e, n₁]
    · rw [sub_eq_zero.1 e, n₂]

end BetaCaseModularity
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace BetaCaseModularity
variable {M : Fld} {l : ℕ} [Fact l.Prime] {S : Sys}

theorem isometry_zq₂ : Isometry (zq l) := AddMonoidHomClass.isometry_of_norm (zq l) fun x => by
  show ‖algebraMap ℚ_[l] (Ql l) x‖ = ‖x‖
  rw [norm_algebraMap']; rfl

theorem cont_of {H : Set G} {s : Rep 2 ℤ_[l]} (hc : ContinuousOn (fun g => (up s g).val) H) :
    ContinuousOn (fun g => (s g).val) H := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  have := ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hc
  exact isometry_zq₂.isEmbedding.isInducing.continuousOn_iff.2 this

theorem hom_of {H : Subgroup G} {s : Rep 2 ℤ_[l]} (hc : IsHom H (up s)) : IsHom H s := fun a ha b hb => by
  refine Units.ext (Matrix.map_injective padicIntCast_algClosure_injective ?_)
  have := congrArg Units.val (hc a ha b hb)
  rw [Units.val_mul] at this ⊢
  show (s (a * b)).val.map (zq l) = ((s a).val * (s b).val).map (zq l)
  rw [Matrix.map_mul]
  exact this

theorem det_neg {K : Type} [CommRing K] (A : SquareMatrix₄ 2 K) (h0 : A.trace = 0) (sq : A * A = 1) : A.det = -1 := by
  have e := congrFun (congrFun sq 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e
  rw [Matrix.det_fin_two]
  rw [Matrix.trace_fin_two] at h0
  linear_combination A 0 0 * h0 - e

theorem cx2 {c : G} (hc : IsComplexConjugation₄ c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  refine AlgEquiv.ext fun z => φ.injective ?_
  show φ (c (c z)) = φ z
  rw [hφ, hφ, star_star]

theorem pieces_trace_and_induced (hP : T.EndomorphismActionPieces) (h : S.SystemConsequences) {t : S.E} {b : ℤ} (q : S.IsTraceZeroSquareRoot t b) {F : Fld} (hf : ∀ g ∈ Gal F, S.a g t = t)
    {β : ℤ_[l]} (hβ : β ^ 2 = b) {s s' : Rep 2 ℤ_[l]} (ps : S.IsEigenlatticeAction (Gal F) t β s) (ps' : S.IsEigenlatticeAction (Gal F) t (-β) s') :
    IsContinuousFinitelyRamified F (up s) ∧ (∀ g ∈ Gal F, (up (S.ρ l) g).val.charpoly = (up s g).val.charpoly * (up s' g).val.charpoly ∧
      2 * zq l β * (up s g).val.trace = zq l β * (up (S.ρ l) g).val.trace + (S.tq l t * (up (S.ρ l) g).val).trace) ∧
    (IsQuadraticExtensionFld ⊥ F → (∀ g, g ∉ Gal F → S.a g t = -t) → IsInd ⊥ F (up s) (up (S.ρ l))) := by
  have C := (hP S h).2 l F t b q hf
  have h1 := (C.2 β hβ).2 s ps
  have h2 := (C.2 (-β) (by rwa [neg_sq])).2 s' ps'
  rw [map_neg] at h2
  exact (C.1 (zq l β) (by rw [← map_pow, hβ, map_intCast])).2 _ _ h1 h2

theorem pf (hP : T.EndomorphismActionPieces) (hd : T.ORD) (h : S.SystemConsequences) {t : S.E} {b : ℤ} (q : S.IsTraceZeroSquareRoot t b) {F : Fld}
    (fk : FiniteDimensional ℚ F) (hf : ∀ g ∈ Gal F, S.a g t = t) (so : S.Ord l)
    {β : ℤ_[l]} (hβ : β ^ 2 = b) {s s' : Rep 2 ℤ_[l]} (ps : S.IsEigenlatticeAction (Gal F) t β s) (ps' : S.IsEigenlatticeAction (Gal F) t (-β) s') :
    InertiaEigenvaluesOneOrCyclotomic F (up s) ∧ IsPureOfWeight₅ 1 F (up s) := by
  obtain ⟨-, T, -⟩ := pieces_trace_and_induced hP h q hf hβ ps ps'
  have r : ∀ g ∈ Gal F, ∀ z ∈ (up s g).val.charpoly.roots, (up (S.ρ l) g).val.charpoly.IsRoot z := fun g hg z hz => by
    rw [(T g hg).1, IsRoot.def, eval_mul, ((mem_roots (Matrix.charpoly_monic _).ne_zero).1 hz).eq_zero, zero_mul]
  refine ⟨fun P hm hl g hg z hz => ((hd S l h).2 so).1 P hm hl g ⟨hg.1, gb g⟩ z
    ((mem_roots (Matrix.charpoly_monic _).ne_zero).2 (r g hg.2 z hz)), insert l S.B, fun P hm ho φ f z hz ι => ?_⟩
  have lp : l.Prime := Fact.out
  have := (eig h fk hm (fun p hp => ho p (Finset.mem_insert_of_mem hp)) f
    (ho l (Finset.mem_insert_self _ _) lp) ι (r φ f.1 z hz)).2
  rw [pow_one, this]

theorem m2 (hP : T.EndomorphismActionPieces) (hO : T.PieceOddDeterminant) (hD : T.WeightTwoCharIsCyclotomic) (hR : T.PiecesOrdinary) (hd : T.ORD) (h : S.SystemConsequences) {t : S.E} {b : ℤ} {c : G}
    (q : S.IsTraceZeroSquareRoot t b) (hc : IsComplexConjugation₄ c) {F : Fld} (hcF : ∀ c, IsComplexConjugation₄ c → c ∈ Gal F) (fk : FiniteDimensional ℚ F)
    (hf : ∀ g ∈ Gal F, S.a g t = t) {δ : M} (lam : M →+* ℚ_[l]) {β : ℤ_[l]} (hl : lam δ = β) (hβ : β ^ 2 = b)
    (so : S.Ord l) (sd : S.IsDistinguishedAt₂ l) (sp : SplC l F) {s s' : Rep 2 ℤ_[l]} (ps : S.IsEigenlatticeAction (Gal F) t β s)
    (ps' : S.IsEigenlatticeAction (Gal F) t (-β) s') : M2 F M (aP S t F δ) (dP S t F δ) S.B lam s := by
  obtain ⟨R, T, -⟩ := pieces_trace_and_induced hP h q hf hβ ps ps'
  obtain ⟨O, W⟩ := pf hP hd h q fk hf so hβ ps ps'
  have hs := hom_of R.hom
  have b0 : zq l β ≠ 0 := fun z => q.1 (by
    have : (zq l β) ^ 2 = b := by rw [← map_pow, hβ, map_intCast]
    rw [z] at this
    exact_mod_cast (by simpa using this.symm : (b : Ql l) = 0))
  have ine : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P ⊓ Gal F, (s g).val.det = ez l g := fun P hm hp g hg =>
    padicIntCast_algClosure_injective (((RingHom.map_det _ _).trans ((hD l F c (up s) fk hc (hcF c hc) R O W).1 P hm hp g hg)))
  refine ⟨hs, cont_of R.cont, fun P hm ho hp => ?_, fun c' hc' => ?_, ine, ?_⟩
  · have un : Unram F P s := fun g hg => by
      obtain ⟨j, ji, -, jh⟩ := ps
      have e := jh g hg.2
      rw [(h.frob l P hm ho hp).1 g ⟨hg.1, gb g⟩] at e
      refine Units.ext (inj_mul ji ?_).symm
      simpa using e
    refine ⟨un, fun φ f => ?_⟩
    rcases wt_spec h t fk P with ⟨-, -, hw⟩ | ⟨n, -⟩
    swap
    · exact absurd ⟨hm, ho⟩ n
    obtain ⟨p1, p2⟩ := piece h.toOk hw f hp ((algebraMap ℚ_[l] (Ql l)).comp lam) (β := zq l β)
      (by show algebraMap _ _ (lam δ) = _; rw [hl]; rfl) b0 R.hom (fun g hg => (T g hg).2)
    refine ⟨(algebraMap ℚ_[l] (Ql l)).injective ?_, (algebraMap ℚ_[l] (Ql l)).injective ?_⟩
    · exact (tr_map (zq l) _).symm.trans p1
    · exact ((RingHom.map_det _ _).trans p2)
  · have m := hcF c' hc'
    have t1 := (T c' m).2
    rw [up_tr, up_mul_tr, h.cc l c' hc', hO S t b c' h q hc' (hf c' m) l] at t1
    simp only [map_zero, mul_zero, add_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, b0] at t1
    refine det_neg _ (padicIntCast_algClosure_injective (by rw [map_zero, ← t1]; exact (tr_map (zq l) _).symm)) ?_
    have e := hs c' m c' m
    have s1 : s 1 = 1 := by
      have := hs 1 (one_mem _) 1 (one_mem _)
      rw [mul_one] at this
      exact (mul_eq_left.1 this.symm)
    rw [cx2 hc', s1] at e
    exact (congrArg Units.val e).symm
  · exact hR S l F t b β s s' h so sd q hβ fk sp hf ps ps' fun P hm hp g hg =>
      ine P hm hp g ⟨hg, sp P hm hp (Ine_le_Dec P hg)⟩

end BetaCaseModularity
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace BetaCaseModularity
variable {M : Fld} {l : ℕ} [Fact l.Prime] {S : Sys}

theorem gm {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := fun _ hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (h hx)

theorem spl {k k' : Fld} (h : k ≤ k') (s : SplC l k') : SplC l k := fun P hm hp => (s P hm hp).trans (gm h)

theorem cc_eq {c c' : G} (h : IsComplexConjugation₄ c) (h' : IsComplexConjugation₄ c') : ∃ x : G, c' = x⁻¹ * c * x := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨x, hx⟩ := ex_h φ φ'
  refine ⟨x, AlgEquiv.ext fun z => φ'.injective ?_⟩
  show φ' (c' z) = φ' (x⁻¹ (c (x z)))
  rw [hφ', hx, hx, ← hφ]
  simp

theorem charpoly_frobenius_eq_map_intCast (h : S.Ok) {P : Ideal Zb} (hm : P.IsMaximal) (ho : Off S.B P) (hl : (l : Zb) ∉ P) {φ : G}
    (f : IsFrob ⊥ P φ) : (up (S.ρ l) φ).val.charpoly = (S.Q P).map (Int.castRingHom _) := by
  show (((S.ρ l φ).val).map (zq l)).charpoly = _
  rw [Matrix.charpoly_map, (h.frob l P hm ho hl).2 φ f, Polynomial.map_map]
  congr 1

theorem mod_of_ordinary_potentiallyAbelian (hd : T.ORD) (hA : T.PotentiallyAbelianCase) (h : S.SystemConsequences) (so : S.Ord l) (ι : Ql l ≃+* ℂ) (pa : PAb ⊥ (up (S.ρ l))) :
    Mod 1 ι ⊥ (up (S.ρ l)) :=
  hA l 4 ι _ (hd S l h).1.1 ((hd S l h).2 so).1 (hd S l h).1.2 pa (.inr ⟨rfl, insert l S.B, fun P hm ho φ f =>
    ⟨S.Q P, charpoly_frobenius_eq_map_intCast h.toOk hm (fun p hp => ho p (Finset.mem_insert_of_mem hp))
      (ho l (Finset.mem_insert_self _ _) Fact.out) f⟩⟩)

theorem potentiallyAbelian_of_charpoly_eq_mul {F : Fld} {V : Rep 4 (Ql l)} {r₁ r₂ : Rep 2 (Ql l)}
    (cp : ∀ g ∈ Gal F, (V g).val.charpoly = (r₁ g).val.charpoly * (r₂ g).val.charpoly)
    (p₁ : PAb F r₁) (p₂ : PAb F r₂) : PAb ⊥ V := by
  obtain ⟨N₁, χ₁, l₁, f₁, c₁, e₁⟩ := p₁
  obtain ⟨N₂, χ₂, l₂, f₂, c₂, e₂⟩ := p₂
  have g₁ : Gal (N₁ ⊔ N₂) ≤ Gal N₁ := gm le_sup_left
  have g₂ : Gal (N₁ ⊔ N₂) ≤ Gal N₂ := gm le_sup_right
  have d₁ : ∀ i, IsHom (Gal (N₁ ⊔ N₂)) (χ₁ i) ∧ ContinuousOn (fun g => (χ₁ i g : Ql l)) (Gal (N₁ ⊔ N₂)) := fun i =>
    ⟨fun a ha b hb => (c₁ i).1 a (g₁ ha) b (g₁ hb), (c₁ i).2.mono g₁⟩
  have d₂ : ∀ i, IsHom (Gal (N₁ ⊔ N₂)) (χ₂ i) ∧ ContinuousOn (fun g => (χ₂ i g : Ql l)) (Gal (N₁ ⊔ N₂)) := fun i =>
    ⟨fun a ha b hb => (c₂ i).1 a (g₂ ha) b (g₂ hb), (c₂ i).2.mono g₂⟩
  refine ⟨N₁ ⊔ N₂, ![χ₁ 0, χ₁ 1, χ₂ 0, χ₂ 1], bot_le, IntermediateField.finiteDimensional_sup _ _, fun i => ?_,
    fun g hg => ?_⟩
  · fin_cases i
    exacts [d₁ 0, d₁ 1, d₂ 0, d₂ 1]
  · rw [cp g (gm l₁ (g₁ hg)), e₁ g (g₁ hg), e₂ g (g₂ hg), Fin.prod_univ_four, Fin.prod_univ_two, Fin.prod_univ_two]
    simp [mul_assoc]

theorem core (hP : T.EndomorphismActionPieces) (hO : T.PieceOddDeterminant) (hD : T.WeightTwoCharIsCyclotomic) (hR : T.PiecesOrdinary) (hG : T.GL2) (hs : T.OrdinaryDistinguishedPrimes) (hd : T.ORD) (hA : T.PotentiallyAbelianCase)
    (hS : T.ModularSumInduction) (h : S.SystemConsequences) {t : S.E} {b : ℤ} {c : G} (q : S.IsTraceZeroSquareRoot t b) (hc : IsComplexConjugation₄ c) {F : Fld} (tF : TR F)
    (hcF : ∀ c, IsComplexConjugation₄ c → c ∈ Gal F) (hf : ∀ g ∈ Gal F, S.a g t = t) (hn : ∀ g, g ∉ Gal F → S.a g t = -t)
    (hQ : F = ⊥ ∨ IsQuadraticExtensionFld ⊥ F) : S.IsModularSystem := by
  have fk := tF.1
  have := PerfectRingCohomology.Z.nf F
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ : Qb, δ ^ 2 = b := IsAlgClosed.exists_pow_nat_eq (b : Qb) (by norm_num)
  let M : Fld := IntermediateField.adjoin ℚ {δ₀}
  have fM : FiniteDimensional ℚ M := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ₀)
  let δ : M := ⟨δ₀, IntermediateField.mem_adjoin_simple_self ℚ δ₀⟩
  have hδ : δ ^ 2 = b := Subtype.ext (by simpa [δ] using hδ₀)
  have hδ' : (-δ) ^ 2 = (b : M) := by rwa [neg_sq]
  obtain ⟨N₁, f₁, g₁⟩ := hG F M (aP S t F δ) (dP S t F δ) S.B tF (cf hP h q fk hf fM hδ)
  obtain ⟨N₂, f₂, g₂⟩ := hG F M (aP S t F (-δ)) (dP S t F (-δ)) S.B tF (cf hP h q fk hf fM hδ')
  have fN : FiniteDimensional ℚ ↥(N₁ ⊔ N₂ ⊔ M ⊔ F) := by
    have : FiniteDimensional ℚ ↥(N₁ ⊔ N₂) := IntermediateField.finiteDimensional_sup _ _
    have : FiniteDimensional ℚ ↥(N₁ ⊔ N₂ ⊔ M) := IntermediateField.finiteDimensional_sup _ _
    exact IntermediateField.finiteDimensional_sup _ _
  obtain ⟨c₀, hc₀⟩ := hs S (N₁ ⊔ N₂ ⊔ M ⊔ F) S.B h fN
  obtain ⟨b₁, B₁⟩ := g₁ c₀
  obtain ⟨b₂, B₂⟩ := g₂ c₀
  obtain ⟨l, lp, lb, sN, sB, so, sd⟩ := hc₀ (max b₁ b₂)
  have : Fact l.Prime := ⟨lp⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have sF : SplC l F := spl le_sup_right sN
  have sM : SplC l M := spl (le_sup_left.trans' le_sup_right) sN
  have s1 : SplC l N₁ := spl (le_sup_left.trans (le_sup_left.trans le_sup_left)) sN
  have s2 : SplC l N₂ := spl (le_sup_right.trans (le_sup_left.trans le_sup_left)) sN
  obtain ⟨lam⟩ := TotallyRealModularity.ResidualImagePowerSums.ex_lam fM sM
  have e2 : (lam δ) ^ 2 = b := by rw [← map_pow, hδ, map_intCast]
  have n1 : ‖lam δ‖ ≤ 1 := by
    have : ‖lam δ‖ ^ 2 ≤ 1 := by rw [← norm_pow, e2]; first | exact Padic.norm_int_le_one b | simpa using PadicInt.norm_le_one (b : ℤ_[l])
    nlinarith [norm_nonneg (lam δ)]
  let β : ℤ_[l] := ⟨lam δ, n1⟩
  have hl : lam δ = β := rfl
  have e3 : (β : ℚ_[l]) ^ 2 = b := e2
  have hβ : β ^ 2 = b := Subtype.ext (by push_cast; exact e3)
  have hβ' : (-β) ^ 2 = b := by rwa [neg_sq]
  have hl' : lam (-δ) = ((-β : ℤ_[l]) : ℚ_[l]) := by simp [hl]
  obtain ⟨⟨s₁, p₁⟩, -⟩ := ((hP S h).2 l F t b q hf).2 β hβ
  obtain ⟨⟨s₂, p₂⟩, -⟩ := ((hP S h).2 l F t b q hf).2 (-β) hβ'
  have p₂' : S.IsEigenlatticeAction (Gal F) t (- -β) s₁ := by rwa [neg_neg]
  have r₁ := B₁ l lam s₁ ι (lt_of_le_of_lt (le_max_left _ _) lb) s1 sB (m2 hP hO hD hR hd h q hc hcF fk hf lam hl hβ so sd sF p₁ p₂)
  have r₂ := B₂ l lam s₂ ι (lt_of_le_of_lt (le_max_right _ _) lb) s2 sB (m2 hP hO hD hR hd h q hc hcF fk hf lam hl' hβ' so sd sF p₂ p₂')
  obtain ⟨R₁, T₁, I₁⟩ := pieces_trace_and_induced hP h q hf hβ p₁ p₂
  obtain ⟨R₂, -, I₂⟩ := pieces_trace_and_induced hP h q hf hβ' p₂ p₂'
  obtain ⟨O₁, W₁⟩ := pf hP hd h q fk hf so hβ p₁ p₂
  obtain ⟨O₂, W₂⟩ := pf hP hd h q fk hf so hβ' p₂ p₂'
  rcases hQ with rfl | qd
  · have m₁ : Mod 1 ι ⊥ (up s₁) := r₁.elim (fun pa => hA l 2 ι _ R₁ O₁ W₁ pa (.inl (by norm_num))) id
    have m₂ : Mod 1 ι ⊥ (up s₂) := r₂.elim (fun pa => hA l 2 ι _ R₂ O₂ W₂ pa (.inl (by norm_num))) id
    exact ⟨l, _, ι, (hS l 4 2 ι 1 ⊥ _ (up s₁)).2.1 2 (up s₂) m₁ m₂ fun g hg => (T₁ g hg).1⟩
  · have tb : TR ⊥ := TotallyRealModularity.SLTwoPerfect.tr_of inferInstance fun c _ => gb c
    have RV := (hd S l h).1.1
    rcases r₁ with a₁ | m₁
    swap
    · exact ⟨l, _, ι, (hS l 4 2 ι 1 ⊥ _ (up s₁)).2.2 F tb bot_le (.inl tF) RV R₁ (I₁ qd hn) m₁⟩
    rcases r₂ with a₂ | m₂
    swap
    · exact ⟨l, _, ι, (hS l 4 2 ι 1 ⊥ _ (up s₂)).2.2 F tb bot_le (.inl tF) RV R₂ (I₂ qd hn) m₂⟩
    exact ⟨l, _, ι, mod_of_ordinary_potentiallyAbelian hd hA h so ι (potentiallyAbelian_of_charpoly_eq_mul (fun g hg => (T₁ g hg).1) a₁ a₂)⟩

end BetaCaseModularity
open BetaCaseModularity

theorem beta (hP : T.EndomorphismActionPieces) (hO : T.PieceOddDeterminant) (hD : T.WeightTwoCharIsCyclotomic) (hR : T.PiecesOrdinary) (hG : T.GL2) (hs : T.OrdinaryDistinguishedPrimes) (hd : T.ORD) (hA : T.PotentiallyAbelianCase)
    (hJ : T.JordanHolderCharpoly) (hS : T.ModularSumInduction) : T.BetaCaseModular := by
  rintro S h ⟨t, b, c, q, hc, hct, hall⟩
  obtain ⟨⟨A0, A1, A2, A3⟩, -⟩ := hP S h
  have neg : ∀ g x, S.a g (-x) = - S.a g x := fun g x => by
    obtain ⟨f, hf⟩ := A0 g
    rw [hf, hf, map_neg]
  have cc : ∀ c', IsComplexConjugation₄ c' → S.a c' t = t := fun c' h' => by
    obtain ⟨x, rfl⟩ := cc_eq hc h'
    have key : S.a x⁻¹ (S.a x t) = t := by rw [← A2, inv_mul_cancel, A1]
    rw [A2, A2]
    rcases hall x with e | e
    · rw [e, hct]; rwa [e] at key
    · rw [e, neg, hct, ← e, key]
  by_cases all : ∀ g, S.a g t = t
  · exact core hP hO hD hR hG hs hd hA hS h q hc (TotallyRealModularity.SLTwoPerfect.tr_of inferInstance fun c _ => gb c) (fun c _ => gb c)
      (fun g _ => all g) (fun g hg => (hg (gb g)).elim) (.inl rfl)
  · obtain ⟨g₀, h₀⟩ := not_forall.1 all
    obtain ⟨F, fF, hF⟩ := A3 t
    have hn : ∀ g, g ∉ Gal F → S.a g t = -t := fun g hg => (hall g).resolve_left (mt (hF g).2 hg)
    have hcF : ∀ c, IsComplexConjugation₄ c → c ∈ Gal F := fun c' h' => (hF c').2 (cc c' h')
    refine core hP hO hD hR hG hs hd hA hS h q hc (TotallyRealModularity.SLTwoPerfect.tr_of fF hcF) hcF (fun g hg => (hF g).1 hg) hn
      (.inr ⟨bot_le, fF, fun g _ k _ hg hk => (hF _).2 ?_, g₀, gb g₀, mt (hF g₀).1 h₀⟩)
    rw [A2, hn k hk, neg, hn g hg, neg_neg]

theorem i4 (hK : T.SystemConsequencesHold) (hU : T.TraceFreePartSquare) (hL : T.CliffordStep) (hB : T.BetaCaseModular) (hΓ : T.GammaCaseModular) (hs : T.OrdinaryDistinguishedPrimes) (hd : T.ORD) (hA : T.PotentiallyAbelianCase) :
    T.I4 := by
  intro S c u h0 hu
  have h := hK S h0
  obtain ⟨u₀, b, q, hq⟩ := hU S c u h hu
  obtain ⟨c₀, hc₀⟩ := hs S ⊥ ∅ h inferInstance
  obtain ⟨l, lp, -, -, -, so, -⟩ := hc₀ 0
  have : Fact l.Prime := ⟨lp⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  by_cases pa : PAb ⊥ (up (S.ρ l))
  · exact ⟨l, _, ι, mod_of_ordinary_potentiallyAbelian hd hA h so ι pa⟩
  · rcases hL S l c u₀ b h so hu.1 q hq pa with e | e
    · exact hB S h e
    · exact hΓ S h e

end AbelianSurfaceModularity
end
end
