import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.Completion
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.HarrisTrickStatement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.FullSupport
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.PrimitiveElements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
section

open Matrix Polynomial IsLocalRing Cardinal
set_option linter.unusedSectionVars false

namespace AutomorphyLifting.X.TameUnipotentConjugacy
variable {a q l : ℕ}

section uni
variable {A L : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [Field L] [IsAlgClosed L] [Algebra A L]

theorem root_pow (Φ σ : Matrix (Fin a) (Fin a) A) (hΦ : IsUnit Φ) (rel : Φ * σ = σ ^ q * Φ) {y : L}
    (hy : (σ.map (algebraMap A L)).charpoly.IsRoot y) :
    (σ.map (algebraMap A L)).charpoly.IsRoot (y ^ q) := by
  set s := σ.map (algebraMap A L) with hs
  obtain ⟨u, rfl⟩ := hΦ
  let u' : (Matrix (Fin a) (Fin a) L)ˣ := Units.map (algebraMap A L).mapMatrix.toMonoidHom u
  have h1 : u'.val * s = s ^ q * u'.val := by
    have := congrArg (algebraMap A L).mapMatrix rel
    simpa [u', hs, map_mul, map_pow] using this
  have h2 : u'.val * s * (u'⁻¹).val = s ^ q := by rw [h1]; simp
  have h3 : y ^ q ∈ spectrum L (s ^ q) :=
    spectrum.pow_image_subset s q ⟨y, mem_spectrum_of_isRoot_charpoly hy, rfl⟩
  rw [mem_spectrum_iff_isRoot_charpoly, ← h2, Matrix.coe_units_inv, charpoly_units_conj] at h3
  exact h3

theorem root_one (hl : l.Prime) (hlA : (l : A) = 0) (hq : 2 ≤ q) (inj : Function.Injective (algebraMap A L))
    (Φ σ : Matrix (Fin a) (Fin a) A) (hΦ : IsUnit Φ) (hσ : ∀ i j, (σ - 1) i j ∈ maximalIdeal A)
    (rel : Φ * σ = σ ^ q * Φ) {x : L} (hx : (σ.map (algebraMap A L)).charpoly.IsRoot x) : x = 1 := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  have hcm : (σ.map (algebraMap A L)).charpoly = σ.charpoly.map (algebraMap A L) := charpoly_map _ _
  have hxI : IsIntegral A x := ⟨σ.charpoly, σ.charpoly_monic, by
    rw [hcm, IsRoot, eval_map] at hx; exact hx⟩
  let C := integralClosure A L
  let xc : C := ⟨x, hxI⟩
  have hker : RingHom.ker (algebraMap A C) ≤ maximalIdeal A := fun r hr => by
    have : algebraMap A L r = 0 := congrArg Subtype.val (RingHom.mem_ker.1 hr)
    rw [inj (this.trans (map_zero _).symm)]
    exact zero_mem _
  obtain ⟨𝔐, h𝔐, hc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := C) (maximalIdeal A) hker
  let _ := Ideal.Quotient.field 𝔐
  let π : C →+* C ⧸ 𝔐 := Ideal.Quotient.mk 𝔐
  let f : A →+* C ⧸ 𝔐 := π.comp (algebraMap A C)
  have hm : ∀ r ∈ maximalIdeal A, f r = 0 := fun r hr => Ideal.Quotient.eq_zero_iff_mem.2 (by
    rw [← hc] at hr; exact hr)
  have h1 : σ.map f = 1 := by
    ext i j
    have := hm _ (hσ i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have h2 : σ.charpoly.map f = (X - 1) ^ a := by
    rw [← charpoly_map, h1, charpoly_one, Fintype.card_fin]
  have h3 : aeval xc σ.charpoly = 0 := Subtype.ext (by
    have : (aeval xc σ.charpoly : C).val = aeval x σ.charpoly := by
      exact (Polynomial.aeval_algebraMap_apply L xc σ.charpoly).symm
    rw [this, ZeroMemClass.coe_zero, aeval_def]
    rw [hcm, IsRoot, eval_map] at hx; exact hx)
  have h4 : (π xc - 1) ^ a = 0 := by
    have e : eval (π xc) (σ.charpoly.map f) = π (aeval xc σ.charpoly) := by
      rw [eval_map, aeval_def, Polynomial.hom_eval₂]
    rw [h3, map_zero, h2] at e
    simpa using e
  have h5 : π xc = 1 := sub_eq_zero.1 (eq_zero_of_pow_eq_zero h4)
  have hx0 : x ≠ 0 := fun e => by
    have : xc = 0 := Subtype.ext e
    rw [this, map_zero] at h5
    exact zero_ne_one h5
  have hit : ∀ i, (σ.map (algebraMap A L)).charpoly.IsRoot (x ^ q ^ i) := fun i => by
    induction i with
    | zero => simpa using hx
    | succ i h =>
      rw [pow_succ, pow_mul]
      exact root_pow Φ σ hΦ rel h
  have hne : (σ.map (algebraMap A L)).charpoly ≠ 0 := (charpoly_monic _).ne_zero
  let r : ℕ → (σ.map (algebraMap A L)).charpoly.roots.toFinset := fun i =>
    ⟨x ^ q ^ i, Multiset.mem_toFinset.2 ((mem_roots hne).2 (hit i))⟩
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite r
  have e' : x ^ q ^ i = x ^ q ^ j := congrArg Subtype.val e
  have key : ∀ i j : ℕ, i < j → x ^ q ^ i = x ^ q ^ j → ∃ e : ℕ, e ≠ 0 ∧ x ^ e = 1 := fun i j h h' => by
    have hlt : q ^ i < q ^ j := Nat.pow_lt_pow_right (by omega) h
    refine ⟨q ^ j - q ^ i, by omega, ?_⟩
    have : x ^ q ^ i * x ^ (q ^ j - q ^ i) = x ^ q ^ i * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, h']
    exact mul_left_cancel₀ (pow_ne_zero _ hx0) this
  obtain ⟨e, he, hxe⟩ : ∃ e : ℕ, e ≠ 0 ∧ x ^ e = 1 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h e'
    · exact key j i h e'.symm
  obtain ⟨t, e₁, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd he l hl.ne_one
  have hlL : (l : L) = 0 := by
    have := congrArg (algebraMap A L) hlA
    simpa using this
  have : CharP L l := (CharP.charP_iff_prime_eq_zero hl).2 hlL
  have h6 : x ^ e₁ = 1 := by
    have : (x ^ e₁ - 1) ^ l ^ t = 0 := by
      rw [sub_pow_char_pow, ← pow_mul, mul_comm, hxe, one_pow, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero this)
  by_contra hx1
  have h7 : ∑ i ∈ Finset.range e₁, x ^ i = 0 := by
    have := mul_geom_sum x e₁
    rw [h6, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hx1)
  have h8 : ∑ i ∈ Finset.range e₁, xc ^ i = 0 := Subtype.ext (by simpa [xc] using h7)
  have h9 : (e₁ : C ⧸ 𝔐) = 0 := by
    have := congrArg π h8
    simpa [map_sum, map_pow, h5] using this
  have h10 : (l : C ⧸ 𝔐) = 0 := by
    have := congrArg f hlA
    simpa using this
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 hd)
  have := congrArg (Int.cast : ℤ → C ⧸ 𝔐) huv
  push_cast at this
  rw [h9, h10] at this
  simp at this

theorem nil_L (hl : l.Prime) (hlA : (l : A) = 0) (hq : 2 ≤ q) (inj : Function.Injective (algebraMap A L))
    (Φ σ : Matrix (Fin a) (Fin a) A) (hΦ : IsUnit Φ) (hσ : ∀ i j, (σ - 1) i j ∈ maximalIdeal A)
    (rel : Φ * σ = σ ^ q * Φ) : (σ - 1) ^ a = 0 := by
  set s := σ.map (algebraMap A L) with hs
  have hne : s.charpoly ≠ 0 := (charpoly_monic _).ne_zero
  classical
  have hr : s.charpoly.roots = Multiset.replicate a 1 := Multiset.eq_replicate.2
    ⟨by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, charpoly_natDegree_eq_dim, Fintype.card_fin],
      fun b hb => root_one hl hlA hq inj Φ σ hΦ hσ rel ((mem_roots hne).1 hb)⟩
  have h1 : s.charpoly = (X - C 1) ^ a := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic _), hr]
    simp
  have h2 := aeval_self_charpoly s
  rw [h1] at h2
  have h3 : (s - 1) ^ a = 0 := by simpa using h2
  refine Matrix.map_injective (f := algebraMap A L) inj ?_
  change ((σ - 1) ^ a).map _ = (0 : Matrix (Fin a) (Fin a) A).map _
  rw [← RingHom.mapMatrix_apply, map_pow, map_sub, map_one, RingHom.mapMatrix_apply, ← hs, h3]
  ext i j
  simp
end uni

theorem nil_of_rel {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] (hl : l.Prime) (hlA : (l : A) = 0)
    (hq : 2 ≤ q) (Φ σ : Matrix (Fin a) (Fin a) A) (hΦ : IsUnit Φ) (hσ : ∀ i j, (σ - 1) i j ∈ maximalIdeal A)
    (rel : Φ * σ = σ ^ q * Φ) : (σ - 1) ^ a = 0 := by
  refine nil_L (L := AlgebraicClosure (FractionRing A)) hl hlA hq ?_ Φ σ hΦ hσ rel
  rw [IsScalarTower.algebraMap_eq A (FractionRing A) (AlgebraicClosure (FractionRing A))]
  exact (algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))).injective.comp
    (IsFractionRing.injective A (FractionRing A))
end AutomorphyLifting.X.TameUnipotentConjugacy
end
section

open Matrix Polynomial IsLocalRing Cardinal

namespace AutomorphyLifting.X.TameUnipotentConjugacy
variable {a q : ℕ}

theorem conj_pow {K : Type} [Field K] (N : Matrix (Fin a) (Fin a) K) (hN : N ^ a = 0) (hq : (q : K) ≠ 0) :
    ∃ W : Matrix (Fin a) (Fin a) K, IsUnit W ∧ W * (1 + N) = (1 + N) ^ q * W := by
  obtain ⟨μ, hC⟩ := TameTaylorWilesSystems.TameRingJordanTypes.jordan N hN
  let p : K[X] := ∑ i ∈ Finset.range q, (1 + X) ^ i
  have hp : X * p = (1 + X) ^ q - 1 := by
    have := mul_geom_sum (1 + X : K[X]) q
    simpa using this
  have h0 : ¬ X ∣ p := fun h => hq (by
    have := X_dvd_iff.1 h
    simpa [p, coeff_zero_eq_eval_zero, eval_finsetSum] using this)
  have hco : IsCoprime p (X ^ a) := (irreducible_X.coprime_iff_not_dvd.2 h0).symm.pow_right
  obtain ⟨b, c, hbc⟩ := hco
  set u : Matrix (Fin a) (Fin a) K := aeval N p with hu
  have hub : aeval N b * u = 1 := by
    have := congrArg (aeval N) hbc
    simpa [hN, hu] using this
  have huU : IsUnit u.det := Matrix.isUnit_det_of_left_inverse hub
  have hNu : N * u = u * N := by
    calc N * u = aeval N (X * p) := by simp [hu]
      _ = aeval N (p * X) := by rw [mul_comm]
      _ = u * N := by simp [hu]
  set N' := (1 + N) ^ q - 1 with hN'd
  have hN' : N' = N * u := by
    have := congrArg (aeval N) hp
    simpa [hu, hN'd] using this.symm
  have hr : ∀ m, (N' ^ m).rank = μ.r m := fun m => by
    rw [hN', (show Commute N u from hNu).mul_pow, rank_mul_eq_left_of_isUnit_det _ _ (by
      rw [det_pow]; exact huU.pow m)]
    exact hC.rank m
  obtain ⟨g', hg', e'⟩ := TameTaylorWilesSystems.TameRingJordanTypes.conj_jordan_of_rank_pow_eq μ N' hr
  obtain ⟨g, hg, e⟩ := hC
  obtain ⟨v, rfl⟩ := hg
  obtain ⟨v', rfl⟩ := hg'
  have hJ : ((v⁻¹ : (Matrix (Fin a) (Fin a) K)ˣ) : Matrix (Fin a) (Fin a) K) * N =
      μ.J K 1 * ((v⁻¹ : (Matrix (Fin a) (Fin a) K)ˣ) : Matrix (Fin a) (Fin a) K) := by
    rw [Units.eq_mul_inv_iff_mul_eq, mul_assoc, e, Units.inv_mul_cancel_left]
  have hU : (1 + N) ^ q = 1 + N' := by simp [hN'd]
  refine ⟨v'.val * (v⁻¹ : (Matrix (Fin a) (Fin a) K)ˣ).val, (v' * v⁻¹).isUnit, ?_⟩
  rw [hU]
  generalize ((v⁻¹ : (Matrix (Fin a) (Fin a) K)ˣ) : Matrix (Fin a) (Fin a) K) = vi at hJ
  calc v'.val * vi * (1 + N) = v'.val * vi + v'.val * (vi * N) := by noncomm_ring
    _ = v'.val * vi + (v'.val * μ.J K 1) * vi := by rw [hJ, mul_assoc]
    _ = v'.val * vi + (N' * v'.val) * vi := by rw [e']
    _ = (1 + N') * (v'.val * vi) := by noncomm_ring

theorem trdeg_adjoin_entries_le_sq (k K : Type) [Field k] [Field K] [Algebra k K] (B N Φ : Matrix (Fin a) (Fin a) K) (c : k)
    (hΦ : Φ = B + scalar (Fin a) (algebraMap k K c))
    (rel : Φ * (1 + N) = (1 + N) ^ q * Φ) (hN : N ^ a = 0) (hq : (q : K) ≠ 0) :
    Algebra.trdeg k (Algebra.adjoin k (Set.range (fun p : Fin a × Fin a => B p.1 p.2) ∪
      Set.range (fun p : Fin a × Fin a => N p.1 p.2))) ≤ a ^ 2 := by
  rw [TameTaylorWilesSystems.TameRingJordanTypes.trdeg_adj]
  set K₀ := IntermediateField.adjoin k (Set.range (fun p : Fin a × Fin a => N p.1 p.2)) with hK₀
  let ι : K₀ →+* K := algebraMap K₀ K
  have hι : Function.Injective ι := ι.injective
  let N₀ : Matrix (Fin a) (Fin a) K₀ :=
    of fun i j => ⟨N i j, IntermediateField.subset_adjoin _ _ ⟨(i, j), rfl⟩⟩
  have hN₀ : N₀.map ι = N := by ext i j; rfl
  have hinj : Function.Injective (fun M : Matrix (Fin a) (Fin a) K₀ => M.map ι) := Matrix.map_injective hι
  have hNa : N₀ ^ a = 0 := hinj (by
    change (N₀ ^ a).map ι = (0 : Matrix (Fin a) (Fin a) K₀).map ι
    rw [Matrix.map_pow, hN₀, hN]; ext; simp)
  have hq₀ : (q : K₀) ≠ 0 := fun e => hq (by simpa [ι] using congrArg ι e)
  obtain ⟨W₀, hW₀, e₀⟩ := conj_pow N₀ hNa hq₀
  have hW : IsUnit (W₀.map ι) := hW₀.map ι.mapMatrix
  have e : W₀.map ι * (1 + N) = (1 + N) ^ q * W₀.map ι := by
    have := congrArg ι.mapMatrix e₀
    rw [map_mul, map_mul, map_pow, map_add, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      hN₀] at this
    exact this
  obtain ⟨w, hw⟩ := hW
  have hinv : ((w⁻¹ : (Matrix (Fin a) (Fin a) K)ˣ) : Matrix (Fin a) (Fin a) K) * (1 + N) ^ q =
      (1 + N) * ((w⁻¹ : (Matrix (Fin a) (Fin a) K)ˣ) : Matrix (Fin a) (Fin a) K) := by
    rw [Units.eq_mul_inv_iff_mul_eq, mul_assoc, hw, ← e, ← hw, Units.inv_mul_cancel_left]
  set wi := ((w⁻¹ : (Matrix (Fin a) (Fin a) K)ˣ) : Matrix (Fin a) (Fin a) K) with hwi
  have hBU : (wi * Φ) * (1 + N) = (1 + N) * (wi * Φ) := by
    rw [mul_assoc, rel, ← mul_assoc, hinv, mul_assoc]
  have hcomm : (wi * Φ) * N = N * (wi * Φ) := by
    rw [mul_add, add_mul, mul_one, one_mul] at hBU
    exact add_left_cancel hBU
  have ht := TameTaylorWilesSystems.TameRingJordanTypes.trUp a k K (wi * Φ) N hcomm hN
  set K₁ := IntermediateField.adjoin k (Set.range (fun p : Fin a × Fin a => (wi * Φ) p.1 p.2) ∪
    Set.range (fun p : Fin a × Fin a => N p.1 p.2)) with hK₁
  have hB1 : ∀ i j, (wi * Φ) i j ∈ K₁ := fun i j =>
    IntermediateField.subset_adjoin _ _ (Or.inl ⟨(i, j), rfl⟩)
  have h01 : K₀ ≤ K₁ := IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun p =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨p, rfl⟩))
  have hW1 : ∀ i j, w.val i j ∈ K₁ := fun i j => by
    rw [hw]
    exact h01 (W₀ i j).2
  have hΦw : Φ = w.val * (wi * Φ) := by rw [hwi, Units.mul_inv_cancel_left]
  have hΦ1 : ∀ i j, Φ i j ∈ K₁ := fun i j => by
    rw [hΦw, Matrix.mul_apply]
    exact sum_mem fun m _ => mul_mem (hW1 _ _) (hB1 _ _)
  have hBB : ∀ i j, B i j ∈ K₁ := fun i j => by
    have : B i j = Φ i j - scalar (Fin a) (algebraMap k K c) i j := by
      rw [hΦ, Matrix.add_apply, add_sub_cancel_right]
    rw [this]
    refine sub_mem (hΦ1 _ _) ?_
    by_cases h : i = j
    · simp [h, scalar_apply]
    · simp [h, scalar_apply]
  have hle : IntermediateField.adjoin k (Set.range (fun p : Fin a × Fin a => B p.1 p.2) ∪
      Set.range (fun p : Fin a × Fin a => N p.1 p.2)) ≤ K₁ :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (Set.range_subset_iff.2 fun p => hBB _ _)
      (Set.range_subset_iff.2 fun p => IntermediateField.subset_adjoin _ _ (Or.inr ⟨p, rfl⟩)))
  refine (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle)).trans ?_
  rw [← TameTaylorWilesSystems.TameRingJordanTypes.trdeg_adj]
  exact ht
end AutomorphyLifting.X.TameUnipotentConjugacy
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems.TameRingJordanTypes
set_option linter.style.haveILetI false

namespace AutomorphyLifting.X.TameUnipotentConjugacy
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}

theorem rel_pt {K : Type} [CommRing K] (j : TameRelationRing q z a →+* K) :
    (aΦ q z a).map j * (1 + (aσ q z a - 1).map j) = (1 + (aσ q z a - 1).map j) ^ q * (aΦ q z a).map j := by
  have hrel := congrArg j.mapMatrix (A_rel (q := q) (z := z) (a := a))
  rw [map_mul, map_mul, map_pow, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at hrel
  have hσm : (aσ q z a).map j = 1 + (aσ q z a - 1).map j := by
    rw [← RingHom.mapMatrix_apply (f := j) (aσ q z a - 1), map_sub, map_one, RingHom.mapMatrix_apply]
    abel
  rwa [hσm] at hrel

theorem phi_dec {K : Type} [CommRing K] (j : TameRelationRing q z a →+* K) :
    (aΦ q z a).map j = (aΦ q z a - scalar (Fin a) (algebraMap (OE E) (TameRelationRing q z a) z)).map j +
      scalar (Fin a) (j (algebraMap (OE E) (TameRelationRing q z a) z)) := by
  ext i k
  by_cases h : i = k <;> simp [Matrix.sub_apply, scalar_apply, diagonal_apply, h]

theorem ringKrullDim_unipotent_quotient_le_sq {η : Ideal (TameRelationRing q z a)} [η.IsPrime]
    (hlm : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap (OE E) (TameRelationRing q z a) o ∈ η)
    (hN : ∀ i j, ((aσ q z a - 1) ^ a) i j ∈ η) (hq : ¬ l ∣ q) :
    ringKrullDim (TameRelationRing q z a ⧸ η) ≤ (a ^ 2 : ℕ) := by
  classical
  letI := (kB hlm).toAlgebra
  haveI := fin_type hlm
  let K := FractionRing (TameRelationRing q z a ⧸ η)
  letI : Algebra (kO E) K := ((algebraMap (TameRelationRing q z a ⧸ η) K).comp (kB hlm)).toAlgebra
  let j' : TameRelationRing q z a →+* K := (algebraMap (TameRelationRing q z a ⧸ η) K).comp (Ideal.Quotient.mk η)
  have hj : ∀ p ∈ η, j' p = 0 := fun p hp => by
    simp [j', Ideal.Quotient.eq_zero_iff_mem.2 hp]
  have hl : (l : K) = 0 := by
    have := hj _ (hlm l (by simpa using norm_natCast_coefficientRing_lt_one (E := E)))
    rwa [map_natCast, map_natCast] at this
  have hNa : ((aσ q z a - 1).map j') ^ a = 0 := by
    ext i k
    rw [← Matrix.map_pow]
    exact hj _ (hN i k)
  have : CharP K l := (CharP.charP_iff_prime_eq_zero Fact.out).2 hl
  have hqK : (q : K) ≠ 0 := fun e => hq ((CharP.cast_eq_zero_iff K l q).1 e)
  have hrel := rel_pt (q := q) (z := z) (a := a) j'
  have hΦ : (aΦ q z a).map j' = (aΦ q z a - scalar (Fin a) (algebraMap (OE E) (TameRelationRing q z a) z)).map j' +
      scalar (Fin a) (algebraMap (kO E) K (Ideal.Quotient.mk _ z)) := phi_dec j'
  have ht := trdeg_adjoin_entries_le_sq (kO E) K _ _ _ _ hΦ hrel hNa hqK
  let jB : (TameRelationRing q z a ⧸ η) →ₐ[kO E] K := { algebraMap (TameRelationRing q z a ⧸ η) K with commutes' := fun _ => rfl }
  set Bm : Matrix (Fin a) (Fin a) K := (aΦ q z a - scalar (Fin a) (algebraMap (OE E) (TameRelationRing q z a) z)).map j'
    with hBm
  set Nm : Matrix (Fin a) (Fin a) K := (aσ q z a - 1).map j' with hNm
  set Ad := Algebra.adjoin (kO E) (Set.range (fun p : Fin a × Fin a => Bm p.1 p.2) ∪
    Set.range (fun p : Fin a × Fin a => Nm p.1 p.2))
  have hmem : ∀ b, jB b ∈ Ad := fun b => by
    have h1 := gen hlm b
    have h2 : (Algebra.adjoin (kO E) (Set.range fun v => Ideal.Quotient.mk η (xv v))).map jB ≤ Ad := by
      rw [AlgHom.map_adjoin]
      refine Algebra.adjoin_mono ?_
      rintro _ ⟨_, ⟨⟨b, i, k⟩, rfl⟩, rfl⟩
      cases b
      · refine Or.inl ⟨(i, k), ?_⟩
        show (aΦ q z a - scalar (Fin a) (algebraMap (OE E) (TameRelationRing q z a) z)).map j' i k =
          jB (Ideal.Quotient.mk η (xv (false, i, k)))
        rw [matrixVariable_false]; rfl
      · refine Or.inr ⟨(i, k), ?_⟩
        show (aσ q z a - 1).map j' i k = jB (Ideal.Quotient.mk η (xv (true, i, k)))
        rw [matrixVariable_true]; rfl
    exact h2 ⟨b, h1, rfl⟩
  let f : (TameRelationRing q z a ⧸ η) →ₐ[kO E] Ad := jB.codRestrict _ hmem
  have hf : Function.Injective f := fun x y e =>
    IsFractionRing.injective (TameRelationRing q z a ⧸ η) K (congrArg Subtype.val e)
  have h3 := (trdeg_le_of_injective f hf).trans ht
  rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType (kO E)]
  exact_mod_cast (Cardinal.toENat_le_natCast.2 (by exact_mod_cast h3))

variable {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R}

set_option synthInstance.maxHeartbeats 200000 in
theorem kd_le_sq_of_unipotent (hU : TameTaylorWilesSystems.IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (hq : ¬ l ∣ q)
    (𝔮 : Ideal R.R) [𝔮.IsPrime] (hlm : PolarisedDeformation.lam R ≤ 𝔮)
    (hN : ∀ i j, ((σ - 1) ^ a) i j ∈ 𝔮) : PolarisedDeformation.quotientKrullDim R 𝔮 ≤ (a ^ 2 : ℕ) := by
  have := noethO fd
  set η := 𝔮.comap (phi hU) with hη
  have hlη : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap (OE E) (TameRelationRing q z a) o ∈ η := fun o ho => by
    rw [hη, Ideal.mem_comap, AlgHom.commutes]; exact hlm (PolarisedDeformation.ca1.mem_lam' ho)
  have hNη : ∀ i j, ((aσ q z a - 1) ^ a) i j ∈ η := fun i j => by
    rw [hη, Ideal.mem_comap, aσ_phi]; exact hN i j
  have hB := ringKrullDim_unipotent_quotient_le_sq hlη hNη hq
  let B := TameRelationRing q z a ⧸ η
  let S := R.R ⧸ 𝔮
  have : IsLocalRing S := .of_surjective' _ Ideal.Quotient.mk_surjective
  letI : Algebra B S := (Ideal.quotientMap 𝔮 (phi hU : TameRelationRing q z a →+* R.R) le_rfl).toAlgebra
  set P := maximalIdeal S
  set p := P.comap (algebraMap B S)
  haveI : P.LiesOver p := ⟨rfl⟩
  have hP : P = (p.map (algebraMap B S)) := by
    refine le_antisymm ?_ Ideal.map_comap_le
    have e : P = (maximalIdeal R.R).map (Ideal.Quotient.mk 𝔮) :=
      (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
    rw [e, m_eq hU fd, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_comap]
    have h1 : Ideal.Quotient.mk 𝔮 (phi hU x) = algebraMap B S (Ideal.Quotient.mk η x) := rfl
    rw [h1]
    refine Ideal.mem_map_of_mem _ ?_
    rw [Ideal.mem_comap, ← h1]
    rw [e]
    exact Ideal.mem_map_of_mem _ (toLiftingRing_mem_maximalIdeal hU hx)
  have h2 := Ideal.height_le_height_add_of_liesOver p P
  rw [← hP, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h2
  rw [PolarisedDeformation.quotientKrullDim, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact (WithBot.coe_le_coe.2 h2).trans ((Ideal.height_le_ringKrullDim_of_isPrime).trans hB)
end AutomorphyLifting.X.TameUnipotentConjugacy
end
section

open scoped Matrix Classical NumberField Pointwise TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
section
open Module
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
def PatchingLocalProducts : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (κ : Type) [Finite κ] (S : κ → Ideal Zb → Rep a (Ol l) → Prop) (d : ℕ)
  (M₀ : κ → HeckeModule E (Gal L) a (Fin d → OE E)) (Rv : T → CompleteNoetherianLocalAlgebra E) (ρv : ∀ P, Rep a (Rv P).R)
  (J : κ → ∀ P, Ideal (Rv P).R), Res F L T E ρb → IsAdequateWithEigenvalues L E ρb → Sys F L T ρb S M₀ →
  AreUniversalLocalLifts L ρb Rv ρv → (∀ k (P : T), Cuts (loc L P.1) ρb (Rv P) (ρv P) (S k P.1) (J k P)) →
  ∃ (g h : ℕ) (R : CompleteNoetherianLocalAlgebra E) (f : ∀ P, (Rv P).R →ₐ[OE E] R.R) (x : Fin g → R.R)
    (φ : PS E h →ₐ[OE E] R.R) (ψ : κ → R.R →+* Matrix (Fin d) (Fin d) (PS E h)),
    IsCop Rv g R f x ∧ g + (a ^ 2 * T.card + finrank ℚ F * (a * (a - 1) / 2)) ≤ h ∧
    (∀ k, Mod R h d φ (ψ k) ∧ loI f (J k) ≤ RingHom.ker (ψ k)) ∧
    (∀ k (j : ∀ P, (Rv P).R), (∀ σ ∈ Lifts (Gal L) ρb, (∀ P ∈ T, S k P σ) →
      ∀ (γ : T → GL (Fin a) (Ol l)) (y : ∀ P, Pt (Rv P)),
        (∀ P : T, IsPt (loc L P.1) (ρv P) (y P : (Rv P).R →+* Ql l) (cj (γ P) σ)) → ∏ P, y P (j P) = 0) →
      ∏ P, f P (j P) ∈ RingHom.ker (ψ k)) ∧
    (∀ k k' r i j, ψ k r i j - ψ k' r i j ∈ maximalIdealExtension E (PS E h)) ∧
    (∀ σ, GPt F L T ρb (Fin.elim0 : Fin 0 → Ideal Zb) σ → ∃ y : Pt R,
      (∀ P : T, IsPt (loc L P.1) (ρv P) (y.comp (f P) : (Rv P).R →+* Ql l) σ) ∧
      ∀ k, y ∈ V R (RingHom.ker (ψ k)) ↔ ∃ z, AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen ((M₀ k).r z))) ∧
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), PolarisedTaylorWilesLift F L T ρb (TaylorWilesData₂.nil E) A r →
      ∃ (z : R.R →ₐ[OE E] A.R) (γ : T → GL (Fin a) A.R), (∀ P, One A (γ P)) ∧
        Cls L ρv r γ (fun P => z.comp (f P)) ∧ (∀ i, z (φ (MvPowerSeries.X i)) = 0) ∧
        ∀ g ∈ Gal L, ∀ i, (r g).val.charpoly.coeff i ∈ z.range
def Uni {l : ℕ} [Fact l.Prime] {E : Cf l} (A : CompleteNoetherianLocalAlgebra E) (I₁ Ix : Ideal A.R) (d : ℕ) (Ex : Pt A → Prop) (D : Ideal A.R) (g : A.R) : Prop :=
  D.IsPrime ∧ I₁ ≤ D ∧ IsGeometricallyIrreducibleSet A (V A D) ∧ (d + 1 : ℕ) ≤ quotientKrullDim A D ∧
  (∀ y ∈ V A I₁, (y g ≠ 0 → Ex y) ∧ (Ex y → y ∈ V A D ∧ ∀ 𝔭 : Ideal A.R, 𝔭.IsPrime → I₁ ≤ 𝔭 → y ∈ V A 𝔭 → D ≤ 𝔭)) ∧
  ∀ 𝔮 : Ideal A.R, 𝔮.IsPrime → D ⊔ lam A ≤ 𝔮 → (d : ℕ) ≤ quotientKrullDim A 𝔮 → Ix ≤ 𝔮 ∧ g ∉ 𝔮
def TameInertiaUnipotent : Prop := ∀ (l a s q : ℕ) [Fact l.Prime] (E : Cf l) (z : OE E) (n : Fin s → ℕ) (R : CompleteNoetherianLocalAlgebra E)
  (Φ σ : Matrix (Fin a) (Fin a) R.R), TameTaylorWilesSystems.TameRingHypotheses q z n R Φ σ → ∀ c, TameTaylorWilesSystems.IsRegularTameRootsOfUnity q c →
  ∀ y₀ ∈ V R (TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) R σ), TameTaylorWilesSystems.Exact n (σ.map y₀) → ∃ D g,
    Uni R (TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) R σ) (van R (V R (TameTaylorWilesSystems.TypeIdealOfEigenvalues n c R σ))) (a ^ 2) (fun y => TameTaylorWilesSystems.Exact n (σ.map y)) D g
def PatchedSupportRaising : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ι : Type) [Fintype ι] (Rv : ι → CompleteNoetherianLocalAlgebra E)
  (g : ℕ) R f x (h d : ℕ) φ ψ₁ ψx (U : ι → Prop) (I₁ Jx D : ∀ v, Ideal (Rv v).R) (j : ∀ v, (Rv v).R)
  (Ex : ∀ v, Pt (Rv v) → Prop) (e : ι → ℕ), FiniteDimensional ℚ_[l] E → IsCop Rv g R f x → Mod R h d φ ψ₁ →
  Mod R h d φ ψx → (∀ r a b, ψ₁ r a b - ψx r a b ∈ maximalIdealExtension E _) → g + ∑ v, e v ≤ h → loI f Jx ≤ RingHom.ker ψx →
  (∀ v, quotientKrullDim (Rv v) (Jx v ⊔ lam _) ≤ e v) → (∀ v, ¬ U v → j v = 1) →
  (∀ v, U v → IsGeometricallyIrreducibleSet _ (V _ (Jx v)) ∧ Uni (Rv v) (I₁ v) (van _ (V _ (Jx v))) (e v) (Ex v) (D v) (j v)) →
  ∏ v, f v (j v) ∉ RingHom.ker ψ₁
end
section
open _root_.TameTaylorWilesSystems hiding Aut
variable {l : ℕ} [Fact l.Prime] {a : ℕ}
def Ext {Γ : Type} [Group Γ] {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {U : Subgroup Γ}
    {D : Fac F L T a Γ U} {Δ : Subgroup Γ} {E : Cf l} {ι : Type} [Fintype ι] [DecidableEq ι]
    {τ : Γ → Matrix ι ι (OE E)} (𝒜 : AutomorphyLifting.LR.Aut D Δ E τ) (σ : Rep a (Ol l)) : Prop :=
  ∃ x Q b χ, Adm F T Q b χ ∧ 𝒜.OccursAtLevel Q b χ x ∧ AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen (𝒜.r x)) ∧ ∀ w ∈ Q,
    𝒜.V x ⊓ Iso (D.tr w _ _) (Kx w a) 1 ≠ ⊥ ∨
      ∀ (i j i' j' : Fin a), b w i ≠ b w j → i'.val = b w i → j'.val = b w j →
        ∃ y : Fv w, Valued.v y = 1 ∧ χ w i' y ≠ χ w j' y
def TaylorWilesSystemWithOrigin : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L]
  (T : Finset (Ideal Zb)) (ρb : Rep a (kl l)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ)
  (D : Fac F L T a Γ U) (ι : Type) [Fintype ι] [DecidableEq ι] (κ : Type) [Finite κ]
  (τ : κ → Γ → Matrix ι ι (OE E)) (𝒜 : ∀ k, AutomorphyLifting.LR.Aut D Δ E (τ k)) (S : κ → Ideal Zb → Rep a (Ol l) → Prop),
  Res F L T E ρb → (∀ g ∈ Gal L, ∀ α, (ρb g).val.charpoly.IsRoot α → α ∈ (rs E).range) →
  2 ^ a < Nat.card (rs E).range →
  (∀ k k', ∀ u ∈ U, ∀ i j, τ k u i j - τ k' u i j ∈ maximalIdeal (OE E)) →
  (∀ k x Q b χ, Adm F T Q b χ → (𝒜 k).OccursAtLevel Q b χ x → ∀ σ ∈ Lifts (Gal L) ρb,
    AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen ((𝒜 k).r x)) → ∀ P ∈ T, S k P σ) →
  (∃ k x, (𝒜 k).OccursAtLevel ∅ 0 1 x ∧ HasSameResidualTraces L ρb ((𝒜 k).r x)) →
  ∃ (d : ℕ) (M₀ : κ → PolarisedDeformation.HeckeModule E (Gal L) a (Fin d → OE E)), PolarisedDeformation.Sys F L T ρb (fun k P σ => S k P σ ∧ Ext (𝒜 k) σ) M₀ ∧
    ∀ k, (∀ z, ∃ x, (𝒜 k).OccursAtLevel ∅ 0 1 x ∧ AutomorphyLiftingStatement.Iso (Gal L) (gen ((M₀ k).r z)) (gen ((𝒜 k).r x))) ∧
      ∀ x, (𝒜 k).OccursAtLevel ∅ 0 1 x → HasSameResidualTraces L ρb ((𝒜 k).r x) →
        ∃ z, AutomorphyLiftingStatement.Iso (Gal L) (gen ((M₀ k).r z)) (gen ((𝒜 k).r x))
def AutOfW : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (T : Finset (Ideal Zb)) (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (wt : (K →+* ℂ) → Fin a → ℤ) (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt)
  (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a)) (E : Cf l), 1 < a → PolarisedDeformation.Fd K →
  (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P → (l : Zb) ∉ P ∧ ∀ w ∈ Q, ¬ Ov w P) →
  (∀ P ∈ T, P.IsMaximal) → FiniteDimensional ℚ_[l] E → (∀ g i j, 𝒢.ρ g i j ∈ OE E) →
  (∀ u ∈ 𝒢.U, ∀ i j, 𝒟.ξ u i j ∈ OE E) →
  Small (OE E) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) → (∀ w ∈ Q, Gd (PolarisedDeformation.kp K) ∅ w) →
  ∃ D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q J), D'.i = 𝒢.D.i ∧ D'.p = 𝒢.D.p ∧
    ∀ η : ∀ w : Pl K, Gv w a → OE E, IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)) →
    ∃ (τ : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)) (𝒜 : AutomorphyLifting.LR.Aut D' 𝒢.Δ E τ)
      (e : 𝒜.X ≃ 𝒟.X), (∀ g ∈ 𝒢.U, ∀ i j, (τ g i j : Ql l) =
        (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) * 𝒢.τ 𝒟.ξ g i j) ∧
      ∀ x, 𝒜.V x = 𝒟.V (e x) ∧ 𝒜.r x = 𝒟.r (e x)
end
section
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
variable {l a : ℕ} [Fact l.Prime]
def G4W : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (π : Cusp K (Fin n)) (R : Rep n (Ol l)) (P : Ideal Zb) (s : ℕ) (b : Fin s → ℕ) (τ : G), Rg π →
  IsAttachedHalfExponent π ι (hf n) R → IsDefiniteUnitaryBaseField l n K → C < l → Irr (Gal K) (red R) → (l : Zb) ∉ P → Spl K P → loc K P ≤ Gal (cyc l) →
  (∀ g ∈ loc K P, red R g = 1) → TameTaylorWilesSystems.GeneratesProLInertia l K P τ → HasParahoricFixedVector π P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen R τ).val
structure HasSphericalParahoricLevel {K : Fld} [NumberField K] (π : Cusp K (Fin a)) (Y : TameTypeData l a) : Prop where
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P
  par : ∀ P ∈ Y.T, HasParahoricFixedVector π P (Y.n P)
  out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ Y.U K → (l : Zb) ∉ P → Sph π P ∨ (Spl K P ∧ ∃ X, IsUnlinkedPrincipalSeries π P X)
structure IsParahoricFormOfWeight (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin a → ℤ) (π' : Cusp K (Fin a))
    (R' : Rep a (Ol l)) (Y : TameTypeData l a) : Prop where
  rg : Rg π'
  wt : π'.Wt wt
  bf : IsDefiniteUnitaryBaseField l a K
  idx : a < (Gal (cyc l)).relIndex (Gal K)
  att : IsAttachedHalfExponent π' ι (hf a) R'
  big : Big K (red R')
  ok : Y.Ok K ∅ (red R')
  sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ Y.U K → Sph π' P
  par : ∀ P ∈ Y.T, HasParahoricFixedVector π' P (Y.n P)
def IsCrystallineWeightsIn (n : ℕ) (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (σ : Rep n (Ol l)) : Prop :=
  PadicHodge.D.cris n l k P σ ∧ ∃ M : HodgeTateWeightFamily l, PadicHodge.D.dR n l k P σ M ∧ ∀ j, Induces j P → ∀ x ∈ M j, lo ≤ x ∧ x ≤ hi
def CongruentFormsCrystallineInBox (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin a → ℤ) (ρb : Rep a (kl l))
    (T : Finset (Ideal Zb)) (lo hi : ℤ) : Prop := ∀ (π : Cusp K (Fin a)) (σ : Rep a (Ol l)), Rg π → π.Wt wt →
  IsAttachedHalfExponent π ι (hf a) σ → σ ∈ Lifts (Gal K) ρb → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P) →
  ∀ P ∈ T, (l : Zb) ∈ P → IsCrystallineWeightsIn a lo hi K P σ
def LocalConditionPoints (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin a → ℤ) (Y : TameTypeData l a) (lo hi : ℤ) (b : Bool)
    (P : Ideal Zb) (σ : Rep a (Ol l)) : Prop :=
  ((l : Zb) ∈ P → IsCrystallineWeightsIn a lo hi K P σ) ∧
  (P ∈ Y.T → TameTaylorWilesSystems.JordanTypeEquations (Y.n P) (if b then fun _ => 1 else Y.c P) (gen σ (Y.τ P)).val) ∧
  (b → ∃ π : Cusp K (Fin a), Rg π ∧ π.Wt wt ∧ IsAttachedHalfExponent π ι (hf a) σ ∧ HasSphericalParahoricLevel π Y)
def IharaSystemAnyWeight : Prop := ∀ a : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι wt
  (π' : Cusp K (Fin a)) R' (Y : TameTypeData l a) (T : Finset (Ideal Zb)) (lo hi : ℤ), C < l → IsParahoricFormOfWeight K ι wt π' R' Y → Y.T ⊆ T →
  Cov l K T (Y.U K) → CongruentFormsCrystallineInBox K ι wt (red R') T lo hi →
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E → Res (kp K) K T E (red R') →
    ∃ (d : ℕ) (M₀ : Bool → HeckeModule E (Gal K) a (Fin d → OE E)), Sys (kp K) K T (red R') (LocalConditionPoints K ι wt Y lo hi) M₀ ∧
      (∃ x, AutomorphyLiftingStatement.Iso (Gal K) (gen R') (gen ((M₀ true).r x))) ∧
      ∀ x, ∃ π : Cusp K (Fin a), IsUnitaryConjSelfDual π ∧ π.Wt wt ∧ IsAttachedHalfExponent π ι (hf a) ((M₀ true).r x)
def ExY (Y : TameTypeData l a) (R : Rep a (Ol l)) : Prop := ∀ P ∈ Y.T,
  TameTaylorWilesSystems.JordanTypeEquations (Y.n P) (fun _ => 1) (gen R (Y.τ P)).val ∧ TameTaylorWilesSystems.Exact (Y.n P) (gen R (Y.τ P)).val
def LevelRaisingWithDrift : Prop := ∀ a : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι wt
  (π' : Cusp K (Fin a)) R' (Y : TameTypeData l a) (T₁ : Finset (Ideal Zb)) (lo hi : ℤ) (R : Rep a (Ol l)), C < l →
  IsParahoricFormOfWeight K ι wt π' R' Y → GreenbergWilesCohomology.Reps (kp K) T₁ → (∀ P ∈ T₁, (l : Zb) ∈ P) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp K) P' P) → CongruentFormsCrystallineInBox K ι wt (red R') T₁ lo hi →
  IsRep (Gal K) R → AutomorphyLiftingStatement.Iso (Gal K) (red R) (red R') → ExY Y R →
  ∃ (π : Cusp K (Fin a)) (σ : Rep a (Ol l)), Rg π ∧ π.Wt wt ∧ IsAttachedHalfExponent π ι (hf a) σ ∧ σ ∈ Lifts (Gal K) (red R') ∧
    HasSphericalParahoricLevel π Y ∧ ExY Y σ
def IsRepresentativesOverEll (l : ℕ) (K : Fld) (T₁ : Finset (Ideal Zb)) : Prop := GreenbergWilesCohomology.Reps (kp K) T₁ ∧ (∀ P ∈ T₁, (l : Zb) ∈ P) ∧
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp K) P' P
def L1U : Prop := ∀ a : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι wt
  (π' : Cusp K (Fin a)) R' (Y : TameTypeData l a) (T₁ : Finset (Ideal Zb)) (lo hi : ℤ), C < l → IsParahoricFormOfWeight K ι wt π' R' Y → ExY Y R' →
  IsRepresentativesOverEll l K T₁ → CongruentFormsCrystallineInBox K ι wt (red R') T₁ lo hi → ∀ R, Tgt K R R' (Y.U K) → ExY Y R →
  (∀ P ∈ T₁, simB PadicHodge.D a l K P R R') → ∃ π : Cusp K (Fin a), IsUnitaryConjSelfDual π ∧ π.Wt wt ∧ IsAttachedHalfExponent π ι (hf a) R
def CrystallineWeightBounds : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (wt : (K →+* ℂ) → Fin n → ℤ), ∃ lo hi : ℤ,
  ∀ (π : Cusp K (Fin n)) (R : Rep n (Ol l)), 1 < n → IsUnitaryConjSelfDual π → π.Wt wt → IsAttachedHalfExponent π ι (hf n) R → Irr (Gal K) (red R) →
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P → IsCrystallineWeightsIn n lo hi K P R
def HodgeBoxRingLocalType : Prop := ∀ (n l : ℕ) [Fact l.Prime] k P (E : Cf l) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) ρ (lo hi : ℤ),
  PerfectRingCohomology.UniversalLiftingRingData k P E ρb R ρ → ∃ J, Cuts (loc k P) ρb R ρ (IsCrystallineWeightsIn n lo hi k P) J ∧
    quotientKrullDim R (J ⊔ lam R) ≤ (n ^ 2 + PerfectRingCohomology.deg l k P * (n * (n - 1) / 2) : ℕ) ∧ ∀ y ∈ V R J, ∃ h I,
      IsQuot (loc k P) R ρ (PadicHodge.D.S k k P h) I ∧ y ∈ V R I ∧
      quotientKrullDim R (I ⊔ lam R) ≤ (n ^ 2 + PerfectRingCohomology.deg l k P * (n * (n - 1) / 2) : ℕ) ∧
      ∀ 𝔭 : Ideal R.R, 𝔭.IsPrime → J ≤ 𝔭 → (l : R.R) ∉ 𝔭 → y ∈ V R 𝔭 → I ≤ 𝔭
def TameLiftingRingDimension : Prop := ∀ (l n : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E)
  (ρ : Rep n R.R), TameTaylorWilesSystems.Away l k P → FiniteDimensional ℚ_[l] E → IsUniv E (loc k P) ρb R ρ →
  (∀ g ∈ loc k P, ρb g = 1) → ∀ 𝔭 : Ideal R.R, 𝔭.IsPrime → (l : R.R) ∉ 𝔭 → quotientKrullDim R (𝔭 ⊔ lam R) ≤ (n ^ 2 : ℕ)
def MinimalSystemAnyWeightDeepLevel : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι wt (π' : Cusp K (Fin a)) R'
  (D : Set (Ideal Zb)) (T : Finset (Ideal Zb)) (lo hi : ℤ), Rg π' → π'.Wt wt → IsDefiniteUnitaryBaseField l a K → IsAttachedHalfExponent π' ι (hf a) R' →
  Irr (Gal K) (red R') → IsSplitPlaceSetAwayFromEll l K D → D.Nonempty → (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π' P) → Cov l K T D →
  CongruentFormsCrystallineInBox K ι wt (red R') T lo hi → ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E →
    Res (kp K) K T E (red R') → ∃ (d : ℕ) (M₀ : Unit → HeckeModule E (Gal K) a (Fin d → OE E)),
      Sys (kp K) K T (red R') (fun _ P σ => (l : Zb) ∈ P → IsCrystallineWeightsIn a lo hi K P σ) M₀ ∧
      (∃ x, AutomorphyLiftingStatement.Iso (Gal K) (gen R') (gen ((M₀ ()).r x))) ∧
      ∀ x, ∃ π : Cusp K (Fin a), IsUnitaryConjSelfDual π ∧ π.Wt wt ∧ IsAttachedHalfExponent π ι (hf a) ((M₀ ()).r x)
def L1W : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι wt (π' : Cusp K (Fin a)) R'
  (T₁ : Finset (Ideal Zb)) (lo hi : ℤ), l ≠ 2 → Rg π' → π'.Wt wt → IsDefiniteUnitaryBaseField l a K → IsAttachedHalfExponent π' ι (hf a) R' → Big K (red R') →
  (∀ P : Ideal Zb, P.IsMaximal → Sph π' P) → IsRepresentativesOverEll l K T₁ → CongruentFormsCrystallineInBox K ι wt (red R') T₁ lo hi →
  ∀ R, Tgt K R R' ∅ → (∀ P ∈ T₁, simB PadicHodge.D a l K P R R') → ∃ π : Cusp K (Fin a), IsUnitaryConjSelfDual π ∧ π.Wt wt ∧ IsAttachedHalfExponent π ι (hf a) R
def L1A : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π' : Cusp K (Fin a)) R'
  (D : Set (Ideal Zb)), l ≠ 2 → Rg π' → π'.Wt 0 → IsDefiniteUnitaryBaseField l a K → IsAttachedHalfExponent π' ι (hf a) R' → Big K (red R') → IsSplitPlaceSetAwayFromEll l K D →
  D.Nonempty → (∀ P ∈ D, ∀ g ∈ loc K P, red R' g = 1) → (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π' P) →
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris a l K P R' ∧ PadicHodge.D.dR a l K P R' (eta l a)
end
end AutomorphyLifting.X
end
end
section

open scoped TensorProduct Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.ca1

namespace AutomorphyLifting.X.ConjugatePointsUniversalRing
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

noncomputable def conjugatePoint {A : CompleteNoetherianLocalAlgebra E} (τ : Ql l ≃+* Ql l) (hτ : ∀ e : E, τ e = e) (x : Pt A) : Pt A :=
  { τ.toRingHom.comp (x : A.R →+* Ql l) with
    commutes' := fun o => (congrArg τ (x.commutes o)).trans (hτ ⟨o, o.2.1⟩) }
theorem conjugatePoint_apply {A : CompleteNoetherianLocalAlgebra E} (τ : Ql l ≃+* Ql l) (hτ : ∀ e : E, τ e = e) (x : Pt A) (r : A.R) :
    conjugatePoint τ hτ x r = τ (x r) := rfl

variable {ι : Type} [Fintype ι] {Rv : ι → CompleteNoetherianLocalAlgebra E} {R : CompleteNoetherianLocalAlgebra E}
  {f : ∀ v, (Rv v).R →ₐ[OE E] R.R} {x : Fin 0 → R.R}

theorem eval_eq_zero_of_mem_zariski_closure (fd : FiniteDimensional ℚ_[l] E) (c : IsCop Rv 0 R f x) (v₀ : ι)
    (J : ∀ v, Ideal (Rv v).R) (W : Set (Pt (Rv v₀))) (r : R.R)
    (hr : ∀ z : Pt R, (∀ v ≠ v₀, z.comp (f v) ∈ V _ (J v)) → z.comp (f v₀) ∈ W → z r = 0)
    (z : Pt R) (h1 : ∀ v ≠ v₀, z.comp (f v) ∈ V _ (J v)) (h2 : z.comp (f v₀) ∈ V _ (van _ W)) :
    z r = 0 := by
  obtain ⟨c', e1, e2⟩ := ca2.move fd c z v₀ (1 ⊗ₜ r)
  rw [← bar_one, ← e1]
  refine TameTaylorWilesSystems.Tc.vanishes_on_closure_of_galoisStable E (Rv v₀) {y | ∃ τ hτ, conjugatePoint τ hτ y ∈ W} ?_ c' ?_ _ ?_
  · rintro y ⟨τ, hτ, hy⟩ τ' hτ'
    refine ⟨conjugatePoint τ' hτ' y, ⟨τ'.symm.trans τ, fun e => ?_, ?_⟩, fun _ => rfl⟩
    · rw [RingEquiv.trans_apply, τ'.symm_apply_eq.2 (hτ' e).symm, hτ]
    · convert hy using 1
      ext s; simp [conjugatePoint_apply]
  · rintro y ⟨τ, hτ, hy⟩
    obtain ⟨z', rfl, a2, a3⟩ := e2 y
    rw [← a3, bar_one]
    have := hr (conjugatePoint τ hτ z') (fun v hv s hs => by
      have h3 : z'.comp (f v) s = 0 := (a2 v hv).symm ▸ h1 v hv hs
      show τ (z'.comp (f v) s) = 0
      rw [h3, map_zero]) hy
    exact τ.injective (this.trans (map_zero τ).symm)
  · exact fun s hs => h2 (mem_van.2 fun y hy => mem_van.1 hs y ⟨RingEquiv.refl _, fun _ => rfl, hy⟩)

theorem torsionFree_vanishingIdeal {A : CompleteNoetherianLocalAlgebra E} (Z : Set (Pt A)) : QuotientEllTorsionFree A (van A Z) := fun r hr => mem_van.2 fun y hy => by
  have := mem_van.1 hr y hy
  rw [map_mul, map_natCast] at this
  exact (mul_eq_zero.1 this).resolve_left l_ne

theorem core (hI : C.CopIrr) (hF : C.CopFlat) (fd : FiniteDimensional ℚ_[l] E) (c : IsCop Rv 0 R f x)
    (v₀ : ι) {h d : ℕ} {φ ψ₁ ψx} {I₁ Jx D : ∀ v, Ideal (Rv v).R} {j : ∀ v, (Rv v).R}
    {Ex : ∀ v, Pt (Rv v) → Prop} {e : ι → ℕ} (M : Mod R h d φ ψx)
    (hψ : ∀ r a b, ψ₁ r a b - ψx r a b ∈ maximalIdealExtension E (PS E h)) (hh : 0 + ∑ v, e v ≤ h)
    (hJ : loI f Jx ≤ RingHom.ker ψx) (he : ∀ v, quotientKrullDim (Rv v) (Jx v ⊔ lam _) ≤ e v)
    (hU : ∀ v ≠ v₀, IsGeometricallyIrreducibleSet _ (V _ (Jx v)) ∧
      Uni (Rv v) (I₁ v) (van _ (V _ (Jx v))) (e v) (Ex v) (D v) (j v)) :
    ∃ 𝔮 : Ideal R.R, 𝔮.IsPrime ∧ RingHom.ker (ψ₁ : R.R →+* Matrix (Fin d) (Fin d) (PS E h)) ≤ 𝔮 ∧
      ∀ v ≠ v₀, f v (j v) ∉ 𝔮 := by
  have S := C.supp l E R h d φ ψx fd M
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes S.1
  obtain ⟨h2, h3, h4, h5⟩ := key fd c hh M hJ (fun v P _ a _ => .inl a) he hp
  have h0 : h ≤ 0 + ∑ v, e v := by
    have := h3.ge.trans (quotientKrullDim_le_succ_of_loI_le fd c le_rfl he h2)
    exact Nat.le_of_succ_le_succ (by exact_mod_cast this)
  obtain ⟨y, hy, -⟩ := dens_a fd R p hp.isPrime h4 1 ((Ideal.ne_top_iff_one _).1 hp.isPrime.ne_top)
  obtain ⟨W, w1, w2, -, w4⟩ := gd fd hp.isPrime hy
  let Z : (∀ v, Ideal (Rv v).R) → ∀ v, Set (Pt (Rv v)) := fun K v =>
    if v = v₀ then (fun z => z.comp (f v)) '' W else V _ (K v)
  have z0 : ∀ K, Z K v₀ = (fun z => z.comp (f v₀)) '' W := fun K => if_pos rfl
  have z1 : ∀ K, ∀ v ≠ v₀, Z K v = V _ (K v) := fun K v hv => if_neg hv
  have zJ : ∀ K, Z K v₀ ⊆ V _ (Jx v₀) := fun K => by
    rw [z0]; rintro _ ⟨w, hw, rfl⟩; exact mem_V.1 (h2.trans (w1 hw)) v₀
  have zG : ∀ K, (∀ v ≠ v₀, IsGeometricallyIrreducibleSet _ (V _ (K v))) → ∀ v, IsGeometricallyIrreducibleSet _ (Z K v) := fun K hK v => by
    by_cases hv : v = v₀
    · subst hv; rw [z0]; exact girr_image_comp _ w2
    · rw [z1 K v hv]; exact hK v hv
  have p1 : van R {z | ∀ v, z.comp (f v) ∈ Z Jx v} = p := by
    refine eq_of_le_of_quotientKrullDim (van_prime (hI l E ι Rv 0 R f x _ fd c (zG Jx fun v hv => (hU v hv).1)).1)
      (le_trans (fun r hr => mem_van.2 fun z hz => mem_van.1 hr z fun v => ?_) w4)
      (quotientKrullDim_le_succ_of_loI_le fd c hh he (le_van fun z hz => mem_V.2 fun v => ?_)) h3.ge
    · by_cases hv : v = v₀
      · subst hv; rw [z0]; exact ⟨z, hz, rfl⟩
      · rw [z1 _ v hv]; exact mem_V.1 (h2.trans (w1 hz)) v
    · by_cases hv : v = v₀
      · subst hv; exact zJ _ (hz _)
      · exact z1 _ v hv ▸ hz v
  obtain ⟨a1, a2⟩ := hI l E ι Rv 0 R f x _ fd c (zG D fun v hv => (hU v hv).2.2.2.1)
  have a3 := a2 e fun v => by
    by_cases hv : v = v₀
    · subst hv; rw [z0]
      exact (h5 v).trans (quotientKrullDim_antitone fun s hs => w4 (mem_van.2 fun z hz => mem_van.1 hs _ ⟨z, hz, rfl⟩))
    · obtain ⟨-, d1, -, d3, d4, -⟩ := hU v hv
      rw [z1 _ v hv]
      exact d4.trans (quotientKrullDim_antitone (van_le fd d1 (l_not d3.1.some_mem) le_rfl))
  have a4 := van_prime a1
  have a5 : ∀ v, van _ (Z D v) ≤ (van R {z | ∀ v, z.comp (f v) ∈ Z D v}).comap (f v) :=
    fun v s hs => mem_van.2 fun z hz => mem_van.1 hs _ (hz v)
  obtain ⟨𝔮, q1, q2, q3⟩ := ex_prime (le_kd_sup_lam_of_succ_le (h := h) fd a4 (le_trans (by
    exact_mod_cast Nat.succ_le_succ h0) a3))
  have q4 : lam R ≤ 𝔮 := le_sup_right.trans q2
  have q5 : ∀ v, lam _ ≤ 𝔮.comap (f v) := fun v => by
    rwa [← Ideal.map_le_iff_le_comap, lam_map]
  have q6 : ∀ v, van _ (Z D v) ≤ 𝔮.comap (f v) := fun v =>
    (a5 v).trans (Ideal.comap_mono (le_sup_left.trans q2))
  have q6' := fun v hv => (hU v hv).2.2.2.2.2.2 _ (q1.comap (f v))
    (sup_le ((le_van (z1 D v hv).le).trans (q6 v)) (q5 v))
  have q7 := fun v => (count fd c hh q1 (by rwa [sup_eq_left.2 q4]) (fun v => by
    by_cases hv : v = v₀
    · subst hv
      exact (quotientKrullDim_antitone (sup_le_sup_right ((le_van (zJ D)).trans (q6 v)) _)).trans (he v)
    · rcases le_total (e v : WithBot ℕ∞) (quotientKrullDim _ (𝔮.comap (f v))) with h | h
      · exact (quotientKrullDim_antitone (sup_le_sup_right ((le_van le_rfl).trans (q6' v hv h).1) _)).trans (he v)
      · exact (quotientKrullDim_antitone le_sup_left).trans h) v).trans (quotientKrullDim_antitone le_sup_left)
  have q8 : loI f (fun v => van _ (Z Jx v)) ≤ 𝔮 := loI_le_iff_le_comap.2 fun v => by
    by_cases hv : v = v₀
    · subst hv; have := q6 v; rwa [z0] at this ⊢
    · rw [z1 _ v hv]; exact (q6' v hv (q7 v)).1
  obtain ⟨P, hP, b1⟩ := Ideal.exists_minimalPrimes_le q8
  have b2 : (l : R.R) ∉ P := fun hl => by
    obtain ⟨r, a, b⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hP hl
    exact a (hF l E ι Rv 0 R f x _ fd c (fun v => torsionFree_vanishingIdeal _) r b)
  have b3 : p ≤ P := fun r hr => by_contra fun hn => by
    obtain ⟨z, c1, c2⟩ := dens_a fd R P hP.isPrime b2 r hn
    have c3 := mem_V.1 (hP.le.trans c1)
    refine c2 (eval_eq_zero_of_mem_zariski_closure fd c v₀ Jx (Z Jx v₀) r (fun z a b => mem_van.1 (p1.ge hr) z fun v => ?_) z
      (fun v hv => (le_van (z1 Jx v hv).le).trans (c3 v)) (c3 v₀))
    by_cases hv : v = v₀
    · exact hv ▸ b
    · exact (z1 _ v hv).symm ▸ a v hv
  refine ⟨𝔮, q1, fun r hr => S.2.2.1 (lam (mvPowerSeriesCompleteLocal fd (Fin h))) 𝔮 q1 (hp.le.trans (b3.trans b1))
    ((lam_map (A := mvPowerSeriesCompleteLocal fd (Fin h)) φ).le.trans q4) r fun i j => ?_, fun v hv => (q6' v hv (q7 v)).2⟩
  have := neg_mem (hψ r i j)
  rwa [RingHom.mem_ker.1 hr, Matrix.zero_apply, zero_sub, neg_neg] at this
end AutomorphyLifting.X.ConjugatePointsUniversalRing
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Ideal
open PerfectRingCohomology PerfectRingCohomology.CrystallineLiftingDimension

namespace AutomorphyLifting.X.TameUnipotentConjugacy
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {E : Cf l} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl l)} {P : Ideal Zb} {k : Fld}

theorem ex_sh {b : ℕ} {lo : ℤ} {M : Multiset ℤ} (h : M.card = n) (h' : ∀ a ∈ M, lo ≤ a ∧ a ≤ lo + b) :
    ∃ f : Fin n → Fin (b + 1), M = Finset.univ.val.map fun a => lo + ((f a).val : ℤ) := by
  obtain ⟨f, hf⟩ := ex_fin (n := n) (b := b) (M := M.map fun x => x - lo) (by simpa using h)
    (fun a ha => by
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha
      have := h' c hc
      omega)
  refine ⟨f, ?_⟩
  have : (M.map fun x => x - lo).map (fun x => lo + x) = M := by
    rw [Multiset.map_map]
    simp
  rw [← this, hf, Multiset.map_map]
  rfl

open Classical in
noncomputable def boxHodgeType (lo : ℤ) {b : ℕ} (i : Emb l k P → Fin n → Fin (b + 1)) : HodgeTateWeightFamily l := fun j =>
  if hj : Induces j P then Finset.univ.val.map fun a => lo + ((i (restrictedEmbedding₂ hj) a).val : ℤ) else 0

theorem boxHodgeType_ext (lo : ℤ) {b : ℕ} (i : Emb l k P → Fin n → Fin (b + 1)) (τ : Emb l k P) :
    boxHodgeType lo i (ext k P τ) = Finset.univ.val.map fun a => lo + ((i τ a).val : ℤ) := by
  rw [boxHodgeType, dif_pos (ext_spec τ.2).1, show restrictedEmbedding₂ (ext_spec τ.2).1 = τ from
    Subtype.ext (RingHom.ext (ext_spec τ.2).2)]

theorem inv_bd (f : Fin n → ℤ) : inv (Finset.univ.val.map f) ≤ n * (n - 1) / 2 := by
  have h := (inv_le f).1
  rw [Fintype.card_fin] at h
  refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
  rcases n with _ | m
  · simpa using h
  · simp only [Nat.add_sub_cancel]
    nlinarith

theorem typeDimension_boxHodgeType_le (fin : (Emb l k P).Finite) (lo : ℤ) {b : ℕ} (i : Emb l k P → Fin n → Fin (b + 1)) :
    dm n k P (boxHodgeType lo i) ≤ n ^ 2 + deg l k P * (n * (n - 1) / 2) := by
  unfold dm deg
  refine Nat.add_le_add_left ?_ _
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, Set.ncard_eq_toFinset_card _ fin, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun τ hτ => ?_
  have hτ' : τ ∈ Emb l k P := fin.mem_toFinset.1 hτ
  rw [boxHodgeType_ext lo i ⟨τ, hτ'⟩]
  exact inv_bd _

theorem box (hDL : PerfectRingCohomology.T.DimLe) (S : UniversalLiftingRingData k P E ρb R ρ) (lo hi : ℤ) : ∃ J,
    PolarisedDeformation.Cuts (loc k P) ρb R ρ (AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi k P) J ∧
    PolarisedDeformation.quotientKrullDim R (J ⊔ PolarisedDeformation.lam R) ≤ (n ^ 2 + PerfectRingCohomology.deg l k P * (n * (n - 1) / 2) : ℕ) ∧ ∀ y ∈ PolarisedDeformation.V R J, ∃ h I,
      IsQuot (loc k P) R ρ (PadicHodge.D.S k k P h) I ∧ y ∈ PolarisedDeformation.V R I ∧
      PolarisedDeformation.quotientKrullDim R (I ⊔ PolarisedDeformation.lam R) ≤ (n ^ 2 + PerfectRingCohomology.deg l k P * (n * (n - 1) / 2) : ℕ) ∧
      ∀ 𝔭 : Ideal R.R, 𝔭.IsPrime → J ≤ 𝔭 → (l : R.R) ∉ 𝔭 → y ∈ PolarisedDeformation.V R 𝔭 → I ≤ 𝔭 := by
  have fin := finEmb (p := l) (P := P) S.at'.1
  have := fin.to_subtype
  obtain ⟨b, hb⟩ : ∃ b : ℕ, hi ≤ lo + b := ⟨(hi - lo).toNat, by omega⟩
  choose I q s _ using fun i : Emb l k P → Fin n → Fin (b + 1) => BreuilKisin.kisin_potentially_crystalline_lifting_rings n l k P E ρb R ρ (boxHodgeType lo i)
    S.at'.1 S.at'.2.1 S.at'.2.2 S.fd S.large S.univ k le_rfl S.at'.1
  have kI : ∀ i, PolarisedDeformation.quotientKrullDim R (I i ⊔ PolarisedDeformation.lam R) ≤ (n ^ 2 + PerfectRingCohomology.deg l k P * (n * (n - 1) / 2) : ℕ) := fun i =>
    (hDL n l k P E ρb R ρ _ _ S (q i)).1.trans (by exact_mod_cast typeDimension_boxHodgeType_le fin lo i)
  refine ⟨⨅ i, I i, ?_, PolarisedDeformation.ca2.clause4 fun 𝔮 h𝔮 => ?_, fun y hy => ?_⟩
  · intro σ γ y hS hL hy
    have t := S.at'
    have r' := LocalLiftingRing.isRep_conjRep₂ hL.1 γ
    have L := BreuilKisin.deformationRing_hypotheses_holds.L.res n l k k P σ _ t t le_rfl hL.1 r' (Iso.gen (LocalLiftingRing.iso_conjRep₂ γ σ))
    obtain ⟨c, M, d, hM⟩ := hS
    have d' := L.2 M d
    choose i hi' using fun τ : Emb l k P => ex_sh (n := n) (b := b) (lo := lo) (M := M (ext k P τ)) (by
      obtain ⟨M', a, a'⟩ := ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (d.2 _ (ext_spec τ.2).1).1).2 1
      rw [(d.2 _ (ext_spec τ.2).1).2.uniq a', a]) (fun a ha => by
        have := hM _ (ext_spec τ.2).1 a ha
        omega)
    refine (iInf_le _ i).trans (((q i).pts y _ hy).2 (S_congr (fun j hj => ?_) _ ⟨d', L.1 c⟩))
    rw [boxHodgeType, dif_pos hj, ← hi']
    exact PadicHodge.laws'.dep n l k P _ M S.at' d'.1.2.2.2 d' _ _ hj (ext_spec (restrictedEmbedding₂ hj).2).1 fun a ha =>
      ((ext_spec (restrictedEmbedding₂ hj).2).2 ⟨a, ha⟩).symm
  · obtain ⟨i, hi'⟩ := prime_inf h𝔮.1.1 h𝔮.1.2
    exact (PolarisedDeformation.ca1.quotientKrullDim_antitone (sup_le_sup_right hi' _)).trans (kI i)
  · obtain ⟨i, hi'⟩ := prime_inf (RingHom.ker_isPrime y) hy
    refine ⟨boxHodgeType lo i, I i, q i, hi', kI i, fun 𝔭 h1 h2 _ h3 => ?_⟩
    obtain ⟨i', hi''⟩ := prime_inf h1 h2
    have h' : I i' ≤ RingHom.ker y := hi''.trans h3
    obtain ⟨σ, hσ⟩ := ((ptInt l E R y S.fd).2.2 n _ ρb ρ S.univ.1).1
    exact (quot_le S.fd S.univ (q i') (q i)
      (S_congr (S_uniq (((q i').pts y σ hσ).1 h').1 (((q i).pts y σ hσ).1 hi').1))).trans hi''
end AutomorphyLifting.X.TameUnipotentConjugacy
end
section

open Matrix IsLocalRing LocalLiftingRing CharactersWithLocalConditions AutomorphyLiftingStatement

namespace AutomorphyLifting.X
namespace TameUnipotentConjugacy
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R}

theorem det_unit {A : Type} [CommRing A] [IsLocalRing A] (M : Matrix (Fin a) (Fin a) A)
    (h : ∀ i j, M i j - (1 : Matrix (Fin a) (Fin a) A) i j ∈ maximalIdeal A) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff (residue A), RingHom.map_det]
  have : (residue A).mapMatrix M = 1 := by
    ext i j
    have := (residue_eq_zero_iff _).2 (h i j)
    rw [map_sub, sub_eq_zero] at this
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [this, det_one]
  exact isUnit_one

theorem nil_fib (hU : TameTaylorWilesSystems.IsUniversalTameLiftingPair q (1 : OE E) R Φ σ) (hq : 2 ≤ q) (𝔮 : Ideal R.R) [𝔮.IsPrime]
    (hlm : PolarisedDeformation.lam R ≤ 𝔮) : ∀ i j, ((σ - 1) ^ a) i j ∈ 𝔮 := by
  let f := Ideal.Quotient.mk 𝔮
  have : IsLocalRing (R.R ⧸ 𝔮) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hmax : ∀ r ∈ maximalIdeal R.R, f r ∈ maximalIdeal (R.R ⧸ 𝔮) := fun r hr => by
    rw [← map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ hr
  have hl : (l : R.R ⧸ 𝔮) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 (hlm (PolarisedDeformation.ca1.mem_lam' (o := (l : OE E))
      (LocalLiftingRing.norm_natCast_coefficientRing_lt_one (E := E))))
    simpa using this
  have h1 : ∀ i j, (Φ.map f) i j - (1 : Matrix (Fin a) (Fin a) (R.R ⧸ 𝔮)) i j ∈ maximalIdeal (R.R ⧸ 𝔮) :=
    fun i j => by
    have := hmax _ (hU.1.hΦ i j)
    have e : Matrix.scalar (Fin a) (algebraMap (OE E) R.R 1) = 1 := by simp
    have e2 : f ((1 : Matrix (Fin a) (Fin a) R.R) i j) = (1 : Matrix (Fin a) (Fin a) (R.R ⧸ 𝔮)) i j := by
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [e, map_sub, e2] at this
    exact this
  have h2 : ∀ i j, (σ.map f - 1) i j ∈ maximalIdeal (R.R ⧸ 𝔮) := fun i j => by
    have := hmax _ (hU.1.hσ i j)
    have e2 : f ((1 : Matrix (Fin a) (Fin a) R.R) i j) = (1 : Matrix (Fin a) (Fin a) (R.R ⧸ 𝔮)) i j := by
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [Matrix.sub_apply, map_sub, e2] at this
    rw [Matrix.sub_apply]
    exact this
  have h3 : Φ.map f * σ.map f = σ.map f ^ q * Φ.map f := by
    have := congrArg f.mapMatrix hU.1.rel
    rwa [map_mul, map_mul, map_pow, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
  have h4 := nil_of_rel (Fact.out : l.Prime) hl hq _ _ (det_unit _ h1) h2 h3
  intro i j
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have e : ((σ - 1) ^ a).map f = (σ.map f - 1) ^ a := by
    rw [← RingHom.mapMatrix_apply, map_pow, map_sub, map_one, RingHom.mapMatrix_apply]
  exact congrFun (congrFun (e.trans h4) i) j

theorem kd_lam_le_sq (hU : TameTaylorWilesSystems.IsUniversalTameLiftingPair q (1 : OE E) R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (hq : 2 ≤ q)
    (hlq : ¬ l ∣ q) : PolarisedDeformation.quotientKrullDim R (PolarisedDeformation.lam R) ≤ (a ^ 2 : ℕ) := by
  by_contra hne
  rw [not_le] at hne
  have hI : PolarisedDeformation.lam R ≠ ⊤ := fun e => by
    rw [e, PolarisedDeformation.ca1.kd_top_eq_bot] at hne
    exact not_lt_bot hne
  obtain ⟨m, hm⟩ := PolarisedDeformation.ca1.exists_nat_eq_kd_of_ne_top hI
  have hm' : a ^ 2 + 1 ≤ m := by
    rw [hm] at hne; exact_mod_cast hne
  obtain ⟨P, hP, hIP, hPd⟩ := PolarisedDeformation.ca1.ex_prime (A := R) (I := PolarisedDeformation.lam R) (n := a ^ 2 + 1)
    (hm ▸ by exact_mod_cast hm')
  have h1 := kd_le_sq_of_unipotent hU fd hlq P hIP (nil_fib hU hq P hIP)
  have := hPd.trans h1
  norm_cast at this
  omega

theorem two_le_qv_and_not_dvd_of_away {k : Fld} {P : Ideal Zb} (hA : TameTaylorWilesSystems.Away l k P) : 2 ≤ TameTaylorWilesSystems.residueFieldCard₃ k P ∧ ¬ l ∣ TameTaylorWilesSystems.residueFieldCard₃ k P := by
  obtain ⟨hK, hP, hl⟩ := hA
  have : NumberField k := ⟨⟩
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob k P
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have : NeZero (l : Qb) := ⟨by exact_mod_cast (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l Qb)
    (Polynomial.degree_cyclotomic_pos l Qb (Fact.out : l.Prime).pos).ne.symm
  have hz' : IsPrimitiveRoot z l := (Polynomial.isRoot_cyclotomic_iff).1 hz
  have h1 : φ z = z ^ TameTaylorWilesSystems.residueFieldCard₃ k P :=
    LocalLiftingRing.B.pow_fix hP hp hpP (LocalLiftingRing.B.cop_l hl hp hpP) hz'.pow_eq_one hφ.2
  have hz1 : z ≠ 1 := fun e => by
    have := hz'.pow_eq_one_iff_dvd 1
    rw [pow_one] at this
    exact (Fact.out : l.Prime).one_lt.ne' (Nat.dvd_one.1 (this.1 e))
  have hd : ¬ l ∣ TameTaylorWilesSystems.residueFieldCard₃ k P := fun h => hz1 (by
    have h2 : φ z = 1 := h1.trans ((hz'.pow_eq_one_iff_dvd _).2 h)
    exact (map_eq_one_iff φ φ.injective).1 h2)
  refine ⟨?_, hd⟩
  have h0 : TameTaylorWilesSystems.residueFieldCard₃ k P ≠ 0 := fun e => hd (e ▸ dvd_zero l)
  have h1' : TameTaylorWilesSystems.residueFieldCard₃ k P ≠ 1 := fun e => by
    have hs := (Nat.card_eq_one_iff_unique.1 e).1
    have ht := Ideal.Quotient.subsingleton_iff.1 hs
    have := hP.isPrime
    exact (Ideal.IsPrime.under (NumberField.RingOfIntegers k) P).ne_top ht
  omega
end TameUnipotentConjugacy

theorem boxZ (_hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hDL : PerfectRingCohomology.T.DimLe) (_hDj : PerfectRingCohomology.T.Disj) : AutomorphyLifting.X.HodgeBoxRingLocalType :=
  fun _ _ _ _ _ _ _ _ _ lo hi S => TameUnipotentConjugacy.box hDL S lo hi

theorem tameLiftingRingDimension_of_tameGalois (hTG : TameTaylorWilesSystems.T.TameGal) : AutomorphyLifting.X.TameLiftingRingDimension := by
  intro l n _ E k P ρb R ρ hA fd hU h1 𝔭 _ _
  have := hA.1
  have := hA.2.1
  have : NumberField k := ⟨⟩
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob k P
  obtain ⟨⟨τ, hτ⟩, -⟩ := hTG l n E k P hA fd
  have ov : Over E (loc k P) ρb := ⟨fun g hg g' hg' => by
      rw [h1 g hg, h1 g' hg', h1 _ ((loc k P).mul_mem hg hg'), one_mul],
    ⟨k, hA.1, fun g hg _ => h1 g hg⟩, fun g hg i j => by
      rw [h1 g hg, Units.val_one, Matrix.one_apply]
      split_ifs
      exacts [⟨1, map_one _⟩, ⟨0, map_zero _⟩]⟩
  have tu := PolarisedDeformation.th3.tame_univ hTG hA fd hτ hφ ov h1 hU
  obtain ⟨h2, h3⟩ := TameUnipotentConjugacy.two_le_qv_and_not_dvd_of_away hA
  exact (PolarisedDeformation.ca1.quotientKrullDim_antitone le_sup_right).trans (TameUnipotentConjugacy.kd_lam_le_sq tu fd h2 h3)
end AutomorphyLifting.X

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace AutomorphyLifting.X.RegularTypeLocalLiftingData
open PolarisedDeformation PolarisedDeformation.th2
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem inv_fin {n : ℕ} (μ : Fin n → ℤ) : PerfectRingCohomology.inv (Finset.univ.val.map μ) =
    (Finset.univ.filter fun p : Fin n × Fin n => μ p.1 < μ p.2).card := by
  unfold PerfectRingCohomology.inv
  rw [th3.prod_map, Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val,
    ← Finset.univ_product_univ]
  congr 1

theorem card_increasing_pairs_le_and_injective {n : ℕ} (μ : Fin n → ℤ) :
    (Finset.univ.filter fun p : Fin n × Fin n => μ p.1 < μ p.2).card ≤ n * (n - 1) / 2 ∧
    (n * (n - 1) / 2 ≤ (Finset.univ.filter fun p : Fin n × Fin n => μ p.1 < μ p.2).card →
      Function.Injective μ) := by
  classical
  set A := Finset.univ.filter fun p : Fin n × Fin n => μ p.1 < μ p.2 with hA
  set B := Finset.univ.filter fun p : Fin n × Fin n => μ p.2 < μ p.1 with hB
  have cB : B.card = A.card := Finset.card_bij (fun p _ => p.swap)
    (fun p hp => by simpa [hA, hB] using hp) (fun p _ q _ e => Prod.swap_injective e)
    (fun p hp => ⟨p.swap, by simpa [hA, hB] using hp, Prod.swap_swap p⟩)
  have dj : Disjoint A B := Finset.disjoint_left.2 fun p h h' => by
    simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
    exact lt_asymm h h'
  have sub : A ∪ B ⊆ (Finset.univ : Finset (Fin n)).offDiag := fun p hp => by
    rcases Finset.mem_union.1 hp with h | h <;>
    · simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and] at h
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and]
      intro e; rw [e] at h; exact lt_irrefl _ h
  have cO : (Finset.univ : Finset (Fin n)).offDiag.card = n * (n - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub, mul_one]
  have cU : (A ∪ B).card = 2 * A.card := by rw [Finset.card_union_of_disjoint dj, cB]; ring
  have le := Finset.card_le_card sub
  rw [cU, cO] at le
  obtain ⟨m, hm⟩ := (Nat.even_mul_pred_self n).two_dvd
  rw [hm] at le ⊢
  rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  refine ⟨by omega, fun h i j e => ?_⟩
  by_contra hij
  have eq : A ∪ B = (Finset.univ : Finset (Fin n)).offDiag :=
    Finset.eq_of_subset_of_card_le sub (by rw [cU, cO, hm]; omega)
  have : (i, j) ∈ A ∪ B := by
    rw [eq]; simp [Finset.mem_offDiag, hij]
  rcases Finset.mem_union.1 this with h | h <;>
  · simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and, e] at h
    exact lt_irrefl _ h

theorem inversions_le_and_nodup {n : ℕ} {M : Multiset ℤ} (hc : M.card = n) : PerfectRingCohomology.inv M ≤ n * (n - 1) / 2 ∧
    (n * (n - 1) / 2 ≤ PerfectRingCohomology.inv M → M.Nodup) := by
  obtain ⟨L, rfl⟩ := Quot.exists_rep M
  have hl : L.length = n := hc
  subst hl
  have e : (Quot.mk _ L : Multiset ℤ) = Finset.univ.val.map L.get := by
    rw [Fin.univ_val_map, List.ofFn_get]; rfl
  rw [e, inv_fin]
  obtain ⟨h1, h2⟩ := card_increasing_pairs_le_and_injective L.get
  exact ⟨h1, fun h => Multiset.Nodup.map (h2 h) Finset.univ.nodup⟩

theorem regular_of_typeDimension_maximal {k : Fld} {P : Ideal Zb} {h : HodgeTateWeightFamily l} {n : ℕ} (fk : FiniteDimensional ℚ k)
    (hc : ∀ j, Induces j P → (h j).card = n) (dp : Dep k P h)
    (hd : n ^ 2 + PerfectRingCohomology.deg l k P * (n * (n - 1) / 2) ≤ PerfectRingCohomology.dm n k P h) : Regular n P h := by
  classical
  have fin := PerfectRingCohomology.CrystallineLiftingDimension.finEmb (p := l) (P := P) fk
  set s := fin.toFinset with hs
  set f : (k →+* Ql l) → ℕ := fun τ => PerfectRingCohomology.inv (h (PerfectRingCohomology.ext k P τ)) with hf
  have up : ∀ τ ∈ s, f τ ≤ n * (n - 1) / 2 := fun τ hτ =>
    (inversions_le_and_nodup (hc _ (PerfectRingCohomology.CrystallineLiftingDimension.ext_spec (fin.mem_toFinset.1 hτ)).1)).1
  have d1 : PerfectRingCohomology.deg l k P = s.card := Set.ncard_eq_toFinset_card _ fin
  have d2 : PerfectRingCohomology.dm n k P h = n ^ 2 + ∑ τ ∈ s, f τ := by
    unfold PerfectRingCohomology.dm
    rw [finsum_mem_eq_finite_toFinset_sum _ fin]
  rw [d1, d2] at hd
  have ge : ∑ τ ∈ s, (n * (n - 1) / 2) ≤ ∑ τ ∈ s, f τ := by
    rw [Finset.sum_const, smul_eq_mul]; omega
  have eq := (Finset.sum_eq_sum_iff_of_le up).1 (le_antisymm (Finset.sum_le_sum up) ge)
  intro j hj
  have mem : j.comp k.val.toRingHom ∈ PerfectRingCohomology.Emb l k P := (PerfectRingCohomology.CrystallineLiftingDimension.restrictedEmbedding₂ (k := k) hj).2
  have hτ : j.comp k.val.toRingHom ∈ s := fin.mem_toFinset.2 mem
  have sp := PerfectRingCohomology.CrystallineLiftingDimension.ext_spec mem
  have e : h j = h (PerfectRingCohomology.ext k P (j.comp k.val.toRingHom)) := dp _ _ hj sp.1 fun b hb => (sp.2 ⟨b, hb⟩).symm
  refine ⟨?_, hc j hj⟩
  rw [e]
  exact (inversions_le_and_nodup (hc _ sp.1)).2 (eq _ hτ).ge

theorem mem_comp_of_connected_same_type {E : Cf l} {K : Fld} {P : Ideal Zb} {ρb : Rep a (kl l)} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep a R.R}
    {I : Ideal R.R} {h₀ : HodgeTateWeightFamily l} (t : At l K P) (fE : FiniteDimensional ℚ_[l] E) (u : IsUniv E (loc K P) ρb R ρ)
    (q : IsQuot (loc K P) R ρ (PadicHodge.D.S K K P h₀) I) (rg : Regular a P h₀) {ρ₁ ρ₂ : Rep a (Ol l)}
    (l₁ : ρ₁ ∈ Lifts (loc K P) ρb) (l₂ : ρ₂ ∈ Lifts (loc K P) ρb) {y₁ y₂ : Pt R}
    (p₁ : IsPt (loc K P) ρ (y₁ : R.R →+* Ql l) ρ₁) (p₂ : IsPt (loc K P) ρ (y₂ : R.R →+* Ql l) ρ₂)
    (c₂ : PadicHodge.D.cris a l K P ρ₂) (d₂ : PadicHodge.D.dR a l K P ρ₂ h₀)
    (s : simB PadicHodge.D a l K P ρ₁ ρ₂) : y₁ ∈ Comp R I y₂ := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have g := Q.good (l := l) t.1 t.2.1
  obtain ⟨-, -, X, -, h2⟩ := (Q.si a l K P ρ₁ ρ₂).1 s
  obtain ⟨h, k', le, fk, c⟩ := h2 t.2.2
  have e : ∀ g ∈ loc K P, red (cj 1 ρ₂) g = red ρ₁ g := fun g hg => by
    rw [conjRep_one₂, l₂.2 g hg, l₁.2 g hg]
  have c' := Conn.choice Q.a g (fun σ Y r s => Q.L.cj t r (isRep_conjRep₂ r Y) (iso_conjRep₂ Y σ).gen le fk s) c e
  rw [conjRep_one₂] at c'
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := c'
  have heta : ∀ j, Induces j P → h₀ j = h j :=
    (Q.L.uniq a l K P ρ₂ h₀ h t l₂.1 d₂).1 (z2 ρ₂ z5).1
  have SZ : ∀ σ ∈ Z, PadicHodge.D.S K K P h₀ σ := fun σ hσ =>
    ⟨(Q.L.uniq a l K P σ h h₀ t (z1 hσ).1 (z2 σ hσ).1).2 fun j hj => (heta j hj).symm,
     ((connEq Q.a Q.gl Q.lg Q.K) a l K k' P h σ ρ₂ t le fk (Conn.of z1 z2 z3 hσ z5)).2
       (fun j hj => heta j hj ▸ rg j hj) c₂⟩
  let Zp : Set (Pt R) := {x | ∃ σ ∈ Z, IsPt (loc K P) ρ (x : R.R →+* Ql l) σ}
  have u' : IsUniv E (loc K P) (red ρ₁) R ρ := u.congr fun g hg => (l₁.2 g hg).symm
  have RI := regIff Q.a l a E (loc K P) (red ρ₁) R ρ fE g u'
  have key : ∀ σ ∈ Z, ∃ x ∈ Zp, IsPt (loc K P) ρ (x : R.R →+* Ql l) σ := fun σ hσ =>
    let ⟨x, hx, _⟩ := RI.1 σ (z1 hσ); ⟨x, ⟨σ, hσ, hx⟩, hx⟩
  refine ⟨Zp, fun x ⟨σ, hσ, hx⟩ => (q.pts x σ hx).2 (SZ σ hσ), ⟨⟨y₁, ρ₁, z4, p₁⟩, fun c d hcd => ?_⟩,
    ⟨ρ₂, z5, p₂⟩, ⟨ρ₁, z4, p₁⟩⟩
  obtain ⟨f, hf, ef⟩ := RI.2.2 c
  obtain ⟨f', hf', ef'⟩ := RI.2.2 d
  rcases z3 f f' hf hf' (fun σ hσ => by
    obtain ⟨x, hx, px⟩ := key σ hσ
    rw [ef x σ px, ef' x σ px]; exact hcd x hx) with w | w
  · left; rintro x ⟨σ, hσ, px⟩; rw [← ef x σ px]; exact w σ hσ
  · right; rintro x ⟨σ, hσ, px⟩; rw [← ef' x σ px]; exact w σ hσ

end AutomorphyLifting.X.RegularTypeLocalLiftingData
end
