import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution

open Module Polynomial

theorem exists_isPrimitiveRoot_padic {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (h : l ≡ 1 [MOD p]) :
    ∃ ζ : ℚ_[l], IsPrimitiveRoot ζ p := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod l)ˣ) p
    (by rw [ZMod.card_units]; exact h.symm.dvd')
  have hu : IsPrimitiveRoot (u : ZMod l) p := IsPrimitiveRoot.coe_units_iff.2 (hu ▸ .orderOf u)
  obtain ⟨a, ha⟩ := ZMod.ringHom_surjective PadicInt.toZMod (u : ZMod l)
  have key (x : ℤ_[l]) : x ∈ IsLocalRing.maximalIdeal ℤ_[l] ↔ PadicInt.toZMod x = 0 := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
  obtain ⟨b, hb, hab⟩ := HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal ℤ_[l])
    (X ^ p - C 1) (monic_X_pow_sub_C _ hp.ne_zero) a (by rw [key]; simp [ha, hu.pow_eq_one])
    (.map _ (IsLocalRing.notMem_maximalIdeal.1 (by
      rw [key]; simp [ha, derivative_X_pow, hu.neZero'.out])))
  have : orderOf b = p := orderOf_eq_prime (by simpa [sub_eq_zero] using hb) (by
    rintro rfl
    rw [key, map_sub, map_one, ha, sub_eq_zero] at hab
    exact hu.ne_one hp.one_lt hab.symm)
  exact ⟨_, (this ▸ IsPrimitiveRoot.orderOf b).map_of_injective
    (IsFractionRing.injective ℤ_[l] ℚ_[l])⟩

variable {K V V₀ : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V₀] [Module K V₀]

theorem isInternal_eigenspace {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) {T : End K V}
    (hT : T ^ n = 1) : DirectSum.IsInternal fun i : Fin n => T.eigenspace (ζ ^ i.1) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (T.eigenspaces_iSupIndep.comp fun i j h => Fin.ext (hζ.pow_inj i.2 j.2 h)) ?_
  have key (s : Finset K) : LinearMap.ker (aeval T (∏ a ∈ s, (X - C a))) = s.sup T.eigenspace := by
    induction s using Finset.induction with
    | empty => simp [End.one_eq_id]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime, ih, Finset.sup_insert]
      · simp [End.eigenspace_def, Algebra.algebraMap_eq_smul_one]
      · exact .prod_right fun b hb => isCoprime_X_sub_C_of_isUnit_sub
          (sub_ne_zero.2 (ne_of_mem_of_not_mem hb ha).symm).isUnit
  have := key (nthRootsFinset n 1)
  rw [← X_pow_sub_one_eq_prod (NeZero.pos n) hζ, map_sub, aeval_X_pow, hT, map_one, sub_self,
    LinearMap.ker_zero] at this
  refine top_unique (this.trans_le (Finset.sup_le fun a ha => ?_))
  obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one ((mem_nthRootsFinset (NeZero.pos n) _).1 ha)
  exact le_iSup_of_le ⟨i, hi⟩ le_rfl

variable [FiniteDimensional K V] [FiniteDimensional K V₀]

theorem charpoly_eq_prod {n : ℕ} {E : Fin n → Submodule K V} (hE : DirectSum.IsInternal E)
    {f : End K V} (hf : ∀ i, ∀ v ∈ E i, f v ∈ E i) :
    f.charpoly = ∏ i, (f.restrict (hf i)).charpoly := by
  rw [← f.charpoly_toMatrix (hE.collectedBasis fun i => finBasis K (E i)),
    LinearMap.toMatrix_directSum_collectedBasis_eq_blockDiagonal' hE hE _ _ hf, Matrix.charpoly,
    (Matrix.blockTriangular_blockDiagonal' _).charmatrix.det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← LinearMap.charpoly_toMatrix _ (finBasis K (E i)), Matrix.charpoly,
    ← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype i).symm]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp [Matrix.toSquareBlock_def, Matrix.charmatrix_apply, Matrix.diagonal_apply, Equiv.sigmaSubtype]

variable {G H : Type} [TopologicalSpace K] [Group G] [TopologicalSpace G] [CompactSpace G] [Group H]
  [TopologicalSpace H] [T2Space H] {q : G →* H} (hq : Continuous q) (hs : Function.Surjective q)
  {ρ : G →* End K V} (hρ : ∀ v (f : Dual K V), Continuous fun g => f (ρ g v))
  (hker : ∀ g, q g = 1 → ρ g = 1)
include hq hs hρ hker

theorem exists_subrepresentation {E : Submodule K V} (hE : ∀ g, ∀ v ∈ E, ρ g v ∈ E) :
    ∃ R : H →* Matrix (Fin (finrank K E)) (Fin (finrank K E)) K, Continuous R ∧
      ∀ g, R (q g) = ((ρ g).restrict (hE g)).toMatrix (finBasis K E) (finBasis K E) := by
  let σ : G →* Matrix _ _ K := (LinearMap.toMatrixAlgEquiv (finBasis K E)).toMonoidHom.comp
    (Representation.subrepresentation ρ E hE)
  have hσ : q.ker ≤ σ.toHomUnits.ker := fun g hg => by
    have : Representation.subrepresentation ρ E hE g = 1 := by ext; simp [hker g hg]
    exact Units.ext (by rw [MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, this, map_one]; rfl)
  let R := (Units.coeHom _).comp (q.liftOfSurjective hs ⟨_, hσ⟩)
  have hR (g : G) : R (q g) = ((ρ g).restrict (hE g)).toMatrix (finBasis K E) (finBasis K E) :=
    congrArg Units.val (q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs) ⟨_, hσ⟩ g)
  refine ⟨R, (hq.isClosedMap.isQuotientMap hq hs).continuous_iff.2 (continuous_matrix fun i j => ?_), hR⟩
  obtain ⟨f, hf⟩ := ((finBasis K E).coord i).exists_extend
  refine (hρ (finBasis K E j) f).congr fun g => ?_
  rw [Function.comp_apply, hR, LinearMap.toMatrix_apply]
  exact LinearMap.congr_fun hf ⟨_, hE g _ (finBasis K E j).2⟩

theorem exists_eigenrepresentations {p : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {T : End K V} (hT : T ^ p = 1) (hc : ∀ g, Commute T (ρ g)) {r : V₀ →ₗ[K] V}
    (hr : Function.Injective r) (hfix : ∀ v, v ∈ LinearMap.range r ↔ T v = v) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (c : Fin m → K) (R : ∀ i, H →* Matrix (Fin (n i)) (Fin (n i)) K),
      (∀ i, Continuous (R i)) ∧ (∀ i, IsPrimitiveRoot (c i) p) ∧
      (∀ i g (k : ℕ), ρ g = T ^ k → R i (q g) = c i ^ k • 1) ∧
      ∀ g (A : End K V₀), (∀ v, r (A v) = ρ g (r v)) →
        (ρ g).charpoly = A.charpoly * ∏ i, (R i (q g)).charpoly := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hp.pos
  have hE (a : K) (g : G) : ∀ v ∈ T.eigenspace a, ρ g v ∈ T.eigenspace a :=
    End.mapsTo_genEigenspace_of_comm (hc g) a 1
  choose R hR hRq using fun a => exists_subrepresentation hq hs hρ hker (hE a)
  refine ⟨m, _, fun i => ζ ^ i.succ.1, fun i => R (ζ ^ i.succ.1), fun i => hR _, fun i =>
    hζ.pow_of_coprime _ (Nat.coprime_of_lt_prime (by simp) i.succ.2 hp).symm, fun i g k h => ?_,
    fun g A h => ?_⟩
  · have (a : K) : (ρ g).restrict (hE a g) = a ^ k • 1 := by
      ext v
      simpa [h] using End.aeval_apply_of_mem_apply_eq_smul (p := X ^ k) (End.mem_eigenspace_iff.1 v.2)
    rw [hRq, this, map_smul, LinearMap.toMatrix_one]
  · rw [charpoly_eq_prod (isInternal_eigenspace hζ hT) fun i => hE _ g, Fin.prod_univ_succ]
    simp only [hRq, LinearMap.charpoly_toMatrix]
    let e : V₀ ≃ₗ[K] T.eigenspace (ζ ^ (0 : Fin (m + 1)).1) :=
      (LinearEquiv.ofInjective r hr).trans (.ofEq _ _ (by ext v; rw [hfix]; simp))
    rw [← e.charpoly_conj A]
    congr 2
    ext v
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    exact (h v).symm

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
