import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.ExponentVectors
import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.LatticeInclusion
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {x : P ka K} {γ : GL (Fin k) K}
  {E : Type} [Field E] [Algebra K E]

structure EllipticElementLatticeData (x : P ka K) (γ : GL (Fin k) K) (ρ : E →ₐ[K] Matrix (Fin k) (Fin k) K) (e : Eˣ) (R : Subring E)
    (g₀ : GL (Fin k) K) (v₀ : Fin k → K) : Prop where
  eq : ρ e = γ.val
  commutantMemRange : ∀ y, Commute γ.val y → ∃ z, ρ z = y
  sur : Surjective fun y => ρ y *ᵥ v₀
  mem : ∀ y, y ∈ R ↔ ρ y *ᵥ v₀ ∈ ColumnLattice x g₀

theorem exists_ellipticElementLatticeData_general [Finite ka] [Algebra ka E] [IsScalarTower ka K E] [FiniteDimensional K E] (hR : AdjoinRingOverPlace) (hF : B.IsFunField ka K) (hk : 1 ≤ k)
    (hγ : Irreducible γ.val.charpoly) (hc : ∀ i, γ.val.charpoly.coeff i ∈ x.1) (ρ : E →ₐ[K] Matrix (Fin k) (Fin k) K) (e : E)
    (he : ρ e = γ.val) (ha : Algebra.adjoin K {e} = ⊤) : ∃ (e' : Eˣ) (R : Subring E) (g₀ : GL (Fin k) K) (v₀ : Fin k → K) (s s' : ℕ)
      (w : Eˣ → (Fin s → ℤ) × (Fin s' → ℤ)), EllipticElementLatticeData x γ ρ e' R g₀ v₀ ∧ SemilocalExponentVectors R w e' := by
  let i₀ : Fin k := ⟨0, hk⟩
  have : Nonempty (Fin k) := ⟨i₀⟩
  have e0 : e ≠ 0 := fun h => γ.ne_zero (by rw [← he, h, map_zero])
  obtain ⟨Q, hQ⟩ := (isUnit_cyclic_matrix_of_irreducible_charpoly _ hγ i₀).exists_right_inv
  have hi : IsIntegral x.1 e := by
    obtain ⟨p, h1, -, h2⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap x.1 K)
      ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hc i⟩, rfl⟩) γ.val.charpoly_monic
    refine ⟨p, h2, ?_⟩
    rw [← aeval_def, ← aeval_map_algebraMap K, h1]
    exact ρ.toRingHom.injective (by
      show ρ _ = ρ _
      rw [← aeval_algHom_apply, he, map_zero]; exact aeval_self_charpoly _)
  let A' := Algebra.adjoin x.1 {e}
  have eA : e ∈ A' := Algebra.subset_adjoin rfl
  let A : Subalgebra ka E := { A'.toSubsemiring with
    algebraMap_mem' := fun c => by
      rw [IsScalarTower.algebraMap_apply ka K E]; exact A'.algebraMap_mem ⟨_, x.2.1 c⟩ }
  obtain ⟨⟨h1, h2, -⟩, h3, h4⟩ := hR ka K E x A hF (fun a h => A'.algebraMap_mem ⟨a, h⟩)
    (eq_top_iff.2 (ha ▸ Algebra.adjoin_mono (Set.singleton_subset_iff.2 eA)))
  let A₂ := (integralClosure A E).restrictScalars ka
  have le : ∀ a ∈ A', a ∈ A₂ := fun a h => (integralClosure A E).algebraMap_mem ⟨a, h⟩
  obtain ⟨⟨h5, h6, -⟩, -⟩ := hR ka K E x A₂ hF (fun a h => le _ (A'.algebraMap_mem ⟨a, h⟩))
    (eq_top_iff.2 (ha ▸ Algebra.adjoin_mono (Set.singleton_subset_iff.2 (le _ eA))))
  obtain ⟨s, s', w, hw⟩ := @exists_semilocalExponentVectors E _ A₂.toSubring h4 h6 h5 (.mk0 e e0) (le _ eA)
  have : Module.Finite A' (integralClosure A' E) := h3
  have : Module.Finite x.1 A' := Algebra.finite_adjoin_simple_of_isIntegral hi
  have : Module.Finite x.1 (integralClosure A' E) := .trans A' _
  let ε : E →ₗ[K] Fin k → K := (Matrix.mulVecBilin K K).flip (Pi.single i₀ 1) ∘ₗ ρ.toLinearMap
  have hε : ∀ v, v = ∑ j : Fin k, (Q *ᵥ v) j • ε (e ^ j.1) := fun v => by
    conv_lhs => rw [← one_mulVec v, ← hQ, ← mulVec_mulVec]
    ext i
    simp [ε, he, mulVec, dotProduct, mul_comm]
  have hin : Injective ε := (injective_iff_map_eq_zero _).2 fun y hy => by_contra fun h => by
    have : ρ y⁻¹ *ᵥ (ρ y *ᵥ Pi.single i₀ 1) = ρ y⁻¹ *ᵥ 0 := congrArg _ hy
    rw [mulVec_mulVec, ← map_mul, inv_mul_cancel₀ h, map_one] at this
    simpa using congrFun this i₀
  let L := LinearMap.range (ε.restrictScalars x.1 ∘ₗ (integralClosure A' E).val.toLinearMap.restrictScalars x.1)
  obtain ⟨g₀, hg⟩ := exists_eq_columnLattice_of_fg_of_span_eq_top hF L (Module.Finite.iff_fg.1 inferInstance) (eq_top_iff.2 fun v _ => by
    rw [hε v]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, le _ (pow_mem eA j)⟩, rfl⟩))
  refine ⟨_, _, g₀, Pi.single i₀ 1, s, s', w, ⟨he, fun y hy => ⟨∑ j : Fin k, (Q * y) j i₀ • e ^ j.1, ?_⟩,
    fun v => ⟨∑ j : Fin k, (Q *ᵥ v) j • e ^ j.1, ?_⟩, fun y => ?_⟩, hw⟩
  · simp only [map_sum, map_smul, map_pow, he]; exact (eq_sum_smul_pow_of_commute_cyclic _ _ _ _ hQ hy).symm
  · show ε _ = v
    simp only [map_sum, map_smul]; exact (hε v).symm
  · rw [← hg]
    exact ⟨fun h => ⟨⟨y, h⟩, rfl⟩, fun ⟨z, h⟩ => (hin h : z.1 = y) ▸ z.2⟩

theorem exists_ellipticElementLatticeData₂ [Finite ka] (hR : AdjoinRingOverPlace) (hF : B.IsFunField ka K) (hk : 1 ≤ k)
    (hγ : Irreducible γ.val.charpoly) (hc : ∀ i, γ.val.charpoly.coeff i ∈ x.1) : ∃ (E : Type) (_ : Field E) (_ : Algebra K E)
      (ρ : E →ₐ[K] Matrix (Fin k) (Fin k) K) (e' : Eˣ) (R : Subring E) (g₀ : GL (Fin k) K) (v₀ : Fin k → K) (s s' : ℕ)
      (w : Eˣ → (Fin s → ℤ) × (Fin s' → ℤ)), EllipticElementLatticeData x γ ρ e' R g₀ v₀ ∧ SemilocalExponentVectors R w e' := by
  have : Fact (Irreducible γ.val.charpoly) := ⟨hγ⟩
  have := (AdjoinRoot.powerBasis hγ.ne_zero).finite
  let ρ : AdjoinRoot γ.val.charpoly →ₐ[K] Matrix (Fin k) (Fin k) K := Ideal.Quotient.liftₐ _ (aeval γ.val) fun a h => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 h
    rw [map_mul, aeval_self_charpoly, zero_mul]
  exact ⟨_, inferInstance, inferInstance, ρ, exists_ellipticElementLatticeData_general hR hF hk hγ hc ρ (AdjoinRoot.root _) (aeval_X _) AdjoinRoot.adjoinRoot_eq_top⟩

def UnitsToGeneralLinear (ρ : E →ₐ[K] Matrix (Fin k) (Fin k) K) : Eˣ →* GL (Fin k) K := Units.map (ρ : E →* _)

variable {ρ : E →ₐ[K] Matrix (Fin k) (Fin k) K} {e : Eˣ} {R : Subring E} {g₀ : GL (Fin k) K} {v₀ : Fin k → K}
  (D : EllipticElementLatticeData x γ ρ e R g₀ v₀)

theorem isIntegralAtPlace_io_iff {X : Ce ka K} {V} (hV : liesOverPlace₄ X x V) {g : GL (Fin k) K} : IsIntegralMatrixAtPlace V (io X g) ↔ IsIntegralMatrixAtPlace x g := by
  rw [IsIntegralMatrixAtPlace, IsIntegralMatrixAtPlace, ← hV]; rfl

theorem det_baseChange₂ {X : Ce ka K} (g : GL (Fin k) K) : (io X g).val.det = algebraMap K X.L g.val.det := (RingHom.map_det _ _).symm

theorem valuation_det_le_one_of_isIntegralAtPlace {g : GL (Fin k) K} (h : IsIntegralMatrixAtPlace x g) : x.1.valuation g.val.det ≤ 1 :=
  (congrArg x.1.valuation (x.1.subtype.map_det fun a b => ⟨_, h a b⟩)).symm.trans_le (x.1.valuation_le_one _)

include D
theorem EllipticElementLatticeData.ue : UnitsToGeneralLinear ρ e = γ := Units.ext D.eq

theorem EllipticElementLatticeData.int (y : Eˣ) : y.1 ∈ R ↔ IsIntegralMatrixAtPlace x (g₀⁻¹ * UnitsToGeneralLinear ρ y * g₀) := by
  rw [← mulVec_mem_columnLattice_iff_isIntegralAtPlace, D.sur.forall]
  have : ∀ z, (UnitsToGeneralLinear ρ y).val *ᵥ (ρ z *ᵥ v₀) = ρ (y * z) *ᵥ v₀ := fun z => by rw [map_mul, mulVec_mulVec]; rfl
  simp only [this, ← D.mem]
  exact ⟨fun h z hz => mul_mem h hz, fun h => by simpa using h 1 (one_mem _)⟩

theorem EllipticElementLatticeData.unit {y : Eˣ} (h : y.1 ∈ R) (h' : y⁻¹.1 ∈ R) : g₀⁻¹ * UnitsToGeneralLinear ρ y * g₀ ∈ Kx k x :=
  mem_kx_iff_isIntegralAtPlace.2 ⟨(D.int _).1 h, by simpa [mul_assoc] using (D.int _).1 h'⟩

omit D in
theorem det_conj_gl (g h : GL (Fin k) K) : (g⁻¹ * h * g).val.det = h.val.det := by
  rw [Units.val_mul, Units.val_mul, det_units_conj']

theorem EllipticElementLatticeData.alg {a : K} (h : a ∈ x.1) : algebraMap K E a ∈ R := by
  rw [D.mem, Algebra.algebraMap_eq_smul_one, map_smul, smul_mulVec]
  exact (ColumnLattice x g₀).smul_mem ⟨a, h⟩ ((D.mem 1).1 (one_mem _))

omit D in
theorem card_eq_card_residueField_pow_length₂ {O M : Type} [CommRing O] [IsLocalRing O] [AddCommGroup M] [Module O M] (h : IsFiniteLength O M) :
    Nat.card M = Nat.card (IsLocalRing.ResidueField O) ^ (Module.length O M).toNat := by
  induction h with
  | of_subsingleton => simp
  | @of_simple_quotient M _ _ N hs hN ih =>
    obtain ⟨I, hI, ⟨f⟩⟩ := isSimpleModule_iff_quot_maximal.1 hs
    obtain rfl := IsLocalRing.eq_maximalIdeal hI
    rw [Submodule.card_eq_card_quotient_mul_card N, ih, Nat.card_congr f.toEquiv,
      Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N),
      Module.length_eq_one O (M ⧸ N), ENat.toNat_add (Module.length_ne_top_iff.2 hN) (by simp)]
    rfl

theorem EllipticElementLatticeData.card (hF : B.IsFunField ka K) {t : K} (ht : B.IsUnif x t) {p : Eˣ} (hp : p.1 ∈ R) {f : ℕ} (hf : f ≠ 0)
    (h : x.1.valuation (UnitsToGeneralLinear ρ p).val.det = x.1.valuation t ^ (f : ℤ)) :
    Nat.card (R ⧸ Ideal.span {(⟨p, hp⟩ : R)}) = Nat.card (IsLocalRing.ResidueField x.1) ^ f := by
  have h1 := length_columnLattice_quotient_eq hF ht (g := g₀) (h := UnitsToGeneralLinear ρ p * g₀) (by rw [← mul_assoc]; exact (D.int p).1 hp) f
    (by rw [← mul_assoc, det_conj_gl, h])
  have h1 := Nat.cast_injective h1
  rw [← h1, ← card_eq_card_residueField_pow_length₂ (Module.length_ne_top_iff.1 fun e => hf (by rw [← h1, e]; rfl))]
  let F₀ : R →+ ColumnLattice x g₀ := AddMonoidHom.mk' (fun y => ⟨_, (D.mem _).1 y.2⟩) fun a b => Subtype.ext (by simp [add_mulVec])
  let F := ((ColumnLattice x (UnitsToGeneralLinear ρ p * g₀)).submoduleOf (ColumnLattice x g₀)).mkQ.toAddMonoidHom.comp F₀
  have hs : Surjective F := (Submodule.mkQ_surjective _).comp fun v => by
    obtain ⟨y, hy⟩ := D.sur v.1
    exact ⟨⟨y, (D.mem y).2 ((show ρ y *ᵥ v₀ = _ from hy) ▸ v.2)⟩, Subtype.ext hy⟩
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective F hs).toEquiv]
  have : F.ker = (Ideal.span {(⟨p, hp⟩ : R)}).toAddSubgroup := by
    ext y
    refine (Submodule.Quotient.mk_eq_zero _).trans (Iff.trans ?_ Ideal.mem_span_singleton.symm)
    show ρ y *ᵥ v₀ ∈ ColumnLattice x _ ↔ _
    have : ρ y *ᵥ v₀ = (UnitsToGeneralLinear ρ p).val *ᵥ (ρ (p⁻¹.1 * y) *ᵥ v₀) := by
      rw [mulVec_mulVec, show (UnitsToGeneralLinear ρ p).val = ρ p from rfl, ← map_mul, Units.mul_inv_cancel_left]
    rw [this, mulVec_mem_columnLattice_mul_iff, ← D.mem]
    refine ⟨fun h => ⟨⟨_, h⟩, Subtype.ext (by simp)⟩, ?_⟩
    rintro ⟨c, rfl⟩
    simp
  rw [this]; rfl
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
