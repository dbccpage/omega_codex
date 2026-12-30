import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.LinearCoordinates
import Gln.AbelianVarieties.ThetaFunctions.ThetaModel.Reindexing
import Gln.AbelianVarieties.ThetaFunctions.ThetaModel.SymplecticBasis
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.LatticeLift
import Gln.AbelianVarieties.ThetaFunctions.PrincipalTorus.Defs

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M : Fld} {A : AbVar K} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem exists_zr_of_nsmul_mem {L : AddSubgroup (RationalVectorPair n)} (h : L ≤ ThetaAlgebraization.IntegralVectors₂ n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ ThetaAlgebraization.IntegralVectors₂ n, m • a ∈ L) : ∃ T l, ZarhinCoordinates L T l ∧
      ∃ i, ∀ a, T.symm (inj (m := fun _ : Fin 8 => n) i a) ∈ ThetaAlgebraization.IntegralVectors₂ _ → a ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := sh_mat m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : RationalVectorPair (EightfoldIndex n) →ₗ[ℚ] Fin 4 → RationalVectorPair n := LinearMap.pi fun i => prj (σ (.inl i))
  let q : RationalVectorPair (EightfoldIndex n) →ₗ[ℚ] Fin 4 → RationalVectorPair n := LinearMap.pi fun i => prj (σ (.inr i))
  have all : ∀ {P : RationalVectorPair n → Prop} {a : RationalVectorPair (EightfoldIndex n)}, (∀ i, P (p a i)) → (∀ i, P (q a i)) →
      ∀ i, P (prj i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have su : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨glue fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, sy a b = shB (p a) (p b) + shB (q a) (q b) := fun a b => by
    rw [sy_eq_sum_prj, ← σ.sum_comp, Fintype.sum_sum_type, shB_apply, shB_apply]
    rfl
  let r := q - shJ A ∘ₗ p
  let L' : AddSubgroup (RationalVectorPair (EightfoldIndex n)) :=
    { carrier := {a | (∀ i, p a i ∈ shD L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ shD L := fun a p b q => exists_int_sy_of_mem_lattice (h p) (h q)
  have low : ∀ a, (∀ i, prj i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (shJ_mem A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • prj i a ∈ ThetaAlgebraization.IntegralVectors₂ n := fun a x =>
    all (P := fun y => m • y ∈ ThetaAlgebraization.IntegralVectors₂ n) (fun i => nsmul_mem_lattice_of_mem_shD k (x.1 i)) fun i => nsmul_mem_lattice_of_mem_shD k (by
      have := add_mem (le (x.2 i)) (shJ_mem A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : IsStableSelfDualLattice (M := ⊥) 1 m L' := ⟨m0, fun a => (sh_key h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := su u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => mem_La_iff_forall_prj.2 fun i => map_nsmul (prj i) m a ▸ up a x i, fun g a a' x y => by
      have := mem_La_iff_forall_prj.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i => map_nsmul (prj i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : Fld) :=
    { to_finiteDimensional := (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ Qb)) }
  obtain ⟨T, t₁, t₂⟩ := st.basis
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (prj i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun a x => ?_⟩
  swap
  · have := ((t₂ _).2 x).2 0
    rw [T.apply_symm_apply] at this
    change prj (n := fun _ : Fin 8 => n) _ _ - shJ A (p _) 0 ∈ L at this
    rwa [show p _ = 0 from funext fun i => (prj_inj _ _ _).trans
      (Pi.single_eq_of_ne (σ.injective.ne Sum.inl_ne_inr) _), map_zero, prj_inj, Pi.single_eq_same,
      Pi.zero_apply, sub_zero] at this
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - shJ A _ i = y (_ - shJ A _ i)
  rw [map_sub, shJ_apply, shJ_apply, map_sum]
  simp only [map_zsmul]
  rfl

theorem lin_submatrix_rq (q : n ≃ n') (W : Matrix n' n' ℂ) : Lin₂ W (W.submatrix q q) (rq q) :=
  ⟨(1 : Matrix n' n' ℂ).submatrix q (Equiv.refl _), fun a => (per_submatrix_rv q W (re a)).trans (by
    rw [submatrix_mulVec_equiv, one_mulVec]; rfl)⟩

theorem zarhin_trick_subtorus (h : QuotientThetaModel A X π) (q : n ≃ EightfoldIndex (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → RationalVectorPair n →ₗ[ℚ] _) (l : ℕ)
    (ψ : RationalVectorPair (Fin g) →ₗ[ℚ] _) (i : _), PrincipalTorusUnderPower X π W φ l ∧ (∀ γ, FixesLevelEight A ε γ → IsIdentityModEight ε π φ γ) ∧ Lin₂ X.Ω W ψ ∧
      (∀ a, φ i (ψ a) = a) ∧ ∀ a, π a = 0 ↔ ψ a ∈ ThetaAlgebraization.IntegralVectors₂ _ := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, sl⟩ := exists_zr_of_nsmul_mem h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, InSiegelHalfSpace₂ W ∧ Lin₂ W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_symplectic_real_extension z.sp
    obtain ⟨-, s, w₂⟩ := per_apply_eq_periodMatrixSnd_mulVec (sg_blockDiagonal fun _ : Fin 8 => X.md.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (re a) :)⟩
  obtain ⟨P, J, i, s⟩ := exists_rationalLinearCommutant w
  obtain ⟨P', J', i', s'⟩ := exists_rationalLinearCommutant (sg_blockDiagonal fun _ : Fin 8 => X.md.sg)
  have li : Lin₂ _ W T.symm.toLinearMap := (s'.lin s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show i' z (T a) = T (i z a) from ((s.lin s').1 lin z a).symm]
    simp
  have rr : ∀ a, rq q.symm (rq q a) = a := rq_rq_symm q.symm
  let φ (i : Fin 8) := (prj i ∘ₗ T.toLinearMap) ∘ₗ rq q.symm
  have pi : ∀ i a, φ i (rq q (T.symm a)) = prj i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ ThetaAlgebraization.IntegralVectors₂ _ := fun a o => by
    simpa only [rq_rq_symm] using rq_mem_La q (z.low (rq q.symm a) o)
  have up : ∀ a ∈ ThetaAlgebraization.IntegralVectors₂ _, ∀ i, π (l • φ i a) = 0 := fun a k i => z.up _ (rq_mem_La q.symm k) i
  have l1 : Lin₂ (W.submatrix q q) W (rq q.symm) := by
    simpa using lin_submatrix_rq q.symm (W.submatrix q q)
  have iso : Iso (W.submatrix q q) X.Ω φ l := ⟨fun i => lin_comp l1 (lin_comp lin (lin_prj i)),
    fun a b => ((sy_eq_sum_prj _ _).symm.trans (z.sp _ _)).trans (sy_rq_rq q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  refine ⟨W.submatrix q q, φ, l, rq q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i₀,
    i₀, ⟨h, sg_submatrix q w, iso, fun x => ⟨_, fun i => pi i (glue x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    lin_comp (lin_comp (lin_inj (W := fun _ : Fin 8 => X.Ω) i₀) li) (lin_submatrix_rq q W), fun a => ?_,
    fun a => ⟨fun o => low _ fun i => ?_, fun o => sl a ?_⟩⟩
  · obtain ⟨c, c0, k⟩ := z.lift h f
    refine ⟨c, c0, fun N U d u => ⟨rq q ∘ₗ T.symm.toLinearMap ∘ₗ sigmaSumMap (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ rq q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, prj_U]
      rfl
    · have := rq_mem_La q (k N U d u (rq q.symm a) (by rw [← map_nsmul]; exact rq_mem_La q.symm o))
      rwa [map_sub, rq_rq_symm] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, prj_inj, Pi.single_eq_same]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, prj_inj]
    by_cases c : i = i₀
    · rwa [c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne c, map_zero]
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rr] using rq_mem_La q.symm o

open AlgebraicGeometry in
theorem zariski_analytic_of_isExp_of_ker_iff_mem_La (h : QuotientThetaModel A X π) {W : Matrix n n ℂ} (w : InSiegelHalfSpace₂ W) {ψ : RationalVectorPair (Fin g) →ₗ[ℚ] RationalVectorPair n}
    {χ : RationalVectorPair n →ₗ[ℚ] RationalVectorPair (Fin g)} (l₁ : Lin₂ X.Ω W ψ) (l₂ : Lin₂ W X.Ω χ) (i : ∀ a, χ (ψ a) = a)
    (k : ∀ a, π a = 0 ↔ ψ a ∈ ThetaAlgebraization.IntegralVectors₂ _) {U} {t : Fin g → _} {u : _ →+ Cx A e} (hu : IsExp (U := U) t u) :
    ∃ N : Matrix n (Fin g) ℂ, ∀ z, u z = 0 ↔
      ∃ m : n ⊕ n → ℤ, N *ᵥ z = fromCols W 1 *ᵥ fun j => (m j : ℂ) := by
  obtain ⟨j, ⟨rfl, s, ⟨k₁, -⟩, U', t', u', N₀, x, N0, q⟩, p⟩ := h.an
  have o : ⊤ ≤ (u 0).mor ⁻¹ᵁ U' := (u'.map_zero.trans u.map_zero.symm) ▸ x.mem
  obtain ⟨L, hL⟩ : ∃ L : Module.End ℂ (Fin (ThetaGeometricPoints.dim A) → ℂ), ∀ z, u z = u' (L z) :=
    ⟨_, (ExponentialDifferentials.main x).2.2 _ u _ (ExponentialDifferentials.hol_of hu) (differentiableAt_pi.2 fun i =>
      (hu.hol U' (t' i)).2.differentiableAt ((hu.hol U' (t' i)).1.mem_nhds o)).hasFDerivAt⟩
  obtain ⟨N, hN⟩ := l₁
  obtain ⟨N', hN'⟩ := l₂
  obtain ⟨P, hP⟩ := s.exists_equiv
  obtain ⟨P', hP'⟩ := w.exists_equiv
  rw [← hP] at q
  rw [← hP, ← hP'] at hN hN'
  have iv : ∀ a, N' *ᵥ N *ᵥ P a = P a := fun a => denseRange_re.induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← hN, ← hN', i]
  have pl : ∀ m : n ⊕ n → ℤ, (fromCols W 1 *ᵥ fun j => (m j : ℂ)) =
      P' (lat (m ∘ Sum.inl, m ∘ Sum.inr)) := fun m => by
    rw [fromCols_mulVec, one_mulVec, hP', AnalyticThetaSeries.K.per]
    congr 1
  have z0 : ∀ b, j (re b) = 0 ↔ ψ b ∈ ThetaAlgebraization.IntegralVectors₂ _ := fun b => by
    rw [← p, map_eq_zero_iff _ (ptMap_injective A e rfl), k]
  refine ⟨N * (N₀⁻¹ * LinearMap.toMatrix' L), fun z => ?_⟩
  obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
  have := q a
  rw [ha, mulVec_mulVec, mul_nonsing_inv _ N0.isUnit, one_mulVec] at this
  rw [hL, ← this, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← ha]
  refine ⟨fun o => ?_, fun ⟨m, o⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := exists_re_eq_of_nsmul_mem_standardLattice one_ne_zero (x := a) (by simpa using k₁ o)
    obtain ⟨m, o⟩ := WAll.re_lat.1 ((z0 b).1 o)
    exact ⟨Sum.elim m.1 m.2, by rw [pl, ← hN, o]; rfl⟩
  · obtain ⟨b, r⟩ := WAll.re_rat (ThetaTorsionValues.rat_lat (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r] at o
    obtain rfl : a = re (χ b) := P.injective (by rw [hN', ← o, iv])
    rw [← hN] at o
    exact (z0 _).2 (WAll.re_lat.2 ⟨_, (P'.injective o).trans r⟩)

end ThetaUniformization.UniformizationLemmas

end
