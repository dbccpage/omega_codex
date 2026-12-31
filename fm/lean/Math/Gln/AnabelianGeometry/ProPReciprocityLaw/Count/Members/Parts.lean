import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Members.Eigenbasis
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Members.Galois
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Reduction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Members
open Filter Matrix Module Polynomial Family Motives

theorem aeval_mem_span {g : ℕ} {Ω : Mat g ℂ} {φ} (hφ : IsHom Ω Ω φ) (Q : ℂ[X]) :
    aeval (φ.map (Int.cast : ℤ → ℂ)) Q ∈
      Submodule.span ℂ ((Matrix.map · (Int.cast : ℤ → ℂ)) '' {φ | IsHom Ω Ω φ}) := by
  have pow (n : ℕ) : IsHom Ω Ω (φ ^ n) := by
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih => exact pow_succ φ n ▸ isHom_mul ih hφ
  rw [aeval_eq_sum_range]
  exact sum_mem fun n _ => Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨_, pow n, map_pow (Int.castRingHom ℂ).mapMatrix φ n⟩

variable {p r : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]}

section summand
variable {V : Type} [AddCommGroup V] [Module (PadicAlgCl p) V] {S : Set (PadicAlgCl p)}
  {R : (PadicAlgCl p ≃+* PadicAlgCl p) → End (PadicAlgCl p) V} (A : Part (embedding ι) S R)

theorem isVarietyOver : IsVarietyOver (embedding ι '' S) A.Ω := ⟨A.isPeriodMatrix, A.isDefinedOver⟩

theorem aeval_eigenvalue [Nontrivial V] :
    aeval A.eigenvalue (minpoly ℚ (A.φ.map (Int.cast : ℤ → ℚ))) = 0 :=
  (exists_ne (0 : V)).elim fun v hv =>
    aeval_minpoly_eq_zero ((map_ne_zero_iff _ A.injective).2 hv) ((A.mem_range _).1 ⟨v, rfl⟩)

variable (E : Eigenbasis A.φ A.eigenvalue r)

theorem exists_coordinates :
    ∃ e : V ≃ₗ[PadicAlgCl p] Fin r → PadicAlgCl p, ∀ v, E.incl *ᵥ e v = A.incl v := by
  have split (x) : E.proj *ᵥ (E.incl *ᵥ x) = x := by rw [mulVec_mulVec, E.proj_mul_incl, one_mulVec]
  have range (x) := (A.mem_range x).trans (E.mulVec_eq_smul_iff x)
  have eq (v) : E.incl *ᵥ (E.proj *ᵥ A.incl v) = A.incl v := by
    obtain ⟨x, hx⟩ := (range _).1 ⟨v, rfl⟩
    rw [← hx, split]
  refine ⟨.ofBijective (E.proj.mulVecLin ∘ₗ A.incl) ⟨fun v w h => A.injective ?_, fun x => ?_⟩, eq⟩
  · exact (eq v).symm.trans ((congrArg _ h).trans (eq w))
  · obtain ⟨v, hv⟩ := (range _).2 ⟨x, rfl⟩
    exact ⟨v, (congrArg (E.proj *ᵥ ·) hv).trans (split x)⟩

variable (algebraic : (∀ a b, IsAlgebraic ℚ (E.incl a b)) ∧ ∀ a b, IsAlgebraic ℚ (E.proj a b))

def summand : Summand A.Ω r where
  __ := E.map (embedding ι)
  mem_span := (E.map (embedding ι)).exists_polynomial.elim fun Q hQ => hQ.2 ▸ aeval_mem_span A.isHom Q
  isAlgebraic_incl a b := (algebraic.1 a b).algHom (embedding ι).toRatAlgHom
  isAlgebraic_proj a b := (algebraic.2 a b).algHom (embedding ι).toRatAlgHom

theorem block_summand (γ : Mat (A.g + A.g) ℤ_[p]) :
    (summand A E algebraic).block ι γ = (E.proj * extend γ * E.incl).map (algebraMap _ ℂ_[p]) := by
  rw [Matrix.map_mul, Matrix.map_mul, Summand.block]
  congr 1
  · congr 1
    exact Matrix.ext fun _ _ => apply_embedding ι _
  · exact Matrix.ext fun _ _ => apply_embedding ι _

theorem exists_isInflation (facts : TateFacts) (odd : p ≠ 2) : ∃ b : Basis (Fin r) (PadicAlgCl p) V,
    IsInflation ι ((summand A E algebraic).rep ι) fun σ => LinearMap.toMatrix b b (R σ) := by
  obtain ⟨e, he⟩ := exists_coordinates A E
  obtain ⟨⟨U, hU, unique⟩, -⟩ := facts p _ _ _ odd (isVarietyOver A)
  have le : algebraicOver (embedding ι '' S) ⊆ Set.range (embedding ι) := fun _ =>
    Reduction.mem_fieldRange_of_isAlgebraic _ (Set.image_subset_range _ S)
  refine ⟨.ofEquivFun e, ?_⟩
  filter_upwards [A.equivariant, eventually_of_fixing le (q := (· ∈ U)) hU] with σ acts near σ' above
  obtain ⟨γ, hγ, acts⟩ := acts σ' above
  rw [Summand.rep, ← ((unique σ' (near σ' above)).1 γ).1 hγ, block_summand]
  refine congrArg (Matrix.map · _) (ext_iff_mulVec.2 (e.surjective.forall.2 fun v => ?_))
  rw [← mulVec_mulVec, he, ← mulVec_mulVec, ← acts, ← he, mulVec_mulVec, E.proj_mul_incl, one_mulVec]
  exact (LinearMap.toMatrix_mulVec_repr (.ofEquivFun e) (.ofEquivFun e) (R σ) v).symm

theorem isCyclotomic_summand [Nontrivial V] (prym : A.IsOfPrymType) :
    (summand A E algebraic).IsCyclotomic p := by
  obtain ⟨a, N, ha, hN, root, -⟩ := prym
  have eq : N * embedding ι (A.eigenvalue / N) = embedding ι A.eigenvalue := by
    simp [mul_div_cancel₀, hN.ne']
  refine ⟨A.φ, a, N, _, ha, hN, A.isHom, root.map_of_injective (embedding ι).injective, ?_, ?_⟩
  · have := aeval_eq_zero_of_root A.irreducible (aeval_eigenvalue A) (algebraMap ℚ ℂ)
      (Q := (cyclotomic (p ^ a) ℚ).comp (C (N : ℚ)⁻¹ * X)) (by
        rw [aeval_comp, ← eval_map_algebraMap, map_cyclotomic]
        simpa [div_eq_inv_mul] using root.isRoot_cyclotomic (NeZero.pos _))
    rwa [Polynomial.map_comp, map_cyclotomic, aeval_comp, Polynomial.map_mul, map_C, map_X,
      ← smul_eq_C_mul, _root_.map_smul, aeval_X, map_inv₀, map_natCast] at this
  · rw [eq]
    exact ⟨(E.map (embedding ι)).proj_mul, (E.map (embedding ι)).mulVec_eq_smul_iff⟩

theorem hasBothWeights_summand (prym : A.IsOfPrymType) : (summand A E algebraic).HasBothWeights := by
  obtain ⟨a, N, -, hN, root, lie⟩ := prym
  intro c zero
  obtain ⟨x, hx, ne⟩ := lie _ ((root.map_of_injective (embedding ι).injective).map_of_injective c.injective)
  obtain ⟨v, rfl⟩ := (((E.map (embedding ι)).map c.toRingHom).mulVec_eq_smul_iff x).1
    (by simpa [mul_div_cancel₀, hN.ne'] using hx)
  exact ne ((mulVec_mulVec ..).trans ((congrArg (· *ᵥ v) zero).trans (zero_mulVec v)))

theorem exists_summand (facts : TateFacts) (odd : p ≠ 2) [Nontrivial V]
    (rank : finrank (PadicAlgCl p) V = r) : ∃ (T : Summand A.Ω r) (b : Basis (Fin r) (PadicAlgCl p) V),
      (IsInflation ι (T.rep ι) fun σ => LinearMap.toMatrix b b (R σ)) ∧
      (A.IsOfPrymType → T.IsCyclotomic p ∧ T.HasBothWeights) := by
  obtain ⟨n, E, algebraic⟩ := exists_eigenbasis_isAlgebraic A.irreducible (aeval_eigenvalue A)
  obtain ⟨b, hb⟩ := exists_isInflation A E algebraic facts odd
  obtain rfl : n = r := by simpa [finrank_eq_card_basis b] using rank
  exact ⟨_, b, hb, fun h => ⟨isCyclotomic_summand A E _ h, hasBothWeights_summand A E _ h⟩⟩

end summand

theorem parts_agree (count : LocalMapsAreGlobal ι) (facts : TateFacts)
    (reduction : Reduction.PartsHaveGoodReduction) (odd : p ≠ 2) (hr : 2 ≤ r)
    {S : Finset (PadicAlgCl p)} {τ : Gal(PadicAlgCl p/ℚ_[p])} (inertial : Density.IsInertial τ.toRingEquiv)
    (fixes : ∀ c ∈ S, τ c = c) : ∃ e : ℕ, ∀ (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V]
      (R W : (PadicAlgCl p ≃+* PadicAlgCl p) → End (PadicAlgCl p) V) (B : Part (embedding ι) S R),
      Part (embedding ι) ∅ W → finrank (PadicAlgCl p) V = r → B.IsOfPrymType → R =ᶠ[localGalois p] W →
      (∀ s ∈ localGalois p, Submodule.span (PadicAlgCl p) (R '' s) = ⊤) →
      (∀ s ∈ localGalois p, Submodule.span (PadicAlgCl p) (W '' s) = ⊤) →
      (∀ b : Basis (Fin r) (PadicAlgCl p) V, letI ρ σ := LinearMap.toMatrix b b (R σ)
        IsFull (localGalois p) ρ ∧
          ∀ i ∈ Set.Ioc 0 e, ¬IsLinked (localGalois p) ρ (shift τ.toRingEquiv i ρ)) →
      ∀ᶠ σ in globalGalois _, ∃ c : PadicAlgCl p, W σ = c • R σ := by
  obtain ⟨e, count⟩ := count r S.card hr
  refine ⟨e, fun V _ _ R W B A rank prym eq spanR spanW dense => ?_⟩
  have : Nontrivial V := nontrivial_of_finrank_pos (R := PadicAlgCl p) (by omega)
  obtain ⟨R', b, hR, weights⟩ := exists_summand B facts odd rank
  obtain ⟨W', a, hW, -⟩ := exists_summand A facts odd rank
  obtain ⟨τ', isLocal, above⟩ := exists_isLocal ι τ
  have := a.invertibleToMatrix b
  obtain ⟨-, global⟩ := count _ _ A.Ω B.Ω W' R' τ' (S.image (embedding ι))
    ((a.toMatrix b).map (algebraMap _ ℂ_[p])) Finset.card_image_le
    (by simpa using isVarietyOver A) (by simpa using isVarietyOver B)
    (reduction p ι _ _ V W A odd (apply_embedding ι) (by omega) spanW)
    (reduction p ι _ _ V R B odd (apply_embedding ι) (by omega) spanR)
    (above.isInertial isLocal inertial)
    (Finset.forall_mem_image.2 fun c hc =>
      ⟨(isAlgebraic_iff_mem_range ι).2 ⟨c, rfl⟩, (above c).trans (congrArg _ (fixes c hc))⟩)
    (weights prym).1 (weights prym).2
    ⟨hR.isFull (dense b).1, fun i pos le h => (dense b).2 i ⟨pos, le⟩ (hR.isLinked (hR.shift above i) h)⟩
    ((isUnit_of_invertible (a.toMatrix b)).map (algebraMap (PadicAlgCl p) ℂ_[p]).mapMatrix)
    (hR.intertwines hW (eq.mono fun σ h => by simp [h]))
  filter_upwards [hR.eventually_eq_smul hW global] with σ ⟨c, hc⟩
  exact ⟨c, (LinearMap.toMatrix b a).injective (by simpa using hc)⟩

end MainClauses.AnabelianReciprocity.ProP.Count.Members
