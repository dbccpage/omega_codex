module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.SiegelLemmaRelation
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Twist
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.ExpansionFrame
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Relations

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem card_siegelIndex_eq_relDim (g : ℕ) : Fintype.card (SiegelIndex g) = relDim g := by
  rw [relDim, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private def scaleNone {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) : MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial m (c ^ m none * P.coeff m)

private theorem coeff_scaleNone {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) (m : Option σ →₀ ℕ) :
    (scaleNone c P).coeff m = c ^ m none * P.coeff m := by
  classical
  rw [scaleNone, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, mul_zero]

private theorem aeval_scaleNone {σ : Type} [Fintype σ] (c : ℤ) (P : MvPolynomial (Option σ) ℤ)
    (z : Option σ → ℂ) :
    aeval z (scaleNone c P) = aeval (fun o => Option.elim o ((c : ℂ) * z none) fun i => z (some i)) P := by
  conv_rhs => rw [P.as_sum]
  rw [scaleNone, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_option, Fintype.prod_option]
  simp only [Option.elim_none, Option.elim_some, algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow,
    mul_pow]
  ring

private theorem le_totalDegree_of_mem_support {σ : Type} {P : MvPolynomial σ ℤ} {a : σ →₀ ℕ}
    (ha : a ∈ P.support) (s : σ) : a s ≤ P.totalDegree :=
  (Finsupp.le_degree s a).trans (le_totalDegree ha)

theorem formRelated_of_generator (hM : 0 < M) {k H E C δ : ℕ} (hvan : SlopeVanishing g M C) (hC : 1 ≤ C)
    (hk : 1 ≤ k) (hH : 2 ^ g ≤ H) (hδ : 0 < δ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) (U : BaseRing g)
    (V : TwistKey g M → BaseRing g) (hU : U ∈ modularRing g M)
    (hUapp : ∀ x : baseOpen g, U.1 x = x.1 none ^ k * u (baseMatrix x.1))
    (hV : ∀ Γ : ThetaSymmetry g M, Γ.pullback (V Γ.typeKey) = (δ : ℂ) • U)
    (hQuadraticExpSeries : ∀ κ, IntSeries M k H E (V κ)) : FormRelated (formSize g M k H E C δ) M k u := by
  classical
  intro f
  let X : Option (Option (SiegelIndex g)) → BaseRing g :=
    fun o => Option.elim o ((δ : ℂ) • U) fun i => thetaNull M (f i)
  let Y : TwistKey g M → Option (Option (SiegelIndex g)) → BaseRing g :=
    fun κ o => Option.elim o (V κ) fun i => twistTheta κ (f i)
  let w : Option (Option (SiegelIndex g)) → ℕ := fun o => Option.elim o k fun _ => 1
  have hcard : Fintype.card (Option (Option (SiegelIndex g))) = relDim g + 2 := by
    rw [Fintype.card_option, Fintype.card_option, card_siegelIndex_eq_relDim]
  have hX : ∀ o, X o ∈ modularRing g M ∧ IsFormOfDegree (w o) (X o) := by
    rintro (_ | i)
    · refine ⟨?_, IsFormOfDegree.smul ⟨u, hUapp⟩ _⟩
      change (δ : ℂ) • U ∈ modularRing g M
      rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem hU δ
    · exact ⟨thetaNull_mem_modularRing M (f i), isFormOfDegree_thetaNull M (f i)⟩
  have hY : ∀ (Γ : ThetaSymmetry g M) o, Γ.pullback (Y Γ.typeKey o) = X o := by
    rintro Γ (_ | i)
    · exact hV Γ
    · exact pullback_twistTheta hM Γ (f i)
  have hser : ∀ κ o, IntSeries M (w o) H E (Y κ o) := by
    rintro κ (_ | i)
    · exact hQuadraticExpSeries κ
    · exact ((intSeries_thetaNull hM (κ.1 (f i))).mono hH (Nat.zero_le E)).levelRoot_pow_smul hM _
  have hw : ∀ o, 1 ≤ w o ∧ w o ≤ k := by
    rintro (_ | _)
    · exact ⟨hk, le_rfl⟩
    · exact ⟨le_rfl, hk⟩
  obtain ⟨P, hP0, hPdeg, hPsum, hPX⟩ := exists_relation_of_twists hM X Y w (some none) hcard.ge rfl hw
    (Nat.one_le_two_pow.trans hH) hC hX hY hser hvan
  rw [hcard] at hPdeg hPsum
  have hδz : (δ : ℤ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hsub : (scaleNone (δ : ℤ) P).support ⊆ P.support := fun m hm => by
    rw [mem_support_iff, coeff_scaleNone] at hm
    exact mem_support_iff.mpr (right_ne_zero_of_mul hm)
  refine ⟨scaleNone (δ : ℤ) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp hP0
    intro h
    have h' := congrArg (fun q => q.coeff m) h
    rw [coeff_scaleNone] at h'
    have h'' : (δ : ℤ) ^ m none * P.coeff m = 0 := h'
    exact hm ((mul_eq_zero.mp h'').resolve_left (pow_ne_zero _ hδz))
  · refine ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)).trans
      (hPdeg.trans (Nat.le_add_right _ _))
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    calc ∑ a ∈ (scaleNone (δ : ℤ) P).support, ((scaleNone (δ : ℤ) P).coeff a).natAbs
        ≤ ∑ a ∈ P.support, ((scaleNone (δ : ℤ) P).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ a ∈ P.support, δ ^ a none * (P.coeff a).natAbs := by
          simp only [coeff_scaleNone, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      _ ≤ ∑ a ∈ P.support, δ ^ systemWeight g M (relDim g + 2) k C * (P.coeff a).natAbs :=
          Finset.sum_le_sum fun a ha => Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right hδ ((le_totalDegree_of_mem_support ha none).trans hPdeg))
      _ = δ ^ systemWeight g M (relDim g + 2) k C * ∑ a ∈ P.support, (P.coeff a).natAbs :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ δ ^ systemWeight g M (relDim g + 2) k C * systemHeight g M (relDim g + 2) k H E C :=
          Nat.mul_le_mul_left _ hPsum
      _ ≤ formSize g M k H E C δ := by
          rw [formSize, mul_comm]
          exact Nat.le_add_left _ _
  · rintro ⟨μ, τ⟩ hτ
    obtain ⟨x, hxτ, hxμ⟩ := exists_baseOpen hτ μ
    have hval : aeval (fun o => (X o).1 x) P = 0 := by
      have h := comp_aeval_apply (f := X) ((AbcNumberFields.Preliminaries₃.smoothRing.value x).restrictScalars ℤ) P
      rw [hPX, map_zero] at h
      exact h.symm
    rw [aeval_scaleNone]
    refine (congrArg (fun z => aeval z P) (funext fun o => ?_)).trans hval
    rcases o with _ | i
    · change ((δ : ℤ) : ℂ) * (μ ^ k * u τ) = AbcNumberFields.Preliminaries₃.smoothRing.value x ((δ : ℂ) • U)
      rw [map_smul, smul_eq_mul]
      change _ = _ * U.1 x
      rw [hUapp, hxτ, hxμ, Int.cast_natCast]
    · change μ * thetaConstant M τ (f i) = (thetaNull M (f i)).1 x
      rw [thetaNull_apply, hxτ, hxμ]

end AbcNumberFields.ThetaHeights.Relations
