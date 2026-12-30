import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open IsLocalRing

theorem isAdicComplete_of_compact_noetherian_local (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [CompactSpace A] [T2Space A] : IsAdicComplete (maximalIdeal A) A := by
  have hc : ∀ I : Ideal A, IsCompact (I : Set A) := fun I => Submodule.isCompact_of_fg (IsNoetherian.noetherian I)
  refine { toIsHausdorff := inferInstance, prec' := fun f hf => ?_ }
  let t : ℕ → Set A := fun n => {x | f n - x ∈ maximalIdeal A ^ n}
  have cl : ∀ n, IsClosed (t n) := fun n => (hc _).isClosed.preimage (continuous_const.sub continuous_id)
  obtain ⟨L, hL⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t (fun n x hx => by
    have h1 := hf (Nat.le_succ n)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
    have h2 : f (n + 1) - x ∈ maximalIdeal A ^ n := Ideal.pow_le_pow_right (Nat.le_succ n) hx
    have := add_mem h1 h2
    simpa [t] using this) (fun n => ⟨f n, by simp [t]⟩) (cl 0).isCompact cl
  refine ⟨L, fun n => ?_⟩
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  exact Set.mem_iInter.1 hL n

theorem powerSeries_prime_of_irreducible_of_map_residue_ne_zero {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [UniqueFactorizationMonoid A] [IsAdicComplete (maximalIdeal A) A]
    (g : PowerSeries A) (hg : g.map (residue A) ≠ 0) (hi : Irreducible g) : Prime g := by
  obtain ⟨f, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hg
  have hf : Irreducible (f : PowerSeries A) := by
    have : Associated (f : PowerSeries A) g := ⟨H.isUnit.unit, by simpa using H.eq_mul.symm⟩
    exact this.irreducible_iff.2 hi
  have key : ∀ a b : Polynomial A, a.Monic → a * b = f → IsUnit (a : PowerSeries A) → a = 1 := by
    intro a b ha hab hu
    have h1 : a.map (residue A) ∣ Polynomial.X ^ f.natDegree := by
      have := H.isDistinguishedAt.map_eq_X_pow
      rw [← show f.map (residue A) = Polynomial.X ^ f.natDegree from this, ← hab, Polynomial.map_mul]
      exact dvd_mul_right _ _
    have h2 : ¬ Polynomial.X ∣ a.map (residue A) := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_map]
      have : IsUnit (a.coeff 0) := by simpa using PowerSeries.isUnit_iff_constantCoeff.1 hu
      exact (this.map (residue A)).ne_zero
    have h3 : IsCoprime (Polynomial.X ^ f.natDegree) (a.map (residue A)) :=
      ((Polynomial.irreducible_X.coprime_iff_not_dvd).2 h2).pow_left
    have h4 := Polynomial.natDegree_eq_zero_of_isUnit (h3.isUnit_of_dvd' h1 dvd_rfl)
    rw [ha.natDegree_map] at h4
    exact Polynomial.eq_one_of_monic_natDegree_zero ha h4
  have hm := H.isDistinguishedAt.monic
  have hf' : Irreducible f := by
    have h1 : f ≠ 1 := fun e => hf.not_isUnit (by simp [e])
    refine (Polynomial.irreducible_of_monic hm h1).2 fun a b ha hb hab => ?_
    rcases hf.isUnit_or_isUnit (a := a) (b := b) (by rw [← hab]; simp) with u | u
    · exact .inl (key a b ha hab u)
    · exact .inr (key b a hb (by rw [mul_comm, hab]) u)
  have hp := (Ideal.span_singleton_prime hf'.ne_zero).2 hf'.prime
  have : IsDomain (PowerSeries A ⧸ Ideal.span {g}) := H.algEquivQuotient.symm.toMulEquiv.isDomain
  exact (Ideal.span_singleton_prime hi.ne_zero).1 ((Ideal.Quotient.isDomain_iff_prime _).1 this)

theorem mvPowerSeries_prime_of_irreducible_of_map_residue_eq_zero {o σ : Type} [CommRing o] [IsDomain o] [IsDiscreteValuationRing o] (g : MvPowerSeries σ o)
    (hg : MvPowerSeries.map (residue o) g = 0) (hi : Irreducible g) : Prime g := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible o
  have hk : RingHom.ker (MvPowerSeries.map (σ := σ) (residue o)) = Ideal.span {MvPowerSeries.C π} := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro h
      have : ∀ e, ∃ c, MvPowerSeries.coeff e f = π * c := fun e => by
        have := congrArg (MvPowerSeries.coeff e) h
        rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_zero, residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at this
        exact this
      choose c hc using this
      refine ⟨c, MvPowerSeries.ext fun e => ?_⟩
      exact (hc e).trans (MvPowerSeries.coeff_C_mul e (show MvPowerSeries σ o from c) π).symm
    · rintro ⟨c, rfl⟩
      have : residue o π = 0 := (residue_eq_zero_iff _).2 hπ.not_isUnit
      simp [this]
  have h0 : (MvPowerSeries.C π : MvPowerSeries σ o) ≠ 0 := fun e => hπ.ne_zero (by simpa using congrArg MvPowerSeries.constantCoeff e)
  have : IsDomain (MvPowerSeries σ (ResidueField o)) := NoZeroDivisors.to_isDomain _
  have hp : Prime (MvPowerSeries.C π : MvPowerSeries σ o) := (Ideal.span_singleton_prime h0).1 (hk ▸ RingHom.ker_isPrime _)
  have hd : MvPowerSeries.C π ∣ g := by rw [← Ideal.mem_span_singleton, ← hk]; exact hg
  exact (hp.irreducible.associated_of_dvd hi hd).prime hp

theorem exists_weights_unique_minimizer₂ {d : ℕ} (s : Finset (Fin d)) : ∀ S : Set (Fin (d + 1) →₀ ℕ), S.Nonempty → ∃ w : Fin d → ℕ, (∀ i, 0 < w i) ∧ ∃ α ∈ S, ∀ β ∈ S,
    β 0 + ∑ i ∈ s, w i * β i.succ ≤ α 0 + ∑ i ∈ s, w i * α i.succ → β 0 = α 0 ∧ ∀ i ∈ s, β i.succ = α i.succ := by
  induction s using Finset.induction_on with
  | empty =>
    intro S hS
    refine ⟨fun _ => 1, fun _ => one_pos, Function.argminOn (fun β => β 0) S hS, Function.argminOn_mem _ _ _, fun β hβ h => ⟨?_, by simp⟩⟩
    have := Function.argminOn_le (fun β : Fin (d + 1) →₀ ℕ => β 0) S hβ
    simp only [Finset.sum_empty, add_zero] at h
    exact le_antisymm h this
  | insert j s hj ih =>
    intro S hS
    obtain ⟨γ, hγ, hm⟩ : ∃ γ ∈ S, ∀ β ∈ S, γ j.succ ≤ β j.succ :=
      ⟨Function.argminOn (fun β => β j.succ) S hS, Function.argminOn_mem _ _ _, fun β hβ => Function.argminOn_le (fun β : Fin (d + 1) →₀ ℕ => β j.succ) S hβ⟩
    obtain ⟨w, hw, α, ⟨hα, ha⟩, H⟩ := ih {β ∈ S | β j.succ = γ j.succ} ⟨γ, hγ, rfl⟩
    set W := α 0 + ∑ i ∈ s, w i * α i.succ + 1 with hW
    refine ⟨Function.update w j W, fun i => ?_, α, hα, fun β hβ h => ?_⟩
    · by_cases e : i = j
      · subst e; simp [hW]
      · simp [e, hw]
    have e : ∀ β : Fin (d + 1) →₀ ℕ, ∑ i ∈ insert j s, Function.update w j W i * β i.succ = W * β j.succ + ∑ i ∈ s, w i * β i.succ := fun β => by
      rw [Finset.sum_insert hj, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
    rw [e, e] at h
    have hb : β j.succ = γ j.succ := by
      refine le_antisymm (not_lt.1 fun l => ?_) (hm β hβ)
      have : W * (α j.succ + 1) ≤ W * β j.succ := Nat.mul_le_mul_left _ (by omega)
      rw [mul_add] at this
      omega
    obtain ⟨h1, h2⟩ := H β ⟨hβ, hb⟩ (by rw [hb, ← ha] at h; omega)
    refine ⟨h1, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [hb, ha]
    · exact h2 i hi

section
open MvPowerSeries
variable {o : Type} [CommRing o] {d : ℕ} (w : Fin d → ℕ)
def shearSubst (c : o) : Fin (d + 1) → MvPowerSeries (Fin (d + 1)) o := Fin.cases (X 0) fun i => X i.succ + C c * X 0 ^ w i
variable (hw : ∀ i, 0 < w i)
include hw
theorem hasSubst_shearSubst (c : o) : HasSubst (shearSubst w c) := hasSubst_of_constantCoeff_zero fun i => by
  induction i using Fin.cases with
  | zero => simp [shearSubst]
  | succ i => simp [shearSubst, (hw i).ne']

theorem shearSubst_comp_of_add_eq_zero (c c' : o) (h : c + c' = 0) (f : MvPowerSeries (Fin (d + 1)) o) : substAlgHom (R := o) (hasSubst_shearSubst w hw c) (substAlgHom (R := o) (hasSubst_shearSubst w hw c') f) = f := by
  rw [substAlgHom_apply, substAlgHom_apply, subst_comp_subst_apply (hasSubst_shearSubst w hw c') (hasSubst_shearSubst w hw c)]
  have : (fun s => subst (shearSubst w c) (shearSubst w c' s)) = X := by
    funext i
    rw [← substAlgHom_apply (hasSubst_shearSubst w hw c)]
    induction i using Fin.cases with
    | zero => simp only [shearSubst, Fin.cases_zero, substAlgHom_X]
    | succ i =>
      have : substAlgHom (R := o) (hasSubst_shearSubst w hw c) (C c') = C c' := (substAlgHom (R := o) (hasSubst_shearSubst w hw c)).commutes c'
      rw [show shearSubst w c' i.succ = X i.succ + C c' * X 0 ^ w i from rfl, map_add, map_mul, map_pow, substAlgHom_X, substAlgHom_X, this]
      simp only [shearSubst, Fin.cases_zero, Fin.cases_succ]
      rw [add_assoc, ← add_mul, ← map_add, h]; simp
  rw [this, subst_self, id]

def shearMulEquiv : MvPowerSeries (Fin (d + 1)) o ≃* MvPowerSeries (Fin (d + 1)) o :=
  { toFun := substAlgHom (R := o) (hasSubst_shearSubst w hw (1 : o)), invFun := substAlgHom (R := o) (hasSubst_shearSubst w hw (-1 : o))
    left_inv := shearSubst_comp_of_add_eq_zero w hw _ _ (by simp), right_inv := shearSubst_comp_of_add_eq_zero w hw _ _ (by simp), map_mul' := map_mul _ }
end

theorem coeff_cons_prod_shearSubst_pow {o : Type} [CommRing o] {d : ℕ} (w : Fin d → ℕ) (β : Fin (d + 1) →₀ ℕ) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.cons n 0) (β.prod fun s e => shearSubst w (1 : o) s ^ e) = if n = β 0 + ∑ i, w i * β i.succ then 1 else 0 := by
  let ψ : MvPowerSeries (Fin (d + 1)) o →+* PowerSeries o :=
    (PowerSeries.map MvPowerSeries.constantCoeff).comp (MvPowerSeries.finSuccEquiv o d).toRingEquiv.toRingHom
  have h : ∀ F, MvPowerSeries.coeff (Finsupp.cons n 0) F = PowerSeries.coeff n (ψ F) := fun F => by
    rw [← MvPowerSeries.coeff_coeff_finSuccEquiv]; simp [ψ]
  have h0 : ψ (shearSubst w 1 0) = PowerSeries.X := by simp [ψ, shearSubst]
  have h1 : ∀ i, ψ (shearSubst w 1 i.succ) = PowerSeries.X ^ w i := fun i => by simp [ψ, shearSubst]
  rw [h, Finsupp.prod_fintype _ _ (by simp), map_prod, Fin.prod_univ_succ]
  simp only [map_pow, h0, h1, ← pow_mul, Finset.prod_pow_eq_pow_sum, ← pow_add, PowerSeries.coeff_X_pow]

theorem exists_mulEquiv_map_residue_ne_zero {o : Type} [CommRing o] [IsLocalRing o] {d : ℕ} (g : MvPowerSeries (Fin (d + 1)) o) (hg : MvPowerSeries.map (residue o) g ≠ 0) :
    ∃ e : MvPowerSeries (Fin (d + 1)) o ≃* PowerSeries (MvPowerSeries (Fin d) o), (e g).map (residue _) ≠ 0 := by
  obtain ⟨w, hw, α, hα, H⟩ := exists_weights_unique_minimizer₂ (d := d) Finset.univ {β | residue o (MvPowerSeries.coeff β g) ≠ 0} (by
    by_contra h
    refine hg (MvPowerSeries.ext fun β => ?_)
    by_contra h'
    exact h ⟨β, by simpa using h'⟩)
  refine ⟨(shearMulEquiv w hw).trans (MvPowerSeries.finSuccEquiv o d).toMulEquiv, fun h => ?_⟩
  have h1 := congrArg (PowerSeries.coeff (α 0 + ∑ i, w i * α i.succ)) h
  rw [PowerSeries.coeff_map, LinearMap.map_zero, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff] at h1
  apply h1
  rw [← residue_ne_zero_iff_isUnit, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change residue o (MvPowerSeries.coeff 0 (PowerSeries.coeff _ (MvPowerSeries.finSuccEquiv o d (MvPowerSeries.substAlgHom (R := o) (hasSubst_shearSubst w hw (1 : o)) g)))) ≠ 0
  rw [MvPowerSeries.coeff_coeff_finSuccEquiv, MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst (hasSubst_shearSubst w hw 1),
    map_finsum _ (MvPowerSeries.coeff_subst_finite (hasSubst_shearSubst w hw 1) g _), finsum_eq_single _ α]
  · rw [coeff_cons_prod_shearSubst_pow, if_pos rfl]; simpa using hα
  · intro β hβ
    rw [coeff_cons_prod_shearSubst_pow]
    split_ifs with e
    · by_contra h'
      obtain ⟨h2, h3⟩ := H β (by simpa using h') e.ge
      exact hβ (Finsupp.ext fun i => Fin.cases h2 (fun i => h3 i (Finset.mem_univ _)) i)
    · simp

open scoped MvPowerSeries.WithPiTopology in
theorem mvPowerSeries_uniqueFactorizationMonoid (o : Type) [CommRing o] [IsDomain o] [IsDiscreteValuationRing o] [TopologicalSpace o] [IsTopologicalRing o] [CompactSpace o] [T2Space o] (d : ℕ) :
    UniqueFactorizationMonoid (MvPowerSeries (Fin d) o) := by
  induction d with
  | zero => exact (MvPowerSeries.isEmptyEquiv (Fin 0) o).toMulEquiv.symm.uniqueFactorizationMonoid inferInstance
  | succ d ih =>
    have : CompactSpace (MvPowerSeries (Fin d) o) := Pi.compactSpace
    have : IsDomain (MvPowerSeries (Fin d) o) := NoZeroDivisors.to_isDomain _
    have : IsDomain (MvPowerSeries (Fin (d + 1)) o) := NoZeroDivisors.to_isDomain _
    have := isAdicComplete_of_compact_noetherian_local (MvPowerSeries (Fin d) o)
    refine { toWellFounded := IsNoetherianRing.wfDvdMonoid, irreducible_iff_prime := fun {g} => ⟨fun hi => ?_, Prime.irreducible⟩ }
    by_cases hg : MvPowerSeries.map (residue o) g = 0
    · exact mvPowerSeries_prime_of_irreducible_of_map_residue_eq_zero g hg hi
    obtain ⟨e, he⟩ := exists_mulEquiv_map_residue_ne_zero g hg
    exact (MulEquiv.prime_iff e).1 (powerSeries_prime_of_irreducible_of_map_residue_ne_zero _ he ((MulEquiv.irreducible_iff e).2 hi))

theorem powerSeriesUniqueFactorization_of_hypothesis (r0 : R0) : PowerSeriesUniqueFactorization := fun p _ o d ho => by
  obtain ⟨h1, h2, -⟩ := r0.2 p o d ho
  exact mvPowerSeries_uniqueFactorizationMonoid o d
end ProPGrothendieck.MarkedExtensions₂.B
