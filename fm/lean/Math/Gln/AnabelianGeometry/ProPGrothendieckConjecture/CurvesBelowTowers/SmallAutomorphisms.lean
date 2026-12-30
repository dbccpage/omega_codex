import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SecondHomologyWeight.AutomorphismActionOnForm

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)

theorem torsion_padicInt_eq_one_of_toZMod_eq_one_of_pow_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (N : ℕ) (hN : N ≠ 0) :
    ∀ u : ℤ_[p], PadicInt.toZMod u = 1 → u ^ N = 1 → u = 1 := by
  have hp : p.Prime := Fact.out
  have key : ∀ q : ℕ, q.Prime → ∀ u : ℤ_[p], PadicInt.toZMod u = 1 → u ^ q = 1 → u = 1 := by
    intro q hq u hu h
    by_contra hne
    have hs : ∑ i ∈ Finset.range q, u ^ i = 0 := by
      have := geom_sum_mul u q
      rw [h, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
    by_cases hqp : q = p
    · subst hqp
      have hd : (q : ℤ_[q]) ∣ u - 1 := by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, hu,
          map_one, sub_self]
      obtain ⟨c, hc⟩ := hd
      have h2 := odd_sq_dvd_geom_sum₂_sub (R := ℤ_[q]) (a := 1) (b := c) (hp.odd_of_ne_two hp2)
      have e : (1 : ℤ_[q]) + q * c = u := by rw [← hc]; ring
      simp only [e, one_pow, mul_one, hs, zero_sub, dvd_neg] at h2
      have h3 : (q : ℤ_[q]) * q ∣ q * 1 := by rw [mul_one, ← sq]; exact h2
      have h4 := (mul_dvd_mul_iff_left (PadicInt.prime_p (p := q)).ne_zero).1 h3
      exact (PadicInt.prime_p (p := q)).not_isUnit (isUnit_of_dvd_one h4)
    · have := congrArg PadicInt.toZMod hs
      simp only [map_sum, map_pow, hu, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, map_zero] at this
      rw [ZMod.natCast_eq_zero_iff] at this
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 this).symm
  induction N using induction_on_primes with
  | zero => exact absurd rfl hN
  | one => intro u _ h; simpa using h
  | prime_mul q m hq ih =>
    intro u hu h
    refine ih (fun h0 => hN (by simp [h0])) u hu (key q hq _ (by rw [map_pow, hu, one_pow]) ?_)
    rw [← pow_mul, mul_comm, h]

theorem exists_algEquiv_restrict_algebraicClosure {K k E : Type} [Field K] [Field k] [IsAlgClosed k] [Field E] [Algebra K k] [Algebra.IsAlgebraic K k]
    (ι : k →+* E) (σ : E ≃+* E) (h : ∀ c : K, σ (ι (algebraMap K k c)) = ι (algebraMap K k c)) :
    ∃ σ0 : k ≃ₐ[K] k, ∀ c, ι (σ0 c) = σ (ι c) := by
  let : Algebra k E := ι.toAlgebra
  let : Algebra K E := (ι.comp (algebraMap K k)).toAlgebra
  have : IsScalarTower K k E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure K k := ⟨inferInstance, inferInstance⟩
  let s : E ≃ₐ[K] E := { σ with commutes' := h }
  exact ⟨s.restrictNormal k, fun c => s.restrictNormal_commutes k c⟩

theorem exists_finset_fixes_imp_fixes_intermediateField {F E : Type} [Field F] [Field E] [Algebra F E] (L : IntermediateField F E) [FiniteDimensional F L] :
    ∃ c : Finset E, ∀ σ : E ≃ₐ[F] E, (∀ x ∈ c, σ x = x) → ∀ x ∈ L, σ x = x := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := F) (M := L)
  refine ⟨s.image (↑), fun σ h x hx => ?_⟩
  have := LinearMap.ext_on (f := σ.toLinearMap ∘ₗ L.val.toLinearMap) (g := L.val.toLinearMap) hs
    (fun y hy => h _ (Finset.mem_image_of_mem _ hy))
  exact LinearMap.congr_fun this ⟨x, hx⟩

theorem exists_pow_algEquiv_fixes_finset {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (c : Finset E) (σ : E ≃ₐ[F] E) :
    ∃ N, N ≠ 0 ∧ ∀ x ∈ c, (σ ^ N) x = x := by
  have : FiniteDimensional F (adjoin F (c : Set E)) :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have ho := (adjoin F (c : Set E)).fixingSubgroup_isOpen
  have := Subgroup.quotient_finite_of_isOpen _ ho
  obtain ⟨n, h0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := (adjoin F (c : Set E)).fixingSubgroup)) σ
  exact ⟨n, h0.ne', fun x hx => (mem_fixingSubgroup_iff _ _).1 hn x (subset_adjoin _ _ hx)⟩

variable {p : ℕ} [Fact p.Prime] {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)}

theorem h2Action_pow {κ : MulAut Q} (hc : Continuous κ) {u : ℤ_[p]} (h : ActsOnSecondHomologyBy p a b κ u) (n : ℕ) : ActsOnSecondHomologyBy p a b (κ ^ n) (u ^ n) := by
  induction n with
  | zero => intro l m _ _; simp
  | succ n ih =>
    intro l m hl hm
    have := ih _ _ (OpenSubgroupsFreeSurfaceProP.H2.h2_hom_comp p hc hl) (OpenSubgroupsFreeSurfaceProP.H2.h2_hom_comp p hc hm)
    rw [h l m hl hm] at this
    rw [pow_succ' κ, pow_succ u, mul_assoc, ← this]
    rfl

theorem exists_finset_stabilizer_subset_of_isOpen (T : BranchedGaloisCover k Q) (W : Set Q) (hW : IsOpen W) (h1 : (1 : Q) ∈ W) :
    ∃ B : Finset T.KK, ∀ d, (∀ z ∈ B, T.af d z = z) → d ∈ W := by
  have hcl : ∀ z : T.KK, IsOpen {d : Q | T.af d z = z}ᶜ := fun z =>
    (Subgroup.isClosed_of_isOpen ((MulAction.stabilizer (RingAut T.KK) z).comap T.af) (T.lin.2 z)).isOpen_compl
  obtain ⟨B, hB⟩ := hW.isClosed_compl.isCompact.elim_finite_subcover _ hcl (by
    intro d hd
    by_contra hn
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_not] at hn
    have : d = 1 := T.inj (by ext z; simpa using hn z)
    exact hd (this ▸ h1))
  refine ⟨B, fun d hd => ?_⟩
  by_contra hn
  have := hB hn
  simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq] at this
  obtain ⟨z, hz, h⟩ := this
  exact h (hd z hz)

theorem smallLift_acts_on_form_by_unit_near_one (hS : SurfSys p ⊤ g a b) (T : BranchedGaloisCover k Q) :
    ∃ B : Finset T.KK, ∀ σ τ κ, T.LiesOverWithActionFixing σ τ κ B → ∀ u, ActsOnSecondHomologyBy p a b κ u → PadicInt.toZMod u = 1 := by
  classical
  obtain ⟨l, m, hl, hm, h1⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hS
  have cl : Continuous l := by simpa using hl.1
  have cm : Continuous m := by simpa using hm.1
  have z1 : ∀ f : Q → ℤ_[p], IsHom p ⊤ f → f 1 = 0 := fun f hf => by
    have := hf.2 1 trivial 1 trivial
    simpa using this
  obtain ⟨B, hB⟩ := exists_finset_stabilizer_subset_of_isOpen T {d | ‖l d‖ < 1 ∧ ‖m d‖ < 1}
    ((isOpen_lt cl.norm continuous_const).inter (isOpen_lt cm.norm continuous_const)) (by simp [z1 l hl, z1 m hm])
  refine ⟨B ∪ Finset.univ.biUnion fun i => B.image (T.af (a i)) ∪ B.image (T.af (b i)), fun σ τ κ hO u hu => ?_⟩
  have red : ∀ f : Q → ℤ_[p], IsHom p ⊤ f → ∀ x y, ‖f (x⁻¹ * y)‖ < 1 → PadicInt.toZMod (f y) = PadicInt.toZMod (f x) := by
    intro f hf x y h
    have e := hf.2 x trivial (x⁻¹ * y) trivial
    rw [mul_inv_cancel_left] at e
    have : PadicInt.toZMod (f (x⁻¹ * y)) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
      exact PadicInt.mem_nonunits.2 h
    rw [e, map_add, this, add_zero]
  have key : ∀ x : Q, (∀ z ∈ B, τ (T.af x z) = T.af x z) →
      PadicInt.toZMod (l (κ x)) = PadicInt.toZMod (l x) ∧ PadicInt.toZMod (m (κ x)) = PadicInt.toZMod (m x) := by
    intro x hx
    have := hB (x⁻¹ * κ x) fun z hz => by
      have e := hO.2.1 x z
      rw [hx z hz, hO.2.2 z (Finset.mem_union_left _ hz)] at e
      rw [map_mul, RingAut.mul_apply, ← e, ← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply]
    exact ⟨red l hl _ _ this.1, red m hm _ _ this.2⟩
  have ka := fun i => key (a i) fun z hz => hO.2.2 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
    ⟨i, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)⟩))
  have kb := fun i => key (b i) fun z hz => hO.2.2 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
    ⟨i, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)⟩))
  have e := hu l m hl hm
  rw [h1, mul_one] at e
  rw [← e, ← map_one (PadicInt.toZMod (p := p)), ← h1]
  simp only [SecondMomentModules.om, map_sum, map_sub, map_mul, ka, kb]
end ProPGrothendieck
