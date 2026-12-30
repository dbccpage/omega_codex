import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RankOneValuationStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.Assembly.KummerAndValuations

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup
theorem fixesPowerRootsOfUnity_commutator {l : ℕ} [Fact l.Prime] {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (g h : Ω ≃ₐ[F] Ω) : FixesPowerRootsOfUnity l ⇑(g * h * g⁻¹ * h⁻¹) := by
  have c : ∀ n z, z ^ l ^ n = 1 → g (h z) = h (g z) := fun n z e => by
    have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    obtain ⟨a, u⟩ := map_rootsOfUnity_eq_pow_self g (rootsOfUnity.mkOfPowEq z e)
    obtain ⟨b, v⟩ := map_rootsOfUnity_eq_pow_self h (rootsOfUnity.mkOfPowEq z e)
    simp only [rootsOfUnity.coe_mkOfPowEq] at u v
    rw [u, v, map_pow, map_pow, u, v, ← pow_mul, ← pow_mul, mul_comm]
  intro n z e
  have := c n (g⁻¹ (h⁻¹ z)) (by rw [← map_pow, ← map_pow, e, map_one, map_one])
  simp only [AlgEquiv.mul_apply, this]
  rw [← AlgEquiv.mul_apply g, mul_inv_cancel, AlgEquiv.one_apply, ← AlgEquiv.mul_apply h, mul_inv_cancel, AlgEquiv.one_apply]
theorem et_g {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k] [IsAlgClosure ℚ_[p] k] {n : ℕ} {B : Subgroup (k ≃ₐ[ℚ_[p]] k)} (sn : IsSubnormalUpToFiniteIndex n B) (ne : B ≠ ⊥) :
    ∃ g ∈ B, IsProLElement₂ p g ∧ FixesPowerRootsOfUnity p g ∧ g ≠ 1 := by
  have : MeasureValuedCocycles.Pf (k ≃ₐ[ℚ_[p]] k) := {}
  obtain ⟨-, C, V, a, b, d, g, u, h, v, w⟩ := k2_of kf_holds (k0_of k0a_holds) subnormalKummerSpanBound_holds p ℚ_[p] k (.inr ⟨.refl _⟩) n B sn ne
  obtain ⟨S, s1, -, s4, s5⟩ := exists_closed_proL_subgroup_sylow_lift (.id _) continuous_id b V (map_id C).ge b d
  obtain ⟨g', u', e⟩ := s5 g u
  obtain ⟨h', v', e'⟩ := s5 h v
  have m : g' * h' * g'⁻¹ * h'⁻¹ ∈ S := mul_mem (mul_mem (mul_mem u' v') (inv_mem u')) (inv_mem v')
  refine ⟨_, a (s1 m), s4 _ m, fixesPowerRootsOfUnity_commutator _ _, fun o => w ((QuotientGroup.eq_one_iff (N := V.toSubgroup) _).1 ?_)⟩
  have := congrArg (QuotientGroup.mk' V.toSubgroup) o
  simp only [MonoidHom.id_apply] at e e'
  simp only [map_mul, map_inv, map_one, e, e'] at this
  exact this
theorem et_lift {F A K : Type} [Field F] [CommRing A] [Field K] [Algebra F A] [Algebra F K] [IsAlgClosure F K] (φ ψ : A →ₐ[F] K) (h : ∀ x, φ x = 0 → ψ x = 0) :
    ∃ σ : K ≃ₐ[F] K, ∀ x, σ (φ x) = ψ x := by
  have := IsAlgClosure.isAlgClosed F (K := K)
  let E : IntermediateField F K := φ.range.toIntermediateField' (φ.range.isField_of_algebraic)
  let r : A →ₐ[F] E := φ.rangeRestrict
  have s : Function.Surjective r := φ.rangeRestrict_surjective
  let χ : E →ₐ[F] K := r.liftOfSurjective s ψ fun x o => h x (congrArg Subtype.val o)
  obtain ⟨σ, e⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := F) (L := E) (M := K) (E := K) χ
  refine ⟨.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ), fun x => ?_⟩
  exact (DFunLike.congr_fun e (r x)).trans (AlgHom.liftOfSurjective_apply _ _ _ _ _)
theorem et_ext {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [CharZero M] (i j : M →+* PadicAlgCl p) (h : ∀ x, ‖i x‖ ≤ 1 → ‖j x‖ ≤ 1) :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ x, σ (i x) = j x := by
  have key : ∀ (s : Finset M) (c : M → ℚ_[p]), 1 ≤ ‖∑ x ∈ s, c x • i x‖ ∨ ‖∑ x ∈ s, c x • j x‖ ≤ 1 := fun s c => by
    have ct : ∀ t : M →+* PadicAlgCl p, Continuous fun c : M → ℚ_[p] => ‖∑ x ∈ s, c x • t x‖ := fun t => by fun_prop
    have cl := (isClosed_le (continuous_const (y := 1)) (ct i)).union (isClosed_le (ct j) (continuous_const (y := 1)))
    refine (DenseRange.piMap fun _ : M => Padic.denseRange_ratCast p).induction_on c cl fun q => ?_
    have e : ∀ t : M →+* PadicAlgCl p, ∑ x ∈ s, (Pi.map (fun _ => ((↑) : ℚ → ℚ_[p])) q) x • t x = t (∑ x ∈ s, q x * x) := fun t => by
      simp [Algebra.smul_def]
    rw [e, e]
    exact (le_total _ _).imp_right (h _)
  obtain ⟨σ, e⟩ := et_lift (MonoidAlgebra.lift ℚ_[p] (PadicAlgCl p) M i) (MonoidAlgebra.lift ℚ_[p] (PadicAlgCl p) M j) fun x o => by
    rw [MonoidAlgebra.lift_apply, Finsupp.sum] at o ⊢
    by_contra n
    obtain ⟨t, u⟩ := (NormedField.exists_lt_norm ℚ_[p] _).imp fun _ => (div_lt_iff₀ (b := 1) (norm_pos_iff.2 n)).1
    rw [← norm_smul, Finset.smul_sum] at u
    have o' := congrArg (t • ·) o
    simp only [Finset.smul_sum, smul_smul, smul_zero, MonoidHom.coe_coe] at u o'
    refine (key _ _).elim (fun v => ?_) u.not_ge
    rw [o', norm_zero] at v
    exact absurd v (by norm_num)
  exact ⟨σ, fun x => by simpa using e (.of _ _ x)⟩
def etV {p : ℕ} [Fact p.Prime] {M : Type} [Field M] (i : M →+* PadicAlgCl p) : ValuationSubring M := ((Valued.v : Valuation (PadicAlgCl p) NNReal).comap i).valuationSubring
theorem et_val {p : ℕ} [Fact p.Prime] {M : Type} [Field M] (i : M →+* PadicAlgCl p) : (etV i).valuation p < 1 ∧ (∀ a ≠ 0, IsUnitAwayFromPrime p (etV i) a) ∧
    ∀ a, (etV i).valuation a < 1 → ∃ n : ℕ, (etV i).valuation (a ^ n) ≤ (etV i).valuation p := by
  have q := ((Valued.v : Valuation (PadicAlgCl p) NNReal).comap i).isEquiv_valuation_valuationSubring
  have np : ‖i p‖ < 1 := by rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  refine ⟨q.lt_one_iff_lt_one.1 np, fun a a0 => ?_, fun a o => ?_⟩
  · have k : ∀ x : M, ∀ᶠ N : ℕ in Filter.atTop, (p : M) ^ N * x ∈ etV i := fun x => by
      have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one np).mul_const (i x)).norm
      rw [zero_mul, norm_zero] at this
      exact (this.eventually (ge_mem_nhds one_pos)).mono fun _ o => show ‖i _‖ ≤ 1 by rwa [map_mul, map_pow]
    obtain ⟨N, h⟩ := ((k a).and (k a⁻¹)).exists
    exact ⟨N, h.1, h.2, a0⟩
  · have u : ‖i a‖ < 1 := q.lt_one_iff_lt_one.2 o
    have v : 0 < ‖i p‖ := by rw [norm_pos_iff, map_natCast]; exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    obtain ⟨n, w⟩ := exists_pow_lt_of_lt_one v u
    exact ⟨n, (q _ _).1 (show ‖i _‖ ≤ ‖i _‖ by rw [map_pow, norm_pow]; exact w.le)⟩
theorem padic_norm_equiv_algEquiv_apply {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k] (e : k ≃ₐ[ℚ_[p]] PadicAlgCl p) (g : k ≃ₐ[ℚ_[p]] k) (x : k) : ‖e (g x)‖ = ‖e x‖ := by
  have := spectralNorm_eq_of_equiv ((e.symm.trans g).trans e) (e x)
  simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at this
  exact this.symm
theorem et_of (t3 : T3) (sg : FaithfulOnAlgebraicNumbersTower) : EquivariantMapExtendsLinearly := by
  intro p _ k _ _ _ n B sn ne k' _ _ _ M _ τ H
  have pp : p.Prime := Fact.out
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨g, gB, pr, cy, g1⟩ := et_g sn ne
  have st : ∀ s ∈ B, ∀ x ∈ M, s x ∈ M := fun s m x o => by
    obtain ⟨_, h⟩ := H s m
    obtain ⟨y, u, -⟩ := h ⟨x, o⟩
    exact u ▸ y.2
  have al : ∀ z, IsAlgebraic M z → z ∈ M := fun z o => by
    obtain ⟨y, rfl⟩ := minpoly.mem_range_of_degree_eq_one M z (IsAlgClosed.degree_eq_one_of_irreducible M (minpoly.irreducible o.isIntegral))
    exact y.2
  obtain ⟨γ, hγ⟩ : ∃ γ : M ≃+* M, ∀ x, (γ x : k) = g x := ⟨⟨⟨fun x => ⟨g x, st g gB _ x.2⟩, fun x => ⟨g⁻¹ x, st _ (inv_mem gB) _ x.2⟩, fun x => Subtype.ext (g.symm_apply_apply x),
    fun x => Subtype.ext (g.apply_symm_apply x)⟩, fun x y => Subtype.ext (map_mul g x.1 y.1), fun x y => Subtype.ext (map_add g x.1 y.1)⟩, fun _ => rfl⟩
  have it : ∀ m x, (γ^[m] x : k) = g^[m] x := fun m => Function.Semiconj.iterate_right (f := Subtype.val) hγ m
  have fo : HasFiniteOrbits γ := fun a => by
    have i := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (a : k)
    obtain ⟨m, n, lt, e⟩ := ((minpoly ℚ_[p] (a : k)).rootSet_finite k).exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => (g ^ n) a) fun n =>
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i, by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
    refine ⟨n - m, by omega, Subtype.ext ((it _ _).trans (Function.iterate_cancel g.injective ?_))⟩
    simp only [AlgEquiv.coe_pow] at e
    exact e.symm
  let e := IsAlgClosure.equiv ℚ_[p] k (PadicAlgCl p)
  let e' := IsAlgClosure.equiv ℚ_[p] k' (PadicAlgCl p)
  let i : M →+* PadicAlgCl p := (e : k →+* _).comp M.subtype
  let j : M →+* PadicAlgCl p := (e' : k' →+* _).comp τ
  obtain ⟨a1, a2, a3⟩ := et_val i
  obtain ⟨b1, b2, b3⟩ := et_val j
  obtain ⟨h, hh⟩ := H g gB
  rcases t3 p M γ (etV i) fo (fun n z o => Subtype.ext ((hγ z).trans (cy n _ (congrArg Subtype.val o)))) (etV j)
    (fun x => show ‖e (γ x)‖ ≤ 1 ↔ ‖e x‖ ≤ 1 by rw [hγ, padic_norm_equiv_algEquiv_apply]) (fun x => show ‖e' (τ (γ x))‖ ≤ 1 ↔ ‖e' (τ x)‖ ≤ 1 by
      obtain ⟨y, u, v⟩ := hh x
      rw [show γ x = y from Subtype.ext ((hγ x).trans u.symm), v, padic_norm_equiv_algEquiv_apply]) a1 b1 (fun a o => ⟨a2 a o, b2 a o⟩) (fun a => ⟨a3 a, b3 a⟩) with o | o
  · obtain ⟨σ, s⟩ := et_ext i j fun x u => show x ∈ etV j from o ▸ u
    exact ⟨(e.trans σ).trans e'.symm, fun x => e'.symm_apply_eq.2 (s x)⟩
  · refine (g1 ((sg p k n B sn ne).1 g fun z u => assembly_first_statement p ℚ_[p] k M g pr cy (fun a m => ⟨st g gB a m, ?_⟩) z (al z (u.extendScalars (RingHom.injective_int _))))).elim
    obtain ⟨r, r0, w⟩ := o ⟨a, m⟩
    refine ⟨r, r0, fun n b v => ?_⟩
    have bM := al b (IsAlgebraic.of_pow (pow_pos pp.pos n) (v ▸ isAlgebraic_algebraMap (⟨a, m⟩ : M)))
    exact (it r ⟨b, bM⟩).symm.trans (congrArg Subtype.val (w n ⟨b, bM⟩ (Subtype.ext v)))
end ProPGrothendieck.Birational₂
