import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat.IsSt
open CategoryTheory Function ArtinAllFields.Ch ArtinAllFields.Cx
variable {Δ M k Q Q' : Type} [Group Δ] [AddCommGroup M] [CommRing k] [CommGroup Q] [CommGroup Q']

theorem vanishes_of_norm [Fintype Δ] (ρ : Representation ℤ Δ M) (e : M →+ M) (h : ∀ x, ∑ g, ρ g⁻¹ (e (ρ g x)) = x) : Vanishes ρ 0 := by
  suffices ∀ (k : Type) [CommRing k] [Module k M] (ρ : Representation k Δ M) (e : M →ₗ[k] M), (∀ x, ∑ g, ρ g⁻¹ (e (ρ g x)) = x) →
      ∀ n, Limits.IsZero (groupHomology (.of ρ) (n + 1)) from fun (n + 1) _ => this ℤ ρ e.toIntLinearMap h n
  intro k _ _ ρ e h n
  let A := Rep.res (⊥ : Subgroup Δ).subtype (.of ρ)
  let r : Retract (Rep.of ρ) (Rep.coind (⊥ : Subgroup Δ).subtype A) :=
    { i := Rep.resCoindToHom _ _ _ (𝟙 A)
      r := Rep.ofHom ⟨⟨⟨fun f => ∑ g, ρ g⁻¹ (e (f.1 g)), by simp [Finset.sum_add_distrib]⟩, by simp [Finset.smul_sum]⟩, fun t => LinearMap.ext fun f => by
        change ∑ g, ρ g⁻¹ (e (f.1 (g * t))) = ρ t (∑ g, ρ g⁻¹ (e (f.1 g)))
        rw [map_sum]; exact Fintype.sum_equiv (.mulRight t) _ _ (by simp)⟩
      retract := by ext x; exact h x }
  have := Limits.IsZero.of_mono (r.map (groupHomology.functor k Δ (n + 1))).i
  exact this ((isZero_groupHomology_succ_of_subsingleton A n).of_iso
    ((groupHomology.functor k Δ (n + 1)).mapIso (Rep.indCoindIso A).symm ≪≫ groupHomology.indIso ⊥ A (n + 1)))

open MonoidAlgebra (single liftNC singleAddHom) in
theorem vanishes_quot [Finite Δ] (θ : Δ →* Q) (ψ : Q →* Q') (inj : Injective (ψ.comp θ)) (p : ℕ) {r : ℕ} (u : Fin (r + 1) → Q) (hu : ∀ a, ψ (u a) = 1)
    (I : Ideal (MonoidAlgebra k Q)) (hI : I = CyclicPatchedModules.spanPSupIU p fun a => single (u a) 1 - 1) (ρ : Representation ℤ Δ (MonoidAlgebra k Q ⧸ I))
    (h : ∀ t x, ρ t (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (single (θ t) 1 * x)) : Vanishes ρ 0 := by
  have := Fintype.ofFinite Δ
  obtain ⟨D, hD⟩ : ∃ D : Set Q', ∀ g, ∃ s, ∀ t, ψ (θ t) * g ∈ D ↔ t = s := by
    refine ⟨{g | g = (g : Q' ⧸ (ψ.comp θ).range).out}, fun g => ?_⟩
    obtain ⟨⟨_, s, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (ψ.comp θ).range g
    refine ⟨s, fun t => ?_⟩
    rw [Set.mem_setOf, mul_comm, QuotientGroup.mk_mul_of_mem (s := (ψ.comp θ).range) (b := ψ (θ t)) g ⟨t, rfl⟩, e, mul_right_inj]; exact inj.eq_iff
  obtain ⟨e, he⟩ : ∃ e : MonoidAlgebra k Q →+ MonoidAlgebra k Q, ∀ g a, e (single g a) = if ψ g ∈ D then single g a else 0 :=
    ⟨liftNC (singleAddHom 1) fun g => if ψ g ∈ D then single g 1 else 0, by simp⟩
  have st {x} (m : x ∈ I) : ∀ y, e (y * x) ∈ I := by
    rw [hI, CyclicPatchedModules.spanPSupIU, CyclicPatchedModules.ParameterIdeal, ← Ideal.span_insert] at m ⊢
    induction m using Submodule.span_induction with
    | mem x m =>
      intro y
      suffices e (y * x) = e y * x by rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span m)
      obtain rfl | ⟨a, rfl⟩ := m
      · simp only [← nsmul_eq_mul', map_nsmul]
      simp only [mul_sub, map_sub, mul_one, sub_left_inj]
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ a b => simp only [add_mul, _root_.map_add, a, b]
      | single g c => simp [he, hu]
    | zero => simp
    | add _ _ _ _ a b => intro y; rw [mul_add, _root_.map_add]; exact add_mem (a y) (b y)
    | smul c _ _ a => intro y; rw [smul_eq_mul, ← mul_assoc]; exact a _
  obtain ⟨E, hE⟩ : ∃ E : MonoidAlgebra k Q ⧸ I →+ MonoidAlgebra k Q ⧸ I, ∀ x, E (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (e x) :=
    ⟨QuotientAddGroup.map I.toAddSubgroup I.toAddSubgroup e fun x m => by simpa using st m 1, fun _ => rfl⟩
  refine vanishes_of_norm ρ E (Ideal.Quotient.mk_surjective.forall.2 fun x => ?_)
  refine (Finset.sum_congr rfl fun t _ => (congrArg (ρ t⁻¹) ((congrArg E (h t x)).trans (hE _))).trans (h _ _)).trans ?_
  rw [← _root_.map_sum]; congr 1
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp only [mul_add, _root_.map_add, Finset.sum_add_distrib, a, b]
  | single g c => obtain ⟨s, hs⟩ := hD (ψ g); simp [he, hs]

theorem exists_coact {q : ℕ} (σ : Q →* Multiplicative (ZMod q)) : ∃ D : MonoidAlgebra k Q →+* Zeta.Cyc (MonoidAlgebra k Q) q,
    (∀ x, Zeta.Cyc.aug _ q (D x) = x) ∧ ∀ g, D (.single g 1) = .single (σ g) (.single g 1) := by
  let D := MonoidAlgebra.lift k (Zeta.Cyc (MonoidAlgebra k Q) q) Q (MonoidAlgebra.singleHom.comp ((MonoidAlgebra.of k Q).prod σ))
  refine ⟨D, fun x => ?_, by simp [D]⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp only [map_add, a, b]
  | single g c => simp [D, Zeta.Cyc.aug]

variable {p : ℕ} [hp : Fact p.Prime]

theorem val_root {L G : Type} [Field L] [LinearOrderedCommGroupWithZero G] (v : Valuation L G) {ζ : L} {c : ℕ} (h : IsPrimitiveRoot ζ (p ^ (c + 1))) :
    v p = v (1 - ζ) ^ (p ^ (c + 1)).totient := by
  have le {x y : L} (a : IsPrimitiveRoot x (p ^ (c + 1))) (b : IsPrimitiveRoot y (p ^ (c + 1))) : v (1 - y) ≤ v (1 - x) := by
    obtain ⟨i, -, rfl⟩ := a.eq_pow_of_pow_eq_one b.1
    have : v x ≤ 1 := (pow_le_one_iff (NeZero.ne (p ^ (c + 1)))).1 (by rw [← map_pow, a.1, map_one])
    rw [← geom_sum_mul_neg, map_mul]
    exact mul_le_of_le_one_left' (v.map_sum_le fun j _ => by rw [map_pow]; exact pow_le_one' this _)
  rw [← Polynomial.eval_one_cyclotomic_prime_pow c, Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots h, Polynomial.eval_prod, map_prod, ← h.card_primitiveRoots]
  refine Finset.prod_eq_pow_card fun x m => ?_
  have m := isPrimitiveRoot_of_mem_primitiveRoots m
  simpa using (le h m).antisymm (le m h)

theorem root_bound {K : Type} [Field K] [NumberField K] (X : Side p K) {v : Pl K} (m : v ∈ X.P) {y : (v.adicCompletion K)ˣ} {c j : ℕ} (h : y ^ p ^ c = 1)
    (l : deg K ≤ j) : y ^ p ^ j = 1 := by
  obtain ⟨a, -, e⟩ := (Nat.dvd_prime_pow hp.1).1 (orderOf_dvd_of_pow_eq_one h)
  rw [← orderOf_dvd_iff_pow_eq_one, e]
  refine pow_dvd_pow _ (le_trans ?_ l)
  obtain _ | a := a
  · omega
  have w := X.nonempty.2.1
  have r := val_root Valued.v (IsPrimitiveRoot.coe_units_iff.2 (e ▸ IsPrimitiveRoot.orderOf y))
  rw [← map_natCast (algebraMap K _)] at r
  replace r := (v.valuedAdicCompletion_eq_valuation' (p : K)).symm.trans r
  have neg : WithZero.log (v.valuation K p) < 0 := (WithZero.log_lt_iff_lt_exp (by simp [hp.1.ne_zero])).2 (Lc.mem_wild.1 (w m))
  have h₁ : ((p ^ (a + 1)).totient : ℤ) ≤ -WithZero.log (v.valuation K p) := Int.le_of_dvd (by omega) (by simp [r])
  have h₂ : a < (p ^ (a + 1)).totient := by
    rw [Nat.totient_prime_pow_succ hp.1]; exact (Nat.lt_pow_self hp.1.one_lt).trans_le (Nat.le_mul_of_pos_right _ hp.1.pred_pos)
  have h₃ : (-WithZero.log (v.valuation K p)).toNat ≤ locDeg p v := Nat.le_mul_of_pos_right _ (by
    obtain ⟨f, e⟩ := EpsilonCharacter.absNorm_wild (w m)
    rw [e, padicValNat.prime_pow, Nat.pos_iff_ne_zero]
    rintro rfl; exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e))
  have h₄ : locDeg p v ≤ deg K := by
    rw [← X.sum_locDeg.1, finsum_mem_eq_finite_toFinset_sum _ ((Lc.finite_wild p K).subset w)]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simpa)
  omega

end ArtinAllFields.Pat.IsSt
