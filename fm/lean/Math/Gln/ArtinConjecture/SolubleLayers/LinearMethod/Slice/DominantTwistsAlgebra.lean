import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Specialisation
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceDominantTwists
open Function Charts IsLocalRing G G.TwistRankBound
variable {A B K K' K'' σ : Type} [CommRing A] [CommRing B] [Field K] [Field K'] [Field K'']

theorem specialisation_trans (S : Sp K K') (T : Sp K' K'') : ∃ U : Sp K K'', ∀ {a b c}, S.R a b → T.R b c → U.R a c :=
  (Sp.of_spec fun f h => T.spec (fun s : {s : K × K' × K'' // S.R s.1 s.2.1 ∧ T.R s.2.1 s.2.2} => s.2.2) f (S.spec (·.2.1) f h)).imp
    fun _ h a b c i j => h ⟨(a, b, c), i, j⟩

variable [IsAlgClosed K]
theorem closed_residue (V : ValuationSubring K) : IsAlgClosed (ResidueField V) := .of_exists_root _ fun P m i => by
  obtain ⟨Q, rfl, d, m⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := residue V) (Polynomial.map_surjective _ residue_surjective P) m
  obtain ⟨x, h⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (algebraMap V K) Subtype.val_injective Q (d ▸ (Polynomial.degree_pos_of_irreducible i).ne')
  obtain ⟨x, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨Q, m, h⟩
  exact ⟨residue V x, Polynomial.IsRoot.map (Polynomial.isRoot_of_eval₂_map_eq_zero (f := algebraMap V K) Subtype.val_injective h)⟩

theorem transfer (p : ℕ) [Fact p.Prime] [CharP K p] [CharP K' p] [Fintype σ] [DecidableEq σ] {r} (f : MvPolynomial (Bool × Bool × Finset σ) ℤ)
    (h : ∀ H : Bool → Pair σ K, (∀ b, SkewPair id r (H b)) → MvPolynomial.aeval (fun k => polys (H k.1) k.2) f = 0)
    (H : Bool → Pair σ K') (s : ∀ b, SkewPair id r (H b)) : MvPolynomial.aeval (fun k => polys (H k.1) k.2) f = 0 := by
  have key {τ : Type} [Finite τ] (x : τ → K') : ∃ y : τ → K, G.Spec x y := by
    let _ := ZMod.algebra K p; let _ := ZMod.algebra K' p
    obtain ⟨I, m, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (MvPolynomial.aeval (R := ZMod p) x))
    obtain ⟨y, rfl⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K m
    exact ⟨y, fun f e => by rw [← MvPolynomial.aeval_map_algebraMap (ZMod p)] at e ⊢; exact le e y rfl⟩
  obtain ⟨y, sp⟩ := key fun o : Option (Bool × Bool × σ × σ) => o.elim (MvPolynomial.aeval (fun k => polys (H k.1) k.2) f)⁻¹ fun (b, t, i, j) => H b t i j
  obtain ⟨S, R⟩ := Sp.of_spec sp
  let Y : Bool → Pair σ K := fun b t i j => y (some (b, t, i, j))
  have m (b t) : S.M (H b t) (Y b t) := fun i j => R (some (b, t, i, j))
  have e (f : MvPolynomial (Bool × _) ℤ) : S.R (MvPolynomial.aeval (fun k => polys (H k.1) k.2) f) (MvPolynomial.aeval (fun k => polys (Y k.1) k.2) f) := by
    induction f using MvPolynomial.induction_on with
    | C a => simpa using Sp.R.int a
    | add _ _ a b => simpa using a.add b
    | mul_X _ k a => simpa [polys] using a.mul ((m k.1 k.2.1).pminor k.2.2)
  by_contra n
  refine right_ne_zero_of_mul_eq_one (((R none).mul (e f)).unique .one (inv_mul_cancel₀ n)) (h Y fun b => ⟨fun t i j => ?_, ((m b _).sub (m b _)).rank_le.trans (s b).rank⟩)
  exact eq_neg_of_add_eq_zero_left (((m b t j i).add (m b t i j)).unique .zero (eq_neg_iff_add_eq_zero.1 ((s b).skew t i j)))

set_option synthInstance.maxHeartbeats 200000 in
theorem exists_extend [Algebra A B] [Module.Flat A B] [Algebra.IsIntegral A B] (f : A →+* K) (g : B →+* K') (h : ∀ a, f a = 0 → g (algebraMap A B a) = 0) :
    ∃ F : B →+* K, F.comp (algebraMap A B) = f ∧ ∀ b, F b = 0 → g b = 0 := by
  have := RingHom.ker_isPrime f; have := RingHom.ker_isPrime g
  obtain ⟨P, le, _, _⟩ := (RingHom.ker g).exists_ideal_le_liesOver_of_le (p := RingHom.ker f) (q := (RingHom.ker g).under A) h
  let _ := f.kerLift.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (A ⧸ RingHom.ker f) K).2 f.kerLift_injective
  have F : B ⧸ P →ₐ[A ⧸ RingHom.ker f] K := IsAlgClosed.lift
  have : RingHom.ker F = ⊥ := Ideal.eq_bot_of_comap_eq_bot (R := A ⧸ RingHom.ker f) (by ext; simp)
  exact ⟨F.toRingHom.comp (Ideal.Quotient.mk P), RingHom.ext fun a => F.commutes (Ideal.Quotient.mk _ a), fun b e => le (Ideal.Quotient.eq_zero_iff_mem.1 (this.le e))⟩

theorem integral_monoid {μ : Type} [CommMonoid μ] (h : ∀ u : μ, ∃ n > 0, u ^ n = 1) : Algebra.IsIntegral A (MonoidAlgebra A μ) :=
  ⟨fun x => MonoidAlgebra.induction_on x (fun u => (h u).elim fun n k => .of_pow k.1 (by rw [← map_pow, k.2, map_one]; exact isIntegral_one))
    (fun _ _ => .add) fun r _ h => h.smul r⟩

open Polynomial in
theorem exists_roots (n : ℕ) {P : K[X]} (d : P.natDegree ≤ n) (c : P.coeff 0 = 1) : ∃ α : Fin n → K, P = ∏ i, (1 - C (α i) * X) := by
  induction n generalizing P with
  | zero => exact ⟨0, by simpa [c] using eq_C_of_natDegree_le_zero d⟩
  | succ n ih =>
    by_cases z : P.degree = 0
    · exact ⟨0, by simpa [c] using eq_C_of_degree_eq_zero z⟩
    obtain ⟨r, h⟩ := IsAlgClosed.exists_root P z
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 h
    rw [natDegree_mul (X_sub_C_ne_zero r) (by rintro rfl; simp at c), natDegree_X_sub_C] at d
    obtain ⟨α, e⟩ := @ih (C (-r) * Q) ((natDegree_C_mul_le ..).trans (by omega)) (by simpa using c)
    have : C r⁻¹ * C r = 1 := by rw [← C_mul, inv_mul_cancel₀ (by rintro rfl; simp at c), C_1]
    exact ⟨Fin.cons r⁻¹ α, by simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← e, C_neg]; linear_combination -X * Q * this⟩
end ArtinSoluble.L.SliceTheory.SliceDominantTwists
