import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange

namespace ArtinSoluble.Z

open Polynomial

variable {k A R n : Type} [Field k] [CommRing A] [CommRing R] [Fintype n] [DecidableEq n] {f : ℕ} {P Q P' Q' : A[X]}

theorem ofRoots_add (a b : Multiset R) : ofRoots (a + b) = ofRoots a * ofRoots b := by simp [ofRoots]

theorem exists_ofRoots [IsAlgClosed k] {P : k[X]} (h : P.coeff 0 = 1) : ∃ a, P = ofRoots a := by
  suffices P.coeff 0 ≠ 0 → ∃ a, P = C (P.coeff 0) * ofRoots a by simpa [h] using this
  clear h
  induction IsAlgClosed.splits P using Submonoid.closure_induction with
  | mem P h =>
    rcases h with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact fun _ => ⟨0, by simp [ofRoots]⟩
    · refine fun h => ⟨{-c⁻¹}, ?_⟩
      have : c ≠ 0 := by simpa using h
      simp [ofRoots, mul_add, ← mul_assoc, ← C_mul, this, add_comm]
  | one => exact fun _ => ⟨0, by simp [ofRoots]⟩
  | mul P Q _ _ a b =>
    rw [mul_coeff_zero, mul_ne_zero_iff]
    intro h
    obtain ⟨a, ha⟩ := a h.1
    obtain ⟨b, hb⟩ := b h.2
    exact ⟨a + b, by rw [ofRoots_add, C_mul, mul_mul_mul_comm, ← ha, ← hb]⟩

theorem det_aeval [IsAlgClosed k] (M : Matrix n n k) (P : k[X]) :
    (aeval M P).det = (M.charpoly.roots.map fun a => P.eval a).prod := by
  have s := IsAlgClosed.splits M.charpoly
  have c : M.charpoly.roots.card = Fintype.card n := by rw [← s.natDegree_eq_card_roots]; simp
  induction IsAlgClosed.splits P using Submonoid.closure_induction with
  | mem P h =>
    rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp [Algebra.algebraMap_eq_smul_one, c]
    · rw [show aeval M (X + C a) = -(Matrix.scalar n (-a) - M) by
        rw [map_neg, neg_sub, sub_neg_eq_add, map_add, aeval_X, aeval_C]; rfl,
        Matrix.det_neg, ← Matrix.eval_charpoly, s.eval_eq_prod_roots_of_monic M.charpoly_monic, ← c,
        ← Multiset.card_map (-a - ·), ← Multiset.prod_map_neg, Multiset.map_map]
      simp
  | one => simp
  | mul P Q _ _ a b => simp [a, b]

theorem charpolyRev_pow [IsAlgClosed k] (j : R →+* k) (M : Matrix n n R) (f : ℕ) :
    (M ^ f).charpolyRev.map j = ofRoots ((M.map j).charpoly.roots.map (· ^ f)) := Polynomial.funext fun t => by
  refine Eq.trans ?_ ((det_aeval (M.map j) (1 - t • X ^ f)).trans (by simp [ofRoots, eval_multiset_prod, mul_comm t]))
  rw [eval_map, ← coe_eval₂RingHom, Matrix.charpolyRev, RingHom.map_det]
  congr 1
  simp only [map_sub, map_one, map_smul, aeval_X_pow, ← Matrix.map_pow M j]
  congr 1; ext; simp [mul_comm t]

theorem RootsPow.map (h : RootsPow f P Q) (j : A →+* R) : RootsPow f (P.map j) (Q.map j) := fun k _ i a => by
  simpa only [Polynomial.map_map] using h k (i.comp j) a

theorem RootsPow.mul (h : RootsPow f P Q) (h' : RootsPow f P' Q') (hf : f ≠ 0) (c : P.coeff 0 = 1) (c' : P'.coeff 0 = 1) :
    RootsPow f (P * P') (Q * Q') := fun k _ j a e => by
  let i := algebraMap k (AlgebraicClosure k)
  have m : ∀ a : Multiset k, (ofRoots a).map i = ofRoots (a.map i) := by simp [ofRoots, Polynomial.map_multiset_prod]
  obtain ⟨b, hb⟩ := exists_ofRoots (P := P.map (i.comp j)) (by simp [c])
  obtain ⟨b', hb'⟩ := exists_ofRoots (P := P'.map (i.comp j)) (by simp [c'])
  have := congrArg (Polynomial.map i) e
  rw [Polynomial.map_map, Polynomial.map_mul, hb, hb', ← ofRoots_add, m] at this
  apply map_injective i i.injective
  rw [Polynomial.map_map, Polynomial.map_mul, h _ _ _ hb, h' _ _ _ hb', ← ofRoots_add, m, ← Multiset.map_add,
    ofRoots_pow_congr this hf]
  simp

variable [IsDomain A]

variable (A) in
theorem exists_algClosed : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (j : A →+* k), Function.Injective j :=
  ⟨AlgebraicClosure (FractionRing A), inferInstance, inferInstance, (algebraMap (FractionRing A) _).comp (algebraMap A _),
    (algebraMap (FractionRing A) _).injective.comp (IsFractionRing.injective A _)⟩

theorem RootsPow.eq_self (h : RootsPow 1 P Q) (c : P.coeff 0 = 1) : Q = P := by
  obtain ⟨k, _, _, j, hj⟩ := exists_algClosed A
  obtain ⟨a, e⟩ := exists_ofRoots (P := P.map j) (by simp [c])
  exact map_injective j hj (by simp [h _ _ _ e, e])

theorem RootsPow.eq_charpolyRev {M : Matrix n n A} (h : RootsPow f M.charpolyRev Q) : Q = (M ^ f).charpolyRev := by
  obtain ⟨k, _, _, j, hj⟩ := exists_algClosed A
  exact map_injective j hj ((h _ j _ (by simpa using charpolyRev_pow j M 1)).trans (charpolyRev_pow j M f).symm)

end ArtinSoluble.Z
