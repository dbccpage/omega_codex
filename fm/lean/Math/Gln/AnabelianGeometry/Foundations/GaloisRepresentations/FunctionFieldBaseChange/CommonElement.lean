import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.CuspidalEigensystems
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.CharpolyRootsInverse
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.AutomorphismDegree
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.InverseTwist
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.CommonElement
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardRoots
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime] {r : ℕ}
def ActsAsPowerOnRootsOfUnity (a : ℕ) (g : GK K) : Prop := ∀ x : Cl K, IsOfFinOrder x → g x = x ^ a
theorem ActsAsPowerOnRootsOfUnity.mul {a b : ℕ} {g h : GK K} (x : ActsAsPowerOnRootsOfUnity a g) (y : ActsAsPowerOnRootsOfUnity b h) : ActsAsPowerOnRootsOfUnity (a * b) (g * h) := fun z hz => by
  rw [AlgEquiv.mul_apply, y z hz, map_pow, x z hz, pow_mul]
theorem ActsAsPowerOnRootsOfUnity.pow {a : ℕ} {g : GK K} (x : ActsAsPowerOnRootsOfUnity a g) (k : ℕ) : ActsAsPowerOnRootsOfUnity (a ^ k) (g ^ k) := by
  induction k with
  | zero => intro z _; simp
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul x
theorem ActsAsPowerOnRootsOfUnity.conj {a : ℕ} {g : GK K} (x : ActsAsPowerOnRootsOfUnity a g) (c : GK K) : ActsAsPowerOnRootsOfUnity a (c * g * c⁻¹) := fun z hz => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, x (c⁻¹ z) (MonoidHom.isOfFinOrder (c⁻¹ : GK K).toRingEquiv.toMonoidHom hz), map_pow]
  simp
theorem pos_pow {g : GK K} (h : Pos g) {k : ℕ} (hk : 1 ≤ k) : Pos (g ^ k) := by
  obtain ⟨p, n, a, b, c, d⟩ := h
  exact ⟨p, n * k, a, b, Nat.mul_pos c hk, by rw [pow_mul]; exact ActsAsPowerOnRootsOfUnity.pow d k⟩
theorem pos_conj {g : GK K} (h : Pos g) (c : GK K) : Pos (c * g * c⁻¹) := by
  obtain ⟨p, n, a, b, c', d⟩ := h
  exact ⟨p, n, a, b, c', ActsAsPowerOnRootsOfUnity.conj d c⟩
theorem per {F : Type} [Field F] (p a : ℕ) [Fact p.Prime] [CharP F p] {x : F} (h : IsOfFinOrder x) : ∃ M, 1 ≤ M ∧ x ^ (p ^ a) ^ M = x := by
  obtain ⟨i, j, hij, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => x ^ (p ^ a) ^ n) (fun n => Submonoid.pow_mem _ (Submonoid.mem_powers x) _) h.finite_powers
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  refine ⟨k + 1, by omega, iterateFrobenius_inj F p (a * i) ?_⟩
  simp only [iterateFrobenius_def]
  rw [pow_mul p, e, ← pow_mul, ← pow_add]; congr 2; omega
theorem card (ka : Type) [Field ka] [Finite ka] (p : ℕ) [CharP ka p] : ∃ f, 1 ≤ f ∧ Nat.card ka = p ^ f := by
  have := Fintype.ofFinite ka
  obtain ⟨a, -, ha⟩ := FiniteField.card ka p
  exact ⟨a, a.2, Nat.card_eq_fintype_card.trans ha⟩
theorem exists_actsAsPowerOnRootsOfUnity_of_pos (ka : Type) [Field ka] [Algebra ka K] [Finite ka] {g : GK K} (h : Pos g) : ∃ m n, 1 ≤ m ∧ 1 ≤ n ∧ ActsAsPowerOnRootsOfUnity (Nat.card ka ^ n) (g ^ m) := by
  obtain ⟨p, n, a, b, c, d⟩ := h
  have : CharP ka p := (CharP.charP_iff_prime_eq_zero a).2 ((algebraMap ka K).injective (by simpa using b))
  obtain ⟨f, h1, h2⟩ := card ka p
  exact ⟨f, n, h1, c, by rw [h2, pow_right_comm]; exact ActsAsPowerOnRootsOfUnity.pow d f⟩
theorem pos_of_dq_card_pow (ka : Type) [Field ka] [Algebra ka K] [Finite ka] {g : GK K} {n : ℕ} (hn : 1 ≤ n) (h : ActsAsPowerOnRootsOfUnity (Nat.card ka ^ n) g) : Pos g := by
  obtain ⟨p, hp⟩ := CharP.exists ka
  obtain ⟨f, h1, h2⟩ := card ka p
  refine ⟨p, f * n, CharP.char_is_prime ka p, ?_, Nat.mul_pos h1 hn, by rwa [pow_mul, ← h2]⟩
  rw [← map_natCast (algebraMap ka K), CharP.cast_eq_zero, map_zero]
theorem frob_iff [Finite ka] (hK : B.IsFunField ka K) {p f : ℕ} (hf : 1 ≤ f) (hq : Nat.card ka = p ^ f) (V : P ka K) {s} (hs : below s = V.1) (g : GK K) :
    FrobAt g s ↔ Fr p g s (f * V.deg) := by
  have h2 : Nat.card (IsLocalRing.ResidueField (below s)) = p ^ (f * V.deg) := by
    rw [hs, pow_mul, ← hq]; exact ((FunctionFieldLFunctionRoots.base_holds ka K hK).2.2.2.2.2.2.1 V).2
  rw [FrobAt, h2]
  exact ⟨fun h => ⟨Nat.mul_pos hf (B2.one_le_place_degree ‹_› hK V), h⟩, fun h => h.2⟩
theorem actsAsPowerOnRootsOfUnity_of_frobAt [Finite ka] (hK : B.IsFunField ka K) (V : P ka K) {s} (hs : below s = V.1) {g : GK K} (h : FrobAt g s) : ActsAsPowerOnRootsOfUnity (Nat.card ka ^ V.deg) g := by
  obtain ⟨p, hp⟩ := CharP.exists ka
  have := Fact.mk (CharP.char_is_prime ka p)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨f, h1, h2⟩ := card ka p
  intro x hx
  obtain ⟨M, a, b⟩ := per p 1 hx
  rw [h2, ← pow_mul]
  exact AutomorphismDegreeMod.fr_apply p ((frob_iff hK h1 h2 V hs g).1 h) a (by simpa using b)
def HasFiniteOrderEigenvalues (M : GL (Fin r) (LadicAlgebraicClosure₂ l)) : Prop := ∀ x ∈ M.val.charpoly.roots, IsOfFinOrder x
theorem hasFiniteOrderEigenvalues_pow_iff (M : GL (Fin r) (LadicAlgebraicClosure₂ l)) {k : ℕ} (hk : 1 ≤ k) : HasFiniteOrderEigenvalues (M ^ k) ↔ HasFiniteOrderEigenvalues M := by
  simp only [HasFiniteOrderEigenvalues, Units.val_pow_eq_pow_val, LocalSystemEquidistribution.RealPushforwardRoots.roots_pow, Multiset.forall_mem_map_iff, isOfFinOrder_pow, Nat.ne_of_gt hk, or_false]
theorem hasFiniteOrderEigenvalues_inv (M : GL (Fin r) (LadicAlgebraicClosure₂ l)) (h : HasFiniteOrderEigenvalues M) : HasFiniteOrderEigenvalues M⁻¹ := by
  simp only [HasFiniteOrderEigenvalues, roots_inv, Multiset.forall_mem_map_iff]
  intro x hx
  obtain ⟨n, a, b⟩ := (h x hx).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, a, by rw [inv_pow, b, inv_one]⟩
theorem hasFiniteOrderEigenvalues_one : HasFiniteOrderEigenvalues (1 : GL (Fin r) (LadicAlgebraicClosure₂ l)) := fun x hx => by
  rw [Units.val_one, Matrix.charpoly_one, ← C_1, Polynomial.roots_pow, roots_X_sub_C] at hx
  rw [Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul hx)]; exact IsOfFinOrder.one
theorem charpoly_generalLinearGroup_conj (M Q : GL (Fin r) (LadicAlgebraicClosure₂ l)) : (Q * M * Q⁻¹).val.charpoly = M.val.charpoly := by
  rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
theorem roots_charpoly_smul_eq_map (M : GL (Fin r) (LadicAlgebraicClosure₂ l)) {c : LadicAlgebraicClosure₂ l} (hc : c ≠ 0) : (c • M.val).charpoly.roots = M.val.charpoly.roots.map (c * ·) := by
  refine roots_of ⟨c • M.val, c⁻¹ • M⁻¹.val, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩ _ (by simpa [hc] using nz M) fun n _ => ?_
  simp only [Units.val_pow_eq_pow_val, _root_.smul_pow, Matrix.trace_smul, tr_pow, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_left, smul_eq_mul]
theorem cons (k0 : K0) [Finite ka] (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0) (σ : Gal K l r) (hf : (σ.Ram ka).Finite) {z} (hz : Pos z) (ho : HasFiniteOrderEigenvalues (σ.ρ z)) :
    ∃ (N : ℕ) (d : Fin N → ℕ) (τ : (i : Fin N) → Gal K l (d i)) (la : Fin N → LadicAlgebraicClosure₂ l), (∀ i, (τ i).IsIrreducibleFiniteOrderDet ka ∧ IsOfFinOrder (la i) ∧ ∀ V : P ka K, σ.Unr V → (τ i).Unr V) ∧
      ∀ (g : GK K) (n : ℕ), ActsAsPowerOnRootsOfUnity (Nat.card ka ^ n) g → (σ.ρ g⁻¹).val.charpoly.roots = ∑ i, ((τ i).ρ g⁻¹).val.charpoly.roots.map (la i ^ n * ·) := by
  obtain ⟨sq, hsq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card ka : LadicAlgebraicClosure₂ l) two_pos
  obtain ⟨N, d, τ, la, a, b⟩ := (k0 ka K l sq r hK hl hsq σ).2.2 hf
  have l0 : ∀ i, la i ≠ 0 := fun i e => by simpa [e] using (a i).2.1
  have c : ∀ (g : GK K) (n : ℕ), ActsAsPowerOnRootsOfUnity (Nat.card ka ^ n) g → (σ.ρ g⁻¹).val.charpoly.roots = ∑ i, ((τ i).ρ g⁻¹).val.charpoly.roots.map (la i ^ n * ·) := fun g n h => by
    rw [b g n h, roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => (Matrix.charpoly_monic _).ne_zero)]
    simp only [roots_charpoly_smul_eq_map _ (pow_ne_zero n (l0 _))]
    rfl
  refine ⟨N, d, τ, la, fun i => ⟨(a i).1, ?_, (a i).2.2⟩, c⟩
  obtain ⟨m, n, m1, n1, h⟩ := exists_actsAsPowerOnRootsOfUnity_of_pos ka hz
  have o := hasFiniteOrderEigenvalues_inv _ ((hasFiniteOrderEigenvalues_pow_iff _ m1).2 ho)
  rw [← map_pow, ← map_inv, HasFiniteOrderEigenvalues, c _ _ h] at o
  have o1 : IsOfFinOrder (((τ i).ρ (z ^ m)⁻¹).val.charpoly.roots.map (la i ^ n * ·)).prod :=
    (CommMonoid.torsion (LadicAlgebraicClosure₂ l)).multiset_prod_mem _ fun x hx => o x (Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, hx⟩)
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', ← Matrix.det_eq_prod_roots_charpoly,
    IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at o1
  obtain ⟨k, k1, e⟩ := (a i).1.2.2.2.exists_pow_eq_one
  have e' : ((τ i).ρ (z ^ m)⁻¹).val.det ^ k = 1 := congrArg Units.val (DFunLike.congr_fun e (z ^ m)⁻¹)
  have o2 := o1.pow (n := k)
  rw [mul_pow, e', mul_one] at o2
  exact ((o2.of_pow k1.ne').of_pow (Nat.ne_of_gt (a i).1.1)).of_pow (Nat.ne_of_gt n1)
theorem common (k0 : K0) (z1 : Z1) [Finite ka] (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0) {ι : Type} [Finite ι] (σ : ι → Gal K l r)
    (hf : ∀ j, ((σ j).Ram ka).Finite) (hz : ∀ j, ∃ z, Pos z ∧ HasFiniteOrderEigenvalues ((σ j).ρ z)) : ∃ z, Pos z ∧ ∀ j, HasFiniteOrderEigenvalues ((σ j).ρ z) := by
  obtain ⟨sq, hsq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card ka : LadicAlgebraicClosure₂ l) two_pos
  choose N d τ la a b using fun j => cons k0 hK hl (σ j) (hf j) (hz j).choose_spec.1 (hz j).choose_spec.2
  let e := Finite.equivFin (Σ j, Fin (N j))
  obtain ⟨z, h, o⟩ := z1 ka K l sq r hK hl hsq _ (fun i => d (e.symm i).1 (e.symm i).2) (fun i => τ (e.symm i).1 (e.symm i).2) fun i => (a _ _).1
  have o' : ∀ x : Σ j, Fin (N j), (τ x.1 x.2).ρ z = 1 := fun x => by
    obtain ⟨i, rfl⟩ := e.symm.surjective x; exact o i
  obtain ⟨m, n, m1, n1, q⟩ := exists_actsAsPowerOnRootsOfUnity_of_pos ka h
  refine ⟨z, h, fun j => (hasFiniteOrderEigenvalues_pow_iff _ m1).1 ?_⟩
  rw [← inv_inv (_ ^ m)]
  refine hasFiniteOrderEigenvalues_inv _ ?_
  rw [← map_pow, ← map_inv, HasFiniteOrderEigenvalues, b _ _ _ q]
  intro x hx
  obtain ⟨i, -, hx⟩ := Multiset.mem_sum.1 hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  rw [map_inv, map_pow, o' ⟨j, i⟩, one_pow, inv_one] at hy
  exact (a j i).2.1.pow.mul (hasFiniteOrderEigenvalues_one y hy)
end PadicSections.G.PurityGeneralLinear.CommonElement
