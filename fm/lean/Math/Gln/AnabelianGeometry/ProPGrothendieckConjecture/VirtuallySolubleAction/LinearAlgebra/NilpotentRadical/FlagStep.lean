import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.IntegerRootPolynomial
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Submodule Module Matrix Polynomial
open scoped Classical
variable {K B : Type} [Field K] [Ring B] [Algebra K B]
theorem gr_sup [FiniteDimensional K B] {W W' : Submodule K B} (l : W' ≤ W) {T : B →ₗ[K] B} (s : ∀ v ∈ W', T v ∈ W') : finrank K ↥(W.map T ⊔ W') + finrank K (W'.map T) ≤ finrank K (W.map T) + finrank K W' := by
  rw [← finrank_sup_add_finrank_inf_eq (W.map T)]
  exact Nat.add_le_add_left (finrank_mono (le_inf (map_mono l) (map_le_iff_le_comap.2 s))) _
theorem gr_lm {r : ℕ} (x : Matrix (Fin r) (Fin r) K) : finrank K ((⊤ : Submodule K _).map (LinearMap.mulLeft K x)) = r * x.rank := by
  let L : (Fin r → LinearMap.range x.mulVecLin) →ₗ[K] Matrix (Fin r) (Fin r) K := ⟨⟨fun c => of fun i j => (c j).1 i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have : (⊤ : Submodule K _).map (LinearMap.mulLeft K x) = LinearMap.range L := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨u, -, rfl⟩
      exact ⟨fun j => ⟨_, (u · j), rfl⟩, rfl⟩
    · rintro ⟨c, rfl⟩
      choose u e using fun j => (c j).2
      exact ⟨of fun i j => u j i, trivial, Matrix.ext fun i j => congrFun (e j) i⟩
  rw [this, LinearMap.finrank_range_of_inj (f := L) fun c d e => _root_.funext fun j => Subtype.ext (_root_.funext fun i => congrFun (congrFun e i) j), finrank_pi_fintype]
  simp [Matrix.rank]
theorem card_lt_neg_add_card_ge {r : ℕ} (w : Fin r → ℤ) (k : ℕ) : Nat.card {i | w i < -k} + Nat.card {i | k ≤ w i} = Nat.card {i | w i ∈ {a : ℤ | a < -k ∨ k ≤ a}} := by
  simp only [Nat.card_coe_set_eq]
  exact (Set.ncard_union_eq (Set.disjoint_left.2 fun i (a : w i < -k) (b : k ≤ w i) => by omega)).symm
variable [CharZero K]
theorem le_rank_aeval_add_card_weights {r : ℕ} {H : Matrix (Fin r) (Fin r) K} {w : Fin r → ℤ} (c : H.charpoly = ∏ i, (X - C (w i : K))) {S : Set ℤ} {l : Multiset ℤ} (m : ∀ b ∈ l, b ∈ S) : r ≤ (aeval H (integerRootPolynomial₂ K l)).rank + Nat.card {i | w i ∈ S} := by
  have := (aeval H (integerRootPolynomial₂ K l)).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at this
  refine this.ge.trans (Nat.add_le_add_left ((finrank_generalisedWeightSpaceMod ((charpoly_toLin' H).trans c) S).trans' (finrank_mono fun v o => ⟨l, m, ?_⟩)) _)
  exact (LinearMap.congr_fun (aeval_algHom_apply toLinAlgEquiv' H (integerRootPolynomial₂ K l)) v).trans o
theorem exists_rank_aeval_add_card_weights_le {r : ℕ} {H : Matrix (Fin r) (Fin r) K} {w : Fin r → ℤ} (c : H.charpoly = ∏ i, (X - C (w i : K))) (S : Set ℤ) : ∃ l : Multiset ℤ, (∀ b ∈ l, b ∈ S) ∧ (aeval H (integerRootPolynomial₂ K l)).rank + Nat.card {i | w i ∈ S} ≤ r := by
  refine ⟨(Finset.univ.val.map w).filter (· ∈ S), fun _ m => (Multiset.mem_filter.1 m).2, ?_⟩
  have a := le_rank_aeval_add_card_weights c (S := Sᶜ) (l := (Finset.univ.val.map w).filter (· ∉ S)) fun _ m => (Multiset.mem_filter.1 m).2
  have b := rank_add_rank_le_card_of_mul_eq_zero (A := aeval H (integerRootPolynomial₂ K ((Finset.univ.val.map w).filter (· ∈ S)))) (B := aeval H (integerRootPolynomial₂ K ((Finset.univ.val.map w).filter (· ∉ S)))) (by
    rw [← map_mul, ← integerRootPolynomial_add, Multiset.filter_add_not, integerRootPolynomial₂, Multiset.map_map]
    exact (congrArg _ c.symm).trans (aeval_self_charpoly H))
  have d : Nat.card {i | w i ∈ S} + Nat.card {i | w i ∈ Sᶜ} = r := (Set.ncard_add_ncard_compl {i | w i ∈ S}).trans (by simp)
  rw [Fintype.card_fin] at b
  omega
theorem gr_step (s2 : S2) [FiniteDimensional K B] {W W' : Submodule K B} (l : W' ≤ W) {e f h : B} (s : ∀ x ∈ [e, f, h], (∀ v ∈ W, x * v ∈ W) ∧ ∀ v ∈ W', x * v ∈ W')
    (t : ∀ x ∈ [h - (e * f - f * e), h * e - e * h - 2 • e, h * f - f * h - -(2 • f)], ∀ v ∈ W, x * v ∈ W') (k : ℕ) {m : Multiset ℤ} (g : ∀ b ∈ m, b ∈ {a : ℤ | a < -k ∨ k ≤ a}) :
    finrank K W + finrank K W' ≤ finrank K ↥(W.map (LinearMap.mulLeft K (aeval h (integerRootPolynomial₂ K m))) ⊔ W') + finrank K ↥(W.map (LinearMap.mulLeft K (e ^ k)) ⊔ W') := by
  obtain ⟨π, p⟩ := ((finBasis K (W ⧸ W'.comap W.subtype)).equivFun.toLinearMap ∘ₗ mkQ _).exists_extend
  have p1 : ∀ v ∈ W, π v = 0 ↔ v ∈ W' := fun v o => by rw [show π v = _ from LinearMap.congr_fun p ⟨v, o⟩]; simp
  obtain ⟨σ, q⟩ := (π ∘ₗ W.subtype).exists_rightInverse_of_surjective (by rw [p, LinearMap.range_comp, range_mkQ, Submodule.map_top, LinearEquiv.range])
  replace q : ∀ u, π (σ u) = u := LinearMap.congr_fun q
  clear p
  generalize finrank K (W ⧸ W'.comap W.subtype) = n at π σ p1 q
  let R : Subalgebra K (B × Matrix (Fin n) (Fin n) K) :=
    { carrier := {z | ∀ v ∈ W, z.1 * v ∈ W ∧ π (z.1 * v) = z.2 *ᵥ π v}
      mul_mem' := fun a b v o => by rw [Prod.fst_mul, Prod.snd_mul, mul_assoc, ← mulVec_mulVec, ← (b v o).2]; exact a _ (b v o).1
      add_mem' := fun a b v o => by rw [Prod.fst_add, Prod.snd_add, add_mul, map_add, add_mulVec, (a v o).2, (b v o).2]; exact ⟨add_mem (a v o).1 (b v o).1, rfl⟩
      algebraMap_mem' := fun c v o => by simp [Algebra.algebraMap_eq_smul_one, smul_mem _ _ o, smul_mulVec] }
  have ex : ∀ x ∈ [e, f, h], ∃ M, (x, M) ∈ R := fun x o => ⟨LinearMap.toMatrix' (π ∘ₗ LinearMap.mulLeft K x ∘ₗ W.subtype ∘ₗ σ), fun v u => ⟨(s x o).1 v u, by
    have := (s x o).2 _ ((p1 _ (sub_mem u (σ (π v)).2)).1 (by rw [map_sub, q, sub_self]))
    rw [← p1 _ (l this), mul_sub, map_sub, sub_eq_zero] at this
    rw [this, ← toLin'_apply, toLin'_toMatrix']; rfl⟩⟩
  have z : ∀ y ∈ R, y.1 ∈ [h - (e * f - f * e), h * e - e * h - 2 • e, h * f - f * h - -(2 • f)] → y.2 = 0 := fun y o u => toLin'.injective (LinearMap.ext fun c => by
    rw [← q c, toLin'_apply, ← (o _ (σ c).2).2, (p1 _ (o _ (σ c).2).1).2 (t _ u _ (σ c).2), map_zero]; rfl)
  have rk : ∀ y ∈ R, y.2.rank + finrank K W' = finrank K ↥(W.map (LinearMap.mulLeft K y.1) ⊔ W') := fun y o => by
    have a : W.map (LinearMap.mulLeft K y.1) ⊔ W' ≤ W := sup_le (map_le_iff_le_comap.2 fun v u => (o v u).1) l
    rw [← finrank_map_add_finrank_inf_ker₂ (_ ⊔ _) π, show (W.map (LinearMap.mulLeft K y.1) ⊔ W') ⊓ LinearMap.ker π = W' from
      le_antisymm (fun v u => (p1 v (a u.1)).1 u.2) (le_inf le_sup_right fun v u => (p1 v (l u)).2 u), show (W.map (LinearMap.mulLeft K y.1) ⊔ W').map π = LinearMap.range y.2.mulVecLin from le_antisymm
      (map_le_iff_le_comap.2 (sup_le (map_le_iff_le_comap.2 fun v u => ⟨_, (o v u).2.symm⟩) fun v u => ⟨0, by rw [(p1 v (l u)).2 u, map_zero]⟩))
      (by rintro _ ⟨c, rfl⟩; exact ⟨_, mem_sup_left ⟨_, (σ c).2, rfl⟩, (o _ (σ c).2).2.trans (by rw [q]; rfl)⟩)]; rfl
  obtain ⟨E, a⟩ := ex e (by simp)
  obtain ⟨F, b⟩ := ex f (by simp)
  obtain ⟨H, c⟩ := ex h (by simp)
  obtain ⟨w, d, -, u, -⟩ := s2 K n E F H (sub_eq_zero.1 (z _ (sub_mem c (sub_mem (mul_mem a b) (mul_mem b a))) (by simp))) (sub_eq_zero.1 (z _ (sub_mem (sub_mem (mul_mem c a) (mul_mem a c)) (nsmul_mem a 2)) (.tail _ (.head _))))
    (sub_eq_zero.1 (z _ (sub_mem (sub_mem (mul_mem c b) (mul_mem b c)) (neg_mem (nsmul_mem b 2))) (.tail _ (.tail _ (.head _)))))
  have r1 := rk _ (one_mem R)
  have r2 := rk _ (pow_mem a k)
  have r3 := rk _ (Algebra.adjoin_le (Set.singleton_subset_iff.2 c) (aeval_mem_adjoin_singleton K (h, H) (p := integerRootPolynomial₂ K m)))
  rw [show (aeval (h, H) (integerRootPolynomial₂ K m)).1 = _ from (aeval_algHom_apply (AlgHom.fst K _ _) _ _).symm, show (aeval (h, H) (integerRootPolynomial₂ K m)).2 = _ from (aeval_algHom_apply (AlgHom.snd K _ _) _ _).symm] at r3
  rw [Prod.fst_one, LinearMap.mulLeft_one, Submodule.map_id, sup_eq_left.2 l, Prod.snd_one, rank_one, Fintype.card_fin] at r1
  have r4 := le_rank_aeval_add_card_weights d g
  rw [← card_lt_neg_add_card_ge, ← u] at r4
  simp only [AlgHom.fst_apply, AlgHom.snd_apply, Prod.pow_fst, Prod.pow_snd] at r2 r3
  refine le_trans ?_ (add_le_add r3.le r2.le)
  omega
end ProPGrothendieck.VirtuallySolubleAction
