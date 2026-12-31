import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
namespace ArtinAllFields.Kron
open ArtinSoluble.Z.K (cob prism cob_prism)
variable {V V' M N : Type} [AddCommGroup M] [AddCommGroup N] {n : ℕ} (c c' : List V → M) (v : Finset (Fin n) → V)

theorem kuhn_eq : kuhn c v = ∑ τ : Equiv.Perm (Fin n), (τ.sign : ℤ) • c (.ofFn fun i : Fin (n + 1) => v {j | (τ j).1 < i.1}) :=
  Fintype.sum_equiv (Equiv.inv _) _ _ fun π => by rw [Equiv.inv_apply, Equiv.Perm.sign_inv]; rfl

theorem map_kuhn {F : Type} [FunLike F M N] [AddMonoidHomClass F M N] (f : F) : f (kuhn c v) = kuhn (fun s => f (c s)) v := by
  simp only [kuhn, map_sum, map_zsmul]
theorem kuhn_apply {T : Type} (c : List V → T → M) (z : T) : kuhn c v z = kuhn (c · z) v := map_kuhn c v (Pi.evalAddMonoidHom (fun _ => M) z)
theorem kuhn_add : kuhn (fun s => c s + c' s) v = kuhn c v + kuhn c' v := by simp only [kuhn, smul_add, Finset.sum_add_distrib]
theorem kuhn_sub : kuhn (fun s => c s - c' s) v = kuhn c v - kuhn c' v := by simp only [kuhn, smul_sub, Finset.sum_sub_distrib]
theorem kuhn_const_mul {R : Type} [Ring R] (a : R) (c : List V → R) : kuhn (fun s => a * c s) v = a * kuhn c v :=
  (map_kuhn c v (AddMonoidHom.mulLeft a)).symm
theorem kuhn_mul_const {R : Type} [Ring R] (a : R) (c : List V → R) : kuhn (fun s => c s * a) v = kuhn c v * a :=
  (map_kuhn c v (AddMonoidHom.mulRight a)).symm
theorem kuhn_map (f : V → V') (c : List V' → M) : kuhn (fun s => c (s.map f)) v = kuhn c fun T => f (v T) := by
  simp only [kuhn, List.map_ofFn]; rfl

section
variable {c c' v}
theorem kuhn_mem {S : AddSubgroup M} (h : ∀ s, s.length = n + 1 → (∀ x ∈ s, ∃ T, v T = x) → c s ∈ S) : kuhn c v ∈ S :=
  sum_mem fun _ _ => zsmul_mem (h _ List.length_ofFn (List.forall_mem_ofFn_iff.2 fun _ => ⟨_, rfl⟩)) _
theorem kuhn_eq_zero (h : ∀ s, s.length = n + 1 → (∀ x ∈ s, ∃ T, v T = x) → c s = 0) : kuhn c v = 0 := kuhn_mem (S := ⊥) h
theorem kuhn_congr (h : ∀ s, s.length = n + 1 → (∀ x ∈ s, ∃ T, v T = x) → c s = c' s) : kuhn c v = kuhn c' v := by
  rw [← sub_eq_zero, ← kuhn_sub]; exact kuhn_eq_zero fun s a b => sub_eq_zero.2 (h s a b)
end

theorem kuhn_point (v : Finset (Fin 0) → V) : kuhn c v = c [v ∅] := by simp [kuhn]

theorem kuhn_perm (σ : Equiv.Perm (Fin n)) : kuhn c (fun T => v (T.image σ)) = (σ.sign : ℤ) • kuhn c v := by
  rw [kuhn_eq, kuhn_eq, Finset.smul_sum]
  refine (Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_).symm
  rw [smul_smul]
  refine congrArg₂ _ (by simp [mul_comm]) (congrArg c (congrArg _ (funext fun i => congrArg v ?_)))
  ext j
  obtain ⟨j, rfl⟩ := σ.surjective j
  rw [σ.injective.mem_finset_image, Finset.mem_filter, Finset.mem_filter]; simp

theorem prism_ofFn (f g : V' → V) (x : ℕ → V') : prism f g c (.ofFn fun k : Fin n => x k) =
    ∑ i : Fin n, (-1 : ℤ) ^ i.1 • c (.ofFn fun k : Fin (n + 1) => if k.1 ≤ i.1 then f (x k) else g (x (k - 1))) := by
  induction n generalizing c x with
  | zero => simp [prism]
  | succ n ih =>
    rw [List.ofFn_succ, prism, Fin.sum_univ_succ, sub_eq_add_neg]
    congr 1
    · simp [Function.comp_def]
    refine (congrArg _ (ih _ fun k => x (k + 1))).trans ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pow_succ]

theorem kuhn_succ {v : Finset (Fin (n + 1)) → V} (f g : V' → V) (w : Finset (Fin n) → V') (hf : ∀ T, f (w T) = v (T.image Fin.succ))
    (hg : ∀ T, g (w T) = v (insert 0 (T.image Fin.succ))) : kuhn c v = kuhn (prism f g c) w := by
  obtain ⟨e, e0, es, sg⟩ : ∃ e : Equiv.Perm (Fin n) × Fin (n + 1) → Equiv.Perm (Fin (n + 1)), (∀ a, e a 0 = a.2) ∧
      (∀ a j, e a (.succ j) = a.2.succAbove (a.1 j)) ∧ ∀ a, ((e a).sign : ℤ) = a.1.sign * (-1) ^ a.2.1 :=
    ⟨fun a => a.2.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, a.1), by simp, by simp, by simp [mul_comm]⟩
  have bij : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).2 ⟨fun a b h => by
    have h2 : a.2 = b.2 := by rw [← e0, h, e0]
    exact Prod.ext (Equiv.ext fun j => a.2.succAbove_right_injective (by rw [← es, h, es, h2])) h2,
    by simp [Fintype.card_perm, Nat.factorial_succ, mul_comm]⟩
  rw [kuhn_eq, kuhn_eq, ← bij.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [prism_ofFn c f g fun k => w {j | (τ j).1 < k}, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, sg]
  refine congrArg _ (congrArg c (congrArg _ (funext fun k => ?_)))
  have sa (j : Fin n) : (i.succAbove j).1 = if j.1 < i.1 then j.1 else j.1 + 1 := by
    simp [Fin.succAbove, Fin.lt_def, apply_ite Fin.val]
  rw [hf, hg]
  generalize k.1 = k
  split_ifs with h <;> refine congrArg v (Finset.ext fun j => ?_) <;> cases j using Fin.cases <;> simp [e0, es, sa] <;> grind

theorem kuhn_cob (v : Finset (Fin (n + 1)) → V) : kuhn (cob c) v =
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1 • (kuhn c (fun T => v (insert i (T.image i.succAbove))) - kuhn c fun T => v (T.image i.succAbove)) := by
  have step {V : Type} {n : ℕ} (c : List V → M) (v : Finset (Fin (n + 1)) → V) : kuhn (cob c) v =
      kuhn c (fun T => v (insert 0 (T.image Fin.succ))) - kuhn c (fun T => v (T.image Fin.succ)) -
        kuhn (cob (prism (fun T : Finset (Fin n) => v (T.image Fin.succ)) (fun T => v (insert 0 (T.image Fin.succ))) c)) id := by
    rw [funext (cob_prism _ _ c), kuhn_sub, kuhn_sub, kuhn_map, kuhn_map, ← kuhn_succ (v := v) _ _ _ id (fun _ => rfl) fun _ => rfl]
    simp
  induction n generalizing V with
  | zero => rw [step]; simp [kuhn_point, ArtinSoluble.Z.K.cob_cons, prism]
  | succ n ih =>
    rw [step, Fin.sum_univ_succ, ih, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    congr 3 <;> refine (kuhn_succ c _ _ _ (fun T => ?_) fun T => ?_).symm <;>
      simp [Finset.image_image, Function.comp_def, Finset.insert_comm]

theorem kuhn_cup {a b : ℕ} (m : List V → List V → M) (w : Finset (Fin a) → Finset (Fin b) → V)
    (z : ∀ i s t, (∀ x ∈ s, ∃ T T', i ∉ T ∧ w T T' = x) → m s t = 0) :
    kuhn (fun s => m (s.take (a + 1)) (s.drop a)) (fun T : Finset (Fin (a + b)) => w {i | Fin.castAdd b i ∈ T} {j | Fin.natAdd a j ∈ T}) =
      kuhn (fun s => kuhn (m s) (w .univ)) (w · ∅) := by
  have tk (x : Fin (a + b + 1) → V) : (List.ofFn x).take (a + 1) = .ofFn fun i : Fin (a + 1) => x (Fin.castLE (Nat.succ_le_succ (a.le_add_right b)) i) :=
    List.ext_getElem (by simp) (by simp [-List.ofFn_succ])
  have dr (x : Fin (a + b + 1) → V) : (List.ofFn x).drop a = .ofFn fun i : Fin (b + 1) => x ⟨a + i.1, Nat.add_lt_add_left i.2 a⟩ :=
    List.ext_getElem (by simp; omega) (by simp [-List.ofFn_succ])
  simp only [kuhn_eq, Finset.smul_sum, smul_smul, tk, dr]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (finSumFinEquiv.permCongr ∘ Equiv.Perm.sumCongrHom (Fin a) (Fin b))
    ((Equiv.injective _).comp Equiv.Perm.sumCongrHom_injective) _ _ (fun τ h => ?_) fun τ => ?_).symm
  · obtain ⟨i, hi⟩ : ∃ i, a ≤ (τ (Fin.castAdd b i)).1 := by
      obtain ⟨τ, rfl⟩ := finSumFinEquiv.permCongr.surjective τ
      contrapose! h
      refine (Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl (σ := τ) ?_).imp fun _ => congrArg _
      rintro _ ⟨i, rfl⟩
      rcases e : τ (.inl i) with j | j
      · exact ⟨j, rfl⟩
      · simpa [e] using h i
    rw [z i, smul_zero]
    exact List.forall_mem_ofFn_iff.2 fun k => ⟨_, _, by simp; omega, rfl⟩
  refine congrArg₂ _ (by simp) (congrArg₂ m ?_ ?_) <;> refine congrArg _ (funext fun k => congrArg₂ w ?_ ?_) <;> ext j <;> simp <;> omega

end ArtinAllFields.Kron
