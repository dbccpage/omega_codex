import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspConjugacy.PermutationExtension

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles
section
variable {n : ℕ} {F R : Type} [TopologicalSpace F]

def cl_I (x : F) (i : Fin (n + 1)) : C(Fin n → F, Fin (n + 1) → F) :=
  ⟨fun t => Fin.insertNth i x t, Continuous.finInsertNth (A := fun _ => F) i continuous_const continuous_id⟩
def cl_G (x : F) (c : ℕ) : C(Fin (n + 1) → F, Fin n → F) :=
  ⟨fun s i => if i.1 < c then s i.castSucc else x, continuous_pi fun i => by split_ifs <;> fun_prop⟩

theorem cl_kill (x : F) (ν : LocallyConstant (Fin n → F) R → R) (lo : Fin (n + 1)) (c : ℕ)
    (h : ∀ ψ, ν ψ = ν (ψ.comap ((cl_G x c).comp (cl_I x lo)))) (hc : lo.1 ≤ c) (ψ ψ' : LocallyConstant (Fin n → F) R)
    (e : ∀ t, ψ' t = ψ fun i => if i.1 < lo.1 then t i else x) : ν ψ = ν ψ' := by
  refine cl_pow ν _ h (n + 1) ψ ψ' fun t => ?_
  rw [e]
  congr 1
  funext i
  have v : ∀ t i, (cl_G x c).comp (cl_I x lo) t i = if i.1 < c then (Fin.insertNth lo x t : Fin (n + 1) → F) i.castSucc else x :=
    fun _ _ => rfl
  split_ifs with hi
  · suffices ∀ r, t i = ((cl_G x c).comp (cl_I x lo))^[r] t i from this _
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', v, if_pos (by omega), insertNth_apply_of_lt_or_gt _ _ i _ _ (Or.inl ⟨rfl, hi⟩), ← ih]
  · by_cases h2 : i.1 < c
    · refine (cl_iter x _ lo.1 c (fun t i hi => ?_) (fun t i i' a b d => ?_) _ t i (by omega) h2 (by have := i.2; omega)).symm
      · rw [v]
        split_ifs
        · rw [show i.castSucc = lo from Fin.ext hi]; simp
        · rfl
      · rw [v, if_pos b, insertNth_apply_of_lt_or_gt _ _ i' _ _ (Or.inr ⟨d, a⟩)]
    · rw [Function.iterate_succ_apply', v, if_neg h2]

theorem cl_GI (x : F) (c : ℕ) (d : Fin (n + 1)) (h : c ≤ d.1) (t : Fin n → F) :
    cl_G x c (cl_I x d t) = fun i => if i.1 < c then t i else x := by
  funext i
  change (if i.1 < c then (Fin.insertNth d x t : Fin (n + 1) → F) i.castSucc else x) = _
  split_ifs with hi
  · exact insertNth_apply_of_lt_or_gt _ _ i _ _ (Or.inl ⟨rfl, lt_of_lt_of_le hi h⟩)
  · rfl

theorem cl_full (x : F) (ψ : LocallyConstant (Fin n → F) R) : (ψ.comap (cl_G x n)).comap (cl_I x (Fin.last n)) = ψ := by
  ext t
  change ψ (cl_G x n (cl_I x _ t)) = _
  rw [cl_GI x n (Fin.last n) le_rfl]
  simp

theorem cl_core [AddCommGroup R] (x : F) (X : ℕ → LocallyConstant (Fin n → F) R → R)
    (rel : ∀ (b : Fin n) (φ : LocallyConstant (Fin (n + 1) → F) R), X b (φ.comap (cl_I x b.castSucc)) + X (b + 1) (φ.comap (cl_I x (Fin.last n))) =
      X b (φ.comap (cl_I x 0)) + X (b + 1) (φ.comap (cl_I x b.succ)))
    (co : ∀ b r, X b (LocallyConstant.const _ r) = 0) (b : ℕ) (hb : b + 1 < n) : ∀ ψ, X (b + 1) ψ = 0 := by
  have step : ∀ b (hb : b + 1 < n), (∀ φ : LocallyConstant (Fin (n + 1) → F) R,
      X b (φ.comap (cl_I x ⟨b, by omega⟩)) = X b (φ.comap (cl_I x 0))) → ∀ ψ, X (b + 1) ψ = 0 := by
    intro b hb P ψ
    have h1 := cl_kill x (X (b + 1)) ⟨b + 1, by omega⟩ n (fun ψ => by
      have r := rel ⟨b, by omega⟩ (ψ.comap (cl_G x n))
      rw [cl_full] at r
      exact add_left_cancel ((congrArg (· + _) (P _).symm).trans r)) hb.le
    rw [← co (b + 1) (ψ fun _ => x)]
    refine cl_kill x (X (b + 1)) 0 (b + 1) (fun ψ => ?_) (Nat.zero_le _) _ _ fun t => by simp
    have r := rel ⟨b + 1, hb⟩ (ψ.comap (cl_G x (b + 1)))
    have e : (ψ.comap (cl_G x (b + 1))).comap (cl_I x (Fin.last n)) = (ψ.comap (cl_G x (b + 1))).comap (cl_I x (Fin.succ ⟨b + 1, hb⟩)) := by
      ext t
      change ψ (cl_G x _ (cl_I x _ t)) = ψ (cl_G x _ (cl_I x _ t))
      rw [cl_GI _ _ _ hb.le, cl_GI _ _ _ (Nat.le_succ _)]
    rw [e] at r
    refine (h1 _ _ fun t => ?_).trans (add_right_cancel r)
    change ψ (cl_G x _ (cl_I x _ t)) = _
    rw [cl_GI x (b + 1) (Fin.castSucc ⟨b + 1, hb⟩) le_rfl]
  induction b with
  | zero => exact step 0 hb fun _ => rfl
  | succ b ih => exact step _ hb fun _ => by rw [ih (by omega) step, ih (by omega) step]

def cl_S [AddCommGroup R] (a : ℕ) (φ : LocallyConstant (Fin n → F) R) : LocallyConstant (Fin n → F) R :=
  ∑ π ∈ BlockShuffles n a, φ.comap ⟨fun t => t ∘ π, by fun_prop⟩
theorem cl_S_apply [AddCommGroup R] (a : ℕ) (φ : LocallyConstant (Fin n → F) R) (t) : cl_S a φ t = ∑ π ∈ BlockShuffles n a, φ (t ∘ π) :=
  map_sum (LocallyConstant.evalAddMonoidHom (Y := R) t) _ _
end

theorem CL_of : TupleFunctionalLemma := by
  intro p _ F _ _ _ j m m' hm H
  have key : ∀ k (φ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k))), m' k φ = 0 → ∀ u v : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)),
      (∀ t, u t = φ (Fin.snoc t 1)) → (∀ t, v t = φ (Fin.cons 1 t)) → m k u = m k v := by
    intro k φ h u v hu hv
    rw [H k φ (u - v) fun t => by rw [← hu, ← hv]; rfl] at h
    rw [← sub_add_cancel u v, hm.1.1, h, zero_add]
  constructor
  · intro hp a h0 ha k φ ψ e
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [show ψ = cl_S (b + 1) φ from LocallyConstant.ext fun t => by rw [e, cl_S_apply]]
    refine cl_core (1 : F) (fun b ψ => m k (cl_S b ψ)) (fun b φ => ?_) (fun b r => ?_) b ha φ
    · rw [← hm.1.1, ← hm.1.1]
      refine key k (cl_S (b + 1) φ) (hp (b + 1) (by omega) (by have := b.2; omega) k φ _ (cl_S_apply _ _)) _ _ (fun t => ?_) fun t => ?_
      · rw [LocallyConstant.add_apply, cl_S_apply, cl_S_apply, cl_S_apply, cl_last]; rfl
      · rw [LocallyConstant.add_apply, cl_S_apply, cl_S_apply, cl_S_apply, cl_first]; rfl
    · rw [← hm.2 k (∑ _π ∈ BlockShuffles (j + 1) b, r)]
      congr 1
      ext t
      rw [cl_S_apply]; rfl
  · intro h k φ
    rw [← hm.2 k (φ fun _ => 1)]
    refine cl_kill (1 : F) (m k) 0 (j + 1) (fun ψ => ?_) (Nat.zero_le _) _ _ fun t => by simp
    refine key k (ψ.comap (cl_G 1 (j + 1))) (h _ _) _ _ (fun t => ?_) fun t => ?_
    · rw [← Fin.insertNth_last']
      exact (DFunLike.congr_fun (cl_full 1 ψ) t).symm
    · rw [← Fin.insertNth_zero']; rfl
end ProPGrothendieck.CuspidalExtension
