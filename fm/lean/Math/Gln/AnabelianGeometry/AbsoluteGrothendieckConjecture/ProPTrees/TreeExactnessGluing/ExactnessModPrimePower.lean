import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.Defs

namespace AbsoluteGrothendieck.ProPTreeDecomposition.TreeExactModPrimePower
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section abs
variable {E V : Type} [TopologicalSpace E] [TopologicalSpace V] (o t : E → V)

def df_Sur (M : Type) [AddCommGroup M] : Prop :=
  ∀ h : LocallyConstant E M, ∃ f : LocallyConstant V M, ∀ e, f (t e) - f (o e) = h e

theorem treeSurjective_of_extension (ho : Continuous o) (ht : Continuous t) {A B C : Type} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] (ι : A →+ B) (π : B →+ C) (ℓ : C → B)
    (hℓ : ∀ c, π (ℓ c) = c) (s : B → A) (hs : ∀ b, π b = 0 → ι (s b) = b)
    (hA : df_Sur o t A) (hC : df_Sur o t C) : df_Sur o t B := by
  intro h
  obtain ⟨f1, hf1⟩ := hC (h.map π)
  let F1 : LocallyConstant V B := f1.map ℓ
  let q : LocallyConstant E A :=
    ⟨fun e => s (h e - (F1 (t e) - F1 (o e))),
      (h.isLocallyConstant.sub ((F1.isLocallyConstant.comp_continuous ht).sub
        (F1.isLocallyConstant.comp_continuous ho))).comp s⟩
  obtain ⟨f2, hf2⟩ := hA q
  refine ⟨F1 + f2.map ι, fun e => ?_⟩
  have h0 : π (h e - (F1 (t e) - F1 (o e))) = 0 := by
    show π (h e - (ℓ (f1 (t e)) - ℓ (f1 (o e)))) = 0
    rw [map_sub, map_sub, hℓ, hℓ, hf1 e]
    exact sub_self _
  have h2 : ι (f2 (t e)) - ι (f2 (o e)) = h e - (F1 (t e) - F1 (o e)) := by
    rw [← map_sub, hf2 e]; exact hs _ h0
  show (F1 (t e) + ι (f2 (t e))) - (F1 (o e) + ι (f2 (o e))) = h e
  calc (F1 (t e) + ι (f2 (t e))) - (F1 (o e) + ι (f2 (o e)))
      = (F1 (t e) - F1 (o e)) + (ι (f2 (t e)) - ι (f2 (o e))) := by abel
    _ = h e := by rw [h2]; abel

theorem df_ker_ext {M : Type} [Zero M]
    (hK : ∀ f : LocallyConstant V (ZMod p), (∀ e, f (t e) = f (o e)) → ∃ s, ∀ v, f v = s)
    (f : LocallyConstant V M) (hf : ∀ e, f (t e) = f (o e)) : ∃ s, ∀ v, f v = s := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v0⟩ := hV
    let i : LocallyConstant V (ZMod p) :=
      ⟨fun v => if f v = f v0 then 1 else 0,
        f.isLocallyConstant.comp (fun y => if y = f v0 then (1 : ZMod p) else 0)⟩
    obtain ⟨s, hs⟩ := hK i (fun e => by
      show (if f (t e) = f v0 then (1 : ZMod p) else 0) = (if f (o e) = f v0 then 1 else 0)
      rw [hf e])
    refine ⟨f v0, fun v => ?_⟩
    by_contra hne
    have h1 : (if f v = f v0 then (1 : ZMod p) else 0) = s := hs v
    have h0 : (if f v0 = f v0 then (1 : ZMod p) else 0) = s := hs v0
    rw [if_neg hne] at h1
    rw [if_pos rfl, ← h1] at h0
    exact one_ne_zero h0
  · exact ⟨0, fun v => (hV ⟨v⟩).elim⟩
end abs

theorem df_exact_step {E V : Type} [TopologicalSpace E] [TopologicalSpace V] (o t : E → V)
    (ho : Continuous o) (ht : Continuous t) (m : ℕ) (hA : df_Sur o t (ZMod p))
    (hC : df_Sur o t (ZMod (p ^ m))) : df_Sur o t (ZMod (p ^ (m + 1))) := by
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let π : ZMod (p ^ (m + 1)) →+ ZMod (p ^ m) :=
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))).toAddMonoidHom
  have hf0 : ((AddMonoidHom.mulLeft ((p : ZMod (p ^ (m + 1))) ^ m)).comp
      (Int.castAddHom (ZMod (p ^ (m + 1))))) (p : ℤ) = 0 := by
    show (p : ZMod (p ^ (m + 1))) ^ m * ((p : ℤ) : ZMod (p ^ (m + 1))) = 0
    rw [Int.cast_natCast, ← pow_succ, ← Nat.cast_pow, ZMod.natCast_self]
  let ι : ZMod p →+ ZMod (p ^ (m + 1)) := ZMod.lift p ⟨_, hf0⟩
  have hι : ∀ q : ℕ, ι (q : ZMod p) = (p : ZMod (p ^ (m + 1))) ^ m * (q : ZMod (p ^ (m + 1))) := by
    intro q
    have e := ZMod.lift_coe p ⟨_, hf0⟩ (q : ℤ)
    rw [Int.cast_natCast] at e
    rw [e]
    show (p : ZMod (p ^ (m + 1))) ^ m * ((q : ℤ) : ZMod (p ^ (m + 1))) = _
    rw [Int.cast_natCast]
  refine treeSurjective_of_extension o t ho ht ι π (fun x => ((x.val : ℕ) : ZMod (p ^ (m + 1)))) ?_
    (fun b => ((b.val / p ^ m : ℕ) : ZMod p)) ?_ hA hC
  · intro x
    show ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
      ((x.val : ℕ) : ZMod (p ^ (m + 1))) = x
    rw [map_natCast, ZMod.natCast_zmod_val]
  · intro b hb
    have hb2 : ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) b = 0 := hb
    rw [← ZMod.natCast_zmod_val b, map_natCast] at hb2
    have hd : p ^ m ∣ b.val := (CharP.cast_eq_zero_iff (ZMod (p ^ m)) (p ^ m) b.val).1 hb2
    show ι ((b.val / p ^ m : ℕ) : ZMod p) = b
    rw [hι, ← Nat.cast_pow, ← Nat.cast_mul, Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]

theorem df_exact_main : AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap.TreeExactModPPow p := by
  intro F _ _ _ k c V _ _ o t hT m
  obtain ⟨ho, ht, -, -, -, hK, hS⟩ := hT
  refine ⟨fun f hf => df_ker_ext p o t hK f hf, ?_⟩
  show df_Sur o t (ZMod (p ^ m))
  induction m with
  | zero =>
    intro h
    have h1 : (1 : ZMod (p ^ 0)) = 0 := by
      have e := ZMod.natCast_self (p ^ 0)
      rw [Nat.cast_pow, pow_zero (p : ZMod (p ^ 0))] at e
      exact e
    have hz : ∀ x : ZMod (p ^ 0), x = 0 := fun x => by rw [← mul_one x, h1, mul_zero]
    exact ⟨0, fun e => (hz _).trans (hz _).symm⟩
  | succ m ih => exact df_exact_step p o t ho ht m hS ih
end
end AbsoluteGrothendieck.ProPTreeDecomposition.TreeExactModPrimePower
