import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.RationalPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Clifford

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

theorem genus_ratFunc_eq_zero : gen k (RatFunc k) = 0 :=
  (g0 (k := k) (F := RatFunc k)).2 ⟨RatFunc.X, RatFunc.adjoin_X⟩

theorem in_pole_exists : ∃ V : Place k (RatFunc k), ord V (RatFunc.X : RatFunc k) < 0 :=
  in_exists_pole in_X_trans RatFunc.adjoin_X

theorem in_ord_Q_pole {q : Polynomial k} (hq : q ≠ 0) {V : Place k (RatFunc k)}
    (hV : ord V (RatFunc.X : RatFunc k) < 0) :
    ord V (algebraMap (Polynomial k) (RatFunc k) q) = -(q.natDegree : ℤ) := by
  have := (in_ord_aeval_pole V hV q hq).2
  rw [in_aeval_X, (in_pole hV).1] at this
  rw [this]; ring

theorem in_no_sqrt {g : ℕ} {q : Polynomial k} (hd : q.natDegree = 2 * g + 1) (r : RatFunc k) :
    r ^ 2 ≠ algebraMap (Polynomial k) (RatFunc k) q := by
  intro h
  have hq : q ≠ 0 := by rintro rfl; rw [Polynomial.natDegree_zero] at hd; omega
  obtain ⟨V, hV⟩ := in_pole_exists (k := k)
  have h1 := in_ord_Q_pole hq hV
  rw [← h, ord_pow, hd] at h1
  push_cast at h1
  omega

theorem in_count {g : ℕ} {q : Polynomial k} (hsep : q.Separable) (hd : q.natDegree = 2 * g + 1) :
    ∑ᶠ V : Place k (RatFunc k),
      (if Odd (ord V (algebraMap (Polynomial k) (RatFunc k) q)) then (1 : ℤ) else 0) = 2 * g + 2 := by
  classical
  have hq : q ≠ 0 := by rintro rfl; rw [Polynomial.natDegree_zero] at hd; omega
  obtain ⟨S, hS⟩ : ∃ S : Finset k, S = q.roots.toFinset := ⟨_, rfl⟩
  have hSc : S.card = 2 * g + 1 := by
    rw [hS, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      IsAlgClosed.card_roots_eq_natDegree, hd]
  have hmemS : ∀ c, c ∈ S ↔ q.IsRoot c := fun c => by
    rw [hS, Multiset.mem_toFinset, Polynomial.mem_roots hq]
  obtain ⟨V0, hV0⟩ := in_pole_exists (k := k)
  have hVc : ∀ c : k, ∃ V : Place k (RatFunc k), 0 < ord V (RatFunc.X - algebraMap k (RatFunc k) c) :=
    in_exists_zero
  choose Vc hVc using hVc
  have ha : ∀ V, (if ord V (RatFunc.X : RatFunc k) < 0 then (1 : ℤ) else 0) = if V = V0 then 1 else 0 := by
    intro V
    by_cases hV : V = V0
    · subst hV; simp [hV0]
    · rw [if_neg hV, if_neg (not_lt.2 ((in_pole hV0).2 V hV))]
  have hb : ∀ c V, (if 0 < ord V (RatFunc.X - algebraMap k (RatFunc k) c) then (1 : ℤ) else 0) =
      if V = Vc c then 1 else 0 := by
    intro c V
    by_cases hV : V = Vc c
    · subst hV; rw [if_pos (hVc _), if_pos rfl]
    · rw [if_neg hV, if_neg (not_lt.2 ((in_zero (hVc c)).2 V hV))]
  obtain ⟨ind, hind⟩ : ∃ ind : Place k (RatFunc k) → ℤ, ∀ V,
      ind V = if Odd (ord V (algebraMap (Polynomial k) (RatFunc k) q)) then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hpt : ∀ V, ind V = (if ord V (RatFunc.X : RatFunc k) < 0 then (1 : ℤ) else 0) +
      ∑ c ∈ S, (if 0 < ord V (RatFunc.X - algebraMap k (RatFunc k) c) then (1 : ℤ) else 0) := by
    intro V
    rw [hind]
    by_cases hV : ord V (RatFunc.X : RatFunc k) < 0
    · have h0 : ∀ c ∈ S, (if 0 < ord V (RatFunc.X - algebraMap k (RatFunc k) c) then (1 : ℤ) else 0) = 0 := by
        intro c _
        rw [if_neg]
        rw [sub_eq_add_neg, (ord_add_of_lt V (f := RatFunc.X) RatFunc.X_ne_zero
          (g := -algebraMap k (RatFunc k) c) (Or.inr (by rw [ord_neg, ord_const]; exact hV))).2]
        omega
      have hodd : Odd (-(((2 * g + 1 : ℕ)) : ℤ)) := ⟨-(g : ℤ) - 1, by push_cast; ring⟩
      rw [Finset.sum_eq_zero h0, add_zero, if_pos hV, in_ord_Q_pole hq hV, hd, if_pos hodd]
    · push Not at hV
      obtain ⟨c0, hc0⟩ := in_value V hV
      have hc01 := (in_zero hc0).1
      have h0 : ∀ c ∈ S, (if 0 < ord V (RatFunc.X - algebraMap k (RatFunc k) c) then (1 : ℤ) else 0) =
          if c = c0 then 1 else 0 := by
        intro c _
        by_cases hcc : c = c0
        · subst hcc; rw [if_pos hc0, if_pos rfl]
        · rw [if_neg hcc, if_neg]
          have hne : algebraMap k (RatFunc k) (c0 - c) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 (Ne.symm hcc))
          have h1 := ord_add_of_lt V hne (g := RatFunc.X - algebraMap k (RatFunc k) c0)
            (Or.inr (by rw [ord_const]; exact hc0))
          have he : algebraMap k (RatFunc k) (c0 - c) + (RatFunc.X - algebraMap k (RatFunc k) c0) =
              RatFunc.X - algebraMap k (RatFunc k) c := by rw [map_sub]; ring
          rw [he, ord_const] at h1
          omega
      rw [if_neg (not_lt.2 hV), zero_add, Finset.sum_congr rfl h0, Finset.sum_ite_eq']
      have hQ := in_ord_aeval_root V hc0 q hq
      rw [in_aeval_X, hc01, mul_one] at hQ
      rw [hQ.2]
      by_cases hr : c0 ∈ S
      · have hm1 : q.rootMultiplicity c0 = 1 :=
          le_antisymm (Polynomial.rootMultiplicity_le_one_of_separable hsep c0)
            ((Polynomial.rootMultiplicity_pos hq).2 ((hmemS c0).1 hr))
        rw [if_pos hr, hm1, if_pos (by norm_num)]
      · rw [if_neg hr, Polynomial.rootMultiplicity_eq_zero (fun h => hr ((hmemS c0).2 h)), if_neg (by norm_num)]
  have hfun : ∀ V, ind V = (if V = V0 then (1 : ℤ) else 0) + ∑ c ∈ S, (if V = Vc c then (1 : ℤ) else 0) :=
    fun V => by rw [hpt, ha, Finset.sum_congr rfl (fun c _ => hb c V)]
  have hfeq : (fun V : Place k (RatFunc k) =>
      if Odd (ord V (algebraMap (Polynomial k) (RatFunc k) q)) then (1 : ℤ) else 0) = ind :=
    funext fun V => (hind V).symm
  rw [hfeq]
  obtain ⟨T, hT⟩ : ∃ T : Finset (Place k (RatFunc k)), T = insert V0 (S.image Vc) := ⟨_, rfl⟩
  have hsupp : Function.support ind ⊆ ↑T := by
    intro V hV
    rw [Function.mem_support, hfun] at hV
    by_contra hVT
    apply hV
    have h1 : V ≠ V0 := fun h => hVT (by rw [hT, h]; exact Finset.mem_insert_self _ _)
    have h2 : ∀ c ∈ S, V ≠ Vc c := fun c hc h =>
      hVT (by rw [hT]; exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨c, hc, h.symm⟩))
    rw [if_neg h1, zero_add]
    exact Finset.sum_eq_zero fun c hc => if_neg (h2 c hc)
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_congr rfl (fun V _ => hfun V),
    Finset.sum_add_distrib, Finset.sum_comm]
  have h3 : ∑ V ∈ T, (if V = V0 then (1 : ℤ) else 0) = 1 := by
    have : V0 ∈ T := by rw [hT]; exact Finset.mem_insert_self _ _
    simp [this]
  have h4 : ∀ c ∈ S, ∑ V ∈ T, (if V = Vc c then (1 : ℤ) else 0) = 1 := fun c hc => by
    have : Vc c ∈ T := by rw [hT]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc)
    simp [this]
  rw [h3, Finset.sum_congr rfl h4, Finset.sum_const, hSc, nsmul_eq_mul]
  push_cast; ring

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
