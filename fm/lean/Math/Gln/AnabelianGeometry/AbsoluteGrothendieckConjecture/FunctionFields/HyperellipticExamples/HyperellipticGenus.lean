import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.QuadraticRamificationIndices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.RationalFunctionFieldGenus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannHurwitz

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem in_main {g : ℕ} {q : Polynomial k} {y : F} (hsep : q.Separable) (hdeg : q.natDegree = 2 * g + 1)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap (Polynomial k) (RatFunc k) q))
    (htop : (RatFunc k)⟮y⟯ = ⊤) : gen k F = g := by
  have hQ := in_no_sqrt (k := k) hdeg
  have hπ := (fund (k := k) (F := RatFunc k) F).1
  choose π hπ using hπ
  have htt : ∀ V : Place k (RatFunc k), ∃ t, IsUnif V t := fun V => exists_isUnif_thm V
  choose tt htt using htt
  obtain ⟨e, he0⟩ : ∃ e : Place k F → ℤ,
      ∀ V', e V' = ord V' (algebraMap (RatFunc k) F (tt (π V'))) := ⟨_, fun _ => rfl⟩
  have he : ∀ (V' : Place k F) (V : Place k (RatFunc k)) (t : RatFunc k),
      V'.1.comap (algebraMap (RatFunc k) F) = V.1 → IsUnif V t →
        e V' = ord V' (algebraMap (RatFunc k) F t) := by
    intro V' V t h ht
    have hV : π V' = V := Subtype.ext ((hπ V').symm.trans h)
    subst hV
    have := ord_algebraMap_eq_ramification_mul (k := k) (F := RatFunc k) (F' := F) (hπ V') (htt (π V')) t
    rw [ord_unif _ ht, mul_one] at this
    rw [he0, this]
  obtain ⟨hfin, hrh⟩ := rh (k := k) (F := RatFunc k) F e he
  rw [in_finrank hy hQ htop, genus_ratFunc_eq_zero] at hrh
  obtain ⟨ind, hind⟩ : ∃ ind : Place k (RatFunc k) → ℤ, ∀ V,
      ind V = if Odd (ord V (algebraMap (Polynomial k) (RatFunc k) q)) then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hindfin : (Function.support ind).Finite :=
    (ord_finite (algebraMap (Polynomial k) (RatFunc k) q)).subset (fun V hV => by
      rw [Function.mem_support, hind] at hV
      rw [Function.mem_support]
      intro h0; apply hV; rw [h0]; simp)
  have hpt : ∀ V', e V' * ind (π V') = 2 * (e V' - 1) := by
    intro V'
    rw [hind]
    by_cases hodd : Odd (ord (π V') (algebraMap (Polynomial k) (RatFunc k) q))
    · rw [if_pos hodd, he0, in_ram hy hQ htop (hπ V') (htt _) hodd]; norm_num
    · obtain ⟨m, hm⟩ := Int.not_odd_iff_even.1 hodd
      rw [if_neg hodd, he0, in_unram hy hQ htop (hπ V') (htt _) m (by rw [hm]; ring)]; norm_num
  obtain ⟨_, hpull⟩ := finsum_pullback_eq_finrank_mul (k := k) (F := RatFunc k) (F' := F) π (fun V' => hπ V') e he ind hindfin
  rw [in_finrank hy hQ htop] at hpull
  have hs : ∑ᶠ V : Place k (RatFunc k), ind V = 2 * g + 2 := by
    rw [← in_count hsep hdeg]; exact finsum_congr hind
  rw [hs, finsum_congr hpt, ← mul_finsum (fun V' => e V' - 1) 2] at hpull
  push_cast at hrh hpull
  omega

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
