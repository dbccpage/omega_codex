import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.RegularFormKummerElement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.UniformUnitExponent

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Un
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions AbsoluteGrothendieck.LocalLinesDensityOne.Lc
noncomputable section

theorem sum_fin_eq_first_three_terms {A : Type} [AddCommMonoid A] (G : ℕ → A) (hG : ∀ i : ℕ, 3 ≤ i → G i = 0) (n : ℕ) (hn : 3 ≤ n) :
    ∑ d : Fin n, G d.val = G 0 + G 1 + G 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun i _ => hG _ (by simp only [Fin.val_succ]; omega)]
  simp [add_assoc, Nat.mod_eq_of_lt (show 2 < j + 3 by omega)]

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [TotallyDisconnectedSpace E] {pr : E →* AbsGaloisGroup₂ k} {ε : ℕ+ → Kb k}
  {m : ℕ} {x : Fin (m + 3) → E} {K : Type} [Field K] [CharZero K] [Algebra k K] {y : Fin (m + 2) → K} {Ω : Type}
  [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]
  {ι : Kb k →+* Ω} {N : Subgroup E} [N.Normal] {π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ N} {M : ℕ+}
  {O : Fin (m + 2) → ValuationSubring Ω} {f x' : Fin (m + 2) → E} {ν : Fin (m + 2) → (Ω ≃ₐ[RatFunc K] Ω)}
  {r : Fin (m + 2) → Ω} {h : ZMod M}

theorem three_cusp_inequality (hK : Kum_Cut) (hm1 : 1 ≤ m) (hε : Eps ε) (hm : Mark pr x) (hy : Function.Injective y)
    (hL : L0d pr x K y ι N π) (hk : KilledByCharacters pr N M) (hF : Frm pr ε x K ι N π M)
    (hD : Dat pr x K y N π M (ι (ε M)) O f x' ν r)
    (hh : ∀ c : Fin (m + 2), ∀ l : E → ZMod M, IsCharacterModOn pr.ker M l → l (x' c) = h * l (x c.castSucc))
    (a b c : ZMod M) (hs : a.val + b.val + c.val = 2 * (M : ℕ)) :
    (M : ℕ) < (h * a).val + (h * b).val + (h * c).val := by
  have hζ : IsPrimitiveRoot (ι (ε M)) (M : ℕ) := (hε.1 M).map_of_injective ι.injective
  let w : ℕ → ZMod M := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else 0
  have hw : ∀ i : ℕ, 3 ≤ i → w i = 0 := fun i hi => by
    simp only [w]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  obtain ⟨l, hl, hlv⟩ := ((hm.ab M).1 (fun d : Fin (m + 3) => w d.val)).2 (by
    rw [sum_fin_eq_first_three_terms w hw (m + 3) (by omega)]
    have := congrArg (fun n : ℕ => (n : ZMod M)) hs
    simp only [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_self, mul_zero] at this
    simpa [w] using this)
  have hT : Tri pr x M l := ⟨hl, fun d hd => by rw [hlv, hw _ hd], by
    simp only [hlv]
    rw [sum_fin_eq_first_three_terms (fun i => (w i).val) (fun i hi => by simp only [hw i hi, ZMod.val_zero]) (m + 3) (by omega)]
    simpa [w] using hs⟩
  obtain ⟨g, hg0, hReg, heig⟩ := hF l hT
  have hfix : ∀ γ ∈ Geo K Ω, γ (g * ∏ d : Fin (m + 2), r d ^ (lc_chi π l (ν d)).val) =
      g * ∏ d : Fin (m + 2), r d ^ (lc_chi π l (ν d)).val := fun γ hγ => by
    rw [map_mul, lineCharacter_kummer_prod_roots hK hy hL hk hζ hD hl γ hγ, ← mul_assoc, mul_comm (γ g), lc_chi,
      heig γ hγ _ (QuotientGroup.out_eq' _).symm]
  have hR : (∏ d : Fin (m + 2), r d ^ (lc_chi π l (ν d)).val) ^ (M : ℕ) = ∏ d : Fin (m + 2),
      (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y d)) ^ (lc_chi π l (ν d)).val := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun d _ => by rw [← pow_mul, mul_comm, pow_mul, (hD d).2.2.2.2.2.2]
  obtain ⟨OI, -, hAI, -⟩ := hL.2.2.2.2.2
  have hb := lt_sum_exponents_of_geometric_fixed y M _ hg0 hReg hR hfix hAI
  have hv : ∀ d : Fin (m + 2), (lc_chi π l (ν d)).val = (h * w d.val).val := fun d => by
    rw [lineCharacter_generator_eq hm hL hk hD hl d, hh d l hl, hlv, Fin.coe_castSucc]
  simp only [hv] at hb
  rw [sum_fin_eq_first_three_terms (fun i => (h * w i).val) (fun i hi => by simp only [hw i hi, mul_zero, ZMod.val_zero]) (m + 2)
    (by omega)] at hb
  simpa [w] using hb

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Un
