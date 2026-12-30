import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.LocalCondition
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.SplitPlaces
set_option autoImplicit false
open scoped Matrix Classical Pointwise
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGaloisProofs.AdjointSelmerVanishing
variable {p : ℕ} [Fact p.Prime]

theorem card_Mx_eq_pow (E : Cf p) (m : ℕ) : Nat.card (Mx E m) = Nat.card (IntegersModPrimePow₃ E m) ^ (p * p) := by
  simp [Mx, Matrix, Nat.card_fun, pow_mul]

theorem count_upper (hSC : GreenbergWilesSelmerCount) (hLD : LocDeg) (hCC : ComplexConjugationFixedCount) (E : Cf p) (δ s : Qb) (F : Fld)
    (r₀ : Rep p (OE E)) (V : Finset (Ideal Zb)) (m : ℕ) (hm : 1 ≤ m) (fd : FiniteDimensional ℚ_[p] E)
    (hOm : Finite (IntegersModPrimePow₃ E m)) (hp2 : p ≠ 2) (ok : Ok δ s F) (hl : IsLift δ s F r₀)
    (hu : UnrOff δ F (fun P => (p : Zb) ∈ P) r₀) (hV : ArtinGalois.Sel.Reps p F V) (d : Ideal Zb → ℕ)
    (w : ∀ P, Fin (d P) → G → Matrix (Fin p) (Fin p) (OE E))
    (hd : ∀ P ∈ V, d P ≤ p ^ 2 + (Gal F).relIndex (Dec P) * (p * (p - 1) / 2))
    (hw : ∀ P ∈ V, (∀ i, IsContinuousIntegralCocycle E δ r₀ (loc F P) (w P i) ∧ cut (loc F P) (w P i) = w P i) ∧
      ∀ x, cut (loc F P) (fun g => aO E δ r₀ g x - x) ∈ Submodule.span (OE E) (Set.range (w P))) :
    (TorsionSelmerCocycles p F (fun g => am E δ r₀ m g) V (fun P => ReducedSpan E m (w P))).Finite ∧
    (TorsionDualSelmerCocycles p m F (fun g => am E δ r₀ m g) V (fun P => ReducedSpan E m (w P))).Finite ∧
    (TorsionSelmerCocycles p F (fun g => am E δ r₀ m g) V (fun P => ReducedSpan E m (w P))).ncard ≤
      (TorsionDualSelmerCocycles p m F (fun g => am E δ r₀ m g) V (fun P => ReducedSpan E m (w P))).ncard := by
  have hF : FiniteDimensional ℚ F := ok.tr.1
  obtain ⟨h1, h2, -, h4⟩ := hSC p m F (Mx E m) (fun g => am E δ r₀ m g) V (fun P => ReducedSpan E m (w P))
    (Nat.card (IntegersModPrimePow₃ E m) ^ (p * (p - 1) / 2)) (modAm E δ s F r₀ m hm fd hOm hp2 ok hl hu) (totReal_of ok.tr) hV
    (fun c hc => hCC p δ s F E r₀ m hp2 ok hl c hc)
    (fun P hP => localCondition_cocycle_and_coboundary_mem E δ r₀ F P m (w P) (hw P hP).1 (hw P hP).2)
  refine ⟨h1, h2, ?_⟩
  set q := Nat.card (IntegersModPrimePow₃ E m)
  have hq : 0 < q := Nat.card_pos
  set t := p * (p - 1) / 2
  have hL : ∏ P ∈ V, Nat.card (ReducedSpan E m (w P)) ≤ q ^ (V.card * (p * p) + t * Module.finrank ℚ F) := by
    calc ∏ P ∈ V, Nat.card (ReducedSpan E m (w P)) ≤ ∏ P ∈ V, q ^ (d P) :=
          Finset.prod_le_prod' fun P _ => card_Lm E m (w P)
      _ = q ^ (∑ P ∈ V, d P) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := by
        refine Nat.pow_le_pow_right hq ?_
        calc ∑ P ∈ V, d P ≤ ∑ P ∈ V, (p ^ 2 + (Gal F).relIndex (Dec P) * t) := Finset.sum_le_sum hd
          _ = V.card * (p * p) + t * ∑ P ∈ V, (Gal F).relIndex (Dec P) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.sum_mul]; ring
          _ ≤ _ := by gcongr; exact hLD p F V hF hV
  have hK : (q ^ t) ^ Module.finrank ℚ F * Nat.card (Mx E m) ^ V.card =
      q ^ (V.card * (p * p) + t * Module.finrank ℚ F) := by
    rw [card_Mx_eq_pow, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  have hpos : 0 < q ^ (V.card * (p * p) + t * Module.finrank ℚ F) := pow_pos hq _
  have := h4.trans (Nat.mul_le_mul_left _ hL)
  rw [mul_assoc, hK] at this
  exact Nat.le_of_mul_le_mul_right this hpos

end ArtinGaloisProofs.AdjointSelmerVanishing
