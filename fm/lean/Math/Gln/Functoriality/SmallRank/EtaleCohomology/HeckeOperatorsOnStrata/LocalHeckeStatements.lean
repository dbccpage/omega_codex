import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.Localisation
section
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
variable {E : Type} [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E)
abbrev CosetFreeModule : Type := LocalGL4 w ⧸ KLf w →₀ ℤ
def hkT (j : ℕ) : Module.End ℤ (CosetFreeModule w) := UnitarySimilitudeShimura.CC.CosetHeckeOperator (KLf w) (UnitarySimilitudeShimura.HeckeIndicator₂ w 4 j)
def hlp (q : ℕ) : MvPolynomial ℕ ℤ :=
  hev q MvPolynomial.X ((q : MvPolynomial ℕ ℤ) ^ 2 * MvPolynomial.X 5 ^ 2) +
    (q : MvPolynomial ℕ ℤ) * MvPolynomial.X 5 * hod q MvPolynomial.X ((q : MvPolynomial ℕ ℤ) ^ 2 * MvPolynomial.X 5 ^ 2)
def HeckeEichlerShimuraOrdinary : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (α : Type)
  (π : LocalGL4 w ⧸ KLf w → α) (φ : LocalGL4 w ⧸ KLf w → LocalGL4 w ⧸ KLf w), Module.finrank (DefiniteUnitaryGroup.Ew E w) W = 2 →
  (∀ δ δ' : LocalGL4 w, SameInv W W δ δ' → π δ = π δ') → (∀ δ : LocalGL4 w, IsFLat W δ (φ δ).out) →
  ∃ θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End ℤ (α →₀ ℤ),
    (∀ j, j ≤ 4 → Finsupp.lmapDomain ℤ ℤ π ∘ₗ hkT w j = θ (MvPolynomial.X j) ∘ₗ Finsupp.lmapDomain ℤ ℤ π) ∧
    Finsupp.lmapDomain ℤ ℤ π ∘ₗ Finsupp.lmapDomain ℤ ℤ φ = θ (MvPolynomial.X 5) ∘ₗ Finsupp.lmapDomain ℤ ℤ π ∧
    θ (MvPolynomial.X 0) = 1 ∧ θ (hlp (UnitarySimilitudeShimura.qw w)) = 0
def HeckeActionNonOrdinary : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (α : Type)
  (π : LocalGL4 w ⧸ KLf w → α), W₁ ≤ W₂ → Module.finrank (DefiniteUnitaryGroup.Ew E w) W₁ ≤ 1 → 3 ≤ Module.finrank (DefiniteUnitaryGroup.Ew E w) W₂ →
  (∀ δ δ' : LocalGL4 w, SameInv W₁ W₂ δ δ' → π δ = π δ') →
  ∃ θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End ℤ (α →₀ ℤ),
    (∀ j, j ≤ 4 → Finsupp.lmapDomain ℤ ℤ π ∘ₗ hkT w j = θ (MvPolynomial.X j) ∘ₗ Finsupp.lmapDomain ℤ ℤ π) ∧
    θ (MvPolynomial.X 0) = 1 ∧ θ (UnitarySimilitudeShimura.CC.Pres 4 (UnitarySimilitudeShimura.qw w)) = 0
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
def IsStableStratum {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ} (c : CorrespondenceWithTrace Λ f) (s : ClosedPair X) : Prop := c.Adm s s
def latWt {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n} {E : Type} [Field E]
    [NumberField E] {w : AutomorphyLiftingStatement.Pl E} (G : Geo A w) (Λ : Type) [CommRing Λ] (ev : Module.End ℤ (CosetFreeModule w)) (p : G.P) (δ : LocalGL4 w) :
    A.Pts →₀ Λ :=
  Finsupp.mapRange (Int.cast : ℤ → Λ) (by simp)
    (Finsupp.mapDomain (fun x : LocalGL4 w ⧸ KLf w => (G.pt (G.act p x.out)).red) (ev (Finsupp.single (δ : LocalGL4 w ⧸ KLf w) 1)))
def Realise (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K]
  (n : ℕ) (A : SmoothAmbientOverTrait O K n) (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (G : Geo A w) [IsAlgClosed (ResidueField O)] [Good A.fs]
  (cl : ℕ → CorrespondenceWithTrace Λ A.fs), IsUnit (l : O) → (l : ResidueField O) ≠ 0 →
  (∀ j, 1 ≤ j → j ≤ 4 → (∀ x' x, (cl j).Rel x' x ↔ (G.T j).Rel x' x) ∧ IsProper (cl j).c₁ ∧
    ∀ (p : G.P) (μ : A.Pts →₀ Λ), {x' | (G.T j).Rel x' (G.pt p).red}.Finite →
      (∀ x', μ x' = (Nat.card {y : Sp O ⟶ (G.T j).C // y ≫ (G.T j).c₂ = (G.pt p).1 ∧
        ∃ r : A.Lifts, r.1 = y ≫ (G.T j).c₁ ∧ r.red = x'} : Λ)) → (cl j).IsCorrespondenceWeight (G.pt p).red μ) →
  (∀ x' x : A.Pts, (cl 5).Rel x' x ↔ x'.1 = x.1 ≫ G.F) →
  (∀ x : A.Pts, (cl 5).IsCorrespondenceWeight x (Finsupp.single (x.map G.F G.F_over) 1)) →
  (∀ s₂ s₁ (h : s₂.ClosedPairMapsTo G.F s₁), ∃ h' : (cl 5).Adm s₂ s₁, ∀ n y, (cl 5).IsCorrespondenceImage h' n y (localisedCohomologyPullback h n y)) →
  ∀ (s : ClosedPair A.Xs) (hs : ∀ j, 1 ≤ j → j ≤ 5 → IsStableStratum (cl j) s) (b : ℤ),
    ∃ θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ (LocallyClosedCohomology Λ s b),
      (∀ j (h : 1 ≤ j ∧ j ≤ 5) y, (cl j).IsCorrespondenceImage (hs j h.1 h.2) b y (θ (MvPolynomial.X j) y)) ∧
      θ (MvPolynomial.X 0) = 1 ∧ θ (hlp (UnitarySimilitudeShimura.qw w)) = 0 ∧
      (∀ (hS : s.ClosedPairMapsTo G.S.hom s), θ (MvPolynomial.X 4) = localisedCohomologyPullback hS b) ∧
      (s.T \ s.T' ⊆ G.Y \ G.B → θ (UnitarySimilitudeShimura.CC.Pres 4 (UnitarySimilitudeShimura.qw w)) = 0)
def ResultantIdealMembership : Prop := ∀ q : ℕ, eres q MvPolynomial.X ((q : MvPolynomial ℕ ℤ) ^ 2 * MvPolynomial.X 4) ^ 3 *
  eres q MvPolynomial.X ((q : MvPolynomial ℕ ℤ) ^ 4 * MvPolynomial.X 4) ∈ Ideal.span {hlp q,
    (MvPolynomial.X 5 ^ 2 - MvPolynomial.X 4) ^ 3 * (MvPolynomial.X 5 ^ 2 - (q : MvPolynomial ℕ ℤ) ^ 2 * MvPolynomial.X 4)}
end MiddleDegreeVanishing
end
end
section
open Polynomial
noncomputable section
namespace MiddleDegreeVanishing
namespace HeckeResultantFactor
section ring
variable {R : Type} [CommRing R] (q : ℕ) (t : ℕ → R)

theorem sub_dvd_eres_sub_eres (c u : R) : c - u ∣ eres q t c - eres q t u := by
  let s := satakeElementarySymmetric q t 1 * satakeElementarySymmetric q t 3 - satakeElementarySymmetric q t 4
  let m := satakeElementarySymmetric q t 1 ^ 2 * satakeElementarySymmetric q t 4 + satakeElementarySymmetric q t 3 ^ 2 - 2 * satakeElementarySymmetric q t 2 * satakeElementarySymmetric q t 4
  let P : R[X] := (X ^ 3 + C s * X ^ 2 + C (s * satakeElementarySymmetric q t 4) * X + C (satakeElementarySymmetric q t 4 ^ 3)) ^ 2 -
    X * (-(C (satakeElementarySymmetric q t 2) * X ^ 2) - C m * X - C (satakeElementarySymmetric q t 2 * satakeElementarySymmetric q t 4 ^ 2)) ^ 2
  have e : ∀ x, P.eval x = eres q t x := fun x => by
    simp only [P, eres, hev, hod, s, m, eval_sub, eval_add, eval_mul, eval_pow, eval_neg, eval_X, eval_C]
  rw [← e, ← e]
  exact sub_dvd_eval_sub c u P

theorem eres_eq_combination_sub_sq_hev_hod (y c : R) : ∃ a b, eres q t c =
    a * (c - y ^ 2) + b * (hev q t (y ^ 2) + y * hod q t (y ^ 2)) := by
  obtain ⟨z, hz⟩ := sub_dvd_eres_sub_eres q t c (y ^ 2)
  refine ⟨z, hev q t (y ^ 2) - y * hod q t (y ^ 2), ?_⟩
  have e : eres q t (y ^ 2) = hev q t (y ^ 2) ^ 2 - y ^ 2 * hod q t (y ^ 2) ^ 2 := rfl
  linear_combination hz + e

theorem comb {H A B E₁ E₂ x₁ y₁ x₂ y₂ : R} (h₁ : E₁ = x₁ * A + y₁ * H) (h₂ : E₂ = x₂ * B + y₂ * H) :
    E₁ ^ 3 * E₂ ∈ Ideal.span {H, A ^ 3 * B} := by
  rw [Ideal.mem_span_pair]
  refine ⟨y₂ * (x₁ * A + y₁ * H) ^ 3 + x₂ * B * (3 * x₁ ^ 2 * A ^ 2 * y₁ + 3 * x₁ * A * y₁ ^ 2 * H + y₁ ^ 3 * H ^ 2),
    x₁ ^ 3 * x₂, ?_⟩
  rw [h₁, h₂]; ring

theorem eres_eq_prod_pair_sq_sub {a b c d : R} (x : R) (h₁ : satakeElementarySymmetric q t 1 = a + b + c + d)
    (h₂ : satakeElementarySymmetric q t 2 = a * b + a * c + a * d + b * c + b * d + c * d)
    (h₃ : satakeElementarySymmetric q t 3 = a * b * c + a * b * d + a * c * d + b * c * d) (h₄ : satakeElementarySymmetric q t 4 = a * b * c * d) :
    eres q t x = ((a * b) ^ 2 - x) * ((a * c) ^ 2 - x) * ((a * d) ^ 2 - x) * ((b * c) ^ 2 - x) *
      ((b * d) ^ 2 - x) * ((c * d) ^ 2 - x) := by
  simp only [eres, hev, hod, h₁, h₂, h₃, h₄]
  ring
end ring
section field
variable {k : Type} [Field k]

theorem quartic_coeffs_eq {a₄ a₃ a₂ a₁ a₀ b₄ b₃ b₂ b₁ b₀ : k}
    (h : C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ =
      (C b₄ * X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ : k[X])) :
    a₃ = b₃ ∧ a₂ = b₂ ∧ a₁ = b₁ ∧ a₀ = b₀ := by
  have c := fun n => congrArg (fun p => coeff p n) h
  have c3 := c 3
  have c2 := c 2
  have c1 := c 1
  have c0 := c 0
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at c3 c2 c1 c0
  norm_num at c3 c2 c1 c0
  exact ⟨c3, c2, c1, c0⟩

theorem vieta {q : ℕ} {t : ℕ → k} {α : Fin 4 → k} (h : UnitarySimilitudeShimura.hpoly 4 q t = ∏ i, (X - C (α i))) :
    satakeElementarySymmetric q t 1 = α 0 + α 1 + α 2 + α 3 ∧
    satakeElementarySymmetric q t 2 = α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3 ∧
    satakeElementarySymmetric q t 3 = α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3 ∧
    satakeElementarySymmetric q t 4 = α 0 * α 1 * α 2 * α 3 := by
  have hr : ∏ i, (X - C (α i)) = C 1 * X ^ 4 + C (-(α 0 + α 1 + α 2 + α 3)) * X ^ 3 +
      C (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3) * X ^ 2 +
      C (-(α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3)) * X +
      C (α 0 * α 1 * α 2 * α 3) := by
    rw [Fin.prod_univ_four]
    simp only [map_add, map_mul, map_neg, map_one]
    ring
  have hl : UnitarySimilitudeShimura.hpoly 4 q t = C (t 0) * X ^ 4 + C (-(t 1)) * X ^ 3 + C ((q : k) * t 2) * X ^ 2 +
      C (-((q : k) ^ 3 * t 3)) * X + C ((q : k) ^ 6 * t 4) := by
    simp only [UnitarySimilitudeShimura.hpoly, Finset.sum_range_succ, Finset.sum_range_zero, ← C_mul_X_pow_eq_monomial]
    norm_num
  rw [hl, hr] at h
  obtain ⟨c3, c2, c1, c0⟩ := quartic_coeffs_eq h
  simp only [satakeElementarySymmetric]
  norm_num
  exact ⟨neg_injective c3, c2, neg_injective c1, c0⟩

theorem pres_eig {N : ℕ} (q : ℕ) (t : ℕ → k) (α : Fin N → k) (h : UnitarySimilitudeShimura.hpoly N q t = ∏ i, (X - C (α i))) :
    MvPolynomial.aeval t (UnitarySimilitudeShimura.CC.Pres N q) = ∏ i, ∏ j, ((q : k) * α i - α j) := by
  rw [UnitarySimilitudeShimura.CC.Pres_aeval, h]
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin N)), (X - C (α i)).Monic := fun i _ => monic_X_sub_C _
  have hd : (∏ i, (X - C (α i))).natDegree = N := by
    rw [natDegree_prod_of_monic _ _ hm]; simp
  have hg : ((∏ i, (X - C (α i))).comp (C (q : k) * X)).natDegree ≤ N := by
    refine natDegree_comp_le.trans ?_
    rw [hd]
    calc _ ≤ N * 1 := Nat.mul_le_mul le_rfl ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ = N := mul_one N
  conv_lhs => enter [3]; rw [← hd]
  rw [resultant_prod_left _ _ _ _ (by simp) hg]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hg, eval_comp]
  simp [eval_prod]

theorem fac₁ {P Q T r : k} (hP : P ≠ 0) (hPQ : P * Q = r ^ 6 * T) (hne : Q ≠ r ^ 4 * P) : P ^ 2 - r ^ 2 * T ≠ 0 :=
  fun h => hne (mul_left_cancel₀ hP (by linear_combination hPQ - r ^ 4 * h))

theorem fac₂ {P Q T r : k} (hP : P ≠ 0) (hPQ : P * Q = r ^ 6 * T) (hne : Q ≠ r ^ 2 * P) : P ^ 2 - r ^ 4 * T ≠ 0 :=
  fun h => hne (mul_left_cancel₀ hP (by linear_combination hPQ - r ^ 2 * h))
end field
end HeckeResultantFactor
open HeckeResultantFactor

theorem eAlg : ResultantIdealMembership := by
  intro q
  let Y : MvPolynomial ℕ ℤ := MvPolynomial.X 5
  let S : MvPolynomial ℕ ℤ := MvPolynomial.X 4
  let r : MvPolynomial ℕ ℤ := q
  have hy : r ^ 2 * Y ^ 2 = (r * Y) ^ 2 := by ring
  have hH : hlp q = hev q MvPolynomial.X ((r * Y) ^ 2) + r * Y * hod q MvPolynomial.X ((r * Y) ^ 2) := by
    rw [hlp]; exact congrArg₂ _ (by rw [← hy]) (by rw [← hy])
  obtain ⟨a₁, b₁, h₁⟩ := eres_eq_combination_sub_sq_hev_hod q MvPolynomial.X (r * Y) (r ^ 2 * S)
  obtain ⟨a₂, b₂, h₂⟩ := eres_eq_combination_sub_sq_hev_hod q MvPolynomial.X (r * Y) (r ^ 4 * S)
  rw [← hH] at h₁ h₂
  exact comb (x₁ := -(a₁ * r ^ 2)) (y₁ := b₁) (x₂ := -(a₂ * r ^ 2)) (y₂ := b₂)
    (h₁.trans (by simp only [Y, S, r]; ring)) (h₂.trans (by simp only [Y, S, r]; ring))

theorem genNe : GenNe := by
  intro k _ q t α _ hp h0 hne hσ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := vieta hp
  have hT : ((q : k)) ^ 6 * t 4 = α 0 * α 1 * α 2 * α 3 := by
    rw [← h₄]; simp [satakeElementarySymmetric]
  have hs : ∀ f : Fin 4 → Fin 4, Function.Bijective f → α (f 2) * α (f 3) ≠ 0 ∧
      α (f 0) * α (f 1) ≠ (q : k) ^ 2 * (α (f 2) * α (f 3)) ∧ α (f 0) * α (f 1) ≠ (q : k) ^ 4 * (α (f 2) * α (f 3)) :=
    fun f hf => ⟨mul_ne_zero (h0 _) (h0 _), hσ (Equiv.ofBijective f hf)⟩
  have s₁ := hs ![2, 3, 0, 1] (by decide)
  have s₂ := hs ![1, 3, 0, 2] (by decide)
  have s₃ := hs ![1, 2, 0, 3] (by decide)
  have s₄ := hs ![0, 3, 1, 2] (by decide)
  have s₅ := hs ![0, 2, 1, 3] (by decide)
  have s₆ := hs ![0, 1, 2, 3] (by decide)
  simp only [Matrix.cons_val] at s₁ s₂ s₃ s₄ s₅ s₆
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · rw [pres_eig q t α hp]
    exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hne j i).symm
  · rw [eres_eq_prod_pair_sq_sub q t _ h₁ h₂ h₃ h₄]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_
    · exact fac₁ s₁.1 (by rw [hT]; ring) s₁.2.2
    · exact fac₁ s₂.1 (by rw [hT]; ring) s₂.2.2
    · exact fac₁ s₃.1 (by rw [hT]; ring) s₃.2.2
    · exact fac₁ s₄.1 (by rw [hT]; ring) s₄.2.2
    · exact fac₁ s₅.1 (by rw [hT]; ring) s₅.2.2
    · exact fac₁ s₆.1 (by rw [hT]; ring) s₆.2.2
  · rw [eres_eq_prod_pair_sq_sub q t _ h₁ h₂ h₃ h₄]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_
    · exact fac₂ s₁.1 (by rw [hT]; ring) s₁.2.1
    · exact fac₂ s₂.1 (by rw [hT]; ring) s₂.2.1
    · exact fac₂ s₃.1 (by rw [hT]; ring) s₃.2.1
    · exact fac₂ s₄.1 (by rw [hT]; ring) s₄.2.1
    · exact fac₂ s₅.1 (by rw [hT]; ring) s₅.2.1
    · exact fac₂ s₆.1 (by rw [hT]; ring) s₆.2.1
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def HeckeCommutesWithBaseChange (Λ : Type) [CommRing Λ] : Prop := ∀ {X X' C C' : SmallScheme₂} (d₁ d₂ : C ⟶ X) [IsFinite d₂] [Etale d₂] (b : X' ⟶ X)
  (bC : C' ⟶ C) (c₁ c₂ : C' ⟶ X'), IsPullback bC c₂ d₂ b → c₁ ≫ b = bC ≫ d₁ → ∀ (n : ℤ) (T : Module.End Λ (EtaleHypercohomology (done Λ X) n))
  (T' : Module.End Λ (EtaleHypercohomology (done Λ X') n)), IsHecke Λ d₁ d₂ n T → IsHecke Λ c₁ c₂ n T' →
  ∀ y, T' (puL Λ b n y) = puL Λ b n (T y)
def SmoothBaseChangeFieldExt (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ {K K' : Type} [Field K] [IsAlgClosed K] [Field K'] [IsAlgClosed K']
  (σ : K →+* K') {X X' : SmallScheme₂} (f : X ⟶ Sp K) [Smooth f] [IsQuasiCompactSeparated X] (f' : X' ⟶ Sp K') (b : X' ⟶ X), (l : K) ≠ 0 →
  IsPullback b f' f (specMapOfRingHom₂ σ) → ∀ n, Function.Bijective (puL Λ b n)
end MiddleDegreeVanishing
end
end
section
open MvPolynomial
noncomputable section
namespace MiddleDegreeVanishing
namespace HeckeVariableTruncation
def tr (k : ℕ) : ℕ → MvPolynomial ℕ ℤ := fun j => if j ≤ k then X j else 0
theorem ringHom_map_eres {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : ℕ) (t : ℕ → R) (c : R) :
    f (eres q t c) = eres q (f ∘ t) (f c) := by
  simp [eres, hev, hod, satakeElementarySymmetric, map_add, map_mul, map_sub, map_pow, map_neg, map_ofNat]
theorem eres_congr_of_le_four {R : Type} [CommRing R] (q : ℕ) (t t' : ℕ → R) (h : ∀ j, j ≤ 4 → t j = t' j) (c : R) :
    eres q t c = eres q t' c := by
  simp [eres, hev, hod, satakeElementarySymmetric, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]
theorem pres_congr {R : Type} [CommRing R] (q : ℕ) (t t' : ℕ → R) (h : ∀ j, j ≤ 4 → t j = t' j) :
    aeval t (UnitarySimilitudeShimura.CC.Pres 4 q) = aeval t' (UnitarySimilitudeShimura.CC.Pres 4 q) := by
  rw [UnitarySimilitudeShimura.CC.Pres_aeval, UnitarySimilitudeShimura.CC.Pres_aeval]
  have : UnitarySimilitudeShimura.hpoly 4 q t = UnitarySimilitudeShimura.hpoly 4 q t' := by
    unfold UnitarySimilitudeShimura.hpoly
    exact Finset.sum_congr rfl fun j hj => by rw [h j (by simp at hj; omega)]
  rw [this]
theorem genEl_congr {R : Type} [CommRing R] (q : ℕ) (t t' : ℕ → R) (h : ∀ j, j ≤ 4 → t j = t' j) :
    genericHeckeElement₃ q t = genericHeckeElement₃ q t' := by
  unfold genericHeckeElement₃
  rw [pres_congr q t t' h, eres_congr_of_le_four q t t' h, eres_congr_of_le_four q t t' h, h 4 (by omega)]
def pD (q : ℕ) : MvPolynomial ℕ ℤ := UnitarySimilitudeShimura.CC.Pres 4 q
def pE (q : ℕ) : MvPolynomial ℕ ℤ :=
  eres q X ((q : MvPolynomial ℕ ℤ) ^ 2 * X 4) ^ 3 * eres q X ((q : MvPolynomial ℕ ℤ) ^ 4 * X 4)
def pR (q : ℕ) : MvPolynomial ℕ ℤ := UnitarySimilitudeShimura.CC.Pres 4 q ^ 2 * eres q X ((q : MvPolynomial ℕ ℤ) ^ 4 * X 4) ^ 2
theorem aeval_eres_X {R : Type} [CommRing R] (q : ℕ) (t : ℕ → R) (c : MvPolynomial ℕ ℤ) :
    aeval t (eres q X c) = eres q t (aeval t c) := by
  have := ringHom_map_eres (aeval t).toRingHom q X c
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [this]
  congr 1
  funext j
  simp
theorem aeval_gen {R : Type} [CommRing R] (q : ℕ) (t : ℕ → R) :
    aeval t (pD q * pE q * pR q) = genericHeckeElement₃ q t ^ 3 := by
  simp only [pD, pE, pR, genericHeckeElement₃, map_mul, map_pow, aeval_eres_X, map_natCast, aeval_X]
  ring
theorem tr_X (k : ℕ) (hk : 4 ≤ k) : ∀ j, j ≤ 4 → tr k j = X j := fun j hj => by simp [tr, show j ≤ k by omega]
theorem aeval_truncation_pD (k : ℕ) (hk : 4 ≤ k) (q : ℕ) : aeval (tr k) (pD q) = pD q := by
  rw [pD]
  exact (pres_congr q (tr k) X (tr_X k hk)).trans (aeval_X_left_apply _)
theorem aeval_tr_eres (k : ℕ) (hk : 4 ≤ k) (q : ℕ) (c : MvPolynomial ℕ ℤ) :
    aeval (tr k) (eres q X c) = eres q X (aeval (tr k) c) := by
  exact (aeval_eres_X q (tr k) c).trans (eres_congr_of_le_four q (tr k) X (tr_X k hk) _)
theorem tr_4 (k : ℕ) (hk : 4 ≤ k) (q : ℕ) (m : ℕ) :
    aeval (tr k) ((q : MvPolynomial ℕ ℤ) ^ m * X 4) = (q : MvPolynomial ℕ ℤ) ^ m * X 4 := by
  simp [tr_X k hk 4 le_rfl]
theorem aeval_truncation_pE (k : ℕ) (hk : 4 ≤ k) (q : ℕ) : aeval (tr k) (pE q) = pE q := by
  simp only [pE, map_mul, map_pow, aeval_tr_eres k hk, tr_4 k hk]
theorem aeval_truncation_pR (k : ℕ) (hk : 4 ≤ k) (q : ℕ) : aeval (tr k) (pR q) = pR q := by
  simp only [pR, map_mul, map_pow, aeval_tr_eres k hk, tr_4 k hk]
  rw [← pD, aeval_truncation_pD k hk]
end HeckeVariableTruncation
end MiddleDegreeVanishing
end
end
