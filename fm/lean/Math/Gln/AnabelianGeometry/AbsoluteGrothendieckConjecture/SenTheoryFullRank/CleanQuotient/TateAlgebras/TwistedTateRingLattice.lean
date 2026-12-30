import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.TwistedGroupRing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.Exponential

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

structure twistedTateData (p : ℕ) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] where
  norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹
  Λ : Type
  [instΛ : AddCommGroup Λ]
  ι : Type
  [instι : AddCommGroup ι]
  [instιF : Fintype ι]
  [instιD : DecidableEq ι]
  pr : Λ →+ ι
  rep : ι → Λ
  projRep : ∀ a, pr (rep a) = a
  rep_zero : rep 0 = 0
  σ : Type
  [instσF : Fintype σ]
  [instσD : DecidableEq σ]
  r : σ → ℝ
  r_pos : ∀ i, 0 < r i
  y : Λ →+ polyradiusTateAlgebra₂ K σ r
  y_small : ∀ t, pr t = 0 → mvPowerSeriesGaussNorm r (y t).val < expConvergenceRadius p

attribute [instance] twistedTateData.instΛ twistedTateData.instι twistedTateData.instιF twistedTateData.instιD
  twistedTateData.instσF twistedTateData.instσD

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CharZero K] [CompleteSpace K] (D : twistedTateData p K)

instance twistedTateData.instPos : posPolyradius D.r := ⟨D.r_pos⟩

theorem twistedTateData.y_small' (t : D.Λ) (ht : D.pr t = 0) : ‖D.y t‖ < expConvergenceRadius p := D.y_small t ht

abbrev twistedTateData.TwistedTateAmbientAlgebra := polyradiusTateAlgebra₂ K D.σ D.r

def twistedTateData.dl (a b : D.ι) : D.Λ := D.rep a + D.rep b - D.rep (a + b)

theorem twistedTateData.pr_dl_eq_zero (a b : D.ι) : D.pr (D.dl a b) = 0 := by
  unfold twistedTateData.dl
  rw [map_sub, map_add, D.projRep, D.projRep, D.projRep, sub_self]

theorem twistedTate_bexp_zero : tateAlgebrasDef1 (K := K) (0 : D.TwistedTateAmbientAlgebra) = 1 := by
  unfold tateAlgebrasDef1
  rw [tsum_eq_single 0 (fun k hk => by rw [zero_pow hk, smul_zero])]
  simp

theorem pr_sub_rep_pr_eq_zero (b : D.Λ) : D.pr (b - D.rep (D.pr b)) = 0 := by
  rw [map_sub, D.projRep, sub_self]

theorem dl_zero_left (b : D.ι) : D.dl 0 b = 0 := by
  unfold twistedTateData.dl
  rw [D.rep_zero, zero_add, zero_add, sub_self]

theorem twistedTate_dl_comm (a b : D.ι) : D.dl a b = D.dl b a := by
  unfold twistedTateData.dl
  rw [add_comm (D.rep a), add_comm a b]

theorem dl_cocycle_identity (a b d : D.ι) :
    D.dl a b + D.dl (a + b) d = D.dl b d + D.dl a (b + d) := by
  unfold twistedTateData.dl
  rw [add_assoc a b d]
  abel

theorem exp_mul_of_pr_eq_zero (s t : D.Λ) (hs : D.pr s = 0) (ht : D.pr t = 0) :
    tateAlgebrasDef1 (K := K) (D.y s) * tateAlgebrasDef1 (K := K) (D.y t) = tateAlgebrasDef1 (K := K) (D.y (s + t)) := by
  rw [map_add, tateAlgebras_lemma1 p D.norm_p _ _ (D.y_small' s hs) (D.y_small' t ht)]

def twistedTateData.expTwoCocycle : symmetricTwoCocycle D.ι D.TwistedTateAmbientAlgebra where
  c a b := tateAlgebrasDef1 (K := K) (D.y (D.dl a b))
  comm a b := by
    change tateAlgebrasDef1 (K := K) (D.y (D.dl a b)) = tateAlgebrasDef1 (K := K) (D.y (D.dl b a))
    rw [twistedTate_dl_comm D a b]
  zero b := by
    change tateAlgebrasDef1 (K := K) (D.y (D.dl 0 b)) = 1
    rw [dl_zero_left D b, map_zero, twistedTate_bexp_zero D]
  assoc a b d := by
    change tateAlgebrasDef1 (K := K) (D.y (D.dl a b)) * tateAlgebrasDef1 (K := K) (D.y (D.dl (a + b) d)) =
      tateAlgebrasDef1 (K := K) (D.y (D.dl b d)) * tateAlgebrasDef1 (K := K) (D.y (D.dl a (b + d)))
    rw [exp_mul_of_pr_eq_zero D _ _ (D.pr_dl_eq_zero a b) (D.pr_dl_eq_zero (a + b) d),
      exp_mul_of_pr_eq_zero D _ _ (D.pr_dl_eq_zero b d) (D.pr_dl_eq_zero a (b + d)), dl_cocycle_identity D a b d]

theorem twistedTateData.norm_coc_c_le_one (a b : D.ι) : ‖D.expTwoCocycle.c a b‖ ≤ 1 :=
  (tateAlgebras_lemma6 p D.norm_p _ (D.y_small' _ (D.pr_dl_eq_zero a b))).le

instance twistedTateData.instFact : Fact (∀ a b, ‖D.expTwoCocycle.c a b‖ ≤ 1) := ⟨D.norm_coc_c_le_one⟩

abbrev twistedTateData.R := twistedGroupRing D.expTwoCocycle

theorem twistedGroupRing_norm_single (a : D.ι) (x : D.TwistedTateAmbientAlgebra) : ‖twistedGroupRing.single D.expTwoCocycle a x‖ = ‖x‖ := by
  apply le_antisymm
  · refine (twistedGroupRing.norm_le_iff D.expTwoCocycle _ _ (norm_nonneg x)).2 fun k => ?_
    show ‖(if k = a then x else 0)‖ ≤ ‖x‖
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg x
  · have h1 := twistedGroupRing.norm_co_le D.expTwoCocycle (twistedGroupRing.single D.expTwoCocycle a x) a
    have h2 : (twistedGroupRing.single D.expTwoCocycle a x).co D.expTwoCocycle a = x := by
      simp [twistedGroupRing.single, twistedGroupRing.co]
    rw [h2] at h1
    exact h1

def twistedTateData.u (b : D.Λ) : D.R :=
  twistedGroupRing.single D.expTwoCocycle (D.pr b) (tateAlgebrasDef1 (K := K) (D.y (b - D.rep (D.pr b))))

theorem twistedTateData.u_add (b b' : D.Λ) : D.u (b + b') = D.u b * D.u b' := by
  unfold twistedTateData.u
  rw [twistedGroupRing.single_mul_single]
  change twistedGroupRing.single D.expTwoCocycle (D.pr (b + b')) (tateAlgebrasDef1 (K := K) (D.y (b + b' - D.rep (D.pr (b + b'))))) =
    twistedGroupRing.single D.expTwoCocycle (D.pr b + D.pr b')
      (tateAlgebrasDef1 (K := K) (D.y (D.dl (D.pr b) (D.pr b'))) *
        tateAlgebrasDef1 (K := K) (D.y (b - D.rep (D.pr b))) * tateAlgebrasDef1 (K := K) (D.y (b' - D.rep (D.pr b'))))
  have hk : D.pr (b + b') = D.pr b + D.pr b' := map_add D.pr b b'
  have harg : b + b' - D.rep (D.pr b + D.pr b') =
      D.dl (D.pr b) (D.pr b') + (b - D.rep (D.pr b)) + (b' - D.rep (D.pr b')) := by
    unfold twistedTateData.dl
    abel
  have hs : D.pr (D.dl (D.pr b) (D.pr b') + (b - D.rep (D.pr b))) = 0 := by
    rw [map_add, D.pr_dl_eq_zero, pr_sub_rep_pr_eq_zero D b, add_zero]
  rw [exp_mul_of_pr_eq_zero D _ _ (D.pr_dl_eq_zero (D.pr b) (D.pr b')) (pr_sub_rep_pr_eq_zero D b),
    exp_mul_of_pr_eq_zero D _ _ hs (pr_sub_rep_pr_eq_zero D b'), hk, harg]

theorem twistedTateData.u_zero : D.u 0 = 1 := by
  unfold twistedTateData.u
  rw [map_zero, D.rep_zero, sub_zero, map_zero, twistedTate_bexp_zero D]
  rfl

theorem twistedTateData.u_rep (a : D.ι) : D.u (D.rep a) = twistedGroupRing.single D.expTwoCocycle a 1 := by
  unfold twistedTateData.u
  rw [D.projRep, sub_self, map_zero, twistedTate_bexp_zero D]

theorem twistedTateData.u_ker (t : D.Λ) (ht : D.pr t = 0) :
    D.u t = twistedGroupRing.incl D.expTwoCocycle (tateAlgebrasDef1 (K := K) (D.y t)) := by
  unfold twistedTateData.u
  rw [ht, D.rep_zero, sub_zero]
  rfl

theorem twistedTateData.norm_u (b : D.Λ) : ‖D.u b‖ = 1 :=
  (twistedGroupRing_norm_single D _ _).trans
    (tateAlgebras_lemma6 p D.norm_p _ (D.y_small' _ (pr_sub_rep_pr_eq_zero D b)))

def twistedTateData.der (DΩ : D.TwistedTateAmbientAlgebra →+ D.TwistedTateAmbientAlgebra) (β : D.Λ →+ D.TwistedTateAmbientAlgebra) : D.R →+ D.R :=
  twistedGroupRing.der D.expTwoCocycle DΩ (fun a => β (D.rep a))

theorem twistedTateData.der_mul (DΩ : D.TwistedTateAmbientAlgebra →+ D.TwistedTateAmbientAlgebra) (hD : ∀ x y, DΩ (x * y) = DΩ x * y + x * DΩ y)
    (hDs : ∀ (c : K) (x : D.TwistedTateAmbientAlgebra), DΩ (c • x) = c • DΩ x) (Cd : ℝ) (hb : ∀ x, ‖DΩ x‖ ≤ Cd * ‖x‖)
    (β : D.Λ →+ D.TwistedTateAmbientAlgebra) (hβ : ∀ t, DΩ (D.y t) = β t) (x y : D.R) :
    D.der DΩ β (x * y) = D.der DΩ β x * y + x * D.der DΩ β y := by
  refine twistedGroupRing.der_mul D.expTwoCocycle DΩ hD (fun a => β (D.rep a)) (fun a b => ?_) x y
  change DΩ (tateAlgebrasDef1 (K := K) (D.y (D.dl a b))) =
    (β (D.rep a) + β (D.rep b) - β (D.rep (a + b))) * tateAlgebrasDef1 (K := K) (D.y (D.dl a b))
  have hdl : β (D.dl a b) = β (D.rep a) + β (D.rep b) - β (D.rep (a + b)) := by
    unfold twistedTateData.dl
    rw [map_sub β, map_add β]
  rw [tateAlgebras_lemma2 p D.norm_p DΩ hD hDs Cd hb _ (D.y_small' _ (D.pr_dl_eq_zero a b)), hβ, hdl]

theorem twistedTateData.der_u (DΩ : D.TwistedTateAmbientAlgebra →+ D.TwistedTateAmbientAlgebra) (hD : ∀ x y, DΩ (x * y) = DΩ x * y + x * DΩ y)
    (hDs : ∀ (c : K) (x : D.TwistedTateAmbientAlgebra), DΩ (c • x) = c • DΩ x) (Cd : ℝ) (hb : ∀ x, ‖DΩ x‖ ≤ Cd * ‖x‖)
    (β : D.Λ →+ D.TwistedTateAmbientAlgebra) (hβ : ∀ t, DΩ (D.y t) = β t) (b : D.Λ) :
    D.der DΩ β (D.u b) = twistedGroupRing.incl D.expTwoCocycle (β b) * D.u b := by
  have hE := tateAlgebras_lemma2 p D.norm_p DΩ hD hDs Cd hb (D.y (b - D.rep (D.pr b)))
    (D.y_small' _ (pr_sub_rep_pr_eq_zero D b))
  rw [hβ, map_sub β] at hE
  change twistedGroupRing.der D.expTwoCocycle DΩ (fun a => β (D.rep a))
      (twistedGroupRing.single D.expTwoCocycle (D.pr b) (tateAlgebrasDef1 (K := K) (D.y (b - D.rep (D.pr b))))) =
    twistedGroupRing.single D.expTwoCocycle 0 (β b) *
      twistedGroupRing.single D.expTwoCocycle (D.pr b) (tateAlgebrasDef1 (K := K) (D.y (b - D.rep (D.pr b))))
  rw [twistedGroupRing.single_mul_single, D.expTwoCocycle.zero, zero_add, one_mul]
  funext k
  change β (D.rep k) * (if k = D.pr b then tateAlgebrasDef1 (K := K) (D.y (b - D.rep (D.pr b))) else 0) +
      DΩ (if k = D.pr b then tateAlgebrasDef1 (K := K) (D.y (b - D.rep (D.pr b))) else 0) =
    if k = D.pr b then β b * tateAlgebrasDef1 (K := K) (D.y (b - D.rep (D.pr b))) else 0
  split_ifs with h
  · subst h
    rw [hE]
    ring
  · rw [mul_zero, map_zero, add_zero]

theorem twistedTateData.der_alg (DΩ : D.TwistedTateAmbientAlgebra →+ D.TwistedTateAmbientAlgebra) (β : D.Λ →+ D.TwistedTateAmbientAlgebra)
    (hc : ∀ c : K, DΩ (algebraMap K D.TwistedTateAmbientAlgebra c) = 0) (c : K) :
    D.der DΩ β (algebraMap K D.R c) = 0 := by
  change twistedGroupRing.der D.expTwoCocycle DΩ (fun a => β (D.rep a)) (twistedGroupRing.incl D.expTwoCocycle (algebraMap K D.TwistedTateAmbientAlgebra c)) = 0
  rw [twistedGroupRing.der_incl D.expTwoCocycle DΩ _ (by rw [D.rep_zero, map_zero]), hc, map_zero]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U
