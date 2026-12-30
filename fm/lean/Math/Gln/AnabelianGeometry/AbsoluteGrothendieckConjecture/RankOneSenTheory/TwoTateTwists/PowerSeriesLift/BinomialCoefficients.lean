import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.PowerSeriesLift.Evaluation

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄
  MvPowerSeries

noncomputable section

section Gen

variable {R : Type} [CommRing R]

def finOneEmbedding₂ {h : ℕ} (i : Fin h) : Fin 1 ↪ Fin h := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

theorem coeff_subst_X_eq_ite {h : ℕ} (i : Fin h) (f : MvPowerSeries (Fin 1) R) (J : Fin h →₀ ℕ) :
    coeff J (subst (fun _ : Fin 1 => (X i : MvPowerSeries (Fin h) R)) f) =
      if J = Finsupp.single i (J i) then coeff (Finsupp.single 0 (J i)) f else 0 := by
  classical
  have hr : subst (fun _ : Fin 1 => (X i : MvPowerSeries (Fin h) R)) f = rename (finOneEmbedding₂ i) f := by
    rw [rename_eq_subst]; rfl
  rw [hr]
  split_ifs with hJ
  · conv_lhs => rw [hJ]
    rw [show Finsupp.single i (J i) = Finsupp.embDomain (finOneEmbedding₂ i) (Finsupp.single 0 (J i)) by
      rw [Finsupp.embDomain_single]; rfl]
    rw [coeff_embDomain_rename]
  · rw [coeff_rename_eq_zero]
    rintro ⟨x, hx⟩
    apply hJ
    rw [← hx, ← Finsupp.embDomain_eq_mapDomain]
    have hx0 : x = Finsupp.single 0 (x 0) :=
      Finsupp.ext fun s => by rw [Subsingleton.elim s 0]; simp
    rw [hx0, Finsupp.embDomain_single]
    show Finsupp.single i (x 0) = Finsupp.single i ((Finsupp.single i (x 0)) i)
    simp

end Gen

variable {p : ℕ} [hp : Fact p.Prime]

theorem coeff_binomialPower_eq_ite {h : ℕ} (i : Fin h) (c : ℤ_[p]) (J : Fin h →₀ ℕ) :
    coeff J (onePlusXPadicPow p i c) = if J = Finsupp.single i (J i) then Ring.choose c (J i) else 0 := by
  unfold onePlusXPadicPow
  rw [coeff_subst_X_eq_ite]
  split_ifs <;> simp [coeff_padicBinomialSeries]

theorem coeff_pw2 (t u : ℤ_[p]) (I J : ℕ) :
    coeff (Finsupp.single 0 I + Finsupp.single 1 J) (onePlusXPadicPow p (0 : Fin 2) t * onePlusXPadicPow p (1 : Fin 2) u) =
      Ring.choose t I * Ring.choose u J := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (Finsupp.single 0 I, Finsupp.single 1 J)]
  · rw [coeff_binomialPower_eq_ite, coeff_binomialPower_eq_ite]; simp
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [coeff_binomialPower_eq_ite, coeff_binomialPower_eq_ite]
    split_ifs with ha hb
    · exfalso; apply hne
      simp only at ha hb hab
      have h0 := congrArg (fun F => F 0) hab
      have h1 := congrArg (fun F => F 1) hab
      have ha1 : a 1 = 0 := by rw [ha]; simp
      have hb0 : b 0 = 0 := by rw [hb]; simp
      simp only [Finsupp.add_apply] at h0 h1
      simp at h0 h1
      rw [Prod.mk.injEq, ha, hb]
      constructor <;> congr 1 <;> omega
    · simp
    · simp
    · simp
  · intro h; exfalso; apply h; rw [Finset.HasAntidiagonal.mem_antidiagonal]

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
