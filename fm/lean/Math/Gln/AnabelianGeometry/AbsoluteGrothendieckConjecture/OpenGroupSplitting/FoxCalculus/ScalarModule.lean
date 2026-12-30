import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
noncomputable section

variable (p : ℕ) [Fact p.Prime] (h : ℕ)

def multiplicativeTruncatedSeries (k : ℕ) : Type := Multiplicative (truncatedSeriesRing p h k)

instance (k : ℕ) : CommGroup (multiplicativeTruncatedSeries p h k) := inferInstanceAs (CommGroup (Multiplicative _))
instance (k : ℕ) : Finite (multiplicativeTruncatedSeries p h k) := inferInstanceAs (Finite (truncatedSeriesRing p h k))

instance fx_act (k : ℕ) : MulDistribMulAction (exponentGroupModPow p h k) (multiplicativeTruncatedSeries p h k) where
  smul c n := Multiplicative.ofAdd
    (truncatedBinomialMonomial p h k (Multiplicative.toAdd (α := Fin h → ZMod (p ^ k)) c) *
      Multiplicative.toAdd (α := truncatedSeriesRing p h k) n)
  one_smul n := by
    show Multiplicative.ofAdd (truncatedBinomialMonomial p h k 0 * _) = n
    rw [truncatedBinomialMonomial_zero, one_mul]; rfl
  mul_smul c c' n := by
    change Multiplicative.ofAdd (truncatedBinomialMonomial p h k (Multiplicative.toAdd (α := Fin h → ZMod (p ^ k)) c +
        Multiplicative.toAdd (α := Fin h → ZMod (p ^ k)) c') *
        Multiplicative.toAdd (α := truncatedSeriesRing p h k) n) =
      Multiplicative.ofAdd (truncatedBinomialMonomial p h k (Multiplicative.toAdd (α := Fin h → ZMod (p ^ k)) c) *
        (truncatedBinomialMonomial p h k (Multiplicative.toAdd (α := Fin h → ZMod (p ^ k)) c') *
        Multiplicative.toAdd (α := truncatedSeriesRing p h k) n))
    rw [truncatedBinomialMonomial_add, mul_assoc]
  smul_mul c n n' := by
    show Multiplicative.ofAdd (_ * (Multiplicative.toAdd n + Multiplicative.toAdd n')) = _
    rw [mul_add]; rfl
  smul_one c := by
    show Multiplicative.ofAdd (_ * (0 : truncatedSeriesRing p h k)) = _
    rw [mul_zero]; rfl

abbrev truncatedSeriesSemidirect (k : ℕ) : Type :=
  multiplicativeTruncatedSeries p h k ⋊[MulDistribMulAction.toMulAut (exponentGroupModPow p h k) (multiplicativeTruncatedSeries p h k)] exponentGroupModPow p h k

instance instFiniteTruncatedSeriesSemidirect (k : ℕ) : Finite (truncatedSeriesSemidirect p h k) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

variable {p h}

theorem P_pgroup (k : ℕ) : IsPGroup p (truncatedSeriesSemidirect p h k) := by
  obtain ⟨n, hn⟩ := truncatedSeriesRing_card (p := p) (d := h) k
  refine IsPGroup.of_card (n := n + k * h) ?_
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
  show Nat.card (truncatedSeriesRing p h k) * Nat.card (Fin h → ZMod (p ^ k)) = _
  rw [Nat.card_fun, hn, Nat.card_zmod, Nat.card_fin, ← pow_mul, ← pow_add]

theorem mk_binomialMonomial (a : Fin h → ℤ_[p]) (k : ℕ) :
    Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (th p a) =
      truncatedBinomialMonomial p h k (fun j => PadicInt.toZModPow k (a j)) := by
  rw [th, map_prod, truncatedBinomialMonomial]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← map_pow, ← binomialPower_natCast, Ideal.Quotient.eq]
  apply binomialPower_sub_mem_pow_of_dvd_sub
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    map_natCast, ZMod.natCast_zmod_val, sub_self]

theorem binomialMonomial_zero : th p (0 : Fin h → ℤ_[p]) = 1 := by
  rw [th]
  exact Finset.prod_eq_one fun j _ => binomialPower_zero j

theorem binomialMonomial_add (a a' : Fin h → ℤ_[p]) : th p (a + a') = th p a * th p a' := by
  rw [th, th, th, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => binomialPower_add p j _ _

theorem isLocallyConstant_pi_fin {X Y : Type} [TopologicalSpace X] {n : ℕ} {f : X → Fin n → Y}
    (hf : ∀ j, IsLocallyConstant fun x => f x j) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  choose U hU hxU hc using fun j => (IsLocallyConstant.iff_exists_open _).1 (hf j) x
  exact ⟨⋂ j, U j, isOpen_iInter_of_finite hU, Set.mem_iInter.2 hxU,
    fun y hy => funext fun j => hc j y (Set.mem_iInter.1 hy j)⟩

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
