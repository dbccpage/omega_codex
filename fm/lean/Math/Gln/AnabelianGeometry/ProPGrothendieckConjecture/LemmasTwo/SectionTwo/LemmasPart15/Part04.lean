import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart15.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open MvPowerSeries Multiplicative Filter Topology
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ}
variable (p h) in
def tuE : PadicCoordinateGroup p h →* Multiplicative (Option (Fin h) → ℤ_[p]) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.mk' (fun y o => o.elim 0 y) fun a b => funext fun o => by cases o <;> simp)
theorem continuous_tuE : Continuous (tuE p h) :=
  continuous_ofAdd.comp ((continuous_pi fun o => by cases o; exacts [continuous_const, continuous_apply _]).comp continuous_toAdd)
theorem tuE_ofAdd_single (i : Fin h) : tuE p h (ofAdd (Pi.single i 1)) = ofAdd (Pi.single (some i) 1) := by
  apply toAdd.injective; funext o; cases o <;> simp [tuE, Pi.single_apply]
theorem smul_tuE_mul_single_none (c : ℤ_[p]) (y : Fin h → ℤ_[p]) (a : ℤ_[p]) :
    ofAdd (c • (tuE p h (ofAdd y) * ofAdd (Pi.single none a)).toAdd) = tuE p h (ofAdd (c • y)) * ofAdd (Pi.single none (c * a)) := by
  apply toAdd.injective; funext o; cases o <;> simp [tuE]
theorem eq_tuE_mul_single_none (w : Multiplicative (Option (Fin h) → ℤ_[p])) : w = tuE p h (ofAdd fun i => w.toAdd (some i)) * ofAdd (Pi.single none (w.toAdd none)) := by
  apply toAdd.injective; funext o; cases o <;> simp [tuE]
theorem zC_ne_zero {x : ℤ_[p]} (h : x ≠ 0) : zC p x ≠ 0 := norm_ne_zero_iff.1 (by rw [SenTheoryCharts.norm_zC₂]; exact norm_ne_zero_iff.2 h)
theorem exists_sum_zC_coeff_ne_zero {I : Type} {F : MvPowerSeries I ℤ_[p]} (F0 : F ≠ 0) : ∃ d, ∑ _j : Unit, (1 : ℂ_[p]) * zC p (coeff d F) ≠ 0 := by
  by_contra! z
  exact F0 (MvPowerSeries.ext fun d => by_contra fun n => zC_ne_zero n (by simpa using z d))
def tuR (χ : PadicCoordinateGroup p h →* MvPowerSeries (Fin h) ℤ_[p]) (u v : MvPowerSeries (Fin h) ℤ_[p]) (w : Multiplicative (Option (Fin h) → ℤ_[p])) (ω : PadicCoordinateGroup p h →* ℂ_[p]) : Prop :=
  ∀ e : MvPowerSeries (Fin h) ℤ_[p] →+* ℂ_[p], Continuous e → e.toMonoidHom.comp χ = ω → ∀ Ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p (Multiplicative (Option (Fin h) → ℤ_[p])), (∀ y, Ψ (tuE p h y) = ω y) → Ψ w = 1 →
    e u ^ (p - 1) ≠ Ψ (ofAdd (Pi.single none 1)) * e v ^ (p - 1)
theorem gw_tuR_of_pow_ne {χ : PadicCoordinateGroup p h →* MvPowerSeries (Fin h) ℤ_[p]} (un : IsUniversalCharacter₃ χ) {u v : MvPowerSeries (Fin h) ℤ_[p]} (H : ∀ n ≠ 0, ∀ y, u ^ n ≠ χ y * v ^ n) (w : Multiplicative (Option (Fin h) → ℤ_[p])) (w1 : w ≠ 1) :
    VirtuallySolubleAction.HoldsOffFinitelyManyWalls {1} 1 (tuR χ u v w) := by
  obtain ⟨y, a, rfl⟩ : ∃ y a, w = tuE p h (ofAdd y) * ofAdd (Pi.single none a) := ⟨_, _, eq_tuE_mul_single_none w⟩
  by_cases a0 : a = 0
  · subst a0
    rw [Pi.single_zero, ofAdd_zero, mul_one] at w1 ⊢
    refine ⟨{ofAdd y}, fun z m q => w1 ?_, fun ω _ _ n e _ _ Ψ _ hE hw => absurd ((hE _).symm.trans hw) (n _ (Finset.mem_singleton_self _))⟩
    rw [← Finset.mem_singleton.1 m, Set.mem_singleton_iff.1 q, map_one]
  have sp := PadicInt.unitCoeff_spec a0
  set c := PadicInt.unitCoeff a0
  set k := a.valuation
  have p1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have n0 : (p - 1) * p ^ k ≠ 0 := mul_ne_zero p1 (pow_ne_zero _ hp.out.ne_zero)
  obtain ⟨d, hd⟩ := exists_sum_zC_coeff_ne_zero (sub_ne_zero.2 (H _ n0 (ofAdd (-((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • y))))
  obtain ⟨S, hS, hR⟩ := VirtuallySolubleAction.mk_holds p (Fin h) Unit _ _ d hd
  refine ⟨S, hS, fun ω lc b n e ce ee Ψ hΨ hE hw E => ?_⟩
  have G := hR ω lc b n e ce fun i => by convert one_add_eval_X_eq_omega_single un ee i
  have m : Ψ (ofAdd (((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (tuE p h (ofAdd y) * ofAdd (Pi.single none a)).toAdd)) = 1 := (VirtuallySolubleAction.mk_K hΨ).smul_mem _ (show _ ∈ VirtuallySolubleAction.mk_K hΨ from hw)
  have ca : ((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * a = (p : ℤ_[p]) ^ k := by nth_rw 1 [sp]; rw [← mul_assoc, Units.inv_mul, one_mul]
  have pk : Ψ (ofAdd (Pi.single none ((p : ℤ_[p]) ^ k))) = Ψ (ofAdd (Pi.single none 1)) ^ p ^ k := by
    rw [← map_pow, ← ofAdd_nsmul, ← Pi.single_smul]; simp
  have yy : ω (ofAdd (-((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • y)) * ω (ofAdd (((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • y)) = 1 := by
    rw [← map_mul, ← ofAdd_add, neg_smul, neg_add_cancel, ofAdd_zero, map_one]
  rw [smul_tuE_mul_single_none, map_mul, hE, ca, pk] at m
  have x : Ψ (ofAdd (Pi.single none 1)) ^ p ^ k = ω (ofAdd (-((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • y)) := by
    rw [← one_mul (_ ^ _), ← yy, mul_assoc, m, mul_one]
  refine G ?_
  have ey : ∀ z, e (χ z) = ω z := fun z => by rw [← ee]; rfl
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
  rw [map_sub, map_mul, map_pow, map_pow, pow_mul, pow_mul, E, mul_pow, x, ey, sub_self]
end ProPGrothendieck.MotivicMarkedExtensions.G
