import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.RightVerticalLineSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.UnipotentInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FiniteSeries.BottomRows

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinOnVerticalLine
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

variable {k : Type} [Field k] [NumberField k] {i l n : ℕ}

theorem moderateGrowth_mono₂ (hht : GodementJacquet.St_ht) {r r' : ℕ} (h : r ≤ r') {Φ : G k n → ℂ} (hΦ : HasModerateGrowthOfOrder r Φ) : HasModerateGrowthOfOrder r' Φ := by
  obtain ⟨h1, C, h2⟩ := hΦ
  refine ⟨h1, |C|, fun g => (h2 g).trans ?_⟩
  have := ((hht k n).one g).1
  exact mul_le_mul (le_abs_self C) (pow_le_pow_right₀ this h) (by positivity) (abs_nonneg C)

theorem mult [AdeleTopologyProperties k] (hsh : EisensteinSums.St_sh) (c : k) (S : Finset (Pl k)) (a : Sys k) (Φ : G k n → ℂ) (hU : IsUnramifiedCharacterOff c S) (hA : AA c S a Φ) :
    ∀ y x, (∀ u ∉ S, gv u y = 1) → IsTrivialAtInfinityAndOn S x → co c 0 Φ (y * x) * co c 0 Φ 1 = co c 0 Φ y * co c 0 Φ x := by
  obtain ⟨Sh, -, -, -, h⟩ := hsh k n c S a (fun _ => 0) hU fun u hu => ⟨by simpa using (hA.sat u hu).1.1, (hA.sat u hu).2, by simp⟩
  obtain ⟨r, hr⟩ := hA.mg
  have h' := h 0 Φ hr.1 hA.inv fun u hu => by simpa [aZ] using (hA.sat u hu).1
  intro y x hy hx
  have e1 := h' y x hy hx
  have e2 := h' 1 x (fun u _ => map_one _) hx
  rw [one_mul] at e2
  rw [e1, e2]; ring

theorem exists_decomposition_of_mem_parabolic (γ : GL (Fin (i + l)) k) (h : γ ∈ RationalParabolicSubgroup k i l) : ∃ u a d, γ = uni (i := i) u * bl a d := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨0, 1, 1, by rw [EisensteinFiniteSeries.blockUnipotent_zero₆, EisensteinFiniteSeries.blockDiag_one_one, mul_one]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, a, d, rfl⟩ := hx
    obtain ⟨u', a', d', rfl⟩ := hy
    obtain ⟨u'', e⟩ := par_mul u u' a a' d d'
    exact ⟨u'', _, _, e⟩
  | inv x _ hx =>
    obtain ⟨u, a, d, rfl⟩ := hx
    obtain ⟨u'', e⟩ := par_inv u a d
    exact ⟨u'', _, _, e⟩

def cls (γ : GL (Fin (i + l)) k) : RationalParabolicCosets k i l := Quotient.mk _ γ

theorem cls_inj (hU : BigCellFactorsUnique) : Function.Injective fun ξ : Blk (i + l) l → k => cls (wb i l * uni ξ) := by
  intro ξ ξ' h
  have h1 := (QuotientGroup.rightRel_apply).1 (Quotient.exact h)
  obtain ⟨u, a, d, e⟩ := exists_decomposition_of_mem_parabolic _ h1
  have e2 : uni (0 : Blk (i + l) i → k) * bl 1 1 * wb i l * uni ξ' = uni u * bl a d * wb i l * uni ξ := by
    rw [EisensteinFiniteSeries.blockUnipotent_zero₆, EisensteinFiniteSeries.blockDiag_one_one, ← e]; group
  exact (hU _ i l _ _ _ _ _ _ _ _ e2).2.2.2.symm

theorem sec_out (f : G k (i + l) → ℂ) (hf : ∀ γ ∈ RationalParabolicSubgroup k i l, ∀ g, f (rat γ * g) = f g) (γ : GL (Fin (i + l)) k) (h : G k (i + l)) :
    f (rat (cls γ).out * h) = f (rat γ * h) := by
  have h1 := (QuotientGroup.rightRel_apply).1 (@Quotient.mk_out _ (QuotientGroup.rightRel (RationalParabolicSubgroup k i l)) γ)
  have := hf _ h1 (rat (cls γ).out * h)
  rw [← this, ← mul_assoc, ← map_mul]
  congr 3
  show γ * (cls γ).out⁻¹ * (cls γ).out = γ
  group

theorem fourierCoeffChain_eqOn [AdeleTopologyProperties k] (c : k) (Y : Set (G k n)) (hY : ∀ p (x : Fin p → Ad k) g, g ∈ Y → col p x * g ∈ Y) (φ φ' : G k n → ℂ)
    (h : ∀ g ∈ Y, φ g = φ' g) (j : ℕ) : ∀ g ∈ Y, coF c φ j g = coF c φ' j g := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro g hg
    simp only [coF, step]
    congr 1
    funext x
    rw [ih _ (hY _ x g hg)]

theorem uni_mul (hm : St_mat) {R : Type} [CommRing R] (g h : GL (Fin n) R) (hg : Uni g) (hh : Uni h) : Uni (g * h) :=
  ((hm R n).z0 _).1.2 (((hm R n).qs 0).2.1 g h (((hm R n).z0 _).1.1 hg) (((hm R n).z0 _).1.1 hh))

theorem co_congr [AdeleTopologyProperties k] (hm : St_mat) (hc : St_cmp) (c : k) (S : Finset (Pl k)) (φ φ' : G k n → ℂ) (h : ∀ g, (∀ v ∈ S, Uni (gv v g)) → φ g = φ' g) (t : GL (Fin n) (EE k)) :
    co c 0 φ (jE t) = co c 0 φ' (jE t) := by
  refine fourierCoeffChain_eqOn c {g | ∀ v ∈ S, Uni (gv v g)} (fun p x g hg v hv => ?_) φ φ' h _ _ fun v _ => ?_
  · rw [map_mul]
    refine uni_mul hm _ _ ?_ (hg v hv)
    have : gv v (col p x : G k n) = col p (pv v ∘ x) := ((hm (Ad k) n).map _ (pv v)).1 p x
    rw [this]
    exact ((hm _ n).col p _ (pv v ∘ x)).1.1
  · rw [((hc k n).jE t).2 v]
    exact ((hm _ n).z0 _).1.2 ((hm _ n).qs 0).1

end GeneralLinearForms.Proofs₂.EisensteinOnVerticalLine
