import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.UnitriangularCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.FiniteLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.Main

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open AbsoluteGrothendieck.SecondMomentDistributions MonoidAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem monoidAlgebra_mul_comm_of_mul_comm {G : Type} [Group G] (hG : ∀ a b : G, a * b = b * a)
    (u v : MonoidAlgebra (ZMod p) G) : u * v = v * u := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, mul_add, ha, ha']
  | single s r =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' => rw [mul_add, add_mul, hb, hb']
    | single t r' => rw [single_mul_single, single_mul_single, hG, mul_comm r]

section
variable {Φ : Type} [Group Φ]

def generatorCommutator₂ (x : Fin 2 → (⊤ : Subgroup Φ)) : Φ :=
  (x 0 : Φ) * x 1 * (x 0 : Φ)⁻¹ * (x 1 : Φ)⁻¹

theorem quotientGroupAlgebra_bar_mul (W : Subgroup Φ) [W.Normal] (g h : Φ) :
    bar p W (g * h) = bar p W g * bar p W h := by
  simp only [bar, QuotientGroup.mk_mul, single_mul_single, mul_one]

theorem quotientGroupAlgebra_bar_one (W : Subgroup Φ) [W.Normal] : bar p W 1 = 1 := by
  simp only [bar, QuotientGroup.mk_one]; rfl

theorem bar_of_mem (W : Subgroup Φ) [W.Normal] {g : Φ} (hg : g ∈ W) : bar p W g = 1 := by
  rw [bar, (QuotientGroup.eq_one_iff g).2 hg]; rfl

theorem quotientGroupAlgebra_bar_mul_bar_inv (W : Subgroup Φ) [W.Normal] (g : Φ) : bar p W g * bar p W g⁻¹ = 1 := by
  rw [← quotientGroupAlgebra_bar_mul, mul_inv_cancel, quotientGroupAlgebra_bar_one]

theorem generators_commute_of_commutator_mem {x : Fin 2 → (⊤ : Subgroup Φ)} {W : Subgroup Φ} [W.Normal] (hρ : generatorCommutator₂ x ∈ W) :
    ((x 0 : Φ) : Φ ⧸ W) * ((x 1 : Φ) : Φ ⧸ W) = ((x 1 : Φ) : Φ ⧸ W) * ((x 0 : Φ) : Φ ⧸ W) := by
  have h : ((generatorCommutator₂ x : Φ) : Φ ⧸ W) = 1 := (QuotientGroup.eq_one_iff _).2 hρ
  simp only [generatorCommutator₂, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h
  have h' := mul_inv_eq_one.1 h
  exact mul_inv_eq_iff_eq_mul.1 h'

variable [TopologicalSpace Φ]

theorem crossed_apply_one {W : Subgroup Φ} [W.Normal] {c : Φ → QuotientGroupAlgebra p W} (hc : Crossed p W c) :
    c 1 = 0 := by
  have h := hc.2 1 1
  rw [one_mul, quotientGroupAlgebra_bar_one, one_mul] at h
  exact left_eq_add.1 h

theorem crossed_apply_inv {W : Subgroup Φ} [W.Normal] {c : Φ → QuotientGroupAlgebra p W} (hc : Crossed p W c) (g : Φ) :
    c g⁻¹ = -(bar p W g⁻¹ * c g) := by
  have h := hc.2 g⁻¹ g
  rw [inv_mul_cancel, crossed_apply_one p hc] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem crossed_mul_of_mem {W : Subgroup Φ} [W.Normal] {c : Φ → QuotientGroupAlgebra p W} (hc : Crossed p W c)
    {g : Φ} (hg : g ∈ W) (h : Φ) : c (g * h) = c g + c h := by
  rw [hc.2, bar_of_mem p W hg, one_mul]

theorem crossed_inv_of_mem {W : Subgroup Φ} [W.Normal] {c : Φ → QuotientGroupAlgebra p W} (hc : Crossed p W c)
    {g : Φ} (hg : g ∈ W) : c g⁻¹ = -c g := by
  rw [crossed_apply_inv p hc, bar_of_mem p W (W.inv_mem hg), one_mul]

theorem crossed_conj_of_mem {W : Subgroup Φ} [W.Normal] {c : Φ → QuotientGroupAlgebra p W} (hc : Crossed p W c)
    {g : Φ} (hg : g ∈ W) (k : Φ) : c (k * g * k⁻¹) = bar p W k * c g := by
  rw [hc.2, hc.2, crossed_apply_inv p hc, quotientGroupAlgebra_bar_mul, bar_of_mem p W hg, mul_one, mul_neg,
    ← mul_assoc, quotientGroupAlgebra_bar_mul_bar_inv, one_mul]
  abel

theorem crossed_mul_right {W : Subgroup Φ} [W.Normal] {c : Φ → QuotientGroupAlgebra p W} (hc : Crossed p W c)
    (m : QuotientGroupAlgebra p W) : Crossed p W (fun h => c h * m) :=
  ⟨hc.1.comp (· * m), fun g h => by simp only [hc.2, add_mul, mul_assoc]⟩

theorem crossed_bar_sub_one [IsTopologicalGroup Φ] (W : Subgroup Φ) [W.Normal] (hW : IsOpen (W : Set Φ)) :
    Crossed p W (fun g => bar p W g - 1) :=
  ⟨(isLocallyConstant_quotient_mk_of_isOpen₃ W hW).comp (fun s : Φ ⧸ W => single s (1 : ZMod p) - 1), fun g h => by
    show bar p W (g * h) - 1 = (bar p W g - 1) + bar p W g * (bar p W h - 1)
    rw [quotientGroupAlgebra_bar_mul, mul_sub, mul_one]; abel⟩

theorem crossed_apply_rho {x : Fin 2 → (⊤ : Subgroup Φ)} {W : Subgroup Φ} [W.Normal]
    (hρ : generatorCommutator₂ x ∈ W) {c : Φ → QuotientGroupAlgebra p W} (hc : Crossed p W c) :
    c (generatorCommutator₂ x) = (1 - bar p W (x 1 : Φ)) * c (x 0 : Φ) + (bar p W (x 0 : Φ) - 1) * c (x 1 : Φ) := by
  set a : Φ := (x 0 : Φ)
  set b : Φ := (x 1 : Φ)
  have hb1 : bar p W (a * b) * bar p W a⁻¹ = bar p W b := by
    rw [← quotientGroupAlgebra_bar_mul, show a * b * a⁻¹ = generatorCommutator₂ x * b by simp [generatorCommutator₂, a, b],
      quotientGroupAlgebra_bar_mul, bar_of_mem p W hρ, one_mul]
  have hb2 : bar p W (a * b * a⁻¹) * bar p W b⁻¹ = 1 := by
    rw [← quotientGroupAlgebra_bar_mul]; exact bar_of_mem p W hρ
  show c (a * b * a⁻¹ * b⁻¹) = _
  rw [hc.2, hc.2, hc.2, crossed_apply_inv p hc, crossed_apply_inv p hc, mul_neg, mul_neg, ← mul_assoc,
    ← mul_assoc, hb1, hb2]
  noncomm_ring

end

section Ab
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]
  {x : Fin 2 → (⊤ : Subgroup Φ)}

theorem quotient_mul_comm_of_commutator_mem (hP : ProP p Φ) (hx : FreeSys p ⊤ 2 x) (W : Subgroup Φ) [W.Normal]
    (hW : IsOpen (W : Set Φ)) (hρ : generatorCommutator₂ x ∈ W) : ∀ a b : Φ ⧸ W, a * b = b * a := by
  obtain ⟨hfin, hpg⟩ := finite_and_isPGroup_quotient_of_proP₃ p hP W hW
  have conj : ∀ c : Φ ⧸ W, (∀ i, c * ((x i : Φ) : Φ ⧸ W) = ((x i : Φ) : Φ ⧸ W) * c) →
      ∀ g : Φ, c * (g : Φ ⧸ W) = (g : Φ ⧸ W) * c := by
    intro c hc g
    have := locallyConstant_hom_unique_of_freeSystem p hx hpg (fun g : Φ => c * (g : Φ ⧸ W) * c⁻¹) (fun g : Φ => (g : Φ ⧸ W))
      (fun a b => by simp only [QuotientGroup.mk_mul]; group) (fun a b => QuotientGroup.mk_mul W a b)
      ((isLocallyConstant_quotient_mk_of_isOpen₃ W hW).comp (fun s => c * s * c⁻¹)) (isLocallyConstant_quotient_mk_of_isOpen₃ W hW)
      (fun i => by simp only [hc i, mul_inv_cancel_right])
    have h2 : c * (g : Φ ⧸ W) * c⁻¹ = (g : Φ ⧸ W) := congrFun this g
    have h3 := congrArg (· * c) h2
    simpa only [inv_mul_cancel_right] using h3
  have hr := generators_commute_of_commutator_mem hρ
  have c0 := conj ((x 0 : Φ) : Φ ⧸ W) (Fin.forall_fin_two.2 ⟨rfl, hr⟩)
  have c1 := conj ((x 1 : Φ) : Φ ⧸ W) (Fin.forall_fin_two.2 ⟨hr.symm, rfl⟩)
  intro a b
  induction a using QuotientGroup.induction_on with
  | H g =>
    induction b using QuotientGroup.induction_on with
    | H h =>
      exact conj (g : Φ ⧸ W) (Fin.forall_fin_two.2 ⟨(c0 g).symm, (c1 g).symm⟩) h
end Ab

section Pi
variable {Φ : Type} [Group Φ]

def quotientTransitionHom (V U : Subgroup Φ) [V.Normal] [U.Normal] (h : V ≤ U) : Φ ⧸ V →* Φ ⧸ U :=
  QuotientGroup.map V U (MonoidHom.id Φ) (by simpa using h)

theorem quotientMap_mk_of_le (V U : Subgroup Φ) [V.Normal] [U.Normal] (h : V ≤ U) (g : Φ) :
    quotientTransitionHom V U h (g : Φ ⧸ V) = (g : Φ ⧸ U) := rfl

def quotientAlgebraTransition (V U : Subgroup Φ) [V.Normal] [U.Normal] (h : V ≤ U) : QuotientGroupAlgebra p V →+* QuotientGroupAlgebra p U :=
  MonoidAlgebra.mapDomainRingHom (ZMod p) (quotientTransitionHom V U h)

theorem quotientAlgebraTransition_single (V U : Subgroup Φ) [V.Normal] [U.Normal] (h : V ≤ U) (s : Φ ⧸ V)
    (r : ZMod p) : quotientAlgebraTransition p V U h (single s r) = single (quotientTransitionHom V U h s) r := by
  simp [quotientAlgebraTransition]

theorem pi_bar (V U : Subgroup Φ) [V.Normal] [U.Normal] (h : V ≤ U) (g : Φ) :
    quotientAlgebraTransition p V U h (bar p V g) = bar p U g := by
  rw [bar, quotientAlgebraTransition_single, quotientMap_mk_of_le]; rfl

theorem aug_quotientAlgebraTransition (V U : Subgroup Φ) [V.Normal] [U.Normal] (h : V ≤ U) (a : QuotientGroupAlgebra p V) :
    aug p U (quotientAlgebraTransition p V U h a) = aug p V a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [map_add, map_add, map_add, ha, ha']
  | single s r => rw [quotientAlgebraTransition_single, augmentation_single₂, augmentation_single₂]

variable [TopologicalSpace Φ]

theorem pi_crossed (V U : Subgroup Φ) [V.Normal] [U.Normal] (h : V ≤ U) {c : Φ → QuotientGroupAlgebra p V}
    (hc : Crossed p V c) : Crossed p U (fun g => quotientAlgebraTransition p V U h (c g)) :=
  ⟨hc.1.comp (quotientAlgebraTransition p V U h), fun g k => by
    simp only [hc.2, map_add, map_mul, pi_bar]⟩

theorem map_universalCrossed_eq [IsTopologicalGroup Φ] {d : ℕ} {x : Fin d → (⊤ : Subgroup Φ)} (hP : ProP p Φ)
    (hx : FreeSys p ⊤ d x) (V U : Subgroup Φ) [V.Normal] [U.Normal] (h : V ≤ U)
    (hU : IsOpen (U : Set Φ)) (ddV : Fin d → Φ → QuotientGroupAlgebra p V) (ddU : Fin d → Φ → QuotientGroupAlgebra p U)
    (hV1 : ∀ j, Crossed p V (ddV j)) (hV2 : ∀ i j, ddV j (x i) = if i = j then 1 else 0)
    (hU1 : ∀ j, Crossed p U (ddU j)) (hU2 : ∀ i j, ddU j (x i) = if i = j then 1 else 0)
    (j : Fin d) (g : Φ) : quotientAlgebraTransition p V U h (ddV j g) = ddU j g := by
  have := crossed_unique p hP hx U hU _ _ (pi_crossed p V U h (hV1 j)) (hU1 j)
    (fun i => by simp only [hV2, hU2]; split_ifs <;> simp)
  exact congrFun this g
end Pi

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
