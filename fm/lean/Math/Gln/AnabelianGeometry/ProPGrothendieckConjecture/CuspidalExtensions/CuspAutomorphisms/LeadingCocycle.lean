import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.ScaledTestFunction

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F)

variable {A} (Λ : KernelMeasureFiltration A)
def boundsLeadingCocycle (j : ℕ) (b : lastCuspAutGroup A) (m : TestFunctionFunctional p (Fin (j + 1) → F)) : Prop :=
  IsPadicMeasure₂ m ∧ ∀ q, Bd 1 (A.φ q • ·) (Λ.pr (j + 1) (b.1.1 q * q⁻¹)) m
def boundingMeasure (j : ℕ) (b : lastCuspAutGroup A) : TestFunctionFunctional p (Fin (j + 1) → F) := Classical.epsilon (boundsLeadingCocycle Λ j b)
variable {Λ}

theorem Bl_of_mem_trivialModFiltrationAut {j : ℕ} {b : lastCuspAutGroup A} (h : b ∈ trivialModFiltrationAut Λ j) : A.IsLastCuspAutomorphism (b.1.1, 1, 1) := by
  have e : b.1 = (b.1.1, 1, 1) := Prod.ext rfl h.1
  rw [← e]; exact b.2

theorem boundsLeadingCocycle_boundingMeasure (bm : FilledCuspLemma3) {j : ℕ} {b : lastCuspAutGroup A} (h : b ∈ trivialModFiltrationAut Λ (j + 1)) : boundsLeadingCocycle Λ j b (boundingMeasure Λ j b) :=
  Classical.epsilon_spec (bm p g n P F A Λ j _ (Bl_of_mem_trivialModFiltrationAut h) h.2).2.exists
theorem boundingMeasure_eq_of_boundsLeadingCocycle (bm : FilledCuspLemma3) {j : ℕ} {b : lastCuspAutGroup A} (h : b ∈ trivialModFiltrationAut Λ (j + 1)) {m} (hm : boundsLeadingCocycle Λ j b m) : boundingMeasure Λ j b = m :=
  (bm p g n P F A Λ j _ (Bl_of_mem_trivialModFiltrationAut h) h.2).2.unique (boundsLeadingCocycle_boundingMeasure bm h) hm

theorem boundingMeasure_mul (bm : FilledCuspLemma3) {j : ℕ} {a b : lastCuspAutGroup A} (ha : a ∈ trivialModFiltrationAut Λ (j + 1)) (hb : b ∈ trivialModFiltrationAut Λ (j + 1)) (k φ) :
    boundingMeasure Λ j (a * b) k φ = boundingMeasure Λ j a k φ + boundingMeasure Λ j b k φ := by
  obtain ⟨a1, a2⟩ := boundsLeadingCocycle_boundingMeasure bm ha
  obtain ⟨b1, b2⟩ := boundsLeadingCocycle_boundingMeasure bm hb
  rw [boundingMeasure_eq_of_boundsLeadingCocycle bm (mul_mem ha hb) (m := fun k φ => boundingMeasure Λ j a k φ + boundingMeasure Λ j b k φ)]
  refine ⟨⟨fun k φ ψ => ?_, fun k k' θ φ ψ h => ?_⟩, fun q k φ ψ h => ?_⟩
  · simp only [a1.1, b1.1]; ring
  · simp only [a1.2 k k' θ φ ψ h, b1.2 k k' θ φ ψ h, map_add]
  · have hf := hb.2 q
    have h1 := (bm p g n P F A Λ j _ (Bl_of_mem_trivialModFiltrationAut ha) ha.2).1 _ _ hf
    have e : (a * b).1.1 q * q⁻¹ = a.1.1 (b.1.1 q * q⁻¹) * (b.1.1 q * q⁻¹)⁻¹ * (b.1.1 q * q⁻¹) * (a.1.1 q * q⁻¹) := by
      simp [mul_assoc]
    rw [e, Λ.mul _ _ _ _ (mul_mem (Λ.anti _ h1) hf) _ (ha.2 q), Λ.mul _ _ _ _ (Λ.anti _ h1) _ hf,
      (Λ.ker _ _ (Λ.anti _ h1)).1 h1, a2 q k φ ψ h, b2 q k φ ψ h]
    ring

theorem mem_trivialModFiltrationAut_iff_boundingMeasure_eq_zero (bm : FilledCuspLemma3) {j : ℕ} {b : lastCuspAutGroup A} (h : b ∈ trivialModFiltrationAut Λ (j + 1)) : b ∈ trivialModFiltrationAut Λ (j + 2) ↔ ∀ k φ, boundingMeasure Λ j b k φ = 0 := by
  constructor
  · intro h2 k φ
    rw [boundingMeasure_eq_of_boundsLeadingCocycle bm h (m := fun _ _ => 0)]
    exact ⟨⟨by simp, by simp⟩, fun q k φ ψ _ => by simp [(Λ.ker _ _ (h.2 q)).1 (h2.2 q)]⟩
  · intro h2
    refine ⟨h.1, fun q => (Λ.ker _ _ (h.2 q)).2 fun k φ => ?_⟩
    rw [(boundsLeadingCocycle_boundingMeasure bm h).2 q k φ (gsT 1 _ (continuous_const_smul _) φ) fun _ => rfl, h2, h2, sub_self]

theorem boundingMeasure_conj (bm : FilledCuspLemma3) {j : ℕ} (σ : lastCuspAutGroup A) {b : lastCuspAutGroup A} (h : b ∈ trivialModFiltrationAut Λ (j + 1)) (k φ ψ)
    (hT : IsScaledPullback ((σ.1.2.2 : ℤ_[p]) ^ (j + 1)) (σ.1.2.1 ∘ ·) φ ψ) : boundingMeasure Λ j (σ * b * σ⁻¹) k φ = boundingMeasure Λ j b k ψ := by
  have hc : Continuous fun t : Fin (j + 1) → F => σ.1.2.1 ∘ t := continuous_pi fun i => (continuous_lastCuspAutGroup_induced A σ).comp (continuous_apply i)
  obtain ⟨b1, b2⟩ := boundsLeadingCocycle_boundingMeasure bm h
  rw [boundingMeasure_eq_of_boundsLeadingCocycle bm (conj_mem_trivialModFiltrationAut Λ _ σ b h) (m := fun k φ => boundingMeasure Λ j b k (gsT ((σ.1.2.2 : ℤ_[p]) ^ (j + 1)) _ hc φ))]
  · exact congrArg (boundingMeasure Λ j b k) (LocallyConstant.ext fun t => (hT t).symm)
  refine ⟨isPadicMeasure_comp_scaledTestFunction b1 _ _ _, fun q k φ ψ h' => ?_⟩
  have e : (σ * b * σ⁻¹).1.1 q * q⁻¹ = σ.1.1.toMonoidHom (b.1.1 (σ.1.1⁻¹ q) * (σ.1.1⁻¹ q)⁻¹) := by simp
  rw [e, (Λ.en _ _ _ (En_lastCuspAutGroup A σ) _ _ (h.2 (σ.1.1⁻¹ q))).2 k φ (gsT _ _ hc φ) fun _ => rfl]
  refine b2 _ k _ _ fun t => ?_
  rw [scaledTestFunction_apply, scaledTestFunction_apply, h', map_one, one_mul, one_mul]
  congr 2
  funext i
  simp [← σ.2.2.1]

theorem boundingMeasure_lastCuspConj (bm : FilledCuspLemma3) (t : ℤ_[p]) (k φ) : boundingMeasure Λ 0 (lastCuspConj A t) k φ = PadicInt.toZModPow k (-t) * φ 1 := by
  have hc : ∀ t, A.c t ∈ Λ.H 1 := fun t => by rw [Λ.one]; exact map_lastCusp_eq_one A t
  rw [boundingMeasure_eq_of_boundsLeadingCocycle bm ((mem_trivialModFiltrationAut_one_iff Λ _).2 rfl) (m := fun k φ => PadicInt.toZModPow k (-t) * φ 1)]
  refine ⟨Mz_smul_dirac _ _, fun q k φ ψ h => ?_⟩
  have e : (lastCuspConj A t).1.1 q * q⁻¹ = A.c t * (MulAut.conj q).toMonoidHom (A.c (-t)) := by simp [lastCuspConj, lastCusp_neg, mul_assoc]
  have h2 := Λ.en _ _ _ (En_conj₂ A q) 1 _ (hc (-t))
  rw [e, Λ.mul _ _ _ _ (hc t) _ h2.1, h2.2 k φ ψ (fun s => by rw [h, one_pow]; rfl), Λ.pt, Λ.pt]
  simp only [map_neg]
  ring

theorem eq_zero_of_lastCuspConj_mem_filtration_two (bm : FilledCuspLemma3) {t : ℤ_[p]} (h : lastCuspConj A t ∈ trivialModFiltrationAut Λ 2) : t = 0 := by
  refine neg_eq_zero.1 (padicInt_eq_zero_of_toZModPow _ fun k => ?_)
  have := (mem_trivialModFiltrationAut_iff_boundingMeasure_eq_zero bm (j := 0) (trivialModFiltrationAut_antitone Λ (by omega) h)).1 h k (LocallyConstant.const _ 1)
  rw [boundingMeasure_lastCuspConj bm] at this
  simpa using this

theorem eq_zero_of_boundingMeasure_eq_smul_dirac (bm : FilledCuspLemma3) [Infinite F] {j : ℕ} {b : lastCuspAutGroup A} (h : b ∈ trivialModFiltrationAut Λ (j + 2)) (a : ℤ_[p])
    (ha : ∀ k φ, boundingMeasure Λ (j + 1) b k φ = PadicInt.toZModPow k a * φ 1) : a = 0 := by
  have : a * ((j + 2).factorial : ℤ_[p]) = 0 := padicInt_eq_zero_of_toZModPow _ fun k => by
    obtain ⟨y, s, hs, h1, h0⟩ := exists_locallyConstant_separating_one (F := F) (ZMod (p ^ k))
    obtain ⟨q, rfl⟩ := A.onto y
    let φ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k)) :=
      LocallyConstant.const _ ((j + 2).factorial : ZMod (p ^ k)) * ∏ i, ⟨fun t => s (t i), hs.comp_continuous (continuous_apply i)⟩
    have hφ : ∀ t, φ t = ((j + 2).factorial : ZMod (p ^ k)) * ∏ i, s (t i) := fun t => by
      have := map_prod (LocallyConstant.evalMonoidHom (Y := ZMod (p ^ k)) t)
        (fun i => (⟨fun t => s (t i), hs.comp_continuous (continuous_apply i)⟩ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k)))) Finset.univ
      exact congrArg (_ * ·) this
    have e := Λ.lie j _ (h.2 q) k s φ hs hφ
    rw [(boundsLeadingCocycle_boundingMeasure bm h).2 q k φ (gsT 1 _ (continuous_const_smul _) φ) fun _ => rfl, ha, ha, scaledTestFunction_apply, hφ, hφ] at e
    simpa [h0, h1] using e
  exact (mul_eq_zero.1 this).resolve_right (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))

theorem isLocallyConstant_boundingMeasure (bm : FilledCuspLemma3) (sj : InfiniteProfiniteGroupLemma) [Infinite F] {I : Type} [Fintype I] (x : I → F) (hx : Dense (Subgroup.closure (Set.range x) : Set F))
    (hp : ∀ U : OpenSubgroup F, ∃ e, U.toSubgroup.index = p ^ e) {Z : Type} [TopologicalSpace Z] (β : Z → lastCuspAutGroup A) (j : ℕ)
    (hc : ∀ q, Continuous fun z => (β z).1.1 q) (h : ∀ z, β z ∈ trivialModFiltrationAut Λ (j + 1)) (k φ) : IsLocallyConstant fun z => boundingMeasure Λ j (β z) k φ := by
  obtain ⟨ψ, hψ⟩ := sj p F I x j k φ hp hx
  choose q hq using fun i => A.onto (x i)
  let L : I → LocallyConstant Z (ZMod (p ^ k)) := fun i =>
    ⟨_, (Λ.lc (j + 1) k (ψ i)).comp_continuous ((hc (q i)).mul (continuous_const (y := (q i)⁻¹)))⟩
  have e : φ = ∑ i, (gsT 1 _ (continuous_const_smul (A.φ (q i))) (ψ i) - ψ i) := by
    ext t
    have := map_sum (LocallyConstant.evalAddMonoidHom (Y := ZMod (p ^ k)) t)
      (fun i => gsT 1 _ (continuous_const_smul (A.φ (q i))) (ψ i) - ψ i) Finset.univ
    refine Eq.trans ?_ this.symm
    rw [hψ]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = gsT 1 _ _ (ψ i) t - ψ i t
    simp [scaledTestFunction_apply, hq]
  convert (∑ i, L i).isLocallyConstant with z
  have := map_sum (LocallyConstant.evalAddMonoidHom (Y := ZMod (p ^ k)) z) L Finset.univ
  refine Eq.trans ?_ this.symm
  obtain ⟨b1, b2⟩ := boundsLeadingCocycle_boundingMeasure bm (h z)
  rw [e, Mz_map_sum b1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Mz_map_sub b1]
  exact (b2 (q i) k _ _ fun _ => rfl).symm
end ProPGrothendieck.CuspidalExtension
