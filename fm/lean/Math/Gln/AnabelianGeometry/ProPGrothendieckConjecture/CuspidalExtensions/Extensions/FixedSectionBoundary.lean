import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.Shuffles

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {Q F : Type} [Group Q] [TopologicalSpace Q] [Group F] [TopologicalSpace F]
  {la : Q →* ℤ_[p]ˣ} {ac : Q →* MulAut F}
def isInnerSection (la : Q →* ℤ_[p]ˣ) (ac : Q →* MulAut F) (s : F →* Q) : Prop := Continuous s ∧ (∀ f, la (s f) = 1) ∧ ∀ f, ac (s f) = MulAut.conj f
def sectionConjAction (ac : Q →* MulAut F) (b : Q) (s : F →* Q) : F →* Q := (MulAut.conj b).toMonoidHom.comp (s.comp (ac b⁻¹).toMonoidHom)
omit [TopologicalSpace Q] [TopologicalSpace F] in
theorem sectionConjAction_apply (b : Q) (s : F →* Q) (f : F) : sectionConjAction ac b s f = b * s (ac b⁻¹ f) * b⁻¹ := rfl
omit [TopologicalSpace Q] [TopologicalSpace F] in
theorem sectionConjAction_apply_act (b : Q) (s : F →* Q) (f : F) : sectionConjAction ac b s (ac b f) = b * s f * b⁻¹ := by
  rw [sectionConjAction_apply, map_inv]; simp
omit [TopologicalSpace Q] [TopologicalSpace F] in
theorem sectionConjAction_mul (a b : Q) (s : F →* Q) : sectionConjAction ac (a * b) s = sectionConjAction ac a (sectionConjAction ac b s) := by
  ext f; simp [sectionConjAction_apply, mul_assoc]
omit [TopologicalSpace Q] [TopologicalSpace F] in
theorem sectionConjAction_one (s : F →* Q) : sectionConjAction ac 1 s = s := by
  ext f; simp [sectionConjAction_apply]
variable (Γ : MeasureFilteredGroup₂ la ac)
include Γ in
theorem isInnerSection_sectionConjAction [Pf Q] (b : Q) {s : F →* Q} (h : isInnerSection la ac s) : isInnerSection la ac (sectionConjAction ac b s) := by
  refine ⟨?_, fun f => ?_, fun f => ?_⟩
  · change Continuous fun f => b * s (ac b⁻¹ f) * b⁻¹
    exact (continuous_const.mul (h.1.comp (Γ.ct _))).mul continuous_const
  · rw [sectionConjAction_apply, map_mul, map_mul, h.2.1]; simp
  · rw [sectionConjAction_apply, map_mul, map_mul, h.2.2]; ext x; simp
def sectionCongr (j : ℕ) (s s' : F →* Q) : Prop := ∀ f, s f * (s' f)⁻¹ ∈ Γ.H j
def sectionDiff (j : ℕ) (s s' : F →* Q) : F → TestFunctionFunctional p (Fin j → F) := fun f => Γ.pr j (s f * (s' f)⁻¹)
variable {Γ} {j : ℕ} {s s' s'' : F →* Q}
omit [TopologicalSpace Q] in
theorem sectionCongr_refl : sectionCongr Γ j s s := fun f => by simp [one_mem]
omit [TopologicalSpace Q] in
theorem sectionCongr_symm (h : sectionCongr Γ j s s') : sectionCongr Γ j s' s := fun f => by simpa using inv_mem (h f)
omit [TopologicalSpace Q] in
theorem sectionCongr_trans (h : sectionCongr Γ j s s') (h' : sectionCongr Γ j s' s'') : sectionCongr Γ j s s'' := fun f => by
  simpa [mul_assoc] using mul_mem (h f) (h' f)
omit [TopologicalSpace Q] in
theorem sectionCongr_sectionConjAction (b : Q) (h : sectionCongr Γ j s s') : sectionCongr Γ j (sectionConjAction ac b s) (sectionConjAction ac b s') := fun f => by
  have := (Γ.no j).conj_mem _ (h (ac b⁻¹ f)) b
  rw [sectionConjAction_apply, sectionConjAction_apply]
  convert this using 1
  group
omit [TopologicalSpace Q] in
theorem sectionDiff_trans_eq_add (h : sectionCongr Γ j s s') (h' : sectionCongr Γ j s' s'') : sectionDiff Γ j s s'' = sectionDiff Γ j s s' + sectionDiff Γ j s' s'' := by
  funext f k φ
  change _ = Γ.pr j _ k φ + Γ.pr j _ k φ
  rw [← Γ.mul j k φ _ (h f) _ (h' f)]
  simp [sectionDiff, mul_assoc]
omit [TopologicalSpace Q] in
theorem sectionDiff_sectionConjAction_transport (b : Q) (h : sectionCongr Γ j s s') : IsScaledTransportOf (ac b) (la b) (sectionDiff Γ j s s') (sectionDiff Γ j (sectionConjAction ac b s) (sectionConjAction ac b s')) := by
  intro x k φ ψ hT
  simp only [sectionDiff, sectionConjAction_apply_act]
  rw [← Γ.cj b j _ (h x) k φ ψ hT]
  congr 1
  group
theorem pr_conj_innerSection_eq_of_tv (h : isInnerSection la ac s) (x : F) (a : Q) (ha : a ∈ Γ.H j) k φ ψ (hT : IsScaledPullback 1 (MulAut.conj x ∘ ·) φ ψ) :
    Γ.pr j (s x * a * (s x)⁻¹) k φ = Γ.pr j a k ψ := by
  refine Γ.cj (s x) j a ha k φ ψ ?_
  rw [h.2.1, h.2.2]
  simpa using hT
theorem sectionDiff_cocycle [Pf Q] (lc : ∀ j k φ, IsLocallyConstant fun b : Γ.H j => Γ.pr j b k φ) (h1 : isInnerSection la ac s) (h2 : isInnerSection la ac s') (h : sectionCongr Γ j s s') :
    Zce (sectionDiff Γ j s s') := by
  refine ⟨⟨fun x => Γ.ms _ _ (h x), fun k φ => ?_, fun x y k φ ψ hT => ?_⟩, fun x => ⟨Γ.ms _ _ (h x), Γ.co _ _ (h x)⟩⟩
  · exact (lc j k φ).comp_continuous (f := fun x => ⟨s x * (s' x)⁻¹, h x⟩) ((h1.1.mul h2.1.inv).subtype_mk _)
  · simp only [sectionDiff]
    rw [← pr_conj_innerSection_eq_of_tv h2 x _ (h y) k φ ψ hT, ← Γ.mul _ _ _ _ (h x) _ ((Γ.no j).conj_mem _ (h y) _)]
    congr 1
    simp only [map_mul]; group
omit [TopologicalSpace Q] in
theorem filtration_succ_le_one (j : ℕ) : Γ.H (j + 1) ≤ Γ.H 1 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (Γ.anti _).trans ih
omit [TopologicalSpace Q] in
theorem mem_filtration_one_iff {a : Q} : a ∈ Γ.H 1 ↔ la a = 1 ∧ ac a = 1 := by rw [Γ.one]; rfl
omit [TopologicalSpace Q] in
theorem filtration_pr_inv₃ {a : Q} (ha : a ∈ Γ.H j) k φ : Γ.pr j a⁻¹ k φ = - Γ.pr j a k φ := by
  have h2 := Γ.mul j k φ a ha a⁻¹ (inv_mem ha)
  rw [mul_inv_cancel, (Γ.ker j 1 (one_mem _)).1 (one_mem _)] at h2
  linear_combination -h2
omit [TopologicalSpace Q] in
theorem sectionConjAction_mul_inv_eq_commutator {a : Q} (ha : a ∈ Γ.H 1) (f : F) : sectionConjAction ac a s f * (s f)⁻¹ = a * (s f * a⁻¹ * (s f)⁻¹) := by
  rw [sectionConjAction_apply, map_inv, (mem_filtration_one_iff.1 ha).2]; simp [mul_assoc]
omit [TopologicalSpace Q] in
theorem sectionCongr_sectionConjAction_self {a : Q} (ha : a ∈ Γ.H (j + 1)) : sectionCongr Γ (j + 1) (sectionConjAction ac a s) s := fun f => by
  rw [sectionConjAction_mul_inv_eq_commutator (filtration_succ_le_one j ha)]
  exact mul_mem ha ((Γ.no _).conj_mem _ (inv_mem ha) _)
theorem sectionDiff_sectionConjAction_self (h : isInnerSection la ac s) {a : Q} (ha : a ∈ Γ.H (j + 1)) (x : F) k φ ψ (hT : IsScaledPullback 1 (MulAut.conj x ∘ ·) φ ψ) :
    sectionDiff Γ (j + 1) (sectionConjAction ac a s) s x k φ = Γ.pr _ a k φ - Γ.pr _ a k ψ := by
  simp only [sectionDiff]
  rw [sectionConjAction_mul_inv_eq_commutator (filtration_succ_le_one j ha), Γ.mul _ _ _ _ ha _ ((Γ.no _).conj_mem _ (inv_mem ha) _), pr_conj_innerSection_eq_of_tv h x _ (inv_mem ha) k φ ψ hT, filtration_pr_inv₃ ha, sub_eq_add_neg]
theorem bc_sectionDiff_sectionConjAction (h : isInnerSection la ac s) {a : Q} (ha : a ∈ Γ.H (j + 1)) : IsMeasureCoboundary₂ (sectionDiff Γ (j + 1) (sectionConjAction ac a s) s) := by
  refine ⟨Γ.pr _ a⁻¹, ⟨Γ.ms _ _ (inv_mem ha), Γ.co _ _ (inv_mem ha)⟩, fun x k φ ψ hT => ?_⟩
  rw [sectionDiff_sectionConjAction_self h ha x k φ ψ hT, filtration_pr_inv₃ ha, filtration_pr_inv₃ ha]; ring
theorem exists_tv_one_conj [Pf F] (x : F) {k : ℕ} (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k))) : ∃ ψ, IsScaledPullback 1 (MulAut.conj x ∘ ·) φ ψ := by
  refine ⟨φ.comap ⟨(MulAut.conj x ∘ ·), continuous_pi fun i => ?_⟩, fun t => by simp⟩
  change Continuous fun t : Fin j → F => x * t i * x⁻¹
  fun_prop
theorem exists_sectionCongr_succ_of_coboundary [Pf F] (hRL : SurfaceGroupFunctionalLemma) (S : ProPSurfaceGroup p g n F) (hy : 2 < 2 * g + n)
    (nj : ∀ j (m : TestFunctionFunctional p (Fin (j + 1) → F)), IsAutomorphismLeadingTerm m ↔ ∃ b ∈ Γ.H (j + 1), Γ.pr (j + 1) b = m)
    (h1 : isInnerSection la ac s) (h : sectionCongr Γ (j + 1) s s') (hb : IsMeasureCoboundary₂ (sectionDiff Γ (j + 1) s s')) : ∃ a ∈ Γ.H 1, sectionCongr Γ (j + 2) (sectionConjAction ac a s) s' := by
  obtain ⟨m, hm, hb⟩ := hb
  obtain ⟨a, ha, rfl⟩ := (nj j m).1 (hRL p g n F S _ m hy hm fun x => ⟨_, (nj j _).2 ⟨_, h x, rfl⟩, hb x⟩)
  refine ⟨a, filtration_succ_le_one j ha, fun f => (Γ.ker _ _ (sectionCongr_trans (sectionCongr_sectionConjAction_self ha) h f)).2 fun k φ => ?_⟩
  obtain ⟨ψ, hT⟩ := exists_tv_one_conj f φ
  have e := congrFun (congrFun (congrFun (sectionDiff_trans_eq_add (sectionCongr_sectionConjAction_self ha) h) f) k) φ
  refine e.trans ?_
  change sectionDiff Γ _ _ _ f k φ + sectionDiff Γ _ _ _ f k φ = 0
  rw [sectionDiff_sectionConjAction_self h1 ha f k φ ψ hT, hb f k φ ψ hT]; ring
theorem mem_H_succ_of_sectionCongr [Pf F] (hCI : NoInvariantFunctional) (S : ProPSurfaceGroup p g n F) (hy : 2 < 2 * g + n) (h1 : isInnerSection la ac s) {a : Q} (ha : a ∈ Γ.H 1) (j : ℕ)
    (h : sectionCongr Γ (j + 1) (sectionConjAction ac a s) s) : a ∈ Γ.H (j + 1) := by
  induction j with
  | zero => exact ha
  | succ j ih =>
    have hj := ih fun f => Γ.anti _ (h f)
    refine (Γ.ker _ _ hj).2 fun k φ => ?_
    have h2 := hCI p g n F S (j + 1) k (AddMonoidHom.mk' (Γ.pr _ a k) ((Γ.ms _ _ hj).1 k)) hy (fun x φ ψ hT => by
      have h3 := sectionDiff_sectionConjAction_self h1 hj x k φ ψ (fun t => by simpa using hT t)
      have h4 := (Γ.ker _ _ (sectionCongr_sectionConjAction_self hj x)).1 (h x) k φ
      exact sub_eq_zero.1 (h3.symm.trans h4)) (φ - LocallyConstant.const _ (φ 1)) (sub_self (φ 1))
    have h3 := (Γ.ms _ _ hj).1 k (φ - LocallyConstant.const _ (φ 1)) (LocallyConstant.const _ (φ 1))
    rw [sub_add_cancel, Γ.co _ _ hj, add_zero] at h3
    exact h3.trans h2
theorem isMeasureCoboundary_sub {o o' : F → TestFunctionFunctional p (Fin j → F)} (h : IsMeasureCoboundary₂ o) (h' : IsMeasureCoboundary₂ o') : IsMeasureCoboundary₂ (o - o') := by
  obtain ⟨m, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := h
  obtain ⟨m', ⟨⟨b1, b2⟩, b3⟩, b4⟩ := h'
  refine ⟨m - m', ⟨⟨fun k φ ψ => ?_, fun k k' θ φ ψ hT => ?_⟩, fun k r => ?_⟩, fun x k φ ψ hT => ?_⟩
  · simp only [Pi.sub_apply, a1, b1]; ring
  · simp only [Pi.sub_apply, a2 k k' θ φ ψ hT, b2 k k' θ φ ψ hT, map_sub]
  · simp [a3, b3]
  · simp only [Pi.sub_apply, a4 x k φ ψ hT, b4 x k φ ψ hT]; ring
theorem isMeasureCoboundary_sectionDiff_of_fixed [Pf F] (hCI : NoInvariantFunctional) (S : ProPSurfaceGroup p g n F) (hy : 2 < 2 * g + n) (h1 : isInnerSection la ac s) {b b' : Q} (e1 : la b = la b') (e2 : ac b = ac b')
    (hb' : sectionConjAction ac b' s = s) (h : sectionCongr Γ (j + 1) (sectionConjAction ac b s) s) : IsMeasureCoboundary₂ (sectionDiff Γ (j + 1) (sectionConjAction ac b s) s) := by
  have e : sectionConjAction ac b s = sectionConjAction ac (b * b'⁻¹) s := by
    conv_rhs => rw [← hb', ← sectionConjAction_mul]
    simp
  rw [e] at h ⊢
  exact bc_sectionDiff_sectionConjAction h1 (mem_H_succ_of_sectionCongr hCI S hy h1 (mem_filtration_one_iff.2 ⟨by simp [e1], by simp [e2]⟩) j h)
end ProPGrothendieck.CuspidalExtension
