import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Basic

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
open Module Filter Topology Function ProPGrothendieck.CurveTowers
variable {p : ℕ} [Fact p.Prime]
theorem motivic_of_linearEquiv {Ω : Type} [Field Ω] {Γ Γ' H H' : Type} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ']
    [AddCommGroup H] [Module ℂ_[p] H] [AddCommGroup H'] [Module ℂ_[p] H'] {π : Γ → Ω → Ω} {η : Γ →* End ℂ_[p] H} {π' : Γ' → Ω → Ω} {η' : Γ' →* End ℂ_[p] H'} {Z : Subfield ℂ_[p]}
    (φ : Γ' →* Γ) (hφ : Continuous φ) (Φ : H' ≃ₗ[ℂ_[p]] H) (hπ : ∀ e, π' e = π (φ e)) (hη : ∀ e l, Φ (η' e l) = η (φ e) (Φ l)) (h : AbsoluteGenusZero.IsCutOutOfCurves π η Z) : AbsoluteGenusZero.IsCutOutOfCurves π' η' Z := by
  obtain ⟨Ω', _, _, _, t, C, ε, B, σ, a, ρ, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨Ω', _, _, inferInstance, t, C, ε, (· ∘ₗ Φ.toLinearMap) '' B, σ.comp φ, fun e => a (φ e), fun e => ρ (φ e),
    fun i => ⟨(h1 i).1, fun z m => ⟨((h1 i).2 z m).1.preimage hφ, fun e e' => by have := ((h1 i).2 z m).2 (φ e) (φ e'); rwa [← map_mul] at this⟩⟩,
    fun e => ⟨hπ e ▸ (h2 _).1, (h2 _).2.1, ?_⟩, h3, h4, h5, h6.trans ?_⟩
  · rintro _ ⟨T, m, rfl⟩
    refine LinearMap.ext fun l => ?_
    have := LinearMap.congr_fun ((h2 (φ e)).2.2 T m) (Φ l)
    simpa [hη] using this
  · rw [iSup_image]
    exact biSup_congr fun T _ => (LinearEquiv.range_comp Φ T).symm
variable {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [Group E]
theorem inv_apply_mem_of_finiteIndex (O : Subgroup P) [O.FiniteIndex] (k : MulAut P) (h : ∀ y ∈ O, k y ∈ O) : ∀ y ∈ O, k⁻¹ y ∈ O := fun y m => by
  have e : O = O.comap k.toMonoidHom := by_contra fun n => (Subgroup.index_strictAnti (lt_of_le_of_ne (show O ≤ O.comap k.toMonoidHom from h) n)).ne (O.index_comap_of_surjective k.surjective)
  exact e.ge (show k (k⁻¹ y) ∈ O by simpa using m)
variable [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
theorem exists_character_eigenspace_representation {j : P →* E} (ji : Injective j) (k : E →* MulAut P) (kc : ∀ e, Continuous (k e)) (ke : ∀ e y, j (k e y) = e * j y * e⁻¹) (O : OpenSubgroup P) (ψ : O →* ℂ_[p]) :
    ∃ (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* End ℂ_[p] H),
    (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹ ∧ ψ y = ψ x) ∧ (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) ∧
    ∀ (e : Γ) (l : H) (x y : ψ.ker), j y.1 = e.1 * j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x := by
  have : Finite (P ⧸ O.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ O.isOpen
  have : O.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let Γ : Subgroup E :=
    { carrier := {e | ∀ x : O, ∃ h : k e x ∈ O, ψ ⟨_, h⟩ = ψ x}
      mul_mem' := fun {a b} u v x => by
        obtain ⟨h, k⟩ := v x
        obtain ⟨h', k'⟩ := u ⟨_, h⟩
        simp only [map_mul]
        exact ⟨h', k'.trans k⟩
      one_mem' := fun x => ⟨by simp, by simp⟩
      inv_mem' := fun {a} u x => by
        have h : k a⁻¹ x ∈ O := map_inv k a ▸ inv_apply_mem_of_finiteIndex O.toSubgroup (k a) (fun y m => (u ⟨y, m⟩).1) x x.2
        exact ⟨h, (u ⟨_, h⟩).2.symm.trans (congrArg ψ (Subtype.ext (by simp)))⟩ }
  let b : Γ → O → O := fun e x => ⟨k e.1 x.1, (e.2 x).1⟩
  let c : Γ → ψ.ker → ψ.ker := fun e x => ⟨b e x, (e.2 x).2.trans x.2⟩
  let H : Submodule ℂ_[p] (ψ.ker → ℂ_[p]) :=
    { carrier := {l | l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x}
      add_mem' := fun u v => ⟨⟨u.1.1.add v.1.1, fun x y => by simp only [Pi.add_apply, u.1.2.1, v.1.2.1]; ring, by simp⟩, fun d x => by simp only [Pi.add_apply, u.2 d, v.2 d, mul_add]⟩
      zero_mem' := ⟨⟨continuous_const, by simp, by simp⟩, fun d x => by simp⟩
      smul_mem' := fun t l u => ⟨⟨u.1.1.const_smul t, fun x y => by simp only [Pi.smul_apply, u.1.2.1, smul_add], by simp⟩, fun d x => by simp only [Pi.smul_apply, u.2 d, smul_eq_mul, mul_left_comm]⟩ }
  have hc : ∀ e, ∀ l ∈ H, LinearMap.funLeft ℂ_[p] ℂ_[p] (c e) l ∈ H := fun e l ⟨m, w⟩ =>
    ⟨⟨m.1.comp (Continuous.subtype_mk (Continuous.subtype_mk ((kc e.1).comp (continuous_subtype_val.comp continuous_subtype_val)) _) _), fun x y => by
      show l (c e (x * y)) = l (c e x) + l (c e y)
      rw [← m.2.1]; exact congrArg l (Subtype.ext (Subtype.ext (map_mul _ _ _))), by simp⟩, fun d x => by
      show l (c e (MulAut.conjNormal d x)) = ψ d * l (c e x)
      rw [← (e.2 d).2, ← w]
      exact congrArg l (Subtype.ext (Subtype.ext (by simp [c, b])))⟩
  let η : Γ →* End ℂ_[p] H :=
    { toFun := fun e => (LinearMap.funLeft _ _ (c e⁻¹)).restrict (hc e⁻¹)
      map_one' := LinearMap.ext fun l => Subtype.ext (funext fun x => congrArg l.1 (Subtype.ext (Subtype.ext (by simp [c, b]))))
      map_mul' := fun a b' => LinearMap.ext fun l => Subtype.ext (funext fun x => congrArg l.1 (Subtype.ext (Subtype.ext (by simp [c, b, map_mul])))) }
  refine ⟨Γ, H, η, fun e => ⟨fun h x => ⟨⟨_, (h x).1⟩, ke e x, (h x).2⟩, fun h x => ?_⟩, fun _ => Iff.rfl, fun e l x y q => ?_⟩
  · obtain ⟨⟨y, m⟩, q, w⟩ := h x
    obtain rfl : y = k e x := ji (q.trans (ke e x).symm)
    exact ⟨m, w⟩
  · show l.1 (c e⁻¹ y) = l.1 x
    refine congrArg l.1 (Subtype.ext (Subtype.ext (ji ?_)))
    show j (k (e.1)⁻¹ y.1.1) = _
    rw [ke, show j y.1.1 = _ from q]
    group
end ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
