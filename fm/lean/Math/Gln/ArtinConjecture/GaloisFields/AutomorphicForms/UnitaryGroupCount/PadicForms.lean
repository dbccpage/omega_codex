import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.IntegralMatrices
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Matrix Classical
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArtinGalois.UnitaryFormCount
noncomputable section
namespace ArtinGaloisProofs.UnitaryCountDimensionReduction

section absg
variable {p : ℕ} [Fact p.Prime] {G Γ₁ : Type} [Group G] [Group Γ₁] {κ : Type} [Fintype κ] [DecidableEq κ]

def PadicFormsOfLevel (j : Γ₁ →* G) (Δ U' : Subgroup G) (τ : G →* Matrix κ κ (Ql p)) (V : Subgroup Γ₁) (χ : Γ₁ → Ql p) :
    Set (G → κ → Ql p) :=
  {f | (∀ δ ∈ Δ, ∀ x, f (δ * x) = f x) ∧ ∀ u ∈ V, ∀ u' ∈ U', ∀ x, τ (j u * u') *ᵥ f (x * (j u * u')) = χ u • f x}

def Og (τ : G →* Matrix κ κ (Ql p)) (J : Finset G) (s : Ql p) (f : G → κ → Ql p) : G → κ → Ql p :=
  fun x => ∑ g ∈ J, (s • τ g) *ᵥ f (x * g)

theorem form_comp_iff_mem_padicForms (E : Cf p) {j : Γ₁ →* G} {i : G →* Γ₁} {T : Subgroup G} (D : IsProductDecomposition₃ j i T) (Δ U' : Subgroup G)
    (hU' : U' ≤ T) (τ : G →* Matrix κ κ (Ql p)) (V K₁ : Subgroup Γ₁) (hV : V ≤ K₁)
    (hτ1 : ∀ u ∈ K₁, ∀ r c, τ (j u) r c ∈ OE E) (hτ2 : ∀ u ∈ U', ∀ r c, τ u r c ∈ OE E) (χ : Γ₁ → OE E)
    (χ' : Γ₁ → Ql p) (hχ : ∀ u ∈ V, (χ u : Ql p) = χ' u) (f : G → κ → Ql p) :
    IsIntegralForm₂ (Δ.comap D.e.toMonoidHom) V (U'.comap T.subtype) (fun x => liftM E (τ (j x))) (fun h => liftM E (τ h)) χ
      (f ∘ D.e) ↔ f ∈ PadicFormsOfLevel j Δ U' τ V χ' := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun δ hδ x => ?_, fun u hu u' hu' x => ?_⟩
    · obtain ⟨δ', rfl⟩ := D.e.surjective δ
      obtain ⟨x', rfl⟩ := D.e.surjective x
      have := h1 δ' (by simpa [Subgroup.mem_comap] using hδ) x'
      simpa [map_mul] using this
    · obtain ⟨x', rfl⟩ := D.e.surjective x
      have := h2 u hu ⟨u', hU' hu'⟩ (Subgroup.mem_comap.2 hu') x'
      rw [up_mul, up_liftM (hτ1 u (hV hu)), up_liftM (hτ2 u' hu'), ← map_mul] at this
      have ee : D.e (x' * (u, ⟨u', hU' hu'⟩)) = D.e x' * (j u * u') := by rw [map_mul]; rfl
      rw [← hχ u hu]
      simpa only [Function.comp, ee] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun δ hδ x => ?_, fun u hu u' hu' x => ?_⟩
    · have : D.e δ ∈ Δ := by simpa [Subgroup.mem_comap] using hδ
      simp only [Function.comp, map_mul]; exact h1 _ this _
    · have hu'' : (u' : G) ∈ U' := Subgroup.mem_comap.1 hu'
      rw [up_mul, up_liftM (hτ1 u (hV hu)), up_liftM (hτ2 _ hu''), ← map_mul, hχ u hu]
      have ee : D.e (x * (u, u')) = D.e x * (j u * u') := by rw [map_mul]; rfl
      simp only [Function.comp, ee]
      exact h2 u hu u' hu'' _

theorem op_eq (E : Cf p) {j : Γ₁ →* G} {i : G →* Γ₁} {T : Subgroup G} (D : IsProductDecomposition₃ j i T) (τ : G →* Matrix κ κ (Ql p))
    (J : Finset G) (hJ : ∀ g ∈ J, g ∈ T) (s : Ql p) (hcf : ∀ g ∈ J, ∀ r c, (s • τ g) r c ∈ OE E)
    (f : G → κ → Ql p) :
    IntegralOperator (J.subtype (· ∈ T)) (fun h => liftM E (s • τ h)) (f ∘ D.e) = (Og τ J s f) ∘ D.e := by
  ext x r
  simp only [IntegralOperator, Og, Function.comp]
  have e1 : ∀ h ∈ J.subtype (· ∈ T), up (liftM E (s • τ h)) *ᵥ f (D.e (x * (1, h))) =
      (fun g : G => (s • τ g) *ᵥ f (D.e x * g)) h := by
    intro h hh
    have hh' : (h : G) ∈ J := by simpa using hh
    have ee : D.e (x * (1, h)) = D.e x * h := by rw [map_mul]; show D.e x * (j 1 * h) = _; simp
    rw [up_liftM (hcf _ hh'), ee]
  rw [Finset.sum_congr rfl e1, Finset.sum_subtype_of_mem (fun g : G => (s • τ g) *ᵥ f (D.e x * g)) hJ]

theorem absG (hA : AbsCount) (E : Cf p) (hE : FiniteDimensional ℚ_[p] E) {j : Γ₁ →* G} {i : G →* Γ₁}
    {T : Subgroup G} (D : IsProductDecomposition₃ j i T) (Δ U' : Subgroup G) (hU' : U' ≤ T) (τ : G →* Matrix κ κ (Ql p))
    (K H K₁ : Subgroup Γ₁) (θ : Γ₁ → Ql p) {I : Type} (J : I → Finset G) (s : I → Ql p) (f₀ : G → κ → Ql p)
    (c₀ : I → Ql p) (hKH : K ≤ H) (hHK : H ≤ K₁) (hn : ∀ g ∈ K₁, ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    (hidx : ∃ a, K.relIndex K₁ = p ^ a) (hτ1 : ∀ u ∈ K₁, ∀ r c, τ (j u) r c ∈ OE E)
    (hτ2 : ∀ u ∈ U', ∀ r c, τ u r c ∈ OE E) (hθ : ∀ a ∈ H, ∀ b ∈ H, θ (a * b) = θ a * θ b)
    (hθK : ∀ a ∈ K, θ a = 1) (hθO : ∀ a ∈ H, θ a ∈ OE E)
    (hR : ∃ R : Finset G, ∀ x, ∃ δ ∈ Δ, ∃ r ∈ R, ∃ u ∈ K₁, ∃ u' ∈ U', x = δ * r * (j u * u'))
    (hst : ∀ x, ∀ δ ∈ Δ, ∀ u ∈ K₁, ∀ u' ∈ U', x⁻¹ * δ * x = j u * u' → δ = 1)
    (hJ : ∀ b, ∀ g ∈ J b, g ∈ T) (hcf : ∀ b, ∀ g ∈ J b, ∀ r c, (s b • τ g) r c ∈ OE E)
    (hspan : ∀ f ∈ PadicFormsOfLevel j Δ U' τ K 1, (∀ b, Og τ (J b) (s b) f ∈ PadicFormsOfLevel j Δ U' τ K 1) ∧
      (∀ b b', Og τ (J b) (s b) (Og τ (J b') (s b') f) = Og τ (J b') (s b') (Og τ (J b) (s b) f)) ∧
      f ∈ Submodule.span (Ql p) {f' | f' ∈ PadicFormsOfLevel j Δ U' τ K 1 ∧ ∀ b, ∃ c : Ql p, Og τ (J b) (s b) f' = c • f'})
    (hf₀ : f₀ ∈ PadicFormsOfLevel j Δ U' τ K₁ 1) (hf₀0 : f₀ ≠ 0) (hc₀ : ∀ b, Og τ (J b) (s b) f₀ = c₀ b • f₀)
    (hc₀O : ∀ b, c₀ b ∈ OE E) :
    H.relIndex K₁ ≤ Module.finrank (Ql p) (Submodule.span (Ql p)
      {f | f ∈ PadicFormsOfLevel j Δ U' τ H θ ∧ ∀ b, ∃ c : Ql p, ‖c - c₀ b‖ < 1 ∧ Og τ (J b) (s b) f = c • f}) := by
  set e := D.e with he_def
  set Δ' : Subgroup (Γ₁ × T) := Δ.comap e.toMonoidHom with hΔ'
  set U'' : Subgroup T := U'.comap T.subtype with hU''
  set τ₁ : Γ₁ → Matrix κ κ (OE E) := fun x => liftM E (τ (j x)) with hτ₁
  set τ' : T → Matrix κ κ (OE E) := fun h => liftM E (τ h) with hτ'
  set θ' : Γ₁ → OE E := fun x => integralScalarLift E (θ x) with hθ'
  set J' : I → Finset T := fun b => (J b).subtype (· ∈ T) with hJ'
  set cf : I → T → Matrix κ κ (OE E) := fun b h => liftM E (s b • τ h) with hcf'
  set c₀' : I → OE E := fun b => integralScalarLift E (c₀ b) with hc₀'
  have hone : ∀ r c, (1 : Matrix κ κ (Ql p)) r c ∈ OE E := by
    intro r c; by_cases h : r = c
    · simp only [Matrix.one_apply, h, if_true]; exact (OE E).one_mem
    · simp only [Matrix.one_apply, h, if_false]; exact (OE E).zero_mem
  have lone : liftM E (1 : Matrix κ κ (Ql p)) = 1 := up_inj (by rw [up_liftM hone, up_one])
  have hfm : ∀ (V : Subgroup Γ₁), V ≤ K₁ → ∀ (χ : Γ₁ → OE E) (χ' : Γ₁ → Ql p), (∀ u ∈ V, (χ u : Ql p) = χ' u) →
      ∀ f, IsIntegralForm₂ Δ' V U'' τ₁ τ' χ (f ∘ e) ↔ f ∈ PadicFormsOfLevel j Δ U' τ V χ' :=
    fun V hV χ χ' hχ f => form_comp_iff_mem_padicForms E D Δ U' hU' τ V K₁ hV hτ1 hτ2 χ χ' hχ f
  have h1c : ∀ u ∈ K, ((1 : Γ₁ → OE E) u : Ql p) = (1 : Γ₁ → Ql p) u := fun u _ => by simp
  have h1c' : ∀ u ∈ K₁, ((1 : Γ₁ → OE E) u : Ql p) = (1 : Γ₁ → Ql p) u := fun u _ => by simp
  have hop : ∀ b f, IntegralOperator (J' b) (cf b) (f ∘ e) = (Og τ (J b) (s b) f) ∘ e :=
    fun b f => op_eq E D τ (J b) (hJ b) (s b) (hcf b) f
  let L : (G → κ → Ql p) ≃ₗ[Ql p] (Γ₁ × T → κ → Ql p) := LinearEquiv.funCongrLeft (Ql p) (κ → Ql p) e.toEquiv
  have hL : ∀ f, L f = f ∘ e := fun f => rfl
  have hcomp : ∀ f' : Γ₁ × T → κ → Ql p, f' = (f' ∘ e.symm) ∘ e := fun f' => by funext x; simp
  have key := hA p E Γ₁ T κ I Δ' K H K₁ U'' τ₁ τ' θ' J' cf (f₀ ∘ e) c₀' hE hKH hHK hn hidx
    (by simp [hτ₁, lone])
    (fun a ha b hb => by simp only [hτ₁, map_mul]; exact liftM_mul (hτ1 a ha) (hτ1 b hb))
    (by simp [hτ', lone])
    (fun a ha b hb => by
      simp only [hτ', Subgroup.coe_mul, map_mul]
      exact liftM_mul (hτ2 _ (Subgroup.mem_comap.1 ha)) (hτ2 _ (Subgroup.mem_comap.1 hb)))
    (fun a ha => ⟨fun b hb => liftM_comm (by rw [← map_mul, ← map_mul, D.comm a b b.2]),
      fun b h => liftM_comm (by rw [Matrix.mul_smul, Matrix.smul_mul, ← map_mul, ← map_mul, D.comm a h h.2])⟩)
    (fun a ha b hb => Subtype.ext (by
      simp only [hθ', Subring.coe_mul]
      rw [integralScalarLift_coe (hθO _ (H.mul_mem ha hb)), integralScalarLift_coe (hθO a ha), integralScalarLift_coe (hθO b hb), hθ a ha b hb]))
    (fun a ha => Subtype.ext (by simp only [hθ']; rw [integralScalarLift_coe (hθO a (hKH ha)), hθK a ha]; rfl))
    (by
      obtain ⟨R, hR⟩ := hR
      refine ⟨R.image e.symm, fun x => ?_⟩
      obtain ⟨δ, hδ, r, hr, u, hu, u', hu', hx⟩ := hR (e x)
      refine ⟨e.symm δ, by simpa [hΔ', Subgroup.mem_comap] using hδ, e.symm r, Finset.mem_image_of_mem _ hr,
        (u, ⟨u', hU' hu'⟩), Subgroup.mem_prod.2 ⟨hu, Subgroup.mem_comap.2 hu'⟩, ?_⟩
      apply e.injective
      rw [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hx]
      rfl)
    (by
      intro x δ hδ hmem
      obtain ⟨h1, h2⟩ := Subgroup.mem_prod.1 hmem
      have hδ' : e δ ∈ Δ := by simpa [hΔ', Subgroup.mem_comap] using hδ
      have := hst (e x) (e δ) hδ' (x⁻¹ * δ * x).1 h1 ((x⁻¹ * δ * x).2 : G) (Subgroup.mem_comap.1 h2)
        (by rw [← map_inv, ← map_mul, ← map_mul]; rfl)
      exact e.map_eq_one_iff.1 this)
    (by
      intro f' hf'
      set f := f' ∘ e.symm
      have hf'e : f' = f ∘ e := hcomp f'
      rw [hf'e] at hf' ⊢
      have hf : f ∈ PadicFormsOfLevel j Δ U' τ K 1 := (hfm K (hKH.trans hHK) 1 1 h1c f).1 hf'
      obtain ⟨ha, hb, hc⟩ := hspan f hf
      refine ⟨fun b => ?_, fun b b' => ?_, ?_⟩
      · rw [hop]; exact (hfm K (hKH.trans hHK) 1 1 h1c _).2 (ha b)
      · rw [hop, hop, hop, hop, hb b b']
      · have : L f ∈ Submodule.span (Ql p) (L '' {f' | f' ∈ PadicFormsOfLevel j Δ U' τ K 1 ∧ ∀ b, ∃ c : Ql p, Og τ (J b) (s b) f' = c • f'}) := by
          rw [← LinearEquiv.coe_coe, Submodule.span_image]; exact Submodule.mem_map_of_mem hc
        refine Submodule.span_mono ?_ this
        rintro _ ⟨g, ⟨hg1, hg2⟩, rfl⟩
        refine ⟨(hfm K (hKH.trans hHK) 1 1 h1c g).2 hg1, fun b => ?_⟩
        obtain ⟨c, hc⟩ := hg2 b
        exact ⟨c, by rw [hL, hop, hc]; rfl⟩)
    ((hfm K₁ le_rfl 1 1 h1c' f₀).2 hf₀)
    (by
      intro h; apply hf₀0; funext x
      have := congrFun h (e.symm x)
      simpa using this)
    (fun b => by rw [hop, hc₀ b, integralScalarLift_coe (hc₀O b)]; rfl)
  refine key.trans (le_of_eq ?_)
  have hθc : ∀ u ∈ H, ((θ' u : OE E) : Ql p) = θ u := fun u hu => integralScalarLift_coe (hθO u hu)
  have hS : {f : Γ₁ × T → κ → Ql p | IsIntegralForm₂ Δ' H U'' τ₁ τ' θ' f ∧ ∀ b, ∃ c : Ql p, ‖c - c₀' b‖ < 1 ∧
      IntegralOperator (J' b) (cf b) f = c • f} =
      L '' {f | f ∈ PadicFormsOfLevel j Δ U' τ H θ ∧ ∀ b, ∃ c : Ql p, ‖c - c₀ b‖ < 1 ∧ Og τ (J b) (s b) f = c • f} := by
    ext f'
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨f' ∘ e.symm, ⟨(hfm H hHK θ' θ hθc _).1 (by rwa [← hcomp f']), fun b => ?_⟩, (hcomp f').symm⟩
      obtain ⟨c, hc1, hc2⟩ := h2 b
      refine ⟨c, by rwa [hc₀', integralScalarLift_coe (hc₀O b)] at hc1, ?_⟩
      rw [hcomp f', hop] at hc2
      funext x
      have := congrFun hc2 (e.symm x)
      simpa using this
    · rintro ⟨f, ⟨h1, h2⟩, rfl⟩
      refine ⟨(hfm H hHK θ' θ hθc f).2 h1, fun b => ?_⟩
      obtain ⟨c, hc1, hc2⟩ := h2 b
      refine ⟨c, by rwa [hc₀', integralScalarLift_coe (hc₀O b)], ?_⟩
      rw [hL, hop, hc2]; rfl
  rw [hS, ← LinearEquiv.coe_coe, Submodule.span_image]
  exact LinearEquiv.finrank_map_eq L _

end absg
end ArtinGaloisProofs.UnitaryCountDimensionReduction
