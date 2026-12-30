import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.IntermediateStatements
namespace AbsoluteGrothendieck.LocalSteinbergForms.CupProductNonvanishing
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "𝒢" => PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

theorem nz_open_sub (H : Subgroup 𝒢) (hO : IsOpen (H : Set 𝒢)) (f : H → PadicAlgCl p)
    (hf : IsLocallyConstant f) (h1 : f 1 = 1) :
    ∃ F : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] F ∧
      ∀ g ∈ F.fixingSubgroup, ∃ h : g ∈ H, f ⟨g, h⟩ = 1 := by
  have hS : IsOpen (Subtype.val '' (f ⁻¹' {1}) : Set 𝒢) :=
    hO.isOpenMap_subtype_val _ (hf.isOpen_fiber 1)
  have h1S : (1 : 𝒢) ∈ Subtype.val '' (f ⁻¹' {1}) := ⟨1, h1, rfl⟩
  obtain ⟨F, hF, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).1 (hS.mem_nhds h1S)
  refine ⟨F, hF, fun g hg => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hsub hg
  exact ⟨x.2, hx⟩

variable (p) in
theorem hilbertNinetyOpenSubgroups_holds : HilbertNinetyOpenSubgroups p := by
  intro H hO f hf hf0 hfc
  classical
  have h1 : f 1 = 1 := by
    have h := hfc 1 1
    rw [mul_one] at h
    have h2 : ((1 : H) : 𝒢) (f 1) = f 1 := rfl
    rw [h2] at h
    have h' : f 1 * 1 = f 1 * f 1 := by rw [mul_one]; exact h
    exact (mul_left_cancel₀ (hf0 1) h').symm
  obtain ⟨F, hFd, hF⟩ := nz_open_sub H hO f hf h1
  let H'' : Subgroup 𝒢 := F.fixingSubgroup
  have hO'' : IsOpen (H'' : Set 𝒢) := F.fixingSubgroup_isOpen
  have hle : H'' ≤ H := fun g hg => (hF g hg).1
  let f' : 𝒢 → PadicAlgCl p := fun g => if h : g ∈ H then f ⟨g, h⟩ else 1
  have hf' : ∀ g (h : g ∈ H), f' g = f ⟨g, h⟩ := fun g h => dif_pos h
  have hfne : ∀ σ ∈ H, f' σ ≠ 0 := fun σ h => by rw [hf' σ h]; exact hf0 _
  have hf1 : ∀ h ∈ H'', f' h = 1 := fun g hg => by rw [hf' g (hle hg)]; exact (hF g hg).2
  have hfc' : ∀ σ ∈ H, ∀ τ ∈ H, f' (σ * τ) = f' σ * σ (f' τ) := fun σ hσ τ hτ => by
    rw [hf' _ (H.mul_mem hσ hτ), hf' σ hσ, hf' τ hτ]; exact hfc ⟨σ, hσ⟩ ⟨τ, hτ⟩
  have hfaith : ∀ g : 𝒢, (∀ x : PadicAlgCl p, (∀ σ ∈ H'', σ x = x) → g x = x) → g ∈ H'' := by
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact hg x (fun σ hσ => by rw [IntermediateField.mem_fixingSubgroup_iff] at hσ; exact hσ x hx)
  let K : Subgroup H := H''.subgroupOf H
  have hKo : IsOpen (K : Set H) := hO''.preimage continuous_subtype_val
  have : Finite (H ⧸ K) := Subgroup.quotient_finite_of_isOpen' H K hO hKo
  have : Fintype (H ⧸ K) := Fintype.ofFinite _
  let M : Submonoid (PadicAlgCl p) :=
    { carrier := {x | ∀ σ ∈ H'', σ x = x}
      mul_mem' := fun {x y} hx hy σ hσ => by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [map_mul, hx σ hσ, hy σ hσ]
      one_mem' := fun σ _ => map_one _ }
  let r : H ⧸ K → 𝒢 := fun q => ((q.out : H) : 𝒢)
  have hr : ∀ q, r q ∈ H := fun q => (q.out : H).2
  let χ : (H ⧸ K) → (M →* PadicAlgCl p) := fun q =>
    { toFun := fun x => (r q) (x : PadicAlgCl p)
      map_one' := by simp
      map_mul' := by intro x y; simp }
  have hχ : Function.Injective χ := by
    intro q1 q2 h12
    have hx : ∀ x : PadicAlgCl p, (∀ σ ∈ H'', σ x = x) → r q2 x = r q1 x := by
      intro x hx
      have := congrArg (fun φ : M →* PadicAlgCl p => φ ⟨x, hx⟩) h12
      exact this.symm
    have hmem : (r q1)⁻¹ * r q2 ∈ H'' := by
      apply hfaith
      intro x hx'
      rw [AlgEquiv.mul_apply, hx x hx', ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have hK : (q1.out : H)⁻¹ * q2.out ∈ K := by
      rw [Subgroup.mem_subgroupOf]; exact hmem
    have := (QuotientGroup.eq (s := K)).2 hK
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
  have hli := (linearIndependent_monoidHom M (PadicAlgCl p)).comp χ hχ
  obtain ⟨c, hc⟩ : ∃ c : M, ∑ q, f' (r q) * χ q c ≠ 0 := by
    by_contra h
    have h' : ∀ c : M, ∑ q, f' (r q) * χ q c = 0 := fun c => by_contra fun hc => h ⟨c, hc⟩
    have h0 := Fintype.linearIndependent_iff.1 hli (fun q => f' (r q)) (by
      funext c
      simpa [Finset.sum_apply] using h' c)
    exact hfne _ (hr (QuotientGroup.mk 1 : H ⧸ K)) (h0 _)
  let Ef : 𝒢 → PadicAlgCl p := fun g => f' g * g (c : PadicAlgCl p)
  have hE : ∀ g ∈ H, ∀ h ∈ H'', Ef (g * h) = Ef g := by
    intro g hg h hh
    simp only [Ef]
    rw [hfc' g hg h (hle hh), hf1 h hh, map_one, mul_one, AlgEquiv.mul_apply, c.2 h hh]
  have hEq : ∀ (g : H), Ef (r (QuotientGroup.mk g)) = Ef g := by
    intro g
    have h1 : (g : H)⁻¹ * (QuotientGroup.mk g : H ⧸ K).out ∈ K := by
      apply (QuotientGroup.eq (s := K)).1
      rw [QuotientGroup.out_eq']
    rw [Subgroup.mem_subgroupOf] at h1
    have h2 : r (QuotientGroup.mk g) =
        (g : 𝒢) * (((g : H)⁻¹ * (QuotientGroup.mk g : H ⧸ K).out : H) : 𝒢) := by
      simp [r]
    rw [h2, hE _ g.2 _ h1]
  have hτ : ∀ τ ∈ H, ∀ g ∈ H, τ (Ef g) = (f' τ)⁻¹ * Ef (τ * g) := by
    intro τ hτ g hg
    simp only [Ef]
    rw [hfc' τ hτ g hg, AlgEquiv.mul_apply, map_mul]
    have := hfne τ hτ
    field_simp
  set γ0 : PadicAlgCl p := ∑ q, Ef (r q) with hγ0
  have hγ0ne : γ0 ≠ 0 := by simpa [γ0, Ef, χ] using hc
  have hact : ∀ τ ∈ H, τ γ0 = (f' τ)⁻¹ * γ0 := by
    intro τ hτ'
    rw [hγ0, map_sum, Finset.mul_sum]
    have h1 : ∀ q : H ⧸ K, τ (Ef (r q)) = (f' τ)⁻¹ * Ef (r ((⟨τ, hτ'⟩ : H) • q)) := by
      intro q
      rw [hτ τ hτ' _ (hr q)]
      congr 1
      have h3 : ((⟨τ, hτ'⟩ : H) • q) = QuotientGroup.mk (⟨τ, hτ'⟩ * (q.out : H)) := by
        conv_lhs => rw [← QuotientGroup.out_eq' q]
        rfl
      rw [h3, hEq]
      rfl
    simp_rw [h1]
    exact Fintype.sum_equiv (MulAction.toPerm (⟨τ, hτ'⟩ : H)) _ _ (fun q => rfl)
  refine ⟨γ0⁻¹, inv_ne_zero hγ0ne, fun g => ?_⟩
  rw [map_inv₀, hact g g.2, mul_inv, inv_inv, hf' g g.2]

end
end AbsoluteGrothendieck.LocalSteinbergForms.CupProductNonvanishing
