import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedRepresentations.TransposeInverse
set_option autoImplicit false
open NumberField IsDedekindDomain Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedDualInvolution
open ArtinGaloisProofs.a12_satake SymplecticTransfer

section rep
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem rmul (ρ : Representation ℂ G V) (a b : G) (y : V) : ρ a (ρ b y) = ρ (a * b) y := by
  rw [map_mul]; rfl

theorem cyc (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible) {v : V} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun g => ρ g v) = ⊤ := by
  let W : Subrepresentation ρ := ⟨Submodule.span ℂ (Set.range fun g => ρ g v), fun g u hu => by
    have hle : Submodule.span ℂ (Set.range fun h => ρ h v) ≤
        (Submodule.span ℂ (Set.range fun h => ρ h v)).comap (ρ g) := by
      rw [Submodule.span_le]; rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨g * h, (rmul ρ g h v).symm⟩
    exact hle hu⟩
  rcases hρ.eq_bot_or_eq_top W with h | h
  · exfalso; apply hv
    let Z : Subrepresentation ρ := ⟨⊥, fun g u hu => by
      rw [Submodule.mem_bot] at hu ⊢; rw [hu, map_zero]⟩
    have hWZ : W ≤ Z := h ▸ bot_le
    have hvW : v ∈ W.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
    exact (Submodule.mem_bot ℂ).1 (hWZ hvW)
  · let T : Subrepresentation ρ := ⟨⊤, fun _ _ _ => Submodule.mem_top⟩
    have hTW : T ≤ W := h ▸ le_top
    exact eq_top_iff.2 hTW

variable [TopologicalSpace G]

theorem exists_invariant_linearForm_eq_one (ρ : Representation ℂ G V) (hsm : ∀ a, IsOpen {g | ρ g a = a}) (K : Subgroup G)
    [CompactSpace K] [SeparatelyContinuousMul K] {v : V} (hv : v ≠ 0) (hK : ∀ k ∈ K, ρ k v = v) :
    ∃ ℓ : V →ₗ[ℂ] ℂ, ℓ v = 1 ∧ ∀ k ∈ K, ∀ a, ℓ (ρ k a) = ℓ a := by
  set S : Set V := {y | ∃ k ∈ K, ∃ a, y = ρ k a - a} with hS
  have hnot : v ∉ Submodule.span ℂ S := by
    intro hmem
    obtain ⟨T, hTS, hvT⟩ := Submodule.mem_span_finite_of_mem_span hmem
    have hch : ∀ t : T, ∃ k ∈ K, ∃ a, (t : V) = ρ k a - a := fun t => hTS t.2
    choose kk hkk aa haa using hch
    let H : Subgroup K :=
      { carrier := {k | ∀ t : T, ρ (k : G) (aa t) = aa t}
        one_mem' := fun t => by simp
        mul_mem' := fun {x y} hx hy t => by
          show ρ ((x : G) * y) (aa t) = aa t
          rw [← rmul, hy t, hx t]
        inv_mem' := fun {x} hx t => by
          show ρ ((x : G)⁻¹) (aa t) = aa t
          conv_lhs => rw [← hx t]
          rw [rmul, inv_mul_cancel, map_one]; rfl }
    have hHo : IsOpen (H : Set K) := by
      have e : (H : Set K) = ⋂ t : T, Subtype.val ⁻¹' {g : G | ρ g (aa t) = aa t} := by
        ext k; simp only [Set.mem_iInter, Set.mem_preimage]; rfl
      rw [e]
      exact isOpen_iInter_of_finite fun t => (hsm (aa t)).preimage continuous_subtype_val
    have : Finite (K ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHo
    have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have : H.normalCore.FiniteIndex := Subgroup.finiteIndex_normalCore H
    haveI : Fintype (K ⧸ H.normalCore) := Fintype.ofFinite _
    set H' := H.normalCore with hH'
    let A : V →ₗ[ℂ] V := ∑ c : K ⧸ H', ρ ((Quotient.out c : K) : G)
    have hA : ∀ y, A y = ∑ c : K ⧸ H', ρ ((Quotient.out c : K) : G) y := fun y => LinearMap.sum_apply _ _ _
    have key : ∀ y, (∀ h ∈ H', ρ ((h : K) : G) y = y) → ∀ k (hk : k ∈ K), A (ρ k y) = A y := by
      intro y hy k hk
      rw [hA, hA]
      calc ∑ c : K ⧸ H', ρ ((Quotient.out c : K) : G) (ρ k y)
          = ∑ c : K ⧸ H', ρ ((Quotient.out (c * ((⟨k, hk⟩ : K) : K ⧸ H')) : K) : G) y := by
            refine Fintype.sum_congr _ _ fun c => ?_
            obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H' (Quotient.out c * ⟨k, hk⟩)
            rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at hh
            rw [hh, Subgroup.coe_mul, Subgroup.coe_mul, ← rmul, ← rmul, hy h h.2]
        _ = ∑ c : K ⧸ H', ρ ((Quotient.out c : K) : G) y :=
            Fintype.sum_equiv (Equiv.mulRight ((⟨k, hk⟩ : K) : K ⧸ H')) _ _ fun c => rfl
    have hfix : ∀ t : T, ∀ h ∈ H', ρ ((h : K) : G) (aa t) = aa t := fun t h hh =>
      (Subgroup.normalCore_le H hh) t
    have hA0 : Submodule.span ℂ (T : Set V) ≤ LinearMap.ker A := by
      rw [Submodule.span_le]
      intro t ht
      show A t = 0
      have e := haa ⟨t, ht⟩
      simp only at e
      rw [e, map_sub, key _ (hfix ⟨t, ht⟩) _ (hkk ⟨t, ht⟩), sub_self]
    have hAv : A v = (Fintype.card (K ⧸ H')) • v := by
      rw [hA]
      have e : ∀ c : K ⧸ H', ρ ((Quotient.out c : K) : G) v = v := fun c => hK _ (Quotient.out c).2
      simp [e]
    have h0 : A v = 0 := hA0 hvT
    rw [hAv] at h0
    rcases smul_eq_zero.1 ((Nat.cast_smul_eq_nsmul ℂ _ v).trans h0) with h | h
    · exact Fintype.card_ne_zero (Nat.cast_eq_zero.1 h)
    · exact hv h
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  refine ⟨(f v)⁻¹ • f, by simp [hf], fun k hk a => ?_⟩
  have hmem : ρ k a - a ∈ Submodule.span ℂ S := Submodule.subset_span ⟨k, hk, a, rfl⟩
  have h0 : f (ρ k a - a) = 0 := by
    have h1 : f (ρ k a - a) ∈ Submodule.map f (Submodule.span ℂ S) := Submodule.mem_map_of_mem hmem
    rw [hmap] at h1; exact (Submodule.mem_bot ℂ).1 h1
  rw [map_sub, sub_eq_zero] at h0
  simp [h0]

end rep

theorem dual_of {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) {N : ℕ} (e : Fin N → ℂ) (he : ∀ i, ‖e i‖ = 1)
    (σ₁ σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (v₁ : σ₁.V) (v₂ : σ₂.V)
    (h₁ : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.IsSphericalHeckeEigenvector₃ w σ₁ e v₁) (h₂ : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.IsSphericalHeckeEigenvector₃ w σ₂ (fun i => (starRingEnd ℂ) (e i)) v₂) :
    σ₁.IsDual σ₂ := by
  obtain ⟨hv₁, hK₁, hE₁⟩ := h₁
  obtain ⟨hv₂, hK₂, hE₂⟩ := h₂
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hK₁ hK₂
  obtain ⟨ℓ₁, hℓ₁, hi₁⟩ := exists_invariant_linearForm_eq_one σ₁.π σ₁.smooth (IntegralGLSubgroup w (Fin N)) hv₁ hK₁
  obtain ⟨ℓ₂, hℓ₂, hi₂⟩ := exists_invariant_linearForm_eq_one σ₂.π σ₂.smooth (IntegralGLSubgroup w (Fin N)) hv₂ hK₂
  have hm₁ := rmul σ₁.π
  have hm₂ := rmul σ₂.π
  have hF : ∀ g, ℓ₂ (σ₂.π g⁻¹ v₂) = ℓ₁ (σ₁.π g v₁) := by
    refine sph_inv w e he (F₁ := fun g => ℓ₁ (σ₁.π g v₁)) (F₂ := fun g => ℓ₂ (σ₂.π g v₂))
      ?_ ?_ ?_ ?_ (fun g => hE₁ ℓ₁ g 1) (fun g => hE₂ ℓ₂ g 1) ?_ ?_
    · intro x hx g; show ℓ₁ (σ₁.π (x * g) v₁) = _; rw [← hm₁, hi₁ x hx]
    · intro x hx g; show ℓ₁ (σ₁.π (g * x) v₁) = _; rw [← hm₁, hK₁ x hx]
    · intro x hx g; show ℓ₂ (σ₂.π (x * g) v₂) = _; rw [← hm₂, hi₂ x hx]
    · intro x hx g; show ℓ₂ (σ₂.π (g * x) v₂) = _; rw [← hm₂, hK₂ x hx]
    · show ℓ₁ (σ₁.π 1 v₁) = 1; rw [map_one]; exact hℓ₁
    · show ℓ₂ (σ₂.π 1 v₂) = 1; rw [map_one]; exact hℓ₂
  have cyc₁ := cyc σ₁.π σ₁.irr hv₁
  have cyc₂ := cyc σ₂.π σ₂.irr hv₂
  let B₀ : ((LocalCorrespondence.lf w).G N →₀ ℂ) →ₗ[ℂ] (σ₁.V →ₗ[ℂ] ℂ) :=
    Finsupp.linearCombination ℂ (fun h => ℓ₁ ∘ₗ σ₁.π h⁻¹)
  let Φ : ((LocalCorrespondence.lf w).G N →₀ ℂ) →ₗ[ℂ] σ₂.V := Finsupp.linearCombination ℂ (fun h => σ₂.π h v₂)
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]; exact cyc₂
  have hval : ∀ d g, B₀ d (σ₁.π g v₁) = ℓ₂ (σ₂.π g⁻¹ (Φ d)) := by
    intro d g
    simp only [B₀, Φ, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1
    rw [hm₁, hm₂, ← hF (h⁻¹ * g), _root_.mul_inv_rev, inv_inv]
  have hker : LinearMap.ker Φ ≤ LinearMap.ker B₀ := by
    intro d hd
    rw [LinearMap.mem_ker] at hd ⊢
    apply LinearMap.ext_on_range cyc₁
    intro g
    rw [hval, hd, map_zero, map_zero, LinearMap.zero_apply]
  let E := Φ.quotKerEquivOfSurjective hsurj
  let B : σ₂.V →ₗ[ℂ] σ₁.V →ₗ[ℂ] ℂ := (Submodule.liftQ _ B₀ hker) ∘ₗ (E.symm : σ₂.V →ₗ[ℂ] _)
  have hB : ∀ d, B (Φ d) = B₀ d := by
    intro d
    have e1 : E.symm (Φ d) = Submodule.Quotient.mk d := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    show Submodule.liftQ _ B₀ hker (E.symm (Φ d)) = B₀ d
    rw [e1, Submodule.liftQ_apply]
  have hgen : ∀ h a, B (σ₂.π h v₂) a = ℓ₁ (σ₁.π h⁻¹ a) := by
    intro h a
    have e1 : σ₂.π h v₂ = Φ (Finsupp.single h 1) := by simp [Φ]
    rw [e1, hB]; simp [B₀]
  refine ⟨B.flip, fun h0 => ?_, fun g a b => ?_⟩
  · have e0 := congrArg (fun F => F v₁ v₂) h0
    simp only [LinearMap.flip_apply, LinearMap.zero_apply] at e0
    have e1 := hgen 1 v₁
    rw [inv_one, map_one, map_one] at e1
    rw [Module.End.one_apply, Module.End.one_apply, hℓ₁] at e1
    rw [e1] at e0; exact one_ne_zero e0
  · have e2 : (B.flip (σ₁.π g a)) ∘ₗ σ₂.π g = B.flip a := by
      apply LinearMap.ext_on_range cyc₂
      intro h
      simp only [LinearMap.comp_apply, LinearMap.flip_apply]
      rw [hm₂, hgen, hgen, hm₁, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact LinearMap.congr_fun e2 b
