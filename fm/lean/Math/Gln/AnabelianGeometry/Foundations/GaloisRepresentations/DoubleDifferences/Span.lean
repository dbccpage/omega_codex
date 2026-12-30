import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.IrreducibilityStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.LiftUniqueness
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.MatrixRingMap
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.LatticeHypotheses
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

theorem matrix_map_mul_comm {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F)
    (f₁ f₂ : Pic Ω F →+ Pic Ω F) (h : T.mt f₁ * T.mt f₂ = T.mt f₂ * T.mt f₁) : mq T f₁ * mq T f₂ = mq T f₂ * mq T f₁ := by
  have h1 : ∀ f, T.mt f = (LinearMap.toMatrix' (mq T f)).map (algebraMap ℚ_[l] ℂ_[l]) := fun f => by
    simp only [PadicSections.G.ArtinSchreierPicard.PicardTorsionBasis.mt, mq, LinearMap.toMatrix'_toLin']
  rw [h1, h1, ← Matrix.map_mul, ← Matrix.map_mul] at h
  have h2 := Matrix.map_injective (algebraMap ℚ_[l] ℂ_[l]).injective h
  apply LinearMap.toMatrix'.injective
  rw [LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul]
  exact h2

theorem coe_aeval_restrict_apply₄ {K : Type} [Field K] {m : ℕ} (V : Submodule K (Fin m → K)) (A : Module.End K (Fin m → K))
    (a : Module.End K V) (h : ∀ v, (a v).1 = A v) (p : Polynomial K) (v : V) : (Polynomial.aeval a p v).1 = Polynomial.aeval A p v.1 := by
  have hpow : ∀ (n : ℕ) (w : V), ((a ^ n) w).1 = (A ^ n) w.1 := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ n ih => intro w; rw [pow_succ, Module.End.mul_apply, ih, h, pow_succ, Module.End.mul_apply]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, Submodule.coe_smul, hpow]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem doubleDifferenceSpan_of_irreducibility (hFd : ExistsNormalExtensionField) (hIr : TwiceDegreeIrreducibility) (hC2 : C2) (hK1 : K1) (hFu : SizeBounds₂) : DoubleDifferenceSpanStatement := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E _Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs ι hι F' _ _ M' τ' r' S' X' T' φ' N n g' ψ hGc' hN hRs' hne hdis hcom hsup hψ hLa
  obtain ⟨k', hkk', hNl, hM9⟩ := hFd l f r k ρ R Ω κ F B P b a ε E _Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs ι hι F' M' τ' r' S' X' T' φ' N n g' ψ hGc' hN hRs' hne hdis hcom hsup hψ hLa
  refine ⟨k', hkk', hNl.1, hM9, ?_⟩
  have hGk : ∀ {k1 k2 : FinitePadicSubfield l} {σ : Au l}, k1.1 ≤ k2.1 → IsIsometryFixingField k2 σ → IsIsometryFixingField k1 σ := fun h hσ => ⟨hσ.1, fun c hc => hσ.2 c (h hc)⟩
  have hAc := hGc.1
  have hmul : ∀ σ σ', IsIsometryFixingField k₀ σ → IsIsometryFixingField k₀ σ' → mq T (Pic.push (τ (σ * σ'))) = mq T (Pic.push (τ σ)) * mq T (Pic.push (τ σ')) := by
    intro σ σ' hσ hσ'
    rw [PadicSections.G.ArtinSchreierPicard.pic_push_of_eq_mul (τ σ) (τ σ') (τ (σ * σ')) (hAc.mul σ σ' hσ hσ'), PadicSections.G.EquivariantMatrixRingMap.comp]
  have hinv : ∀ (σ : Au l) z, σ (σ⁻¹ z) = z := fun σ z => σ.apply_symm_apply z
  have hinv' : ∀ (σ : Au l) z, σ⁻¹ (σ z) = z := fun σ z => σ.symm_apply_apply z
  have hGkmul : ∀ σ σ', IsIsometryFixingField k₀ σ → IsIsometryFixingField k₀ σ' → IsIsometryFixingField k₀ (σ * σ') := fun σ σ' hσ hσ' =>
    ⟨fun z => by rw [RingAut.mul_apply, hσ.1, hσ'.1], fun c hc => by rw [RingAut.mul_apply, hσ'.2 c hc, hσ.2 c hc]⟩
  have hGkinv : ∀ σ, IsIsometryFixingField k₀ σ → IsIsometryFixingField k₀ σ⁻¹ := fun σ hσ =>
    ⟨fun z => (hσ.1 (σ⁻¹ z)).symm.trans (by rw [hinv]), fun c hc => by
      have h := hσ.2 c hc
      calc σ⁻¹ c = σ⁻¹ (σ c) := by rw [h]
        _ = c := hinv' σ c⟩
  have hcm0 : ∀ σ, IsIsometryFixingField k₀ σ → mq T (Pic.push (τ σ)) * mq T φ = mq T φ * mq T (Pic.push (τ σ)) := fun σ hσ =>
    matrix_map_mul_comm T _ _ (hSc.1.cm σ hσ)
  have hgc : ∀ σ, IsIsometryFixingField k₀ σ → g (some σ) * g none = g none * g (some σ) := by
    intro σ hσ
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp only [Module.End.mul_apply]
    rw [(hRs _).2 σ hσ, (hRs v).1, (hRs _).1, (hRs v).2 σ hσ]
    exact LinearMap.congr_fun (hcm0 σ hσ) _
  have hgmul : ∀ σ σ', IsIsometryFixingField k₀ σ → IsIsometryFixingField k₀ σ' → g (some (σ * σ')) = g (some σ) * g (some σ') := by
    intro σ σ' hσ hσ'
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp only [Module.End.mul_apply]
    rw [(hRs v).2 _ (hGkmul σ σ' hσ hσ'), (hRs _).2 σ hσ, (hRs v).2 σ' hσ', hmul σ σ' hσ hσ']
    rfl
  have hInc : ∀ ρ σ, IsIsometryFixingField k₀ ρ → IsInertiaElement₄ k' σ → IsInertiaElement₄ k' (ρ * σ * ρ⁻¹) := by
    intro ρ σ hρ hσ
    have hρi := hGkinv ρ hρ
    refine ⟨⟨fun z => ?_, fun c hc => ?_⟩, fun c hc => ?_⟩
    · rw [RingAut.mul_apply, RingAut.mul_apply, hρ.1, hσ.1.1, hρi.1]
    · have hc' : ρ⁻¹ c ∈ k'.1 := ((hNl.2 ρ⁻¹ hρi) c).2 hc
      rw [RingAut.mul_apply, RingAut.mul_apply, hσ.1.2 _ hc', hinv]
    · have h1 : ‖ρ⁻¹ c‖ ≤ 1 := by rw [hρi.1]; exact hc
      have e : (ρ * σ * ρ⁻¹) c - c = ρ (σ (ρ⁻¹ c) - ρ⁻¹ c) := by
        rw [RingAut.mul_apply, RingAut.mul_apply, map_sub, hinv]
      rw [e, hρ.1]
      exact hσ.2 _ h1
  have hl0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hInG : ∀ σ, IsInertiaElement₄ k' σ → IsIsometryFixingField k₀ σ := fun σ hσ => hGk hNl.1 hσ.1
  obtain ⟨W1, hW1⟩ : ∃ W : Submodule ℚ_[l] (Vp T φ θ), W = Submodule.span ℚ_[l] {x | ∃ σ w, IsInertiaElement₄ k' σ ∧ x = g (some σ) w - w} := ⟨_, rfl⟩
  have hstab : ∀ f : Module.End ℚ_[l] (Vp T φ θ), (∀ σ w, IsInertiaElement₄ k' σ → ∃ σ'' w'', IsInertiaElement₄ k' σ'' ∧ f (g (some σ) w - w) = g (some σ'') w'' - w'') →
      ∀ x ∈ W1, f x ∈ W1 := by
    intro f hf x hx
    rw [hW1] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨σ, w, hσ, rfl⟩ := hx
      obtain ⟨σ'', w'', h'', e⟩ := hf σ w hσ
      rw [e]
      exact Submodule.subset_span ⟨σ'', w'', h'', rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  have hW1a : ∀ w ∈ W1, g none w ∈ W1 := hstab (g none) fun σ w hσ => ⟨σ, g none w, hσ, by
    have hc : g none (g (some σ) w) = g (some σ) (g none w) := (LinearMap.congr_fun (hgc σ (hInG σ hσ)) w).symm
    rw [map_sub, hc]⟩
  have hW1G : ∀ ρ, IsIsometryFixingField k₀ ρ → ∀ w ∈ W1, g (some ρ) w ∈ W1 := fun ρ hρ => hstab _ fun σ w hσ => ⟨ρ * σ * ρ⁻¹, g (some ρ) w, hInc ρ σ hρ hσ, by
    have e : g (some (ρ * σ * ρ⁻¹)) * g (some ρ) = g (some ρ) * g (some σ) := by
      rw [← hgmul _ _ (hGkmul _ _ (hGkmul _ _ hρ (hInG σ hσ)) (hGkinv ρ hρ)) hρ, ← hgmul _ _ hρ (hInG σ hσ), inv_mul_cancel_right]
    have hc : g (some ρ) (g (some σ) w) = g (some (ρ * σ * ρ⁻¹)) (g (some ρ) w) := (LinearMap.congr_fun e w).symm
    rw [map_sub, hc]⟩
  have hVne : Vp T φ θ ≠ ⊥ := by
    intro h0
    apply hne
    rw [eq_bot_iff]
    intro x hx
    have hx' : (⟨x, hx⟩ : Vp T' φ' (N * θ)) ∈ (⨆ i, LinearMap.range (ψ i)) := by rw [hsup]; trivial
    have hbot : (⨆ i, LinearMap.range (ψ i)) = ⊥ := by
      refine iSup_eq_bot.2 fun i => ?_
      rw [LinearMap.range_eq_bot]
      refine LinearMap.ext fun v => ?_
      have hv : v = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 h0 v v.2)
      rw [hv, map_zero, LinearMap.zero_apply]
    rw [hbot] at hx'
    exact (Submodule.mem_bot _).2 (congrArg Subtype.val ((Submodule.mem_bot _).1 hx'))
  obtain ⟨v0, hv0⟩ : ∃ v : Vp T φ θ, v ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hVne (eq_bot_iff.2 fun x hx => (Submodule.mem_bot _).2 (congrArg Subtype.val (hc ⟨x, hx⟩)))
  obtain ⟨hK1a, -, -⟩ := hK1 l f r k ρ R Ω κ F B P b a ε E _Y M τ S X hGc.2.2.2.1
  have hW1ne : W1 ≠ ⊥ := by
    intro hb
    have hfix : ∀ σ, IsInertiaElement₄ k' σ → ∀ w, g (some σ) w = w := fun σ hσ w => by
      have h1 : g (some σ) w - w ∈ W1 := by rw [hW1]; exact Submodule.subset_span ⟨σ, w, hσ, rfl⟩
      rw [hb] at h1
      exact sub_eq_zero.1 ((Submodule.mem_bot _).1 h1)
    have hfixι : ∀ σ, IsInertiaElement₄ k' σ → S.V.g σ (ι v0) = ι v0 := by
      intro σ hσ
      have h1 := hK1a σ _ _ (hGk hkk' hσ.1) (hι v0)
      have e : (Pic.push (τ σ) ∘ fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v0.1)) = fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v0.1) := by
        funext m
        rw [Function.comp_apply, PadicSections.G.EquivariantMatrixRingMap.spec, LinearMap.map_smul, ← (hRs v0).2 σ (hInG σ hσ), hfix σ hσ]
      rw [e] at h1
      exact eq_of_sequence_lift X h1 (hι v0)
    have hι0 : ι v0 = 0 := (hC2 l f r k ρ R S.K P S.D S.C S.V (ι v0)).1 ⟨k', fun σ hσ hIn => hfixι σ ⟨hσ, hIn.2⟩⟩
    apply hv0
    have hb0 : ∀ m : ℕ, T.b (((l : ℚ_[l]) ^ m)⁻¹ • v0.1) = 0 := fun m => by
      obtain ⟨hm, e⟩ := hι v0 m
      rw [hι0] at e
      have h2 : X.io ⟨_, hm⟩ = X.io 0 := by rw [← e, map_zero]; rfl
      exact congrArg Subtype.val (X.cls.1 h2)
    apply Subtype.ext
    funext i
    show v0.1 i = 0
    by_contra hne0
    have hle : ∀ m : ℕ, ‖v0.1 i‖ ≤ ‖(l : ℚ_[l])‖ ^ m := fun m => by
      have h3 := (T.ker _).1 (hb0 m) i
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow] at h3
      have hpos : 0 < ‖(l : ℚ_[l])‖ ^ m := pow_pos (norm_pos_iff.2 hl0) m
      rwa [inv_mul_le_iff₀ hpos, mul_one] at h3
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hne0) (Padic.norm_p_lt_one (p := l))
    exact absurd (hle m) (not_le.2 hm)
  have hd : ActionFamilyCondition k₀ g (minpoly ℚ_[l] θ).natDegree := hFu l f r k ρ R Ω κ F B P b a ε E _Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs ι hι
  have hθ : IsIntegral ℚ_[l] θ := by
    by_contra hθ
    have h1 := hd.1
    rw [minpoly.eq_zero hθ, Polynomial.natDegree_zero, mul_zero] at h1
    exact hVne (Submodule.finrank_eq_zero.1 h1)
  have hpa : Polynomial.aeval (g none) (minpoly ℚ_[l] θ) = 0 := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    rw [coe_aeval_restrict_apply₄ (Vp T φ θ) (mq T φ) (g none) (fun w => (hRs w).1)]
    exact LinearMap.mem_ker.1 v.2
  have hW1top : W1 = ⊤ := by
    rcases hIr ℚ_[l] (Vp T φ θ) (g none) {x | ∃ σ, IsIsometryFixingField k₀ σ ∧ x = g (some σ)} (minpoly ℚ_[l] θ) (minpoly.irreducible hθ) hpa
      (fun s ⟨σ, hσ, hs⟩ => by rw [hs]; exact hgc σ hσ) hd.1 hd.2 W1 hW1a
      (fun s ⟨σ, hσ, hs⟩ w hw => by rw [hs]; exact hW1G σ hσ w hw) with h | h
    · exact absurd h hW1ne
    · exact h
  have hinner : ∀ σ, IsInertiaElement₄ k' σ → ∀ w ∈ Submodule.span ℚ_[l] {x : Vp T φ θ | ∃ σ' u, IsIsometryFixingField k' σ' ∧ x = g (some σ') u - u},
      g (some σ) w - w ∈ Submodule.span ℚ_[l] {x : Vp T φ θ | ∃ σ σ' u, IsInertiaElement₄ k' σ ∧ IsIsometryFixingField k' σ' ∧ x = g (some σ) (g (some σ') u - u) - (g (some σ') u - u)} := by
    intro σ hσ w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨σ', u, hσ', rfl⟩ := hx
      exact Submodule.subset_span ⟨σ, σ', u, hσ, hσ', rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, add_sub_add_comm]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ c hx
  have hW2 : ∀ v : Vp T φ θ, v ∈ Submodule.span ℚ_[l] {x : Vp T φ θ | ∃ σ σ' u, IsInertiaElement₄ k' σ ∧ IsIsometryFixingField k' σ' ∧ x = g (some σ) (g (some σ') u - u) - (g (some σ') u - u)} := by
    intro v
    have hv : v ∈ W1 := by rw [hW1top]; trivial
    rw [hW1] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨σ, w, hσ, rfl⟩ := hx
      have hw : w ∈ W1 := by rw [hW1top]; trivial
      rw [hW1] at hw
      exact hinner σ hσ w (Submodule.span_mono (fun x hx => by obtain ⟨σ₁, u, hσ₁, e⟩ := hx; exact ⟨σ₁, u, hσ₁.1, e⟩) hw)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact Submodule.smul_mem _ c hx
  intro x hx
  have hx' : (⟨x, hx⟩ : Vp T' φ' (N * θ)) ∈ (⨆ i, LinearMap.range (ψ i)) := by rw [hsup]; trivial
  refine Submodule.iSup_induction (fun i => LinearMap.range (ψ i)) (motive := fun y : Vp T' φ' (N * θ) => (y : Fin T'.w → ℚ_[l]) ∈ DoubleDifferenceSpan T' τ' k')
    hx' ?_ ?_ ?_
  · rintro i _ ⟨w, rfl⟩
    have e1 : ∀ (ρ : Au l) (v : Vp T φ θ), IsIsometryFixingField k₀ ρ → (ψ i (g (some ρ) v)).1 = mq T' (Pic.push (τ' ρ)) (ψ i v).1 := fun ρ v hρ =>
      (congrArg Subtype.val (LinearMap.congr_fun ((hψ i).2 ρ hρ) v)).trans ((hRs' (ψ i v)).2 ρ hρ)
    have hw := hW2 w
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨σ, σ', u, hσ, hσ', rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨σ, σ', (ψ i u).1, hσ, hσ', ?_⟩
      have eσ : ∀ v, (ψ i (g (some σ) v)).1 = mq T' (Pic.push (τ' σ)) (ψ i v).1 := fun v => e1 σ v (hInG σ hσ)
      have eσ' : ∀ v, (ψ i (g (some σ') v)).1 = mq T' (Pic.push (τ' σ')) (ψ i v).1 := fun v => e1 σ' v (hGk hNl.1 hσ')
      simp only [map_sub, Submodule.coe_sub, eσ, eσ', LinearMap.sub_apply, Module.End.one_apply]
      abel
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, Submodule.coe_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul, Submodule.coe_smul]; exact Submodule.smul_mem _ c hx
  · simp
  · intro x y hx hy
    rw [Submodule.coe_add]
    exact add_mem hx hy
end PadicSections.G.LocalCurveModels
