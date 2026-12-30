import Gln.AnabelianGeometry.CoveringTowers.Exact.Kernel.Main
import Gln.AnabelianGeometry.CoveringTowers.Exact.Span.Coefficients
import Gln.AnabelianGeometry.CoveringTowers.Exact.Span.Torus
import Gln.AnabelianGeometry.CoveringTowers.Exact.Span.Transvections
import Gln.AnabelianGeometry.CoveringTowers.Exact.Span.Unipotent

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Characters Exact.Span
open scoped commutatorElement

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

namespace Span

variable (h : Setting ρ Φ) {M : Model Φ} (P : M.Pairing ρ)
include h

theorem coefficients_commutator {γ c : Φ.group} (hγ : ρ.hom (Φ.proj γ) = 1)
    (hc : c ∈ magnusKernel Φ (derived Φ.kernel 1)) : ⁅γ, c⁆ ∈ magnusKernel Φ (derived Φ.kernel 1) ∧
      coefficients P (johnson ⁅γ, c⁆) =
        conjugate M γ (coefficients P (johnson c)) - coefficients P (johnson c) := by
  have hc' := Subgroup.Normal.conj_mem inferInstance c hc γ
  have hm : ρ.multiplier (Φ.proj γ⁻¹) = 1 := by
    have hγ' : ρ.hom (Φ.proj γ⁻¹) = 1 := (ρ.hom.comp Φ.proj).toMonoidHom.ker.inv_mem hγ
    have i : Fin g := ⟨0, by have := h.genus; omega⟩
    have := congrFun₂ (ρ.similitude (Φ.proj γ⁻¹)) (.inr i) (.inl i)
    rw [hγ'] at this
    simpa [Matrix.J] using this.symm
  refine ⟨mul_mem hc' (inv_mem hc), ?_⟩
  rw [conjugate_coefficients P (johnson_conj hc γ), hm, map_one, one_pow, ZMod.val_one, one_smul, ← map_sub]
  refine congrArg _ (LinearMap.ext fun s => ?_)
  rw [commutatorElement_def, johnson_mul hc' (inv_mem hc), johnson_inv hc, LinearMap.sub_apply,
    sub_eq_add_neg]

theorem exists_coefficients_ne_zero (W : Subgroup Φ.group) [W.Normal]
    (hW : IsOpenIn W (derived Φ.kernel 1)) : ∃ c ∈ magnusKernel Φ W, coefficients P (johnson c) ≠ 0 := by
  refine exists_mem_magnusKernel h W hW _ (fun O => ?_) fun O c hc h0 => ?_
  · have := M.nontrivial_dualModule
    obtain ⟨s, hs⟩ := exists_ne (0 : DualModule Φ)
    obtain ⟨c, hc, hi⟩ := (kernelStep h O).1 s hs
    exact ⟨c, hc, (coefficients_ne_zero P).2 ⟨s, fun h0 => hi (by rw [h0]; exact Set.finite_range_const)⟩⟩
  · obtain ⟨γ, hO, hγ, hsq, hne⟩ :=
      exists_transvection h M (isTrilinear_coefficients P (johnson_translation hc)) h0 O
    have h₁ := coefficients_commutator h P hγ hc
    have h₂ := coefficients_commutator h P hγ h₁.1
    exact ⟨γ, hO, hγ, hsq, by rwa [(coefficients_commutator h P hγ h₂.1).2, h₂.2, h₁.2]⟩

end Span

theorem spanStep (h : Setting ρ Φ) : SpanStep Φ := by
  intro W _ hW
  obtain ⟨M⟩ : Nonempty (Model Φ) := nonempty_model Φ h.two_le
  obtain ⟨P⟩ := pairingStep h M
  obtain ⟨c, hc, h0⟩ := exists_coefficients_ne_zero h P W hW
  have hle := magnusKernel_mono (Φ := Φ) hW.le
  let N := Submodule.span (SquareRing p (Layer Φ.kernel))
    (coefficients P '' (johnson '' (magnusKernel Φ W : Set Φ.group)))
  have mem {c} (hc : c ∈ magnusKernel Φ W) : coefficients P (johnson c) ∈ N :=
    Submodule.subset_span ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  have stable (e) : N ≤ N.comap (conjugateMap M e) := Submodule.span_le.2 <| by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    change conjugate M e _ ∈ N
    rw [conjugate_coefficients P (johnson_conj (hle hc) e)]
    exact nsmul_mem (mem (Subgroup.Normal.conj_mem inferInstance c hc e)) _
  obtain ⟨r, hr, hN⟩ := exists_smul_mem h M N (Submodule.span_le.2 <| by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact isTrilinear_coefficients P (johnson_translation (hle hc))) (N.ne_bot_iff.2 ⟨_, mem hc, h0⟩) stable
  obtain ⟨φ, hφ, hN⟩ := exists_finsupp_smul_mem h.liesOver (N := N) stable hr hN
  refine ⟨⟨c, hc, (coefficients_ne_zero P).1 h0⟩, φ, hφ, fun B hB S => ?_⟩
  have key : coefficients P (φ.sum fun x a => a.val • B.compl₁₂ (translation Φ x.1) (translation Φ x.2)) ∈ N := by
    simpa only [Finsupp.sum, map_sum, map_nsmul, coefficients_translation, Finset.sum_smul, smul_assoc]
      using hN _ (isTrilinear_coefficients P hB)
  refine (exists_mem_eqOn P ?_ key S).imp fun B' => And.imp_right fun hB' s hs t ht => ?_
  · rintro _ ⟨c, hc, rfl⟩ x y
    exact Submodule.subset_span ⟨c, hc, x, y, rfl⟩
  · simp only [hB' s hs t ht, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.compl₁₂_apply, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

end MainClauses.AnabelianReciprocity.Tower.Exact
