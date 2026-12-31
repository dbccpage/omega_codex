import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Kernel
noncomputable section
namespace ArtinSoluble
variable {p : ℕ} {G K : Type} [CommGroup G] [TopologicalSpace G] [CommGroup K] [TopologicalSpace K] [IsFiniteZpModule p G] [IsFiniteZpModule p K]
include p

theorem IsFiniteZpModule.exists_continuous_section (q : G →ₜ* K) (hq : Function.Surjective q) : ∃ s : C(K, G), ∀ k, q (s k) = k := by
  have : Fact p.Prime := ⟨IsFiniteZpModule.prime G⟩
  obtain ⟨n, e, -⟩ := IsFiniteZpModule.exists_equiv (p := p) K
  choose l hl using hq
  obtain ⟨f, hf⟩ := IsFiniteZpModule.exists_lift (p := p) fun i : Fin n => l (e.symm (1, .ofAdd (Pi.single i 1)))
  have h : q.comp f = (e.symm : _ →ₜ* K).comp (.inr (CommGroup.torsion K) _) :=
    IsFiniteZpModule.pi_ext fun i => (congrArg q (hf i)).trans (hl _)
  refine ⟨⟨fun k => l (e.symm ((e k).1, 1)) * f (e k).2,
    ((continuous_of_discreteTopology (f := fun t : CommGroup.torsion K => l (e.symm (t, 1)))).comp (map_continuous e).fst).mul
      ((map_continuous f).comp (map_continuous e).snd)⟩, fun k => ?_⟩
  have h' : q (f (e k).2) = e.symm (1, (e k).2) := DFunLike.congr_fun h _
  rw [ContinuousMap.coe_mk, map_mul, hl, h', ← map_mul]
  simp

namespace Iwasawa
open Integral
open scoped Remainder

theorem exists_slice_basis (φ : K →ₜ* G) (hφ : Function.Injective φ) :
    ∃ (ι : Type) (r : C(G, K)) (w : ι → LocallyConstant G ℤ), (∀ k g, r (φ k * g) = k * r g) ∧ (∀ i k g, w i (φ k * g) = w i g) ∧
      ∃ e : (ι →₀ LocallyConstant K ℤ) ≃+ LocallyConstant G ℤ, ∀ i ψ, e (.single i ψ) = w i * ψ.comap r := by
  let N := φ.toMonoidHom.range
  have : IsClosed (N : Set G) := (isCompact_range φ.continuous).isClosed
  obtain ⟨s, hs⟩ := IsFiniteZpModule.exists_continuous_section (⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩ : G →ₜ* G ⧸ N)
    (QuotientGroup.mk'_surjective N)
  replace hs q : (s q : G ⧸ N) = q := hs q
  have h1 k : (φ k : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨k, rfl⟩
  have bij : Function.Bijective fun x : K × (G ⧸ N) => φ x.1 * s x.2 := by
    refine ⟨?_, fun g => ?_⟩
    · rintro ⟨k, q⟩ ⟨k', q'⟩ e
      obtain rfl : q = q' := by simpa only [QuotientGroup.mk_mul, h1, hs, one_mul] using congrArg (fun g : G => (g : G ⧸ N)) e
      rw [hφ (mul_right_cancel e : φ k = φ k')]
    · obtain ⟨k, hk⟩ := QuotientGroup.eq.1 (hs g)
      exact ⟨(k, g), by simp [show φ k = _ from hk]⟩
  obtain ⟨h, hh⟩ : ∃ h : K × (G ⧸ N) ≃ₜ G, ∀ k q, h (k, q) = φ k * s q :=
    ⟨Continuous.homeoOfEquivCompactToT2 (f := .ofBijective _ bij) (show Continuous fun x : K × (G ⧸ N) => φ x.1 * s x.2 by fun_prop),
      fun _ _ => rfl⟩
  have eqv k g : h.symm (φ k * g) = (k * (h.symm g).1, (h.symm g).2) := h.injective (by rw [h.apply_symm_apply, hh, map_mul, mul_assoc, ← hh]; simp)
  obtain ⟨ι, b⟩ := Module.Free.exists_basis ℤ (LocallyConstant (G ⧸ N) ℤ)
  let r : C(G, K) := ⟨fun g => (h.symm g).1, by fun_prop⟩
  let w i : LocallyConstant G ℤ := (b i).comap ⟨fun g => (h.symm g).2, by fun_prop⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : (ι →₀ LocallyConstant K ℤ) →+ LocallyConstant G ℤ, ∀ i ψ, Θ (.single i ψ) = w i * ψ.comap r :=
    ⟨Finsupp.liftAddHom fun i => (AddMonoidHom.mulLeft (w i)).comp (LocallyConstant.comapAddMonoidHom r),
      fun _ _ => Finsupp.liftAddHom_apply_single _ _ _⟩
  have val c k q : Θ c (h (k, q)) = b.repr.symm (Finsupp.mapRange.addMonoidHom (LocallyConstant.evalAddMonoidHom k) c) q := by
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero, LocallyConstant.zero_apply]
    | add c d hc hd => simp only [map_add, LocallyConstant.add_apply, hc, hd]
    | single i ψ =>
      rw [hΘ, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, b.repr_symm_single, LocallyConstant.smul_apply]
      simp [w, r, mul_comm]
  refine ⟨ι, r, w, by simp [r, eqv], by simp [w, eqv], .ofBijective Θ ⟨fun c d e => ?_, fun F => ?_⟩, hΘ⟩
  · ext i k
    exact DFunLike.congr_fun (b.repr.symm.injective (LocallyConstant.ext fun q => (val c k q).symm.trans (e ▸ val d k q))) i
  · obtain ⟨V, hV⟩ := exists_inv F
    let f : LocallyConstant K (LocallyConstant (G ⧸ N) ℤ) := ⟨fun k => F.comap ⟨fun q => h (k, q), by fun_prop⟩, by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun k => ?_
      have : IsLocallyConstant fun k => (φ k : G ⧸ V.toSubgroup) :=
        (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp φ.continuous)
      filter_upwards [this.eventually_eq k] with k' hk
      exact LocallyConstant.ext fun q => hV _ _ (by simp [hh, hk])⟩
    refine ⟨.ofSupportFinite (fun i => f.map (b.repr · i))
      ((f.range_finite.biUnion fun u _ => (b.repr u).support.finite_toSet).subset fun i hi => ?_), LocallyConstant.ext fun g => ?_⟩
    · obtain ⟨k, hk⟩ := DFunLike.ne_iff.1 hi
      exact Set.mem_biUnion ⟨k, rfl⟩ (Finsupp.mem_support_iff.2 hk)
    · obtain ⟨⟨k, q⟩, rfl⟩ := h.surjective g
      rw [val]
      refine DFunLike.congr_fun (g := f k) (b.repr.symm_apply_eq.2 ?_) q
      exact Finsupp.ext fun _ => rfl

theorem exists_slices (φ : K →ₜ* G) (hφ : Function.Injective φ) :
    ∃ (ι : Type) (r : C(G, K)) (w : ι → LocallyConstant G ℤ), (∀ k g, r (φ k * g) = k * r g) ∧ (∀ i k g, w i (φ k * g) = w i g) ∧
      ∀ (A : Type) [CommRing A], ∃ e : Iwasawa A G ≃+ (ι → Iwasawa A K), (∀ a x i, e (push A φ a * x) i = a * e x i) ∧
        ∀ x i (ψ : LocallyConstant K ℤ), integral (e x i) ψ = integral x (w i * ψ.comap r) := by
  obtain ⟨ι, r, w, hr, hw, Θ, hΘ⟩ := exists_slice_basis φ hφ
  refine ⟨ι, r, w, hr, hw, fun A _ => ?_⟩
  have I (H : Type) [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] :
      ∃ I : Iwasawa A H ≃+ (LocallyConstant H ℤ →+ A), ∀ x, integral x = I x :=
    ⟨.ofBijective (AddMonoidHom.mk' integral fun x y => AddMonoidHom.ext fun ψ => (Kernel.int A ψ).map_add x y) integral_bijective,
      fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Iwasawa A G ≃+ (ι → Iwasawa A K), ∀ x i ψ, integral (e x i) ψ = integral x (w i * ψ.comap r) := by
    obtain ⟨IG, hG⟩ := I G
    obtain ⟨IK, hK⟩ := I K
    refine ⟨IG.trans (Θ.symm.addMonoidHomCongrLeft.trans (Finsupp.liftAddHom.symm.trans (.piCongrRight fun _ => IK.symm))),
      fun x i ψ => ?_⟩
    rw [hG, hK, ← hΘ]
    exact DFunLike.congr_fun (IK.apply_symm_apply _) ψ
  refine ⟨e, fun a x i => integral_bijective.1 (AddMonoidHom.ext fun ψ => ?_), he⟩
  obtain ⟨V, hV⟩ := exists_inv (w i * ψ.comap r)
  obtain ⟨U, hU, hUV⟩ : ∃ U, Integral.Inv U ψ ∧ ∀ k ∈ U, φ k ∈ V := by
    obtain ⟨U, hU⟩ := exists_inv ψ
    obtain ⟨U', hU'⟩ := exists_level φ V
    exact ⟨U ⊓ U', hU.mono inf_le_left, fun k hk => hU' k hk.2⟩
  rw [he, integral_mul hV, integral_mul hU, proj_push φ U V hUV]
  induction proj U a using Level.induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | single k a =>
    rw [levelMap_single, lev_single', lev_single', he]
    congr 2
    ext g
    refine (hV _ (φ k * g) (by simp)).trans ?_
    change w i _ * ψ (r _) = w i g * ψ (_ * r g)
    rw [hw, hr, hU (Quotient.out _ * _) (k * r g) (by simp)]

end Iwasawa
end ArtinSoluble
