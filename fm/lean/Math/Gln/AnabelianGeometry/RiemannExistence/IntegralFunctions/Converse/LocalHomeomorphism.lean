import Gln.AnabelianGeometry.RiemannExistence.Statement
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Converse.SimpleRoots

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open Polynomial

def PointRingHom {A : Type} [CommRing A] [Algebra ℂ A] (φ : Pts A) : A →+* ℂ := (Pts.hom φ).toRingHom

theorem pointRingHom_apply {A : Type} [CommRing A] [Algebra ℂ A] (φ : Pts A) (a : A) :
    PointRingHom φ a = φ.hom a := rfl

theorem pointRingHom_cont {A : Type} [CommRing A] [Algebra ℂ A] (a : A) :
    Continuous fun φ : Pts A => PointRingHom φ a :=
  Pts.continuous_eval a

theorem isInducing_pts_hom {B : Type} [CommRing B] [Algebra ℂ B] :
    Topology.IsInducing (fun ψ : Pts B => fun b : B => ψ.hom b) := ⟨rfl⟩

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra A B] [Algebra ℂ B]
  [IsScalarTower ℂ A B]

theorem pts_res_hom_apply (ψ : Pts B) (a : A) :
    (Pts.res ψ : Pts A).hom a = ψ.hom (algebraMap A B a) := rfl

theorem exists_local_inverse_pts_res [Algebra.Etale A B] (ψ0 : Pts B) :
    ∃ W : Set (Pts B), IsOpen W ∧ ψ0 ∈ W ∧ ∃ U : Set (Pts A), IsOpen U ∧ ∃ σ : Pts A → Pts B,
      ContinuousOn σ U ∧ (∀ ψ ∈ W, Pts.res ψ ∈ U ∧ σ (Pts.res ψ) = ψ) ∧
      (∀ φ ∈ U, σ φ ∈ W ∧ Pts.res (σ φ) = φ) := by
  classical
  have hQ : (RingHom.ker ψ0.hom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨s, hsQ, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) (RingHom.ker ψ0.hom)
  have hs0 : ψ0.hom s ≠ 0 := fun h => hsQ ((RingHom.mem_ker).2 h)
  obtain ⟨P⟩ := hstd.nonempty_standardEtalePresentation
  let e : P.Ring ≃ₐ[A] Localization.Away s := AlgEquiv.ofBijective _ P.lift_bijective
  have heX : e P.X = P.x := P.lift_X P.x P.hasMap
  have heX' : e.symm P.x = P.X := by rw [← heX, AlgEquiv.symm_apply_apply]
  obtain ⟨⟨x0, y⟩, hx0⟩ := IsLocalization.surj (Submonoid.powers s) P.x
  obtain ⟨k, hk⟩ := y.2
  let I : Ideal (Polynomial (Polynomial A)) := Ideal.span {C P.f, X * C P.g - 1}
  let mk : Polynomial (Polynomial A) →+* P.Ring := Ideal.Quotient.mk I
  have hmkf : mk (C P.f) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have hmkg : mk X * mk (C P.g) = 1 := by
    have : mk (X * C P.g - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    rw [map_sub, map_one, map_mul, sub_eq_zero] at this
    exact this
  have hmkA : ∀ a : A, mk (C (C a)) = algebraMap A P.Ring a := fun a => rfl
  have hmkX : mk (C X) = P.X := rfl
  let τ : Pts B → ℂ := fun ψ => ψ.hom x0 / ψ.hom s ^ k
  have hlift : ∀ ψ : Pts B, ψ.hom s ≠ 0 → ∃ l : Localization.Away s →+* ℂ,
      ∀ b, l (algebraMap B _ b) = ψ.hom b := by
    intro ψ h
    have hg : ∀ y : Submonoid.powers s, IsUnit ((ψ.hom : B →+* ℂ) y) := by
      rintro ⟨_, n, rfl⟩
      exact isUnit_iff_ne_zero.2 (by simp [map_pow, h])
    exact ⟨IsLocalization.lift hg, fun b => IsLocalization.lift_eq hg b⟩
  have E1 : ∀ (l : Localization.Away s →+* ℂ) (φ : A →+* ℂ) (t : ℂ),
      (∀ a, l (algebraMap A _ a) = φ a) → l P.x = t →
      (∀ p : Polynomial A, l (e (mk (C p))) = p.eval₂ φ t) ∧
      l.comp ((e : P.Ring →+* Localization.Away s).comp mk) =
        eval₂RingHom (eval₂RingHom φ t) (P.g.eval₂ φ t)⁻¹ := by
    intro l φ t hA hX
    have inner : l.comp ((e : P.Ring →+* Localization.Away s).comp (mk.comp C)) = eval₂RingHom φ t := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, RingHom.coe_coe]
        rw [hmkA, AlgEquiv.commutes]
        exact hA a
      · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, RingHom.coe_coe]
        rw [hmkX, heX]
        exact hX
    have hinner : ∀ p : Polynomial A, l (e (mk (C p))) = p.eval₂ φ t := fun p => by
      have := congrArg (fun F => F p) inner
      simpa using this
    refine ⟨hinner, ?_⟩
    apply Polynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, RingHom.coe_coe]
      exact hinner p
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, RingHom.coe_coe]
      have h1 : l (e (mk X)) * (P.g.eval₂ φ t) = 1 := by
        rw [← hinner, ← map_mul, ← map_mul, hmkg, map_one, map_one]
      exact eq_inv_of_mul_eq_one_left h1
  have hτ : ∀ (ψ : Pts B) (l : Localization.Away s →+* ℂ), (∀ b, l (algebraMap B _ b) = ψ.hom b) →
      ψ.hom s ≠ 0 → l P.x = τ ψ := by
    intro ψ l hl hs
    have h := congrArg l hx0
    rw [map_mul, hl, hl, ← hk, map_pow] at h
    exact eq_div_of_mul_eq (pow_ne_zero _ hs) h
  have hlA : ∀ (ψ : Pts B) (l : Localization.Away s →+* ℂ), (∀ b, l (algebraMap B _ b) = ψ.hom b) →
      ∀ a, l (algebraMap A _ a) = PointRingHom (Pts.res ψ) a := by
    intro ψ l hl a
    rw [IsScalarTower.algebraMap_apply A B (Localization.Away s), hl]
    rfl
  choose rb hrb using fun b : B =>
    Ideal.Quotient.mk_surjective (I := I) (e.symm (algebraMap B (Localization.Away s) b))
  let Ev : B → Pts A → ℂ → ℂ := fun b φ t =>
    (rb b).eval₂ (eval₂RingHom (PointRingHom φ) t) (P.g.eval₂ (PointRingHom φ) t)⁻¹
  have E2 : ∀ ψ : Pts B, ψ.hom s ≠ 0 →
      (P.f.eval₂ (PointRingHom (Pts.res ψ)) (τ ψ) = 0 ∧ P.g.eval₂ (PointRingHom (Pts.res ψ)) (τ ψ) ≠ 0) ∧
      ∀ b, ψ.hom b = Ev b (Pts.res ψ) (τ ψ) := by
    intro ψ hs
    obtain ⟨l, hl⟩ := hlift ψ hs
    obtain ⟨hin, hout⟩ := E1 l (PointRingHom (Pts.res ψ)) (τ ψ) (hlA ψ l hl) (hτ ψ l hl hs)
    refine ⟨⟨?_, ?_⟩, fun b => ?_⟩
    · rw [← hin, hmkf, map_zero, map_zero]
    · intro h0
      have h1 : l (e (mk X)) * l (e (mk (C P.g))) = 1 := by
        rw [← map_mul, ← map_mul, hmkg, map_one, map_one]
      rw [hin, h0, mul_zero] at h1
      exact zero_ne_one h1
    · have := congrArg (fun F => F (rb b)) hout
      simp only [RingHom.comp_apply, coe_eval₂RingHom, RingHom.coe_coe] at this
      show ψ.hom b = (rb b).eval₂ _ _
      rw [← this]
      change ψ.hom b = l (e (Ideal.Quotient.mk I (rb b)))
      rw [hrb b, AlgEquiv.apply_symm_apply, hl b]
  have E4 : ∀ (φ : Pts A) (t : ℂ), P.f.eval₂ (PointRingHom φ) t = 0 → P.g.eval₂ (PointRingHom φ) t ≠ 0 →
      ∃ ψ : Pts B, ψ.hom s ≠ 0 ∧ Pts.res ψ = φ ∧ τ ψ = t := by
    intro φ t hf hg
    letI : Algebra A ℂ := (PointRingHom φ).toAlgebra
    have hm : P.HasMap t :=
      ⟨by rw [aeval_def]; exact hf, by rw [aeval_def]; exact isUnit_iff_ne_zero.2 hg⟩
    let χ := P.lift t hm
    let lam : Localization.Away s →+* ℂ :=
      (χ : P.Ring →+* ℂ).comp (e.symm : Localization.Away s →+* P.Ring)
    have hlamA : ∀ a, lam (algebraMap A _ a) = φ.hom a := by
      intro a
      show χ (e.symm (algebraMap A _ a)) = φ.hom a
      rw [AlgEquiv.commutes, AlgHom.commutes]
      rfl
    let ρ : B →+* ℂ := lam.comp (algebraMap B (Localization.Away s))
    have hρA : ∀ a, ρ (algebraMap A B a) = φ.hom a := by
      intro a
      show lam (algebraMap B _ (algebraMap A B a)) = φ.hom a
      rw [← IsScalarTower.algebraMap_apply]
      exact hlamA a
    have hcomm : ∀ c : ℂ, ρ (algebraMap ℂ B c) = algebraMap ℂ ℂ c := fun c => by
      rw [IsScalarTower.algebraMap_apply ℂ A B, hρA]
      exact φ.hom.commutes c
    let ψ : Pts B := ({ ρ with commutes' := hcomm } : B →ₐ[ℂ] ℂ)
    have hψ : ∀ b, ψ.hom b = lam (algebraMap B _ b) := fun b => rfl
    have hs : ψ.hom s ≠ 0 := by
      rw [hψ]
      exact ((IsLocalization.Away.algebraMap_isUnit s).map lam).ne_zero
    refine ⟨ψ, hs, AlgHom.ext fun a => hρA a, ?_⟩
    have := hτ ψ lam (fun b => (hψ b).symm) hs
    rw [← this]
    show χ (e.symm P.x) = t
    rw [heX']
    exact P.lift_X t hm
  have E5 : ∀ ψ ψ' : Pts B, ψ.hom s ≠ 0 → ψ'.hom s ≠ 0 → (Pts.res ψ : Pts A) = Pts.res ψ' → τ ψ = τ ψ' →
      ψ = ψ' := by
    intro ψ ψ' h h' hr ht
    apply AlgHom.ext
    intro b
    show ψ.hom b = ψ'.hom b
    rw [(E2 ψ h).2 b, (E2 ψ' h').2 b, hr, ht]
  obtain ⟨⟨hf0, hg0⟩, -⟩ := E2 ψ0 hs0
  have hd0 : (derivative (P.f.map (PointRingHom (Pts.res ψ0)))).eval (τ ψ0) ≠ 0 := by
    rw [derivative_map, eval_map]
    obtain ⟨p1, p2, m, hc⟩ := P.cond
    have := congrArg (fun q => q.eval₂ (PointRingHom (Pts.res ψ0)) (τ ψ0)) hc
    simp only [eval₂_add, eval₂_mul, eval₂_pow, hf0, zero_mul, add_zero] at this
    intro h
    rw [h, zero_mul] at this
    exact pow_ne_zero _ hg0 this.symm
  have hV : {q : Pts A × ℂ | P.g.eval₂ (PointRingHom q.1) q.2 ≠ 0} ∈ nhds (Pts.res ψ0, τ ψ0) :=
    (isOpen_ne_fun (cont_eval₂ PointRingHom pointRingHom_cont P.g) continuous_const).mem_nhds hg0
  obtain ⟨U, hUo, hφ0U, ε, hε, r, hrc, hrV, hrr, hru⟩ :=
    exists_continuous_local_simple_root P.f.natDegree (fun φ : Pts A => P.f.map (PointRingHom φ))
      (fun φ => P.monic_f.map _) (fun φ => P.monic_f.natDegree_map _)
      (fun i => by simp only [coeff_map]; exact pointRingHom_cont _)
      (Pts.res ψ0) (τ ψ0) (by rw [eval_map]; exact hf0) hd0 _ hV
  have hE4' : ∀ (φ : Pts A) (t : ℂ), ∃ ψ : Pts B, P.f.eval₂ (PointRingHom φ) t = 0 →
      P.g.eval₂ (PointRingHom φ) t ≠ 0 → ψ.hom s ≠ 0 ∧ Pts.res ψ = φ ∧ τ ψ = t := by
    intro φ t
    by_cases h : P.f.eval₂ (PointRingHom φ) t = 0 ∧ P.g.eval₂ (PointRingHom φ) t ≠ 0
    · obtain ⟨ψ, hψ⟩ := E4 φ t h.1 h.2
      exact ⟨ψ, fun _ _ => hψ⟩
    · exact ⟨ψ0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Λ hΛ using hE4'
  have hσ : ∀ φ ∈ U, (Λ φ (r φ)).hom s ≠ 0 ∧ Pts.res (Λ φ (r φ)) = φ ∧ τ (Λ φ (r φ)) = r φ := by
    intro φ hφ
    have h1 := (hrr φ hφ).1
    rw [eval_map] at h1
    exact hΛ φ (r φ) h1 (hrV φ hφ (r φ) (hrr φ hφ).2)
  have hτc : ContinuousOn τ {ψ : Pts B | ψ.hom s ≠ 0} :=
    (Pts.continuous_eval x0).continuousOn.div ((Pts.continuous_eval s).pow k).continuousOn
      (fun ψ h => pow_ne_zero _ h)
  have hOo : IsOpen {ψ : Pts B | ψ.hom s ≠ 0} := isOpen_ne_fun (Pts.continuous_eval s) continuous_const
  refine ⟨({ψ : Pts B | ψ.hom s ≠ 0} ∩ τ ⁻¹' Metric.ball (τ ψ0) ε) ∩ Pts.res ⁻¹' U,
    (hτc.isOpen_inter_preimage hOo Metric.isOpen_ball).inter (hUo.preimage Pts.continuous_res),
    ⟨⟨hs0, Metric.mem_ball_self hε⟩, hφ0U⟩, U, hUo, fun φ => Λ φ (r φ), ?_, ?_, ?_⟩
  · rw [isInducing_pts_hom.continuousOn_iff, continuousOn_pi]
    intro b
    have h1 : ContinuousOn (fun φ : Pts A => ((φ, r φ), (P.g.eval₂ (PointRingHom φ) (r φ))⁻¹)) U := by
      refine (continuousOn_id.prodMk hrc).prodMk ?_
      refine ContinuousOn.inv₀ ?_ (fun φ hφ => hrV φ hφ (r φ) (hrr φ hφ).2)
      exact (cont_eval₂ PointRingHom pointRingHom_cont P.g).comp_continuousOn (continuousOn_id.prodMk hrc)
    have hEv : ContinuousOn (fun φ : Pts A => Ev b φ (r φ)) U :=
      (cont_eval₂₂ PointRingHom pointRingHom_cont (rb b)).comp_continuousOn h1
    refine hEv.congr fun φ hφ => ?_
    show (Λ φ (r φ)).hom b = Ev b φ (r φ)
    obtain ⟨h1, h2, h3⟩ := hσ φ hφ
    rw [(E2 _ h1).2 b, h2, h3]
  · intro ψ hψ
    obtain ⟨⟨hs, hb⟩, hU⟩ := hψ
    refine ⟨hU, ?_⟩
    obtain ⟨h1, h2, h3⟩ := hσ _ hU
    refine E5 _ _ h1 hs h2 ?_
    rw [h3]
    symm
    refine hru _ hU _ hb ?_
    rw [eval_map]
    exact ((E2 ψ hs).1).1
  · intro φ hφ
    obtain ⟨h1, h2, h3⟩ := hσ φ hφ
    refine ⟨⟨⟨h1, ?_⟩, ?_⟩, h2⟩
    · show τ (Λ φ (r φ)) ∈ Metric.ball (τ ψ0) ε
      rw [h3]
      exact (hrr φ hφ).2
    · show Pts.res (Λ φ (r φ)) ∈ U
      rw [h2]
      exact hφ

end NonPolarizableAndCovers

end
