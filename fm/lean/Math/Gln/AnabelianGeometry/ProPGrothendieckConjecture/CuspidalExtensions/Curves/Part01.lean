import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem curves_DT_of_CU : HyperbolicSurfaceCuspLemma → FunctionFieldExtensionLemma2 := by
  intro hCU p _ g n B F E _ _ _ _ _ _ _ _ _ χ M B' P E' _ _ _ _ _ _ _ _ _ r A H hn hr rs hZ hD
  subst rs
  have rs := r.rangeRestrict_surjective
  let s : E' →* E := r.comp A.N.π.toMonoidHom
  have sc : Continuous s := hr.comp A.N.π.continuous
  let Z : Subgroup E' := (A.f.toMonoidHom.ker ⊓ s.ker) ⊓ (KernelConj A.N).ker
  have Zc : IsClosed (Z : Set E') := by
    refine ((isClosed_eq A.f.continuous continuous_const).inter (isClosed_eq sc continuous_const)).inter ?_
    have : ((KernelConj A.N).ker : Set E') = ⋂ q, {e | KernelConj A.N e q = q} := by
      ext e; simp [MulEquiv.ext_iff]
    change IsClosed ((KernelConj A.N).ker : Set E')
    rw [this]
    exact isClosed_iInter fun q => isClosed_eq (continuous_kernelConj_apply A.N continuous_id continuous_const) continuous_const
  obtain ⟨D, _, _, _, k, ks, kk⟩ := exists_profinite_quotient_ker_eq Z inferInstance Zc
  obtain ⟨π, p1, p2⟩ := hs_via (.id D) k.toMonoidHom s continuous_id k.continuous_toFun sc ks (kk.le.trans fun _ h => h.1.2)
  obtain ⟨f, f1, f2⟩ := hs_via (.id D) k.toMonoidHom A.f.toMonoidHom continuous_id k.continuous_toFun A.f.continuous ks (kk.le.trans fun _ h => h.1.1)
  replace p2 : ∀ e, π (k e) = r (A.N.π e) := fun e => p2 _ e rfl
  replace f2 : ∀ e, f (k e) = A.f e := fun e => f2 _ e rfl
  have ji : Function.Injective (k.comp A.N.j) := (injective_iff_map_eq_one (k.comp A.N.j)).2 fun q o => by
    have h : KernelConj A.N (A.N.j q) = 1 := (kk.le o).2
    rw [kernelConj_j_eq_conj] at h
    refine (hCU p g (n + 1) P A.N.S (by omega)).1.le (Subgroup.mem_center_iff.2 fun y => ?_)
    exact (mul_inv_eq_iff_eq_mul.1 (MulEquiv.congr_fun h y)).symm
  have pm : ∀ d, π d ∈ r.range := ks.forall.2 fun e => ⟨_, (p2 e).symm⟩
  obtain ⟨C, i, ⟨d1, d2, d3, S, b, ε, ϖ, d4, d5, d6, d7⟩, d8⟩ := hD
  refine ⟨D, _, _, ‹_›, ⟨⟨A.N.S, k.comp A.N.j, ⟨π.codRestrict _ pm, p1.subtype_mk _⟩, ji, rs.forall.2 (A.N.surj.forall.2 fun e => ⟨k e, Subtype.ext (p2 e)⟩), ks.forall.2 fun e => ⟨fun h => ?_, ?_⟩,
    ks.forall.2 fun e σ h => ?_⟩, ⟨f, f1⟩, A.φ, fun q => (f2 _).trans (A.fj q), ks.forall.2 fun e => ?_, A.onto, A.ker, A.old, A.orientationCompat, rs.forall.2 fun x => ?_⟩,
    C, k.toMonoidHom.comp i, ⟨k.continuous.comp d1, d2, fun γ => ?_, S, b, ε, ϖ, d4, d5, d6, fun γ => congrArg k (d7 γ)⟩, ?_⟩
  · obtain ⟨h1, e', h2, h3, h4⟩ := hZ _ ((p2 e).symm.trans (congrArg Subtype.val h))
    obtain ⟨q, hq⟩ := (A.N.ex (e * e'⁻¹)).1 (by simp [h2])
    have : k e' = 1 := kk.ge ⟨⟨h3, (congrArg r h2).trans h1⟩, MulEquiv.ext fun q => A.N.inj (by rw [j_kernelConj, (h4 q).eq]; simp)⟩
    exact ⟨q, (congrArg k hq).trans (by simp [this])⟩
  · rintro ⟨q, h⟩
    rw [← h]
    exact Subtype.ext ((p2 _).trans ((congrArg r (Mx_proj_comp_j A.N q)).trans (map_one r)))
  · have := A.N.mark e σ fun q => by
      rw [← j_kernelConj]
      refine congrArg _ (ji ((h q).trans ?_))
      change _ = k (A.N.j _)
      rw [j_kernelConj, map_mul, map_mul, map_inv]; rfl
    change A.N.S.HasCuspExponent σ (χ (M.π (π _)))
    rwa [p2]
  · change M.π (f _) = M.π (π _)
    rw [f2, p2, A.base]
  · obtain ⟨e, h1, h2, h3⟩ := A.pt x
    refine ⟨k e, Subtype.ext ((p2 e).trans (congrArg r h1)), (f2 e).trans h2, ?_⟩
    have := congrArg k h3
    rw [map_mul, map_mul, map_inv] at this
    exact this
  · rw [← d3]
    change χ (M.π (π (k _))) = _
    rw [p2]; rfl
  · refine (Subgroup.eq_top_iff' _).2 (ks.forall.2 fun e => ?_)
    obtain ⟨γ, rfl⟩ : e ∈ i.range := by rw [d8]; trivial
    exact ⟨γ, rfl⟩
end ProPGrothendieck.CuspidalExtension
