import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.InducedHomomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.Sections

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open Topology Filter AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [TotallyDisconnectedSpace F] {k n k' n' : ℕ} {G : CuspidalGraphOfGroups F k n}
  {N : Subgroup F} [N.Normal] {S : NodalGraphShape k' n'} {A : Grd N S} {pv : Fin (S.r + 1) → Fin (G.r + 1)}
  {fv : Fin (S.r + 1) → F} {pb : GraphFlag k' n' → GraphFlag k n} {fb : GraphFlag k' n' → F}

omit [CompactSpace F] [TotallyDisconnectedSpace F] in
theorem isLocallyConstant_quotient_mk_of_isOpen₇ (hN : IsOpen (N : Set F)) : IsLocallyConstant (QuotientGroup.mk' N) := isLocallyConstant_of_eventually_eq_one _ (by
    filter_upwards [hN.mem_nhds (one_mem N)] with g hg using (QuotientGroup.eq_one_iff g).2 hg)

theorem covering_presents_open_subgroup (hG : PresAll G)
    (hR : ∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1)
    (hN : IsOpen (N : Set F)) (h : Cov G N S A pv fv pb fb)
    (hA : ∀ e : Fin k', A.t e * A.y (Sum.inl (e, false)) * (A.t e)⁻¹ * A.y (Sum.inl (e, true)) = 1) :
    PresAll A.gr := by
  intro P _ _ φ s hφ hc
  have : Finite (F ⧸ N) := N.quotient_finite_of_isOpen hN
  have hπ := isLocallyConstant_quotient_mk_of_isOpen₇ hN
  obtain ⟨X, xE, xt, xo, xT, xL⟩ := exists_sections_of_covering hR hπ h
  have hk : ∀ u : F, QuotientGroup.mk' N u = 1 ↔ u ∈ N := fun u => QuotientGroup.eq_one_iff u
  apply existsUnique_of_exists_of_unique
  · choose Φ f1 f2 using fun u : Fin (S.r + 1) => exists_extend_locallyConstant_hom (N.subtype.comp (A.D u).subtype)
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) (φ u) (hφ u)
    obtain ⟨ψ, q, p1, p2, p3, p4⟩ := exists_induced_hom_of_covering X (Φ := Φ) (s := s) hG hR hπ
      (fun u => by
        rw [xE]
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        rw [← map_mul, f1, f1, f1, map_mul])
      (fun u => by rw [xE]; exact f2 u)
      (fun e τ hτ τ' hτ' ee => by
        obtain ⟨i, rfl⟩ := xL e τ hτ
        obtain ⟨j, rfl⟩ := xL e τ' hτ'
        rw [map_mul, map_mul, mul_left_cancel_iff, map_zpow, map_zpow, zpow_eq_zpow_iff_modEq] at ee
        obtain ⟨l, hl⟩ := ee.symm.dvd
        have y1 := (h.2.2.1 (Sum.inl (e, true))).2.2
        rw [show ProfiniteSurfaceGroupLocal.cu N = ProfiniteSurfaceGroupLocal.cu (QuotientGroup.mk' N).ker by rw [QuotientGroup.ker_mk'], cu_ker_eq_conj_pow_orderOf] at y1
        let d1 : A.D (S.vt e) := A.gr.yD (Sum.inl (e, true))
        let d0 : A.D (S.vo e) := A.gr.yD (Sum.inl (e, false))
        have e1 : fb (Sum.inl (e, true)) * G.y (pb (Sum.inl (e, true))) ^ i *
            (fb (Sum.inl (e, true)) * G.y (pb (Sum.inl (e, true))) ^ j)⁻¹ =
            (N.subtype.comp (A.D (S.vt e)).subtype) (d1 ^ l) := by
          rw [map_zpow]
          change _ = (A.y (Sum.inl (e, true)) : F) ^ l
          rw [y1, conj_zpow, ← zpow_natCast, ← zpow_mul, ← hl]
          group
        have e0 : (A.t e : F)⁻¹ * (N.subtype.comp (A.D (S.vt e)).subtype) (d1 ^ l) * A.t e =
            (N.subtype.comp (A.D (S.vo e)).subtype) (d0⁻¹ ^ l) := by
          rw [map_zpow, map_zpow, map_inv]
          change _ * (N.subtype (A.y (Sum.inl (e, true)))) ^ l * _ = (N.subtype (A.y (Sum.inl (e, false))))⁻¹ ^ l
          rw [← inv_eq_of_mul_eq_one_right (hA e), map_inv, map_mul, map_mul, map_inv, inv_zpow, conj_zpow]
          simp [mul_assoc]
        rw [xt, xo, xT, e1, e0, f1, f1, map_zpow, map_zpow, map_inv]
        have c : SemiconjBy (s e) (φ _ d0)⁻¹ (φ _ d1) := by
          have c0 : s e * φ _ d0 * (s e)⁻¹ * φ _ d1 = 1 := hc e
          rw [SemiconjBy, ← inv_eq_of_mul_eq_one_right c0]
          group
        exact (c.zpow_right l).eq.symm)
    let ψ' : N →* P := MonoidHom.mk' (fun a => (q 0)⁻¹ * ψ a * q 0) fun a b => by
      rw [Subgroup.coe_mul, p2 _ _ ((hk _).2 a.2)]; group
    refine ⟨(ψ', fun u => (q 0)⁻¹ * q u), (p1.comp_continuous continuous_subtype_val).comp fun x => (q 0)⁻¹ * x * q 0,
      inv_mul_cancel _, fun u d => ?_, fun e => ?_⟩
    · have := p3 u _ (by rw [xE]; exact ⟨d, rfl⟩)
      rw [f1] at this
      change (q 0)⁻¹ * ψ ((N.subtype.comp (A.D u).subtype) d) * q 0 = _
      rw [this]
      dsimp only
      group
    · have := p4 e
      rw [xT, xt, xo] at this
      change (q 0)⁻¹ * ψ (A.t e) * q 0 = (q 0)⁻¹ * q (S.vt e) * s e * ((q 0)⁻¹ * q (S.vo e))⁻¹
      rw [this]
      group
  · rintro ⟨ψ, q⟩ ⟨ψ', q'⟩ ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    dsimp only at a1 a2 a3 a4 b1 b2 b3 b4
    have key : ∀ ψ : N →* P, IsLocallyConstant ψ → ∃ Ψ : F → P, (∀ d : N, Ψ d = ψ d) ∧
        (∀ a b : F, QuotientGroup.mk' N a = 1 → QuotientGroup.mk' N b = 1 → Ψ (a * b) = Ψ a * Ψ b) ∧
        ∀ᶠ a in 𝓝 (1 : F), QuotientGroup.mk' N a = 1 → Ψ a = 1 := fun ψ hψ => by
      obtain ⟨Ψ, g1, g2⟩ := exists_extend_locallyConstant_hom N.subtype IsEmbedding.subtypeVal ψ hψ
      refine ⟨Ψ, g1, fun a b ha hb => ?_, g2.mono fun a ha h1 => ha ⟨⟨a, (hk a).1 h1⟩, rfl⟩⟩
      exact (g1 (⟨a, (hk a).1 ha⟩ * ⟨b, (hk b).1 hb⟩)).trans ((map_mul _ _ _).trans
        (congrArg₂ _ (g1 ⟨a, (hk a).1 ha⟩).symm (g1 ⟨b, (hk b).1 hb⟩).symm))
    obtain ⟨Ψ, g1, g2, g3⟩ := key ψ a1
    obtain ⟨Ψ', g1', g2', g3'⟩ := key ψ' b1
    obtain ⟨u1, u2⟩ := induced_maps_covering_unique X hG hR hπ Ψ Ψ' (fun u => q' u * (q u)⁻¹) 0 g2 g2' g3 g3'
      (fun u => by
        rw [xE]
        rintro _ ⟨d, rfl⟩
        change Ψ' (d : N) = _ * Ψ (d : N) * _
        rw [g1, g1', a3, b3]
        group)
      (fun e => by
        rw [xT, xt, xo, g1, g1']
        refine (b4 e).trans ?_
        rw [show ψ (A.t e) = _ from a4 e]
        change q' (S.vt e) * s e * (q' (S.vo e))⁻¹ = _ * (q (S.vt e) * s e * (q (S.vo e))⁻¹) * _
        group)
      (by simp [a2, b2])
    refine Prod.ext (MonoidHom.ext fun d => ?_) (funext fun u => (mul_inv_eq_one.1 (u2 u)).symm)
    exact (g1 d).symm.trans ((u1 d ((hk _).2 d.2)).symm.trans (g1' d))

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
