import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.WreathProduct

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open Topology Filter
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n}

theorem induced_hom_unique_up_to_conj (hG : PresAll G) {P : Type} [Group P] [Finite P] (φ : ∀ v : Fin (G.r + 1), G.D v →* P)
    (s : Fin k → P) (hφ : ∀ v : Fin (G.r + 1), IsLocallyConstant (φ v)) (hc : G.Cmp φ s) (ψ ψ' : F →* P)
    (q q' : Fin (G.r + 1) → P) (h : IsLocallyConstant ψ) (h' : IsLocallyConstant ψ') (ho : G.Over φ s ψ q)
    (ho' : G.Over φ s ψ' q') : (∀ g : F, (q 0)⁻¹ * ψ g * q 0 = (q' 0)⁻¹ * ψ' g * q' 0) ∧
      ∀ v : Fin (G.r + 1), (q 0)⁻¹ * q v = (q' 0)⁻¹ * q' v := by
  have key : ∀ (ψ : F →* P) (q : Fin (G.r + 1) → P), IsLocallyConstant ψ → G.Over φ s ψ q →
      IsLocallyConstant ((MulAut.conj (q 0)⁻¹).toMonoidHom.comp ψ) ∧ (q 0)⁻¹ * q 0 = 1 ∧
      G.Over φ s ((MulAut.conj (q 0)⁻¹).toMonoidHom.comp ψ) fun v => (q 0)⁻¹ * q v := fun ψ q h ho =>
    ⟨h.comp (MulAut.conj (q 0)⁻¹), inv_mul_cancel _, fun v d => by simp [ho.1 v d, mul_assoc],
      fun e => by simp [ho.2 e, mul_assoc]⟩
  have e := (hG P φ s hφ hc).unique (y₁ := (_, fun v => (q 0)⁻¹ * q v)) (y₂ := (_, fun v => (q' 0)⁻¹ * q' v))
    (key ψ q h ho) (key ψ' q' h' ho')
  exact ⟨fun g => by simpa using DFunLike.congr_fun (congrArg Prod.fst e) g, fun v => congrFun (congrArg Prod.snd e) v⟩

theorem compatible_and_over_restrict (hR : ∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1)
    {P : Type} [Group P] (ψ : F →* P) (h : IsLocallyConstant ψ) :
    (∀ v : Fin (G.r + 1), IsLocallyConstant (ψ.comp (G.D v).subtype)) ∧
    G.Cmp (fun v => ψ.comp (G.D v).subtype) (fun e => ψ (G.t e)) ∧
    G.Over (fun v => ψ.comp (G.D v).subtype) (fun e => ψ (G.t e)) ψ fun _ => 1 :=
  ⟨fun v => h.comp_continuous continuous_subtype_val, fun e => by
    simpa [CuspidalGraphOfGroups.yD] using congrArg ψ (hR e), fun v d => by simp, fun e => by simp⟩

theorem invariant_function_on_tree_const [CompactSpace F] [TotallyDisconnectedSpace F] (hG : PresAll G)
    (hR : ∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1)
    {P : Type} [Group P] [Finite P] (b : Fin (G.r + 1) → F → P)
    (h1 : ∀ᶠ m in 𝓝 (1 : F), ∀ (v : Fin (G.r + 1)) (f : F), b v (m * f) = b v f)
    (h2 : ∀ (v : Fin (G.r + 1)) (f : F), ∀ d ∈ G.D v, b v (f * d) = b v f)
    (h3 : ∀ (e : Fin k) (f : F), b (G.vo e) (f * G.t e) = b (G.vt e) f) (v : Fin (G.r + 1)) (f : F) :
    b v f = b 0 1 := by
  obtain ⟨U, hU, hUo, hU1⟩ := mem_nhds_iff.1 h1
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo hU1
  have : Finite (F ⧸ M.toSubgroup) := M.toSubgroup.quotient_finite_of_isOpen M.isOpen
  let π := QuotientGroup.mk' M.toSubgroup
  have hπ : IsLocallyConstant π := isLocallyConstant_of_eventually_eq_one π (by
    filter_upwards [M.isOpen.mem_nhds (one_mem M.toSubgroup)] with g hg using (QuotientGroup.eq_one_iff g).2 hg)
  have hb : ∀ (v : Fin (G.r + 1)) (f : F), b v (π f).out = b v f := fun v f => by
    obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul M.toSubgroup f
    have e : (π f).out = f * m * f⁻¹ * f := by rw [inv_mul_cancel_right]; exact hm
    rw [e]
    exact hU (hM (M.isNormal'.conj_mem _ m.2 f)) v f
  let Ψ : F →* wreathProd₂ (F ⧸ M.toSubgroup) P := MonoidHom.mk' (fun g => ⟨fun _ => 1, π g⟩) fun g h => by ext <;> simp
  have hΨ : IsLocallyConstant Ψ := hπ.comp fun x => (⟨fun _ => 1, x⟩ : wreathProd₂ (F ⧸ M.toSubgroup) P)
  obtain ⟨s1, s2, s3⟩ := compatible_and_over_restrict hR Ψ hΨ
  have s4 : G.Over (fun v => Ψ.comp (G.D v).subtype) (fun e => Ψ (G.t e)) Ψ fun v => ⟨fun x => b v x.out, 1⟩ := by
    refine ⟨fun v d => ?_, fun e => ?_⟩
    · ext x
      · obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective M.toSubgroup x
        have e := hb v (f * d)
        rw [map_mul, h2 v f d d.2, ← hb v f] at e
        simp [Ψ, π] at e ⊢
        simp [e]
      · simp [Ψ]
    · ext x
      · obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective M.toSubgroup x
        have e := hb (G.vo e) (f * G.t e)
        rw [map_mul, h3, ← hb _ f] at e
        simp [Ψ, π] at e ⊢
        simp [e]
      · simp [Ψ]
  obtain ⟨u1, u2⟩ := induced_hom_unique_up_to_conj hG _ _ s1 s2 Ψ Ψ _ _ hΨ hΨ s3 s4
  have a1 := congrArg (fun w => w.a 1) (u1 f)
  have a2 := congrArg (fun w => w.a (π f)) (u2 v)
  have a3 := hb 0 1
  simp [Ψ] at a1 a2 a3
  rw [← hb v f, ← a3, ← inv_mul_eq_one.1 a2.symm, inv_mul_eq_one.1 a1.symm]

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
