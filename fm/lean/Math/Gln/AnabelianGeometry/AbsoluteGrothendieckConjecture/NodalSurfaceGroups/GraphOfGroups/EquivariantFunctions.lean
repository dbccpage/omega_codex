import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.IntermediateStatements

namespace AbsoluteGrothendieck.NodalSurfaceGroup.NodalGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem exists_equivariant_lift₂ [CompactSpace F] [TotallyDisconnectedSpace F] {P Q : Type} [Group P] [Group Q]
    (π : P →* Q) (hπ : Function.Surjective π) (D : Subgroup F) (φ : D →* P) (hφ : IsLocallyConstant φ)
    (ψ : F →* Q) (hψ : IsLocallyConstant ψ) (q : Q) (h : ∀ d : D, ψ d = q * π (φ d) * q⁻¹) :
    ∃ B : F → P, IsLocallyConstant B ∧ (∀ (f : F) (d : D), B (f * d) = B f * φ d) ∧
      ∀ f : F, π (B f) = ψ f * q := by
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 (hφ.isOpen_fiber 1)
  have hU1 : ∀ d : D, (d : F) ∈ U ↔ φ d = 1 := fun d => Set.ext_iff.1 hUe d
  obtain ⟨N0, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.inter (hψ.isOpen_fiber 1)) ⟨(hU1 1).2 (map_one φ), map_one ψ⟩
  let N : Subgroup F := N0.toOpenSubgroup.toSubgroup
  have hNn : N.Normal := N0.isNormal'
  have hNo : IsOpen (N : Set F) := N0.isOpen'
  have hNm : ∀ n ∈ N, n ∈ U ∧ ψ n = 1 := fun n hn => hN hn
  let r : F → F := fun f => (QuotientGroup.mk f : F ⧸ (D ⊔ N)).out
  have hr : ∀ f m : F, m ∈ D ⊔ N → r (f * m) = r f := fun f m hm =>
    congrArg Quotient.out (QuotientGroup.eq.2 (by simpa using hm))
  have hδ : ∀ f : F, ∃ d : D, (d : F)⁻¹ * ((r f)⁻¹ * f) ∈ N := by
    intro f
    have h1 : (r f)⁻¹ * f ∈ D ⊔ N := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup_of_normal_right.1 h1
    exact ⟨⟨y, hy⟩, by rw [← e]; simpa using hz⟩
  choose δ hδ using hδ
  have key : ∀ (f : F) (d : D), (d : F)⁻¹ * ((r f)⁻¹ * f) ∈ N → φ (δ f) = φ d := by
    intro f d hd
    have h1 := N.mul_mem hd (N.inv_mem (hδ f))
    rw [show (d : F)⁻¹ * ((r f)⁻¹ * f) * ((δ f : F)⁻¹ * ((r f)⁻¹ * f))⁻¹ = ((d⁻¹ * δ f : D) : F) by
      push_cast; group] at h1
    have h2 := (hU1 _).1 (hNm _ h1).1
    rw [map_mul, map_inv, inv_mul_eq_one] at h2
    exact h2.symm
  let B : F → P := fun f => Function.surjInv hπ (ψ (r f) * q) * φ (δ f)
  have hBn : ∀ f : F, ∀ n ∈ N, B (f * n) = B f := by
    intro f n hn
    have h1 := hr f n (Subgroup.mem_sup_right hn)
    have h2 := key (f * n) (δ f) (by
      rw [h1, ← mul_assoc (r f)⁻¹, ← mul_assoc]
      exact N.mul_mem (hδ f) hn)
    simp only [B, h1, h2]
  refine ⟨B, (IsLocallyConstant.iff_exists_open B).2 fun x => ⟨{y | x⁻¹ * y ∈ N},
    hNo.preimage (continuous_const_mul _), by simp, fun y hy => ?_⟩, fun f d => ?_, fun f => ?_⟩
  · rw [← hBn x _ hy, mul_inv_cancel_left]
  · have h1 := hr f d (Subgroup.mem_sup_left d.2)
    have h2 := key (f * d) (δ f * d) (by
      rw [h1]
      convert hNn.conj_mem _ (hδ f) (d : F)⁻¹ using 1
      push_cast; group)
    simp only [B, h1, h2, map_mul, mul_assoc]
  · have h1 := (hNm _ (hδ f)).2
    rw [map_mul, map_mul, map_inv, map_inv, h, inv_mul_eq_one, eq_inv_mul_iff_mul_eq] at h1
    simp only [B, map_mul, Function.surjInv_eq]
    rw [← h1]
    group

theorem exists_hom_of_equivariant_agree_on_edges {k n : ℕ} (G : CuspidalGraphOfGroups F k n) (hC : G.Conn p) {P : Type} [Group P]
    (φ : ∀ v : Fin (G.r + 1), G.D v →* P) (s : Fin k → P) (B : Fin (G.r + 1) → F → P)
    (hl : ∀ v, IsLocallyConstant (B v)) (hd : ∀ v (f : F) (d : G.D v), B v (f * d) = B v f * φ v d)
    (he : ∀ e f, B (G.vo e) (f * G.t e) = B (G.vt e) f * s e) :
    ∃ a : (F →* P) × (Fin (G.r + 1) → P), IsLocallyConstant a.1 ∧ a.2 0 = 1 ∧ G.Over φ s a.1 a.2 := by
  classical
  have hK : ∀ g v f, B v (g * f) * (B v f)⁻¹ = B 0 g * (B 0 1)⁻¹ := by
    intro g v f
    have := hC (fun v f => if B v (g * f) * (B v f)⁻¹ = B 0 g * (B 0 1)⁻¹ then 1 else 0)
      (fun v => show IsLocallyConstant ((fun x => if x = B 0 g * (B 0 1)⁻¹ then (1 : ZMod p) else 0) ∘
          fun f => B v (g * f) * (B v f)⁻¹) from
        ((((hl v).comp_continuous (continuous_const_mul g)).comp₂ (hl v) (fun x y => x * y⁻¹))).comp _)
      (fun v f d h => by
        have e : B v (g * (f * d)) * (B v (f * d))⁻¹ = B v (g * f) * (B v f)⁻¹ := by
          rw [← mul_assoc, hd v (g * f) ⟨d, h⟩, hd v f ⟨d, h⟩]; group
        simp only [e])
      (fun e f => by
        have e' : B (G.vo e) (g * (f * G.t e)) * (B (G.vo e) (f * G.t e))⁻¹ =
            B (G.vt e) (g * f) * (B (G.vt e) f)⁻¹ := by
          rw [← mul_assoc, he, he]; group
        simp only [e']) v 0 f 1
    simp only [mul_one, if_true] at this
    by_contra hne
    rw [if_neg hne] at this
    exact zero_ne_one this
  have hK' : ∀ g v f, B 0 g = B v (g * f) * (B v f)⁻¹ * B 0 1 := fun g v f => by
    rw [hK, inv_mul_cancel_right]
  refine ⟨(MonoidHom.mk' (fun g => (B 0 1)⁻¹ * B 0 g) fun g g' => ?_, fun v => (B 0 1)⁻¹ * B v 1),
    (hl 0).comp fun x => (B 0 1)⁻¹ * x, inv_mul_cancel _, fun v d => ?_, fun e => ?_⟩
  · rw [hK' g 0 g']; group
  · show (B 0 1)⁻¹ * B 0 d = _
    rw [hK' d v 1, mul_one, ← one_mul (d : F), hd]; group
  · show (B 0 1)⁻¹ * B 0 (G.t e) = _
    rw [hK' (G.t e) (G.vo e) 1, mul_one, ← one_mul (G.t e), he]; group

end
end AbsoluteGrothendieck.NodalSurfaceGroup.NodalGraphOfGroups
