import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RelatorObstruction.ExtensionCriterion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FreeCover.Coboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FreeCover.FreeLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.ProfiniteGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem freeProP_hom_ext {Ψ H : Type} [Group Ψ] [TopologicalSpace Ψ] [IsTopologicalGroup Ψ] [CompactSpace Ψ]
    [TotallyDisconnectedSpace Ψ] [Group H] [TopologicalSpace H] [T2Space H] (hP : ProP p Ψ) {d : ℕ}
    {x : Fin d → (⊤ : Subgroup Ψ)} (hF : FreeSys p ⊤ d x) (f f' : Ψ →* H) (hf : Continuous f) (hf' : Continuous f')
    (h : ∀ i, f (x i) = f' (x i)) (z : Ψ) : f z = f' z := by
  let K : Subgroup Ψ := f.eqLocus f'
  have hK : IsClosed (K : Set Ψ) := isClosed_eq hf hf'
  by_contra hz
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := (fun u => z * u⁻¹) ⁻¹' (K : Set Ψ)ᶜ) (hK.isOpen_compl.preimage (by fun_prop)) (by
      show z * 1⁻¹ ∉ K
      rw [inv_one, mul_one]; exact hz)
  have hOn : (O : Subgroup Ψ).Normal := O.isNormal'
  have := d2_top p hP hF (O : Subgroup Ψ) (K ⊔ (O : Subgroup Ψ)) O.isOpen' le_sup_right fun i =>
    (le_sup_left : K ≤ _) (h i)
  obtain ⟨k, hk, o, ho, e2⟩ := Subgroup.mem_sup_of_normal_right.1 (this ▸ Subgroup.mem_top z)
  exact hO ho (by rw [← e2]; simpa using hk)

theorem surfaceSystem_generates {Γ : Type} [Group Γ] [TopologicalSpace Γ] {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)} (hS : IsProPSurfacePresentation p g a b) :
    isAbelianPPowerBasis p ⊤ (Sum.elim a b) := by
  intro m α
  obtain ⟨t, ⟨htl, hta, htb⟩, hu⟩ := hS.2 (Multiplicative (ZMod (p ^ m))) (isPGroup_multiplicative_zmod_pow₃ p m)
    (fun i => Multiplicative.ofAdd (α (.inl i))) (fun i => Multiplicative.ofAdd (α (.inr i))) (by simp)
  refine ⟨t, ⟨htl, fun i => ?_⟩, fun t' ht' => hu t' ⟨ht'.1, fun i => ht'.2 (.inl i), fun i => ht'.2 (.inr i)⟩⟩
  cases i with
  | inl i => exact hta i
  | inr i => exact htb i

theorem invariantHom_comap {Φ Ψ : Type} [Group Φ] [TopologicalSpace Φ] [Group Ψ] [TopologicalSpace Ψ] (R : Subgroup Φ)
    (θ : Ψ →* Φ) (hθ : Continuous θ) {β : Φ → ℤ_[p]} (hβ : Inv R ⊤ β) : Inv (R.comap θ) ⊤ fun z => β (θ z) :=
  ⟨⟨hβ.1.1.comp hθ.continuousOn fun _ h => h, fun a ha b hb => by
    beta_reduce; rw [map_mul]; exact hβ.1.2 _ ha _ hb⟩, fun u _ r hr => by
    beta_reduce; rw [map_mul, map_mul, map_inv]; exact hβ.2 _ (Subgroup.mem_top _) _ hr⟩

theorem invariantHom_linear_combination {Φ : Type} [Group Φ] [TopologicalSpace Φ] {R : Subgroup Φ} {β β' : Φ → ℤ_[p]} (h : Inv R ⊤ β)
    (h' : Inv R ⊤ β') (a b : ℤ_[p]) : Inv R ⊤ fun y => a * β y - b * β' y :=
  ⟨⟨(continuousOn_const.mul h.1.1).sub (continuousOn_const.mul h'.1.1), fun y hy z hz => by
    beta_reduce; rw [h.1.2 y hy z hz, h'.1.2 y hy z hz]; ring⟩, fun u hu r hr => by
    beta_reduce; rw [h.2 u hu r hr, h'.2 u hu r hr]⟩

theorem surface_quotient_conclusion : End_Cut p := by
  intro hH2 hCv hPDQ G _ _ _ _ _ _ Φ _ _ _ _ _ _ g s x pr N β₀ lam hP hC hN hNc hO hI h0
  classical
  obtain ⟨hPΦ, ⟨e, hF⟩, hc, hs, hx, hker⟩ := hC
  obtain ⟨Φ', _, _, _, _, _, _, d, x', θ, r, hP', hF', θc, -, on, rR, r0, rK, hPD⟩ := hO
  have hRn : (N.comap pr).Normal := hN.comap pr
  have hRc : IsClosed (N.comap pr : Set Φ) := hNc.preimage hc
  have hxR : ProPSurfaceGroupDuality.surfaceRelator₄ x ∈ N.comap pr := by
    have : ProPSurfaceGroupDuality.surfaceRelator₄ x ∈ pr.ker := hker ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 this]; exact N.one_mem
  have kill : ∀ β : Φ → ℤ_[p], Ext (N.comap pr) ⊤ β → β (ProPSurfaceGroupDuality.surfaceRelator₄ x) = 0 := fun β ⟨χ, c1, c2⟩ => by
    rw [← c2 _ hxR]; exact as_ishom_rel p x χ c1
  have := AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup.totallyDisconnected_quotient_of_isClosed N hNc
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have πc : Continuous π := QuotientGroup.continuous_mk
  have πk : ∀ y : Φ, π (pr y) = 1 ↔ y ∈ N.comap pr := fun y => QuotientGroup.eq_one_iff _
  have hs2 : Function.Surjective (π.comp pr) := (QuotientGroup.mk'_surjective N).comp hs
  let q : Φ' →* G ⧸ N := (π.comp pr).comp θ
  have qk : q.ker = (N.comap pr).comap θ := Subgroup.ext fun z => πk (θ z)
  have qs : Function.Surjective q := fun t => by
    obtain ⟨y, rfl⟩ := hs2 t
    obtain ⟨z, hz⟩ := on y (Subgroup.mem_top _)
    have := (πk _).2 hz
    rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at this
    exact ⟨z, this.symm⟩
  have fk : ∀ l : Φ' → ℤ_[p], IsHom p ⊤ l → ∀ z ∈ q.ker, l z = 0 := fun l hl => by
    have lI : Inv ((N.comap pr).comap θ) ⊤ l := ⟨⟨hl.1.mono fun _ _ => Subgroup.mem_top _,
      fun a _ b _ => hl.2 a (Subgroup.mem_top _) b (Subgroup.mem_top _)⟩, fun u _ z _ => by
        rw [hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _), hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _),
          isHom_map_inv₃ p hl (Subgroup.mem_top _)]; ring⟩
    have h1 := d2_van _ r rK _ (invariantHom_linear_combination p (invariantHom_comap p _ θ θc hI) lI (l r) (lam (θ r))) (by ring)
    have h2 := kill _ (hH2 Φ Φ' ℤ_[p] _ ⊤ θ _ hRn hRc le_top θc (fun _ => Subgroup.mem_top _) on
      (invariantHom_linear_combination p hI hI (l r) 0) ⟨fun z => lam (θ r) * l z, ⟨continuousOn_const.mul hl.1, fun a ha b hb => by
        beta_reduce; rw [hl.2 a ha b hb]; ring⟩, fun z hz => by linear_combination -h1 z hz⟩)
    have h3 : l r = 0 := by simpa [h0] using h2
    rw [qk]
    exact d2_van _ r rK l lI h3
  obtain ⟨g', a, b, hg', hS⟩ := hPDQ Φ' (G ⧸ N) d x' q (fun z => β₀ (θ z)) hP' hF' (πc.comp (hc.comp θc)) qs fk
    (fun U _ hU hle => by rw [qk] at hle ⊢; exact hPD U hU hle) ⟨r, by rw [qk]; exact rR, r0⟩
  refine ⟨⟨g', G ⧸ N, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    π.comp (⊤ : Subgroup G).subtype, a, b, ⟨πc.comp continuous_subtype_val, fun t => ?_,
      fun v => QuotientGroup.eq_one_iff _⟩, hS⟩, ?_⟩
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N t
    exact ⟨⟨y, Subgroup.mem_top _⟩, rfl⟩
  have hPΓ : ProP p (G ⧸ N) := fun O hO hn => by
    obtain ⟨n, hn'⟩ := hP (O.comap π) (hO.preimage πc) (hn.comap π)
    exact ⟨n, by rw [← hn', O.index_comap_of_surjective (QuotientGroup.mk'_surjective N)]⟩
  let s2 : ProPSurfaceGroupDuality.Gen g' 0 → G ⧸ N := Sum.elim (fun i => (a i : G ⧸ N)) (Sum.elim (fun i => (b i : G ⧸ N)) Fin.elim0)
  obtain ⟨Ψ, _, _, _, _, _, _, x2, pr2, hP2, ⟨e2, hF2⟩, hc2, hs2', hx2, hker2⟩ := hCv (G ⧸ N) g' s2 hPΓ hS
  choose y hy using fun j => hs2 (s2 j)
  obtain ⟨θ2, θ2c, θ2x⟩ := exists_continuous_hom_lift_of_freeSystem p _ hF2 Φ hPΦ fun i => y (e2 i)
  have θ2x' : ∀ j, θ2 (x2 j) = y j := fun j => by simpa using θ2x (e2.symm j)
  have comm : ∀ z : Ψ, π (pr (θ2 z)) = pr2 z := freeProP_hom_ext p hP2 hF2 ((π.comp pr).comp θ2) pr2
    (πc.comp (hc.comp θ2c)) hc2 fun i => by
      show (π.comp pr) (θ2 (x2 (e2 i))) = pr2 (x2 (e2 i))
      rw [θ2x', hy, hx2]
  have kc : (N.comap pr).comap θ2 = pr2.ker := Subgroup.ext fun z => by
    rw [Subgroup.mem_comap, ← πk, comm, MonoidHom.mem_ker]
  let i0 : Fin g' := ⟨0, hg'⟩
  obtain ⟨l0, hl0, hl0e⟩ := exists_isHom_of_isAbelianPPowerBasis p (surfaceSystem_generates p hS)
    (Sum.elim (fun i => if i = i0 then (1 : ℤ_[p]) else 0) fun _ => 0)
  obtain ⟨m0, hm0, hm0e⟩ := exists_isHom_of_isAbelianPPowerBasis p (surfaceSystem_generates p hS)
    (Sum.elim (fun _ => 0) fun i => if i = i0 then (1 : ℤ_[p]) else 0)
  have up : ∀ {A : Type} [Group A] [TopologicalSpace A] (f : A →* G ⧸ N) (_ : Continuous f) (l : G ⧸ N → ℤ_[p]),
      IsHom p ⊤ l → IsHom p ⊤ fun v => l (f v) := fun f hf l hl =>
    ⟨hl.1.comp hf.continuousOn fun _ _ => Subgroup.mem_top _, fun a _ b _ => by
      beta_reduce; rw [map_mul]; exact hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)⟩
  have k1 := up (π.comp pr) (πc.comp hc) l0 hl0
  have k2 := up (π.comp pr) (πc.comp hc) m0 hm0
  obtain ⟨z, z1, z2⟩ := exists_coboundary_eq_mul_of_free_proP p hPΦ ⟨_, _, hF⟩ _ _ k1 k2
  have a1 := fun u v => k1.2 u (Subgroup.mem_top _) v (Subgroup.mem_top _)
  have a2 := fun u v => k2.2 u (Subgroup.mem_top _) v (Subgroup.mem_top _)
  have v1 : ∀ u ∈ N.comap pr, l0 ((π.comp pr) u) = 0 := fun u hu => by
    rw [show (π.comp pr) u = 1 from (πk u).2 hu, isHom_map_one₂ p hl0]
  have v2 : ∀ u ∈ N.comap pr, m0 ((π.comp pr) u) = 0 := fun u hu => by
    rw [show (π.comp pr) u = 1 from (πk u).2 hu, isHom_map_one₂ p hm0]
  have zI : Inv (N.comap pr) ⊤ z := ⟨⟨z1.continuousOn, fun u hu v _ => by rw [z2, v1 u hu]; ring⟩, fun u _ v hv => by
    have e0 := z2 1 1
    have e3 := z2 u u⁻¹
    rw [mul_one, v1 1 (Subgroup.one_mem _)] at e0
    rw [mul_inv_cancel] at e3
    have e4 := a1 u v
    beta_reduce at e4
    rw [z2, z2, e4, v1 v hv, v2 v hv]
    linear_combination -e3 - e0⟩
  have zr : z (θ2 (ProPSurfaceGroupDuality.surfaceRelator₄ x2)) = 1 := by
    rw [d2_z (fun u => z (θ2 u)) (fun u => l0 ((π.comp pr) (θ2 u))) (fun u => m0 ((π.comp pr) (θ2 u)))
      (fun a b => by rw [map_mul θ2]; exact a1 _ _) (fun a b => by rw [map_mul θ2]; exact a2 _ _)
      (fun a b => by rw [map_mul θ2]; exact z2 _ _) x2]
    have h1 : ∀ i, l0 (a i) = if i = i0 then 1 else 0 := fun i => hl0e (.inl i)
    have h2 : ∀ i, l0 (b i) = 0 := fun i => hl0e (.inr i)
    have h3 : ∀ i, m0 (b i) = if i = i0 then 1 else 0 := fun i => hm0e (.inr i)
    simp only [θ2x', hy]
    simp [s2, h1, h2, h3]
  have cI := invariantHom_linear_combination p hI zI 1 (lam (θ2 (ProPSurfaceGroupDuality.surfaceRelator₄ x2)))
  have h2 := kill _ (hH2 Φ Ψ ℤ_[p] _ ⊤ θ2 _ hRn hRc le_top θ2c (fun _ => Subgroup.mem_top _) (fun v _ => by
      obtain ⟨t, ht⟩ := hs2' (π (pr v))
      exact ⟨t, (πk _).1 (by rw [map_mul, map_mul, map_inv, map_inv, comm, ht, mul_inv_cancel])⟩) cI
    ⟨fun _ => 0, ⟨continuousOn_const, fun _ _ _ _ => (add_zero _).symm⟩, fun t ht =>
      (d2_van _ (ProPSurfaceGroupDuality.surfaceRelator₄ x2) (by rw [kc, hker2]) _ (invariantHom_comap p _ θ2 θ2c cI) (by rw [zr]; ring) t ht).symm⟩)
  refine ⟨fun v => l0 (π v), fun v => m0 (π v), ⟨up π πc l0 hl0, fun v hv => ?_⟩, ⟨up π πc m0 hm0, fun v hv => ?_⟩,
    fun h => h0 ?_⟩
  · beta_reduce
    rw [show π v = 1 from (QuotientGroup.eq_one_iff _).2 hv, isHom_map_one₂ p hl0]
  · beta_reduce
    rw [show π v = 1 from (QuotientGroup.eq_one_iff _).2 hv, isHom_map_one₂ p hm0]
  · have h3 : z (ProPSurfaceGroupDuality.surfaceRelator₄ x) = 0 := by
      rw [d2_z z _ _ a1 a2 z2 x, ← h]
      simp only [ProPSurfaceGroupDuality.omG, MonoidHom.comp_apply, hx]
    rw [h3] at h2
    linear_combination h2

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
