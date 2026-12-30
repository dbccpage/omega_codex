import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem gr_map_rel {G H : Type} [Group G] [Group H] (t : G →* H) {g n : ℕ} (α β : Fin g → G) (x : Fin n → G) :
    t (rel α β x) = rel (fun i => t (α i)) (fun i => t (β i)) (fun c => t (x c)) := by
  unfold rel
  simp [map_mul, MonoidHom.map_list_prod, List.map_ofFn, Function.comp_def]

theorem gr_free_equiv {F : Type} [Group F] [TopologicalSpace F] {ι : Type} {m : ℕ} (σ : ι ≃ Fin m) (e : ι → F)
    (h : ∀ (P : Type) [Group P] [Finite P] (a : ι → P),
      ∃! t : F →* P, IsLocallyConstant t ∧ ∀ i : ι, t (e i) = a i) :
    FreeAll (fun j : Fin m => e (σ.symm j)) := by
  intro P _ _ a
  obtain ⟨t, ⟨ht1, ht2⟩, hu⟩ := h P (fun i => a (σ i))
  refine ⟨t, ⟨ht1, fun j => by simpa using ht2 (σ.symm j)⟩, fun t' ht' => hu t' ⟨ht'.1, fun i => ?_⟩⟩
  simpa using ht'.2 (σ i)

theorem gr_fr_aux {F : Type} [Group F] [TopologicalSpace F] (g m : ℕ) (α β : Fin g → F) (x : Fin (m + 1) → F)
    (hx : PreAll α β x) (P : Type) [Group P] [Finite P] (a : Fin g ⊕ (Fin g ⊕ Fin m) → P) :
    ∃! t : F →* P, IsLocallyConstant t ∧
      ∀ i : Fin g ⊕ (Fin g ⊕ Fin m), t (Sum.elim α (Sum.elim β (fun j : Fin m => x j.castSucc)) i) = a i := by
  let a1 : Fin g → P := fun i => a (Sum.inl i)
  let b1 : Fin g → P := fun i => a (Sum.inr (Sum.inl i))
  let ξ0 : Fin m → P := fun j => a (Sum.inr (Sum.inr j))
  let C : P := (List.ofFn fun i => a1 i * b1 i * (a1 i)⁻¹ * (b1 i)⁻¹).prod
  let ξ : Fin (m + 1) → P := Fin.snoc ξ0 (C * (List.ofFn ξ0).prod)⁻¹
  have hξ : rel a1 b1 ξ = 1 := by
    unfold rel
    rw [List.ofFn_succ']
    simp only [ξ, Fin.snoc_castSucc, Fin.snoc_last, List.prod_concat]
    show C * ((List.ofFn ξ0).prod * (C * (List.ofFn ξ0).prod)⁻¹) = 1
    group
  obtain ⟨t, ⟨ht1, hta, htb, htx⟩, hu⟩ := hx.2 P a1 b1 ξ hξ
  refine ⟨t, ⟨ht1, ?_⟩, ?_⟩
  · rintro (i | i | j)
    · exact hta i
    · exact htb i
    · simpa [ξ] using htx j.castSucc
  · rintro t' ⟨h1, h2⟩
    have ha : ∀ i, t' (α i) = a1 i := fun i => h2 (Sum.inl i)
    have hb : ∀ i, t' (β i) = b1 i := fun i => h2 (Sum.inr (Sum.inl i))
    have hc : ∀ j : Fin m, t' (x j.castSucc) = ξ0 j := fun j => h2 (Sum.inr (Sum.inr j))
    have hr := congrArg t' hx.1
    rw [gr_map_rel, map_one] at hr
    unfold rel at hr
    rw [List.ofFn_succ'] at hr
    simp only [ha, hb, hc, List.prod_concat] at hr
    have hl : t' (x (Fin.last m)) = (C * (List.ofFn ξ0).prod)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right (by rw [mul_assoc]; exact hr)
    refine hu t' ⟨h1, ha, hb, fun c => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) c
    · simpa [ξ] using hl
    · simpa [ξ] using hc j

theorem gr_fr : Fr_Cut := by
  intro F _ _ _ _ _ _ g n α β x hn hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let σ : Fin g ⊕ (Fin g ⊕ Fin m) ≃ Fin (2 * g + (m + 1) - 1) :=
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans (finCongr (by omega))
  exact ⟨_, gr_free_equiv σ _ (gr_fr_aux g m α β x hx)⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
