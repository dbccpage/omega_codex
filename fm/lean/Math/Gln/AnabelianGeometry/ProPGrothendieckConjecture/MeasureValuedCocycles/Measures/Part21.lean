import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
section
variable {p : ℕ} [Fact p.Prime] {G P P' E' : Type} [Group G] [TopologicalSpace G] [Group P] [TopologicalSpace P] [Pf P]
  [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] {n : ℕ} {χ : G →* ℤ_[p]ˣ} {s : G →* Equiv.Perm (Fin (n + 2))}

theorem tr_mk (M' : MarkedFreeProPExtension χ s P' E') (f : P →* E') (hf : Continuous f) (h1 : ∀ q, M'.π (f q) = 1) (hi : Function.Injective f)
    (hs : ∀ q', ∃ q, f q = M'.j q') : ∃ α : P ≃ₜ* P', ∀ q, M'.j (α q) = f q := by
  choose a ha using fun q => (M'.ex _).1 (h1 q)
  have hc : Continuous a := by
    rw [(M'.j.continuous_toFun.isClosedEmbedding M'.inj).isEmbedding.continuous_iff]
    exact hf.congr fun q => (ha q).symm
  have hb : Function.Bijective a := ⟨fun q r h => hi (by rw [← ha, ← ha, h]), fun q' => (hs q').imp fun q h => M'.inj (by rw [ha, h])⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective a hb) hc
  exact ⟨{ e with map_mul' := fun q r => M'.inj (by
    change M'.j (a _) = M'.j (a q * a r)
    rw [map_mul, ha, ha, ha, map_mul]) }, ha⟩

theorem markedFreeProPExtension_exists_conj_equiv (M' : MarkedFreeProPExtension χ s P' E') (d : E') : ∃ c : P' ≃ₜ* P', ∀ q, M'.j (c q) = d * M'.j q * d⁻¹ := by
  have h0 : ∀ q, M'.π (M'.j q) = 1 := fun q => (M'.ex _).2 ⟨q, rfl⟩
  refine tr_mk M' ((MulAut.conj d).toMonoidHom.comp M'.j.toMonoidHom) ?_ (fun q => ?_) ((MulAut.conj d).injective.comp M'.inj) fun q' => ?_
  · change Continuous fun q => d * M'.j q * d⁻¹
    fun_prop
  · change M'.π (d * M'.j q * d⁻¹) = 1
    simp [h0]
  · obtain ⟨q, hq⟩ := (M'.ex (d⁻¹ * M'.j q' * d)).1 (by simp [h0])
    refine ⟨q, ?_⟩
    change d * M'.j q * d⁻¹ = _
    rw [hq]; group
end

theorem restrictedRamification_holds₂ : ExtensionPairSecondProperty := by
  intro p _ G P E P' E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n χ s M M' l J
  have h0 : ∀ q, M.π (M.j q) = 1 := fun q => (M.ex _).2 ⟨q, rfl⟩
  have h0' : ∀ q, M'.π (M'.j q) = 1 := fun q => (M'.ex _).2 ⟨q, rfl⟩
  refine ⟨fun ⟨θ, h1, h2⟩ => ?_, fun hl α h ⟨h1, h2⟩ => ?_⟩
  · let ι : P →* J.comap M.π.toMonoidHom := M.j.toMonoidHom.codRestrict _ fun q => by
      change M.π (M.j q) ∈ J
      rw [h0]; exact one_mem _
    have hι : Continuous ι := M.j.continuous_toFun.subtype_mk _
    obtain ⟨α, hα⟩ := tr_mk M' ((Subgroup.subtype _).comp (θ.toMulEquiv.toMonoidHom.comp ι))
      (continuous_subtype_val.comp (θ.continuous_toFun.comp hι)) (fun q => (h1 (ι q)).trans (h0 q))
      (fun q r h => M.inj (congrArg Subtype.val (θ.injective (Subtype.ext h)))) fun q' => by
        obtain ⟨e, he⟩ := θ.surjective ⟨M'.j q', by
          change M'.π (M'.j q') ∈ J
          rw [h0']; exact one_mem _⟩
        obtain ⟨q, hq⟩ := (M.ex e.1).1 (by rw [← h1, he, h0'])
        have : ι q = e := Subtype.ext hq
        refine ⟨q, ?_⟩
        change (θ (ι q)).1 = _
        rw [this, he]
    replace hα : ∀ q, M'.j (α q) = (θ (ι q)).1 := hα
    refine ⟨α, fun i => ?_, fun e he => ⟨(θ ⟨e, he⟩).1, h1 _, fun q r h => ?_⟩⟩
    · obtain ⟨q, hq⟩ := h2 i (ι _) rfl
      exact isConj_iff.2 ⟨q, M'.inj (by rw [hα, hq])⟩
    · have : ι r = ⟨e, he⟩ * ι q * (⟨e, he⟩ : J.comap M.π.toMonoidHom)⁻¹ := Subtype.ext h.symm
      rw [hα, hα, this, map_mul, map_mul, map_inv]
      rfl
  · obtain ⟨d, hd⟩ := M.surj h
    obtain ⟨d', hd'⟩ := M'.surj h
    obtain ⟨c, hc⟩ := markedFreeProPExtension_exists_conj_equiv M d⁻¹
    obtain ⟨c', hc'⟩ := markedFreeProPExtension_exists_conj_equiv M' d'
    refine ⟨c.trans (α.trans c'), fun i => ?_, ?_⟩
    · obtain ⟨q, hq⟩ := M.mark d⁻¹ i
      rw [← hc, map_inv M.π, hd] at hq
      replace hq := M.inj hq
      obtain ⟨q1, hq1⟩ := isConj_iff.1 (h1 (s h⁻¹ i))
      obtain ⟨q2, hq2⟩ := M'.mark d' (s h⁻¹ i)
      rw [← hc', hd'] at hq2
      have e1 : ∀ t, α _ = _ := map_apply_ofAdd_eq_conj_of_one _ _ α.toMulEquiv.toMonoidHom α.continuous_toFun _ _ hq1.symm
      have e2 : ∀ t, c' _ = _ := map_apply_ofAdd_eq_conj_of_one _ _ c'.toMulEquiv.toMonoidHom c'.continuous_toFun _ _ (M'.inj hq2)
      refine isConj_iff.2 ⟨c' (α q) * c' q1 * q2, ?_⟩
      change _ = c' (α (c _))
      have e3 : (χ h : ℤ_[p]) * (l i * (χ h⁻¹ : ℤ_[p])) = l i := by
        rw [mul_left_comm, ← Units.val_mul, ← map_mul]; simp
      have e4 : s h (s h⁻¹ i) = i := by simp
      rw [hq]
      simp only [map_mul, map_inv α, map_inv c', e1, e2, hl, e3, e4]
      group
    · rintro e ⟨g, hg, he⟩
      replace he : h * g * h⁻¹ = M.π e := he
      obtain ⟨e', h3, h4⟩ := h2 (d⁻¹ * e * d) (by simpa [← he, hd, mul_assoc] using hg)
      refine ⟨d' * e' * d'⁻¹, by simp [h3, hd, hd', mul_assoc], fun q r hqr => ?_⟩
      have := h4 (c q) (c r) (by rw [hc, hc, ← hqr]; group)
      change _ * M'.j (c' (α (c q))) * _ = M'.j (c' (α (c r)))
      rw [hc', hc', ← this]; group
end ProPGrothendieck.MeasureValuedCocycles
