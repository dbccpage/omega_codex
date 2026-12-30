import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F]

theorem fn_add_conj {K : Subgroup F} {l : F → ℤ_[p]} (hl : ∀ a ∈ K, ∀ b ∈ K, l (a * b) = l a + l b)
    {d a : F} (hd : d ∈ K) (ha : a ∈ K) : l (d⁻¹ * a * d) = l a := by
  have h1 := hl _ hd _ (mul_mem (mul_mem (inv_mem hd) ha) hd)
  have h2 := hl _ ha _ hd
  rw [show d * (d⁻¹ * a * d) = a * d by group, h2] at h1
  linear_combination -h1

theorem fn_relsum {K : Subgroup F} {g n : ℕ} {α β : Fin g → K} {z : Fin n → K} (h : rel α β z = 1)
    {l : F → ℤ_[p]} (hl : ∀ a ∈ K, ∀ b ∈ K, l (a * b) = l a + l b) : ∑ j : Fin n, l (z j) = 0 := by
  let L : K →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun a => Multiplicative.ofAdd (l a))
    (fun a b => by rw [← ofAdd_add]; exact congrArg _ (hl _ a.2 _ b.2))
  have h1 := congrArg (fun w => Multiplicative.toAdd (L w)) h
  simp only [ProPTreeDecomposition.DoubleActionExtension.map_surface_relator₂, ProPTreeDecomposition.VertexGroupAction.toAdd_rel_eq_sum, map_one, toAdd_one] at h1
  exact h1

theorem fn_sum_ev {J : Type} [DecidableEq J] {P : J → Prop} {m : ℕ} (ev : Fin m ≃ {b : J // P b}) {b1 : J}
    (h : P b1) (g : J → ℤ_[p]) : ∑ j : Fin m, (if (ev j).1 = b1 then g (ev j).1 else 0) = g b1 := by
  rw [Finset.sum_eq_single (ev.symm ⟨b1, h⟩)]
  · simp
  · intro j _ hj
    exact if_neg fun e => hj (ev.eq_symm_apply.2 (Subtype.ext e))
  · simp

variable [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem fn_ell {K : Subgroup F} (hK : IsClosed (K : Set F)) {g n : ℕ} {α β : Fin g → K} {z : Fin n → K}
    (hM : MarkSys p α β z) (v : Fin n → ℤ_[p]) (hv : ∑ j : Fin n, v j = 0) :
    ∃ l : F → ℤ_[p], (∀ a ∈ K, ∀ b ∈ K, l (a * b) = l a + l b) ∧
      (∀ y ∈ K, ∀ (μ : ℤ_[p]) (w : F), IsPadicPower₄ p y μ w → l w = μ * l y) ∧ ∀ j : Fin n, l (z j) = v j := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  obtain ⟨L, hL, -, -, hx⟩ := SurfaceGroupDouble.dbl_markLim p α β z hM (Multiplicative ℤ_[p]) (ActionOnDouble.proP_multiplicative_padicInt p)
    (fun _ => 1) (fun _ => 1) (fun b => Multiplicative.ofAdd (v b)) (by
      apply Multiplicative.toAdd.injective
      rw [ProPTreeDecomposition.VertexGroupAction.toAdd_rel_eq_sum]
      simpa using hv)
  refine ⟨fun a => if h : a ∈ K then Multiplicative.toAdd (L ⟨a, h⟩) else 0, fun a ha b hb => ?_, ?_,
    fun j => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb)]
    rw [← toAdd_mul, ← map_mul]
    rfl
  · rintro _ hy μ _ ⟨e, he, rfl, rfl⟩
    have hm : ∀ a, e a ∈ K := fun a =>
      Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hy) hK (padicInt_hom_mem_cyc p e he a)
    have h1 := padicInt_hom_ext_one p (L.comp (e.codRestrict K hm))
      (padicMulHom p (Multiplicative.toAdd (L ⟨_, hy⟩))) (hL.comp (he.subtype_mk hm)) (padicMulHom_cont p _)
      (by rw [padicMulHom_apply₂, toAdd_ofAdd, mul_one]; rfl) (Multiplicative.ofAdd μ)
    simp only [dif_pos (hm _)]
    rw [mul_comm]
    exact congrArg Multiplicative.toAdd h1
  · simp only [dif_pos (z j).2]
    exact congrArg Multiplicative.toAdd (hx j)

theorem fn_exp_uniq (hP : ProP p F) {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : MarkSys p α β x)
    {y w s s' : F} {μ ν : ℤ_[p]} (hy : MaxCyc y) (hw : w ≠ 1) (h : IsPadicPower₄ p y μ (s⁻¹ * w * s))
    (h' : IsPadicPower₄ p y ν (s'⁻¹ * w * s')) : μ = ν := by
  have e : s'⁻¹ * s * (s⁻¹ * w * s) * (s'⁻¹ * s)⁻¹ = s'⁻¹ * w * s' := by group
  have h1 := (ProPTreeDecomposition.DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p F g n α β x hP hM).2.1 y (s'⁻¹ * s) _ hy
    (fun h1 => hw (by simpa [mul_assoc] using congrArg (fun a => s * a * s⁻¹) h1)) (power_mem_aux h)
    (e ▸ power_mem_aux h')
  rw [as_comm hP h1 (power_mem_aux h), mul_inv_cancel_right] at e
  exact padicPower_exponent_injective hP hM hy.1 h (e ▸ h')

theorem fn_flip {k n : ℕ} {G : CuspidalGraphOfGroups F k n} {x : Fin n → F} (hS : G.Str p x) (a : Fin k × Bool) :
    ∃ t : F, G.y (flip (Sum.inl a)) = t * (G.y (Sum.inl a))⁻¹ * t⁻¹ := by
  obtain ⟨e, _ | _⟩ := a
  · refine ⟨G.t e, ?_⟩
    show G.y (Sum.inl (e, true)) = _
    rw [eq_inv_of_mul_eq_one_right (hS.2.1 e)]
    group
  · refine ⟨(G.t e)⁻¹, ?_⟩
    show G.y (Sum.inl (e, false)) = _
    rw [← eq_inv_of_mul_eq_one_left (hS.2.1 e)]
    group
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
