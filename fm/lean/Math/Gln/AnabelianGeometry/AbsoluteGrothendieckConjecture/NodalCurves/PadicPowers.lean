import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.ConstantExponent

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F']

theorem exists_padicPower [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) (y : F) (u : ℤ_[p]) :
    ∃ w : F, IsPadicPower₄ p y u w := by
  obtain ⟨e, he, he1, -⟩ := exists_padicInt_hom_range_cyc p hP y
  exact ⟨_, e, he, he1, rfl⟩

theorem exists_padicPower_of_mem_cyc [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) {y w : F}
    (h : w ∈ Cyc y) : ∃ u : ℤ_[p], IsPadicPower₄ p y u w := by
  obtain ⟨e, he, he1, h2⟩ := exists_padicInt_hom_range_cyc p hP y
  obtain ⟨u, hu⟩ := (h2 w).1 h
  exact ⟨Multiplicative.toAdd u, e, he, he1, hu⟩

theorem padicPower_unique [T2Space F] {y w w' : F} {u : ℤ_[p]} (h : IsPadicPower₄ p y u w) (h' : IsPadicPower₄ p y u w') : w = w' := by
  obtain ⟨e, he, he1, rfl⟩ := h
  obtain ⟨e', he', he1', rfl⟩ := h'
  exact padicInt_hom_ext_one p e e' he he' (he1.trans he1'.symm) _

theorem power_mem_aux {y w : F} {u : ℤ_[p]} (h : IsPadicPower₄ p y u w) : w ∈ Cyc y := by
  obtain ⟨e, he, rfl, rfl⟩ := h
  exact padicInt_hom_mem_cyc p e he _

theorem padicPower_map (φ : F →* F') (hφ : Continuous φ) {y w : F} {u : ℤ_[p]} (h : IsPadicPower₄ p y u w) :
    IsPadicPower₄ p (φ y) u (φ w) := by
  obtain ⟨e, he, rfl, rfl⟩ := h
  exact ⟨φ.comp e, hφ.comp he, rfl, rfl⟩

theorem padicPower_conj (s : F) {y w : F} {u : ℤ_[p]} (h : IsPadicPower₄ p y u w) : IsPadicPower₄ p (s * y * s⁻¹) u (s * w * s⁻¹) :=
  padicPower_map (MulAut.conj s).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const) h

theorem padicPower_trans [T2Space F] {y w v : F} {u u' : ℤ_[p]} (h : IsPadicPower₄ p y u w) (h' : IsPadicPower₄ p w u' v) :
    IsPadicPower₄ p y (u * u') v := by
  obtain ⟨e, he, rfl, rfl⟩ := h
  refine ⟨e, he, rfl, padicPower_unique ⟨e.comp (padicMulHom p u), he.comp (padicMulHom_cont p u), ?_, rfl⟩ h'⟩
  change e (Multiplicative.ofAdd (u * 1)) = _
  rw [mul_one]

theorem eq_of_padicPower_one {y w : F} (h : IsPadicPower₄ p y 1 w) : w = y := by
  obtain ⟨e, -, rfl, rfl⟩ := h
  rfl

theorem padicPower_one_self {y w : F} {u : ℤ_[p]} (h : IsPadicPower₄ p y u w) : IsPadicPower₄ p y 1 y := by
  obtain ⟨e, he, rfl, -⟩ := h
  exact ⟨e, he, rfl, rfl⟩

theorem padicPower_add₂ [T2Space F] {y w w' : F} {u u' : ℤ_[p]} (h : IsPadicPower₄ p y u w) (h' : IsPadicPower₄ p y u' w') :
    IsPadicPower₄ p y (u + u') (w * w') := by
  obtain ⟨e, he, rfl, rfl⟩ := h
  have : e (Multiplicative.ofAdd u') = w' := padicPower_unique ⟨e, he, rfl, rfl⟩ h'
  exact ⟨e, he, rfl, by rw [ofAdd_add, map_mul, this]⟩

theorem padicPower_neg₂ {y w : F} {u : ℤ_[p]} (h : IsPadicPower₄ p y u w) : IsPadicPower₄ p y (-u) w⁻¹ := by
  obtain ⟨e, he, rfl, rfl⟩ := h
  exact ⟨e, he, rfl, by rw [ofAdd_neg, map_inv]⟩

theorem exists_padicPower_mul {y w : F} {u : ℤ_[p]} (a b : ℤ_[p]) (h : IsPadicPower₄ p y u w) :
    ∃ v v' : F, IsPadicPower₄ p y a v ∧ IsPadicPower₄ p v b v' ∧ IsPadicPower₄ p y (a * b) v' := by
  obtain ⟨e, he, rfl, -⟩ := h
  refine ⟨_, _, ⟨e, he, rfl, rfl⟩, ⟨e.comp (padicMulHom p a), he.comp (padicMulHom_cont p a), ?_, rfl⟩, e, he, rfl, rfl⟩
  change e (Multiplicative.ofAdd (a * 1)) = _
  rw [mul_one]

theorem padicPower_inv_inv [T2Space F] {y w : F} {u : ℤ_[p]} (h : IsPadicPower₄ p y u w) : IsPadicPower₄ p y⁻¹ u w⁻¹ := by
  obtain ⟨v, v', h1, h2, h3⟩ := exists_padicPower_mul (-1) u h
  rw [padicPower_unique h1 (padicPower_neg₂ (padicPower_one_self h))] at h2
  rw [neg_one_mul] at h3
  rwa [padicPower_unique h3 (padicPower_neg₂ h)] at h2

theorem padicPower_symm [T2Space F] {y w : F} {u : ℤ_[p]ˣ} (h : IsPadicPower₄ p y u w) : IsPadicPower₄ p w (u⁻¹ : ℤ_[p]ˣ) y := by
  obtain ⟨v, v', h1, h2, h3⟩ := exists_padicPower_mul (u : ℤ_[p]) (u⁻¹ : ℤ_[p]ˣ) h
  rw [Units.mul_inv] at h3
  rwa [padicPower_unique h1 h, eq_of_padicPower_one h3] at h2

theorem cyc_eq_of_padicPower_unit [T2Space F] {y w : F} {u : ℤ_[p]ˣ} (h : IsPadicPower₄ p y u w) : Cyc w = Cyc y :=
  le_antisymm (grp_le_of_mem (power_mem_aux h)) (grp_le_of_mem (power_mem_aux (padicPower_symm h)))

section
variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem padicPower_exponent_injective (hP : ProP p F) (hM : MarkSys p α β x) {y w : F} {u u' : ℤ_[p]} (hy : y ≠ 1)
    (h : IsPadicPower₄ p y u w) (h' : IsPadicPower₄ p y u' w) : u = u' := by
  obtain ⟨e, he, he1, -, hi⟩ := (ProPTreeDecomposition.DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p F g n α β x hP hM).2.2 y
  exact Multiplicative.ofAdd.injective (hi hy ((padicPower_unique ⟨e, he, he1, rfl⟩ h).trans
    (padicPower_unique ⟨e, he, he1, rfl⟩ h').symm))

theorem exists_unit_padicPower_of_cyc_eq (hP : ProP p F) (hM : MarkSys p α β x) {y w : F} (hy : y ≠ 1) (h : Cyc w = Cyc y) :
    ∃ u : ℤ_[p]ˣ, IsPadicPower₄ p y u w := by
  obtain ⟨a, ha⟩ := exists_padicPower_of_mem_cyc hP (h ▸ grp_self w : w ∈ Cyc y)
  obtain ⟨b, hb⟩ := exists_padicPower_of_mem_cyc hP (h.symm ▸ grp_self y : y ∈ Cyc w)
  exact ⟨Units.mkOfMulEqOne a b (padicPower_exponent_injective hP hM hy (padicPower_trans ha hb) (padicPower_one_self ha)), ha⟩
end

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
