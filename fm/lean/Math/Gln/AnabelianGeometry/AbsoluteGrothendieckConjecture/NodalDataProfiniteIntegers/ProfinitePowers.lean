import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.ProfinitePowersExistence

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F']

theorem exists_profinitePow [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (y : F) (u : ProfiniteInt₂) :
    ∃ w : F, PwA y u w := by
  obtain ⟨e, he, he1, -⟩ := exists_profiniteIntHom_range_eq_procyclic y
  exact ⟨_, e, he, he1, rfl⟩

theorem exists_profinitePow_of_mem_procyclic [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {y w : F}
    (h : w ∈ Cyc y) : ∃ u : ProfiniteInt₂, PwA y u w := by
  obtain ⟨e, he, he1, h2⟩ := exists_profiniteIntHom_range_eq_procyclic y
  obtain ⟨u, hu⟩ := (h2 w).1 h
  exact ⟨Multiplicative.toAdd u, e, he, he1, hu⟩

theorem profinitePow_unique [T2Space F] {y w w' : F} {u : ProfiniteInt₂} (h : PwA y u w) (h' : PwA y u w') : w = w' := by
  obtain ⟨e, he, he1, rfl⟩ := h
  obtain ⟨e', he', he1', rfl⟩ := h'
  exact profiniteIntHom_ext_of_continuous e e' he he' (he1.trans he1'.symm) _

theorem profinitePow_mem_procyclic {y w : F} {u : ProfiniteInt₂} (h : PwA y u w) : w ∈ Cyc y := by
  obtain ⟨e, he, rfl, rfl⟩ := h
  exact profiniteIntHom_mem_procyclic e he _

theorem profinitePow_map (φ : F →* F') (hφ : Continuous φ) {y w : F} {u : ProfiniteInt₂} (h : PwA y u w) :
    PwA (φ y) u (φ w) := by
  obtain ⟨e, he, rfl, rfl⟩ := h
  exact ⟨φ.comp e, hφ.comp he, rfl, rfl⟩

theorem profinitePow_conj (s : F) {y w : F} {u : ProfiniteInt₂} (h : PwA y u w) : PwA (s * y * s⁻¹) u (s * w * s⁻¹) :=
  profinitePow_map (MulAut.conj s).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const) h

theorem profinitePow_trans [T2Space F] {y w v : F} {u u' : ProfiniteInt₂} (h : PwA y u w) (h' : PwA w u' v) :
    PwA y (u * u') v := by
  obtain ⟨e, he, rfl, rfl⟩ := h
  refine ⟨e, he, rfl, profinitePow_unique ⟨e.comp (profiniteIntMulLeft u), he.comp (profiniteIntMulLeft_cont u), ?_, rfl⟩ h'⟩
  change e (Multiplicative.ofAdd (u * 1)) = _
  rw [mul_one]

theorem eq_of_profinitePow_one {y w : F} (h : PwA y 1 w) : w = y := by
  obtain ⟨e, -, rfl, rfl⟩ := h
  rfl

theorem profinitePow_one_self_of_profinitePow {y w : F} {u : ProfiniteInt₂} (h : PwA y u w) : PwA y 1 y := by
  obtain ⟨e, he, rfl, -⟩ := h
  exact ⟨e, he, rfl, rfl⟩

theorem profinitePow_add [T2Space F] {y w w' : F} {u u' : ProfiniteInt₂} (h : PwA y u w) (h' : PwA y u' w') :
    PwA y (u + u') (w * w') := by
  obtain ⟨e, he, rfl, rfl⟩ := h
  have : e (Multiplicative.ofAdd u') = w' := profinitePow_unique ⟨e, he, rfl, rfl⟩ h'
  exact ⟨e, he, rfl, by rw [ofAdd_add, map_mul, this]⟩

theorem profinitePow_neg {y w : F} {u : ProfiniteInt₂} (h : PwA y u w) : PwA y (-u) w⁻¹ := by
  obtain ⟨e, he, rfl, rfl⟩ := h
  exact ⟨e, he, rfl, by rw [ofAdd_neg, map_inv]⟩

theorem exists_profinitePow_profinitePow_mul {y w : F} {u : ProfiniteInt₂} (a b : ProfiniteInt₂) (h : PwA y u w) :
    ∃ v v' : F, PwA y a v ∧ PwA v b v' ∧ PwA y (a * b) v' := by
  obtain ⟨e, he, rfl, -⟩ := h
  refine ⟨_, _, ⟨e, he, rfl, rfl⟩, ⟨e.comp (profiniteIntMulLeft a), he.comp (profiniteIntMulLeft_cont a), ?_, rfl⟩, e, he, rfl, rfl⟩
  change e (Multiplicative.ofAdd (a * 1)) = _
  rw [mul_one]

theorem profinitePow_inv_base [T2Space F] {y w : F} {u : ProfiniteInt₂} (h : PwA y u w) : PwA y⁻¹ u w⁻¹ := by
  obtain ⟨v, v', h1, h2, h3⟩ := exists_profinitePow_profinitePow_mul (-1) u h
  rw [profinitePow_unique h1 (profinitePow_neg (profinitePow_one_self_of_profinitePow h))] at h2
  rw [neg_one_mul] at h3
  rwa [profinitePow_unique h3 (profinitePow_neg h)] at h2

theorem profinitePow_unit_symm [T2Space F] {y w : F} {u : ProfiniteInt₂ˣ} (h : PwA y u w) : PwA w (u⁻¹ : ProfiniteInt₂ˣ) y := by
  obtain ⟨v, v', h1, h2, h3⟩ := exists_profinitePow_profinitePow_mul (u : ProfiniteInt₂) (u⁻¹ : ProfiniteInt₂ˣ) h
  rw [Units.mul_inv] at h3
  rwa [profinitePow_unique h1 h, eq_of_profinitePow_one h3] at h2

theorem procyclic_eq_of_profinitePow_unit [T2Space F] {y w : F} {u : ProfiniteInt₂ˣ} (h : PwA y u w) : Cyc w = Cyc y :=
  le_antisymm (grp_le_of_mem (profinitePow_mem_procyclic h)) (grp_le_of_mem (profinitePow_mem_procyclic (profinitePow_unit_symm h)))

theorem eq_pow_of_profinitePow_natCast [T2Space F] {y w : F} {c : ℕ} (h : PwA y c w) : w = y ^ c := by
  obtain ⟨e, -, rfl, rfl⟩ := h
  exact profiniteIntHom_natCast e c

theorem eq_one_of_profinitePow_zero {y w : F} (h : PwA y 0 w) : w = 1 := by
  obtain ⟨e, -, -, rfl⟩ := h
  exact map_one e

section
variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
theorem profinitePow_natCast (y : F) (c : ℕ) : PwA y c (y ^ c) := by
  obtain ⟨w, h⟩ := exists_profinitePow y c
  exact eq_pow_of_profinitePow_natCast h ▸ h

theorem profinitePow_one_self (y : F) : PwA y 1 y := by
  obtain ⟨w, h⟩ := exists_profinitePow y 1
  exact profinitePow_one_self_of_profinitePow h

theorem exists_unit_profinitePow_of_procyclic_eq {y w : F} (hy : ProfinitePowInjective y) (h : Cyc w = Cyc y) : ∃ u : ProfiniteInt₂ˣ, PwA y u w := by
  obtain ⟨a, ha⟩ := exists_profinitePow_of_mem_procyclic (h ▸ grp_self w : w ∈ Cyc y)
  obtain ⟨b, hb⟩ := exists_profinitePow_of_mem_procyclic (h.symm ▸ grp_self y : y ∈ Cyc w)
  exact ⟨Units.mkOfMulEqOne a b (hy _ _ _ (profinitePow_trans ha hb) (profinitePow_one_self_of_profinitePow ha)), ha⟩

theorem profinitePow_iff_isLevelwisePow {y w : F} {u : ProfiniteInt₂} : PwA y u w ↔ isLevelwisePow y u w := by
  obtain ⟨e, he, h1, h2⟩ := exists_profiniteIntHom_isLevelwisePow y
  exact ⟨fun h => profinitePow_unique ⟨e, he, h1, rfl⟩ h ▸ h2 u, fun h => ⟨e, he, h1, profinitePowerRel_unique (h2 u) h⟩⟩

theorem map_profinitePow_eq_pow_residue {P : Type} [Group P] (ψ : F →* P) (hψ : IsLocallyConstant ψ) {y w : F} {u : ProfiniteInt₂} (h : PwA y u w)
    (m : ℕ+) (hm : ψ y ^ (m : ℕ) = 1) : ψ w = ψ y ^ ex u m := by
  have := profinitePow_iff_isLevelwisePow.1 h ψ.ker m inferInstance (hψ.isOpen_fiber 1) (by rw [MonoidHom.mem_ker, map_pow, hm])
  rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, map_pow] at this
end

theorem ne_one_of_ful_of_pwA {y : F} (hy : ProfinitePowInjective y) {w : F} {u : ProfiniteInt₂} (h : PwA y u w) (hu : u ≠ 0) : w ≠ 1 := by
  rintro rfl
  obtain ⟨e, he, h1, h2⟩ := h
  exact hu (hy _ _ _ ⟨e, he, h1, h2⟩ ⟨e, he, h1, map_one e⟩)

theorem padicPowers_holds₂ : PadicPowers := fun _ _ _ _ _ _ _ y =>
  ⟨fun u => (exists_profinitePow y u).elim fun w h => ⟨w, h, fun _ h' => profinitePow_unique h' h⟩,
    fun _ => ⟨exists_profinitePow_of_mem_procyclic, fun ⟨_, h⟩ => profinitePow_mem_procyclic h⟩, fun _ _ => profinitePow_iff_isLevelwisePow⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
