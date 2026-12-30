import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyAssembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem map_mem_procyclic_of_map_generator_mem {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (k : Q →* Q) (h : Continuous k) {x y z : Q} (hx : k x ∈ Cyc y) (hz : z ∈ Cyc x) : k z ∈ Cyc y :=
  (Subgroup.topologicalClosure_minimal _ (t := (Cyc y).comap k) (by rwa [Subgroup.zpowers_le]) ((Subgroup.isClosed_topologicalClosure _).preimage h)) hz
theorem markParam_mem_procyclic_mark {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p) (c) (v : ℤ_[p]) : M.u c (.ofAdd v) ∈ Cyc (M.x c) := by
  refine PadicInt.denseRange_intCast.induction_on (p := fun v => M.u c (.ofAdd v) ∈ Cyc (M.x c)) v
    ((Subgroup.isClosed_topologicalClosure _).preimage ((M.lop c).1.comp continuous_ofAdd)) fun n => Subgroup.le_topologicalClosure _ ⟨n, ?_⟩
  rw [← (M.lop c).2, ← zsmul_one, ofAdd_zsmul, map_zpow]
theorem map_mem_sUnion_In_of_By {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p) {k v τ} (h : M.RaisesMarksToPower k v τ) : ∀ z ∈ ⋃₀ In M.x, k z ∈ ⋃₀ In M.x := by
  rintro z ⟨S, rfl | ⟨c, q, rfl⟩, hz⟩
  · exact ⟨{1}, .inl rfl, by rw [show z = 1 from hz, map_one]; rfl⟩
  refine ⟨_, .inr ⟨c, k q * τ c, rfl⟩, map_mem_procyclic_of_map_generator_mem k.toMonoidHom h.1 ?_ hz⟩
  have := map_mem_procyclic_of_map_generator_mem (MulAut.conj (k q * τ c)).toMonoidHom (by show Continuous fun y => k q * τ c * y * (k q * τ c)⁻¹; fun_prop)
    (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)) (markParam_mem_procyclic_mark M c v)
  have e : k.toMonoidHom (q * M.x c * q⁻¹) = (MulAut.conj (k q * τ c)).toMonoidHom (M.u c (.ofAdd v)) := by simp [h.2 c, mul_assoc]
  rw [e]
  exact this
theorem geometricOfCurveFibre_of_inputs (cn : DoubleOfMapProperties) (ls : ClosedGroupLawOverCoverings) : GeometricOfCurveFibre := by
  rintro p _ M Z E _ _ _ _ _ j κ m ⟨jc, ji, mc, hκ, mj, hc, su, cm⟩ W x ⟨k, fk, h⟩
  have : CharZero W.Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) W.Ω).injective
  obtain ⟨sF, law⟩ := ls p _ Z W x
  have p1 : ∀ d, W.π (Z.j d) = 1 := fun d => W.con.2.2.ge ⟨d, rfl⟩
  have sπ : Function.Surjective (W.π.comp m) := fun s => by
    obtain ⟨z, rfl⟩ := W.con.2.1 s
    obtain ⟨d, e, rfl⟩ := su z
    exact ⟨e, by rw [map_mul, p1, one_mul]; rfl⟩
  have hk : (W.π.comp m).ker = j.range := by rw [← MonoidHom.comap_ker, W.con.2.2, cm]
  have sK : IsSubPadic p ℚ_[p] := ⟨ℚ_[p], _, _, IntermediateField.fg_of_noetherian ⊤, ⟨RingHom.id _⟩⟩
  refine TowerLevels₃.levelsCore_holds p W.Ω M.Q M.Y.odd (emb p W.Ω W.F sF).1 W.F E j _ κ sF ⟨jc, ji, W.con.1.comp mc, by rw [MonoidHom.range_eq_top.2 sπ]; exact isOpen_univ, hk, hκ⟩
    {p} _ ℚ_[p] (Qb p) _ _ rfl sK law ?_ (fun e => let ⟨_, _, _, b, _⟩ := hc e; map_mem_sUnion_In_of_By M b) ⟨k, fk, ?_⟩ sπ
  · rintro _ ⟨y, mv⟩ ⟨e, rfl⟩
    have r : Z.pr (m e) = 1 := AlgEquiv.ext fun c => by
      have := mv (algebraMap _ _ c) (algebraMap _ _ (Z.pr (m e) c)) (W.pr _ c).symm
      rw [y.commutes, y.commutes] at this
      exact this
    obtain ⟨d, hd⟩ := W.unr y _ ((W.de _ _).2 (by rw [r]; exact mv)) r
    obtain ⟨q, -, hq⟩ := (((cn p M).2 _ _).2 _ (hc e)).2.2.2.1 d hd
    have kj : κ (j q) = MulAut.conj q := MulEquiv.ext fun z => ji (by rw [hκ, MulAut.conj_apply, map_mul, map_mul, map_inv])
    have o : W.π.comp m (j q) = 1 := hk.ge ⟨q, rfl⟩
    exact ⟨(j q)⁻¹ * e, by rw [map_mul, map_inv, o, inv_one, one_mul], by rw [map_mul, map_inv, kj, hq, inv_mul_cancel]⟩
  · obtain ⟨Ω', _, _, _, N, C, θ, h, n, r⟩ := h
    refine ⟨Ω', _, _, inferInstance, N, C, θ, h, n, fun s σ c a ⟨e, b, d⟩ => r s σ c a ?_⟩
    have o : ⇑σ = Z.pr (m e) := funext fun z => (algebraMap (Qb p) W.Ω).injective ((b.2 z).symm.trans (W.pr _ z))
    exact ⟨e, (W.de _ _).2 (o ▸ b.1), o, d⟩
end ProPGrothendieck.MarkedSurfaceGroups
