import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.LocallyConstantFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.ExtensionFunctoriality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ MulAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]

theorem markSys_noncommutative [TotallyDisconnectedSpace F] (hp : p ≠ 2) (hP : ProP p F) {g n : ℕ} {α β : Fin g → F}
    {x : Fin n → F} (hM : MarkSys p α β x) (hc : ∀ u v : F, u * v = v * u) : False := by
  obtain ⟨hmax, -, hmal⟩ := cuspDifferenceLowersWeight_holds₂ p hp F g n α β x hP hM
  have hall : ∀ (j : Fin n) (s : F), s ∈ Cyc (x j) := fun j s =>
    (hmal j j s (x j) (hmax j).1 (grp_self _) (by rw [hc s, mul_inv_cancel_right]; exact grp_self _)).2
  obtain _ | _ | n := n
  · exact absurd hM.1 (by norm_num)
  · have e : (fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹) = fun _ => (1 : F) :=
      funext fun i => by rw [hc (α i) (β i)]; group
    have h := hM.2.2.1
    simp only [rel] at h
    rw [e, List.ofFn_const, List.prod_replicate, one_pow, one_mul] at h
    apply (hmax 0).1
    simpa using h
  · have h := (hmal 0 1 1 (x 0) (hmax 0).1 (grp_self _) (hall 1 _)).1
    exact absurd (congrArg Fin.val h) (by simp)

omit [CompactSpace F] [T2Space F] in
theorem pt_conj_mem (s : F) {a b : F} (h : a ∈ Cyc b) : s * a * s⁻¹ ∈ Cyc (s * b * s⁻¹) :=
  grp_map_mem (MulAut.conj s).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const) h

theorem pt_max_conj (s : F) {c : F} (h : MaxCyc c) : MaxCyc (s * c * s⁻¹) :=
  as_max (MulAut.conj s) ((continuous_const.mul continuous_id).mul continuous_const) h

omit [CompactSpace F] in
theorem pt_cyc_eq
    (hmal : ∀ c s d : F, MaxCyc c → d ≠ 1 → d ∈ Cyc c → s * d * s⁻¹ ∈ Cyc c → s ∈ Cyc c)
    {a b d : F} (ha : MaxCyc a) (hb : MaxCyc b) (hd : d ≠ 1) (hda : d ∈ Cyc a) (hdb : d ∈ Cyc b) :
    Cyc a = Cyc b := by
  have hab : Cyc a ≤ Cyc b := fun s hs =>
    hmal b s d hb hd hdb (by rw [grp_cyc_comm hs hda, mul_inv_cancel_right]; exact hdb)
  exact le_antisymm hab (ha.2 b hab)

omit [CompactSpace F] [T2Space F] in
theorem pt_fix_edge {k : ℕ} {c : Fin k → F} {d g : F} {e : Fin k}
    (h : d • (⟨e, (g : F ⧸ Cyc (c e))⟩ : procyclicCosetSpace c) = ⟨e, (g : F ⧸ Cyc (c e))⟩) : g⁻¹ * d * g⁻¹⁻¹ ∈ Cyc (c e) := by
  have h1 : (⟨e, ((d * g : F) : F ⧸ Cyc (c e))⟩ : procyclicCosetSpace c) = ⟨e, (g : F ⧸ Cyc (c e))⟩ := h
  have h2 := QuotientGroup.eq.1 (sigma_mk_injective h1).symm
  rwa [inv_inv, mul_assoc]

theorem pt_one_edge
    (hmal : ∀ c s d : F, MaxCyc c → d ≠ 1 → d ∈ Cyc c → s * d * s⁻¹ ∈ Cyc c → s ∈ Cyc c)
    {k : ℕ} {c : Fin k → F} (hmax : ∀ e, MaxCyc (c e)) (hnc : ∀ e e', e ≠ e' → ¬ ConjCyc (c e) (c e'))
    {d : F} {e : Fin k} (hd : d ≠ 1) (hde : d ∈ Cyc (c e)) (z : procyclicCosetSpace c) (hz : d • z = z) : z = baseEdge c e := by
  obtain ⟨e', y⟩ := z
  induction y using QuotientGroup.induction_on with | _ g => ?_
  have h1 := pt_fix_edge hz
  have hd' : g⁻¹ * d * g⁻¹⁻¹ ≠ 1 := fun h => hd (conj_eq_one_iff.1 h)
  have h2 := pt_cyc_eq hmal (hmax e') (pt_max_conj g⁻¹ (hmax e)) hd' h1 (pt_conj_mem g⁻¹ hde)
  obtain rfl : e = e' := by_contra fun hne => hnc e e' hne ⟨g⁻¹, h2⟩
  have h3 := hmal (c e) g⁻¹ d (hmax e) hd hde h1
  have h4 : (g : F ⧸ Cyc (c e)) = ((1 : F) : F ⧸ Cyc (c e)) := QuotientGroup.eq.2 (by rwa [mul_one])
  rw [h4]
  rfl

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
