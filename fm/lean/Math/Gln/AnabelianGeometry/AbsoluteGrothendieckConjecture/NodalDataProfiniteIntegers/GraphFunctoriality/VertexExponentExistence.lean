import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.RigidGraphFlags
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.ExponentUniqueness

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups yG)
noncomputable section
variable {R : Type} [CommRing R] {F : Type} [Group F]

theorem st_add_conj {K : Subgroup F} {l : F → R} (hl : ∀ a ∈ K, ∀ b ∈ K, l (a * b) = l a + l b)
    {d a : F} (hd : d ∈ K) (ha : a ∈ K) : l (d⁻¹ * a * d) = l a := by
  have h1 := hl _ hd _ (mul_mem (mul_mem (inv_mem hd) ha) hd)
  have h2 := hl _ ha _ hd
  rw [show d * (d⁻¹ * a * d) = a * d by group, h2] at h1
  linear_combination -h1

theorem sum_additive_eq_zero_of_surface_relation {K : Subgroup F} {g n : ℕ} {α β : Fin g → K} {z : Fin n → K} (h : rel α β z = 1)
    {l : F → R} (hl : ∀ a ∈ K, ∀ b ∈ K, l (a * b) = l a + l b) : ∑ j : Fin n, l (z j) = 0 := by
  let L : K →* Multiplicative R := MonoidHom.mk' (fun a => Multiplicative.ofAdd (l a))
    (fun a b => by rw [← ofAdd_add]; exact congrArg _ (hl _ a.2 _ b.2))
  have h1 := congrArg (fun w => Multiplicative.toAdd (L w)) h
  simp only [ProPTreeDecomposition.DoubleActionExtension.map_surface_relator₂, ProPTreeDecomposition.VertexGroupAction.toAdd_rel_eq_sum, map_one, toAdd_one] at h1
  exact h1

theorem st_sum_ev {J : Type} [DecidableEq J] {P : J → Prop} {m : ℕ} (ev : Fin m ≃ {b : J // P b}) {b1 : J}
    (h : P b1) (g : J → R) : ∑ j : Fin m, (if (ev j).1 = b1 then g (ev j).1 else 0) = g b1 := by
  rw [Finset.sum_eq_single (ev.symm ⟨b1, h⟩)]
  · simp
  · intro j _ hj
    exact if_neg fun e => hj (ev.eq_symm_apply.2 (Subtype.ext e))
  · simp

variable [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem st_ell {K : Subgroup F} (hK : IsClosed (K : Set F)) {g n : ℕ} {α β : Fin g → K} {z : Fin n → K}
    (hM : PreAll α β z) (m : ℕ+) (v : Fin n → ZMod (m : ℕ)) (hv : ∑ j : Fin n, v j = 0) :
    ∃ l : F → ZMod (m : ℕ), (∀ a ∈ K, ∀ b ∈ K, l (a * b) = l a + l b) ∧
      (∀ y ∈ K, ∀ (μ : ProfiniteInt₂) (w : F), PwA y μ w → l w = profiniteIntToZMod m μ * l y) ∧ ∀ j : Fin n, l (z j) = v j := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  obtain ⟨L, ⟨hL, -, -, hx⟩, -⟩ := hM.2 (Multiplicative (ZMod (m : ℕ)))
    (fun _ => 1) (fun _ => 1) (fun b => Multiplicative.ofAdd (v b)) (by
      apply Multiplicative.toAdd.injective
      rw [ProPTreeDecomposition.VertexGroupAction.toAdd_rel_eq_sum]
      simpa using hv)
  refine ⟨fun a => if h : a ∈ K then Multiplicative.toAdd (L ⟨a, h⟩) else 0, fun a ha b hb => ?_, ?_,
    fun j => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb)]
    rw [← toAdd_mul, ← map_mul]
    rfl
  · intro y hy μ w h
    obtain ⟨w0, h0⟩ := exists_profinitePow (⟨y, hy⟩ : K) μ
    obtain rfl : (w0 : F) = w := profinitePow_unique (profinitePow_map K.subtype continuous_subtype_val h0) h
    have h1 := map_profinitePow_eq_pow_residue L hL h0 m (Multiplicative.toAdd.injective (by simp))
    simp only [dif_pos hy, dif_pos w0.2]
    rw [← ex_cast, ← nsmul_eq_mul, ← toAdd_pow]
    exact congrArg Multiplicative.toAdd h1
  · simp only [dif_pos (z j).2]
    exact congrArg Multiplicative.toAdd (hx j)

theorem exists_unit_exponent_at_vertex {k n : ℕ} {G : CuspidalGraphOfGroups F k n} {x : Fin n → F} (hS : HasHyperbolicVertexGroups G x) (hR : IsRigidProfiniteGraph G) {b : GraphFlag k n}
    {v : Fin (G.r + 1)} (hb : G.vx b = v) : ∃ u : ProfiniteInt₂ˣ, ∀ j : Fin (G.nv v), PwA (G.y (G.ev v j).1) u (G.z v j) := by
  obtain ⟨h1, -, -, h2⟩ := hS.1 v
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 h1.isCompact
  obtain ⟨a, ha⟩ := exists_profinitePow_of_mem_procyclic (h2 ▸ grp_self _ : (G.z v : Fin (G.nv v) → G.D v) ∈ Cyc (yG G v))
  obtain ⟨c, hc⟩ := exists_profinitePow_of_mem_procyclic (h2 ▸ grp_self _ : (yG G v : Fin (G.nv v) → G.D v) ∈ Cyc (G.z v))
  have pr : ∀ (j : Fin (G.nv v)) {s t : Fin (G.nv v) → G.D v} {u : ProfiniteInt₂}, PwA s u t → PwA (s j : F) u (t j) :=
    fun j _ _ _ h => profinitePow_map ((G.D v).subtype.comp (Pi.evalMonoidHom (fun _ => G.D v) j))
      (continuous_subtype_val.comp (continuous_apply j)) h
  have h3 := pr ((G.ev v).symm ⟨b, hb⟩) (profinitePow_trans ha hc)
  exact ⟨Units.mkOfMulEqOne a c (hR.2.2.2.2.2 _ _ _ _ h3 (profinitePow_one_self_of_profinitePow h3)), fun j => pr j ha⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
