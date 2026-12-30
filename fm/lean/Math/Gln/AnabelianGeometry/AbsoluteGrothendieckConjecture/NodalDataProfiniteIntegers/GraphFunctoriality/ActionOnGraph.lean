import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.ConstantExponent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.FlagAction

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups Legs E1 as_C as_C0 conjNormal_ker_eq_conj as_C_mul as_C_inv)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (MkAll)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups Perm Onto)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} [CompactSpace π.ker] {k n : ℕ}
  {G : CuspidalGraphOfGroups π.ker k n} {x : Fin n → π.ker}

theorem conjNormal_marked_cyclotomic (hM : MkAll p π x) (e : E) : MkA x x (MulAut.conjNormal e) (profiniteCyclotomicUnit (π e : padicAbsGaloisGroup p) : ProfiniteInt₂ˣ) := by
  intro j
  obtain ⟨f, hf⟩ := hM e j
  refine ⟨f⁻¹, profinitePow_iff_isLevelwisePow.2 fun N m hN ho hm => ?_⟩
  have := N.quotient_finite_of_isOpen ho
  let M : ℕ+ := ⟨N.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩
  have h1 := hf N hN ho (ex (chA p (π e : padicAbsGaloisGroup p)) (m * M)) fun ζ hζ => profiniteCyclotomicChar_spec _ (m * M) ζ (by
    rw [PNat.mul_coe, mul_comm, pow_mul]
    exact (congrArg (· ^ (m : ℕ)) hζ).trans (one_pow _))
  have h2 := mul_mem h1 (pow_mul_inv_pow_mem_of_modEq hN hm (profiniteInt_residue_modEq_of_dvd (chA p (π e : padicAbsGaloisGroup p)) (m' := m * M) ⟨M, PNat.mul_coe _ _⟩))
  rwa [mul_assoc, inv_mul_cancel_left, ← inv_inv f, inv_inv f⁻¹] at h2

theorem st_onto (e : E) {f a b : π.ker} (h : Onto (MulAut.conjNormal e) f (Cyc a) (Cyc b)) :
    ConjCyc b (MulAut.conjNormal e a) := by
  refine ⟨f, le_antisymm (grp_le_of_mem ?_) (grp_le_of_mem ?_)⟩
  · simpa [mul_assoc] using conj_mem_cyc_conj_of_mem₂ f ((h a).1 (grp_self a))
  · have h1 := (h ((MulAut.conjNormal e).symm (f * b * f⁻¹))).2 (by
      rw [MulEquiv.apply_symm_apply]; simpa [mul_assoc] using grp_self b)
    have h2 := grp_map_mem ((MulAut.conjNormal e : MulAut π.ker) : π.ker →* π.ker) (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π e) h1
    simpa only [MonoidHom.coe_coe, MulEquiv.apply_symm_apply] using h2

theorem st_cc_back (e : E) {a b : π.ker} (h : ConjCyc a (MulAut.conjNormal e⁻¹ b)) :
    ConjCyc b (MulAut.conjNormal e a) := by
  have h2 := conjCyc_map ((MulAut.conjNormal e : MulAut π.ker) : π.ker →* π.ker) (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π e) h
  exact conjCyc_symm₂ (by simpa using h2)

theorem st_half (hM : MkAll p π x) (hS : HasHyperbolicVertexGroups G x) (hR : IsRigidProfiniteGraph G)
    (hP : Perm π G.vx G.D fun b : GraphFlag k n => Cyc (G.y b)) (e : E) (i : Fin k) :
    ∃ i' : Fin k, ConjCyc (G.c i') (MulAut.conjNormal e (G.c i)) := by
  obtain ⟨⟨i', s⟩ | j, f, -, h⟩ := hP e (Sum.inl (i, true))
  · exact ⟨i', conjCyc_trans (st_cc_edge hS i' s) (st_onto e h)⟩
  · have h1 := conjCyc_trans (conjCyc_symm₂ (st_onto e h))
      (st_cc_leg hS hS (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π e) (conjNormal_marked_cyclotomic hM e) j)
    have h2 := conjCyc_map ((MulAut.conjNormal e⁻¹ : MulAut π.ker) : π.ker →* π.ker) (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π _) h1
    obtain ⟨t, ht⟩ : ConjCyc (G.c i) (G.y (Sum.inr j)) := by simpa [CuspidalGraphOfGroups.c] using h2
    refine (st_leg_edge hS hR j i (f := t) ?_).elim
    simpa [mul_assoc] using conj_mem_cyc_conj_of_mem₂ t⁻¹ (ht ▸ grp_self _ : G.y (Sum.inr j) ∈ Cyc (t * G.c i * t⁻¹))

theorem st_act (hn : 1 ≤ n) (hM : MkAll p π x) (hS : HasHyperbolicVertexGroups G x) (hR : IsRigidProfiniteGraph G) (hC : G.Conn p)
    (hnv : ∀ v : Fin (G.r + 1), 1 ≤ G.nv v) (hP : Perm π G.vx G.D fun b : GraphFlag k n => Cyc (G.y b)) (e : E) :
    ∃ I : CuspidalGraphOfGroups.Iso G G, Legs I ∧ PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) (chF π e) I := by
  have hv : ∀ (e : E) (v : Fin (G.r + 1)), ∃ (w : Fin (G.r + 1)) (f : π.ker), ∀ d ∈ G.D v,
      f⁻¹ * MulAut.conjNormal e d * f ∈ G.D w := fun e v => by
    obtain ⟨b, rfl⟩ := G.ev v ⟨0, hnv v⟩
    obtain ⟨b', f, h, -⟩ := hP e b
    exact ⟨_, f, fun d hd => (h d).1 hd⟩
  refine st_core (u := profiniteCyclotomicUnit (π e : padicAbsGaloisGroup p)) hn hS hS hR hR hC hnv (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π e) (conjNormal_marked_cyclotomic hM e)
    (st_half hM hS hR hP e) (fun i => (st_half hM hS hR hP e⁻¹ i).imp fun _ h => st_cc_back e h) (hv e) fun w => ?_
  have h := hv e⁻¹ w
  rw [map_inv] at h
  exact h

theorem st_C_nat {e : E} {u : ProfiniteInt₂ˣ} {I : CuspidalGraphOfGroups.Iso G G} (h : PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) u I) (b : GraphFlag k n) :
    as_C G e b (I.τ b) := by
  obtain ⟨f, h1, h2⟩ := h
  obtain ⟨d, hd, h3⟩ := h2 b
  have key : ∀ w : π.ker, MulAut.conjNormal (((f (G.vx b) * d : π.ker) : E)⁻¹ * e) w =
      (f (G.vx b) * d)⁻¹ * MulAut.conjNormal e w * (f (G.vx b) * d) := fun w => by
    rw [map_mul, MulAut.mul_apply, ← Subgroup.coe_inv, conjNormal_ker_eq_conj, inv_inv]
  refine ⟨((f (G.vx b) * d : π.ker) : E)⁻¹ * e, ?_, fun w => ?_, ?_⟩
  · rw [map_mul, map_inv, (f (G.vx b) * d).2, inv_one, one_mul]
  · rw [key, h1, I.hvx, show (f (G.vx b) * d)⁻¹ * MulAut.conjNormal e w * (f (G.vx b) * d) =
      d⁻¹ * ((f (G.vx b))⁻¹ * MulAut.conjNormal e w * f (G.vx b)) * d by group,
      Subgroup.mul_mem_cancel_right _ hd, Subgroup.mul_mem_cancel_left _ (inv_mem hd)]
  · rw [key]
    exact procyclic_eq_of_profinitePow_unit h3

theorem st_C_one (hR : IsRigidProfiniteGraph G) {b b' : GraphFlag k n} (h : as_C G 1 b b') : b = b' := by
  obtain ⟨a, ha, h1, h2⟩ := h
  let f : π.ker := ⟨a, by rw [MonoidHom.mem_ker, ha, map_one]⟩
  obtain ⟨hv, hf⟩ := hR.1 (G.vx b) (G.vx b') f⁻¹ fun d hd => by
    rw [inv_inv]; exact (h1 d).1 hd
  rw [← hv] at hf
  exact (st_flag hR hv.symm hf (by rw [inv_inv, ← h2]; exact grp_self _)).1.symm

theorem st_C_uniq (hR : IsRigidProfiniteGraph G) {e : E} {b b' b'' : GraphFlag k n} (h : as_C G e b b') (h' : as_C G e b b'') : b' = b'' :=
  st_C_one hR (mul_inv_cancel e ▸ as_C_mul (as_C_inv h) h')

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
