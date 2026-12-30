import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] {π : E →* Γ} [CompactSpace π.ker] {k n : ℕ} {G : CuspidalGraphOfGroups π.ker k n}

def as_C0 (G : CuspidalGraphOfGroups π.ker k n) (a : E) (b b' : GraphFlag k n) : Prop :=
  (∀ d : π.ker, d ∈ G.D (G.vx b) ↔ MulAut.conjNormal a d ∈ G.D (G.vx b')) ∧
    Cyc (MulAut.conjNormal a (G.y b)) = Cyc (G.y b')
def as_C (G : CuspidalGraphOfGroups π.ker k n) (e : E) (b b' : GraphFlag k n) : Prop := ∃ a : E, π a = π e ∧ as_C0 G a b b'

theorem cyc_conjNormal_eq_of_cyc_eq (a : E) {y y' : π.ker} (h : Cyc y = Cyc y') :
    Cyc (MulAut.conjNormal a y) = Cyc (MulAut.conjNormal a y') :=
  cyc_map_eq_cyc_map ((MulAut.conjNormal a : MulAut π.ker) : π.ker →* π.ker) (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π a) h

theorem as_C0_mul {a a' : E} {b b' b'' : GraphFlag k n} (h : as_C0 G a b b') (h' : as_C0 G a' b' b'') :
    as_C0 G (a' * a) b b'' := by
  refine ⟨fun d => ?_, ?_⟩
  · rw [map_mul, MulAut.mul_apply, h.1, h'.1]
  · rw [map_mul, MulAut.mul_apply, cyc_conjNormal_eq_of_cyc_eq a' h.2, h'.2]

theorem as_C0_inv {a : E} {b b' : GraphFlag k n} (h : as_C0 G a b b') : as_C0 G a⁻¹ b' b := by
  refine ⟨fun d => ?_, ?_⟩
  · rw [h.1]; simp
  · rw [← cyc_conjNormal_eq_of_cyc_eq a⁻¹ h.2]; simp

theorem as_C_mul {a a' : E} {b b' b'' : GraphFlag k n} (h : as_C G a b b') (h' : as_C G a' b' b'') :
    as_C G (a' * a) b b'' := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  exact ⟨c' * c, by rw [map_mul, map_mul, hc, hc'], as_C0_mul h h'⟩

theorem as_C_inv {a : E} {b b' : GraphFlag k n} (h : as_C G a b b') : as_C G a⁻¹ b' b := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c⁻¹, by rw [map_inv, map_inv, hc], as_C0_inv h⟩

theorem as_C0_self (a : E) (b : GraphFlag k n) :
    as_C0 G a b b ↔ a ∈ ExtensionNormaliser π (G.D (G.vx b)) ⊓ ExtensionNormaliser π (Cyc (G.y b)) := by
  rw [Subgroup.mem_inf, as_NE, as_NE_cyc]
  rfl

theorem as_E1 (e : E) : e ∈ E1 G ↔ ∀ b : GraphFlag k n, as_C G e b b := by
  unfold E1
  rw [Subgroup.mem_iInf]
  refine forall_congr' fun b => ?_
  rw [← Subgroup.comap_map_eq]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, h, (as_C0_self a b).2 ha⟩, fun ⟨a, h, ha⟩ => ⟨a, (as_C0_self a b).1 ha, h⟩⟩

theorem as_E1_sat {e a : E} (h : π a = π e) (he : e ∈ E1 G) : a ∈ E1 G :=
  (as_E1 a).2 fun b => by
    obtain ⟨c, hc, h1⟩ := (as_E1 e).1 he b
    exact ⟨c, hc.trans h.symm, h1⟩

theorem conjNormal_ker_eq_conj (f d : π.ker) : MulAut.conjNormal (f : E) d = f * d * f⁻¹ := rfl

theorem as_C_nat {e : E} {u : ℤ_[p]ˣ} {I : CuspidalGraphOfGroups.Iso G G} (h : G.NatBy p G (MulAut.conjNormal e) u I) (b : GraphFlag k n) :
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
    exact cyc_eq_of_padicPower_unit h3

variable [TotallyDisconnectedSpace E] {x : Fin n → π.ker}

theorem as_C_one (hp : p ≠ 2) (hP : ProP p π.ker) (hS : G.Str p x) (hR : G.Rig) {b b' : GraphFlag k n}
    (h : as_C G 1 b b') : b = b' := by
  obtain ⟨a, ha, h1, h2⟩ := h
  let f : π.ker := ⟨a, by rw [MonoidHom.mem_ker, ha, map_one]⟩
  obtain ⟨hv, hf⟩ := hR.1 (G.vx b) (G.vx b') f⁻¹ fun d hd => by
    rw [inv_inv]; exact (h1 d).1 hd
  rw [← hv] at hf
  exact as_flag hp hP hS hv.symm (inv_mem_iff.1 hf) h2

theorem as_C_uniq (hp : p ≠ 2) (hP : ProP p π.ker) (hS : G.Str p x) (hR : G.Rig) {e : E} {b b' b'' : GraphFlag k n}
    (h : as_C G e b b') (h' : as_C G e b b'') : b' = b'' :=
  as_C_one hp hP hS hR (mul_inv_cancel e ▸ as_C_mul (as_C_inv h) h')

theorem as_E1_normal (T : E → GraphFlag k n → GraphFlag k n) (hT : ∀ (e : E) (b : GraphFlag k n), as_C G e b (T e b)) :
    (E1 G).Normal := by
  refine ⟨fun e he a => (as_E1 _).2 fun b => ?_⟩
  have h1 := as_C_inv (hT a⁻¹ b)
  rw [inv_inv] at h1
  rw [mul_assoc]
  exact as_C_mul (as_C_mul (hT a⁻¹ b) ((as_E1 e).1 he _)) h1

theorem as_E1_open [CompactSpace E] (hπ : Continuous π) (hcl : ∀ v, IsClosed (G.D v : Set π.ker))
    (T : E → GraphFlag k n → GraphFlag k n) (hT : ∀ (e : E) (b : GraphFlag k n), as_C G e b (T e b)) : IsOpen (E1 G : Set E) := by
  have h1 : IsClosed (E1 G : Set E) := by
    unfold E1
    rw [Subgroup.coe_iInf]
    refine isClosed_iInter fun b => ?_
    rw [← Subgroup.comap_map_eq, Subgroup.coe_comap, Subgroup.coe_map]
    exact ((((as_NE_closed _ (hcl _)).inter (as_NE_closed _
      (Subgroup.isClosed_topologicalClosure _))).isCompact.image hπ).isClosed).preimage hπ
  have : Finite (E ⧸ E1 G) := by
    refine Finite.of_injective (fun q : E ⧸ E1 G => T q.out) fun q q' h => ?_
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ((as_E1 _).2 fun b => ?_)
    have h2 := hT q'.out b
    rw [← show T q.out = T q'.out from h] at h2
    exact as_C_mul h2 (as_C_inv (hT q.out b))
  have : (E1 G).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ h1

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
