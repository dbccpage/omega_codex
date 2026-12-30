import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.GroupTheory.EquivalentForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Double.MaximalProcyclicSubgroups

namespace AbsoluteGrothendieck.SmoothCurveNoNode.ProcyclicGroupTheory
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SmoothCurveNoNode AbsoluteGrothendieck.ProPTreeDecomposition
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {A' : Type} [Group A'] [TopologicalSpace A'] [IsTopologicalGroup A']

theorem map_mem_procyclic_map (f : A ≃* A') (hf : Continuous f) (hg : Continuous f.symm) {a b : A} (h : a ∈ Cyc b) :
    f a ∈ Cyc (f b) := by
  rw [procyclic_mulEquiv_eq_map f hf hg]; exact Subgroup.mem_map_of_mem _ h

theorem continuous_conj_and_symm (g : A) : Continuous (MulAut.conj g) ∧ Continuous (MulAut.conj g).symm :=
  ⟨by rw [show ⇑(MulAut.conj g) = fun x => g * x * g⁻¹ from funext fun x => MulAut.conj_apply g x]; fun_prop,
   by rw [show ⇑(MulAut.conj g).symm = fun x => g⁻¹ * x * g from funext fun x => MulAut.conj_symm_apply g x]; fun_prop⟩

theorem conj_mem_procyclic_conj (g : A) {a b : A} (h : a ∈ Cyc b) : g * a * g⁻¹ ∈ Cyc (g * b * g⁻¹) :=
  map_mem_procyclic_map (MulAut.conj g) (continuous_conj_and_symm g).1 (continuous_conj_and_symm g).2 h

theorem maxProcyclic_conj (g : A) {a : A} (h : MaxCyc a) : MaxCyc (g * a * g⁻¹) :=
  (maxProcyclic_map_iff (MulAut.conj g) (continuous_conj_and_symm g).1 (continuous_conj_and_symm g).2 a).2 h

theorem mul_comm_of_mem_procyclic [T2Space A] {g a b : A} (ha : a ∈ Cyc g) (hb : b ∈ Cyc g) : a * b = b * a := by
  letI : CommGroup (Cyc g) := (Subgroup.zpowers g).commGroupTopologicalClosure (fun x y => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 x.2
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 y.2
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← hk, ← hl]
    exact zpow_mul_comm g k l)
  exact congrArg Subtype.val (mul_comm (⟨a, ha⟩ : Cyc g) ⟨b, hb⟩)
end

section
variable {G : Type} [Group G] [TopologicalSpace G]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem continuous_mulAut_action_and_symm (ρ : G →* MulAut F) (hc : Continuous fun q : G × F => ρ q.1 q.2) (σ : G) :
    Continuous (ρ σ) ∧ Continuous (ρ σ).symm := by
  have h : ∀ σ : G, Continuous (ρ σ) := fun σ => hc.comp (continuous_const.prodMk continuous_id)
  refine ⟨h σ, ?_⟩
  have : ⇑(ρ σ).symm = ⇑(ρ σ⁻¹) := by rw [map_inv]; rfl
  rw [this]; exact h _

theorem mulAut_action_apply_apply (ρ : G →* MulAut F) (a b : G) (y : F) : ρ a (ρ b y) = ρ (a * b) y := by
  rw [map_mul, MulAut.mul_apply]

theorem mulAut_action_one_apply (ρ : G →* MulAut F) (y : F) : ρ 1 y = y := by
  rw [map_one, MulAut.one_apply]

def procyclicClassStabiliser (ρ : G →* MulAut F) (hc : Continuous fun q : G × F => ρ q.1 q.2) (c : F) : Subgroup G where
  carrier := {σ | ConjCyc c (ρ σ c)}
  one_mem' := by
    show ConjCyc c (ρ 1 c)
    rw [mulAut_action_one_apply]; exact conjProcyclic_refl c
  mul_mem' := fun {a b} (ha : ConjCyc c (ρ a c)) (hb : ConjCyc c (ρ b c)) => by
    show ConjCyc c (ρ (a * b) c)
    rw [← mulAut_action_apply_apply]
    have h := continuous_mulAut_action_and_symm ρ hc a
    exact conjProcyclic_trans ha ((conjProcyclic_map_iff (ρ a) h.1 h.2 _ _).2 hb)
  inv_mem' := fun {a} (ha : ConjCyc c (ρ a c)) => by
    show ConjCyc c (ρ a⁻¹ c)
    have h := continuous_mulAut_action_and_symm ρ hc a⁻¹
    have := (conjProcyclic_map_iff (ρ a⁻¹) h.1 h.2 _ _).2 ha
    rw [mulAut_action_apply_apply, inv_mul_cancel, mulAut_action_one_apply] at this
    exact conjProcyclic_symm this

variable [IsTopologicalGroup G] [CompactSpace F] [T2Space F]

theorem isOpen_procyclicClassStabiliser (ρ : G →* MulAut F) (hc : Continuous fun q : G × F => ρ q.1 q.2) (c : F)
    (S : Set F) (hSf : S.Finite) (hS : ∀ σ : G, ∃ z ∈ S, ConjCyc z (ρ σ c)) :
    IsOpen (procyclicClassStabiliser ρ hc c : Set G) := by
  choose z hzS hzc using hS
  have : Finite S := hSf.to_subtype
  have hfin : Finite (G ⧸ procyclicClassStabiliser ρ hc c) := by
    refine Finite.of_injective (fun q : G ⧸ procyclicClassStabiliser ρ hc c => (⟨z q.out, hzS _⟩ : S)) fun q q' h => ?_
    have h' : z q.out = z q'.out := congrArg Subtype.val h
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    have h3 : ConjCyc (ρ q.out c) (ρ q'.out c) :=
      conjProcyclic_trans (conjProcyclic_symm (hzc q.out)) (h' ▸ hzc q'.out)
    have hh := continuous_mulAut_action_and_symm ρ hc (q.out)⁻¹
    have := (conjProcyclic_map_iff (ρ (q.out)⁻¹) hh.1 hh.2 _ _).2 h3
    rw [mulAut_action_apply_apply, mulAut_action_apply_apply, inv_mul_cancel, mulAut_action_one_apply] at this
    exact this
  have hC : IsClosed (Cyc c : Set F) := Subgroup.isClosed_topologicalClosure _
  have hZ : IsClosed {q : G × F | q.2⁻¹ * ρ q.1 c * q.2 ∈ Cyc c ∧ ρ q.1⁻¹ (q.2 * c * q.2⁻¹) ∈ Cyc c} := by
    refine (hC.preimage ?_).inter (hC.preimage ?_)
    · exact (continuous_snd.inv.mul (hc.comp (continuous_fst.prodMk continuous_const))).mul continuous_snd
    · exact hc.comp (continuous_fst.inv.prodMk ((continuous_snd.mul continuous_const).mul continuous_snd.inv))
  have hE : (procyclicClassStabiliser ρ hc c : Set G) =
      Prod.fst '' {q : G × F | q.2⁻¹ * ρ q.1 c * q.2 ∈ Cyc c ∧ ρ q.1⁻¹ (q.2 * c * q.2⁻¹) ∈ Cyc c} := by
    ext σ; constructor
    · intro (h : ConjCyc c (ρ σ c))
      obtain ⟨t, ht⟩ := h
      refine ⟨(σ, t), ⟨?_, ?_⟩, rfl⟩
      · have m0 : ρ σ c ∈ Cyc (t * c * t⁻¹) := by rw [← ht]; exact mem_procyclic_self₂ _
        have := conj_mem_procyclic_conj t⁻¹ m0
        rw [show t⁻¹ * (t * c * t⁻¹) * t⁻¹⁻¹ = c by group, inv_inv] at this
        exact this
      · have m1 : t * c * t⁻¹ ∈ Cyc (ρ σ c) := by rw [ht]; exact mem_procyclic_self₂ _
        have hh := continuous_mulAut_action_and_symm ρ hc σ⁻¹
        have := map_mem_procyclic_map (ρ σ⁻¹) hh.1 hh.2 m1
        rw [mulAut_action_apply_apply, inv_mul_cancel, mulAut_action_one_apply] at this
        exact this
    · rintro ⟨⟨σ', t⟩, ⟨h1, h2⟩, rfl⟩
      show ConjCyc c (ρ σ' c)
      refine ⟨t, le_antisymm (procyclic_le_of_mem ?_) (procyclic_le_of_mem ?_)⟩
      · have := conj_mem_procyclic_conj t h1
        rw [show t * (t⁻¹ * ρ σ' c * t) * t⁻¹ = ρ σ' c by group] at this
        exact this
      · have hh := continuous_mulAut_action_and_symm ρ hc σ'
        have := map_mem_procyclic_map (ρ σ') hh.1 hh.2 h2
        rw [mulAut_action_apply_apply, mul_inv_cancel, mulAut_action_one_apply] at this
        exact this
  have hcl : IsClosed (procyclicClassStabiliser ρ hc c : Set G) := hE ▸ isClosedMap_fst_of_compactSpace _ hZ
  have : (procyclicClassStabiliser ρ hc c).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact (procyclicClassStabiliser ρ hc c).isOpen_of_isClosed_of_finiteIndex hcl
end

end
end AbsoluteGrothendieck.SmoothCurveNoNode.ProcyclicGroupTheory
