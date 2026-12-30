import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.FiniteExtensionRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.ProjectiveFree

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem nonempty_locallyConstant_hom_equiv_of_freeSys {m : ℕ} {e : Fin m → (⊤ : Subgroup F)} (he : FreeSys p ⊤ m e) (P : Type) [Group P] [Finite P]
    (hP : IsPGroup p P) : Nonempty ({t : F →* P // IsLocallyConstant t} ≃ (Fin m → P)) := by
  have hb : Function.Bijective (fun (t : {t : F →* P // IsLocallyConstant t}) (i : Fin m) => t.1 (e i)) := by
    constructor
    · intro t t' htt
      have := (he P hP (fun i => t'.1 (e i))).unique
        (y₁ := t.1.comp (⊤ : Subgroup F).subtype) (y₂ := t'.1.comp (⊤ : Subgroup F).subtype)
        ⟨t.2.comp_continuous continuous_subtype_val, fun i => congrFun htt i⟩
        ⟨t'.2.comp_continuous continuous_subtype_val, fun _ => rfl⟩
      exact Subtype.ext (MonoidHom.ext fun y => DFunLike.congr_fun this ⟨y, Subgroup.mem_top y⟩)
    · intro v
      obtain ⟨t, h1, h2⟩ := (he P hP v).exists
      exact ⟨⟨t.comp (Subgroup.topEquiv : (⊤ : Subgroup F) ≃* F).symm.toMonoidHom,
        (show IsLocallyConstant (fun y : F => t ⟨y, Subgroup.mem_top y⟩) from
          h1.comp_continuous (continuous_id.subtype_mk _))⟩, funext h2⟩
  exact ⟨Equiv.ofBijective _ hb⟩

theorem surface_relator_succ {G : Type} [Group G] {g n : ℕ} (α β : Fin g → G) (x : Fin (n + 1) → G) :
    rel α β x = rel α β (fun c : Fin n => x c.castSucc) * x (Fin.last n) := by
  unfold rel
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, mul_assoc]

theorem premarking_of_characters_trivial {m g n : ℕ} {e : Fin m → (⊤ : Subgroup F)} (he : FreeSys p ⊤ m e) (hm : 2 * g + n = m)
    (α β : Fin g → F) (x : Fin (n + 1) → F) (hr : rel α β x = 1)
    (hG : ∀ χ : F →* Multiplicative (ZMod p), IsLocallyConstant χ → (∀ i, χ (α i) = 1) → (∀ i, χ (β i) = 1) →
      (∀ c, χ (x c) = 1) → χ = 1) : Pre p α β x := by
  refine ⟨hr, fun P _ _ hP a b ξ hξ => ?_⟩
  let y : Fin (g + g + (n + 1)) → F := Fin.append (Fin.append α β) x
  have hy : PuncturedLineInertia.Gens p y := fun χ h1 h2 => hG χ h1
    (fun i => by simpa only [y, Fin.append_left, Fin.append_right] using h2 (Fin.castAdd _ (Fin.castAdd _ i)))
    (fun i => by simpa only [y, Fin.append_left, Fin.append_right] using h2 (Fin.castAdd _ (Fin.natAdd _ i))) (fun c => by simpa only [y, Fin.append_left, Fin.append_right] using h2 (Fin.natAdd _ c))
  have hl : ∀ (t : F →* P) (a b : Fin g → P) (ξ : Fin (n + 1) → P), rel a b ξ = 1 → (∀ i, t (α i) = a i) →
      (∀ i, t (β i) = b i) → (∀ c : Fin n, t (x c.castSucc) = ξ c.castSucc) → ∀ c, t (x c) = ξ c := by
    intro t a b ξ hξ h1 h2 h3 c
    refine Fin.lastCases ?_ h3 c
    have h4 := as_rel_map t α β x
    rw [hr, map_one, surface_relator_succ] at h4
    rw [surface_relator_succ] at hξ
    simp only [h1, h2, h3] at h4
    exact mul_left_cancel (h4.symm.trans hξ.symm)
  have hu : ∀ t t' : F →* P, IsLocallyConstant t → IsLocallyConstant t' → (∀ i, t (α i) = t' (α i)) →
      (∀ i, t (β i) = t' (β i)) → (∀ c, t (x c) = t' (x c)) → t = t' := fun t t' h1 h2 h3 h4 h5 =>
    PuncturedLineInertia.ProPGroups.locallyConstant_hom_ext_generators₃ p y hy P hP t t' h1 h2 fun i => by
      refine Fin.addCases (fun i => ?_) (fun c => by simpa only [y, Fin.append_left, Fin.append_right] using h5 c) i
      exact Fin.addCases (fun i => by simpa only [y, Fin.append_left, Fin.append_right] using h3 i) (fun i => by simpa only [y, Fin.append_left, Fin.append_right] using h4 i) i
  let R : {t : F →* P // IsLocallyConstant t} → (Fin g → P) × (Fin g → P) × (Fin n → P) :=
    fun t => (fun i => t.1 (α i), fun i => t.1 (β i), fun c => t.1 (x c.castSucc))
  obtain ⟨E⟩ := nonempty_locallyConstant_hom_equiv_of_freeSys he P hP
  have hinj : Function.Injective R := fun t t' h => by
    have h1 := congrFun (congrArg Prod.fst h)
    have h2 := congrFun (congrArg (fun z => z.2.1) h)
    have h3 := congrFun (congrArg (fun z => z.2.2) h)
    exact Subtype.ext (hu _ _ t.2 t'.2 h1 h2 (hl t.1 _ _ (fun c => t'.1 (x c))
      (by rw [← as_rel_map, hr, map_one]) h1 h2 h3))
  have hbij : Function.Bijective R := by
    refine hinj.bijective_of_nat_card_le (le_of_eq ?_)
    rw [Nat.card_congr E]
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← hm]
    ring
  obtain ⟨t, ht⟩ := hbij.2 (a, b, fun c => ξ c.castSucc)
  have h1 := congrFun (congrArg Prod.fst ht)
  have h2 := congrFun (congrArg (fun z => z.2.1) ht)
  have h3 := hl t.1 a b ξ hξ h1 h2 (congrFun (congrArg (fun z => z.2.2) ht))
  exact ⟨t.1, ⟨t.2, h1, h2, h3⟩, fun t' ht' => hu _ _ ht'.1 t.2 (fun i => (ht'.2.1 i).trans (h1 i).symm)
    (fun i => (ht'.2.2.1 i).trans (h2 i).symm) (fun c => (ht'.2.2.2 c).trans (h3 c).symm)⟩

theorem continuous_surface_relator {X : Type} [TopologicalSpace X] {g n : ℕ} (α β : X → Fin g → F) (x : X → Fin n → F)
    (h1 : Continuous α) (h2 : Continuous β) (h3 : Continuous x) : Continuous fun z => rel (α z) (β z) (x z) := by
  unfold rel
  simp only [List.ofFn_eq_map]
  refine (continuous_list_prod _ fun i _ => ?_).mul (continuous_list_prod _ fun i _ => ?_) <;> fun_prop

theorem exists_conj_marking_of_finite_level {m g n : ℕ} {e : Fin m → (⊤ : Subgroup F)} (hP : ProP p F) (he : FreeSys p ⊤ m e) (hm : 2 * g + n = m)
    (x : Fin (n + 1) → F) (h : ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal →
      ∃ (α β : Fin g → F) (u : Fin (n + 1) → F), rel α β (fun c => u c * x c * (u c)⁻¹) ∈ N ∧
        ∀ χ : F →* Multiplicative (ZMod p), IsLocallyConstant χ → (∀ i, χ (α i) = 1) → (∀ i, χ (β i) = 1) →
          (∀ c, χ (x c) = 1) → χ = 1) :
    ∃ (α β : Fin g → F) (x' : Fin (n + 1) → F), (∀ c, IsConj (x c) (x' c)) ∧ Pre p α β x' := by
  let C : Set ((Fin g → F) × (Fin g → F) × (Fin (n + 1) → F)) := {z | ∀ χ : {t : F →* Multiplicative (ZMod p) // IsLocallyConstant t}, (∀ i, χ.1 (z.1 i) = 1) →
    (∀ i, χ.1 (z.2.1 i) = 1) → (∀ c, χ.1 (x c) = 1) → χ.1 = 1}
  have hC : IsClosed C := by
    have : C = ⋂ χ : {t : F →* Multiplicative (ZMod p) // IsLocallyConstant t},
        (fun z : (Fin g → F) × (Fin g → F) × (Fin (n + 1) → F) => ((fun i => χ.1 (z.1 i)), (fun i => χ.1 (z.2.1 i)))) ⁻¹'
          {w | (∀ i, w.1 i = 1) → (∀ i, w.2 i = 1) → (∀ c, χ.1 (x c) = 1) → χ.1 = 1} := by
      ext z
      simp [C]
    rw [this]
    refine isClosed_iInter fun χ => ?_
    let _ : TopologicalSpace (Multiplicative (ZMod p)) := ⊥
    have : DiscreteTopology (Multiplicative (ZMod p)) := ⟨rfl⟩
    have hχ : Continuous χ.1 := χ.2.continuous
    exact (isClosed_discrete _).preimage (by fun_prop)
  have hr : Continuous fun z : (Fin g → F) × (Fin g → F) × (Fin (n + 1) → F) => rel z.1 z.2.1 (fun c => z.2.2 c * x c * (z.2.2 c)⁻¹) :=
    continuous_surface_relator _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)
  let ι := {N : Subgroup F // IsOpen (N : Set F) ∧ N.Normal}
  let S : ι → Set ((Fin g → F) × (Fin g → F) × (Fin (n + 1) → F)) := fun N => C ∩ {z | rel z.1 z.2.1 (fun c => z.2.2 c * x c * (z.2.2 c)⁻¹) ∈ N.1}
  have hcl : ∀ N : ι, IsClosed (S N) := fun N =>
    hC.inter ((Subgroup.isClosed_of_isOpen _ N.2.1).preimage hr)
  have : Nonempty ι := ⟨⟨⊤, isOpen_univ, inferInstance⟩⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S (fun N N' => by
      have := N.2.2
      have := N'.2.2
      exact ⟨⟨N.1 ⊓ N'.1, N.2.1.inter N'.2.1, inferInstance⟩, fun z hz => ⟨hz.1, hz.2.1⟩, fun z hz => ⟨hz.1, hz.2.2⟩⟩)
    (fun N => by
      obtain ⟨α, β, u, h1, h2⟩ := h N.1 N.2.1 N.2.2
      exact ⟨(α, β, u), fun χ => h2 χ.1 χ.2, h1⟩) (fun N => (hcl N).isCompact) hcl
  have hz' := Set.mem_iInter.1 hz
  refine ⟨z.1, z.2.1, fun c => z.2.2 c * x c * (z.2.2 c)⁻¹, fun c => isConj_iff.2 ⟨_, rfl⟩,
    premarking_of_characters_trivial he hm _ _ _ (as_eq_one _ fun N h1 h2 => (hz' ⟨N, h2, h1⟩).2) fun χ h1 h2 h3 h4 => ?_⟩
  exact (hz' ⟨⊤, isOpen_univ, inferInstance⟩).1 ⟨χ, h1⟩ h2 h3 fun c => by simpa [mul_comm, mul_left_comm] using h4 c

end
end AbsoluteGrothendieck.CurveSurfaceGroup
