import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupTreeDefs

namespace AbsoluteGrothendieck.VertexKernelTriviality.Ba
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem mem_conjSubgroup_iff₁₄ {g d : F} {X : Subgroup F} : d ∈ cj g X ↔ g⁻¹ * d * g ∈ X := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

theorem conjSubgroup_inv_conjSubgroup (g : F) (X : Subgroup F) : cj g⁻¹ (cj g X) = X := by
  ext d
  simp [mem_conjSubgroup_iff₁₄, mul_assoc]

theorem conjSubgroup_le_conjSubgroup (g : F) {X Y : Subgroup F} (h : X ≤ Y) : cj g X ≤ cj g Y := Subgroup.map_mono h

theorem conjSubgroup_injective (g : F) {X Y : Subgroup F} (h : cj g X = cj g Y) : X = Y := by
  rw [← conjSubgroup_inv_conjSubgroup g X, h, conjSubgroup_inv_conjSubgroup]

theorem conjSubgroup_eq_of_mem_normaliser {h : F} {N : Subgroup F} (hh : h ∈ SubgroupNormaliser N) : cj h N = N := by
  ext d
  rw [mem_conjSubgroup_iff₁₄]
  constructor
  · intro hd
    simpa [mul_assoc] using conj_mem_of_mem_normaliser₃ hh hd
  · intro hd
    simpa using conj_mem_of_mem_normaliser₃ ((SubgroupNormaliser N).inv_mem hh) hd

theorem memProPResidual_le_self (N : Subgroup F) : LevelTreeComparison.Op p N ≤ N := Subgroup.map_subtype_le _

def normaliserConjHom {N : Subgroup F} {a : F} (ha : a ∈ SubgroupNormaliser N) : N →* N where
  toFun u := ⟨a * u * a⁻¹, conj_mem_of_mem_normaliser₃ ha u.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by simp [mul_assoc])

theorem conj_mem_memProPResidual {N : Subgroup F} {a d : F} (ha : a ∈ SubgroupNormaliser N) (hd : d ∈ LevelTreeComparison.Op p N) : a * d * a⁻¹ ∈ LevelTreeComparison.Op p N := by
  obtain ⟨u, hu, rfl⟩ := hd
  refine ⟨normaliserConjHom ha u, ?_, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_iInf] at hu ⊢
  rintro ⟨V, h1, h2, c, h3⟩
  have hs : Function.Surjective (normaliserConjHom ha) := fun v =>
    ⟨⟨a⁻¹ * v * a⁻¹⁻¹, conj_mem_of_mem_normaliser₃ ((SubgroupNormaliser N).inv_mem ha) v.2⟩, Subtype.ext (by simp [normaliserConjHom, mul_assoc])⟩
  have hc : Continuous (normaliserConjHom ha) := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  exact hu ⟨V.comap (normaliserConjHom ha), h1.comap _, h2.preimage hc, c, by rw [Subgroup.index_comap_of_surjective _ hs, h3]⟩

theorem Nm_le_Nm_Op (N : Subgroup F) : SubgroupNormaliser N ≤ SubgroupNormaliser (LevelTreeComparison.Op p N) := le_normaliser_of_conj_mem₂ fun _ hg _ hu => conj_mem_memProPResidual hg hu

theorem inv_conj_mem_procyclic_of_mem {z f a : F} (h : a ∈ Cyc (f * z * f⁻¹)) : f⁻¹ * a * f ∈ Cyc z := by
  have hc : Continuous fun g : F => f⁻¹ * g * f := by fun_prop
  refine map_mem_closure (f := fun g : F => f⁻¹ * g * f) hc h ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨i, ?_⟩
  simp only [conj_zpow]
  group

theorem mul_comm_of_mem_procyclic₂ [T2Space F] {z a b : F} (ha : a ∈ Cyc z) (hb : b ∈ Cyc z) : a * b = b * a := by
  have h1 : ∀ c ∈ Cyc z, ∀ d : F, z * d = d * z → c * d = d * c := by
    intro c hc d hd
    have hcl : IsClosed {g : F | g * d = d * g} := isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal (s := (Subgroup.zpowers z : Set F)) ?_ hcl hc
    rintro _ ⟨i, rfl⟩
    exact (Commute.zpow_left hd i : Commute (z ^ i) d)
  exact h1 a ha b (h1 b hb z rfl).symm

theorem exists_mul_mem_of_mem_sup_of_le_normaliser {A O : Subgroup F} (h : A ≤ SubgroupNormaliser O) {k : F} (hk : k ∈ A ⊔ O) : ∃ o ∈ O, o * k ∈ A := by
  let T : Subgroup F :=
    { carrier := {g : F | g ∈ SubgroupNormaliser O ∧ ∃ o ∈ O, o * g ∈ A}
      one_mem' := ⟨one_mem _, 1, one_mem _, by simp⟩
      mul_mem' := by
        rintro g1 g2 ⟨n1, o1, ho1, a1⟩ ⟨n2, o2, ho2, a2⟩
        refine ⟨mul_mem n1 n2, o1 * (g1 * o2 * g1⁻¹), mul_mem ho1 (conj_mem_of_mem_normaliser₃ n1 ho2), ?_⟩
        have := mul_mem a1 a2
        rwa [show o1 * g1 * (o2 * g2) = o1 * (g1 * o2 * g1⁻¹) * (g1 * g2) by group] at this
      inv_mem' := by
        rintro g ⟨n1, o, ho, a1⟩
        refine ⟨inv_mem n1, g⁻¹ * o⁻¹ * g⁻¹⁻¹, conj_mem_of_mem_normaliser₃ (inv_mem n1) (inv_mem ho), ?_⟩
        have := inv_mem a1
        rwa [show (o * g)⁻¹ = g⁻¹ * o⁻¹ * g⁻¹⁻¹ * g⁻¹ by group] at this }
  have : A ⊔ O ≤ T := sup_le (fun a ha => ⟨h ha, 1, one_mem _, by simpa using ha⟩)
    fun o ho => ⟨le_normaliser_self O ho, o⁻¹, inv_mem ho, by simp⟩
  exact (this hk).2

theorem mem_Nm_of_Kc_of_Kc_inv {N V X : Subgroup F} {k : F} (h1 : CentralisesModProPResidual p N V k) (h2 : CentralisesModProPResidual p N V k⁻¹) (hO : LevelTreeComparison.Op p N ≤ X) (hX : X ≤ V) :
    k ∈ SubgroupNormaliser X := by
  refine Subgroup.mem_normalizer_iff.2 fun d => ⟨fun hd => ?_, fun hd => ?_⟩
  · simpa using mul_mem (hO (h1.2 d (hX hd))) hd
  · have := mul_mem (hO (h2.2 _ (hX hd))) hd
    rwa [show k⁻¹ * (k * d * k⁻¹) * k⁻¹⁻¹ * (k * d * k⁻¹)⁻¹ * (k * d * k⁻¹) = d by group] at this

theorem Kc_conj_of_mem_Nm {N V : Subgroup F} {k g : F} (h : CentralisesModProPResidual p N V k) (hN : g ∈ SubgroupNormaliser N) (hV : g ∈ SubgroupNormaliser V) :
    CentralisesModProPResidual p N V (g * k * g⁻¹) := by
  refine ⟨mul_mem (mul_mem hN h.1) (inv_mem hN), fun d hd => ?_⟩
  have := conj_mem_memProPResidual hN (h.2 _ (conj_mem_of_mem_normaliser₃ (inv_mem hV) hd))
  rwa [show g * (k * (g⁻¹ * d * g⁻¹⁻¹) * k⁻¹ * (g⁻¹ * d * g⁻¹⁻¹)⁻¹) * g⁻¹ =
    g * k * g⁻¹ * d * (g * k * g⁻¹)⁻¹ * d⁻¹ by group] at this

theorem commutator_mem_of_congr_commuting {K : Subgroup F} {s t c1 c2 : F} (hs : ∀ k ∈ K, s * k * s⁻¹ ∈ K) (ht : ∀ k ∈ K, t * k * t⁻¹ ∈ K)
    (h1 : s * c1⁻¹ ∈ K) (h2 : t * c2⁻¹ ∈ K) (hc : c1 * c2 = c2 * c1) : s * t * s⁻¹ * t⁻¹ ∈ K := by
  have e : s * t * s⁻¹ * t⁻¹ = (s * (t * c2⁻¹) * s⁻¹) * (s * c1⁻¹) * (c1 * c2 * c1⁻¹ * c2⁻¹) * (t * c2⁻¹)⁻¹ *
      (t * (s * c1⁻¹)⁻¹ * t⁻¹) := by group
  have e2 : c1 * c2 * c1⁻¹ * c2⁻¹ = 1 := by rw [hc]; group
  rw [e, e2]
  exact mul_mem (mul_mem (mul_mem (mul_mem (hs _ h2) h1) (one_mem _)) (inv_mem h2)) (ht _ (inv_mem h1))

end
end AbsoluteGrothendieck.VertexKernelTriviality.Ba
