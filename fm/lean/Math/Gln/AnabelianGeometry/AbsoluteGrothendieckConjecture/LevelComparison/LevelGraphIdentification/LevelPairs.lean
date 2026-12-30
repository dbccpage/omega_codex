import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.LevelGraphIdentification.CoprimePowers

namespace AbsoluteGrothendieck.LevelTreeComparison.Id
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous procyclic_cuspElement_eq_inf cu_mem_of_isOpen)
noncomputable section
theorem id_invol {T : Type} [Finite T] (R : T → T → Prop) (h1 : ∀ a : T, ∃! b : T, R a b)
    (h2 : ∀ a b : T, R a b → R b a) (h3 : ∀ a : T, ¬ R a a) :
    ∃ (k : ℕ) (e : Fin k × Bool ≃ T), ∀ i : Fin k, R (e (i, true)) (e (i, false)) := by
  obtain ⟨m, ⟨ν⟩⟩ := Finite.exists_equiv_fin T
  choose σ hσ hu using h1
  have hσσ : ∀ a : T, σ (σ a) = a := fun a => (hu _ _ (h2 _ _ (hσ a))).symm
  have hne : ∀ a : T, ν a ≠ ν (σ a) := fun a h => h3 a (by have := hσ a; rwa [← ν.injective h] at this)
  obtain ⟨k, ⟨μ⟩⟩ := Finite.exists_equiv_fin {a : T // ν a < ν (σ a)}
  let f : Fin k × Bool → T := fun i => if i.2 then (μ.symm i.1).1 else σ (μ.symm i.1).1
  have hinj : Function.Injective σ := Function.LeftInverse.injective hσσ
  refine ⟨k, Equiv.ofBijective f ⟨?_, ?_⟩, fun i => hσ (μ.symm i).1⟩
  · rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h <;> simp only [f, if_true, Bool.false_eq_true, if_false] at h
    · rw [μ.symm.injective (Subtype.ext (hinj h))]
    · have a := (μ.symm i).2; have b := (μ.symm j).2
      rw [← h, hσσ] at b; exact absurd a (lt_asymm b)
    · have a := (μ.symm i).2; have b := (μ.symm j).2
      rw [h, hσσ] at a; exact absurd a (lt_asymm b)
    · rw [μ.symm.injective (Subtype.ext h)]
  · intro a
    rcases lt_or_gt_of_ne (hne a) with h | h
    · exact ⟨(μ ⟨a, h⟩, true), by simp [f]⟩
    · exact ⟨(μ ⟨σ a, by rwa [hσσ]⟩, false), by simp [f, hσσ]⟩
theorem id_open {F ι Z : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [Finite ι]
    (b : ι → F → Z) (hb : ∀ v : ι, IsLocallyConstant (b v)) :
    ∃ U : Subgroup F, IsOpen (U : Set F) ∧ ∀ u ∈ U, ∀ (v : ι) (f : F), b v (u * f) = b v f := by
  let U : Subgroup F :=
    { carrier := {u | ∀ (v : ι) (f : F), b v (u * f) = b v f}
      one_mem' := fun v f => by rw [one_mul]
      mul_mem' := fun {a c} ha hc v f => by rw [mul_assoc, ha, hc]
      inv_mem' := fun {a} ha v f => by rw [← ha, mul_inv_cancel_left] }
  refine ⟨U, U.isOpen_of_mem_nhds (g := 1) ?_, fun u hu => hu⟩
  refine Filter.eventually_all.2 fun v => ?_
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : F))
    (P := fun u f : F => b v (u * f) = b v f) fun y _ => by
      have h1 := ((hb v).comp_continuous (f := fun z : F × F => z.1 * z.2) (by fun_prop)).eventually_eq (1, y)
      have h2 := ((hb v).comp_continuous (f := fun z : F × F => z.2) (by fun_prop)).eventually_eq (1, y)
      filter_upwards [h1, h2] with z a c
      simp only [Function.comp, one_mul] at a c
      rw [a, c]
  exact this.mono fun u hu f => hu f trivial
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

variable (π x N N') in
structure Cx : Prop where
  op : IsOpen (N' : Set π.ker)
  le : N' ≤ N
  nm : N ≤ nz N'
  cV : ∀ e ∈ ExtensionNormaliser π N', ∀ V ∈ LevelVertices π x N', cE π e V ∈ LevelVertices π x N'
  cEd : ∀ e ∈ ExtensionNormaliser π N', ∀ V ∈ LevelEdges π x N', cE π e V ∈ LevelEdges π x N'
  cCu : ∀ e ∈ ExtensionNormaliser π N', ∀ V ∈ LevelCusps π x N', cE π e V ∈ LevelCusps π x N'
  dis : Disjoint (LevelEdges π x N') (LevelCusps π x N')
  ed2 : ∀ C ∈ LevelEdges π x N', ∃ V1 ∈ LevelVertices π x N', ∃ V2 ∈ LevelVertices π x N', V1 ≠ V2 ∧ C ≤ V1 ∧ C ≤ V2 ∧
    ∀ W ∈ LevelVertices π x N', C ≤ W → W = V1 ∨ W = V2
  cu1 : ∀ C ∈ LevelCusps π x N', ∃ V ∈ LevelVertices π x N', C ≤ V ∧ ∀ W ∈ LevelVertices π x N', C ≤ W → W = V
  dead : ∀ X ∈ LevelFlags π x N', ∀ V ∈ LevelVertices π x N', X ≤ V → Im p N X ≠ Op p N → N ⊓ nz X ≤ nz V
theorem levelPair_properties_of_isOpen (hL : LevelTrees p) (h1 : OneCaseStatement p) (hD : InvertedEdgeVanishes p) (hp : p ≠ 2) [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {g : ℕ} {α β : Fin g → π.ker} (hA : IsMarkedProfiniteSurfaceExtension p π α β x)
    (ho : IsOpen (N' : Set π.ker)) (hle : N' ≤ N) (hn : N ≤ nz N') : Cx π x N N' := by
  obtain ⟨-, -, -, l⟩ := hL hp Γ E π g n α β x hA N' ho
  obtain ⟨a1, -, a3, -, a5, a6, -⟩ := h1 hp Γ E π g n α β x hA N' ho
  obtain ⟨d1, d2, -⟩ := hD hp Γ E π g n α β x hA N N' ho hle hn
  have ne : ∀ C ∈ LevelFlags π x N', ∀ W : Subgroup π.ker, C ≤ W → C ⊓ W ≠ Op p N' := fun C hC W h => by
    rw [inf_eq_left.2 h]; exact (a1 C (Or.inr hC)).2.1.ne'
  refine ⟨ho, hle, hn, fun e he V h => ?_, fun e he V h => ?_, fun e he V h => ?_, a3, fun C hC => ?_, fun C hC => ?_,
    fun X hX V hV h hi => d2 X hX V hV h fun hI => hi (d1 X hI)⟩
  · have := (l e V).1 h; rwa [(mem_extNormaliser_iff_conj_eq π).1 he] at this
  · have := (l e V).2.1 h; rwa [(mem_extNormaliser_iff_conj_eq π).1 he] at this
  · have := (l e V).2.2 h; rwa [(mem_extNormaliser_iff_conj_eq π).1 he] at this
  · obtain ⟨V1, b1, V2, b2, b3, b4, b5, b6⟩ := a5 C hC
    exact ⟨V1, b1, V2, b2, b3, b4, b5, fun W hW h => b6 W hW (ne C (Or.inl hC) W h)⟩
  · obtain ⟨V1, b1, b2, b6⟩ := a6 C hC
    exact ⟨V1, b1, b2, fun W hW h => b6 W hW (ne C (Or.inr hC) W h)⟩
namespace Cx
variable (c : Cx π x N N')
include c
theorem id_cFg {e : E} (he : e ∈ ExtensionNormaliser π N') {X : Subgroup π.ker} (h : X ∈ LevelFlags π x N') : cE π e X ∈ LevelFlags π x N' :=
  h.imp (c.cEd e he X) (c.cCu e he X)
theorem levelPair_conj_mem_levelVertices {u : π.ker} (hu : u ∈ N) {X : Subgroup π.ker} (h : X ∈ LevelVertices π x N') : cj u X ∈ LevelVertices π x N' :=
  cE_coe_eq_cj π u X ▸ c.cV u ((coe_NE π).2 (c.nm hu)) X h
theorem levelPair_conj_mem_levelEdges {u : π.ker} (hu : u ∈ N) {X : Subgroup π.ker} (h : X ∈ LevelEdges π x N') : cj u X ∈ LevelEdges π x N' :=
  cE_coe_eq_cj π u X ▸ c.cEd u ((coe_NE π).2 (c.nm hu)) X h
theorem levelPair_conj_mem_levelCusps {u : π.ker} (hu : u ∈ N) {X : Subgroup π.ker} (h : X ∈ LevelCusps π x N') : cj u X ∈ LevelCusps π x N' :=
  cE_coe_eq_cj π u X ▸ c.cCu u ((coe_NE π).2 (c.nm hu)) X h
theorem levelPair_conj_mem_levelFlags {u : π.ker} (hu : u ∈ N) {X : Subgroup π.ker} (h : X ∈ LevelFlags π x N') : cj u X ∈ LevelFlags π x N' :=
  h.imp (c.levelPair_conj_mem_levelEdges hu) (c.levelPair_conj_mem_levelCusps hu)
theorem levelPair_hasNonvanishingFlag_conj {u : π.ker} (hu : u ∈ N) {V : Subgroup π.ker} (h : HasNonvanishingFlag π x N N' V) : HasNonvanishingFlag π x N N' (cj u V) := by
  obtain ⟨h1, X, h2, h3, h4⟩ := h
  exact ⟨c.levelPair_conj_mem_levelVertices hu h1, cj u X, c.levelPair_conj_mem_levelFlags hu h2, cj_le_cj_iff.2 h3, id_Im_ne hu h4⟩
theorem exists_levelVertex_ge_of_flag {X : Subgroup π.ker} (h : X ∈ LevelFlags π x N') : ∃ V ∈ LevelVertices π x N', X ≤ V := by
  rcases h with h | h
  · obtain ⟨V, a, -, -, -, b, -⟩ := c.ed2 X h; exact ⟨V, a, b⟩
  · obtain ⟨V, a, b, -⟩ := c.cu1 X h; exact ⟨V, a, b⟩
theorem existsUnique_other_levelVertex {C V : Subgroup π.ker} (h : C ∈ LevelEdges π x N') (hV : V ∈ LevelVertices π x N') (hle : C ≤ V) :
    ∃! W : Subgroup π.ker, W ∈ LevelVertices π x N' ∧ C ≤ W ∧ W ≠ V := by
  obtain ⟨V1, a1, V2, a2, ne, b1, b2, u⟩ := c.ed2 C h
  rcases u V hV hle with rfl | rfl
  · exact ⟨V2, ⟨a2, b2, ne.symm⟩, fun W ⟨a, b, d⟩ => (u W a b).resolve_left d⟩
  · exact ⟨V1, ⟨a1, b1, ne⟩, fun W ⟨a, b, d⟩ => (u W a b).resolve_right d⟩
theorem id_Im_le {X V : Subgroup π.ker} (hX : X ∈ LevelFlags π x N') (hV : V ∈ LevelVertices π x N') (h : X ≤ V)
    (hi : Im p N X ≠ Op p N) : Im p N X ≤ Im p N V :=
  sup_le_sup_right (le_inf inf_le_left (c.dead X hX V hV h hi)) _
end Cx
end
end AbsoluteGrothendieck.LevelTreeComparison.Id
