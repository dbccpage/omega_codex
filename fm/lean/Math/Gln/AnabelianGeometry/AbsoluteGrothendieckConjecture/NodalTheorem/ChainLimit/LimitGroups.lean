import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.ChainLimit.DecreasingChains

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.ChainLimit
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous mem_sup_iff_mulAut_mem_sup)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerColimit (co_cap)

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] (R : ℕ → Subgroup F) [∀ i : ℕ, (R i).Normal] (h1 : ∀ i : ℕ, IsClosed (R i : Set F))
  (h2 : ∀ i : ℕ, R (i + 1) ≤ R i) (h3 : ∀ f : F, (∀ i : ℕ, f ∈ R i) → f = 1)
include h1 h2 h3

theorem lm_onto_lim {ψ : MulAut F} {f : F} {A B : Subgroup F} (hA : IsClosed (A : Set F)) (hB : IsClosed (B : Set F))
    (h : ∀ i : ℕ, Onto ψ f (A ⊔ R i) (B ⊔ R i)) : Onto ψ f A B := fun d =>
  ⟨fun hd => co_cap R h1 h2 h3 hB fun i => (h i d).1 (Subgroup.mem_sup_left hd),
    fun hd => co_cap R h1 h2 h3 hA fun i => (h i d).2 (Subgroup.mem_sup_left hd)⟩

theorem lm_two {ι : Type} [Finite ι] {ψ : MulAut F} (hψ : Continuous (ψ⁻¹ : MulAut F))
    (hR : ∀ (i : ℕ) (z : F), z ∈ R i ↔ ψ z ∈ R i) {A A' : Subgroup F} {B B' : ι → Subgroup F}
    (hA : IsClosed (A : Set F)) (hA' : IsClosed (A' : Set F)) (hB : ∀ b : ι, IsClosed (B b : Set F))
    (hB' : ∀ b : ι, IsClosed (B' b : Set F))
    (h : ∀ i : ℕ, ∃ (b : ι) (f : F), Onto ψ f (A ⊔ R i) (B b ⊔ R i) ∧ Onto ψ f (A' ⊔ R i) (B' b ⊔ R i)) :
    ∃ (b : ι) (f : F), Onto ψ f A (B b) ∧ Onto ψ f A' (B' b) := by
  have dn : ∀ (i : ℕ) (f : F) (X Y : Subgroup F), Onto ψ f (X ⊔ R (i + 1)) (Y ⊔ R (i + 1)) →
      Onto ψ f (X ⊔ R i) (Y ⊔ R i) := fun i f X Y h => by
    have := lm_onto_sup h (hR i)
    rwa [sup_assoc, sup_assoc, sup_eq_right.2 (h2 i)] at this
  obtain ⟨b, f, hf⟩ := lm_fin
    (fun (b : ι) (i : ℕ) => {f : F | Onto ψ f (A ⊔ R i) (B b ⊔ R i) ∧ Onto ψ f (A' ⊔ R i) (B' b ⊔ R i)})
    (fun b i => (lm_onto_cl hψ (lm_cl hA (h1 i)) (lm_cl (hB b) (h1 i))).inter
      (lm_onto_cl hψ (lm_cl hA' (h1 i)) (lm_cl (hB' b) (h1 i))))
    (fun b i f hf => ⟨dn i f _ _ hf.1, dn i f _ _ hf.2⟩) h
  exact ⟨b, f, lm_onto_lim R h1 h2 h3 hA (hB b) fun i => (hf i).1, lm_onto_lim R h1 h2 h3 hA' (hB' b) fun i => (hf i).2⟩

theorem lm_rig {r : ℕ} {D : Fin (r + 1) → Subgroup F} (hD : ∀ v : Fin (r + 1), IsClosed (D v : Set F))
    (h : ∀ i : ℕ, NoInclusionsBetweenVertexGroups fun v : Fin (r + 1) => D v ⊔ R i) : NoInclusionsBetweenVertexGroups D := fun v w f hf => by
  have key : ∀ i : ℕ, v = w ∧ f ∈ D w ⊔ R i := fun i => h i v w f fun d hd => by
    obtain ⟨a, ha, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hd
    rw [show f⁻¹ * (a * m) * f = f⁻¹ * a * f * (f⁻¹ * m * f⁻¹⁻¹) by group]
    exact Subgroup.mul_mem_sup (hf a ha) (Subgroup.Normal.conj_mem inferInstance m hm _)
  exact ⟨(key 0).1, co_cap R h1 h2 h3 (hD w) fun i => (key i).2⟩
end

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {k n : ℕ} {S : Sk k n}
  {x : Fin n → π.ker} {L : ℕ → Lev π S}

theorem normal_of_conjNormal_mem {R : Subgroup π.ker} (h : ∀ (e : E), ∀ u ∈ R, MulAut.conjNormal e u ∈ R) : R.Normal :=
  ⟨fun u hu f => (show MulAut.conjNormal (f : E) u = f * u * f⁻¹ from Subtype.ext (by simp)) ▸ h f u hu⟩

theorem flagGroup_le_vertexGroup_of_level {L : Lev π S} (h : L.IsGroupData x) (b : GraphFlag k n) : L.J b ≤ L.D (S.vx b) :=
  sup_le (procyclic_le_of_isClosed₄ (h.2.2.1 _).1 (L.hy b)) (h.2.2.1 _).2

def lm_Lim (L : ℕ → Lev π S) (D : Fin (S.r + 1) → Subgroup π.ker) (y : GraphFlag k n → π.ker) (t : Fin k → π.ker) : Prop :=
  (∀ v : Fin (S.r + 1), IsClosed (D v : Set π.ker)) ∧ (∀ (i : ℕ) (v : Fin (S.r + 1)), D v ⊔ (L i).R = (L i).D v) ∧
  (∀ (i : ℕ) (b : GraphFlag k n), Cyc (y b) ⊔ (L i).R = (L i).J b) ∧
  ∀ (i : ℕ) (e : Fin k), t e * ((L i).t e)⁻¹ ∈ (L i).J (Sum.inl (e, true))

theorem lm_ex (hπ : Continuous π) (hG : ∀ i : ℕ, (L i).IsGroupData x) (hL : ∀ i : ℕ, (L i).IsQuotientLevel (L (i + 1))) :
    ∃ (D : Fin (S.r + 1) → Subgroup π.ker) (y : GraphFlag k n → π.ker) (t : Fin k → π.ker),
      (∀ b : GraphFlag k n, y b ∈ D (S.vx b)) ∧ lm_Lim L D y t := by
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have hn : ∀ i : ℕ, (L i).R.Normal := fun i => normal_of_conjNormal_mem (hG i).2.1
  have hJ : ∀ (i : ℕ) (b : GraphFlag k n), IsClosed ((L i).J b : Set π.ker) := fun i b =>
    lm_cl (Subgroup.isClosed_topologicalClosure _) (hG i).1
  choose y hy using fun b : GraphFlag k n => lm_pt (fun i : ℕ => {y : π.ker | Cyc y ⊔ (L i).R = (L i).J b})
    (fun i => lm_gen (hG i).1 _) (fun i y hy => by
      have h : Cyc y ⊔ (L (i + 1)).R = (L (i + 1)).J b := hy
      show Cyc y ⊔ (L i).R = (L i).J b
      rw [← (hL i).2.2.1 b, ← h, sup_assoc, sup_eq_right.2 (hL i).1]) fun i => ⟨_, rfl⟩
  choose t ht using fun e : Fin k => lm_pt
    (fun i : ℕ => {t : π.ker | t * ((L i).t e)⁻¹ ∈ (L i).J (Sum.inl (e, true))})
    (fun i => (hJ i _).preimage (continuous_id.mul continuous_const)) (fun i t ht => by
      have := mul_mem ((le_sup_left.trans ((hL i).2.2.1 _).le) ht) ((hL i).2.2.2.1 e)
      simpa [mul_assoc] using this) fun i => ⟨(L i).t e, by simpa using one_mem _⟩
  refine ⟨fun v => ⨅ i : ℕ, (L i).D v, y, t, fun b => Subgroup.mem_iInf.2 fun i =>
    flagGroup_le_vertexGroup_of_level (hG i) b ((hy b i).le (Subgroup.mem_sup_left (self_mem_procyclic _))), fun v => ?_, fun i v =>
    lm_sup (fun i => (L i).R) (fun i => (L i).D v) (fun i => (hG i).1) (fun i => (hL i).1)
      (fun i => ((hG i).2.2.1 v).1) (fun i => (hL i).2.1 v) i, fun i b => hy b i, fun i e => ht e i⟩
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun i => ((hG i).2.2.1 v).1

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.ChainLimit
