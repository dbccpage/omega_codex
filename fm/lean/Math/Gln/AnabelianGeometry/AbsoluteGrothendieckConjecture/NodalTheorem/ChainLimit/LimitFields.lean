import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.ChainLimit.LimitGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.ChainLimit.TowerTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.ChainLimit
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous mem_sup_iff_mulAut_mem_sup)

theorem lm_pull {A F : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] (φ : A →* F) (hφ : Continuous φ) (R : Subgroup F)
    [R.Normal] (a f : A) : f ∈ Cyc a ⊔ R.comap φ ↔ φ f ∈ Cyc (φ a) ⊔ R := by
  rw [← procyclic_map_of_continuous φ hφ, Subgroup.mem_sup_of_normal_right, Subgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨z, hz, m, hm, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, _, hm, (map_mul _ _ _).symm⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, m, hm, e⟩
    refine ⟨z, hz, z⁻¹ * f, ?_, by group⟩
    rw [Subgroup.mem_comap, map_mul, map_inv, ← e]
    simpa using hm

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {k n : ℕ} {S : Sk k n}
  {x : Fin n → π.ker} {L : ℕ → Lev π S}

theorem lm_NE {D R : Subgroup π.ker} (h : ∀ (e : E), ∀ u ∈ R, MulAut.conjNormal e u ∈ R) :
    ExtensionNormaliser π D ≤ ExtensionNormaliser π (D ⊔ R) := fun e he => by
  have := normal_of_conjNormal_mem h
  exact (MarkedGraphOfGroups.as_NE _ _).2 (mem_sup_iff_mulAut_mem_sup _ D D R ((MarkedGraphOfGroups.as_NE _ _).1 he) fun z =>
    ⟨h e z, fun hz => by simpa using h e⁻¹ _ hz⟩)

abbrev normalizerProjection (π : E →* Γ) (D : Subgroup π.ker) : ExtensionNormaliser π D →* Γ := π.comp (ExtensionNormaliser π D).subtype
def lm_i (π : E →* Γ) (D : Subgroup π.ker) : (normalizerProjection π D).ker →* π.ker :=
  ((ExtensionNormaliser π D).subtype.comp (normalizerProjection π D).ker.subtype).codRestrict π.ker fun f => f.2
def lm_l (π : E →* Γ) (D : Subgroup π.ker) : D →* (normalizerProjection π D).ker :=
  (inclusionToNormalizer π D).codRestrict (normalizerProjection π D).ker fun d => d.1.2

theorem lm_fld (hC : ProfiniteSurfaceGroupLocal.TowerChainUnion p) (hπ : Continuous π) (hG : ∀ i : ℕ, (L i).IsGroupData x) (hF : ∀ i : ℕ, (L i).IsFieldData)
    (hL : ∀ i : ℕ, (L i).IsQuotientLevel (L (i + 1))) (h3 : ∀ f : π.ker, (∀ i : ℕ, f ∈ (L i).R) → f = 1)
    {D : Fin (S.r + 1) → Subgroup π.ker} {y : GraphFlag k n → π.ker} {t : Fin k → π.ker}
    (hy : ∀ b : GraphFlag k n, y b ∈ D (S.vx b)) (h : lm_Lim L D y t) (hr : NoInclusionsBetweenVertexGroups D) (v : Fin (S.r + 1)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra (Qb p) K) (ac : ExtensionNormaliser π (D v) →* RingAut K),
      (∀ e : ExtensionNormaliser π (D v), ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (ac e : K ≃+* K)) ∧
      (∀ z : K, IsOpen {e : ExtensionNormaliser π (D v) | ac e z = z}) ∧
      IsGaloisTowerRamifiedAtCusps (Qb p) (ac.comp (inclusionToNormalizer π (D v))) ((⊥ : Subgroup π.ker).subgroupOf (D v)) (S.yv D y hy v) (S.gv v) ∧
      Mal ((⊥ : Subgroup π.ker).subgroupOf (D v)) (S.yv D y hy v) := by
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  obtain ⟨c1, c2, c3, -⟩ := h
  have hn : ∀ i : ℕ, (L i).R.Normal := fun i => normal_of_conjNormal_mem (hG i).2.1
  have : CompactSpace (ExtensionNormaliser π (D v)) := isCompact_iff_compactSpace.1 (MarkedGraphOfGroups.as_NE_closed _ (c1 v)).isCompact
  have : CompactSpace (D v) := isCompact_iff_compactSpace.1 (c1 v).isCompact
  have hπ' : Continuous (normalizerProjection π (D v)) := hπ.comp continuous_subtype_val
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ'
  have hi : ∀ f : (normalizerProjection π (D v)).ker, lm_i π (D v) f ∈ D v := fun f =>
    inv_mem_iff.1 (hr v v (lm_i π (D v) f)⁻¹ fun d hd => by
      rw [inv_inv]; exact ((MarkedGraphOfGroups.as_NE _ _).1 f.1.2 d).1 hd).2
  have ci : Continuous (lm_i π (D v)) := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have cl : Continuous (lm_l π (D v)) :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have le : ∀ i : ℕ, ExtensionNormaliser π (D v) ≤ ExtensionNormaliser π ((L i).D v) := fun i => c2 i v ▸ lm_NE (hG i).2.1
  have le' : ∀ i : ℕ, D v ≤ (L i).D v := fun i => le_sup_left.trans (c2 i v).le
  choose j hj1 hj2 using fun i : ℕ => (hL i).2.2.2.2 v
  have cor : ∀ i : ℕ, lm_Cor ((lm_i π (D v)).codRestrict ((L i).D v) fun f => le' i (hi f))
      ((L i).R.comap (lm_i π (D v))) ((L i).R.subgroupOf ((L i).D v)) (fun c => lm_l π (D v) (S.yv D y hy v c))
      (S.yv (L i).D (L i).y (L i).hy v) := fun i => by
    have : CompactSpace ((L i).D v) := isCompact_iff_compactSpace.1 ((hG i).2.2.1 v).1.isCompact
    refine ⟨ci.subtype_mk _, fun f => Iff.rfl, fun g' => ?_, Equiv.refl _, 1, fun c f => ?_⟩
    · obtain ⟨a, ha, m, hm, e⟩ := Subgroup.mem_sup_of_normal_right.1 ((c2 i v).ge g'.2)
      refine ⟨lm_l π (D v) ⟨a, ha⟩, ?_⟩
      show a⁻¹ * (g' : π.ker) ∈ (L i).R
      rw [← e]
      simpa using hm
    · rw [lm_pull _ ci, Pi.one_apply, inv_one, one_mul, mul_one, Subgroup.subgroupOf,
        lm_pull ((L i).D v).subtype continuous_subtype_val]
      exact Iff.of_eq (congrArg (lm_i π (D v) f ∈ ·) (c3 i (S.ev v c).1))
  obtain ⟨m0, K, _, _, al, a1, a2, a3⟩ := hC Γ (ExtensionNormaliser π (D v)) (normalizerProjection π (D v)) (S.gv v) (S.nv v)
    (fun c => lm_l π (D v) (S.yv D y hy v c)) (fun i => (L i).R.comap (lm_i π (D v))) (fun i => (L i).KK v)
    (fun i => ((L i).ac v).comp (Subgroup.inclusion (le i))) j hπ'
    (fun i => ⟨⟨fun e => (hF i v).1 (Subgroup.inclusion (le i) e),
      fun z => ((hF i v).2.1 z).preimage (continuous_subtype_val.subtype_mk fun e => le i e.2),
      lm_gt (cor i) (fun _ => rfl) (hF i v).2.2.1⟩,
      malnormal_of_correspondence (cor i) ((hG i).1.preimage continuous_subtype_val) (hF i v).2.2.2⟩)
    (fun i e z => hj1 i _ _ z rfl) (fun i z hz => hj2 i z fun d hd => by
      obtain ⟨a, ha, m, hm, e⟩ := Subgroup.mem_sup_of_normal_right.1 ((c2 (i + 1) v).ge d.2)
      have hm' := ((hG (i + 1)).2.2.1 v).2 hm
      have e1 : d = ⟨a, le' _ ha⟩ * ⟨m, hm'⟩ := Subtype.ext e.symm
      have e2 : (L (i + 1)).ac v (inclusionToNormalizer π _ ⟨m, hm'⟩) = 1 := ((hF (i + 1) v).2.2.1.2.1 ⟨m, hm'⟩).2 hm
      rw [e1, map_mul, map_mul, e2, mul_one]
      refine hz (lm_l π (D v) ⟨a, ha⟩) ?_
      rw [← e] at hd
      exact (mul_mem_cancel_right ((hL i).1 hm)).1 hd)
    (fun f hf => Subtype.ext (Subtype.ext (congrArg (fun u : π.ker => (u : E)) (h3 _ hf))))
  have iso : lm_Cor (lm_l π (D v)) ((⊥ : Subgroup π.ker).subgroupOf (D v)) ⊥ (S.yv D y hy v)
      fun c => lm_l π (D v) (S.yv D y hy v c) :=
    lm_cor_iso cl ⟨fun a b e => Subtype.ext (congrArg (lm_i π (D v)) e), fun f => ⟨⟨_, hi f⟩, rfl⟩⟩
      (fun f => by simp) (Equiv.refl _) fun c => ⟨1, by simp⟩
  exact ⟨K, _, _, al, a1, a2, lm_gt iso (fun _ => rfl) a3, malnormal_of_correspondence iso isClosed_singleton m0⟩

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.ChainLimit
