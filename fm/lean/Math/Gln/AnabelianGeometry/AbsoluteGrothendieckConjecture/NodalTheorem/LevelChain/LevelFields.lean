import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.LevelChain.BaseLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.ChainLimit.TowerTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.TreeMatching.ProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.LevelGroups.TreeConnected

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im HasCharacterRank LevelVertices LevelEdges LevelCusps LevelFlags Sv Tw cE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section Gp
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
theorem mem_procyclic_sup_subgroupOf_iff {D R : Subgroup F} (hR : R.Normal) (hl : R ≤ D) (w f : D) :
    f ∈ Cyc w ⊔ R.subgroupOf D ↔ (f : F) ∈ Cyc (w : F) ⊔ R := by
  have := hR.subgroupOf D
  rw [Subgroup.mem_sup_of_normal_right, Subgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, (TreeMatching.mem_procyclic_subtype_iff a w).1 ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, e⟩
    have a1 : a ∈ D := by
      have : a = f * b⁻¹ := by rw [← e, mul_inv_cancel_right]
      rw [this]; exact mul_mem f.2 (inv_mem (hl hb))
    exact ⟨⟨a, a1⟩, (TreeMatching.mem_procyclic_subtype_iff _ w).2 ha, ⟨b, hl hb⟩, hb, Subtype.ext e⟩
theorem quotientRank_conj (p : ℕ) [Fact p.Prime] {O V : Subgroup F} (hO : O.Normal) (u : F) {m : ℕ} (h : HasCharacterRank p O V m) : HasCharacterRank p O (cj u V) m := by
  have key : ∀ (u : F) (V W : Subgroup F), W = cj u V → ∃ κ : W →* V, Continuous κ ∧ ∀ d : W, (κ d : F) = u⁻¹ * d * u :=
    fun u V W e => ⟨((MulAut.conj u⁻¹).toMonoidHom.comp W.subtype).codRestrict V fun d => by
      simpa using (mem_conjugate_iff u d V).1 (e ▸ d.2), Continuous.subtype_mk
        (show Continuous fun d : W => u⁻¹ * (d : F) * u⁻¹⁻¹ by fun_prop) _, fun d => by simp⟩
  obtain ⟨κ, k1, k2⟩ := key u V _ rfl
  obtain ⟨κ', k3, k4⟩ := key u⁻¹ (cj u V) V (conjugate_inv_conjugate u V).symm
  have a1 : ∀ d : V, (d : F) ∈ O → (κ' d : F) ∈ O := fun d hd => by rw [k4, inv_inv]; exact hO.conj_mem _ hd u
  have a2 : ∀ d : cj u V, (d : F) ∈ O → (κ d : F) ∈ O := fun d hd => by rw [k2]; exact hO.conj_mem' _ hd u
  have a3 : ∀ d : cj u V, κ' (κ d) = d := fun d => Subtype.ext (by rw [k4, k2]; simp [mul_assoc])
  have a4 : ∀ d : V, κ (κ' d) = d := fun d => Subtype.ext (by rw [k2, k4]; simp [mul_assoc])
  exact (Nat.card_congr ⟨fun χ => ⟨χ.1.comp κ', χ.2.1.comp_continuous k3, fun d hd => χ.2.2 _ (a1 d hd)⟩,
    fun χ => ⟨χ.1.comp κ, χ.2.1.comp_continuous k1, fun d hd => χ.2.2 _ (a2 d hd)⟩,
    fun χ => Subtype.ext (MonoidHom.ext fun d => congrArg χ.1 (a3 d)),
    fun χ => Subtype.ext (MonoidHom.ext fun d => congrArg χ.1 (a4 d))⟩).trans h
end Gp

section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ}
theorem mem_extensionNormalizer_iff (e : E) (D : Subgroup π.ker) :
    e ∈ ExtensionNormaliser π D ↔ ∀ d : π.ker, d ∈ D ↔ MulAut.conjNormal e d ∈ D := by
  rw [ExtensionNormaliser, Subgroup.mem_normalizer_iff]
  have m : ∀ d : π.ker, (d : E) ∈ D.map π.ker.subtype ↔ d ∈ D := fun d =>
    Subgroup.mem_map_iff_mem (f := π.ker.subtype) Subtype.val_injective
  refine ⟨fun h d => by rw [← m, ← m, h]; rfl, fun h a => ⟨?_, ?_⟩⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨_, (h d).1 hd, rfl⟩
  · rintro ⟨d, hd, e1⟩
    refine ⟨MulAut.conjNormal e⁻¹ d, (h _).2 (by simpa using hd), ?_⟩
    have e2 : (d : E) = e * a * e⁻¹ := e1
    simp [e2, mul_assoc]
theorem extensionNormalizer_normalizer_eq_vertexStabilizer {N V : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) (hV : N ⊓ nz V = V) : ExtensionNormaliser π (nz V) = Sv π N V := by
  ext e
  have hN : e ∈ ExtensionNormaliser π N := (mem_extensionNormalizer_iff e N).2 fun d => (ProfiniteSurfaceGroupLocal.TowerChain.as_iff p h e d).symm
  rw [Sv, Subgroup.mem_inf, mem_extensionNormalizer_iff, mem_extensionNormalizer_iff e V]
  refine ⟨fun a => ⟨hN, fun d => ?_⟩, fun a d => ?_⟩
  · rw [← hV, Subgroup.mem_inf, Subgroup.mem_inf, ProfiniteSurfaceGroupLocal.TowerChain.as_iff p h, ← a d]
  · rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff,
      (MulAut.conjNormal e : MulAut π.ker).surjective.forall (p := fun w : π.ker => w ∈ V ↔
        MulAut.conjNormal e d * w * (MulAut.conjNormal e d)⁻¹ ∈ V)]
    refine forall_congr' fun w => ?_
    rw [← map_inv, ← map_mul, ← map_mul, ← a.2, ← a.2]
end

section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
  {π : E →* Γ} {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker}
  (hI : In p) (hp : p ≠ 2) (hA : LevelTreeComparison.IsMarkedProfiniteSurfaceExtension p π α β x)
include hI hp hA

theorem exists_tower_at_vertex_genus_formula {N V : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) (hV : V ∈ LevelVertices π x N) {de : ℕ}
    (rk : HasCharacterRank p (Op p ⊤) (Im p ⊤ V) (de + 1)) {KK : Type} [Field KK] [Algebra (Qb p) KK] (ac : Sv π N V →* RingAut KK)
    (tw : Tw π x N V ac) : ∃ (hh : ∀ a : nz V, ((a : π.ker) : E) ∈ Sv π N V) (γ m : ℕ) (z : Fin m → nz V)
      (X : Fin m → Subgroup π.ker), LevelTreeComparison.LsF π x N V (nz V) (Op p N) z X ∧
      IsGaloisTowerRamifiedAtCusps (Qb p) (LevelTreeComparison.rs π ac (nz V) hh) ((Op p N).subgroupOf (nz V)) z γ ∧ 2 * γ + m = de + 2 := by
  have hu := (levelImage_mem_vertices_and_relIndex_mul_rank hI hp hA h le_top).2 V hV
  obtain ⟨r, V0, d0, d1, d2, -⟩ := (hI.one hp Γ E π g n α β x hA N h.1).2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨i, ⟨u, -, e⟩, -⟩ := d2 V hV
  have rk' : HasCharacterRank p (Op p N) V (d0 i + 1) := e ▸ quotientRank_conj p (normal_pResidual_of_normalLevel h) u (d1 i).2.2
  have ks : LevelTreeComparison.CentraliserModProPResidual₂ p N V ⊓ ⊤ = Op p N := by
    rw [inf_top_eq]
    refine le_antisymm ((Subgroup.closure_le _).2 fun s hs => hI.f hp Γ E π g n α β x hA N h.1 V hV s trivial hs)
      fun s hs => Subgroup.subset_closure ⟨le_normalizer_deeperLevel h ⊤ trivial, fun d _ => ?_⟩
    simpa [mul_assoc] using mul_mem hs ((normal_pResidual_of_normalLevel h).conj_mem _ (inv_mem hs) d)
  have := ((hI.rh hp Γ E π g n α β x hA ⊤ N V h.1 le_top (le_normalizer_deeperLevel h ⊤) hV hu.1 de _ rk rk').2
    (by rw [ks, Subgroup.relIndex_self, one_mul]; exact hu.2 _ _ rk rk')).2.2 KK ac tw
  rw [ks] at this
  have key : ∀ A : Subgroup π.ker, A = nz V → (∃ (hh : ∀ a : A, ((a : π.ker) : E) ∈ Sv π N V) (γ m : ℕ) (z : Fin m → A)
      (X : Fin m → Subgroup π.ker), LevelTreeComparison.LsF π x N V A (Op p N) z X ∧
      IsGaloisTowerRamifiedAtCusps (Qb p) (LevelTreeComparison.rs π ac A hh) ((Op p N).subgroupOf A) z γ ∧ 2 * γ + m = de + 2) →
      ∃ (hh : ∀ a : nz V, ((a : π.ker) : E) ∈ Sv π N V) (γ m : ℕ) (z : Fin m → nz V)
      (X : Fin m → Subgroup π.ker), LevelTreeComparison.LsF π x N V (nz V) (Op p N) z X ∧
      IsGaloisTowerRamifiedAtCusps (Qb p) (LevelTreeComparison.rs π ac (nz V) hh) ((Op p N).subgroupOf (nz V)) z γ ∧ 2 * γ + m = de + 2 := by
    rintro A rfl
    exact id
  exact key _ (top_inf_eq _) this
theorem malnormal_cusps_at_vertex {N : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) {k : ℕ} {S : Sk k n} {V : Fin (S.r + 1) → Subgroup π.ker}
    {X : GraphFlag k n → Subgroup π.ker} {t : Fin k → π.ker} (c : Fam π x N S.vx V X t) (v : Fin (S.r + 1))
    (w : Fin (S.nv v) → nz (V v)) (hJ : ∀ j : Fin (S.nv v), Cyc (w j : π.ker) ⊔ Op p N = nz (X (S.ev v j).1)) :
    Mal ((Op p N).subgroupOf (nz (V v))) w := by
  have cF := mem_flags_of_representativeFamily hI hp hA h.1 c
  have bV := isClosed_and_selfNormalizing_of_vertex_or_flag hI hp hA h.1 (Or.inl (c.vt v))
  have bX := fun b : GraphFlag k n => isClosed_and_selfNormalizing_of_vertex_or_flag hI hp hA h.1 (Or.inr (cF b))
  have oN := normal_pResidual_of_normalLevel h
  have hR : Op p N ≤ nz (V v) := bV.2.1.le.trans Subgroup.le_normalizer
  refine ⟨fun j d => ?_, fun j j' f d => ?_⟩
  · have d1 : (w j : π.ker) ∈ Op p N := d
    have := hJ j
    rw [sup_eq_right.2 (TreeMatching.procyclic_le_of_isClosed (isClosed_pResidual₂ p (Subgroup.isClosed_of_isOpen N h.1)) d1)] at this
    exact (bX _).2.1.not_ge (Subgroup.le_normalizer.trans this.ge)
  · have le : ∀ i : Fin (S.nv v), X (S.ev v i).1 ≤ V v := fun i => by
      have := c.le (S.ev v i).1; rwa [(S.ev v i).2] at this
    have d1 : cj (f : π.ker) (nz (X (S.ev v j).1)) ≤ nz (X (S.ev v j').1) := by
      rw [← hJ j, ← hJ j', conjugate_sup, conjSubgroup_eq_self_of_normal _ oN]
      refine sup_le ?_ le_sup_right
      rintro _ ⟨u, hu, rfl⟩
      have w1 : u ∈ nz (V v) := TreeMatching.procyclic_le_of_isClosed (K := nz (V v)) (LevelGroups.isClosed_normalizer_of_isClosed₅ bV.1) (w j).2 hu
      exact (mem_procyclic_sup_subgroupOf_iff oN hR (w j') (f * ⟨u, w1⟩ * f⁻¹)).1 (d ⟨u, w1⟩ ((TreeMatching.mem_procyclic_subtype_iff _ (w j)).2 hu))
    have d2 : cj (f : π.ker) (X (S.ev v j).1) ≤ X (S.ev v j').1 := by
      rw [← (bX (S.ev v j).1).2.2.2, conjugate_inf, conjSubgroup_eq_self_of_normal _ (ProfiniteSurfaceGroupLocal.TowerChain.as_normal p h)]
      exact (inf_le_inf_left _ d1).trans (bX (S.ev v j').1).2.2.2.le
    have d3 := innerConj_mem_flags hI hp hA h (f : π.ker) (cF (S.ev v j).1)
    have d4 : cj (f : π.ker) (X (S.ev v j).1) = X (S.ev v j').1 := by
      by_contra hn
      have := (hI.one hp Γ E π g n α β x hA N h.1).2.2.2.1 _ d3 _ (cF _) hn
      rw [inf_eq_left.2 d2] at this
      exact (isClosed_and_selfNormalizing_of_vertex_or_flag hI hp hA h.1 (Or.inr d3)).2.1.ne' this
    obtain rfl : j = j' := (S.ev v).injective (Subtype.ext ((c.allF _ (c.vt v) _ (cF _) (le j')).unique
      ⟨f, by rw [(S.ev v j).2, (mem_normaliser_iff_conjugate_eq _ _).1 f.2], d4.symm⟩ ⟨1, by rw [conjugate_one₂, (S.ev v j').2], by rw [conjugate_one₂]⟩))
    refine ⟨rfl, (mem_procyclic_sup_subgroupOf_iff oN hR _ _).2 ?_⟩
    rw [hJ j]
    exact (mem_normaliser_iff_conjugate_eq _ _).2 d4
end

theorem levelFields_statement {p : ℕ} [Fact p.Prime] : LevelFieldsStatement p := by
  intro hI hp Γ E _ _ _ _ _ _ π g n α β x k S N V X t hA h h3 c rk
  have cF := mem_flags_of_representativeFamily hI hp hA h.1 c
  have bV := fun v : Fin (S.r + 1) => isClosed_and_selfNormalizing_of_vertex_or_flag hI hp hA h.1 (Or.inl (c.vt v))
  have bX := fun b : GraphFlag k n => isClosed_and_selfNormalizing_of_vertex_or_flag hI hp hA h.1 (Or.inr (cF b))
  have oN := normal_pResidual_of_normalLevel h
  have hR : ∀ v : Fin (S.r + 1), Op p N ≤ nz (V v) := fun v => (bV v).2.1.le.trans Subgroup.le_normalizer
  choose KK _ _ ac tw using fun v : Fin (S.r + 1) => (hI.tw hp Γ E π g n α β x hA N h.1 _ (c.vt v)).1
  choose hh γ m z X0 l gt nm using fun v : Fin (S.r + 1) => exists_tower_at_vertex_genus_formula hI hp hA h (c.vt v) (rk v) (ac v) (tw v)
  choose σ a a1 a2 using fun v : Fin (S.r + 1) => exists_equiv_flags_at_vertex_conj c cF v (fun _ => Iff.rfl) (l v)
  have key : ∀ (v : Fin (S.r + 1)) (b : {b : GraphFlag k n // S.vx b = v}),
      nz (X b.1) = cj (a v b) (Cyc (z v (σ v b) : π.ker) ⊔ Op p N) := fun v b => by
    have e : nz (X b.1) ≤ nz (V v) := by have := c.normaliser_le b.1; rwa [b.2] at this
    rw [← ((l v).1 _).2.2, conjugate_inf, ← normaliser_conjugate, ← normaliser_conjugate, ← a2, (mem_normaliser_iff_conjugate_eq _ _).1 (a1 v b), inf_eq_right.2 e]
  have hy0 : ∀ b : GraphFlag k n, ∃ y : π.ker, Cyc y ⊔ Op p N = nz (X b) := fun b =>
    ⟨_, by rw [key _ ⟨b, rfl⟩, conjugate_sup, conjSubgroup_eq_self_of_normal _ oN, ← procyclic_conj_eq_conjugate]⟩
  choose y hJ using hy0
  have hy : ∀ b : GraphFlag k n, y b ∈ nz (V (S.vx b)) := fun b =>
    c.normaliser_le b (hJ b ▸ Subgroup.mem_sup_left (TreeMatching.self_mem_procyclic₂ _))
  have sv := fun v : Fin (S.r + 1) => extensionNormalizer_normalizer_eq_vertexStabilizer h (bV v).2.2.2
  refine ⟨⟨Op p N, fun v => nz (V v), y, hy, t, KK, fun v => (ac v).comp (Subgroup.inclusion (sv v).le)⟩,
    ⟨rfl, hJ, rfl, fun v => ⟨rfl, sv v, ac v, tw v, fun e e' d => congrArg (ac v) (Subtype.ext d)⟩⟩,
    fun v => ⟨fun e => (tw v).1 ⟨e.1, (sv v).le e.2⟩, fun w => ((tw v).2.1 w).preimage
      (continuous_subtype_val.subtype_mk fun e => (sv v).le e.2), ?_,
      malnormal_cusps_at_vertex hI hp hA h c v (S.yv (fun v => nz (V v)) y hy v) fun j => hJ _⟩⟩
  · have e1 : m v = S.nv v := by simpa using (Fintype.card_congr ((S.ev v).trans (σ v))).symm
    have e2 : γ v = S.gv v := by have := nm v; have := h3 v; omega
    rw [← e2]
    refine ChainLimit.lm_gt (κ := MonoidHom.id _) ⟨continuous_id, fun _ => Iff.rfl, fun f => ⟨f, by simp⟩,
      (S.ev v).trans (σ v), fun j => ⟨a v (S.ev v j), a1 v _⟩, fun j f => ?_⟩ (fun _ => rfl) (gt v)
    refine (mem_procyclic_sup_subgroupOf_iff oN (hR v) _ f).trans (Iff.trans ?_ (mem_procyclic_sup_subgroupOf_iff oN (hR v) _ _).symm)
    show (f : π.ker) ∈ Cyc (y (S.ev v j).1) ⊔ Op p N ↔ _
    rw [hJ, key, mem_conjugate_iff]
    exact Iff.rfl

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain
