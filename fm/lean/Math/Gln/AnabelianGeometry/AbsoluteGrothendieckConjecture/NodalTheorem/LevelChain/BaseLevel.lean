import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.LevelChain.VerticesOverVertices

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im HasCharacterRank LevelVertices LevelEdges LevelCusps LevelFlags Sv Tw cE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
  {π : E →* Γ} {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker}
  (hI : In p) (hp : p ≠ 2) (hA : LevelTreeComparison.IsMarkedProfiniteSurfaceExtension p π α β x)
include hI hp hA

omit hI hp hA in
theorem exists_equiv_flags_at_vertex_conj {N A O : Subgroup π.ker} {k r m : ℕ} {vx : GraphFlag k n → Fin (r + 1)} {V : Fin (r + 1) → Subgroup π.ker}
    {X : GraphFlag k n → Subgroup π.ker} {t : Fin k → π.ker} (c : Fam π x N vx V X t) (cF : ∀ b : GraphFlag k n, X b ∈ LevelFlags π x N)
    (v : Fin (r + 1)) (hAv : ∀ a : π.ker, a ∈ A ↔ a ∈ nz (V v)) {z : Fin m → A} {X0 : Fin m → Subgroup π.ker}
    (l : LevelTreeComparison.LsF π x N (V v) A O z X0) :
    ∃ σ : {b : GraphFlag k n // vx b = v} ≃ Fin m, ∀ b : {b : GraphFlag k n // vx b = v}, ∃ a ∈ A, X b.1 = cj a (X0 (σ b)) := by
  have hle : ∀ b : {b : GraphFlag k n // vx b = v}, X b.1 ≤ V v := fun b => by have := c.le b.1; rwa [b.2] at this
  choose τ h1 h2 using fun b : {b : GraphFlag k n // vx b = v} => l.2 (X b.1) (cF b.1) (hle b)
  refine ⟨Equiv.ofBijective τ ⟨fun b b' e => Subtype.ext ?_, fun j => ?_⟩, h1⟩
  · obtain ⟨a, a1, a2⟩ := h1 b
    obtain ⟨a', a3, a4⟩ := h1 b'
    refine (c.allF _ (c.vt v) _ (cF b.1) (hle b)).unique ⟨1, by rw [conjugate_one₂, b.2], by rw [conjugate_one₂]⟩ ⟨a * a'⁻¹, ?_, ?_⟩
    · rw [b'.2, (mem_normaliser_iff_conjugate_eq _ _).1 ((hAv _).1 (mul_mem a1 (inv_mem a3)))]
    · rw [conjugate_mul₃, a4, conjugate_inv_conjugate, a2, e]
  · obtain ⟨b, ⟨f, f1, f2⟩, -⟩ := c.allF _ (c.vt v) _ (l.1 j).1 (l.1 j).2.1
    have hb : vx b = v := (c.allV _ (c.vt v)).unique ⟨f, f1⟩ ⟨1, by rw [conjugate_one₂]⟩
    rw [hb] at f1
    exact ⟨⟨b, hb⟩, (h2 ⟨b, hb⟩ j ⟨f⁻¹, inv_mem ((hAv f).2 ((mem_normaliser_iff_conjugate_eq _ _).2 f1.symm)), by rw [f2, conjugate_inv_conjugate]⟩).symm⟩
theorem mem_flags_of_representativeFamily {N : Subgroup π.ker} (h : IsOpen (N : Set π.ker)) {k r : ℕ} {vx : GraphFlag k n → Fin (r + 1)}
    {V : Fin (r + 1) → Subgroup π.ker} {X : GraphFlag k n → Subgroup π.ker} {t : Fin k → π.ker} (c : Fam π x N vx V X t) :
    ∀ b : GraphFlag k n, X b ∈ LevelFlags π x N := by
  rintro (⟨e, s⟩ | j)
  · exact Or.inl (c.ed e s)
  · obtain ⟨f, e⟩ := c.cu j
    exact Or.inr (e ▸ ((hI.one hp Γ E π g n α β x hA N h).2.2.2.2.2.2.1 j f).1)
theorem exists_representativeFamily_top (hM : ProfiniteSurfaceGroupLocal.Mal_Cut p) {r : ℕ} (V : Fin (r + 1) → Subgroup π.ker) (v1 : ∀ v : Fin (r + 1), V v ∈ LevelVertices π x ⊤)
    (v2 : ∀ W ∈ LevelVertices π x ⊤, ∃! i : Fin (r + 1), ∃ u ∈ (⊤ : Subgroup π.ker), W = cj u (V i)) :
    ∃ (k : ℕ) (vx : GraphFlag k n → Fin (r + 1)) (X : GraphFlag k n → Subgroup π.ker) (t : Fin k → π.ker), Fam π x ⊤ vx V X t := by
  have h : IsOpenNormalInExtension p π ⊤ := ⟨isOpen_univ, fun _ _ _ => trivial⟩
  haveI := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hA.2.1
  obtain ⟨-, -, -, -, o5, o6, o7, o8, -, ⟨k, C, c1, c2⟩, -⟩ := hI.one hp Γ E π g n α β x hA ⊤ h.1
  have cc : ∀ (j : Fin n) (f : π.ker), (Cyc (f * x j * f⁻¹) ⊓ ⊤) ⊔ Op p ⊤ = cj f (Cyc (x j) ⊔ Op p ⊤) := fun j f => by
    rw [inf_top_eq, procyclic_conj_eq_conjugate, conjugate_sup, conjSubgroup_eq_self_of_normal f (normal_pResidual_of_normalLevel h)]
  have c3 : ∀ j : Fin n, Cyc (x j) ⊔ Op p ⊤ ∈ LevelCusps π x ⊤ := fun j => by
    have := (o7 j 1).1
    rwa [cc, conjugate_one₂] at this
  have mal : Mal (Op p ⊤) x := by
    obtain ⟨-, ⟨L, l⟩, l2, -⟩ := hI.lvl hp Γ E π g n α β x hA ⊤ h.1
    rw [← (l2 L l).1]
    exact (hM hp _ n x ⊤ L.F1 L.q L.g1 L.n1 L.α1 L.β1 L.y L.cb L.tb h.1 inferInstance l.2.1 l.2.2.2.1 l.2.2.2.2.1
      l.2.2.2.2.2.1).1
  choose V1 a1 V2 a2 a3 a4 a5 a6 using fun e : Fin k => o5 (C e) (c1 e)
  choose V3 a7 a8 a9 using fun j : Fin n => o6 _ (c3 j)
  let Cb : GraphFlag k n → Subgroup π.ker := Sum.elim (fun a : Fin k × Bool => C a.1) fun j : Fin n => Cyc (x j) ⊔ Op p ⊤
  let Wb : GraphFlag k n → Subgroup π.ker := Sum.elim (fun a : Fin k × Bool => bif a.2 then V1 a.1 else V2 a.1) V3
  have w1 : ∀ b : GraphFlag k n, Wb b ∈ LevelVertices π x ⊤ ∧ Cb b ≤ Wb b ∧ Cb b ∈ LevelFlags π x ⊤ := by
    rintro (⟨e, _ | _⟩ | j)
    exacts [⟨a2 e, a5 e, Or.inl (c1 e)⟩, ⟨a1 e, a4 e, Or.inl (c1 e)⟩, ⟨a7 j, a8 j, Or.inr (c3 j)⟩]
  choose vx u _ u1 using fun b : GraphFlag k n => (v2 _ (w1 b).1).exists
  have u2 : ∀ b : GraphFlag k n, V (vx b) = cj (u b)⁻¹ (Wb b) := fun b => by rw [u1, conjugate_inv_conjugate]
  have nzs : ∀ Y ∈ LevelFlags π x ⊤, nz Y = Y := fun Y a => by
    have := (isClosed_and_selfNormalizing_of_vertex_or_flag hI hp hA h.1 (Or.inr a)).2.2.2
    rwa [top_inf_eq] at this
  have main : ∀ W ∈ LevelVertices π x ⊤, ∀ Y ∈ LevelFlags π x ⊤, Y ≤ W → ∃! b : GraphFlag k n, ∃ f : π.ker, W = cj f (Wb b) ∧ Y = cj f (Cb b) := by
    intro W a Y b d
    refine existsUnique_of_exists_of_unique ?_ ?_
    · rcases b with b | b
      · obtain ⟨e, ⟨f, -, e1⟩, -⟩ := c2 Y b
        have e2 : C e ≤ cj f⁻¹ W := by rw [← conjugate_inv_conjugate f (C e), ← e1]; exact conjugate_mono₂ _ d
        rcases a6 e _ (innerConj_mem_vertices hI hp hA h f⁻¹ a) (by
          rw [inf_eq_left.2 e2]; exact (isClosed_and_selfNormalizing_of_vertex_or_flag hI hp hA h.1 (Or.inr (Or.inl (c1 e)))).2.1.ne') with e3 | e3
        · exact ⟨Sum.inl (e, true), f, by rw [← conjugate_conjugate_inv₂ f W, e3]; rfl, e1⟩
        · exact ⟨Sum.inl (e, false), f, by rw [← conjugate_conjugate_inv₂ f W, e3]; rfl, e1⟩
      · obtain ⟨j, f, e1⟩ := o8 Y b
        rw [cc] at e1
        exact ⟨Sum.inr j, f, vertex_unique_of_cusp_le hI hp hA h.1 b a (innerConj_mem_vertices hI hp hA h f (a7 j)) d (e1 ▸ conjugate_mono₂ f (a8 j)), e1⟩
    · rintro b1 b2 ⟨f1, e1, e2⟩ ⟨f2, e3, e4⟩
      have e5 : Wb b1 = cj (f1⁻¹ * f2) (Wb b2) := by rw [conjugate_mul₃, ← e3, e1, conjugate_inv_conjugate]
      have e6 : Cb b1 = cj (f1⁻¹ * f2) (Cb b2) := by rw [conjugate_mul₃, ← e4, e2, conjugate_inv_conjugate]
      generalize f1⁻¹ * f2 = f at e5 e6
      rcases b1 with ⟨e, s⟩ | j <;> rcases b2 with ⟨e', s'⟩ | j'
      · obtain rfl : e = e' := (c2 _ (c1 e)).unique ⟨1, trivial, by rw [conjugate_one₂]⟩ ⟨f, trivial, e6⟩
        have hf : f ∈ C e := by rw [← nzs _ (Or.inl (c1 e))]; exact (mem_normaliser_iff_conjugate_eq _ _).2 e6.symm
        rw [conjugate_eq_self_of_mem ((w1 (Sum.inl (e, s'))).2.1 hf)] at e5
        rcases s with _ | _ <;> rcases s' with _ | _
        exacts [rfl, absurd e5.symm (a3 e), absurd e5 (a3 e), rfl]
      · have : cj f⁻¹ (C e) = Cyc (x j') ⊔ Op p ⊤ := by rw [show C e = _ from e6, conjugate_inv_conjugate]; rfl
        exact (not_mem_edges_and_cusps hI hp hA h.1 (innerConj_mem_edges hI hp hA h f⁻¹ (c1 e)) (this ▸ c3 j')).elim
      · exact (not_mem_edges_and_cusps hI hp hA h.1 (innerConj_mem_edges hI hp hA h f (c1 e')) ((show _ = cj f (C e') from e6) ▸ c3 j)).elim
      · refine congrArg Sum.inr (mal.2 j j' f⁻¹ fun z hz => ?_).1
        have : z ∈ cj f (Cb (Sum.inr j')) := e6 ▸ Subgroup.mem_sup_left hz
        rw [inv_inv]; exact (mem_conjugate_iff _ _ _).1 this
  refine ⟨k, vx, fun b => cj (u b)⁻¹ (Cb b), fun e => (u (Sum.inl (e, true)))⁻¹ * u (Sum.inl (e, false)), v1,
    fun e s => innerConj_mem_edges hI hp hA h _ (c1 e), fun j => ⟨(u (Sum.inr j))⁻¹, (cc j _).symm⟩,
    fun b => by rw [u2]; exact conjugate_mono₂ _ (w1 b).2.1, fun e => by rw [conjugate_mul₃, conjugate_conjugate_inv₂]; rfl, fun e d => ?_,
    fun W a => by simpa using v2 W a, fun W a Y b d => ?_, fun b => ?_⟩
  · rw [conjugate_mul₃, ← u1, u2] at d
    have := congrArg (cj (u (Sum.inl (e, true)))) d
    rw [conjugate_conjugate_inv₂, conjugate_conjugate_inv₂] at this
    exact a3 e this
  · refine (existsUnique_congr fun b0 => ⟨fun ⟨f, e1, e2⟩ => ⟨f * u b0, ?_, ?_⟩, fun ⟨f, e1, e2⟩ => ⟨f * (u b0)⁻¹, ?_, ?_⟩⟩).1
      (main W a Y b d)
    · rw [conjugate_mul₃, ← u1, e1]
    · rw [conjugate_mul₃, conjugate_conjugate_inv₂, e2]
    · rw [conjugate_mul₃, ← u2, e1]
    · rw [conjugate_mul₃, e2]
  · rw [nzs _ (innerConj_mem_flags hI hp hA h _ (w1 b).2.2), u2]
    exact (conjugate_mono₂ _ (w1 b).2.1).trans Subgroup.le_normalizer
end

theorem baseLevel_of_malnormality {p : ℕ} [Fact p.Prime] (hM : ProfiniteSurfaceGroupLocal.Mal_Cut p) : Base_Cut p := by
  intro hI hp Γ E _ _ _ _ _ _ π g n α β x hA
  classical
  obtain ⟨r, V, de, d1, d2, d3⟩ := (hI.one hp Γ E π g n α β x hA ⊤ isOpen_univ).2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨k, vx, X, t, c⟩ := exists_representativeFamily_top hI hp hA hM V (fun v => (d1 v).1) d2
  have nV : ∀ v : Fin (r + 1), ⊤ ⊓ nz (V v) = V v := fun v => (isClosed_and_selfNormalizing_of_vertex_or_flag hI hp hA isOpen_univ (Or.inl (c.vt v))).2.2.2
  have : ∀ v : Fin (r + 1), ∃ (gv m : ℕ) (_ : Fin m ≃ {b : GraphFlag k n // vx b = v}), 2 * gv + m = de v + 2 := fun v => by
    obtain ⟨KK, _, _, ac, -, -, _, gv, m, z, X0, l, -, rk⟩ := (hI.tw hp Γ E π g n α β x hA ⊤ isOpen_univ _ (c.vt v)).1
    obtain ⟨σ, -⟩ := exists_equiv_flags_at_vertex_conj c (mem_flags_of_representativeFamily hI hp hA isOpen_univ c) v (fun a => by
      conv_lhs => rw [← nV v]
      simp) l
    have e := Nat.pow_right_injective (Fact.out : p.Prime).two_le (rk.symm.trans (d1 v).2.2)
    have := (d1 v).2.1
    exact ⟨gv, m, σ.symm, by omega⟩
  choose gv nv ev e using this
  have s1 : ∑ v : Fin (r + 1), nv v = 2 * k + n := by
    have a : ∀ v : Fin (r + 1), nv v = Fintype.card {b : GraphFlag k n // vx b = v} := fun v => by
      simpa using Fintype.card_congr (ev v)
    simp only [a]
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv vx)]
    simp [mul_comm]
  have s2 : ∑ v : Fin (r + 1), (2 * gv v + nv v) = ∑ v : Fin (r + 1), (de v + 2) := Finset.sum_congr rfl fun v _ => e v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, s1, d3] at s2
  simp only [Subgroup.index_top, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at s2
  have h3 := hA.2.2.2.2.1
  refine ⟨k, ⟨r, vx, gv, nv, ev⟩, V, X, t, ⟨?_, fun v => ?_⟩, c, fun v => ?_⟩
  · show (∑ v : Fin (r + 1), gv v) + k = g + r
    omega
  · show 3 ≤ 2 * gv v + nv v
    have := (d1 v).2.1
    have := e v
    omega
  · show HasCharacterRank p _ (Im p ⊤ (V v)) (2 * gv v + nv v - 2 + 1)
    rw [Im, nV, sup_eq_left.2 (isClosed_and_selfNormalizing_of_vertex_or_flag hI hp hA isOpen_univ (Or.inl (c.vt v))).2.1.le, e]
    exact (d1 v).2.2

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain
