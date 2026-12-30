import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.LevelGraphIdentification.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.LevelIdentification.Nodes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.LevelIdentification.BivalentVertices

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
end AbsoluteGrothendieck.ClosedGroupLevels.Id
namespace AbsoluteGrothendieck.ClosedGroupLevels.Id.Bd
end AbsoluteGrothendieck.ClosedGroupLevels.Id.Bd

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous procyclic_cuspElement_eq_inf cu_mem_of_isOpen)
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}
variable {L : Lv x N} {k k' : ℕ} {G : CuspidalGraphOfGroups L.F1 k L.n1} {A : Fin (G.r + 1) → Subgroup π.ker}
  {X : GraphFlag k L.n1 → Subgroup π.ker} {G' : CuspidalGraphOfGroups L.F1 k' L.n1} {φ : Fin (G'.r + 1) → Fin (G.r + 1)}
namespace Bd
variable (h : Bd π N' L G A X G' φ)
include h

theorem id_fg (hV : ({ L with k := k', G := G' } : Lv x N).ed = LevelEdges₂ π x N) (hC : L.cu = LevelCusps₂ π x N) (Y : Subgroup π.ker) :
    Y ∈ LevelFlags₂ π x N ↔ ∃ (f : L.F1) (b' : GraphFlag k' L.n1), Y = L.pre (cj f (Cyc (G'.y b'))) := by
  rw [LevelFlags₂, ← hV, ← hC]
  constructor
  · rintro (⟨e, f, rfl⟩ | ⟨j, f, rfl⟩)
    · exact ⟨f, Sum.inl (e, true), rfl⟩
    · obtain ⟨t, ht⟩ := id_cc.1 (id_cc_symm (h.good.1.2.2 j))
      exact ⟨f * t, Sum.inr j, by rw [ht, cj_mul_left]⟩
  · rintro ⟨f, b', rfl⟩
    rcases h.flag_conj_edge_or_cusp b' with ⟨e, he⟩ | ⟨j, he⟩ <;> obtain ⟨t, ht⟩ := id_cc.1 he
    · exact Or.inl ⟨e, f * t, by rw [ht, cj_mul_left]; rfl⟩
    · exact Or.inr ⟨j, f * t, by rw [ht, cj_mul_left]⟩
theorem id_four (hp : p ≠ 2) {m : N} {w : Fin (G'.r + 1)} {Y : Subgroup π.ker} {f : L.F1} {b' : GraphFlag k' L.n1}
    (hY : Y = L.pre (cj f (Cyc (G'.y b')))) (y1 : Y ≠ Op p N) (y2 : N ⊓ nz Y = Y)
    (hle : Y ≤ L.pre (cj (L.q m) (G.D (φ w)))) :
    ∃ X' ∈ LevelFlags₂ π x N', X' ≤ cj (m : π.ker) (A (φ w)) ∧ Im p N X' = Y ∧
      ∀ X'' ∈ LevelFlags₂ π x N', X'' ≤ cj (m : π.ker) (A (φ w)) → Im p N X'' = Y →
        ∃ o ∈ Op p N ⊓ nz (cj (m : π.ker) (A (φ w))), X'' = cj o X' := by
  have hU := h.is.2.1
  rw [hY, levelPreimage_le_iff L hU.2.1, ← h.eD, ← cj_le_cj_iff (f := f⁻¹), cj_inv_cj₂, ← cj_mul_left] at hle
  obtain ⟨b2, rfl, d, hd, e1⟩ := id_rig h.rig h.good.1.2.1 (fun h0 => y1 (by
    rw [hY, h0, ← levelPreimage_bot L hU]; exact congrArg _ (Subgroup.map_bot _))) hle
  obtain ⟨b, hb, d', hd', e2⟩ := h.g6 b2
  have hdd := mul_mem hd hd'
  rw [h.eD, (h.hD _).1] at hdd
  obtain ⟨a, ha, e3⟩ := hdd
  replace ha : (a : π.ker) ∈ N ⊓ nz (A (φ (G'.vx b2))) := ha
  have e4 : Im p N (cj (m : π.ker) (cj (a : π.ker) (X b))) = Y := by
    rw [stabiliserImage_conj m.2, ← h.preimage_conj_flag_eq_image, ← pre_cj_q_eq_cj_pre, hY, e1, e2, e3, ← conjSubgroup_cyc, ← cj_mul_left, ← cj_mul_left, ← cj_mul_left]
    congr 2; group
  have f1 := h.c.conj_mem_levelFlags_of_pair m.2 (h.c.conj_mem_levelFlags_of_pair a.2 (h.fl b).1)
  have f2 : cj (m : π.ker) (cj (a : π.ker) (X b)) ≤ cj (m : π.ker) (A (φ (G'.vx b2))) := by
    rw [cj_le_cj_iff, ← mem_normaliser_iff_conj_eq.1 ha.2, cj_le_cj_iff, ← hb]; exact (h.fl b).2.1
  refine ⟨_, f1, f2, e4, fun X2 x1 x2 x3 => ?_⟩
  obtain ⟨b3, hb3, s, hs, rfl⟩ := h.id_at m.2 x1 x2 (x3 ▸ y1)
  have e5 := x3.trans e4.symm
  rw [stabiliserImage_conj m.2, stabiliserImage_conj m.2, cj_eq_cj_iff, ← h.preimage_conj_flag_eq_image a, ← h.preimage_conj_flag_eq_image ⟨s, hs.1⟩, levelPreimage_inj L hU.2.1] at e5
  obtain rfl := id_big_inj hp h.is.2.2.1 (h.str.1 _).1 ((h.big _).2 ⟨_, rfl⟩) hb3 hb
    ((h.hD _).1 ▸ ⟨⟨s, hs.1⟩, hs, rfl⟩) ((h.hD _).1 ▸ ⟨a, ha, rfl⟩) e5
  have h2 := id_stab m.2 ((N ⊓ nz _).mul_mem hs ((N ⊓ nz _).inv_mem ha))
  have e6 : cj ((m : π.ker) * (s * (a : π.ker)⁻¹) * (m : π.ker)⁻¹) (cj (m : π.ker) (cj (a : π.ker) (X b3))) =
      cj (m : π.ker) (cj s (X b3)) := by rw [cj_mul_left, cj_inv_cj₂, cj_mul_left, cj_mul_left, cj_inv_cj₂]
  obtain ⟨o, ho, e7⟩ := h.c.id_U f1 (h.c.conj_mem_levelVertices_of_pair m.2 (h.rp.1 _).1) f2 (e4 ▸ y1) h2.2 (by
    rw [e4, ← y2]
    refine ⟨h2.1, mem_normaliser_iff_conj_eq.2 ?_⟩
    rw [← e4, ← stabiliserImage_conj h2.1, e6, x3, e4])
  exact ⟨o, ho, e6.symm.trans e7⟩
theorem id_uniq {m m2 : N} {w w2 : Fin (G'.r + 1)}
    (e : L.pre (cj (L.q m2) (G.D (φ w2))) = L.pre (cj (L.q m) (G.D (φ w)))) :
    ∃ o ∈ Op p N, cj (m2 : π.ker) (A (φ w2)) = cj o (cj (m : π.ker) (A (φ w))) := by
  rw [levelPreimage_inj L h.is.2.1.2.1, ← h.eD, ← h.eD] at e
  obtain ⟨rfl, a⟩ := h.rig.1 w w2 ((L.q m)⁻¹ * L.q m2) fun d hd =>
    mem_cj_iff.1 (by rw [cj_mul_left, e, cj_inv_cj₂]; exact hd)
  rw [← map_inv, ← map_mul, ← mem_pre', h.eD, (h.hD _).2] at a
  obtain ⟨o, ho, s, hs, e2⟩ := id_mem_Im.1 a
  refine ⟨_, conj_mem_proPResidual (Subgroup.le_normalizer m.2) ho, ?_⟩
  have e3 : (m2 : π.ker) = m * o * s := by rw [mul_assoc, ← e2]; simp
  rw [cj_mul_left, cj_inv_cj₂, e3, cj_mul_left, mem_normaliser_iff_conj_eq.1 hs.2]
end Bd
end
variable (p : ℕ) [Fact p.Prime]
theorem id_main (hLv : LevelTrees p) (h1 : OneCaseStatement p) (hD : InvertedEdgeVanishes p) (hE : Eq_Cut p) (hB : Bld_Cut p)
    (hG : Good_Cut p) (hF : Fix_Cut p) (hl : FewerEdgesLargerVertexGroups₂ p) (hN : VertexImageHasNoNode p) : Id_Cut p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA N N' _ _ ho hle hn
  have : CompactSpace π.ker := id_ker hA.2.1
  have c : Cx π x N N' := levelPairProperties_of_isOpen hLv h1 hD hp hA ho hle hn
  have hoN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono hle ho
  obtain ⟨o1, ⟨L, hL⟩, l3, -⟩ := hLv hp Γ E π g n α β x hA N hoN
  obtain ⟨k, G, A, X, b1, b2, b8, b3, b4, b5, b6, b7⟩ := hB hp Γ E π g n α β x hA N N' ho hle hn L hL
  obtain ⟨k', G', φ, g1, g2, -, g4, g5, g6, g7⟩ :=
    hG hp L.F1 L.g1 L.n1 L.α1 L.β1 L.y k G hL.2.2.1 hL.2.2.2.2.2.1 b1 b2 b8 b3
  have h : Bd π N' L G A X G' φ := ⟨c, hL, b1, b4, b5, b6, b7, g1, g2, g4, g5, g6, g7⟩
  obtain ⟨-, i1, i2, -⟩ := l3 _ (h.id_nodes hp hF hl o1 (hLv hp Γ E π g n α β x hA N' ho).1
    (hN hp Γ E π g n α β x hA N N' ho hle hn L hL))
  have hFg := h.id_fg i2 (l3 L hL).2.2.2
  have hV : ∀ V : Subgroup π.ker, V ∈ LevelVertices₂ π x N ↔ ∃ (v : Fin (G'.r + 1)) (f : L.F1), V = L.pre (cj f (G'.D v)) :=
    fun V => by rw [← i1]; rfl
  obtain ⟨a1, a2, -⟩ := h1 hp Γ E π g n α β x hA N hoN
  have e1 := (hE hp Γ E π g n α β x hA N N' ho hle hn).1
  have c2 : ∀ X' ∈ LevelFlags₂ π x N', Im p N X' ∈ LevelFlags₂ π x N ∨ Im p N X' = Op p N := fun Y hY =>
    or_iff_not_imp_right.2 fun hi => (hFg _).2 (h.id_down hY hi)
  have key : ∀ V' ∈ LevelVertices₂ π x N', Im p N V' ≠ Op p N →
      (Im p N V' ∈ LevelVertices₂ π x N ∧ ∃ (m : N) (w : Fin (G'.r + 1)), V' = cj (m : π.ker) (A (φ w)) ∧
        Im p N V' = L.pre (cj (L.q m) (G.D (φ w)))) ∨
      (Im p N V' ∈ LevelFlags₂ π x N ∧ ∃ (m : N) (v : Fin (G.r + 1)), V' = cj (m : π.ker) (A v) ∧ Mid G v) := by
    intro V' hV' hi
    obtain ⟨m, v, r1, r2⟩ := h.exists_conj_vertex_of_alive (by_contra fun h0 => hi (e1 V' hV' h0))
    rcases (b1.1 v).2 with hb | hb
    · obtain ⟨w, rfl⟩ := (g5 v).1 hb
      exact Or.inl ⟨(hV _).2 ⟨w, _, by rw [r2, g4]⟩, m, w, r1, r2⟩
    · obtain ⟨X1, x1, -, -, -, -, x2, -⟩ := h.id_five m.2 hb
      rw [← r1] at x2
      exact Or.inr ⟨x2 ▸ (c2 X1 x1).resolve_right (x2 ▸ hi), m, v, r1, hb⟩
  have big : ∀ V' ∈ LevelVertices₂ π x N', Im p N V' ∈ LevelVertices₂ π x N → ∃ (m : N) (w : Fin (G'.r + 1)),
      V' = cj (m : π.ker) (A (φ w)) ∧ Im p N V' = L.pre (cj (L.q m) (G.D (φ w))) := fun V' hV' hi =>
    ((key V' hV' (a1 _ (Or.inl hi)).2.1.ne').resolve_right fun h0 => (a2 _ hi).1 h0.1).2
  refine ⟨fun V' hV' => ?_, c2, fun V hv => ?_, fun V' hV' hi => ?_, fun V' hV' hi => ?_⟩
  · by_cases hi : Im p N V' = Op p N
    · exact Or.inr (Or.inr hi)
    · exact (key V' hV' hi).imp And.left fun h0 => Or.inl h0.1
  · obtain ⟨w, f, rfl⟩ := (hV V).1 hv
    obtain ⟨m, rfl⟩ := hL.2.1.2.1 f
    exact ⟨_, c.conj_mem_levelVertices_of_pair m.2 (b4.1 (φ w)).1, by rw [pre_cj_q_eq_cj_pre, g4, (b5 _).2, stabiliserImage_conj m.2]⟩
  · obtain ⟨m, w, r1, r2⟩ := big V' hV' hi
    refine ⟨fun V2 v1 v2 => ?_, fun Y hY hle => ?_⟩
    · obtain ⟨m2, w2, r3, r4⟩ := big V2 v1 (v2 ▸ hi)
      rw [r1, r3]
      exact h.id_uniq (r4.symm.trans (v2.trans r2))
    · obtain ⟨f, b', e⟩ := (hFg Y).1 hY
      rw [r1]
      exact h.id_four hp e (a1 _ (Or.inr hY)).2.1.ne' (a1 _ (Or.inr hY)).2.2.2 (r2 ▸ hle)
  · obtain ⟨-, m, v, rfl, hb⟩ := (key V' hV' (a1 _ (Or.inr hi)).2.1.ne').resolve_left fun h0 => (a2 _ h0.1).1 hi
    exact h.id_five m.2 hb
end
end AbsoluteGrothendieck.ClosedGroupLevels.Id
