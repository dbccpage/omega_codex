import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Cut
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part06
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.X
open PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
theorem f1_fr (l : BaseFacts) {Q ι : Type} [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q] (x : ι → Q) (h : Free x) : ProfiniteLoopLemmas.Fr (cl (Set.range x)) x := by
  refine ⟨rfl, fun A _ _ a => ?_⟩
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨f, hf⟩ := (l.p2.freenessUniversalProperty Q A ι x).2.1 h a
  classical
  refine ⟨fun g => if h : g ∈ cl (Set.range x) then f ⟨g, h⟩ else 1, ⟨fun a ha b hb => ?_, ?_⟩, fun i => ?_⟩
  · simp only [ha, hb, mul_mem ha hb, dif_pos, ← map_mul]; rfl
  · simpa [Set.preimage] using (isOpen_discrete {(1 : A)}).preimage f.continuous
  · have : x i ∈ cl (Set.range x) := sub_cl ⟨i, rfl⟩
    simp only [this, dif_pos, hf]
theorem f1_basis (l : BaseFacts) {I : Type} [Finite I] [Nontrivial I] (a : M (Option I)) :
    ∃ x : I → G (M (Option I)), (∀ i, IsClusterTwist {none, some i} a (x i)) ∧ Free x ∧ cl (Set.range x) = ForgetKernel .some a := by
  obtain ⟨n, ⟨e0⟩⟩ := Finite.exists_equiv_fin I
  have hn : 2 ≤ n := Fin.nontrivial_iff_two_le.1 e0.symm.nontrivial
  let e : Fin (n + 1) ≃ Option I := finSuccEquivLast.trans e0.symm.optionCongr
  let o : Option I ↪ ℝ := ⟨fun i => ((e.symm i).1 : ℝ), fun i j h => e.symm.injective (Fin.ext (Nat.cast_injective h))⟩
  obtain ⟨g, hg⟩ := (l.p3.fr _ o a).1
  obtain ⟨-, h1, h2, -, h3⟩ := l.p3.sb _ n e o a g hn (fun i j h => by
    show ((e.symm (e i)).1 : ℝ) < (e.symm (e j)).1
    simpa using h) hg
  have e1 : e (Fin.last n) = none := by simp [e]
  have e2 : ∀ i, e (e0 i).castSucc = some i := fun i => by
    show e0.symm.optionCongr (finSuccEquivLast _) = _
    rw [finSuccEquivLast_castSucc, Equiv.optionCongr_apply, Option.map_some, e0.symm_apply_apply]
  refine ⟨_, fun i => by have := h3 (e0 i); rwa [e1, e2] at this, (l.p2.freenessUniversalProperty _ ProfiniteInt₃ _ _).2.2.2.1 h1 I e0.toEmbedding, ?_⟩
  rw [kr_some_eq_pu_none l]
  have : e (Fin.last n) = none := by simp [e]
  rw [← this, ← h2]; congr 1; ext z
  exact ⟨fun ⟨i, hi⟩ => ⟨_, (e0 i).2, hi⟩, fun ⟨i, hi, hz⟩ => ⟨e0.symm ⟨i, hi⟩, by simpa using hz⟩⟩
section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {y : K × K} (a : SurfaceSideData D ι y)
theorem mem_Pq_iff {g : D.GG} : g ∈ a.AuxiliaryProductSubgroup ↔ g.1 = 1 ∧ g.2.1 = 1 ∧ g.2.2 ∈ ForgetKernel .some (a.f2 a.b) := Iff.rfl
theorem f1_H {g : D.GG} (h : g ∈ a.H) : g.1 ∈ ProfiniteFundamentalGroup (a.f0 a.b) ∧ g.2.1 ∈ ProfiniteFundamentalGroup (a.f1 a.b) ∧ g.2.2 ∈ ProfiniteFundamentalGroup (a.f2 a.b) := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨pi_map _ hp, pi_map _ hp, pi_map _ hp⟩
theorem f1_th {m g : D.GG} : g ∈ a.SubgroupOfMeridian m ↔ g ∈ a.H ∧ Commute g.2.1 m.2.1 := by
  simp [SurfaceSideData.SubgroupOfMeridian, Subgroup.mem_prod, Subgroup.mem_centralizer_singleton_iff, Commute, SemiconjBy]
theorem f1_Hc : IsCompact (a.H : Set D.GG) :=
  ((Subgroup.isClosed_topologicalClosure _).isCompact).image a.Φ.continuous
theorem conj_mem_forgetKernel {I : Type} {b : M (Option I)} {g h} (hg : g ∈ ProfiniteFundamentalGroup b) (hh : h ∈ ForgetKernel .some b) : g * h * g⁻¹ ∈ ForgetKernel .some b :=
  ⟨pi_mv hh.1 (mem_Pi.1 hg), (MonoidHom.normal_ker _).conj_mem _ hh.2 _⟩
end
theorem k1_holds₂ : K1 := fun L K _ ι d f h1 h2 h3 h4 h5 D y a _ => by
  have l := L.lib
  haveI := (L.th K ι d f h1 h2 h3 h4 h5 D y a).2.2.1
  obtain ⟨x, x1, x2, x3⟩ := f1_basis l (a.f2 a.b)
  let i : G (M (Option D.Pl)) →ₜ* D.GG := (ContinuousMonoidHom.inr _ _).comp (ContinuousMonoidHom.inr _ _)
  have e : cl (Set.range (i ∘ x)) = a.AuxiliaryProductSubgroup := SetLike.coe_injective (by
    rw [Set.range_comp, ← (l.p1.cl _ _).1 i, x3]
    ext g
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨rfl, rfl, hz⟩, fun h => ⟨g.2.2, h.2.2, Prod.ext h.1.symm (Prod.ext h.2.1.symm rfl)⟩⟩)
  have fr : Free (i ∘ x) := (((l.p2.freenessUniversalProperty _ _ _ (i ∘ x)).2.2.1 ((ContinuousMonoidHom.snd _ _).comp (ContinuousMonoidHom.snd _ _))).1 x2).1
  have cj : ∀ j (z : D.GG), z.1 = 1 → z.2.1 = 1 → IsClusterTwist {none, some j} (a.f2 a.b) z.2.2 → ProfiniteLoopLemmas.IsConjugateIn a.AuxiliaryProductSubgroup z (i (x j)) := fun j z z1 z2 z3 => by
    obtain ⟨c, hc, e⟩ := ((l.p3.cu _ (a.f2 a.b) none (some (some j)) (by simp)).1 _ (x1 j)).2.1 _ z3
    rw [← kr_some_eq_pu_none l] at hc
    exact ⟨i c, ⟨rfl, rfl, hc⟩, by rw [← map_inv, ← map_mul, ← map_mul, ← e]; exact Prod.ext z1 (Prod.ext z2 rfl)⟩
  have le : a.H ⊔ a.AuxiliaryProductSubgroup ≤ (ProfiniteFundamentalGroup (a.f2 a.b)).comap ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)) :=
    sup_le (fun g hg => (f1_H a hg).2.2) fun g hg => hg.2.2.1
  refine ⟨i ∘ x, x1, e ▸ f1_fr l _ fr, ?_, fun g hg j => cj j _ (by simp [i]) (by simp [i]) (isT_mv (x1 j) (mem_Pi.1 (le hg))),
    fun m j z => ⟨fun ⟨z1, c, hc, e⟩ => ⟨z1.1, by simp [e, i], by simp [e, i], e ▸ isT_mv (x1 j) (mem_Pi.1 hc.2.2.1)⟩,
      fun h => ⟨(f1_th a).2 ⟨h.1, h.2.2.1 ▸ Commute.one_left _⟩, cj j z h.2.1 h.2.2.1 h.2.2.2⟩⟩⟩
  have nm : ∀ g ∈ a.H, ∀ h ∈ a.AuxiliaryProductSubgroup, g * h * g⁻¹ ∈ a.AuxiliaryProductSubgroup := fun g hg h hh =>
    (mem_Pq_iff a).2 ⟨by simp [((mem_Pq_iff a).1 hh).1], by simp [((mem_Pq_iff a).1 hh).2.1], conj_mem_forgetKernel (f1_H a hg).2.2 hh.2.2⟩
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ fun g hg h => ⟨nm g hg h, fun hh => by
    simpa [mul_assoc] using nm _ (inv_mem hg) _ hh⟩]
  exact ((f1_Hc a).mul (e ▸ (Subgroup.isClosed_topologicalClosure _).isCompact)).isClosed
end PadicSections.GrothendieckTeichmullerTheory.X
