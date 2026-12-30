import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.CommonVertexKernel.GroupLemmas

namespace AbsoluteGrothendieck.VertexKernelTriviality.CommonVertexKernel
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ}

def dartStabiliser {N : Subgroup F} (X : LevelGraphWithLegs N n) (a : X.Dt) : Subgroup F where
  carrier := {h : F | h ∈ SubgroupNormaliser N ∧ X.ad h a = a}
  one_mem' := ⟨(SubgroupNormaliser N).one_mem, X.ad_N 1 N.one_mem a⟩
  mul_mem' := fun {g h : F} hg hh => ⟨(SubgroupNormaliser N).mul_mem hg.1 hh.1, by rw [X.ad_mul g hg.1 h hh.1, hh.2, hg.2]⟩
  inv_mem' := fun {g : F} hg => ⟨(SubgroupNormaliser N).inv_mem hg.1, by
    have h := X.ad_mul g⁻¹ ((SubgroupNormaliser N).inv_mem hg.1) g hg.1 a
    rw [inv_mul_cancel, X.ad_N 1 N.one_mem, hg.2] at h
    exact h.symm⟩

theorem inv_mul_mem_stabiliser_of_vertexAction_eq {N : Subgroup F} (X : LevelGraphWithLegs N n) {a b : F} (ha : a ∈ SubgroupNormaliser N) (hb : b ∈ SubgroupNormaliser N) {v : X.V}
    (h : X.av a v = X.av b v) : a⁻¹ * b ∈ X.VertexStabiliser v := by
  have hi := (SubgroupNormaliser N).inv_mem ha
  refine ⟨(SubgroupNormaliser N).mul_mem hi hb, ?_⟩
  rw [X.vertexActionMul _ hi _ hb, ← h, ← X.vertexActionMul _ hi _ ha, inv_mul_cancel, X.vertexAction_trivial 1 N.one_mem]

theorem conj_mem_stabiliser_vertexAction {N : Subgroup F} (X : LevelGraphWithLegs N n) {u d : F} (hu : u ∈ SubgroupNormaliser N) {v : X.V} (hd : d ∈ X.VertexStabiliser v) :
    u * d * u⁻¹ ∈ X.VertexStabiliser (X.av u v) := by
  refine ⟨conj_mem_of_mem_normaliser (Subgroup.le_normalizer hu) hd.1, ?_⟩
  rw [← X.vertexActionMul _ (conj_mem_of_mem_normaliser (Subgroup.le_normalizer hu) hd.1) _ hu, inv_mul_cancel_right, X.vertexActionMul _ hu _ hd.1, hd.2]

theorem vertexAction_inv_vertexAction {N : Subgroup F} (X : LevelGraphWithLegs N n) {u : F} (hu : u ∈ SubgroupNormaliser N) (v : X.V) : X.av u⁻¹ (X.av u v) = v := by
  rw [← X.vertexActionMul _ ((SubgroupNormaliser N).inv_mem hu) _ hu, inv_mul_cancel, X.vertexAction_trivial 1 N.one_mem]

theorem vertexAction_src {N : Subgroup F} (X : LevelGraphWithLegs N n) {p g : ℕ} {x : Fin n → F} (hX : X.IsAdmissibleLevelGraph p x g) {h : F} (hh : h ∈ SubgroupNormaliser N)
    (a : X.Dt) : X.av h (X.src a) = X.src (X.ad h a) := by
  unfold LevelGraphWithLegs.src
  rw [(hX.2.1 h hh (X.rev a)).2, (hX.2.1 h hh a).1]

theorem mem_of_mem_vertexKernel_of_pow_mem {N : Subgroup F} (X : LevelGraphWithLegs N n) {p g : ℕ} {x : Fin n → F} (hX : X.IsAdmissibleLevelGraph p x g) {v : X.V} {k : F}
    (hk : k ∈ X.K v) {a : ℕ} (ha : k ^ p ^ a ∈ N) : k ∈ N := by
  obtain ⟨h1, h2, h3, -⟩ := hX.2.2.2.2.2.1 v
  exact mem_of_pow_mem_of_coprime (h3.pow_left a) ha (pow_relIndex_mem_of_le h1 (fun t ht => (h2 ht).1) hk)

theorem exists_mem_notMem_fixing_edges_and_legs (p : ℕ) [Fact p.Prime] {g : ℕ} {x : Fin n → F} {S : Sys F n} {N A N1 : OpenSubgroup F}
    (hS : S.Cmp p x g) (hA : Nle A N) (h1 : Nle N1 N) (hA1 : A ≤ N1) (hP : HasPrimePowerIndex p A N) (hC : Cyq N N1)
    (hF : DartsAndLegsFixed S x N A N1) {s0 : F} (hs : s0 ∈ N) (hs1 : s0 ∉ N1) :
    ∃ x0 ∈ N, x0 ∉ N1 ∧ (∀ e : (S.X N1).Dt, x0 ∈ dartStabiliser (S.X N1) e) ∧
      ∀ (j : Fin n) (f : F), x0 ∈ (S.X N1).VertexStabiliser ((S.X N1).leg j f) := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp
    (ha ▸ Subgroup.relIndex_dvd_of_le_left (L := (N : Subgroup F)) (show (A : Subgroup F) ≤ N1 from hA1))
  obtain ⟨c, hc⟩ := hC
  obtain ⟨x0, hx, hx1, hx2⟩ := exists_common_zpow_mod_subgroup p h1.1 h1.2 hb c hc hs hs1
  have hAN1 : Nle A N1 := ⟨hA1, h1.1.trans hA.2⟩
  refine ⟨x0, hx, hx1, fun e => ?_, fun j f => ?_⟩
  · obtain ⟨⟨d, hd⟩, -⟩ := (hS.2.1 A N1 hAN1).2.2.2.2.2.2.1 e
    obtain ⟨s, hsN, hsn, hsd⟩ := hF.1 d
    obtain ⟨i, u, hu, rfl⟩ := hx2 s hsN hsn
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem (dartStabiliser (S.X N1) e) ⟨h1.2 hsN, hd s ⟨hA.2 hsN, h1.2 hsN⟩ hsd⟩ i)
      ⟨Subgroup.le_normalizer hu, (S.X N1).ad_N u hu e⟩
  · obtain ⟨s, hsN, hsn, hsd⟩ := hF.2 j f
    obtain ⟨i, u, hu, rfl⟩ := hx2 s hsN hsn
    refine Subgroup.mul_mem _ (Subgroup.zpow_mem ((S.X N1).VertexStabiliser _) ⟨h1.2 hsN, ?_⟩ i)
      ⟨Subgroup.le_normalizer hu, (S.X N1).vertexAction_trivial u hu _⟩
    rw [(hS.1 N1).2.2.1 s (h1.2 hsN), ← (hS.1 N1).2.2.2.1 j f _ hsd]
    congr 1
    group

theorem vertex_fixed_of_edges_fixed_of_vertex_fixed {N : Subgroup F} (X : LevelGraphWithLegs N n) {p g : ℕ} {x : Fin n → F} (hX : X.IsAdmissibleLevelGraph p x g) {h : F} (hh : h ∈ SubgroupNormaliser N)
    (hd : ∀ e : X.Dt, X.ad h e = e) {v0 : X.V} (h0 : X.av h v0 = v0) (v : X.V) : X.av h v = v := by
  have hc := hX.2.2.2.2.1 v0 v
  induction hc with
  | refl => exact h0
  | tail _ hs _ =>
    obtain ⟨a, -, rfl, -⟩ := hs
    rw [(hX.2.1 h hh a).2, hd]

end AbsoluteGrothendieck.VertexKernelTriviality.CommonVertexKernel
