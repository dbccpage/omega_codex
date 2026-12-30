import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.SoftComplexes.CompactSupportSections
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Desc
open SoftComplexes SoftComplexes.Fine
variable {Y A B ι : Type} [TopologicalSpace Y] [T3Space Y] [AddCommGroup A] [AddCommGroup B] {P : Fine Y A} {Q : Fine Y B} {k : ℤ} {a : A} {y : Y} {l : Filter ι}

theorem null_near (ha : a ∈ P.C k) (h : a ∈ P.N y) : ∀ᶠ z in l ×ˢ 𝓝 y, a ∈ P.N z.2 :=
  (eventually_of_mem ((P.supp ha).isClosed.compl_mem_nhds (not_not.2 h)) fun _ => not_not.1).prod_inr l

variable [l.NeBot]
theorem killed {T : ι → A →+ A} (hT : ∀ i, P.Hom P (T i)) (low : P.From 0) (kill : ∀ y j c, P.Cyc y j c → ∀ᶠ z in l ×ˢ 𝓝 y, P.Bd z.2 j (T z.1 c))
    (n : ℕ) (hn : k < n) (ha : a ∈ P.C k) (h : ∀ y, P.Cyc y k a) : ∃ s : List ι, P.IsGlobalBoundary k (s.foldr (T · ·) a) := by
  induction n generalizing A k with
  | zero => exact ⟨[], 0, by simp [low k hn a ha]⟩
  | succ n ih =>
    obtain ⟨i, b⟩ := (Eventually.curry ((P.supp ha).mem_prod_nhdsSet_of_forall fun y _ => kill y k a (h y))).exists
    obtain ⟨I, _, F, b, pr⟩ := exists_prims ((hT i).mem ha) fun y =>
      (em (a ∈ P.N y)).elim (fun m => ⟨0, by simpa using (hT i).null ha m⟩) (b.self_of_nhdsSet y)
    obtain ⟨s, e⟩ := ih (fun i => (hT i).quot) low.quot (fun y j c h => by
      simp only [bd_quot, eventually_all]
      intro u v
      by_cases m : y ∈ F u ∧ y ∈ F v
      · exact (kill _ _ _ (h.diff m)).mono fun _ h _ => by simpa using h
      · exact eventually_of_mem (tendsto_snd (((F u).isClosed.inter (F v).isClosed).compl_mem_nhds m)) fun _ n m => (n m).elim) (by omega) pr.mem pr.cyc
    refine ⟨s ++ [i], Prims.ex ?_ e⟩
    clear e
    induction s with
    | nil => exact pr
    | cons j s ih => exact ih.map (hT j)

theorem compare_mean {T : A →+ B} (t : P.Hom Q T) (lP : P.From 0) (lQ : Q.From 0) {E : ι → B →+ B} (hE : ∀ i, Q.Hom Q (E i)) (fix : ∀ i a, E i (T a) = T a)
    (inj : ∀ y j c, P.Cyc y j c → Q.Bd y j (T c) → P.Bd y j c)
    (surj : ∀ y j e, Q.Cyc y j e → e ∉ Q.N y → ∃ i c, P.Cyc y j c ∧ Q.Bd y j (E i e - T c) ∧ ∀ᶠ z in l ×ˢ 𝓝 y, Q.Bd z.2 j (E z.1 e - E i e))
    (ha : a ∈ P.C k) {e} (he : e ∈ Q.C (k - 1)) (h : ∀ y, P.d a ∈ P.N y ∧ T a - Q.d e ∈ Q.N y) :
    ∃ b ∈ P.C (k - 1), (∀ y, a - P.d b ∈ P.N y) ∧ ∃ s : List ι, Q.IsGlobalBoundary (k - 1) (s.foldr (E · ·) e - T b) := by
  have surj (y j e) (h : Q.Cyc y j e) : ∃ c, P.Cyc y j c ∧ ∀ᶠ z in l ×ˢ 𝓝 y, Q.Bd z.2 j (E z.1 e - T c) := by
    by_cases m : e ∈ Q.N y
    · exact ⟨0, by simp [Cyc], (null_near h.1 m).mono fun z m => ⟨0, by simpa using (hE _).null h.1 m⟩⟩
    obtain ⟨i, c, cy, ⟨b, m, n⟩, ev⟩ := surj y j e h m
    refine ⟨c, cy, ?_⟩
    filter_upwards [ev, null_near (sub_mem (sub_mem ((hE i).mem h.1) (t.mem cy.1)) (d_mem' m)) n] with z ⟨b', m', n'⟩ n
    exact ⟨_, add_mem m m', meq (add_mem n n')⟩
  have hd (x) : t.cone.d x = (P.d x.1, T x.1 - Q.d x.2) := rfl
  obtain ⟨s, b, m, n⟩ := killed (P := t.cone) (l := l) (k := k) (a := (a, e)) (T := fun i => .prodMap (.id A) (E i))
    (fun i => ⟨fun h => ⟨h.1, (hE i).mem h.2⟩, fun h n => ⟨n.1, (hE i).null h.2 n.2⟩,
      fun y h => ⟨by simp [hd], meq (neg_mem ((hE i).d y h.2)) (by simp [hd, fix])⟩⟩)
    (fun j l a m => Prod.ext (lP j l _ m.1) (lQ _ (by omega) _ m.2)) (fun y j x ⟨⟨m₁, m₂⟩, n₁, n₂⟩ => by
      obtain ⟨b, m, n⟩ := inj y j x.1 ⟨m₁, n₁⟩ ⟨_, m₂, n₂⟩
      obtain ⟨c, cy, ev⟩ := surj y (j - 1) (x.2 - T b) ⟨sub_mem m₂ (t.mem m), meq (sub_mem (t.prim m₁ m n) n₂) (by simp [hd])⟩
      filter_upwards [ev, null_near (sub_mem m₁ (d_mem' m)) n, null_near (P.d_mem cy.1) cy.2] with z ⟨b', m', n'⟩ u v
      exact ⟨(b + c, -b'), ⟨add_mem m cy.1, (Q.C _).neg_mem m'⟩, meq (sub_mem u v) (by simp [hd]; abel), meq n' (by simp [hd, fix]; abel)⟩)
    (k.toNat + 1) (by omega) ⟨ha, he⟩ fun y => ⟨⟨ha, he⟩, h y⟩
  have : s.foldr (fun i x => AddMonoidHom.prodMap (.id A) (E i) x) (a, e) = (a, s.foldr (E · ·) e) := by
    clear n; induction s with
    | nil => rfl
    | cons i s ih => rw [List.foldr_cons, ih]; rfl
  rw [this] at n
  exact ⟨b.1, m.1, fun y => (n y).1, s, -b.2, neg_mem m.2, fun y => meq (n y).2 (by simp [hd]; abel)⟩
end ArtinSoluble.L.BerkovichSpaces.Desc
