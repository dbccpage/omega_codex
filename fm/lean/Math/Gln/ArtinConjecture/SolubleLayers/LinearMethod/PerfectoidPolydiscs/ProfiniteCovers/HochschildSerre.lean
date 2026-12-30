import Mathlib
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Tr
variable {X Y W W' : Type} [AddCommGroup W] [AddCommGroup W']

def faces : List X → (List X → W) →+ W
  | [] => 0
  | x :: l => Pi.evalAddMonoidHom (fun _ => W) l - (faces l).comp (.mk' (fun c l => c (x :: l)) fun _ _ => rfl)

def δ : (List X → W) →+ List X → W := .mk' (fun c l => faces l c) fun _ _ => funext fun _ => map_add ..
@[simp] theorem δ_nil (c : List X → W) : δ c [] = 0 := rfl
theorem δ_cons (c : List X → W) (x l) : δ c (x :: l) = c l - δ (fun l => c (x :: l)) l := rfl

theorem δ_mem (H : AddSubgroup W) {c : List X → W} {l} (h : ∀ m ⊆ l, m.length + 1 = l.length → c m ∈ H) : δ c l ∈ H := by
  induction l generalizing c with
  | nil => exact zero_mem _
  | cons x l ih => rw [δ_cons]; exact sub_mem (h _ (by simp) rfl) (ih fun m s e => h _ (List.cons_subset_cons _ s) (by simpa))

theorem δ_hom (g : W →+ W') (c : List X → W) (l) : δ (fun l => g (c l)) l = g (δ c l) := by
  induction l generalizing c <;> simp [δ_cons, *]

theorem δ_map (ν : Y → X) (c : List X → W) (l : List Y) : δ c (l.map ν) = δ (fun l => c (l.map ν)) l := by
  induction l generalizing c <;> simp [δ_cons, *]

theorem δ_δ (c : List X → W) : δ (δ c) = 0 := by
  ext l
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => show δ c l - δ (c - δ fun l => c (x :: l)) l = 0; simp [ih]

theorem exists_finite_coboundary_values {s : Set W} (h : s.Finite) (n : ℕ) : ∃ t : Set W, t.Finite ∧ ∀ c : List X → W, (∀ l, c l ∈ s) → ∀ l, l.length = n → δ c l ∈ t := by
  induction n with
  | zero => exact ⟨{0}, by simp⟩
  | succ n ih =>
    obtain ⟨t, f, k⟩ := ih
    exact ⟨_, h.sub f, fun c m (x :: l) e => Set.sub_mem_sub (m l) (k _ (fun _ => m _) l (by simpa using e))⟩

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [DistribMulAction G W]

def homog (M : AddSubgroup W) (n : ℕ) : AddSubgroup (List G → W) where
  carrier := {c | (∀ l, c l ∈ M) ∧ (∀ l, l.length ≠ n → c l = 0) ∧ (∀ (g : G) l, c (l.map (g * ·)) = g • c l) ∧
    ∃ V ∈ 𝓝 (1 : G), ∀ ν : G → G, (∀ g, g⁻¹ * ν g ∈ V) → ∀ l, c (l.map ν) = c l}
  zero_mem' := ⟨by simp, by simp, by simp, .univ, by simp⟩
  neg_mem' := by simp
  add_mem' := fun ⟨a, b, c, _, m, d⟩ ⟨a', b', c', _, m', d'⟩ => ⟨fun l => add_mem (a l) (a' l), fun l h => by simp [b l h, b' l h], by simp [c, c'],
    _, inter_mem m m', fun ν h => by simp [d ν (h · |>.1), d' ν (h · |>.2)]⟩

variable {G} {M : AddSubgroup W} {n : ℕ} {c : List G → W}

theorem homog_δ : c ∈ homog G M n → δ c ∈ homog G M (n + 1) := fun ⟨a, b, e, V, m, d⟩ =>
  ⟨fun _ => δ_mem M fun l _ _ => a l, fun _ _ => δ_mem ⊥ fun l _ _ => b l (by omega),
    fun g l => by simp only [δ_map, e]; exact δ_hom (DistribSMul.toAddMonoidHom W g) c l, V, m, fun ν h l => by simp only [δ_map, d ν h]⟩

theorem homog_level : c ∈ homog G M n → ∃ (N : OpenNormalSubgroup G) (b : List (G ⧸ N.toSubgroup) → W), ∀ l, c l = b (l.map QuotientGroup.mk) := by
  rintro ⟨-, -, -, V, m, d⟩
  obtain ⟨N, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 m)
  refine ⟨N, fun l => c (l.map Quotient.out), fun l => ?_⟩
  dsimp only; rw [List.map_map, d]
  exact fun g => interior_subset (h (QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ N.toSubgroup)).symm))

theorem finite_range_of_mem_homog (h : c ∈ homog G M n) : (Set.range c).Finite := by
  obtain ⟨N, b, e⟩ := homog_level h
  exact (((List.finite_length_eq _ n).image b).insert 0).subset (Set.range_subset_iff.2 fun l =>
    (ne_or_eq l.length n).imp (h.2.1 l) fun k => ⟨_, by simpa, (e l).symm⟩)

variable {d : W →+ W} (hd : ∀ (g : G) w, d (g • w) = g • d w)
include hd

theorem homog_lift (st : ∀ g : G, ∀ w ∈ M, g • w ∈ M) (sm : ∀ w ∈ M, ∀ᶠ g : G in 𝓝 1, g • w = w) (h : c ∈ homog G (M.map d) (n + 1)) :
    ∃ b ∈ homog G M (n + 1), ∀ l, d (b l) = c l := by
  choose! s m e using fun w (h : w ∈ M.map d) => AddSubgroup.mem_map.1 h
  have ev := (finite_range_of_mem_homog h).eventually_all.2 fun w k => sm _ (m w (Set.range_subset_iff.2 h.1 k))
  obtain ⟨a, len, eq, V, hV, k⟩ := h
  have a' (g : G) l : g • c l ∈ M.map d := eq g l ▸ a _
  refine ⟨fun l => if l.length = n + 1 then l.headD 1 • s ((l.headD 1)⁻¹ • c l) else 0,
    ⟨fun l => ?_, fun l h => if_neg h, fun g l => ?_, _, inter_mem hV ev, fun ν h l => ?_⟩, fun l => ?_⟩ <;> dsimp only
  · split_ifs; exacts [st _ _ (m _ (a' _ _)), zero_mem _]
  · rw [eq]; cases l <;> simp [mul_smul]
  · rw [k ν (h · |>.1), List.length_map]
    rcases l with _ | ⟨g, l⟩; rfl
    have h1 := (h g).2 _ ⟨_, eq g⁻¹ (g :: l)⟩
    rw [mul_smul, inv_smul_eq_iff] at h1
    have h2 := congrArg d h1
    rw [hd, hd, e _ (a' _ _), smul_inv_smul, ← eq_inv_smul_iff] at h2
    simp only [List.map_cons, List.headD_cons, ← h2, h1]
  · split_ifs with h
    · rw [hd, e _ (a' _ _), smul_inv_smul]
    · rw [len l h, map_zero]

theorem serre {M : ℕ → AddSubgroup W} {p k : ℕ} (st : ∀ j (g : G), ∀ w ∈ M j, g • w ∈ M j) (sm : ∀ j, ∀ w ∈ M j, ∀ᶠ g : G in 𝓝 1, g • w = w)
    (dd : ∀ w, d (d w) = 0) (dm : ∀ j, ∀ w ∈ M j, d w ∈ M (j + 1)) (M0 : M 0 = ⊥)
    (acyc : ∀ j n, ∀ c ∈ homog G (M j) (n + 1), δ c = 0 → ∃ e ∈ homog G (M j) n, δ e = p • c)
    (deep : ∀ j < k, ∀ w ∈ M (j + 1), d w = 0 → w ∈ (M j).map d) {z} (hz : z ∈ (M k).map d) (inv : ∀ g : G, g • z = z) :
    ∃ b ∈ M k, (∀ g : G, g • b = b) ∧ d b = p ^ k • z := by
  have (j) (le : j ≤ k) (n c) (h : c ∈ homog G ((M j).map d) (n + 1)) (z : δ c = 0) :
      ∃ b ∈ homog G (M j) (n + 1), δ b = 0 ∧ ∀ l, d (b l) = p ^ j • c l := by
    induction j generalizing n c with
    | zero => exact ⟨0, zero_mem _, map_zero _, fun l => by simpa [M0, eq_comm] using h.1 l⟩
    | succ j ih =>
      obtain ⟨b, hb, e⟩ := homog_lift hd (st _) (sm _) h
      obtain ⟨a, ha, z', e'⟩ := ih (by omega) (n + 1) (δ b)
        ⟨fun l => deep j le _ ((homog_δ hb).1 l) (by rw [← δ_hom, funext e, z]; rfl), (homog_δ hb).2⟩ (δ_δ b)
      obtain ⟨u, ⟨m, len, eq, V, hV, k⟩, hu⟩ := acyc j _ a ha z'
      exact ⟨p ^ (j + 1) • b - fun l => d (u l), sub_mem (nsmul_mem hb _)
        ⟨fun l => dm _ _ (m l), fun l h => by simp [len l h], by simp [eq, hd], V, hV, fun ν h => by simp [k ν h]⟩,
        by ext; simp [δ_hom, hu, e', pow_succ', mul_smul], by simp [e, dd]⟩
  obtain ⟨b, h, z, e⟩ := this k le_rfl 0 (δ fun l => if l.length = 0 then z else 0) (homog_δ
    ⟨fun l => by cases l; exacts [hz, zero_mem _], fun _ h => if_neg h, by simp [inv], .univ, by simp⟩) (δ_δ _)
  exact ⟨b [1], h.1 _, fun g => by simpa [← h.2.2.1, δ_cons, sub_eq_zero] using congrFun z [1, g], by simp [e, δ_cons]⟩

end ArtinSoluble.L.BerkovichSpaces.Tr
