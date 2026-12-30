import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Defs
noncomputable section
open Filter Topology
namespace ArtinAllFields.Ch.PD
variable {Γ V M : Type} [Group Γ] [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {X : Set V} [MulAction Γ X] {D n : ℕ} {B : Set X}

theorem IsLin.exists_sub (h : IsLin Γ X) (free : ∀ (γ : Γ) (x : X), γ • x = x → γ = 1) {Sm : List X → Prop} (sm : IsSmall Γ Sm) :
    ∃ S, IsOp Γ S ∧ ∀ s t : List X, s ≠ [] → S s t ≠ 0 → Sm t ∧ ∀ x ∈ t, x ∈ hull s := open ArtinSoluble.Z.K ArtinSoluble.L.Op.FiniteDomination Set in by
  classical
  let C (s : List X) := convexHull ℝ (Subtype.val '' {x | x ∈ s})
  have CX (s) : C s ⊆ X := convexHull_min (by simp) h.convex
  let S (K : Set V) := ∀ s : List X, s ≠ [] → (∀ y ∈ s, y.1 ∈ K) → Sm s
  let G (s) := sp fun t : List X => ArtinSoluble.L.Op.FiniteDomination.Small (C s) S (t.map Subtype.val)
  have mv (γ : Γ) {s n z} (hz : z ∈ G s n) : mp (γ • ·) z ∈ G (s.map (γ • ·)) n := ex_mem hz fun t ⟨K, a, b, c, d⟩ l => by
    obtain ⟨A, hA⟩ := h.lin γ
    refine delta_mem_span ⟨A '' K, image_subset_iff.2 (a.trans (convexHull_min ?_ ((convex_convexHull ℝ _).linear_preimage A.toLinearMap))),
      b.linear_image A.toLinearMap, fun r ne m => ?_, ?_⟩ (by simpa)
    · rintro _ ⟨x, m, rfl⟩
      exact subset_convexHull ℝ _ ⟨γ • x, List.mem_map_of_mem m, hA x⟩
    · simpa [Function.comp_def] using sm.act γ _ (c (r.map (γ⁻¹ • ·)) (by simpa) (List.forall_mem_map.2 fun y hy => by
        obtain ⟨k, hk, e⟩ := m y hy
        rwa [← Subtype.ext ((hA ⟨k, CX s (a hk)⟩).trans e), inv_smul_smul]))
    · simp only [List.forall_mem_map] at d ⊢
      exact fun x m => ⟨x, d x m, (hA x).symm⟩
  have acy (s : List X) (n z) (ne : s ≠ []) (hz : z ∈ G s n) (cl : bd z = 0) : ∃ w ∈ G s (n + 1), bd w = z := by
    obtain ⟨w, hw, e⟩ := acyclic (C := C s) (S := S) (n := n) (z := mp Subtype.val z) (convex_convexHull ℝ _)
      ⟨_, subset_convexHull ℝ _ ⟨_, s.head_mem ne, rfl⟩⟩ (fun x hx => by
        obtain ⟨U, hU, k⟩ := sm.near ⟨x, CX s hx⟩
        obtain ⟨W, hW, le⟩ := (mem_nhds_subtype _ _ _).1 hU
        exact ⟨W, hW, fun K a _ r _ m => k r fun y hy => le (a (m y hy))⟩)
      (ex_mem hz fun t a l => delta_mem_span a (by simpa)) (by rw [bd_mp, cl, map_zero])
    have : Nonempty X := ⟨s.head ne⟩
    obtain ⟨r, hr⟩ := (Subtype.val_injective (p := (· ∈ X))).hasLeftInverse
    refine ⟨mp r w, ex_mem hw fun t ⟨K, a, b, c, d⟩ l => delta_mem_span ⟨K, a, b, c, ?_⟩ (by simpa), by simp only [bd_mp, e, mp_mp, hr _, mp_id]⟩
    simp only [List.forall_mem_map]
    exact fun x m => by rw [hr ⟨x, CX s (a (d x m))⟩]; exact d x m
  choose! fill f1 f2 using acy
  obtain ⟨g, hg⟩ : ∃ g : X → Γ, ∀ (γ : Γ) x, g (γ • x) = γ * g x := by
    have (x : X) : ∃ γ : Γ, γ • x = (Quotient.mk (MulAction.orbitRel Γ X) x).out := Quotient.mk_out (s := MulAction.orbitRel Γ X) x
    choose g hg using this
    refine ⟨fun x => (g x)⁻¹, fun γ x => ?_⟩
    have e : g x = g (γ • x) * γ := inv_mul_eq_one.1 (free _ x (by
      rw [mul_smul, mul_smul, inv_smul_eq_iff, hg, hg]
      exact congrArg _ (Quotient.sound ⟨γ, rfl⟩)))
    simp [e]
  let φ (s : List X) (z : List X →₀ ℤ) : List X →₀ ℤ :=
    s.head?.elim 0 fun x => mp (g x • ·) (fill (s.map ((g x)⁻¹ • ·)) (s.length - 1) (mp ((g x)⁻¹ • ·) z))
  have key (s) : rc (dl []) φ s ∈ G s s.length ∧ bd (rc (dl []) φ s) = cob (rc (dl []) φ) s := by
    induction s using faces with
    | nil => exact ⟨delta_mem_span ⟨∅, empty_subset _, convex_empty, fun s ne m => (m _ (s.head_mem ne)).elim, by simp⟩ rfl, boundary_delta⟩
    | cons s n ih =>
      have m : cob (rc (dl []) φ) s ∈ G s (s.length - 1) := cob_mem fun t u l =>
        chainSpan_mono (ih t l).1 (fun _ ⟨K, a, b⟩ => ⟨K, a.trans (convexHull_mono (image_mono fun _ m => u m)), b⟩) (by omega)
      have c (γ : Γ) : bd (mp (γ • ·) (cob (rc (dl []) φ) s)) = 0 := by rw [bd_mp, map_cob bd, cob_congr fun t _ l => (ih t l).2]; simp
      rw [rc_eq n]
      generalize cob (rc (dl []) φ) s = z at *
      obtain ⟨x, hx⟩ : ∃ x, s.head? = some x := ⟨_, List.head?_eq_some_head n⟩
      simp only [φ, hx, Option.elim_some]
      exact ⟨by simpa [Function.comp_def, Nat.sub_add_cancel (List.length_pos_iff.2 n)] using mv (g x) (f1 _ _ _ (by simpa) (mv (g x)⁻¹ m) (c _)),
        by rw [bd_mp, f2 _ _ _ (by simpa) (mv _ m) (c _)]; simp [mp_mp, mp_id]⟩
  refine ⟨rc (dl []) φ, ⟨fun γ => rc_map _ _ (by simp) (fun x s z => by simp [φ, hg, mp_mp, mul_smul, Function.comp_def]), rfl, fun s => (key s).2,
    fun s t m => ((key s).1 (Finsupp.mem_support_iff.2 m)).2⟩, fun s t ne m => ?_⟩
  obtain ⟨⟨K, a, -, c, d⟩, l⟩ := (key s).1 (Finsupp.mem_support_iff.2 m)
  rw [List.forall_mem_map] at d
  exact ⟨c t (List.length_pos_iff.1 (l ▸ List.length_pos_iff.2 ne)) d, fun x m => a (d x m)⟩

end ArtinAllFields.Ch.PD
