import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.ConeGeometry.AcyclicCarriers
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.BorelSerreDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.ThomCocycle
noncomputable section
open Filter Topology Set
open ArtinSoluble.Z.K (cob_cons map_cob cob_mem cob_congr cob_cob cob_sub cob_add cob_map cob_nil cob_zero)
open ArtinSoluble.L.Op.FiniteDomination hiding Ch dl ex bd mp sp
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃.ConeGeometry
open Ch Ch.PD
variable {J V k : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Field k] {B : Set V} {h : V}

theorem cone_mono₂ {B' : Set V} (u : B ⊆ B') : cn B ⊆ cn B' := fun _ ⟨c, a, y, b, e⟩ => ⟨c, a, y, u b, e⟩

theorem isClosed_cone_of_isCompact (cp : IsCompact B) (z : 0 ∉ B) : IsClosed (cn B) := by
  have := isCompact_iff_compactSpace.1 cp
  convert isClosedMap_fst_of_compactSpace _ (isClosed_eq (f := fun p : V × B => ‖p.1‖ • p.2.1) (g := fun p => ‖p.2.1‖ • p.1) (by fun_prop) (by fun_prop))
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨c, a, y, b, rfl⟩
    exact ⟨(c • y, ⟨y, b⟩), by simp [norm_smul, abs_of_nonneg a, smul_smul, mul_comm], rfl⟩
  · rintro _ ⟨⟨x, y, b⟩, e, rfl⟩
    exact ⟨‖y‖⁻¹ * ‖x‖, by positivity, y, b, by rw [mul_smul, inv_smul_eq_iff₀ (norm_ne_zero_iff.2 (ne_of_mem_of_not_mem b z))]; exact e⟩

def Cuts (B : Set V) (s : List V) : Prop := ∃ x ∈ hl s, x ∈ cn B

theorem Cuts.mono {s t : List V} (c : Cuts B s) (u : ∀ x ∈ s, x ∈ hl t) : Cuts B t := c.imp fun _ m => ⟨hull_subset_hull u m.1, m.2⟩

theorem Cuts.tail (cv : Convex ℝ B) (z : 0 ∉ B) (m : h ∈ B) {s : List V} : Cuts B (-h :: s) → Cuts B s := by
  rintro ⟨_, i, c, c0, y, b, rfl⟩
  have no : c • y ≠ -h := fun e => by
    obtain ⟨w, u, k⟩ := cv.exists_mem_add_smul_eq b m c0 zero_le_one
    exact smul_ne_zero (by positivity) (ne_of_mem_of_not_mem u z) (k.trans (by simp [e]))
  obtain rfl | n := eq_or_ne s []
  · exact (no (by simpa [hl] using i)).elim
  rw [hl, show {x | x ∈ -h :: s} = insert (-h) {x | x ∈ s} by ext; simp, convexHull_insert (s := {x | x ∈ s}) (List.exists_mem_of_ne_nil s n)] at i
  obtain ⟨_, rfl, x, i, p, q, p0, q0, one, e⟩ := mem_convexJoin.1 i
  obtain ⟨w, u, k⟩ := cv.exists_mem_add_smul_eq b m c0 p0
  refine ⟨x, i, q⁻¹ * (c + p), by positivity, w, u, ?_⟩
  rw [mul_smul, k, ← e, inv_smul_eq_iff₀ (by rintro rfl; rw [add_zero] at one; exact no (by simp [← e, one]))]; module

theorem local_gen [FiniteDimensional ℝ V] {θ : List V → k} (th : IsThom θ) (π : J → V) (cv : Convex ℝ (range π)) (z : 0 ∉ range π) (cp : IsCompact B)
    (cB : Convex ℝ B) (zB : 0 ∉ B) (m : h ∈ B) (int : ∀ x ∈ cn B, x ≠ 0 → range π ∈ 𝓝 x) {α : List J → k} (cl : ∀ s, cob α s = 0) 
    (su : ∀ s, α s ≠ 0 → Cuts B (s.map π)) :
    ∃ (c : k) (β : List J → k), (∀ s, β s ≠ 0 → Cuts B (s.map π)) ∧ ∀ s, α s = c * θ (-h :: s.map π) + cob β s := by
  classical
  have : Nonempty J := (mem_of_mem_nhds (int h ⟨1, zero_le_one, h, m, one_smul _ _⟩ (ne_of_mem_of_not_mem m zB))).nonempty
  obtain ⟨σ, hσ⟩ : ∃ σ : V → J, ∀ x ∈ range π, π (σ x) = x := ⟨_, fun _ => Function.invFun_eq⟩
  have inP (s : List J) : hl (s.map π) ⊆ range π := hl_subset_of_convex cv (List.forall_mem_map.2 fun j _ => ⟨j, rfl⟩)
  have : IsCancelSMul (⊥ : Subgroup (Equiv.Perm V)) V := isCancelSMul_iff_eq_one_of_smul_eq.2 fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨R, op, sm⟩ := exists_sub (Γ := (⊥ : Subgroup (Equiv.Perm V))) (id : V → V) (by simpa using convex_univ)
    (fun γ => ⟨.id, fun j => by rw [Subsingleton.elim γ 1, one_smul]; rfl⟩) (0 ∉ hl ·) (fun t => (∀ y ∈ t, y ∈ range π) ∨ ¬ Cuts B t)
    (fun s t u a b => a (hull_subset_hull (fun _ m => mem_hull_of_mem₂ (u m)) b)) (fun γ s => by simp [Subsingleton.elim γ 1]) (fun γ s => by simp [Subsingleton.elim γ 1])
    fun s o x i => by
      rw [List.map_id] at i
      by_cases c : x ∈ cn B
      · exact ⟨_, nhdsWithin_le_nhds (int x c (ne_of_mem_of_not_mem i o)), fun _ => .inl⟩
      obtain ⟨ε, e, u⟩ := Metric.mem_nhds_iff.1 ((isClosed_cone_of_isCompact cp zB).compl_mem_nhds c)
      exact ⟨_, nhdsWithin_le_nhds (Metric.ball_mem_nhds x e), fun t a => .inr fun ⟨y, b, c⟩ => u (hl_subset_of_convex (convex_ball _ _) a b) c⟩
  simp only [List.map_id, id] at sm
  let α₁ (t : List V) := if ∀ y ∈ t, y ∈ range π then α (t.map σ) else 0
  have on₁ (t) (n : α₁ t ≠ 0) : Cuts B t := by
    obtain ⟨a, b⟩ := ite_ne_right_iff.1 n
    refine (su _ b).mono ?_
    simp only [List.forall_mem_map]
    exact fun y m => by rw [hσ y (a y m)]; exact mem_hull_of_mem₂ m
  let α₂ (s : List V) := ex α₁ (R s)
  have tw : OrientedSphereDiagram.IsThom θ := ⟨fun s a => by_contra fun n => a 0 (th.hit s n) rfl, funext th.closed, fun s => not_imp_comm.1 (th.len s),
    fun b a => th.ne b fun s n => by_contra fun o => n (a s fun y i e => o (by rwa [mem_singleton_iff.1 e] at i))⟩
  obtain ⟨c, β₀, kill, eq⟩ := tw.gen Function.surjective_id (c := cob α₂) (fun s o => by_contra fun n => by
    rw [mem_preimage, List.map_id] at o
    rw [← map_cob (ex α₁), ← op.bd, ex_bd] at n
    obtain ⟨t, a, b⟩ := ex_ne n
    obtain i | i := (sm s t a).2 (fun i => o 0 i rfl) (by rintro rfl; exact b rfl)
    · exact b ((cob_congr fun r u _ => if_pos fun y m => i y (u m)).trans ((cob_map _ _ _).symm.trans (cl _)))
    · obtain ⟨r, u, -, b⟩ := cob_ne b
      exact i ((on₁ r b).mono fun _ m => mem_hull_of_mem₂ (u m))) (funext fun _ => cob_cob)
  have on₀ (s) (o : 0 ∉ hl s) : β₀ s = 0 := kill s fun y i e => o (by rwa [mem_singleton_iff.1 e, List.map_id] at i)
  let G (s : List J) := mp σ (R (s.map π))
  refine ⟨c, fun s => ex α (ht G s) + α₂ (-h :: s.map π) - β₀ (-h :: s.map π), fun s => not_imp_comm.1 fun o => ?_, fun s => ?_⟩
  · have o' := mt (Cuts.tail cB zB m) o
    have a : α₂ (-h :: s.map π) = 0 := by_contra fun n => let ⟨t, a, b⟩ := ex_ne n; o' ((on₁ t b).mono (sm _ t a).1)
    dsimp only
    rw [a, on₀ _ fun i => o' ⟨0, i, 0, le_rfl, h, m, zero_smul _ _⟩, sub_zero, add_zero]
    by_contra n
    obtain ⟨r, a, b⟩ := ex_ne n
    refine o ((su r b).mono (List.forall_mem_map.2 fun y m => ?_))
    obtain i | ⟨f, u, -, t, n', i'⟩ := (ht_ne (F := G) (fun s t n => by obtain ⟨r, a, rfl⟩ := mp_ne n; simpa using op.len _ _ a) a).1 y m
    · exact mem_hull_of_mem₂ (List.mem_map_of_mem i)
    obtain ⟨t, n, rfl⟩ := mp_ne n'
    obtain ⟨x, i, rfl⟩ := List.mem_map.1 i'
    rw [hσ x (inP f ((sm _ t n).1 x i))]
    exact hull_subset_hull (fun _ m => mem_hull_of_mem₂ (List.map_subset π u m)) ((sm _ t n).1 x i)
  have e1 : α₂ (s.map π) = ex α (G s) := by
    simp only [G, mp, map_ex (ex α), extend_delta]
    exact ex_congr fun t m => if_pos fun y i => inP s ((sm _ t (Finsupp.mem_support_iff.1 m)).1 y i)
  have e2 := congrArg (ex α) (bd_ht (F := G) (by simp [G, op.nil]) (fun s => by simp only [G, bd_mp, op.bd, map_cob, cob_map]) s)
  rw [ex_bd, show ex (cob α) (ht G s) = 0 from by_contra fun n => (ex_ne n).elim fun t a => a.2 (cl t), map_sub, map_sub, extend_delta, map_cob] at e2
  have e3 := eq (-h :: s.map π)
  rw [List.map_id, cob_cons, cob_cons, cob_map, cob_map, on₀ _ fun i => z (inP s i), smul_eq_mul] at e3
  rw [cob_sub, cob_add]
  linear_combination e3 - e2 - e1

end ArtinAllFields.SphereSpectrum.PoincareDuality₃.ConeGeometry
