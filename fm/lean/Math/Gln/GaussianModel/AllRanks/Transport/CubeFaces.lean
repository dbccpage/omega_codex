import Gln.GaussianModel.AllRanks.Transport.RoofCube
import Gln.GaussianModel.AllRanks.Transport.UltrafilterLimit
import Gln.GaussianModel.Ramanujan.Descent.RoofCube

noncomputable section
namespace Grand.Transport
open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Function

section
variable {L : Lin} [Tensor L] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {s : ℕ} {δ ε : ℝ} {u : ι → Op L} {K K' M M' : L.Sub ι} {Z : L.Sub Bool}

def imageDefectLeak (u : ι → Op L) (K K' : L.Sub ι) : ℝ := exc ((diag u).image K) K'

theorem imageDefectLeak_eq_zero : imageDefectLeak u K K' = 0 ↔ ∀ x ∈ K, (fun i => u i (x i)) ∈ K' := by rw [imageDefectLeak, excess_eq_zero₂, Lin.Map.image_le_iff]; simp [SetLike.le_def]

theorem leak_inter_le_card_mul {K K' : α → L.Sub κ} {f : α → κ → ι} (h : ∀ a, imageDefectLeak (u ∘ f a) (K a) (K' a) ≤ δ) :
    imageDefectLeak u (inter fun a => (K a).comap (.pull (f a))) (inter fun a => (K' a).comap (.pull (f a))) ≤ Nat.card α * δ :=
  le_trans (excess_mono₃ (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (mem_inter.2 fun a => mem_comap.2
    (Lin.Map.mem_image.2 ⟨_, mem_comap.1 (mem_inter.1 m a), by simp⟩))) le_rfl) (excess_inter_le fun a => (excess_comap_le₄ _ ((diag _).image _) _).trans (h a))

theorem leak_inf_le_add : imageDefectLeak u (K ⊓ M) (K' ⊓ M') ≤ imageDefectLeak u K K' + imageDefectLeak u M M' :=
  (excess_mono₃ (le_inf (Lin.Map.image_mono _ inf_le_left) (Lin.Map.image_mono _ inf_le_right)) le_rfl).trans (excess_inf_inf ..)

def entries (Z : ι → L.Sub Unit) : L.Sub ι := inter fun i => (Z i).comap (.pull fun _ => i)

@[simp] theorem mem_entries {Z : ι → L.Sub Unit} {x} : x ∈ entries Z ↔ ∀ i, (fun _ => x i) ∈ Z i := by simp [entries]

theorem exc_entries_le_card_mul {Z Z' : ι → L.Sub Unit} (h : ∀ i, exc (Z i) (Z' i) ≤ δ) : exc (entries Z) (entries Z') ≤ Nat.card ι * δ := by
  rw [entries, entries]; exact excess_inter_le fun i => (excess_comap_le₄ ..).trans (h i)

theorem rk_entries {Z : ι → L.Sub Unit} (h : ∀ i, rk (Z i) ≤ δ) : rk (entries Z) ≤ Nat.card ι * δ :=
  (excess_bot₂ _).ge.trans ((excess_mono₃ le_rfl fun _ => by simp [funext_iff]).trans (exc_entries_le_card_mul (Z' := fun _ => ⊥) (by simpa)))

def slack (Z : L.Sub Bool) (b c : Bool) : L.Sub Unit := (Z ⊓ ker (.pull fun _ : Unit => b)).map (.pull fun _ => c)

theorem mem_slack {z b} (m : z ∈ Z) (e : z b = 0) (c) : (fun _ => z c) ∈ slack Z b c := mem_map.2 ⟨z, by simp [m, e, funext_iff], by simp⟩

theorem Near.excess_top_map_pull_le (h : Near Z M ε) (b) : exc ⊤ (Z.map (.pull fun _ : Unit => b)) ≤ ε := le_trans (excess_mono₃ le_rfl fun x m =>
  let ⟨z, p, _, e⟩ := mem_paired.1 m; mem_map.2 ⟨_, p (), by simpa using e⟩) (h.onto b)

theorem Near.rk_slack (h : Near Z M ε) (b c) : rk (slack Z b c) ≤ 2 * ε := by
  have := h.excess_top_map_pull_le b
  rw [excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one] at this
  exact (rk_map_le ..).trans (by linarith [rk_exact (.pull fun _ : Unit => b) Z, h.rank])

def Face (v : RamanujanBound.Descent.Cube s) : Type := {κ : Fin s → Bool // ∀ i b, v.side i = some b → κ i = b} deriving Fintype

variable {v w : RamanujanBound.Descent.Cube s} {𝒳 𝒳' : Fin s → (Fin s → Bool) → L.Sub Bool}

def Face.set (κ : Face v) (j) (h : v.side j = none) (b : Bool) : Face v :=
  ⟨update κ.1 j b, fun i c e => (update_of_ne (by rintro rfl; simp [h] at e) ..).trans (κ.2 i c e)⟩

def Face.incl (l : v ≤ w) (κ : Face w) : Face v := ⟨κ.1, fun i b e => κ.2 i b (l i b e)⟩

def Face.onto {i b} (e : w.side = update v.side i (some b)) (κ : Face v) : Face w :=
  ⟨update κ.1 i b, fun j c => by by_cases h : j = i <;> simp +contextual [e, h, κ.2 j c]⟩

def vertex (M : L.Sub ι) (𝒳 : Fin s → (Fin s → Bool) → L.Sub Bool) (v : RamanujanBound.Descent.Cube s) : L.Sub (Face v × ι) :=
  (inter fun κ : Face v => M.comap (.pull (κ, ·))) ⊓
    inter fun p : {j // v.side j = none} × Face v × ι => (𝒳 p.1 p.2.1.1).comap (.pull fun b => (p.2.1.set _ p.1.2 b, p.2.2))

theorem mem_vertex {z} : z ∈ vertex M 𝒳 v ↔ (∀ κ, (fun k => z (κ, k)) ∈ M) ∧ ∀ j h (κ : Face v) k, (fun b => z (κ.set j h b, k)) ∈ 𝒳 j κ.1 := by simp [vertex]

variable (ι v) in
def weight : ℕ := Nat.card (Face v) + Nat.card ({j // v.side j = none} × Face v × ι)

theorem leak_vertex_le_weight_mul {u : (Fin s → Bool) → Op L} (a : ∀ κ, imageDefectLeak (fun _ => u κ) M M' ≤ δ)
    (b : ∀ j, v.side j = none → ∀ κ, imageDefectLeak (fun b => u (update κ j b)) (𝒳 j κ) (𝒳' j κ) ≤ δ) : imageDefectLeak (u ·.1.1) (vertex M 𝒳 v) (vertex M' 𝒳' v) ≤ weight ι v * δ := by
  rw [vertex, vertex, weight, Nat.cast_add, add_mul]
  exact leak_inf_le_add.trans (add_le_add (leak_inter_le_card_mul fun κ => a κ.1) (leak_inter_le_card_mul fun p => b _ p.1.2 _))

attribute [irreducible] vertex

theorem map_vertex (l : v ≤ w) : (vertex M 𝒳 v).map (.pull (Prod.map (Face.incl l) id)) ≤ vertex M 𝒳 w := map_le_iff.2 fun z m => by
  rw [mem_comap, Mat.pull_app, mem_vertex]
  exact ⟨fun κ => (mem_vertex.1 m).1 _, fun j h κ => (mem_vertex.1 m).2 j (Option.eq_none_iff_forall_ne_some.2 fun b e => by simpa [h] using l j b e) (κ.incl l)⟩

theorem rk_ker_vertex {i} (h : RamanujanBound.Descent.Cube.Step i v w) (near : ∀ κ, Near (𝒳 i κ) M ε) :
    rk (vertex M 𝒳 v ⊓ ker (.pull (Prod.map (Face.incl h.le) (id : ι → ι)))) ≤ Nat.card (Face v × ι) * (2 * ε) := by
  obtain ⟨b, e⟩ := h.update
  refine le_trans (rk_mono fun z m => mem_entries.2 fun ⟨κ, k⟩ => ?_) (rk_entries fun p : Face v × ι => (near p.1.1).rk_slack b (p.1.1 i))
  have zero := m.2
  simp only [SetLike.mem_coe, mem_group, mem_comap, Mat.pull_app, Lin.Sub.mem_bot, AddSubgroup.mem_toAddSubmonoid] at zero
  have := mem_slack (b := b) ((mem_vertex.1 m.1).2 i h.zero κ k) (congrFun zero (κ.onto e, k)) (κ.1 i)
  rwa [show κ.set i h.zero (κ.1 i) = κ from Subtype.ext (update_eq_self ..)] at this
end

variable {Ω ι κ : Type} [OpField Ω] [Finite ι] [Finite κ] {s : ℕ} {ε : ℝ} {M : (lin Ω).Sub ι} {v w : RamanujanBound.Descent.Cube s}

theorem exists_partner (b) (Z : (lin Ω).Sub Bool) : ∃ θ : Op (lin Ω), ∀ z ∈ Z, (fun c => if c = b then z b else θ (z b)) ∈ Z := by
  obtain ⟨e, n, -, h⟩ := exists_line (Z.map (.pull fun _ : Unit => b))
  obtain ⟨y, m, eq⟩ := mem_map.1 n
  obtain rfl : y b = e := by simpa using congrFun eq ()
  refine ⟨toOp Ω (y !b), fun z k => ?_⟩
  refine Set.mem_of_eq_of_mem (funext fun c => ?_) (Converse.mul_mem m (z b))
  obtain rfl | rfl := Bool.eq_or_eq_not c b
  exacts [(ite_eq_left rfl).trans (h (fun _ => z c) (mem_map.2 ⟨z, k, by simp⟩)).symm, (ite_eq_right (by simp)).trans toOp_apply]

def partner (b : Bool) (Z : (lin Ω).Sub Bool) : Op (lin Ω) := (exists_partner b Z).choose

theorem Carries.imageDefectLeak_le {X : κ → (lin Ω).Sub Bool} {K} (h : Carries X K ε) (near : ∀ k, Near (X k) M ε) (b) :
    imageDefectLeak (fun k => partner b (X k)) K K ≤ ε + Nat.card κ * (2 * ε) := by
  refine (excess_triangle₄ _ ((diag fun k => partner b (X k)).image (paired X K b)) _).trans (add_le_add ((Lin.Map.excess_image_le₄ ..).trans (h b)) ?_)
  refine le_trans (excess_mono₃ (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 ?_) (bot_sup_eq K).le)
    ((excess_sup_right_le _ ⊥ K).trans ((excess_le_rk₂ ..).trans (rk_entries fun k => (near k).rk_slack b !b)))
  obtain ⟨z, p, q, rfl⟩ := mem_paired.1 m
  refine Lin.Sub.mem_sup.2 ⟨_, mem_entries.2 fun k => ?_, _, q !b, sub_add_cancel ..⟩
  simpa [partner] using mem_slack (b := b) (sub_mem ((exists_partner b _).choose_spec _ (p k)) (p k)) (by simp) !b

theorem excess_vertex_le {𝒳 : Fin s → (Fin s → Bool) → (lin Ω).Sub Bool} {i} (h : RamanujanBound.Descent.Cube.Step i v w) (pos : 0 ≤ ε) (near : ∀ κ, Near (𝒳 i κ) M ε)
    (same : ∀ j ≤ i, ∀ κ b, 𝒳 j (update κ i b) = 𝒳 j κ) (car : ∀ j < i, ∀ κ, Carries (fun b => 𝒳 i (update κ j b)) (𝒳 j κ) ε) :
    exc (vertex M 𝒳 w) ((vertex M 𝒳 v).map (.pull (Prod.map (Face.incl h.le) id))) ≤ (Nat.card (Face w × ι) + weight ι w * (2 * Nat.card ι + 5)) * ε := by
  obtain ⟨b, e⟩ := h.update
  have lt j (n : v.side j = none) (ne : j ≠ i) : j < i := ne.lt_of_le (not_lt.1 fun l => by simpa [n] using h.later j l)
  have pos' : 0 ≤ Nat.card ι * ε := by positivity
  have l := leak_vertex_le_weight_mul (v := w) (M := M) (M' := M) (𝒳 := 𝒳) (𝒳' := 𝒳) (u := fun κ => partner b (𝒳 i κ)) (δ := (2 * Nat.card ι + 5) * ε)
    (fun κ => ((near κ).carries.imageDefectLeak_le (fun _ => near κ) b).trans (by linarith))
    fun j n κ => ((car j (have ne : j ≠ i := by rintro rfl; simp [e] at n
      lt j (by simpa [e, ne] using n) ne) κ).imageDefectLeak_le (fun _ => near _) b).trans (by simp only [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]; push_cast; linarith)
  generalize hθ : (diag fun p : Face w × ι => partner b (𝒳 i p.1.1)) = θ
  replace l : exc (vertex M 𝒳 w) (θ.preimage (vertex M 𝒳 w)) ≤ weight ι w * ((2 * Nat.card ι + 5) * ε) :=
    (excess_mono₃ (θ.gc.le_u_l _) le_rfl).trans ((θ.excess_preimage_le₄ ..).trans (by rw [← hθ]; exact l))
  have o := (excess_mono₃ (a := vertex M 𝒳 w) (fun _ _ => by simp) le_rfl).trans (exc_entries_le_card_mul fun p : Face w × ι => (near p.1.1).excess_top_map_pull_le b)
  refine le_trans (excess_mono₃ le_rfl fun x m => ?_) ((excess_inf_le₂ ..).trans ((add_le_add (excess_self₃ _).le ((excess_inf_le₂ ..).trans (add_le_add o l))).trans (by linarith)))
  simp only [mem_inf, mem_entries, Lin.Map.mem_preimage] at m
  obtain ⟨y, yb, mem, edge⟩ : ∃ y : Bool → Face w × ι → Ω, y b = x ∧ (∀ c, y c ∈ vertex M 𝒳 w) ∧ ∀ p, (y · p) ∈ 𝒳 i p.1.1 := by
    refine ⟨fun c => if c = b then x else θ x, ite_eq_left rfl, fun c => by dsimp only; split; exacts [m.1, m.2.2], fun p => ?_⟩
    obtain ⟨z, k, e⟩ := mem_map.1 (m.2.1 p)
    simpa [← hθ, ite_apply, partner, show z b = x p by simpa using congrFun e ()] using (exists_partner b _).choose_spec z k
  let r (κ : Face v) : Face w := κ.onto e
  refine mem_map.2 ⟨fun p => y (p.1.1 i) (r p.1, p.2), mem_vertex.2 ⟨fun κ => (mem_vertex.1 (mem (κ.1 i))).1 (r κ), fun j n κ k => ?_⟩, funext fun p => ?_⟩
  · obtain rfl | ne := eq_or_ne j i
    · rw [← same j le_rfl κ.1 b]
      convert edge (r κ, k) using 3
      exacts [rfl, update_self .., congrArg (·, k) (Subtype.ext (update_idem ..))]
    · rw [← same j (lt j n ne).le κ.1 b]
      convert (mem_vertex.1 (mem (κ.1 i))).2 j (by simpa [e, ne]) (r κ) k using 3
      exacts [rfl, update_of_ne ne.symm .., congrArg (·, k) (Subtype.ext (update_comm ne ..))]
  · have eq : p.1.1 i = b := p.1.2 i b (by simp [e])
    rw [Mat.pull_app, ← yb]; exact congrArg₂ y eq (Prod.ext (Subtype.ext (update_eq_self_iff.2 eq.symm)) rfl)

end Grand.Transport
