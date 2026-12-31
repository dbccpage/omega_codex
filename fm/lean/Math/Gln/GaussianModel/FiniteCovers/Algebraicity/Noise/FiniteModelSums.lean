import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.FiniteModel

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter FinAb Index

variable {I : Index} {κ : Type} [Plots I κ] {A B C : FinAb I} {T : Type*} [Plots I T] {J H : I → Type}

def nth (α : Type) [Fintype α] (k : ℕ) : Option α := if h : k < Fintype.card α then some ((Fintype.equivFin α).symm ⟨k, h⟩) else none

theorem sum_nth {α M : Type} [Fintype α] [AddCommMonoid M] (a : α → M) :
    ∑ k ∈ .range (Fintype.card α), (nth α k).elim 0 a = ∑ j, a j := by
  rw [Finset.sum_range, ← (Fintype.equivFin α).symm.sum_comp]; simp [nth]

theorem exists_nth {α : Type} [Fintype α] (j : Option α) : ∃ k ≤ Fintype.card α, nth α k = j := by
  rcases j with _ | j
  exacts [⟨_, le_rfl, by simp [nth]⟩, ⟨_, (Fintype.equivFin α j).2.le, by simp [nth]⟩]

theorem Internal.eq_of_eventually {g : I.Seq H → I.K} (h : Internal g) {a b : ∀ i, H i} (e : ∀ᶠ i in I.𝒰, a i = b i) : g a = g b :=
  let ⟨r, k⟩ := h.isPlot; (k a).unique (k b) (e.mono fun i => congrArg (r i))

namespace FinModel.Noise
variable {M : FinModel I κ} {Y Z : M.Noise A}

theorem le_of_dim (h : ∀ k, M.dim k (Y ⊔ Z) ≤ M.dim k Z) : Y ≤ Z := sup_eq_right.1 (M.faithful (le_iff.1 le_sup_right) h).symm

@[simp] theorem map_bot (f : A.Hom B) : (⊥ : M.Noise A).map f = ⊥ := by ext; simp [eq_comm]

theorem dim_mono (k) (h : Y ≤ Z) : M.dim k Y ≤ M.dim k Z := M.dim_mono k h
theorem dim_map (k) (Y : M.Noise A) (f : A.Hom B) : M.dim k (Y.map f) + M.dim k (Y.pull f ⊥) = M.dim k Y := M.dim_map k f Y

@[simp] theorem dim_bot (k) : M.dim k (⊥ : M.Noise A) = 0 := by
  have : M.dim k (map ⊥ (.id A)) + M.dim k (⊥ ⊓ ⊥ : M.Noise A) = _ := dim_map k ⊥ (.id A)
  simpa using this

theorem inj_iff_dim {f : A.Hom B} : (∀ x ∈ Y, f.app x = 0 → x = 0) ↔ ∀ k, M.dim k (Y.map f) = M.dim k Y := by
  trans ⊥ = Y.pull f ⊥
  · rw [eq_comm, ← le_bot_iff, le_iff]; simp
  · exact ⟨fun e k => by simpa [← e] using dim_map k Y f,
      fun h => M.faithful (le_iff.1 bot_le) fun k => by linarith [h k, dim_map k Y f, dim_bot (M := M) (A := A) k]⟩

theorem eq_of_eventually {F : I.Seq H → M.Noise A} (h : Internal F) {a b : ∀ i, H i} (e : ∀ᶠ i in I.𝒰, a i = b i) : F a = F b := by
  have (Z : M.Noise A) (k : κ) : M.dim k (F a ⊔ Z) = M.dim k (F b ⊔ Z) :=
    Internal.eq_of_eventually (g := fun a => M.dim k (F a ⊔ Z)) (by fun_prop) e
  exact le_antisymm (le_of_dim fun k => by simp [this]) (le_of_dim fun k => by simp [← this])

variable [∀ i, Fintype (J i)]

theorem apply_sum_le [∀ i, AddCommMonoid (H i)] (few : I.Tame fun i => Fintype.card (J i)) (F : (∀ i, H i) → M.Noise A)
    (hF : Internal (X := I.Seq H) F) (add : ∀ a b, F (a + b) ≤ F a ⊔ F b) {a : ∀ i, J i → H i}
    (h : ∀ j : ∀ i, Option (J i), F (fun i => (j i).elim 0 (a i)) ≤ Z) : F (fun i => ∑ j, a i j) ≤ Z := le_of_dim fun k => by
  let s (i m) := ∑ l ∈ .range m, (nth (J i) l).elim 0 (a i)
  have e (m : I.N) {m' : I → ℕ} (e : ∀ᶠ i in I.𝒰, m.out i = m' i) : F (fun i => s i (m.out i)) = F fun i => s i (m' i) :=
    eq_of_eventually hF (e.mono fun i => congrArg (s i))
  have := (N.mk _ few).le_add_mul (c := 0) (fun m => M.dim k (F (fun i => s i (m.out i)) ⊔ Z))
    (fun m _ => (add_zero _).ge.trans' <| dim_mono k <| sup_le (by
      rw [e _ m.out_succ]
      simp only [s, Finset.sum_range_succ]
      exact (add _ _).trans (sup_le_sup_left (h _) _)) le_sup_right)
    ((internal_const k).fin_dim ((hF.comp (internal_id.indexedN.map s).internal).fin_sup (internal_const Z)))
  rw [e _ (N.out_mk few), e _ (N.out_zero I), show F (fun i => s i 0) ⊔ Z = Z from sup_eq_right.2 (h fun _ => none)] at this
  simpa only [s, sum_nth, mul_zero, add_zero] using this

theorem map_add_le (Y : M.Noise B) (f g : B.Hom A) : Y.map (f + g) ≤ Y.map f ⊔ Y.map g :=
  map_le_iff.2 fun x m => mem_sup.2 ⟨_, app_mem_map f m, _, app_mem_map g m, by simp⟩

theorem sum_mem (few : I.Tame fun i => Fintype.card (J i)) {f : ∀ i, J i → B i →+ A i} {V : M.Noise B} {x} (m : x ∈ V)
    (h : ∀ j : ∀ i, Option (J i), Hom.app (fun i => (j i).elim 0 (f i)) x ∈ Z) : Hom.app (fun i => ∑ j, f i j) x ∈ Z :=
  M.generic few m h fun Y k => map_le_iff.1 <| apply_sum_le (H := fun i => B i →+ A i) few (Noise.map Y)
    ((internal_const Y).fin_map' indexed_id) (map_add_le Y) fun j => map_le_iff.2 (k j)

def lub (s : Set (M.Noise A)) : M.Noise A := Classical.epsilon (IsLUB s)

theorem lub_eq {s : Set (M.Noise A)} (h : ∀ Z, Y ≤ Z ↔ ∀ V ∈ s, V ≤ Z) : lub s = Y :=
  have := isLUB_iff_le_iff.2 h; (Classical.epsilon_spec ⟨_, this⟩).unique this

theorem map_total_le_iff {n} {P : M.Noise (A.pow n)} {Y : I.N → M.Noise A}
    (h : ∀ j < n, (∀ x ∈ P, (Hom.eval A n j).app x ∈ Y j) ∧ ∀ x ∈ Y j, (Hom.single A n j).app x ∈ P) :
    P.map (fun i => ∑ l, Pi.evalAddMonoidHom (fun _ => A i) l) ≤ Z ↔ ∀ j < n, Y j ≤ Z := by
  refine ⟨fun le j lt x m => ?_, fun le => map_le_iff.2 fun x m => sum_mem (by simpa using n.is_out.tame) m fun l => ?_⟩
  · have := map_le_iff.1 le _ ((h j lt).2 x m)
    rwa [Hom.app_app (.id A) ((N.lt_iff_out.1 lt).mono fun i lt a => by simp [Hom.single, lt]), Hom.id_app] at this
  · obtain ⟨j, e⟩ : ∃ j : I.N, ∀ᶠ i in I.𝒰, j.out i = min ((l i).elim (n.out i) (·.1)) (n.out i) := ⟨n.capped _, N.out_mk _⟩
    rw [Hom.app_congr (g := .eval A n j) (e.mono fun i e a => by cases h : l i <;> simp [Hom.eval, e, h])]
    obtain lt | ge := lt_or_ge j n
    · exact le j lt ((h j lt).1 x m)
    · rw [Hom.app_congr (g := 0) ((N.le_iff_out.1 ge).mono fun i e a => by simp [Hom.eval, e.not_gt])]; simp

theorem lub_lt (n : I.N) {Y : T → I.N → M.Noise A} (h : Internal fun x : T × I.N => Y x.1 x.2) :
    (Internal fun s => lub (Y s '' .Iio n)) ∧ ∀ s Z, lub (Y s '' .Iio n) ≤ Z ↔ ∀ j < n, Y s j ≤ Z := by
  have {J} (p : I.Seq J → T) (k : Internal p) :
      (Internal fun s => lub (Y (p s) '' .Iio n)) ∧ ∀ s Z, lub (Y (p s) '' .Iio n) ≤ Z ↔ ∀ j < n, Y (p s) j ≤ Z := by
    obtain ⟨P, a, b⟩ := M.exists_pi n (Y := fun s => Y (p s)) (h.comp₂ (k.comp internal_id.fst) internal_id.snd)
    have e (s) : lub (Y (p s) '' .Iio n) = _ := lub_eq fun Z => (map_total_le_iff (b s)).trans (by simp)
    simp only [e]
    exact ⟨a.fin_map _, fun s _ => map_total_le_iff (b s)⟩
  exact ⟨.of_seq fun p k => (this p k).1, fun s => (this (J := fun _ => Unit) _ (internal_const s)).2 fun _ => ()⟩

theorem lub_range (few : I.Tame fun i => Fintype.card (J i)) {Y : T → (∀ i, Option (J i)) → M.Noise A}
    (h : Internal fun x : T × I.Seq fun i => Option (J i) => Y x.1 x.2) :
    (Internal fun s => lub (.range (Y s))) ∧ ∀ s Z, lub (.range (Y s)) ≤ Z ↔ ∀ j, Y s j ≤ Z := by
  obtain ⟨a, b⟩ := lub_lt (N.mk _ few + 1) (Y := fun s k => Y s fun i => nth (J i) (k.out i))
    (h.comp₂ internal_id.fst (internal_id.snd.indexedN.map fun i => nth (J i)).internal)
  have c (s Z) := (b s Z).trans <| show _ ↔ ∀ j, Y s j ≤ Z from ⟨fun le j => by
    choose k lt e using fun i => exists_nth (j i)
    have t : I.Tame fun i => k i := few.of_le (.of_forall fun i => by simpa using lt i)
    refine le_of_eq_of_le ?_ (le (.mk k t) (N.lt_add_one_iff.2 (N.val_le.1 ((N.is_mk t).le (N.is_mk few) (by simp [lt])))))
    exact eq_of_eventually (h.comp₂ (internal_const s) internal_id) ((N.out_mk t).mono fun i h => (e i).symm.trans (congrArg _ h.symm)),
    fun le _ _ => le _⟩
  simp only [fun s => lub_eq (s := .range (Y s)) fun Z => (c s Z).trans (by simp)]
  exact ⟨a, c⟩

end FinModel.Noise
end FiniteCoverTheory.DivisibilityMarkings
