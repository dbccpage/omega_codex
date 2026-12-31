import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.UnramifiedFrobenius
noncomputable section
open Classical
namespace PadicSections.G.IteratedDifferences
open PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius
variable (O : Type) [CommRing O] {Γ T : Type} [Group Γ] [Ring T] [Algebra O T]
def D : List Γ → (Γ → T) → T
  | [], F => F 1
  | g :: L, F => D L fun h => F (g * h) - F h
theorem D_map {B : Type} [Ring B] (f : T →+ B) (L : List Γ) : ∀ F : Γ → T, f (D L F) = D L fun h => f (F h) := by
  induction L with
  | nil => intro F; rfl
  | cons g L ih => intro F; simp only [D, ih, map_sub]
theorem D_add (L : List Γ) : ∀ F G : Γ → T, D L (fun h => F h + G h) = D L F + D L G := by
  induction L with
  | nil => intro F G; rfl
  | cons g L ih => intro F G; simp only [D, ← ih]; congr 1; ext h; abel
theorem D_sub (L : List Γ) (F G : Γ → T) : D L (fun h => F h - G h) = D L F - D L G := by
  rw [eq_sub_iff_add_eq, ← D_add]; simp
theorem D_mem (W : Submodule O T) (L : List Γ) : ∀ F : Γ → T, (∀ h, F h ∈ W) → D L F ∈ W := by
  induction L with
  | nil => intro F hF; exact hF 1
  | cons g L ih => intro F hF; exact ih _ fun h => sub_mem (hF _) (hF _)
theorem D_zero (L : List Γ) : D L (fun _ => (0 : T)) = 0 := by
  simpa using D_sub L (fun _ => (0 : T)) fun _ => 0
theorem D_sum {ι : Type} (s : Finset ι) (L : List Γ) (F : ι → Γ → T) : D L (fun h => ∑ i ∈ s, F i h) = ∑ i ∈ s, D L (F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using D_zero L
  | insert a s ha ih => simp only [Finset.sum_insert ha, D_add, ih]
theorem D_mul (a : T) (L : List Γ) (F : Γ → T) : D L (fun h => a * F h) = a * D L F :=
  (D_map (AddMonoidHom.mulLeft a) L F).symm
theorem D_m (m : Γ →* Tˣ) (L : List Γ) : D L (fun h => (m h : T)) = (L.map fun g => (m g : T) - 1).prod := by
  induction L with
  | nil => simp [D]
  | cons g L ih => simp only [D, List.map_cons, List.prod_cons, ← ih, ← D_mul]; congr 1; ext h; simp [sub_mul]
variable (m : Γ →* Tˣ)
theorem gen (g : Γ) : (m g : T) - 1 ∈ AugmentationPower O m 1 := by
  rw [AugmentationPower, pow_one]; exact Submodule.subset_span ⟨g, rfl⟩
variable {O m}
theorem mulI {a b : T} {i j : ℕ} (ha : a ∈ AugmentationPower O m i) (hb : b ∈ AugmentationPower O m j) : a * b ∈ AugmentationPower O m (i + j) := by
  rw [AugmentationPower, pow_add]; exact Submodule.mul_mem_mul ha hb
theorem succ_le (k : ℕ) : AugmentationPower O m (k + 2) ≤ AugmentationPower O m (k + 1) := by
  have h : AugmentationPower O m 2 ≤ AugmentationPower O m 1 := by
    rw [AugmentationPower, pow_two, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (gen O m (g * h)) (gen O m g)) (gen O m h)
    rw [SetLike.mem_coe]; convert this using 1
    simp only [map_mul, Units.val_mul]; noncomm_ring
  unfold AugmentationPower at *
  rw [pow_add, pow_add]; exact mul_le_mul' le_rfl h
theorem anti {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) : AugmentationPower O m j ≤ AugmentationPower O m i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact (succ_le k).trans ih
theorem pow_mem_augmentationPower {a : T} (ha : a ∈ AugmentationPower O m 1) (i : ℕ) : a ^ i ∈ AugmentationPower O m i := by
  rw [AugmentationPower, pow_one] at ha; exact Submodule.pow_mem_pow _ ha i
theorem prod_sub_one_mem_augmentationPower (L : List Γ) : (L.map fun g => (m g : T) - 1).prod ∈ AugmentationPower O m L.length := by
  induction L with
  | nil => simpa using pow_mem_augmentationPower (gen O m 1) 0
  | cons g L ih => simpa [add_comm] using mulI (gen O m g) ih
variable (O m) in
def J (d : ℕ) : Submodule O T := AugmentationPower O m d ⊔ AugmentationPower O m (d + 1)
theorem J_succ (d : ℕ) : J O m (d + 1) = AugmentationPower O m (d + 1) := sup_eq_left.2 (succ_le d)
theorem J_le (d : ℕ) : J O m (d + 1) ≤ J O m d := by rw [J_succ]; exact le_sup_right
theorem mul_mem_filtration_add {a b : T} {i j : ℕ} (ha : a ∈ J O m i) (hb : b ∈ J O m j) : a * b ∈ J O m (i + j) := by
  obtain ⟨a, h1, a', ha', rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨b, h2, b', hb', rfl⟩ := Submodule.mem_sup.1 hb
  rw [add_mul, mul_add, mul_add]
  exact add_mem (add_mem (Submodule.mem_sup_left (mulI h1 h2)) (Submodule.mem_sup_right (mulI (j := j + 1) h1 hb')))
    (Submodule.mem_sup_right (add_mem (anti (by omega) (by omega) (mulI ha' h2)) (anti (by omega) (by omega) (mulI ha' hb'))))
variable (O m) in
def Good (d : ℕ) (F : Γ → T) : Prop := ∀ L : List Γ, D L F ∈ J O m (d + L.length)
theorem Good.add {d : ℕ} {F G : Γ → T} (hF : Good O m d F) (hG : Good O m d G) : Good O m d fun h => F h + G h :=
  fun L => by rw [D_add]; exact add_mem (hF L) (hG L)
theorem Good.sub {d : ℕ} {F G : Γ → T} (hF : Good O m d F) (hG : Good O m d G) : Good O m d fun h => F h - G h :=
  fun L => by rw [D_sub]; exact sub_mem (hF L) (hG L)
theorem Good.del {d : ℕ} {F : Γ → T} (hF : Good O m d F) (g : Γ) : Good O m (d + 1) fun h => F (g * h) - F h :=
  fun L => by have := hF (g :: L); rwa [List.length_cons, add_comm L.length, ← add_assoc] at this
theorem Good.shift {d : ℕ} {F : Γ → T} (hF : Good O m d F) (g : Γ) : Good O m d fun h => F (g * h) := by
  have h1 : Good O m d fun h => F (g * h) - F h := fun L => J_le _ (by rw [add_right_comm]; exact hF.del g L)
  simpa using h1.add hF
theorem Good.mul {d e : ℕ} {F G : Γ → T} (hF : Good O m d F) (hG : Good O m e G) : Good O m (d + e) fun h => F h * G h := by
  intro L
  induction L generalizing d e F G with
  | nil => exact mul_mem_filtration_add (i := d) (j := e) (hF []) (hG [])
  | cons g L ih =>
    have h1 := ih (hF.del g) (hG.shift g)
    have h2 := ih hF (hG.del g)
    rw [show d + 1 + e + L.length = d + e + (g :: L).length by simp; ring] at h1
    rw [show d + (e + 1) + L.length = d + e + (g :: L).length by simp; ring] at h2
    convert add_mem h1 h2 using 1
    rw [← D_add, D]; congr 1; ext h; noncomm_ring
theorem good_const {d : ℕ} {a : T} (ha : a ∈ AugmentationPower O m d) : Good O m d fun _ => a := by
  rintro (_ | ⟨g, L⟩)
  · exact Submodule.mem_sup_left ha
  · simp [D, D_zero]
theorem good_one : Good O m 0 fun _ => 1 := good_const (by simpa using pow_mem_augmentationPower (gen O m 1) 0)
theorem good_m : Good O m 0 fun h => (m h : T) := fun L => by
  rw [D_m, zero_add]; exact Submodule.mem_sup_left (prod_sub_one_mem_augmentationPower L)
theorem Good.pow {F : Γ → T} (hF : Good O m 0 F) (N : ℕ) : Good O m 0 fun h => F h ^ N := by
  induction N with
  | zero => simpa using good_one
  | succ N ih => simpa [pow_succ] using ih.mul hF
end PadicSections.G.IteratedDifferences
