import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Main

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Filter Index Model Model.Noise

variable {I : Index} {M : Model I} {A : Carrier I}

theorem Carrier.Hom.sum_telescope {F : Elements I} (φ : I.N → A.Hom (int I)) (hφ : Internal φ) (n : I.N) (x : F.E A) :
    Hom.sum n (fun j => φ (j + 1) - φ j) x = φ n x - φ 0 x := by
  rw [← Hom.sub_app]
  refine Hom.app_eq_of_points (fun α => Point.val_ext ?_) x
  refine N.induction (P := fun n => (Hom.sum n (fun j => φ (j + 1) - φ j) α).val = ((φ n - φ 0) α).val) n (by simp)
    fun j _ h => ?_
  rw [Hom.sum_succ, Point.val_add, h]; simp

theorem Model.eventually_le_β (Y : M.Noise (int I)) : ∀ᶠ t in atTop, Y ≤ M.β t :=
  let ⟨t, _, h⟩ := le_β Y; (eventually_ge_atTop t).mono fun _ k => h.trans (β_mono k)

structure Model.Quot (M : Model I) where
  N : I.Z
  ne : N ≠ 0
  R : M.Noise (int I)

namespace Model.Quot
variable (Q : M.Quot) (r : M.Rank) {t : I.K} {x : M.E (int I)} {Y Z : M.Noise (int I)} {c v : I.Z}

def null : AddSubgroup (M.E (int I)) where
  carrier := {x | ∃ y, x - Q.N • y ∈ Q.R}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨y, h⟩ ⟨z, k⟩ => ⟨y + z, by convert add_mem h k using 1; module⟩
  neg_mem' := fun ⟨y, h⟩ => ⟨-y, by convert neg_mem h using 1; module⟩

def part (t : I.K) : M.Noise (int I) := Q.R ⊔ Q.N • M.β t

theorem mem_null (h : x ∈ Q.part t) : x ∈ Q.null := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Noise.mem_sup.1 h
  obtain ⟨z, -, rfl⟩ := mem_smul.1 hz
  exact ⟨z, by simpa⟩

theorem mem_part (le : Q.R ≤ M.β t) (hx : x ∈ M.β t) (h : x ∈ Q.null) : x ∈ Q.part t := by
  obtain ⟨y, h⟩ := h
  have := cancel Q.ne (x := y) (w := t) (by simpa using sub_mem hx (le h))
  exact Noise.mem_sup.2 ⟨_, h, _, smul_mem_smul _ (β_mono (by simp) this), by simp⟩

theorem exists_dim (Y : M.Noise (int I)) : ∃ a, ∀ t, Q.R ≤ M.β t → Y ≤ M.β t → a = r.gap Y (Q.part t) := by
  obtain ⟨s, h, k⟩ := ((eventually_le_β Q.R).and (eventually_le_β Y)).exists
  refine ⟨r.gap Y (Q.part s), fun t h' k' => ?_⟩
  rw [r.gap_eq, r.gap_eq]; congr 2; ext x
  simp only [mem_inf]
  exact and_congr_right fun m => ⟨fun p => Q.mem_part h' (k' m) (Q.mem_null p), fun p => Q.mem_part h (k m) (Q.mem_null p)⟩

def dim (Y : M.Noise (int I)) : I.K := (Q.exists_dim r Y).choose

theorem dim_eq (h : Q.R ≤ M.β t) (k : Y ≤ M.β t) : Q.dim r Y = r.gap Y (Q.part t) := (Q.exists_dim r Y).choose_spec t h k

theorem eventually_dim (Y) : ∀ᶠ t in atTop, Q.dim r Y = r.gap Y (Q.part t) :=
  ((eventually_le_β Q.R).and (eventually_le_β Y)).mono fun _ h => Q.dim_eq r h.1 h.2

theorem dim_nonneg (Y) : 0 ≤ Q.dim r Y := let ⟨_, h⟩ := (Q.eventually_dim r Y).exists; h ▸ r.gap_nonneg _ _

theorem dim_bot : Q.dim r ⊥ = 0 := let ⟨_, h⟩ := (Q.eventually_dim r ⊥).exists; by simp [h]

theorem dim_le_add_gap (Y Z) : Q.dim r Y ≤ Q.dim r Z + r.gap Y Z := by
  obtain ⟨t, h, k⟩ := ((Q.eventually_dim r Y).and (Q.eventually_dim r Z)).exists
  linarith [r.gap_triangle Y Z (Q.part t)]

theorem dim_sup_le (Y Z) : Q.dim r (Y ⊔ Z) ≤ Q.dim r Y + Q.dim r Z := by
  obtain ⟨t, h, k, l⟩ := ((Q.eventually_dim r Y).and ((Q.eventually_dim r Z).and (Q.eventually_dim r (Y ⊔ Z)))).exists
  linarith [r.gap_sup_le Y Z (Q.part t)]

theorem dim_le_dim (h : ∀ x ∈ Y, ∃ y ∈ Z, x - y ∈ Q.null) : Q.dim r Y ≤ Q.dim r Z := by
  obtain ⟨t, hR, hY, hZ⟩ := ((eventually_le_β Q.R).and ((eventually_le_β Y).and (eventually_le_β Z))).exists
  rw [Q.dim_eq r hR hY, Q.dim_eq r hR hZ]
  refine sub_le_sub_right (r.dim_mono (sup_le (le_iff.2 fun x m => ?_) le_sup_right)) _
  obtain ⟨y, m', n⟩ := h x m
  exact Noise.mem_sup.2 ⟨y, m', _, Q.mem_part hR (sub_mem (hY m) (hZ m')) n, by simp⟩

theorem dim_le_gap (h : ∀ x ∈ Y, x ∈ Z → x ∈ Q.null) : Q.dim r Y ≤ r.gap Y Z := by
  have := Q.dim_le_dim r (Y := Y ⊓ Z) (Z := ⊥) fun x m => ⟨0, by simp, by simpa using h x (mem_inf.1 m).1 (mem_inf.1 m).2⟩
  linarith [Q.dim_le_add_gap r Y (Y ⊓ Z), Q.dim_bot r, r.gap_inf_le Y Y Z, r.gap_self Y]

def ideal : Submodule I.Z (M.E (int I)) where
  carrier := {x | ∀ c : I.Z, c • x ∈ Q.null}
  zero_mem' := by simp
  add_mem' h k c := by simpa using add_mem (h c) (k c)
  smul_mem' a x h c := by simpa [mul_smul] using h (c * a)

theorem ideal_le (h : x ∈ Q.ideal) : x ∈ Q.null := by simpa using h 1

theorem mem_ideal (h : ∀ c : I.Z, c.size ≤ Q.N.size → c • x ∈ Q.R) : x ∈ Q.ideal := fun c =>
  ⟨c.quo Q.N • x, by simpa [Z.rem, sub_smul, mul_smul] using h _ (Z.size_rem_le c Q.ne)⟩

theorem smul_mem_ideal (x : M.E (int I)) : Q.N • x ∈ Q.ideal := fun c => ⟨c • x, by simp [smul_comm c]⟩

theorem iSup_le_ideal {n} {Y : I.N → M.Noise (int I)} (h : ∀ j < n, ∀ x ∈ Y j, x ∈ Q.ideal)
    (hY : Internal Y := by fun_prop) : ∀ x ∈ Noise.iSup n Y, x ∈ Q.ideal := fun x m c => by
  obtain ⟨t, hR, le⟩ := ((eventually_le_β Q.R).and (eventually_le_β (c • Noise.iSup n Y))).exists
  suffices c • Noise.iSup n Y ≤ Q.part t from Q.mem_null (this (smul_mem_smul c m))
  rw [smul_iSup c, Noise.iSup_le_iff] at le ⊢
  exact fun j lt => smul_le_iff.2 fun y m => Q.mem_part hR (le j lt (smul_mem_smul c m)) (h j lt y m c)

theorem induction {Y : M.Noise A} {x} (m : x ∈ Y) (φ : I.N → A.Hom (int I)) (n : I.N) (zero : φ 0 x = 0)
    (succ : ∀ j < n, ∀ x ∈ Y, φ (j + 1) x - φ j x ∈ Q.ideal) (hφ : Internal φ := by fun_prop) : φ n x ∈ Q.ideal := by
  rw [← sub_zero (φ n x), ← zero, ← Hom.sum_telescope φ hφ]
  refine Q.iSup_le_ideal (n := n) (Y := fun j => Y.map (φ (j + 1) - φ j)) (by simpa using succ) (by fun_prop) _ ?_
  exact Noise.sum_mem fun j lt => Noise.le_iSup (fun j => Y.map (φ (j + 1) - φ j)) lt (by fun_prop) (app_mem_map _ m)

def image (c : I.Z) : I.K := Q.dim r (c • M.β Q.N.size)

theorem dim_le_image (h : ∀ x ∈ Y, ∃ Z : M.Noise (int I), ∃ y ∈ Z, x - c • y ∈ Q.ideal) : Q.dim r Y ≤ Q.image r c := by
  refine Q.dim_le_dim r fun x m => ?_
  obtain ⟨Z, y, m', h⟩ := h x m
  obtain ⟨t, -, le⟩ := le_β Z
  obtain ⟨y, -, z, hz, rfl⟩ := divide Q.ne (le m')
  refine ⟨_, smul_mem_smul c hz, Q.ideal_le ?_⟩
  convert add_mem h (Q.smul_mem_ideal (c • y)) using 1; module

theorem image_le_dim (le : Q.N.size ≤ t) : Q.image r c ≤ Q.dim r (c • M.β t) :=
  Q.dim_le_dim r fun x m => ⟨x, smul_mono (β_mono le) m, by simp⟩

theorem image_le_of_dvd (h : c ∣ v) : Q.image r v ≤ Q.image r c := by
  obtain ⟨a, rfl⟩ := h
  refine Q.dim_le_image r fun x m => ?_
  obtain ⟨y, k, rfl⟩ := mem_smul.1 m
  exact ⟨_, _, smul_mem_smul a k, by simp [mul_smul]⟩

theorem image_of_dvd (h : Q.N ∣ v) : Q.image r v ≤ 0 := (Q.image_le_of_dvd r h).trans <|
  (Q.dim_le_gap r fun _ m _ => let ⟨y, _, e⟩ := mem_smul.1 m; e ▸ Q.ideal_le (Q.smul_mem_ideal y)).trans (r.gap_self _).le

theorem image_le_add {c'} (h : c.gcd c' ∣ v) : Q.image r v ≤ Q.image r c + Q.image r c' := by
  obtain ⟨a, b, e, -⟩ := c.bezout c'
  refine (Q.image_le_of_dvd r h).trans <| le_trans ?_ <|
    add_le_add (Q.image_le_of_dvd r (dvd_mul_left c a)) (Q.image_le_of_dvd r (dvd_mul_left c' b))
  refine (Q.dim_le_dim r fun x m => ?_).trans (Q.dim_sup_le r _ _)
  obtain ⟨y, k, rfl⟩ := mem_smul.1 m
  exact ⟨_, add_mem_sup (smul_mem_smul _ k) (smul_mem_smul _ k), by simp [← e, add_smul]⟩

variable {Y : M.Noise A} {f g : A.Hom (int I)}

theorem image_le_gap (h : ∀ x ∈ Y, c • f x - v • g x ∈ Q.ideal) (ker : ∀ x ∈ Z, x ∈ Q.ideal) (le : Q.N.size ≤ t) :
    Q.image r v ≤ r.gap (Y.map f) Z + r.gap (M.β t) (Y.map g) := by
  have h₁ : Q.dim r (v • Y.map g) ≤ Q.dim r (c • Y.map f) := Q.dim_le_dim r fun _ m => by
    obtain ⟨_, k, rfl⟩ := mem_smul.1 m
    obtain ⟨x, l, rfl⟩ := Noise.mem_map.1 k
    exact ⟨_, smul_mem_smul c (app_mem_map f l), Q.ideal_le (by simpa using neg_mem (h x l))⟩
  have h₂ : Q.dim r (c • Y.map f) ≤ r.gap _ (c • Z) := Q.dim_le_gap r fun _ _ m => by
    obtain ⟨x, k, rfl⟩ := mem_smul.1 m
    exact ker x k c
  linarith [Q.image_le_dim r (c := v) le, Q.dim_le_add_gap r (v • M.β t) (v • Y.map g),
    r.gap_smul_le (M.β t) (Y.map g) v, r.gap_smul_le (Y.map f) Z c]

theorem gap_le_image (h : ∀ x ∈ Y, c • f x - v • g x ∈ Q.ideal) (ker : ∀ x ∈ Z, x ∈ Q.ideal) (le : Q.N.size ≤ t)
    (box : Y.map f ≤ M.β t) : r.gap (Y.map f) Z + Q.image r c ≤ Q.image r v + r.gap (M.β t) Z := by
  have h₁ : Q.dim r (c • (Y.map f ⊔ Z)) ≤ Q.image r v := Q.dim_le_image r fun _ m => by
    obtain ⟨_, k, rfl⟩ := mem_smul.1 m
    obtain ⟨_, l, z, hz, rfl⟩ := Noise.mem_sup.1 k
    obtain ⟨x, hx, rfl⟩ := Noise.mem_map.1 l
    exact ⟨_, _, app_mem_map g hx, by convert add_mem (h x hx) (Q.ideal.smul_mem c (ker z hz)) using 1; module⟩
  have h₂ := r.gap_sup (M.β t) (Y.map f) Z
  rw [sup_of_le_left box] at h₂
  linarith [Q.image_le_dim r (c := c) le, Q.dim_le_add_gap r (c • M.β t) (c • (Y.map f ⊔ Z)),
    r.gap_smul_le (M.β t) (Y.map f ⊔ Z) c]

end Model.Quot
end FiniteCoverTheory.DivisibilityMarkings
