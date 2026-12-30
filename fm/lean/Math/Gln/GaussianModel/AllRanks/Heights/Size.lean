import Gln.GaussianModel.MaassForms.Variety.Degree.TiltedHeight
import Gln.GaussianModel.MaassForms.RichFields.MixtureHeight
import Gln.GaussianModel.Foundations.Classes.Transport

noncomputable section

namespace Grand
open GaussianFoundations Lin.Sub Maass Filter Topology

variable {L : Lin} {ι κ μ α : Type} [Finite ι] [Finite κ] [Finite μ] {s t δ ε Λ : ℝ} {X Y N : L.Sub ι}

section
variable [Ranked L] [Degrees L]

def HasSize (X : L.Sub ι) (s δ : ℝ) : Prop := ∃ B, Bdl B ∧ ht B ≤ s ∧ dist B X ≤ δ

theorem hasSize_zero : HasSize X s 0 ↔ Bdl X ∧ ht X ≤ s :=
  ⟨fun ⟨_, b, h, d⟩ => dist_le_zero.1 d ▸ ⟨b, h⟩, fun h => ⟨X, h.1, h.2, by simp⟩⟩

theorem exists_hasSize (X : L.Sub ι) (p : 0 < δ) : ∃ s, HasSize X s δ :=
  have ⟨B, b, d⟩ := (Degrees.dense (L := L) (ι := ι)).exists_dist_lt X p
  ⟨_, B, b, le_rfl, dist_comm X B ▸ d.le⟩

namespace HasSize

theorem size_nonneg : HasSize X s δ → 0 ≤ s := fun ⟨_, b, h, _⟩ => (ht_nonneg b).trans h

theorem error_nonneg : HasSize X s δ → 0 ≤ δ := fun ⟨_, _, _, d⟩ => dist_nonneg.trans d

theorem mono (h : HasSize X s δ) (l : s ≤ t) (l' : δ ≤ ε) : HasSize X t ε := h.imp fun _ h => ⟨h.1, h.2.1.trans l, h.2.2.trans l'⟩

theorem move (h : HasSize X s δ) (d : dist X Y ≤ ε) : HasSize Y s (δ + ε) :=
  h.imp fun B h => ⟨h.1, h.2.1, (dist_triangle B X Y).trans (add_le_add h.2.2 d)⟩

theorem of_height_le₂ (b : Bdl X) (h : ht X ≤ s) : HasSize X s 0 := hasSize_zero.2 ⟨b, h⟩

theorem of_neutral (n : Neutral X) : HasSize X 0 0 := of_height_le₂ n.1 n.2.le

protected theorem map (h : HasSize X s δ) (f : Mat ι κ) : HasSize (X.map f) s δ :=
  have ⟨B, b, h, d⟩ := h
  ⟨B.map f, Bdl.map b, (ht_map_le f b).trans h, (dist_map_le ..).trans d⟩

protected theorem comap (h : HasSize X s δ) (f : Mat κ ι) : HasSize (X.comap f) s δ :=
  have ⟨B, b, h, d⟩ := h
  ⟨B.comap f, Bdl.comap b, (ht_comap_le f b).trans h, (dist_comap_le ..).trans d⟩

protected theorem inf : HasSize X s δ → HasSize Y t ε → HasSize (X ⊓ Y) (s + t) (δ + ε) := fun ⟨B, b, h, d⟩ ⟨C, c, k, e⟩ =>
  ⟨B ⊓ C, Bdl.inf b c, (ht_inf_le b c).trans (add_le_add h k), (dist_inf_inf ..).trans (add_le_add d e)⟩

protected theorem sup : HasSize X s δ → HasSize Y t ε → HasSize (X ⊔ Y) (s + t) (δ + ε) := fun ⟨B, b, h, d⟩ ⟨C, c, k, e⟩ =>
  ⟨B ⊔ C, Bdl.sup b c, (ht_sup_le b c).trans (add_le_add h k), (dist_sup_sup ..).trans (add_le_add d e)⟩

theorem inf_neutral (h : HasSize X s δ) (n : Neutral N) : HasSize (X ⊓ N) s δ := by simpa using h.inf (of_neutral n)

theorem sup_neutral (h : HasSize X s δ) (n : Neutral N) : HasSize (X ⊔ N) s δ := by simpa using h.sup (of_neutral n)

protected theorem prod {Y : L.Sub κ} (h : HasSize X s δ) (k : HasSize Y t ε) : HasSize (X.prod Y) (s + t) (δ + ε) := (h.comap _).inf (k.comap _)

protected theorem reindex (h : HasSize X s δ) (e : ι ≃ κ) : HasSize (X.reindex e) s δ := h.comap _

protected theorem relSymm {R : L.Sub (ι ⊕ κ)} (h : HasSize R s δ) : HasSize R.relSymm s δ := h.comap _

protected theorem relComp {S : L.Sub (κ ⊕ μ)} {R : L.Sub (ι ⊕ κ)} (h : HasSize S s δ) (k : HasSize R t ε) :
    HasSize (S.relComp R) (s + t) (δ + ε) := by
  rw [add_comm s, add_comm δ]; exact ((k.comap _).inf (h.relSymm.comap _)).map _

protected theorem relImage {R : L.Sub (ι ⊕ κ)} (h : HasSize R s δ) (k : HasSize X t ε) : HasSize (R.relImage X) (s + t) (δ + ε) := by
  rw [add_comm s, add_comm δ]; exact ((k.comap _).inf h).map _

protected theorem relPreimage {R : L.Sub (κ ⊕ ι)} (h : HasSize R s δ) (k : HasSize X t ε) : HasSize (R.relPreimage X) (s + t) (δ + ε) := by
  simpa using h.relSymm.relImage k

protected theorem comp {g : L.Map κ μ} {f : L.Map ι κ} (h : HasSize g.graph s δ) (k : HasSize f.graph t ε) :
    HasSize (g.comp f).graph (s + t) (δ + ε) := f.graph_comp g ▸ h.relComp k

protected theorem finsetInf {β : Type*} {A : Finset β} {X : β → L.Sub ι} {s δ : β → ℝ} (h : ∀ a ∈ A, HasSize (X a) (s a) (δ a)) :
    HasSize (A.inf X) (∑ a ∈ A, s a) (∑ a ∈ A, δ a) := by
  induction A using Finset.cons_induction with
  | empty => simpa using of_neutral (L := L) (ι := ι) Neutral.top
  | cons a A _ ih => rw [Finset.inf_cons, Finset.sum_cons, Finset.sum_cons]; exact (h a (by simp)).inf (ih fun b m => h b (by simp [m]))

protected theorem finsetSup {β : Type*} {A : Finset β} {X : β → L.Sub ι} {s δ : β → ℝ} (h : ∀ a ∈ A, HasSize (X a) (s a) (δ a)) :
    HasSize (A.sup X) (∑ a ∈ A, s a) (∑ a ∈ A, δ a) := by
  induction A using Finset.cons_induction with
  | empty => simpa using of_neutral (L := L) (ι := ι) Neutral.bot
  | cons a A _ ih => rw [Finset.sup_cons, Finset.sum_cons, Finset.sum_cons]; exact (h a (by simp)).sup (ih fun b m => h b (by simp [m]))

protected theorem inter [Fintype α] {X : α → L.Sub ι} {s δ : α → ℝ} (h : ∀ a, HasSize (X a) (s a) (δ a)) :
    HasSize (inter X) (∑ a, s a) (∑ a, δ a) := by
  convert HasSize.finsetInf (A := .univ) fun a _ => h a; ext; simp

protected theorem pi [Fintype α] {X : α → L.Sub ι} {s δ : α → ℝ} (h : ∀ a, HasSize (X a) (s a) (δ a)) :
    HasSize (pi X) (∑ a, s a) (∑ a, δ a) := .inter fun a => (h a).comap _

theorem exact (h : HasSize X s δ) (f : Mat ι κ) : ∃ t ε, HasSize (X ⊓ ker f) t ε ∧ HasSize (X.map f) (s - t) (δ - ε) := by
  obtain ⟨B, b, h, d⟩ := h
  refine ⟨_, _, ⟨B ⊓ ker f, by in_class, le_rfl, le_rfl⟩, B.map f, Bdl.map b, by linarith [ht_exact f b], ?_⟩
  have h₁ := rk_exact f (B ⊔ X)
  have h₂ := rk_exact f (B ⊓ X)
  have h₃ : rk (B ⊓ ker f ⊔ X ⊓ ker f) ≤ rk ((B ⊔ X) ⊓ ker f) := rk_mono (sup_le (by gcongr; simp) (by gcongr; simp))
  have h₄ : rk ((B ⊓ X).map f) ≤ rk (B.map f ⊓ X.map f) := rk_mono (le_inf (by gcongr; simp) (by gcongr; simp))
  rw [Lin.Sub.map_sup] at h₁
  simp only [dist_eq_rk, ← inf_inf_distrib_right] at d ⊢
  linarith

end HasSize
end

variable [World L]

@[simp] theorem hasSize_perm (g) : HasSize (perm g X) s δ ↔ HasSize X s δ := by
  have key g (X : L.Sub ι) : HasSize X s δ → HasSize (perm g X) s δ := fun ⟨B, b, h, d⟩ => ⟨perm g B, by simpa, by rwa [ht_perm g b], by simpa⟩
  exact ⟨fun h => by simpa using key g⁻¹ _ h, key g X⟩

theorem hasSize_tiltHt (p : 0 < Λ) (h : tiltHt Λ X ≤ s) : HasSize X s (s / Λ) := by
  obtain ⟨B, b, -, e⟩ := exists_tiltHt' p.le X
  exact ⟨B, b, by linarith [mul_nonneg p.le (dist_nonneg (x := B) (y := X))], (le_div_iff₀' p).2 (by linarith [ht_nonneg b])⟩

namespace HasSize

theorem tiltHt_le (h : HasSize X s δ) (l : 0 ≤ Λ) : tiltHt Λ X ≤ s + Λ * δ :=
  have ⟨_, b, h, d⟩ := h
  (Maass.tiltHt_le l b X).trans (by gcongr)

theorem exists_on (h : HasSize X s δ) (p : 0 < s) (n : Neutral N) (l : X ≤ N) :
    ∃ B, Bdl B ∧ ht B ≤ 2 * s ∧ dist B X ≤ 2 * δ ∧ B ≤ N ∧ ∀ S, On S N → On S X → On S B := by
  obtain rfl | q := h.error_nonneg.eq_or_lt
  · exact ⟨X, (hasSize_zero.1 h).1, by linarith [(hasSize_zero.1 h).2], by simp, l, fun _ _ h => h⟩
  have r := div_pos p q
  obtain ⟨B, b, le, o, e⟩ := exists_tiltHt r.le n l
  have k := h.tiltHt_le r.le
  have c := div_mul_cancel₀ s q.ne'
  exact ⟨B, b, by linarith [mul_nonneg r.le (dist_nonneg (x := B) (y := X))], le_of_mul_le_mul_left (by linarith [ht_nonneg b]) r, le, o⟩

theorem pieces (h : HasSize X s δ) (n : Neutral N) : ∃ t ε, HasSize (X ⊓ N) t ε ∧ HasSize (X ⊔ N) (s - t) (δ - ε) := by
  obtain ⟨B, b, h, d⟩ := h
  exact ⟨_, _, ⟨B ⊓ N, Bdl.inf b n.1, le_rfl, le_rfl⟩, B ⊔ N, Bdl.sup b n.1, by linarith [ht_sup_add_inf b n.1, n.2],
    by linarith [Degree.dist_pieces B X N]⟩

end HasSize
end Grand
