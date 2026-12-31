import Gln.GaussianModel.AllRanks.Heights.SupportFunction

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {L L' Ω : Lin} [World L] [World L'] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {Y : L'.Sub κ} {s δ c Λ : ℝ}
  {Φ : L.Sub (ι ⊕ Unit)}

theorem hasSize_of_scale (p : 0 < c) (h : ∀ Λ ≥ 0, tiltHt (c * Λ) X = c * tiltHt Λ Y) : HasSize X (c * s) δ ↔ HasSize Y s δ := by
  refine ⟨fun x => hasSize_iff_tiltHt.2 fun Λ l => le_of_mul_le_mul_left ?_ p, fun y => hasSize_iff_tiltHt.2 fun Λ l => ?_⟩
  · linarith [h Λ l, x.tiltHt_le (mul_nonneg p.le l)]
  · have q := div_nonneg l p.le
    rw [← mul_div_cancel₀ Λ p.ne', h _ q]; grw [y.tiltHt_le q]; linarith

theorem tiltHt_of_scale (p : 0 < c) (h : ∀ s δ, HasSize X (c * s) δ ↔ HasSize Y s δ) (l : 0 ≤ Λ) : tiltHt (c * Λ) X = c * tiltHt Λ Y := by
  have q := mul_nonneg p.le l
  obtain ⟨A, a, -, e⟩ := exists_tiltHt' q X
  obtain ⟨B, b, -, f⟩ := exists_tiltHt' l Y
  refine le_antisymm ((((h _ _).2 ⟨B, b, le_rfl, le_rfl⟩).tiltHt_le q).trans_eq (by rw [← f]; ring)) ?_
  grw [((h (ht A / c) _).1 ⟨A, a, (mul_div_cancel₀ _ p.ne').ge, le_rfl⟩).tiltHt_le l, ← e]
  exact le_of_eq (by field)

theorem InvertibleMatrixClass.size_emb (σ : SitedFieldEmbedding Ω L) (A : InvertibleMatrixClass Ω) : (InvertibleMatrixClass.emb σ A).Size s δ ↔ HasSize (σ A.graph) s δ := by
  obtain ⟨g, e⟩ := exists_graph_emb σ A; rw [Size, ← e, hasSize_perm]

theorem InvertibleMatrixClass.size_emb_matrixClass_iff (σ : SitedFieldEmbedding Ω L) (a : Auto Ω) : (InvertibleMatrixClass.emb σ (matrixClass a)).Size s δ ↔ HasSize (σ a.1.graph) s δ := by
  rw [emb_matrixClass, size_matrixClass, Auto.graph_hom]

theorem InvertibleMatrixClass.tilt_emb (σ : SitedFieldEmbedding Ω L) (A : InvertibleMatrixClass Ω) (Λ : ℝ) : (InvertibleMatrixClass.emb σ A).tilt Λ = tiltHt Λ (σ A.graph) := by
  obtain ⟨g, e⟩ := exists_graph_emb σ A; rw [tilt, ← e, tiltHt_perm]

theorem InvertibleMatrixClass.map_toPartialFieldEmb {Ω' : Lin} [Tensor Ω'] (σ : SitedFieldEmbedding Ω Ω') (A : InvertibleMatrixClass Ω) : A.map (σ.toPartialFieldEmb ⊤) = InvertibleMatrixClass.emb σ A := by
  obtain ⟨a, rfl⟩ := A.exists_rep
  rw [emb_matrixClass]; exact map_eq _ trivial (Auto.graph_hom ..).symm

theorem Height.tiltHt_le_of_hasSize (l : 0 ≤ Λ) (h : ∀ {s δ}, HasSize X s δ → HasSize Y s δ) : tiltHt Λ Y ≤ tiltHt Λ X :=
  have ⟨B, b, _, e⟩ := exists_tiltHt' l X
  e ▸ (h ⟨B, b, le_rfl, le_rfl⟩).tiltHt_le l

theorem tiltHt_pack (l : 0 ≤ Λ) (p : IsPacking Φ) (n : Neutral Φ) (i : Indep X Φ) : tiltHt Λ (pack Φ X) = tiltHt Λ X / Nat.card ι := by
  have q := Neutral.packBase n
  have e : tiltHt Λ (pack Φ X) = tiltHt Λ (X ⊓ (packBase Φ).pow ι) := le_antisymm
    (Height.tiltHt_le_of_hasSize l fun h => by rw [← p.packs.pack_inf_base, pack, inf_comm]; exact ((h.comap _).inf_neutral n).map _)
    (Height.tiltHt_le_of_hasSize l fun h => by rw [← p.packs.unpack_pack, unpack, inf_comm]; exact ((h.comap _).inf_neutral n).map _)
  have := p.nonempty; have := Fintype.ofFinite ι
  refine e.trans (le_antisymm ((tiltHt_inf_pow_le l q i.base).trans_eq (by rw [p.rk_base, inv_mul_eq_div])) ((div_le_iff₀' (mod_cast Nat.card_pos)).2 ?_))
  obtain ⟨B, b, -, e⟩ := exists_tiltHt' l (X ⊓ (packBase Φ).pow ι)
  have h : HasSize ((X ⊓ (packBase Φ).pow ι).left ι) _ _ := .inter fun _ => .comap ⟨B, b, le_rfl, le_rfl⟩ _
  rw [show (X ⊓ (packBase Φ).pow ι).left ι = X.left ι ⊓ (packBase Φ).pow _ by ext; simpa [forall_and] using fun _ => forall_comm] at h
  replace h := ((h.comap .fst).inf_neutral (Neutral.packAlong (κ := ι) n)).map .snd
  rw [inf_comm _ (packAlong ι Φ), ← pack, (p.along ι).pack_inf_base, p.pack_left i] at h
  exact (h.tiltHt_le l).trans_eq (by simp [← e]; ring)

theorem hasSize_pack (p : IsPacking Φ) (n : Neutral Φ) (i : Indep X Φ) : HasSize (pack Φ X) (s / Nat.card ι) (δ / Nat.card ι) ↔ HasSize X s δ := by
  have := p.nonempty
  simp +contextual only [hasSize_iff_tiltHt, tiltHt_pack _ p n i, mul_div, ← add_div, div_le_div_iff_of_pos_right (Nat.cast_pos.2 (Nat.card_pos (α := ι)) : (0 : ℝ) < _)]

end Grand
