import Gln.GaussianModel.Foundations.Motives.Crossings.LocalMeasure
import Gln.GaussianModel.Foundations.Classes.LinearRelations

noncomputable section
namespace FiniteCoverTheory.Cost.Locality
open GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Crossings Lin.Sub MeasureTheory Set Filter

variable {L : Lin} [World L] [Sheaves L] [Places L] {F F' G G' Λ Λ' : L.Sheaf Unit} {X Y : L.Sub Unit} {R : L.Sheaf (Unit ⊕ Unit)}
  {v : L.Place} {a : ℝ}

theorem jetCorank_eq_zero_of_sat_eq_top (s : sat Λ = ⊤) : sheafCorank Λ = 0 := by simp [sheafCorank, s]
theorem locLen_full (s : sat Λ = ⊤) (v) : locLen Λ v = ∫ a in Ioi 0, tail Λ v a := by simp [locLen, jetCorank_eq_zero_of_sat_eq_top s]

theorem ae_integrable (s : sat Λ = ⊤) : ∀ᵐ v : L.Place, IntegrableOn (tail Λ v) (Ioi 0) := by simpa [jetCorank_eq_zero_of_sat_eq_top s] using ae_integrableOn_tail Λ

theorem tail_inf_le (f : sat F = ⊤) (g : sat G = ⊤) (v a) : tail (F ⊓ G) v a ≤ tail F v a + tail G v a := by
  simpa [tail_prod, jetCorank_eq_zero_of_sat_eq_top, f, g] using tail_le_of_injective (.pair 1 1) (F := F ⊓ G) (G := F.prod G) (by ext; simp [f, g]) v a

theorem hid_inf_le_add (g : sat G = ⊤) : hid (F ⊓ G) ≤ hid F + hid G := by
  have := integral_congr_ae (locLen_sup_add_inf (F := F) (G := G) (g ▸ le_top))
  simp only [integral_add (integrable_locLen _) (integrable_locLen _), integral_locLen] at this
  linarith [height_sup_add_inf F G, hiddenDegree_nonneg (F ⊔ G)]

theorem finsetInf_le {ι : Type*} (s : Finset ι) {F : ι → L.Sheaf Unit} (h : ∀ i, sat (F i) = ⊤) :
    sat (s.inf F) = ⊤ ∧ hid (s.inf F) ≤ ∑ i ∈ s, hid (F i) ∧ (∀ v a, tail (s.inf F) v a ≤ ∑ i ∈ s, tail (F i) v a) ∧
      ∀ᵐ v, locLen (s.inf F) v ≤ ∑ i ∈ s, locLen (F i) v := by
  induction s using Finset.cons_induction with
  | empty => simp [locLen]
  | cons i s _ k =>
    simp only [Finset.inf_cons, Finset.sum_cons]
    refine ⟨by rw [Hom.map_inf, h, k.1, top_inf_eq], by grw [hid_inf_le_add k.1, k.2.1], fun v a => by grw [tail_inf_le (h i) k.1, k.2.2.1], ?_⟩
    filter_upwards [k.2.2.2, locLen_sup_add_inf (F := F i) (G := s.inf F) (k.1 ▸ le_top)] with v a b
    linarith [locLen_nonneg (F i ⊔ s.inf F) v]

def beyond (Λ : L.Sheaf Unit) (v : L.Place) (a : ℝ) : ℝ := locLen Λ v - (a - lenTo Λ v a)

theorem beyond_eq (s : sat Λ = ⊤) (i : IntegrableOn (tail Λ v) (Ioi 0)) (p : 0 ≤ a) : beyond Λ v a = ∫ b in Ioi a, tail Λ v b := by
  rw [beyond, locLen_full s, lenTo_eq _ _ p, ← Ioc_union_Ioi_eq_Ioi p,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (integrableOn_tail ..) (i.mono_set (Ioi_subset_Ioi p))]
  simp

theorem locLen_sup_le (s : sat Λ = ⊤) (i : IntegrableOn (tail Λ v) (Ioi 0)) (x : Bdl X) (y : Bdl Y) (p : 0 ≤ a) :
    locLen (sheaf X ⊔ Λ) v ≤ locLen (sheaf Y ⊔ Λ) v + dist Y X * a + beyond Λ v a := by
  have j (F : L.Sheaf Unit) : IntegrableOn (tail (F ⊔ Λ) v) (Ioi 0) := i.mono' (antitone_tail ..).measurable.aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.norm_of_nonneg (tail_nonneg ..)).trans_le (tail_anti le_sup_right ..))
  have k (F : L.Sheaf Unit) : beyond (F ⊔ Λ) v a ∈ Icc 0 (beyond Λ v a) := by
    rw [beyond_eq s i p, beyond_eq (by simp [s]) (j F) p]
    exact ⟨integral_nonneg fun _ => tail_nonneg .., integral_mono ((j F).mono_set (Ioi_subset_Ioi p)) (i.mono_set (Ioi_subset_Ioi p))
      fun _ => tail_anti le_sup_right ..⟩
  have l := lenTo_sup_sub_le (sheaf_mono y (inf_le_left (b := X))) Λ v a
  rw [lenTo_sheaf y _ p, lenTo_sheaf (Bdl.inf y x) _ p, ← sub_mul, ← excess_eq_rank_sub_rank_inf₂] at l
  have m := lenTo_mono (sup_le_sup_right (sheaf_mono x (inf_le_right (a := Y))) Λ) v (le_refl a)
  have k₁ := (k (sheaf X)).2; have k₂ := (k (sheaf Y)).1
  rw [beyond] at k₁ k₂
  linarith [mul_le_mul_of_nonneg_right (excess_le_dist₂ Y X) p]

structure Carries (R : L.Sheaf (Unit ⊕ Unit)) (F F' : L.Sheaf Unit) : Prop where
  iff ⦃x y⦄ : R.Rel x y → (x ∈ F ↔ y ∈ F')
  left : ∀ x ∈ F, ∃ y, R.Rel x y
  right : ∀ y ∈ F', ∃ x, R.Rel x y

namespace Carries

theorem inf (h : Carries R F F') (k : ∀ ⦃x y⦄, R.Rel x y → (x ∈ G ↔ y ∈ G')) : Carries R (G ⊓ F) (G' ⊓ F') :=
  ⟨fun _ _ r => (k r).and (h.iff r), fun x m => h.left x m.2, fun x m => h.right x m.2⟩

theorem parts (h : Carries R F F') : (R ⊓ F.comap .fst).map .fst = F ∧ (R ⊓ F.comap .fst).map .snd = F' ∧
    R ⊓ F.comap .fst ⊓ ker .fst = R ⊓ ker .fst ∧ R ⊓ F.comap .fst ⊓ ker .snd = R ⊓ ker .snd := by
  have ⟨i, l, r⟩ := h
  have z := zero_mem F; have z' := zero_mem F'
  refine ⟨SetLike.ext fun x => ?_, SetLike.ext fun x => ?_, rel_ext fun x y => ?_, rel_ext fun x y => ?_⟩ <;>
    simp only [mem_map_fst, mem_map_snd, rel_inf, rel_comap_fst, rel_comap_snd, Lin.Sub.mem_bot] <;> grind

theorem height_sub (h : Carries R F F') (k : Carries R G G') : height F - height G = height F' - height G' := by
  have a := height_exact .fst (R ⊓ F.comap .fst); have b := height_exact .snd (R ⊓ F.comap .fst)
  have c := height_exact .fst (R ⊓ G.comap .fst); have d := height_exact .snd (R ⊓ G.comap .fst)
  simp only [h.parts, k.parts] at a b c d
  linarith

theorem locLen_sub (h : Carries R F F') (k : Carries R G G') (l : F ≤ G) (s : sat F = sat G) :
    ∀ᵐ v, locLen F v - locLen G v = locLen F' v - locLen G' v := by
  have e (f : Mat (Unit ⊕ Unit) Unit) := locLen_exact f (F := R ⊓ F.comap .fst) (G := R ⊓ G.comap .fst) (by gcongr) (by simp [s])
  filter_upwards [e .fst, e .snd] with v a b
  simp only [h.parts, k.parts] at a b
  linarith

variable (h : Carries R Λ Λ) (s : sat Λ = ⊤) (k : ∀ ⦃x y⦄, R.Rel x y → (x ∈ sheaf X ↔ y ∈ sheaf Y))
include h s k

theorem ht_sub (z : hid Λ ≤ 0) (x : Bdl X) (y : Bdl Y) : ht Y - ht X = ∫ v, locLen (sheaf Y ⊔ Λ) v - locLen (sheaf X ⊔ Λ) v := by
  have e (F : L.Sheaf Unit) : hid (F ⊔ Λ) = 0 := ((hiddenLength_anti le_sup_right (s ▸ le_top)).trans z).antisymm (hiddenDegree_nonneg _)
  simp only [integral_sub (integrable_locLen _) (integrable_locLen _), integral_locLen, e]
  linarith [(h.inf k).height_sub h, height_sup_add_inf (sheaf X) Λ, height_sup_add_inf (sheaf Y) Λ, height_sheaf x, height_sheaf y]

theorem locLen_le (h' : Carries R Λ' Λ') (s' : sat Λ' = ⊤) : ∀ᵐ v, locLen (sheaf Y ⊔ Λ) v ≤ locLen (sheaf X ⊔ Λ) v + locLen Λ' v := by
  have e (X : L.Sub Unit) {Λ : L.Sheaf Unit} (s : sat Λ = ⊤) := locLen_sup_add_inf (F := sheaf X) (G := Λ) (s ▸ le_top)
  have m := (h'.inf h.iff).inf k
  filter_upwards [e X s, e Y s, e X s', m.locLen_sub (h.inf k) (inf_le_inf_left _ inf_le_left) (by simp [s']),
    m.locLen_sub (h'.inf k) (inf_le_inf_left _ inf_le_right) (by simp [s])] with v a b c d e
  simp only [locLen_sheaf] at a b c
  linarith [locLen_nonneg (sheaf X ⊔ Λ') v, locLen_nonneg (sheaf Y ⊓ Λ') v]

end Carries
end FiniteCoverTheory.Cost.Locality
