import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.RowCoordinates
set_option autoImplicit false
set_option maxHeartbeats 1600000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}
def kap (hrj : r < j) (hjn : j + r ≤ n) (s : Fin n) (hs : n - r ≤ s.val) : QL.TYk n r (j - 1) :=
  ⟨(⟨j - 1 - r, by omega⟩, ⟨s.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, by dsimp only; omega,
    by dsimp only; omega⟩

theorem kap_X (hrj : r < j) (hjn : j + r ≤ n) (b : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) → Q.y.K) (s : Fin n) (hs : n - r ≤ s.val) :
    (baseFieldCoordProdEquiv Q n r j b).1.1 (⟨j - 1 - r, by omega⟩, ⟨s.val - (n - r), by omega⟩) =
      b (eps hrj hjn (.inr (.inr (.inl (.inl (kap hrj hjn s hs)))))) := by
  rw [eps_inr_inr_inl_inl_of_eq hrj hjn _ rfl, baseFieldCoordProdEquiv_fst_fst]
  have e : s.val - r - (n - 2 * r) = s.val - (n - r) := by omega
  simp [kap, e]

theorem kap_lev (hrj : r < j) (hjn : j + r ≤ n) (s : Fin n) (hs : n - r ≤ s.val) :
    lev n r j (.inr (.inr (.inl (.inl (kap hrj hjn s hs))))) = 1 + (s.val - r - (n - 2 * r)) := by
  have h : r + (j - 1 - r) < j := by omega
  simp [lev, kap, h]

variable (h2r : 2 * r < n) (hrj : r < j) (hjn : j + r ≤ n) (x : Fin r → Q.x.K)

include h2r hrj hjn in
theorem sub_sectionChangeInCoords_congr (b b' : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) → Q.y.K) (i : BaseFieldSectionIndex n r (j - 1))
    (hag : ∀ t, lev n r j t < lev n r j i → b (eps hrj hjn t) = b' (eps hrj hjn t)) :
    b (eps hrj hjn i) - SectionChangeInCoords Q x b i = b' (eps hrj hjn i) - SectionChangeInCoords Q x b' i := by
  have ag : 1 ≤ lev n r j i → AgreeOnLevelZero Q hrj hjn b b' := fun hl t ht => hag t (by omega)
  rcases i with a | p | ((p | p) | (z | z))
  ·
    have h0 := ag (by simp [lev])
    rw [Gm_X Q h2r hrj hjn x b a, Gm_X Q h2r hrj hjn x b' a, qq_decS_congr Q hrj hjn h0 x _ _ (Or.inl (by simp; omega)),
      L1_col_eq_of_agreeOnLevelZero Q hrj hjn h0 _ _ (by simp; omega) (by simp; omega)]
    ring
  ·
    have hpp := p.2
    by_cases hp : r + p.1.2.val < j ∨ j ≤ r + p.1.1.val
    · rw [sectionChangeInCoords_inr_inl_eq_eps Q h2r hrj hjn x b p hp, sectionChangeInCoords_inr_inl_eq_eps Q h2r hrj hjn x b' p hp]; simp
    · push_neg at hp
      have hl : lev n r j (.inr (.inl p)) = 1 := by simp only [lev]; rw [if_pos ⟨hp.2, hp.1⟩]
      have h0 := ag (by omega)
      rw [sectionChangeInCoords_inr_inl_eq_add_sum Q h2r hrj hjn x b p hp.2 hp.1, sectionChangeInCoords_inr_inl_eq_add_sum Q h2r hrj hjn x b' p hp.2 hp.1,
        L1_col_eq_of_agreeOnLevelZero Q hrj hjn h0 _ _ (by simp; omega) (by simp; omega), vv_eq_of_Ag0 Q hrj hjn h0]
      have hs : ∀ s : Fin n, qq Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.1.val, by omega⟩ s *
            im Q (L1 Q (baseFieldCoordProdEquiv Q n r j b).1 s ⟨r + p.1.2.val, by omega⟩) =
          qq Q x (baseFieldCoordProdEquiv Q n r j b') ⟨r + p.1.1.val, by omega⟩ s *
            im Q (L1 Q (baseFieldCoordProdEquiv Q n r j b').1 s ⟨r + p.1.2.val, by omega⟩) := by
        intro s
        by_cases hsj : s.val < j
        · rw [qq_eq_zero_outside_block Q x _ _ s (Or.inr (Or.inl hsj)), qq_eq_zero_outside_block Q x _ _ s (Or.inr (Or.inl hsj))]; simp
        · rw [L1_row_eq_of_agreeOnLevelZero Q hrj hjn h0 s _ (by omega)]
          by_cases hi1 : r + p.1.1.val + 1 < j
          · rw [qq_decS_congr Q hrj hjn h0 x _ _ (Or.inl (by simp; omega))]
          · by_cases hsn : s.val < n - r
            · rw [qq_decS_congr Q hrj hjn h0 x _ _ (Or.inr hsn)]
            · rw [L1_below Q _ s ⟨r + p.1.2.val, by omega⟩ (by simp; omega) (by simp)]; simp [im_zero]
      rw [Finset.sum_congr rfl fun s _ => hs s]
      ring
  ·
    have hpp := p.2
    by_cases hi : p.1.1.val = j - 1 - r
    · have hl : lev n r j (.inr (.inr (.inl (.inl p)))) = 1 + (p.1.2.val - (n - 2 * r)) := by
        simp only [lev]; rw [if_pos (by omega)]
      have h0 := ag (by omega)
      set c : Fin n := ⟨r + p.1.2.val, by omega⟩ with hcdef
      set i0 : Fin n := ⟨r + p.1.1.val, by omega⟩ with hi0
      have hc : n - r ≤ c.val := by simp [c]; omega
      have key : ∀ bb : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) → Q.y.K,
          bb (eps hrj hjn (.inr (.inr (.inl (.inl p))))) - SectionChangeInCoords Q x bb (.inr (.inr (.inl (.inl p)))) =
            im Q (x ⟨c.val - (n - r), by omega⟩) - re Q (vv Q x (baseFieldCoordProdEquiv Q n r j bb) c) -
            ∑ s ∈ Finset.univ.erase c, qq Q x (baseFieldCoordProdEquiv Q n r j bb) i0 s * re Q (L1 Q (baseFieldCoordProdEquiv Q n r j bb).1 s c) := by
        intro bb
        rw [Gm_Kre Q h2r hrj hjn x bb p hi, ← Finset.add_sum_erase _ _ (Finset.mem_univ c), L1_diag, re_one, mul_one,
          qq_eq_coord_sub_im Q h2r hrj hjn x _ i0 c (by simp [i0]; omega) hc, kap_X Q hrj hjn bb c hc]
        have ek : kap hrj hjn c hc = p := by
          apply Subtype.ext
          ext <;> simp [kap, c] <;> omega
        rw [ek]
        ring
      rw [key b, key b', vv_eq_of_Ag0 Q hrj hjn h0]
      congr 1
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsc : s ≠ c := Finset.ne_of_mem_erase hs
      by_cases hsj : s.val < j
      · rw [qq_eq_zero_outside_block Q x _ _ s (Or.inr (Or.inl hsj)), qq_eq_zero_outside_block Q x _ _ s (Or.inr (Or.inl hsj))]; simp
      · rw [L1_row_eq_of_agreeOnLevelZero Q hrj hjn h0 s c (by omega)]
        by_cases hsn : s.val < n - r
        · rw [qq_decS_congr Q hrj hjn h0 x _ _ (Or.inr hsn)]
        · by_cases hsc2 : c.val < s.val
          · rw [L1_below Q _ s c hsc2 (by simp [c])]; simp [re_zero]
          · have hlt : s.val < c.val := lt_of_le_of_ne (by omega) (fun e => hsc (Fin.ext e))
            rw [qq_eq_coord_sub_im Q h2r hrj hjn x _ i0 s (by simp [i0]; omega) (by omega),
              qq_eq_coord_sub_im Q h2r hrj hjn x _ i0 s (by simp [i0]; omega) (by omega),
              kap_X Q hrj hjn b s (by omega), kap_X Q hrj hjn b' s (by omega),
              hag _ (by rw [kap_lev hrj hjn s (by omega), hl]; simp [c] at hlt; omega)]
    · rw [(Gm_Khi Q h2r hrj hjn x b p hi).1, (Gm_Khi Q h2r hrj hjn x b' p hi).1]; simp
  ·
    have hpp := p.2
    by_cases hi : p.1.1.val = j - 1 - r
    · have hl : lev n r j (.inr (.inr (.inl (.inr p)))) = r + 2 := by
        simp only [lev]; rw [if_pos (by omega)]
      have h0 := ag (by omega)
      rw [Gm_Kim Q h2r hrj hjn x b p hi, Gm_Kim Q h2r hrj hjn x b' p hi, vv_eq_of_Ag0 Q hrj hjn h0]
      have hs : ∀ s : Fin n, qq Q x (baseFieldCoordProdEquiv Q n r j b) ⟨r + p.1.1.val, by omega⟩ s *
            im Q (L1 Q (baseFieldCoordProdEquiv Q n r j b).1 s ⟨r + p.1.2.val, by omega⟩) =
          qq Q x (baseFieldCoordProdEquiv Q n r j b') ⟨r + p.1.1.val, by omega⟩ s *
            im Q (L1 Q (baseFieldCoordProdEquiv Q n r j b').1 s ⟨r + p.1.2.val, by omega⟩) := by
        intro s
        by_cases hsj : s.val < j
        · rw [qq_eq_zero_outside_block Q x _ _ s (Or.inr (Or.inl hsj)), qq_eq_zero_outside_block Q x _ _ s (Or.inr (Or.inl hsj))]; simp
        · rw [L1_row_eq_of_agreeOnLevelZero Q hrj hjn h0 s _ (by omega)]
          by_cases hsn : s.val < n - r
          · rw [qq_decS_congr Q hrj hjn h0 x _ _ (Or.inr hsn)]
          · rw [qq_eq_coord_sub_im Q h2r hrj hjn x _ _ s (by simp; omega) (by omega),
              qq_eq_coord_sub_im Q h2r hrj hjn x _ _ s (by simp; omega) (by omega),
              kap_X Q hrj hjn b s (by omega), kap_X Q hrj hjn b' s (by omega),
              hag _ (by rw [kap_lev hrj hjn s (by omega), hl]; have := s.isLt; omega)]
      rw [Finset.sum_congr rfl fun s _ => hs s]
      ring
    · rw [(Gm_Khi Q h2r hrj hjn x b p hi).2, (Gm_Khi Q h2r hrj hjn x b' p hi).2]; simp
  · rw [(Gm_Z Q h2r hrj hjn x b z).1, (Gm_Z Q h2r hrj hjn x b' z).1]; simp
  · rw [(Gm_Z Q h2r hrj hjn x b z).2, (Gm_Z Q h2r hrj hjn x b' z).2]; simp

end ArtinGaloisProofs.QuadraticExtensionCoordinates
