import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def Up {R : Type} [Zero R] (M : Matrix (Fin r) (Fin r) R) : Prop := ∀ i j, j < i → M i j = 0

theorem mul_up {R : Type} [CommRing R] {P Q : Matrix (Fin r) (Fin r) R} (hP : Up P) (hQ : Up Q) :
    Up (P * Q) := by
  intro i j hji
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge l i with h | h
  · rw [hP i l h, zero_mul]
  · rw [hQ l j (lt_of_lt_of_le hji h), mul_zero]

theorem mul_diag {R : Type} [CommRing R] {P Q : Matrix (Fin r) (Fin r) R} (hP : Up P) (hQ : Up Q) (i : Fin r) :
    (P * Q) i i = P i i * Q i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hP i l h, zero_mul]
    · rw [hQ l i h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem up_inv {R : Type} [CommRing R] (u : GL (Fin r) R) (hu : Up u.val) (hd : ∀ i, u.val i i = 1) :
    Up (u⁻¹).val ∧ ∀ i, (u⁻¹).val i i = 1 := by
  have h1 : Up (u⁻¹).val := by
    let _ := u.invertible
    intro i j hij
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular (b := id) (fun a b h => hu a b h) hij
  refine ⟨h1, fun i => ?_⟩
  have e : ((u⁻¹ * u : GL (Fin r) R) : Matrix (Fin r) (Fin r) R) i i = ((1 : GL (Fin r) R) : Matrix (Fin r) (Fin r) R) i i := by
    rw [inv_mul_cancel]
  rw [Units.val_mul, mul_diag h1 hu, hd, mul_one, Units.val_one, Matrix.one_apply_eq] at e
  exact e

theorem upper_and_diag_eq_one_of_adelicUnipotent (u : AdelicUpperUnipotent k r) : Up u.1.val ∧ ∀ i, u.1.val i i = 1 := by
  have h := u.2
  unfold AdelicUpperUnipotent at h
  refine Subgroup.closure_induction (p := fun x _ => Up x.val ∧ ∀ i, x.val i i = 1) ?_ ?_ ?_ ?_ h
  · intro x hx
    exact ⟨fun i j hij => hx.1 hij, hx.2⟩
  · exact ⟨fun i j hij => Matrix.one_apply_ne (ne_of_gt hij), fun i => Matrix.one_apply_eq i⟩
  · intro x y _ _ hx hy
    rw [Units.val_mul]
    exact ⟨mul_up hx.1 hy.1, fun i => by rw [mul_diag hx.1 hy.1, hx.2, hy.2, one_mul]⟩
  · intro x _ hx
    exact up_inv x hx.1 hx.2

theorem exists_C : ∃ C : Set (RamanujanSelberg.Ad k), IsCompact C ∧ ∀ x, ∃ c : k, algebraMap k (RamanujanSelberg.Ad k) c + x ∈ C := by
  obtain ⟨C, hC, hs⟩ := GT.San.D0_compact (K := k)
  exact ⟨C, hC, fun x => by obtain ⟨c, hc⟩ := GT.San.exists_rep x; exact ⟨c, hs hc⟩⟩

end ArtinGaloisProofs.WhittakerSobolevBound

namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def cc (C : Set (RamanujanSelberg.Ad k)) (hC : ∀ x, ∃ c : k, algebraMap k (RamanujanSelberg.Ad k) c + x ∈ C)
    (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) (i j : Fin r) : k :=
  if h : i < j then Classical.choose (hC (u i j + ∑ l ∈ (Finset.univ.filter fun l : Fin r => i < l ∧ l < j).attach,
    algebraMap k (RamanujanSelberg.Ad k) (cc C hC u i l.1) * u l.1 j)) else if i = j then 1 else 0
termination_by j.val
decreasing_by all_goals exact Fin.lt_def.1 (Finset.mem_filter.1 l.2).2.2

theorem cc_spec (C : Set (RamanujanSelberg.Ad k)) (hC : ∀ x, ∃ c : k, algebraMap k (RamanujanSelberg.Ad k) c + x ∈ C)
    (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) (i j : Fin r) (h : i < j) :
    algebraMap k (RamanujanSelberg.Ad k) (cc C hC u i j) + (u i j + ∑ l ∈ Finset.univ.filter (fun l : Fin r => i < l ∧ l < j),
      algebraMap k (RamanujanSelberg.Ad k) (cc C hC u i l) * u l j) ∈ C := by
  rw [cc, dif_pos h]
  have e : (∑ l ∈ Finset.univ.filter (fun l : Fin r => i < l ∧ l < j),
      algebraMap k (RamanujanSelberg.Ad k) (cc C hC u i l) * u l j) = ∑ l ∈ (Finset.univ.filter fun l : Fin r => i < l ∧ l < j).attach,
      algebraMap k (RamanujanSelberg.Ad k) (cc C hC u i l.1) * u l.1 j := (Finset.sum_attach _ _).symm
  rw [e]
  exact Classical.choose_spec (hC _)

theorem cc_up (C : Set (RamanujanSelberg.Ad k)) (hC : ∀ x, ∃ c : k, algebraMap k (RamanujanSelberg.Ad k) c + x ∈ C)
    (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) : Up (Matrix.of fun i j => cc C hC u i j) := by
  intro i j h
  simp only [Matrix.of_apply]
  rw [cc, dif_neg (not_lt.2 h.le), if_neg (ne_of_gt h)]

theorem cc_diag (C : Set (RamanujanSelberg.Ad k)) (hC : ∀ x, ∃ c : k, algebraMap k (RamanujanSelberg.Ad k) c + x ∈ C)
    (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) (i : Fin r) : cc C hC u i i = 1 := by
  rw [cc, dif_neg (lt_irrefl i), if_pos rfl]

theorem cc_mul (C : Set (RamanujanSelberg.Ad k)) (hC : ∀ x, ∃ c : k, algebraMap k (RamanujanSelberg.Ad k) c + x ∈ C)
    (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) (hu : Up u) (hd : ∀ i, u i i = 1) (i j : Fin r) (h : i < j) :
    ((Matrix.of fun i j => cc C hC u i j).map (algebraMap k (RamanujanSelberg.Ad k)) * u) i j ∈ C := by
  have key : ((Matrix.of fun i j => cc C hC u i j).map (algebraMap k (RamanujanSelberg.Ad k)) * u) i j =
      algebraMap k (RamanujanSelberg.Ad k) (cc C hC u i j) + (u i j + ∑ l ∈ Finset.univ.filter (fun l : Fin r => i < l ∧ l < j),
        algebraMap k (RamanujanSelberg.Ad k) (cc C hC u i l) * u l j) := by
    rw [Matrix.mul_apply, Finset.sum_filter]
    have t : ∀ l : Fin r, (Matrix.of fun i j => cc C hC u i j).map (algebraMap k (RamanujanSelberg.Ad k)) i l * u l j =
        (if l = j then algebraMap k (RamanujanSelberg.Ad k) (cc C hC u i j) else 0) + ((if l = i then u i j else 0) +
          (if i < l ∧ l < j then algebraMap k (RamanujanSelberg.Ad k) (cc C hC u i l) * u l j else 0)) := by
      intro l
      simp only [Matrix.map_apply, Matrix.of_apply]
      by_cases hlj : l = j
      · subst hlj
        rw [if_pos rfl, if_neg (ne_of_gt h), if_neg (fun h' => lt_irrefl _ h'.2), hd, mul_one, add_zero, add_zero]
      · by_cases hli : l = i
        · subst hli
          rw [if_neg hlj, if_pos rfl, if_neg (fun h' => lt_irrefl _ h'.1), cc_diag, map_one, one_mul, zero_add,
            add_zero]
        · rw [if_neg hlj, if_neg hli, zero_add, zero_add]
          by_cases hb : i < l ∧ l < j
          · rw [if_pos hb]
          · rw [if_neg hb]
            rcases lt_or_gt_of_ne hli with h1 | h1
            · rw [show cc C hC u i l = 0 from by
                rw [cc, dif_neg (not_lt.2 h1.le), if_neg (ne_of_gt h1)], map_zero, zero_mul]
            · have h2 : j < l := lt_of_le_of_ne (not_lt.1 fun h3 => hb ⟨h1, h3⟩) (Ne.symm hlj)
              rw [hu l j h2, mul_zero]
    rw [Finset.sum_congr rfl fun l _ => t l, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _)]
  rw [key]
  exact cc_spec C hC u i j h

end ArtinGaloisProofs.WhittakerSobolevBound

namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem det_up {R : Type} [CommRing R] (M : Matrix (Fin r) (Fin r) R) (hu : Up M) (hd : ∀ i, M i i = 1) :
    M.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j h => hu i j h)]
  simp [hd]

def UnitriangularBox (C : Set (RamanujanSelberg.Ad k)) : Set (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) :=
  Set.univ.pi fun i => Set.univ.pi fun j => if j < i then {0} else if i = j then {1} else C

theorem SA_cpt {C : Set (RamanujanSelberg.Ad k)} (hC : IsCompact C) : IsCompact (UnitriangularBox (r := r) C) :=
  isCompact_univ_pi fun i => isCompact_univ_pi fun j => by
    split_ifs
    · exact isCompact_singleton
    · exact isCompact_singleton
    · exact hC

theorem mem_SA {C : Set (RamanujanSelberg.Ad k)} {M : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)} :
    M ∈ UnitriangularBox C ↔ ∀ i j, M i j ∈ (if j < i then ({0} : Set (RamanujanSelberg.Ad k)) else if i = j then {1} else C) :=
  ⟨fun h i j => h i trivial j trivial, fun h i _ j _ => h i j⟩

theorem SA_up {C : Set (RamanujanSelberg.Ad k)} (M : UnitriangularBox (r := r) C) : Up M.1 ∧ ∀ i, M.1 i i = 1 := by
  have h := mem_SA.1 M.2
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have := h i j; rw [if_pos hij] at this; exact this
  · have := h i i; rw [if_neg (lt_irrefl i), if_pos rfl] at this; exact this

def toU (C : Set (RamanujanSelberg.Ad k)) (M : UnitriangularBox (r := r) C) : RamanujanSelberg.G k r :=
  ⟨M.1, Matrix.adjugate M.1, by rw [Matrix.mul_adjugate, det_up _ (SA_up M).1 (SA_up M).2, one_smul],
    by rw [Matrix.adjugate_mul, det_up _ (SA_up M).1 (SA_up M).2, one_smul]⟩

theorem continuous_toUnipotent (C : Set (RamanujanSelberg.Ad k)) : Continuous (toU (r := r) C) :=
  Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_subtype_val.matrix_adjugate⟩

theorem pu : ArtinGalois.AutomorphicHeckeAnalysis.WhittakerCompactSetBound := by
  intro k _ _ _ r Z _
  obtain ⟨C, hC, hrep⟩ := exists_C (k := k)
  have : CompactSpace (UnitriangularBox (r := r) C) := isCompact_iff_compactSpace.1 (SA_cpt hC)
  refine ⟨Set.range (toU (r := r) C), isCompact_range (continuous_toUnipotent C), fun w _ hw M hM => ?_⟩
  have hb : ∀ u : AdelicUpperUnipotent k r, ‖w u.1‖ ≤ M := by
    intro u
    obtain ⟨hu, hd⟩ := upper_and_diag_eq_one_of_adelicUnipotent u
    set G0 : Matrix (Fin r) (Fin r) k := Matrix.of fun i j => cc C hrep u.1.val i j with hG0
    have hGu : Up G0 := cc_up C hrep u.1.val
    have hGd : ∀ i, G0 i i = 1 := fun i => cc_diag C hrep u.1.val i
    have hdet := det_up G0 hGu hGd
    let γ0 : GL (Fin r) k := ⟨G0, Matrix.adjugate G0, by rw [Matrix.mul_adjugate, hdet, one_smul],
      by rw [Matrix.adjugate_mul, hdet, one_smul]⟩
    let γ : RationalGeneralLinear k r := ⟨Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ0, ⟨γ0, rfl⟩⟩
    have hmapu : Up (G0.map (algebraMap k (RamanujanSelberg.Ad k))) := fun i j h => by
      rw [Matrix.map_apply, hGu i j h, map_zero]
    have hmem : (γ.1 * u.1).val ∈ UnitriangularBox (r := r) C := by
      change G0.map (algebraMap k (RamanujanSelberg.Ad k)) * u.1.val ∈ UnitriangularBox (r := r) C
      refine mem_SA.2 fun i j => ?_
      split_ifs with h1 h2
      · exact mul_up hmapu hu i j h1
      · subst h2
        rw [mul_diag hmapu hu, Matrix.map_apply, hGd, hd, map_one, one_mul]; rfl
      · exact cc_mul C hrep u.1.val hu hd i j (lt_of_le_of_ne (not_lt.1 h1) h2)
    rw [← hw γ u.1]
    exact hM _ ⟨⟨_, hmem⟩, Units.ext rfl⟩
  unfold Fix.WhittakerCoefficientAt
  have hfin : Z.μU Z.DU < ⊤ := by rw [Z.one]; exact ENNReal.one_lt_top
  calc ‖∫ u in Z.DU, w (u.1 * 1) * (Z.χ u.1)⁻¹ ∂Z.μU‖ ≤ M * Z.μU.real Z.DU :=
        norm_setIntegral_le_of_norm_le_const hfin fun u _ => by
          rw [norm_mul, norm_inv, mul_one]
          have : ‖Z.χ u.1‖ = 1 := Circle.norm_coe _
          rw [this, inv_one, mul_one]
          exact hb u
    _ = M := by rw [Measure.real, Z.one, ENNReal.toReal_one, mul_one]

end ArtinGaloisProofs.WhittakerSobolevBound
