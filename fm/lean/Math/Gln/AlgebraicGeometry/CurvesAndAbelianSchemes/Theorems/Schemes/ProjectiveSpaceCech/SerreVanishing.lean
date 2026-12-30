import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.CechTwist
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.CechGradedModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.DifferentialSquareZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.CohomologyOfCochainIsomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.TwistCohomologyComparison
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.CohomologyOfProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.PresentationKernelFinite
section
namespace FermatProofs.S_ProjSpaceCech_Twist_subsingleton_cohomology_succ_of_le

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

universe u

noncomputable section

open Finset Function

namespace ProjSpaceCech
p2m_export "ProjSpaceCech" "Twist.MonExp Twist.negSupp Twist.Mon Twist.Mon.incl Twist.Mon.incl_injective Idx Idx.img Idx.card_img Idx.face Idx.img_face_subset Twist.faceRes Twist.cochain Twist.d Twist.d_apply Twist.H"
p2m_open "ProjSpaceCech"

section Homotopy

variable {n : ℕ}

namespace Twist p2m_export "ProjSpaceCech.Twist" "MonExp negSupp Mon Mon.incl Mon.incl_injective faceRes cochain d d_apply H" end Twist
p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.idx_canonical {i : ℕ} (s : Idx n i) :
    s.1 = (Idx.img n s).orderEmbOfFin (Idx.card_img n s) :=
  Finset.orderEmbOfFin_unique _ (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)) s.2

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.idx_eq_of_img {i : ℕ} {s t : Idx n i}
    (h : Idx.img n s = Idx.img n t) : s = t := by
  apply Subtype.ext
  rw [Twist.idx_canonical s]
  exact (Finset.orderEmbOfFin_unique (Idx.card_img n s)
    (fun k => h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) t.2).symm

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.img_face {i : ℕ} (s : Idx n (i + 1))
    (j : Fin (i + 2)) :
    Idx.img n (Idx.face n s j)
      = (Idx.img n s).erase (s.1 j) := by
  ext x
  simp only [Idx.img, Idx.face, mem_image, mem_univ, true_and,
    mem_erase, Function.comp_apply]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨s.2.injective.ne (Fin.succAbove_ne j k), Fin.succAbove j k, rfl⟩
  · rintro ⟨hne, k, rfl⟩
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq (fun h => hne (congrArg s.1 h))
    exact ⟨k', rfl⟩

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.altOfFinset {i : ℕ} (T : Finset (Fin (n + 1))) (hT : T.card = i + 1) :
    Idx n i :=
  ⟨T.orderEmbOfFin hT, (T.orderEmbOfFin hT).strictMono⟩

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.img_altOfFinset {i : ℕ} (T : Finset (Fin (n + 1)))
    (hT : T.card = i + 1) :
    Idx.img n (Twist.altOfFinset T hT) = T := by
  simp only [Idx.img, Twist.altOfFinset]
  exact Finset.image_orderEmbOfFin_univ T hT

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.altPos {i : ℕ} (s : Idx n i) (j : Fin (n + 1))
    (hj : j ∈ Idx.img n s) : Fin (i + 1) :=
  ((Idx.img n s).orderIsoOfFin (Idx.card_img n s)).symm ⟨j, hj⟩

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.idx_val_altPos {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∈ Idx.img n s) :
    s.1 (Twist.altPos s j hj) = j := by
  rw [Twist.idx_canonical s, ← Finset.coe_orderIsoOfFin_apply,
    Twist.altPos, OrderIso.apply_symm_apply]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.altPos_val {i : ℕ} (s : Idx n i) (p : Fin (i + 1)) :
    Twist.altPos s (s.1 p) (Finset.mem_image_of_mem _ (Finset.mem_univ p)) = p :=
  s.2.injective (Twist.idx_val_altPos s (s.1 p) _)

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.altInsert {i : ℕ} (s : Idx n i) (j : Fin (n + 1))
    (hj : j ∉ Idx.img n s) : Idx n (i + 1) :=
  Twist.altOfFinset (insert j (Idx.img n s))
    (by rw [Finset.card_insert_of_notMem hj, Idx.card_img])

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.img_altInsert {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∉ Idx.img n s) :
    Idx.img n (Twist.altInsert s j hj)
      = insert j (Idx.img n s) :=
  Twist.img_altOfFinset _ _

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.insPos {i : ℕ} (s : Idx n i) (j : Fin (n + 1))
    (hj : j ∉ Idx.img n s) : Fin (i + 2) :=
  Twist.altPos (Twist.altInsert s j hj) j
    (by rw [Twist.img_altInsert]; exact Finset.mem_insert_self j _)

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.altInsert_val_insertPos {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∉ Idx.img n s) :
    (Twist.altInsert s j hj).1 (Twist.insPos s j hj) = j :=
  Twist.idx_val_altPos _ j _

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.face_altInsert_insertPos {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∉ Idx.img n s) :
    Idx.face n (Twist.altInsert s j hj)
      (Twist.insPos s j hj) = s := by
  apply Twist.idx_eq_of_img
  rw [Twist.img_face, Twist.altInsert_val_insertPos,
    Twist.img_altInsert, Finset.erase_insert hj]

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.img_face_altInsert_ne {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∉ Idx.img n s)
    (k : Fin (i + 2)) (hk : k ≠ Twist.insPos s j hj) :
    ∃ (m : Fin (n + 1)), m ∈ Idx.img n s ∧ m ≠ j ∧
      Idx.img n (Idx.face n (Twist.altInsert s j hj) k)
        = insert j ((Idx.img n s).erase m) := by
  set m := (Twist.altInsert s j hj).1 k with hm_def
  have hmne : m ≠ j := by
    intro heq
    apply hk
    have : (Twist.altInsert s j hj).1 k
        = (Twist.altInsert s j hj).1 (Twist.insPos s j hj) := by
      rw [Twist.altInsert_val_insertPos]; exact heq
    exact (Twist.altInsert s j hj).2.injective this
  have hmem : m ∈ Idx.img n s := by
    have : m ∈ Idx.img n (Twist.altInsert s j hj) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ k)
    rw [Twist.img_altInsert] at this
    exact (Finset.mem_insert.mp this).resolve_left hmne
  refine ⟨m, hmem, hmne, ?_⟩
  rw [Twist.img_face, Twist.img_altInsert,
    Finset.erase_insert_of_ne hmne.symm]

variable (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.coeff {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n) : R :=
  if h : (∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n s)
    then f s ⟨a, h⟩ else 0

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_eq {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.Mon n d (Idx.img n s)) :
    Twist.coeff R d f s a.1 = f s a := by
  rcases a with ⟨a, ha⟩
  rw [Twist.coeff, dif_pos ha]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_of_not {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n)
    (h : ¬ Twist.negSupp n a ⊆ Idx.img n s) :
    Twist.coeff R d f s a = 0 := by
  rw [Twist.coeff, dif_neg (fun h' => h h'.2)]

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_add {i : ℕ} (f g : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n) :
    Twist.coeff R d (f + g) s a
      = Twist.coeff R d f s a + Twist.coeff R d g s a := by
  unfold Twist.coeff; split_ifs <;> simp [Pi.add_apply, Finsupp.add_apply]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_smul {i : ℕ} (r : R) (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n) :
    Twist.coeff R d (r • f) s a = r • Twist.coeff R d f s a := by
  unfold Twist.coeff; split_ifs <;> simp [Pi.smul_apply, Finsupp.smul_apply]

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.ext_coeff {i : ℕ} {f g : Twist.cochain R n d i}
    (h : ∀ s a, Twist.coeff R d f s a = Twist.coeff R d g s a) :
    f = g := by
  funext s; ext a
  have := h s a.1
  rwa [Twist.coeff_eq, Twist.coeff_eq] at this

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_d {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n (i + 1)) (a : Twist.MonExp n) :
    Twist.coeff R d (Twist.d R n d i f) s a
      = ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          Twist.coeff R d f (Idx.face n s j) a := by
  by_cases hok : (∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n s)
  · rw [Twist.coeff, dif_pos hok, Twist.d_apply, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.smul_apply, Twist.faceRes, Finsupp.lmapDomain_apply]
    by_cases hface : Twist.negSupp n a ⊆ Idx.img n (Idx.face n s j)
    · rw [Twist.coeff, dif_pos ⟨hok.1, hface⟩]
      congr 1
      have key : (⟨a, hok⟩ : Twist.Mon n d (Idx.img n s))
          = Twist.Mon.incl n d (Idx.img_face_subset n s j)
              ⟨a, hok.1, hface⟩ := rfl
      rw [key, Finsupp.mapDomain_apply_of_injective (Twist.Mon.incl_injective n d _)]
    · rw [Twist.coeff_of_not _ _ _ _ _ hface, smul_zero,
        Finsupp.mapDomain_notin_range, smul_zero]
      rintro ⟨⟨b, hb1, hb2⟩, hb⟩
      apply hface
      have : a = b := congrArg Subtype.val hb.symm
      exact this ▸ hb2
  · rw [Twist.coeff, dif_neg hok]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [Twist.coeff, dif_neg, smul_zero]
    exact fun h' => hok ⟨h'.1, h'.2.trans (Idx.img_face_subset n s j)⟩

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_piSingle {i : ℕ} (s₀ : Idx n i)
    (b₀ : Twist.Mon n d (Idx.img n s₀)) (r : R)
    (s : Idx n i) (a : Twist.MonExp n) :
    Twist.coeff R d (Pi.single s₀ (Finsupp.single b₀ r)) s a
      = if s = s₀ ∧ a = b₀.1 then r else 0 := by
  by_cases hsa : s = s₀ ∧ a = b₀.1
  · obtain ⟨rfl, rfl⟩ := hsa
    rw [if_pos ⟨rfl, rfl⟩, Twist.coeff_eq, Pi.single_eq_same, Finsupp.single_eq_same]
  · rw [if_neg hsa, Twist.coeff]
    split_ifs with hok
    · by_cases hs : s = s₀
      · subst hs
        rw [Pi.single_eq_same, Finsupp.single_apply, if_neg]
        intro heq
        exact hsa ⟨rfl, (Subtype.ext_iff.mp heq : b₀.1 = a).symm⟩
      · rw [Pi.single_eq_of_ne hs, Finsupp.zero_apply]
    · rfl

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.posMin (a : Twist.MonExp n)
    (ha : Twist.negSupp n a ≠ univ) : Fin (n + 1) :=
  (univ \ Twist.negSupp n a).min'
    (by rwa [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset,
      Finset.univ_subset_iff])

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.posMin_notMem_negSupp (a : Twist.MonExp n)
    (ha : Twist.negSupp n a ≠ univ) :
    Twist.posMin a ha ∉ Twist.negSupp n a := by
  have := Finset.min'_mem _
    (show (univ \ Twist.negSupp n a).Nonempty from
      by rwa [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset,
        Finset.univ_subset_iff])
  exact (Finset.mem_sdiff.mp this).2

end Homotopy

section Rank

variable {n : ℕ}

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.altPos_eq_card {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∈ Idx.img n s) :
    (Twist.altPos s j hj : ℕ) = #((Idx.img n s).filter (· < j)) := by
  set p := Twist.altPos s j hj
  have hval : s.1 p = j := Twist.idx_val_altPos s j hj
  have key : (Idx.img n s).filter (· < j) = (Finset.Iio p).image s.1 := by
    ext x
    simp only [Idx.img, mem_filter, mem_image, mem_univ, true_and, mem_Iio]
    constructor
    · rintro ⟨⟨k, rfl⟩, hlt⟩; exact ⟨k, s.2.lt_iff_lt.mp (hval ▸ hlt), rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, hval ▸ s.2 hk⟩
  rw [key, Finset.card_image_of_injective _ s.2.injective, Fin.card_Iio]

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.eq_card {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∉ Idx.img n s) :
    (Twist.insPos s j hj : ℕ) = #((Idx.img n s).filter (· < j)) := by
  rw [Twist.insPos, Twist.altPos_eq_card, Twist.img_altInsert,
    Finset.filter_insert, if_neg (lt_irrefl j)]

end Rank

section Hj

variable {n : ℕ} (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.img_subset_altInsert {i : ℕ} (s : Idx n i)
    (j₁ : Fin (n + 1)) (hj : j₁ ∉ Idx.img n s) :
    Idx.img n s ⊆ Idx.img n (Twist.altInsert s j₁ hj) := by
  rw [Twist.img_altInsert]; exact Finset.subset_insert _ _

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.hj (j₁ : Fin (n + 1)) (i : ℕ) :
    Twist.cochain R n d (i + 1) →ₗ[R] Twist.cochain R n d i :=
  LinearMap.pi fun s =>
    if hj : j₁ ∉ Idx.img n s then
      ((-1 : ℤ) ^ (Twist.insPos s j₁ hj : ℕ)) •
        ((Finsupp.lcomapDomain
            (Twist.Mon.incl n d (Twist.img_subset_altInsert s j₁ hj))
            (Twist.Mon.incl_injective n d _)).comp
          (LinearMap.proj (Twist.altInsert s j₁ hj)))
    else 0

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.homotopy_apply_of_mem (j₁ : Fin (n + 1)) {i : ℕ}
    (f : Twist.cochain R n d (i + 1)) (s : Idx n i)
    (hmem : j₁ ∈ Idx.img n s) :
    Twist.hj R d j₁ i f s = 0 := by
  simp only [Twist.hj, LinearMap.pi_apply, dif_neg (not_not.mpr hmem),
    LinearMap.zero_apply]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_homotopy_of_mem (j₁ : Fin (n + 1)) {i : ℕ}
    (f : Twist.cochain R n d (i + 1)) (s : Idx n i)
    (a : Twist.MonExp n) (hmem : j₁ ∈ Idx.img n s) :
    Twist.coeff R d (Twist.hj R d j₁ i f) s a = 0 := by
  rw [Twist.coeff]; split_ifs with h
  · rw [Twist.homotopy_apply_of_mem R d j₁ f s hmem, Finsupp.zero_apply]
  · rfl

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_homotopy (j₁ : Fin (n + 1)) {i : ℕ}
    (f : Twist.cochain R n d (i + 1)) (s : Idx n i)
    (a : Twist.MonExp n) (hjs : j₁ ∉ Idx.img n s)
    (ha : Twist.negSupp n a ⊆ Idx.img n s) :
    Twist.coeff R d (Twist.hj R d j₁ i f) s a
      = ((-1 : ℤ) ^ (Twist.insPos s j₁ hjs : ℕ)) •
          Twist.coeff R d f (Twist.altInsert s j₁ hjs) a := by
  by_cases hsum : ∑ j, a j = d
  · have hok : ∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n s := ⟨hsum, ha⟩
    have hok' : ∑ j, a j = d ∧ Twist.negSupp n a
        ⊆ Idx.img n (Twist.altInsert s j₁ hjs) :=
      ⟨hsum, ha.trans (Twist.img_subset_altInsert s j₁ hjs)⟩
    rw [Twist.coeff, dif_pos hok, Twist.hj, LinearMap.pi_apply, dif_pos hjs,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, Finsupp.smul_apply,
      Twist.coeff, dif_pos hok']
    rfl
  · rw [Twist.coeff, dif_neg (fun h => hsum h.1), Twist.coeff,
      dif_neg (fun h => hsum h.1), smul_zero]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_zero {i : ℕ} (s : Idx n i)
    (a : Twist.MonExp n) :
    Twist.coeff R d (0 : Twist.cochain R n d i) s a = 0 := by
  rw [Twist.coeff]; split_ifs <;> simp [Finsupp.zero_apply]

end Hj

section DhHd

variable {n : ℕ} (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_d_homotopy_add_homotopy_d (j₁ : Fin (n + 1)) (i : ℕ)
    (s : Idx n (i + 1)) (a : Twist.MonExp n)
    (hsub : Twist.negSupp n a ⊆ Idx.img n s)
    (haj : j₁ ∉ Twist.negSupp n a)
    (f : Twist.cochain R n d (i + 1)) :
    Twist.coeff R d
        (Twist.d R n d i (Twist.hj R d j₁ i f)) s a
      + Twist.coeff R d
          (Twist.hj R d j₁ (i + 1) (Twist.d R n d (i + 1) f)) s a
      = Twist.coeff R d f s a := by
  rw [Twist.coeff_d]
  by_cases hmem : j₁ ∈ Idx.img n s
  ·
    set p := Twist.altPos s j₁ hmem with hp_def
    rw [Twist.coeff_homotopy_of_mem R d j₁ _ s a hmem, add_zero,
      Finset.sum_eq_single p (fun j _ hjp => ?_) (fun h => absurd (Finset.mem_univ p) h)]
    · have hjp : s.1 p = j₁ := Twist.idx_val_altPos s j₁ hmem
      have hfjp : j₁ ∉ Idx.img n (Idx.face n s p) := by
        rw [Twist.img_face, hjp]; exact Finset.notMem_erase _ _
      have hsub' : Twist.negSupp n a
          ⊆ Idx.img n (Idx.face n s p) := by
        rw [Twist.img_face, hjp]; exact Finset.subset_erase.mpr ⟨hsub, haj⟩
      rw [Twist.coeff_homotopy R d j₁ f _ a hfjp hsub', smul_smul, ← pow_add]
      have hins : Twist.altInsert (Idx.face n s p) j₁ hfjp = s := by
        apply Twist.idx_eq_of_img
        rw [Twist.img_altInsert, Twist.img_face, hjp,
          Finset.insert_erase hmem]
      have hsign : (Twist.insPos (Idx.face n s p) j₁ hfjp : ℕ) = p := by
        rw [Twist.eq_card, Twist.img_face, hjp,
          Finset.filter_erase, Finset.erase_eq_of_notMem
            (by simp only [mem_filter, lt_irrefl, and_false, not_false_iff]),
          ← Twist.altPos_eq_card s j₁ hmem]
      rw [hsign, ← two_mul, (even_two_mul (p : ℕ)).neg_one_pow, one_smul]
      exact congrArg (fun t => Twist.coeff R d f t a) hins
    ·
      have hne : s.1 j ≠ j₁ := fun heq => hjp
        (s.2.injective (heq.trans (Twist.idx_val_altPos s j₁ hmem).symm))
      rw [Twist.coeff_homotopy_of_mem R d j₁ f _ a
        (by rw [Twist.img_face]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, hmem⟩),
        smul_zero]
  ·
    set q := Twist.insPos s j₁ hmem with hq_def
    rw [Twist.coeff_homotopy R d j₁ _ s a hmem hsub, Twist.coeff_d,
      Finset.smul_sum,
      show (Finset.univ : Finset (Fin (i + 3))) = insert q (Finset.univ.erase q) from
        (Finset.insert_erase (Finset.mem_univ q)).symm,
      Finset.sum_insert (Finset.notMem_erase q _),
      Twist.face_altInsert_insertPos s j₁ hmem,
      smul_smul, ← pow_add, ← two_mul,
      (even_two_mul (q : ℕ)).neg_one_pow, one_smul, add_left_comm, add_eq_left,
      add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]

    have hmem_j : ∀ j : Fin (i + 2),
        s.1 j ∈ Idx.img n (Twist.altInsert s j₁ hmem) := fun j => by
      rw [Twist.img_altInsert]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hmem_k : ∀ k ∈ Finset.univ.erase q,
        (Twist.altInsert s j₁ hmem).1 k ∈ Idx.img n s := fun k hk => by
      have hkq : k ≠ q := (Finset.mem_erase.mp hk).1
      have hne_j₁ : (Twist.altInsert s j₁ hmem).1 k ≠ j₁ := fun heq => hkq
        ((Twist.altInsert s j₁ hmem).2.injective
          (heq.trans (Twist.altInsert_val_insertPos s j₁ hmem).symm))
      have : (Twist.altInsert s j₁ hmem).1 k
          ∈ Idx.img n (Twist.altInsert s j₁ hmem) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ k)
      rw [Twist.img_altInsert] at this
      exact (Finset.mem_insert.mp this).resolve_left hne_j₁
    refine Finset.sum_bij'
      (fun j _ => Twist.altPos (Twist.altInsert s j₁ hmem) (s.1 j) (hmem_j j))
      (fun k hk => Twist.altPos s ((Twist.altInsert s j₁ hmem).1 k)
        (hmem_k k hk))
      (fun j _ => Finset.mem_erase.mpr ⟨fun heq => hmem (by
        have heq' : Twist.altPos (Twist.altInsert s j₁ hmem) (s.1 j)
          (hmem_j j) = q := heq
        have hval := Twist.idx_val_altPos (Twist.altInsert s j₁ hmem)
          (s.1 j) (hmem_j j)
        rw [heq', hq_def, Twist.altInsert_val_insertPos] at hval
        exact hval ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)),
        Finset.mem_univ _⟩)
      (fun k hk => Finset.mem_univ _)
      (fun j _ => s.2.injective
        ((Twist.idx_val_altPos s _ _).trans
          (Twist.idx_val_altPos (Twist.altInsert s j₁ hmem) _ _)))
      (fun k hk => (Twist.altInsert s j₁ hmem).2.injective
        ((Twist.idx_val_altPos (Twist.altInsert s j₁ hmem) _ _).trans
          (Twist.idx_val_altPos s _ _)))
      (fun j _ => ?_)

    set m := s.1 j with hm_def
    have hms : m ∈ Idx.img n s := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hmj₁ : m ≠ j₁ := fun h => hmem (h ▸ hms)
    have hjface : j₁ ∉ Idx.img n (Idx.face n s j) := fun h =>
      hmem ((Idx.img_face_subset n s j) h)
    set k := Twist.altPos (Twist.altInsert s j₁ hmem) m (hmem_j j)
    have hk_val : (Twist.altInsert s j₁ hmem).1 k = m :=
      Twist.idx_val_altPos _ m _
    have heq_tgt : Twist.altInsert (Idx.face n s j) j₁ hjface
        = Idx.face n (Twist.altInsert s j₁ hmem) k := by
      apply Twist.idx_eq_of_img
      rw [Twist.img_altInsert, Twist.img_face,
        Twist.img_face, Twist.img_altInsert, hk_val, ← hm_def,
        Finset.erase_insert_of_ne hmj₁.symm]
    by_cases hmneg : m ∈ Twist.negSupp n a
    ·
      have hnot : ¬ Twist.negSupp n a
          ⊆ Idx.img n (Idx.face n s j) := fun h => by
        rw [Twist.img_face, ← hm_def] at h
        exact (Finset.notMem_erase m _) (h hmneg)
      have hnot' : ¬ Twist.negSupp n a
          ⊆ Idx.img n (Idx.face n (Twist.altInsert s j₁ hmem)
            k) := fun h => by
        rw [← heq_tgt, Twist.img_altInsert] at h
        exact hnot (fun x hx => (Finset.mem_insert.mp (h hx)).resolve_left
          (fun hx' => haj (hx' ▸ hx)))
      rw [Twist.coeff_of_not _ _ _ _ _ hnot, smul_zero,
        Twist.coeff_of_not _ _ _ _ _ hnot', smul_zero, smul_zero, neg_zero]
    ·
      have hsub' : Twist.negSupp n a
          ⊆ Idx.img n (Idx.face n s j) := by
        rw [Twist.img_face, ← hm_def]; exact Finset.subset_erase.mpr ⟨hsub, hmneg⟩
      rw [Twist.coeff_homotopy R d j₁ f _ a hjface hsub', smul_smul, smul_smul, heq_tgt,
        ← neg_smul, ← pow_add, ← pow_add]
      congr 1

      set P := #((Idx.img n s).filter (· < j₁)) with hP_def
      set Q := #((Idx.img n s).filter (· < m)) with hQ_def
      have hjQ : (j : ℕ) = Q := by
        have h := Twist.altPos_eq_card s (s.1 j)
          (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        rw [Twist.altPos_val] at h; rw [hQ_def, hm_def]; exact h
      have hqP : (q : ℕ) = P := hq_def ▸ Twist.eq_card s j₁ hmem
      have hkval : (k : ℕ) = Q + (if j₁ < m then 1 else 0) := by
        rw [Twist.altPos_eq_card, Twist.img_altInsert,
          Finset.filter_insert, hQ_def]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp [mem_filter, hmem])]
        · rfl
      have hinsval :
          (Twist.insPos (Idx.face n s j) j₁ hjface : ℕ)
            = P - (if m < j₁ then 1 else 0) := by
        rw [Twist.eq_card, Twist.img_face, ← hm_def,
          Finset.filter_erase, hP_def]
        split_ifs with h
        · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hms, h⟩)]
        · rw [Finset.erase_eq_of_notMem (by simp [mem_filter, h])]; omega
      have hPpos : (if m < j₁ then 1 else 0) ≤ P := by
        split_ifs with h
        · exact Nat.one_le_iff_ne_zero.mpr
            (Finset.card_ne_zero.mpr ⟨m, Finset.mem_filter.mpr ⟨hms, h⟩⟩)
        · exact Nat.zero_le _
      have htri : (if j₁ < m then 1 else 0) + (if m < j₁ then (1:ℕ) else 0) = 1 := by
        rcases lt_trichotomy j₁ m with h | h | h
        · simp [h, not_lt.mpr h.le]
        · exact absurd h hmj₁.symm
        · simp [h, not_lt.mpr h.le]
      rw [hjQ, hqP, hkval, hinsval,
        show P + (Q + (if j₁ < m then 1 else 0))
          = Q + (P - (if m < j₁ then 1 else 0)) + 1 from by omega, pow_succ]
      ring

end DhHd

section Homot

variable {n : ℕ} (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.coeffL {i : ℕ} (s : Idx n i)
    (a : Twist.MonExp n) : Twist.cochain R n d i →ₗ[R] R where
  toFun f := Twist.coeff R d f s a
  map_add' f g := Twist.coeff_add R d f g s a
  map_smul' r f := Twist.coeff_smul R d r f s a

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.homot (i : ℕ) :
    Twist.cochain R n d (i + 1) →ₗ[R] Twist.cochain R n d i :=
  ∑ s' : Idx n (i + 1),
    (Finsupp.lsum ℕ fun b =>
      if hb : Twist.negSupp n b.1 ≠ Finset.univ then
        (Twist.hj R d (Twist.posMin b.1 hb) i).comp
          ((LinearMap.single R _ s').comp (Finsupp.lsingle b))
      else 0).comp
    (LinearMap.proj s')

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.homot_basis {i : ℕ} (s₀ : Idx n (i + 1))
    (b₀ : Twist.Mon n d (Idx.img n s₀)) (r : R) :
    Twist.homot R d i (Pi.single s₀ (Finsupp.single b₀ r))
      = if hb : Twist.negSupp n b₀.1 ≠ Finset.univ then
          Twist.hj R d (Twist.posMin b₀.1 hb) i
            (Pi.single s₀ (Finsupp.single b₀ r)) else 0 := by
  unfold Twist.homot
  rw [LinearMap.sum_apply,
    Finset.sum_eq_single s₀ (fun s' _ hne => by
      rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hne, map_zero])
      (fun h => absurd (Finset.mem_univ s₀) h)]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, Finsupp.lsum_single]
  split_ifs with hb
  · simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.single_apply]
  · rfl

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_homot {i : ℕ} (t : Idx n i)
    (a : Twist.MonExp n) (hsub : Twist.negSupp n a ⊆ Idx.img n t)
    (hne : Twist.negSupp n a ≠ Finset.univ)
    (f : Twist.cochain R n d (i + 1)) :
    Twist.coeff R d (Twist.homot R d i f) t a
      = Twist.coeff R d
          (Twist.hj R d (Twist.posMin a hne) i f) t a := by
  set j₁ := Twist.posMin a hne

  have hkey : (Twist.coeffL R d t a).comp (Twist.homot R d i)
      = (Twist.coeffL R d t a).comp (Twist.hj R d j₁ i) := by
    refine LinearMap.pi_ext' fun s₀ => Finsupp.lhom_ext fun b₀ r => ?_
    simp only [LinearMap.comp_apply, LinearMap.single_apply]
    change Twist.coeff R d (Twist.homot R d i _) t a
      = Twist.coeff R d (Twist.hj R d j₁ i _) t a
    rw [Twist.homot_basis]

    have hvanish : ∀ j', a ≠ b₀.1 →
        Twist.coeff R d (Twist.hj R d j' i
          (Pi.single s₀ (Finsupp.single b₀ r))) t a = 0 := by
      intro j' hab
      by_cases hj't : j' ∈ Idx.img n t
      · exact Twist.coeff_homotopy_of_mem R d j' _ t a hj't
      · rw [Twist.coeff_homotopy R d j' _ t a hj't hsub, Twist.coeff_piSingle,
          if_neg (fun h => hab h.2), smul_zero]
    by_cases hab : a = b₀.1
    · subst hab; rw [dif_pos hne]
    · split_ifs with hb
      · rw [hvanish _ hab, hvanish _ hab]
      · rw [Twist.coeff_zero, hvanish _ hab]
  exact congrFun (congrArg DFunLike.coe hkey) f

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.subsingleton_cohomology_succ_of_le' {i : ℕ} (hi : i + 2 ≤ n) :
    Subsingleton (Twist.H R n d (i + 1)) := by
  dsimp only [Twist.H]
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  rintro ⟨f, hf⟩
  refine Submodule.mem_comap.mpr ⟨Twist.homot R d i f, Twist.ext_coeff R d ?_⟩
  intro s a
  by_cases hok : ∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n s
  · have hne : Twist.negSupp n a ≠ Finset.univ := fun h => by
      have := Finset.card_le_card (h ▸ hok.2)
      rw [Idx.card_img, Finset.card_univ, Fintype.card_fin] at this; omega
    set j₁ := Twist.posMin a hne
    have haj : j₁ ∉ Twist.negSupp n a := Twist.posMin_notMem_negSupp a hne
    rw [Twist.coeff_d]
    have hstep : ∀ j : Fin (i + 2),
        Twist.coeff R d (Twist.homot R d i f) (Idx.face n s j) a
          = Twist.coeff R d (Twist.hj R d j₁ i f)
              (Idx.face n s j) a := fun j => by
      by_cases hface : Twist.negSupp n a
          ⊆ Idx.img n (Idx.face n s j)
      · exact Twist.coeff_homot R d _ a hface hne f
      · rw [Twist.coeff_of_not _ _ _ _ _ hface,
          Twist.coeff_of_not _ _ _ _ _ hface]
    simp_rw [hstep]
    rw [← Twist.coeff_d]
    have hdf : Twist.d R n d (i + 1) f = 0 := (LinearMap.mem_ker).mp hf
    have key := Twist.coeff_d_homotopy_add_homotopy_d R d j₁ i s a hok.2 haj f
    rwa [hdf, map_zero, Twist.coeff_zero, add_zero] at key
  · rw [Twist.coeff, dif_neg hok, Twist.coeff, dif_neg hok]

end Homot

end ProjSpaceCech

theorem solution (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) {i : ℕ}
    (hi : i + 2 ≤ n) : Subsingleton (ProjSpaceCech.Twist.H R n d (i + 1)) :=
  ProjSpaceCech.Twist.subsingleton_cohomology_succ_of_le' (n := n) R d hi

end
end S_ProjSpaceCech_Twist_subsingleton_cohomology_succ_of_le
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ProjSpaceCech.Twist.subsingleton_cohomology_succ_of_le (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) {i : ℕ}
    (hi : i + 2 ≤ n) : Subsingleton (ProjSpaceCech.Twist.H R n d (i + 1)) := by p2m_exact_reverting @_root_.FermatProofs.S_ProjSpaceCech_Twist_subsingleton_cohomology_succ_of_le.solution
end
section
namespace FermatProofs.S_ProjSpaceCech_Twist_subsingleton_cohomology_of_lt

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

universe u

noncomputable section

open Finset Function

namespace ProjSpaceCech
p2m_export "ProjSpaceCech" "Twist.cochain_subsingleton_of_lt Twist.H"
p2m_open "ProjSpaceCech"

section Cohomology

variable (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)

namespace Twist p2m_export "ProjSpaceCech.Twist" "d cochain_subsingleton_of_lt H" end Twist
p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.subsingleton_cohomology_of_lt {i : ℕ} (hi : n < i) :
    Subsingleton (Twist.H R n d i) := by
  rcases i with _ | j
  · exact absurd hi (Nat.not_lt_zero n)
  dsimp only [Twist.H]
  have hsub := Twist.cochain_subsingleton_of_lt R n d hi
  exact ⟨fun x y => Quotient.inductionOn₂' x y fun a b =>
    congrArg _ (Subtype.ext (hsub.elim a.1 b.1))⟩

end Cohomology

end ProjSpaceCech

theorem solution (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) {i : ℕ}
    (hi : n < i) : Subsingleton (ProjSpaceCech.Twist.H R n d i) :=
  ProjSpaceCech.Twist.subsingleton_cohomology_of_lt R n d hi

end
end S_ProjSpaceCech_Twist_subsingleton_cohomology_of_lt
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ProjSpaceCech.Twist.subsingleton_cohomology_of_lt (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) {i : ℕ}
    (hi : n < i) : Subsingleton (ProjSpaceCech.Twist.H R n d i) := by p2m_exact_reverting @_root_.FermatProofs.S_ProjSpaceCech_Twist_subsingleton_cohomology_of_lt.solution
end
section
namespace FermatProofs.S_ProjSpaceCech_Twist_subsingleton_cohomology_of_neg_le

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

universe u

noncomputable section

open Finset Function

namespace ProjSpaceCech
p2m_export "ProjSpaceCech" "Twist.MonExp Twist.negSupp Twist.mem_negSupp Twist.Mon Twist.Mon.incl Twist.Mon.incl_injective Twist.Sec Idx Idx.img Idx.card_img Idx.face Idx.img_face_subset Twist.faceRes Twist.cochain Twist.d Twist.d_apply Twist.cochain_subsingleton_of_lt Twist.H Twist.subsingleton_cohomology_succ_of_le Twist.subsingleton_cohomology_of_lt"
p2m_open "ProjSpaceCech"

section Homotopy

variable {n : ℕ}

namespace Twist p2m_export "ProjSpaceCech.Twist" "MonExp negSupp mem_negSupp Mon Mon.incl Mon.incl_injective Sec faceRes cochain d d_apply cochain_subsingleton_of_lt H subsingleton_cohomology_succ_of_le subsingleton_cohomology_of_lt" end Twist
p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.idx_canonical {i : ℕ} (s : Idx n i) :
    s.1 = (Idx.img n s).orderEmbOfFin (Idx.card_img n s) :=
  Finset.orderEmbOfFin_unique _ (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)) s.2

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.idx_eq_of_img {i : ℕ} {s t : Idx n i}
    (h : Idx.img n s = Idx.img n t) : s = t := by
  apply Subtype.ext
  rw [Twist.idx_canonical s]
  exact (Finset.orderEmbOfFin_unique (Idx.card_img n s)
    (fun k => h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) t.2).symm

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.img_face {i : ℕ} (s : Idx n (i + 1))
    (j : Fin (i + 2)) :
    Idx.img n (Idx.face n s j)
      = (Idx.img n s).erase (s.1 j) := by
  ext x
  simp only [Idx.img, Idx.face, mem_image, mem_univ, true_and,
    mem_erase, Function.comp_apply]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨s.2.injective.ne (Fin.succAbove_ne j k), Fin.succAbove j k, rfl⟩
  · rintro ⟨hne, k, rfl⟩
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq (fun h => hne (congrArg s.1 h))
    exact ⟨k', rfl⟩

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.altOfFinset {i : ℕ} (T : Finset (Fin (n + 1))) (hT : T.card = i + 1) :
    Idx n i :=
  ⟨T.orderEmbOfFin hT, (T.orderEmbOfFin hT).strictMono⟩

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.img_altOfFinset {i : ℕ} (T : Finset (Fin (n + 1)))
    (hT : T.card = i + 1) :
    Idx.img n (Twist.altOfFinset T hT) = T := by
  simp only [Idx.img, Twist.altOfFinset]
  exact Finset.image_orderEmbOfFin_univ T hT

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.altPos {i : ℕ} (s : Idx n i) (j : Fin (n + 1))
    (hj : j ∈ Idx.img n s) : Fin (i + 1) :=
  ((Idx.img n s).orderIsoOfFin (Idx.card_img n s)).symm ⟨j, hj⟩

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.idx_val_altPos {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∈ Idx.img n s) :
    s.1 (Twist.altPos s j hj) = j := by
  rw [Twist.idx_canonical s, ← Finset.coe_orderIsoOfFin_apply,
    Twist.altPos, OrderIso.apply_symm_apply]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.altPos_val {i : ℕ} (s : Idx n i) (p : Fin (i + 1)) :
    Twist.altPos s (s.1 p) (Finset.mem_image_of_mem _ (Finset.mem_univ p)) = p :=
  s.2.injective (Twist.idx_val_altPos s (s.1 p) _)

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.altInsert {i : ℕ} (s : Idx n i) (j : Fin (n + 1))
    (hj : j ∉ Idx.img n s) : Idx n (i + 1) :=
  Twist.altOfFinset (insert j (Idx.img n s))
    (by rw [Finset.card_insert_of_notMem hj, Idx.card_img])

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.img_altInsert {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∉ Idx.img n s) :
    Idx.img n (Twist.altInsert s j hj)
      = insert j (Idx.img n s) :=
  Twist.img_altOfFinset _ _

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.insPos {i : ℕ} (s : Idx n i) (j : Fin (n + 1))
    (hj : j ∉ Idx.img n s) : Fin (i + 2) :=
  Twist.altPos (Twist.altInsert s j hj) j
    (by rw [Twist.img_altInsert]; exact Finset.mem_insert_self j _)

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.altInsert_val_insertPos {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∉ Idx.img n s) :
    (Twist.altInsert s j hj).1 (Twist.insPos s j hj) = j :=
  Twist.idx_val_altPos _ j _

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.face_altInsert_insertPos {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∉ Idx.img n s) :
    Idx.face n (Twist.altInsert s j hj)
      (Twist.insPos s j hj) = s := by
  apply Twist.idx_eq_of_img
  rw [Twist.img_face, Twist.altInsert_val_insertPos,
    Twist.img_altInsert, Finset.erase_insert hj]

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.img_face_altInsert_ne {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∉ Idx.img n s)
    (k : Fin (i + 2)) (hk : k ≠ Twist.insPos s j hj) :
    ∃ (m : Fin (n + 1)), m ∈ Idx.img n s ∧ m ≠ j ∧
      Idx.img n (Idx.face n (Twist.altInsert s j hj) k)
        = insert j ((Idx.img n s).erase m) := by
  set m := (Twist.altInsert s j hj).1 k with hm_def
  have hmne : m ≠ j := by
    intro heq
    apply hk
    have : (Twist.altInsert s j hj).1 k
        = (Twist.altInsert s j hj).1 (Twist.insPos s j hj) := by
      rw [Twist.altInsert_val_insertPos]; exact heq
    exact (Twist.altInsert s j hj).2.injective this
  have hmem : m ∈ Idx.img n s := by
    have : m ∈ Idx.img n (Twist.altInsert s j hj) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ k)
    rw [Twist.img_altInsert] at this
    exact (Finset.mem_insert.mp this).resolve_left hmne
  refine ⟨m, hmem, hmne, ?_⟩
  rw [Twist.img_face, Twist.img_altInsert,
    Finset.erase_insert_of_ne hmne.symm]

variable (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.coeff {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n) : R :=
  if h : (∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n s)
    then f s ⟨a, h⟩ else 0

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_eq {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.Mon n d (Idx.img n s)) :
    Twist.coeff R d f s a.1 = f s a := by
  rcases a with ⟨a, ha⟩
  rw [Twist.coeff, dif_pos ha]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_of_not {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n)
    (h : ¬ Twist.negSupp n a ⊆ Idx.img n s) :
    Twist.coeff R d f s a = 0 := by
  rw [Twist.coeff, dif_neg (fun h' => h h'.2)]

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_add {i : ℕ} (f g : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n) :
    Twist.coeff R d (f + g) s a
      = Twist.coeff R d f s a + Twist.coeff R d g s a := by
  unfold Twist.coeff; split_ifs <;> simp [Pi.add_apply, Finsupp.add_apply]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_smul {i : ℕ} (r : R) (f : Twist.cochain R n d i)
    (s : Idx n i) (a : Twist.MonExp n) :
    Twist.coeff R d (r • f) s a = r • Twist.coeff R d f s a := by
  unfold Twist.coeff; split_ifs <;> simp [Pi.smul_apply, Finsupp.smul_apply]

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.ext_coeff {i : ℕ} {f g : Twist.cochain R n d i}
    (h : ∀ s a, Twist.coeff R d f s a = Twist.coeff R d g s a) :
    f = g := by
  funext s; ext a
  have := h s a.1
  rwa [Twist.coeff_eq, Twist.coeff_eq] at this

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_d {i : ℕ} (f : Twist.cochain R n d i)
    (s : Idx n (i + 1)) (a : Twist.MonExp n) :
    Twist.coeff R d (Twist.d R n d i f) s a
      = ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          Twist.coeff R d f (Idx.face n s j) a := by
  by_cases hok : (∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n s)
  · rw [Twist.coeff, dif_pos hok, Twist.d_apply, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.smul_apply, Twist.faceRes, Finsupp.lmapDomain_apply]
    by_cases hface : Twist.negSupp n a ⊆ Idx.img n (Idx.face n s j)
    · rw [Twist.coeff, dif_pos ⟨hok.1, hface⟩]
      congr 1
      have key : (⟨a, hok⟩ : Twist.Mon n d (Idx.img n s))
          = Twist.Mon.incl n d (Idx.img_face_subset n s j)
              ⟨a, hok.1, hface⟩ := rfl
      rw [key, Finsupp.mapDomain_apply_of_injective (Twist.Mon.incl_injective n d _)]
    · rw [Twist.coeff_of_not _ _ _ _ _ hface, smul_zero,
        Finsupp.mapDomain_notin_range, smul_zero]
      rintro ⟨⟨b, hb1, hb2⟩, hb⟩
      apply hface
      have : a = b := congrArg Subtype.val hb.symm
      exact this ▸ hb2
  · rw [Twist.coeff, dif_neg hok]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [Twist.coeff, dif_neg, smul_zero]
    exact fun h' => hok ⟨h'.1, h'.2.trans (Idx.img_face_subset n s j)⟩

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_piSingle {i : ℕ} (s₀ : Idx n i)
    (b₀ : Twist.Mon n d (Idx.img n s₀)) (r : R)
    (s : Idx n i) (a : Twist.MonExp n) :
    Twist.coeff R d (Pi.single s₀ (Finsupp.single b₀ r)) s a
      = if s = s₀ ∧ a = b₀.1 then r else 0 := by
  by_cases hsa : s = s₀ ∧ a = b₀.1
  · obtain ⟨rfl, rfl⟩ := hsa
    rw [if_pos ⟨rfl, rfl⟩, Twist.coeff_eq, Pi.single_eq_same, Finsupp.single_eq_same]
  · rw [if_neg hsa, Twist.coeff]
    split_ifs with hok
    · by_cases hs : s = s₀
      · subst hs
        rw [Pi.single_eq_same, Finsupp.single_apply, if_neg]
        intro heq
        exact hsa ⟨rfl, (Subtype.ext_iff.mp heq : b₀.1 = a).symm⟩
      · rw [Pi.single_eq_of_ne hs, Finsupp.zero_apply]
    · rfl

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.posMin (a : Twist.MonExp n)
    (ha : Twist.negSupp n a ≠ univ) : Fin (n + 1) :=
  (univ \ Twist.negSupp n a).min'
    (by rwa [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset,
      Finset.univ_subset_iff])

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.posMin_notMem_negSupp (a : Twist.MonExp n)
    (ha : Twist.negSupp n a ≠ univ) :
    Twist.posMin a ha ∉ Twist.negSupp n a := by
  have := Finset.min'_mem _
    (show (univ \ Twist.negSupp n a).Nonempty from
      by rwa [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset,
        Finset.univ_subset_iff])
  exact (Finset.mem_sdiff.mp this).2

end Homotopy

section Rank

variable {n : ℕ}

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.altPos_eq_card {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∈ Idx.img n s) :
    (Twist.altPos s j hj : ℕ) = #((Idx.img n s).filter (· < j)) := by
  set p := Twist.altPos s j hj
  have hval : s.1 p = j := Twist.idx_val_altPos s j hj
  have key : (Idx.img n s).filter (· < j) = (Finset.Iio p).image s.1 := by
    ext x
    simp only [Idx.img, mem_filter, mem_image, mem_univ, true_and, mem_Iio]
    constructor
    · rintro ⟨⟨k, rfl⟩, hlt⟩; exact ⟨k, s.2.lt_iff_lt.mp (hval ▸ hlt), rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, hval ▸ s.2 hk⟩
  rw [key, Finset.card_image_of_injective _ s.2.injective, Fin.card_Iio]

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.eq_card {i : ℕ} (s : Idx n i)
    (j : Fin (n + 1)) (hj : j ∉ Idx.img n s) :
    (Twist.insPos s j hj : ℕ) = #((Idx.img n s).filter (· < j)) := by
  rw [Twist.insPos, Twist.altPos_eq_card, Twist.img_altInsert,
    Finset.filter_insert, if_neg (lt_irrefl j)]

end Rank

section Hj

variable {n : ℕ} (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.img_subset_altInsert {i : ℕ} (s : Idx n i)
    (j₁ : Fin (n + 1)) (hj : j₁ ∉ Idx.img n s) :
    Idx.img n s ⊆ Idx.img n (Twist.altInsert s j₁ hj) := by
  rw [Twist.img_altInsert]; exact Finset.subset_insert _ _

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.hj (j₁ : Fin (n + 1)) (i : ℕ) :
    Twist.cochain R n d (i + 1) →ₗ[R] Twist.cochain R n d i :=
  LinearMap.pi fun s =>
    if hj : j₁ ∉ Idx.img n s then
      ((-1 : ℤ) ^ (Twist.insPos s j₁ hj : ℕ)) •
        ((Finsupp.lcomapDomain
            (Twist.Mon.incl n d (Twist.img_subset_altInsert s j₁ hj))
            (Twist.Mon.incl_injective n d _)).comp
          (LinearMap.proj (Twist.altInsert s j₁ hj)))
    else 0

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.homotopy_apply_of_mem (j₁ : Fin (n + 1)) {i : ℕ}
    (f : Twist.cochain R n d (i + 1)) (s : Idx n i)
    (hmem : j₁ ∈ Idx.img n s) :
    Twist.hj R d j₁ i f s = 0 := by
  simp only [Twist.hj, LinearMap.pi_apply, dif_neg (not_not.mpr hmem),
    LinearMap.zero_apply]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_homotopy_of_mem (j₁ : Fin (n + 1)) {i : ℕ}
    (f : Twist.cochain R n d (i + 1)) (s : Idx n i)
    (a : Twist.MonExp n) (hmem : j₁ ∈ Idx.img n s) :
    Twist.coeff R d (Twist.hj R d j₁ i f) s a = 0 := by
  rw [Twist.coeff]; split_ifs with h
  · rw [Twist.homotopy_apply_of_mem R d j₁ f s hmem, Finsupp.zero_apply]
  · rfl

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_homotopy (j₁ : Fin (n + 1)) {i : ℕ}
    (f : Twist.cochain R n d (i + 1)) (s : Idx n i)
    (a : Twist.MonExp n) (hjs : j₁ ∉ Idx.img n s)
    (ha : Twist.negSupp n a ⊆ Idx.img n s) :
    Twist.coeff R d (Twist.hj R d j₁ i f) s a
      = ((-1 : ℤ) ^ (Twist.insPos s j₁ hjs : ℕ)) •
          Twist.coeff R d f (Twist.altInsert s j₁ hjs) a := by
  by_cases hsum : ∑ j, a j = d
  · have hok : ∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n s := ⟨hsum, ha⟩
    have hok' : ∑ j, a j = d ∧ Twist.negSupp n a
        ⊆ Idx.img n (Twist.altInsert s j₁ hjs) :=
      ⟨hsum, ha.trans (Twist.img_subset_altInsert s j₁ hjs)⟩
    rw [Twist.coeff, dif_pos hok, Twist.hj, LinearMap.pi_apply, dif_pos hjs,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, Finsupp.smul_apply,
      Twist.coeff, dif_pos hok']
    rfl
  · rw [Twist.coeff, dif_neg (fun h => hsum h.1), Twist.coeff,
      dif_neg (fun h => hsum h.1), smul_zero]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.coeff_zero {i : ℕ} (s : Idx n i)
    (a : Twist.MonExp n) :
    Twist.coeff R d (0 : Twist.cochain R n d i) s a = 0 := by
  rw [Twist.coeff]; split_ifs <;> simp [Finsupp.zero_apply]

end Hj

section DhHd

variable {n : ℕ} (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_d_homotopy_add_homotopy_d (j₁ : Fin (n + 1)) (i : ℕ)
    (s : Idx n (i + 1)) (a : Twist.MonExp n)
    (hsub : Twist.negSupp n a ⊆ Idx.img n s)
    (haj : j₁ ∉ Twist.negSupp n a)
    (f : Twist.cochain R n d (i + 1)) :
    Twist.coeff R d
        (Twist.d R n d i (Twist.hj R d j₁ i f)) s a
      + Twist.coeff R d
          (Twist.hj R d j₁ (i + 1) (Twist.d R n d (i + 1) f)) s a
      = Twist.coeff R d f s a := by
  rw [Twist.coeff_d]
  by_cases hmem : j₁ ∈ Idx.img n s
  ·
    set p := Twist.altPos s j₁ hmem with hp_def
    rw [Twist.coeff_homotopy_of_mem R d j₁ _ s a hmem, add_zero,
      Finset.sum_eq_single p (fun j _ hjp => ?_) (fun h => absurd (Finset.mem_univ p) h)]
    · have hjp : s.1 p = j₁ := Twist.idx_val_altPos s j₁ hmem
      have hfjp : j₁ ∉ Idx.img n (Idx.face n s p) := by
        rw [Twist.img_face, hjp]; exact Finset.notMem_erase _ _
      have hsub' : Twist.negSupp n a
          ⊆ Idx.img n (Idx.face n s p) := by
        rw [Twist.img_face, hjp]; exact Finset.subset_erase.mpr ⟨hsub, haj⟩
      rw [Twist.coeff_homotopy R d j₁ f _ a hfjp hsub', smul_smul, ← pow_add]
      have hins : Twist.altInsert (Idx.face n s p) j₁ hfjp = s := by
        apply Twist.idx_eq_of_img
        rw [Twist.img_altInsert, Twist.img_face, hjp,
          Finset.insert_erase hmem]
      have hsign : (Twist.insPos (Idx.face n s p) j₁ hfjp : ℕ) = p := by
        rw [Twist.eq_card, Twist.img_face, hjp,
          Finset.filter_erase, Finset.erase_eq_of_notMem
            (by simp only [mem_filter, lt_irrefl, and_false, not_false_iff]),
          ← Twist.altPos_eq_card s j₁ hmem]
      rw [hsign, ← two_mul, (even_two_mul (p : ℕ)).neg_one_pow, one_smul]
      exact congrArg (fun t => Twist.coeff R d f t a) hins
    ·
      have hne : s.1 j ≠ j₁ := fun heq => hjp
        (s.2.injective (heq.trans (Twist.idx_val_altPos s j₁ hmem).symm))
      rw [Twist.coeff_homotopy_of_mem R d j₁ f _ a
        (by rw [Twist.img_face]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, hmem⟩),
        smul_zero]
  ·
    set q := Twist.insPos s j₁ hmem with hq_def
    rw [Twist.coeff_homotopy R d j₁ _ s a hmem hsub, Twist.coeff_d,
      Finset.smul_sum,
      show (Finset.univ : Finset (Fin (i + 3))) = insert q (Finset.univ.erase q) from
        (Finset.insert_erase (Finset.mem_univ q)).symm,
      Finset.sum_insert (Finset.notMem_erase q _),
      Twist.face_altInsert_insertPos s j₁ hmem,
      smul_smul, ← pow_add, ← two_mul,
      (even_two_mul (q : ℕ)).neg_one_pow, one_smul, add_left_comm, add_eq_left,
      add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]

    have hmem_j : ∀ j : Fin (i + 2),
        s.1 j ∈ Idx.img n (Twist.altInsert s j₁ hmem) := fun j => by
      rw [Twist.img_altInsert]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hmem_k : ∀ k ∈ Finset.univ.erase q,
        (Twist.altInsert s j₁ hmem).1 k ∈ Idx.img n s := fun k hk => by
      have hkq : k ≠ q := (Finset.mem_erase.mp hk).1
      have hne_j₁ : (Twist.altInsert s j₁ hmem).1 k ≠ j₁ := fun heq => hkq
        ((Twist.altInsert s j₁ hmem).2.injective
          (heq.trans (Twist.altInsert_val_insertPos s j₁ hmem).symm))
      have : (Twist.altInsert s j₁ hmem).1 k
          ∈ Idx.img n (Twist.altInsert s j₁ hmem) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ k)
      rw [Twist.img_altInsert] at this
      exact (Finset.mem_insert.mp this).resolve_left hne_j₁
    refine Finset.sum_bij'
      (fun j _ => Twist.altPos (Twist.altInsert s j₁ hmem) (s.1 j) (hmem_j j))
      (fun k hk => Twist.altPos s ((Twist.altInsert s j₁ hmem).1 k)
        (hmem_k k hk))
      (fun j _ => Finset.mem_erase.mpr ⟨fun heq => hmem (by
        have heq' : Twist.altPos (Twist.altInsert s j₁ hmem) (s.1 j)
          (hmem_j j) = q := heq
        have hval := Twist.idx_val_altPos (Twist.altInsert s j₁ hmem)
          (s.1 j) (hmem_j j)
        rw [heq', hq_def, Twist.altInsert_val_insertPos] at hval
        exact hval ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)),
        Finset.mem_univ _⟩)
      (fun k hk => Finset.mem_univ _)
      (fun j _ => s.2.injective
        ((Twist.idx_val_altPos s _ _).trans
          (Twist.idx_val_altPos (Twist.altInsert s j₁ hmem) _ _)))
      (fun k hk => (Twist.altInsert s j₁ hmem).2.injective
        ((Twist.idx_val_altPos (Twist.altInsert s j₁ hmem) _ _).trans
          (Twist.idx_val_altPos s _ _)))
      (fun j _ => ?_)

    set m := s.1 j with hm_def
    have hms : m ∈ Idx.img n s := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hmj₁ : m ≠ j₁ := fun h => hmem (h ▸ hms)
    have hjface : j₁ ∉ Idx.img n (Idx.face n s j) := fun h =>
      hmem ((Idx.img_face_subset n s j) h)
    set k := Twist.altPos (Twist.altInsert s j₁ hmem) m (hmem_j j)
    have hk_val : (Twist.altInsert s j₁ hmem).1 k = m :=
      Twist.idx_val_altPos _ m _
    have heq_tgt : Twist.altInsert (Idx.face n s j) j₁ hjface
        = Idx.face n (Twist.altInsert s j₁ hmem) k := by
      apply Twist.idx_eq_of_img
      rw [Twist.img_altInsert, Twist.img_face,
        Twist.img_face, Twist.img_altInsert, hk_val, ← hm_def,
        Finset.erase_insert_of_ne hmj₁.symm]
    by_cases hmneg : m ∈ Twist.negSupp n a
    ·
      have hnot : ¬ Twist.negSupp n a
          ⊆ Idx.img n (Idx.face n s j) := fun h => by
        rw [Twist.img_face, ← hm_def] at h
        exact (Finset.notMem_erase m _) (h hmneg)
      have hnot' : ¬ Twist.negSupp n a
          ⊆ Idx.img n (Idx.face n (Twist.altInsert s j₁ hmem)
            k) := fun h => by
        rw [← heq_tgt, Twist.img_altInsert] at h
        exact hnot (fun x hx => (Finset.mem_insert.mp (h hx)).resolve_left
          (fun hx' => haj (hx' ▸ hx)))
      rw [Twist.coeff_of_not _ _ _ _ _ hnot, smul_zero,
        Twist.coeff_of_not _ _ _ _ _ hnot', smul_zero, smul_zero, neg_zero]
    ·
      have hsub' : Twist.negSupp n a
          ⊆ Idx.img n (Idx.face n s j) := by
        rw [Twist.img_face, ← hm_def]; exact Finset.subset_erase.mpr ⟨hsub, hmneg⟩
      rw [Twist.coeff_homotopy R d j₁ f _ a hjface hsub', smul_smul, smul_smul, heq_tgt,
        ← neg_smul, ← pow_add, ← pow_add]
      congr 1

      set P := #((Idx.img n s).filter (· < j₁)) with hP_def
      set Q := #((Idx.img n s).filter (· < m)) with hQ_def
      have hjQ : (j : ℕ) = Q := by
        have h := Twist.altPos_eq_card s (s.1 j)
          (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        rw [Twist.altPos_val] at h; rw [hQ_def, hm_def]; exact h
      have hqP : (q : ℕ) = P := hq_def ▸ Twist.eq_card s j₁ hmem
      have hkval : (k : ℕ) = Q + (if j₁ < m then 1 else 0) := by
        rw [Twist.altPos_eq_card, Twist.img_altInsert,
          Finset.filter_insert, hQ_def]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp [mem_filter, hmem])]
        · rfl
      have hinsval :
          (Twist.insPos (Idx.face n s j) j₁ hjface : ℕ)
            = P - (if m < j₁ then 1 else 0) := by
        rw [Twist.eq_card, Twist.img_face, ← hm_def,
          Finset.filter_erase, hP_def]
        split_ifs with h
        · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hms, h⟩)]
        · rw [Finset.erase_eq_of_notMem (by simp [mem_filter, h])]; omega
      have hPpos : (if m < j₁ then 1 else 0) ≤ P := by
        split_ifs with h
        · exact Nat.one_le_iff_ne_zero.mpr
            (Finset.card_ne_zero.mpr ⟨m, Finset.mem_filter.mpr ⟨hms, h⟩⟩)
        · exact Nat.zero_le _
      have htri : (if j₁ < m then 1 else 0) + (if m < j₁ then (1:ℕ) else 0) = 1 := by
        rcases lt_trichotomy j₁ m with h | h | h
        · simp [h, not_lt.mpr h.le]
        · exact absurd h hmj₁.symm
        · simp [h, not_lt.mpr h.le]
      rw [hjQ, hqP, hkval, hinsval,
        show P + (Q + (if j₁ < m then 1 else 0))
          = Q + (P - (if m < j₁ then 1 else 0)) + 1 from by omega, pow_succ]
      ring

end DhHd

section Homot

variable {n : ℕ} (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.coeffL {i : ℕ} (s : Idx n i)
    (a : Twist.MonExp n) : Twist.cochain R n d i →ₗ[R] R where
  toFun f := Twist.coeff R d f s a
  map_add' f g := Twist.coeff_add R d f g s a
  map_smul' r f := Twist.coeff_smul R d r f s a

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.homot (i : ℕ) :
    Twist.cochain R n d (i + 1) →ₗ[R] Twist.cochain R n d i :=
  ∑ s' : Idx n (i + 1),
    (Finsupp.lsum ℕ fun b =>
      if hb : Twist.negSupp n b.1 ≠ Finset.univ then
        (Twist.hj R d (Twist.posMin b.1 hb) i).comp
          ((LinearMap.single R _ s').comp (Finsupp.lsingle b))
      else 0).comp
    (LinearMap.proj s')

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.homot_basis {i : ℕ} (s₀ : Idx n (i + 1))
    (b₀ : Twist.Mon n d (Idx.img n s₀)) (r : R) :
    Twist.homot R d i (Pi.single s₀ (Finsupp.single b₀ r))
      = if hb : Twist.negSupp n b₀.1 ≠ Finset.univ then
          Twist.hj R d (Twist.posMin b₀.1 hb) i
            (Pi.single s₀ (Finsupp.single b₀ r)) else 0 := by
  unfold Twist.homot
  rw [LinearMap.sum_apply,
    Finset.sum_eq_single s₀ (fun s' _ hne => by
      rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hne, map_zero])
      (fun h => absurd (Finset.mem_univ s₀) h)]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, Finsupp.lsum_single]
  split_ifs with hb
  · simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.single_apply]
  · rfl

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.coeff_homot {i : ℕ} (t : Idx n i)
    (a : Twist.MonExp n) (hsub : Twist.negSupp n a ⊆ Idx.img n t)
    (hne : Twist.negSupp n a ≠ Finset.univ)
    (f : Twist.cochain R n d (i + 1)) :
    Twist.coeff R d (Twist.homot R d i f) t a
      = Twist.coeff R d
          (Twist.hj R d (Twist.posMin a hne) i f) t a := by
  set j₁ := Twist.posMin a hne

  have hkey : (Twist.coeffL R d t a).comp (Twist.homot R d i)
      = (Twist.coeffL R d t a).comp (Twist.hj R d j₁ i) := by
    refine LinearMap.pi_ext' fun s₀ => Finsupp.lhom_ext fun b₀ r => ?_
    simp only [LinearMap.comp_apply, LinearMap.single_apply]
    change Twist.coeff R d (Twist.homot R d i _) t a
      = Twist.coeff R d (Twist.hj R d j₁ i _) t a
    rw [Twist.homot_basis]

    have hvanish : ∀ j', a ≠ b₀.1 →
        Twist.coeff R d (Twist.hj R d j' i
          (Pi.single s₀ (Finsupp.single b₀ r))) t a = 0 := by
      intro j' hab
      by_cases hj't : j' ∈ Idx.img n t
      · exact Twist.coeff_homotopy_of_mem R d j' _ t a hj't
      · rw [Twist.coeff_homotopy R d j' _ t a hj't hsub, Twist.coeff_piSingle,
          if_neg (fun h => hab h.2), smul_zero]
    by_cases hab : a = b₀.1
    · subst hab; rw [dif_pos hne]
    · split_ifs with hb
      · rw [hvanish _ hab, hvanish _ hab]
      · rw [Twist.coeff_zero, hvanish _ hab]
  exact congrFun (congrArg DFunLike.coe hkey) f

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.subsingleton_cohomology_succ_of_le' {i : ℕ} (hi : i + 2 ≤ n) :
    Subsingleton (Twist.H R n d (i + 1)) := by
  dsimp only [Twist.H]
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  rintro ⟨f, hf⟩
  refine Submodule.mem_comap.mpr ⟨Twist.homot R d i f, Twist.ext_coeff R d ?_⟩
  intro s a
  by_cases hok : ∑ j, a j = d ∧ Twist.negSupp n a ⊆ Idx.img n s
  · have hne : Twist.negSupp n a ≠ Finset.univ := fun h => by
      have := Finset.card_le_card (h ▸ hok.2)
      rw [Idx.card_img, Finset.card_univ, Fintype.card_fin] at this; omega
    set j₁ := Twist.posMin a hne
    have haj : j₁ ∉ Twist.negSupp n a := Twist.posMin_notMem_negSupp a hne
    rw [Twist.coeff_d]
    have hstep : ∀ j : Fin (i + 2),
        Twist.coeff R d (Twist.homot R d i f) (Idx.face n s j) a
          = Twist.coeff R d (Twist.hj R d j₁ i f)
              (Idx.face n s j) a := fun j => by
      by_cases hface : Twist.negSupp n a
          ⊆ Idx.img n (Idx.face n s j)
      · exact Twist.coeff_homot R d _ a hface hne f
      · rw [Twist.coeff_of_not _ _ _ _ _ hface,
          Twist.coeff_of_not _ _ _ _ _ hface]
    simp_rw [hstep]
    rw [← Twist.coeff_d]
    have hdf : Twist.d R n d (i + 1) f = 0 := (LinearMap.mem_ker).mp hf
    have key := Twist.coeff_d_homotopy_add_homotopy_d R d j₁ i s a hok.2 haj f
    rwa [hdf, map_zero, Twist.coeff_zero, add_zero] at key
  · rw [Twist.coeff, dif_neg hok, Twist.coeff, dif_neg hok]

end Homot

section HN

variable {m : ℕ} (R : Type u) [CommRing R] (d : ℤ)

p2m_open_scoped "ProjSpaceCech.Twist" in

def Twist.sfull : Idx (m + 1) (m + 1) := ⟨id, strictMono_id⟩

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.img_sfull :
    Idx.img (m + 1) (Twist.sfull (m := m)) = Finset.univ := by
  simp [Idx.img, Twist.sfull, Finset.image_id]

p2m_open_scoped "ProjSpaceCech.Twist" in
theorem Twist.eq_sfull (s : Idx (m + 1) (m + 1)) :
    s = Twist.sfull := by
  apply Twist.idx_eq_of_img
  rw [Twist.img_sfull, ← Finset.card_eq_iff_eq_univ, Idx.card_img,
    Fintype.card_fin]

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.basis_mem_range
    (b : Twist.Mon (m + 1) d
      (Idx.img (m + 1) (Twist.sfull (m := m))))
    (hb : Twist.negSupp (m + 1) b.1 ≠ Finset.univ) (r : R) :
    Pi.single (Twist.sfull (m := m)) (Finsupp.single b r)
      ∈ LinearMap.range (Twist.d R (m + 1) d m) := by
  set j₁ := Twist.posMin b.1 hb
  have haj : j₁ ∉ Twist.negSupp (m + 1) b.1 := Twist.posMin_notMem_negSupp b.1 hb
  set e : Twist.cochain R (m + 1) d (m + 1) :=
    Pi.single Twist.sfull (Finsupp.single b r)
  refine ⟨Twist.hj R d j₁ m e, Twist.ext_coeff R d fun s a => ?_⟩
  rw [Twist.eq_sfull s]
  have hsub : Twist.negSupp (m + 1) a
      ⊆ Idx.img (m + 1) (Twist.sfull (m := m)) := by
    rw [Twist.img_sfull]; exact Finset.subset_univ _
  have hde : Twist.d R (m + 1) d (m + 1) e = 0 :=
    (Twist.cochain_subsingleton_of_lt R (m + 1) d (by omega)).elim _ 0
  by_cases hajneg : j₁ ∈ Twist.negSupp (m + 1) a
  ·
    have hab : a ≠ b.1 := fun h => haj (h ▸ hajneg)
    rw [Twist.coeff_d, Finset.sum_eq_zero, Twist.coeff_piSingle,
      if_neg (fun h => hab h.2)]
    intro j _
    by_cases hjf : j₁ ∈ Idx.img (m + 1)
        (Idx.face (m + 1) Twist.sfull j)
    · rw [Twist.coeff_homotopy_of_mem R d j₁ e _ a hjf, smul_zero]
    · rw [Twist.coeff_of_not _ _ _ _ _ (fun h => hjf (h hajneg)), smul_zero]
  · have key := Twist.coeff_d_homotopy_add_homotopy_d R d j₁ m Twist.sfull a hsub hajneg e
    rwa [hde, map_zero, Twist.coeff_zero, add_zero] at key

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.subsingleton_cohomology_top_of_neg_le (hd : -((m : ℤ) + 1) ≤ d) :
    Subsingleton (Twist.H R (m + 1) d (m + 1)) := by
  dsimp only [Twist.H]
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  rintro ⟨f, hf⟩
  rw [Submodule.mem_comap]
  change f ∈ LinearMap.range (Twist.d R (m + 1) d m)
  have hfeq : f = Pi.single (Twist.sfull (m := m)) (f Twist.sfull) := by
    funext s; rw [Twist.eq_sfull s, Pi.single_eq_same]
  set L : Twist.Sec R (m + 1) d (Idx.img (m + 1) Twist.sfull)
      →ₗ[R] Twist.cochain R (m + 1) d (m + 1) :=
    LinearMap.single R (fun s => Twist.Sec R (m + 1) d (Idx.img (m + 1) s)) (Twist.sfull (m := m)) with hL
  have hfL : f = L (f Twist.sfull) := by rw [hL, LinearMap.single_apply]; exact hfeq
  rw [hfL, ← Finsupp.sum_single (f Twist.sfull), map_finsuppSum]
  refine Submodule.finsuppSum_mem _ _ _ _ fun b _ => ?_
  rw [hL, LinearMap.single_apply]
  refine Twist.basis_mem_range R d b ?_ _
  intro hall
  have hneg : ∀ k, b.1 k < 0 := fun k =>
    (Twist.mem_negSupp (m + 1)).mp (by rw [hall]; exact Finset.mem_univ k)
  have hsum : ∑ k, b.1 k = d := b.2.1
  have hle : ∑ k, b.1 k ≤ ∑ _k : Fin (m + 2), (-1 : ℤ) :=
    Finset.sum_le_sum fun k _ => by have := hneg k; omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_neg, nsmul_eq_mul, mul_one] at hle
  push_cast at hle
  omega

end HN

section NegLe

variable (R : Type u) [CommRing R]

p2m_open_scoped "ProjSpaceCech.Twist" in

theorem Twist.subsingleton_cohomology_of_neg_le' (n : ℕ) {d : ℤ} (hd : -(n : ℤ) ≤ d) {i : ℕ} (hi : 1 ≤ i) :
    Subsingleton (Twist.H R n d i) := by
  by_cases hin : n < i
  · exact Twist.subsingleton_cohomology_of_lt R n d hin
  rcases n with _ | m
  · exact absurd (Nat.lt_of_lt_of_le Nat.zero_lt_one hi) hin
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rcases Nat.lt_or_ge (j + 1) (m + 1) with hlt | hge
    · exact Twist.subsingleton_cohomology_succ_of_le R (m + 1) d (i := j) (by omega)
    · obtain rfl : j = m := by omega
      exact Twist.subsingleton_cohomology_top_of_neg_le R d (m := j) (by push_cast at hd; omega)

end NegLe

end ProjSpaceCech

theorem solution (R : Type u) [CommRing R] (n : ℕ) {d : ℤ} (hd : -(n : ℤ) ≤ d) {i : ℕ} (hi : 1 ≤ i) :
    Subsingleton (ProjSpaceCech.Twist.H R n d i) :=
  ProjSpaceCech.Twist.subsingleton_cohomology_of_neg_le' R n hd hi

end
end S_ProjSpaceCech_Twist_subsingleton_cohomology_of_neg_le
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ProjSpaceCech.Twist.subsingleton_cohomology_of_neg_le (R : Type u) [CommRing R] (n : ℕ) {d : ℤ} (hd : -(n : ℤ) ≤ d) {i : ℕ} (hi : 1 ≤ i) :
    Subsingleton (ProjSpaceCech.Twist.H R n d i) := by p2m_exact_reverting @_root_.FermatProofs.S_ProjSpaceCech_Twist_subsingleton_cohomology_of_neg_le.solution
end
section
namespace FermatProofs.CechVanishingShortExact

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

universe u

noncomputable section

open Finset Function MvPolynomial

namespace ProjSpaceCech
p2m_export "ProjSpaceCech" "Idx Idx.img GradedModule GradedModule.monMul GradedModule.monMul_add_apply GradedModule.monMul_mem_grade GradedModule.Frac GradedModule.Frac.supp_add GradedModule.sec GradedModule.sec.mk GradedModule.sec_mk_eq GradedModule.cochain GradedModule.d GradedModule.H GradedModule.Hom GradedModule.Hom.map_monMul GradedModule.Hom.secMap GradedModule.Hom.cochainMap GradedModule.Hom.cochainMap_comm GradedModule.Hom.cochainMapKer GradedModule.Presentation GradedModule.Presentation.kerIncl GradedModule.d_sq"
p2m_open "ProjSpaceCech"

section SES

variable {R : Type u} [CommRing R] {n : ℕ} {D : GradedModule R n}
variable (σ : GradedModule.Presentation D)

local notation "ιC" => GradedModule.Hom.cochainMap (GradedModule.Presentation.kerIncl σ)
local notation "πC" => GradedModule.Hom.cochainMap σ.hom

namespace GradedModule p2m_export "ProjSpaceCech.GradedModule" "monMul monMul_add_apply monMul_mem_grade Frac Frac.supp_add sec sec.mk sec_mk_eq cochain d H Hom Hom.map_monMul Hom.secMap Hom.cochainMap Hom.cochainMap_comm Hom.cochainMapKer Presentation Presentation.kerIncl mk grade d_sq" end GradedModule
p2m_open_scoped "ProjSpaceCech.GradedModule" in

theorem GradedModule.piC_surjective (i : ℕ) : Function.Surjective (πC i) := by
  intro f; classical
  have hk : ∀ s, ∃ g, GradedModule.Hom.secMap σ.hom (Idx.img n s) g = f s := by
    intro s; obtain ⟨x⟩ := f s
    obtain ⟨m', hm', hπ⟩ := σ.surj _ x.num x.hnum
    exact ⟨GradedModule.sec.mk _ _ ⟨x.denExp, x.hden, m', hm'⟩,
      (GradedModule.sec_mk_eq _ _).mpr ⟨0, fun _ _ => rfl, by simp [hπ]⟩⟩
  choose g hg using hk; exact ⟨g, funext hg⟩

p2m_open_scoped "ProjSpaceCech.GradedModule" in

theorem GradedModule.iotaC_injective (i : ℕ) : Function.Injective (ιC i) := by
  have hinj : ∀ I, Function.Injective
      (GradedModule.Hom.secMap (GradedModule.Presentation.kerIncl σ) I) := by
    intro I z₁ z₂
    obtain ⟨x⟩ := z₁; obtain ⟨y⟩ := z₂
    intro h
    obtain ⟨c, hc, heq⟩ := (GradedModule.sec_mk_eq σ.F I).mp h
    exact (GradedModule.sec_mk_eq σ.ker I).mpr ⟨c, hc, heq⟩
  intro f g hfg; funext s
  exact hinj _ (congrFun hfg s)

p2m_open_scoped "ProjSpaceCech.GradedModule" in

theorem GradedModule.altC_exact (i : ℕ) :
    LinearMap.ker (πC i) = LinearMap.range (ιC i) := by
  refine le_antisymm ?_ ?_
  · intro f hf; classical
    have hfs : ∀ s, ∃ g, GradedModule.Hom.secMap (GradedModule.Presentation.kerIncl σ) _ g = f s := by
      intro s
      obtain ⟨x, hx⟩ := Quotient.exists_rep (f s)
      have hfs0 : GradedModule.Hom.secMap σ.hom _ (f s) = 0 :=
        congrFun (LinearMap.mem_ker.mp hf) s
      rw [← hx] at hfs0
      obtain ⟨c, hc, heq⟩ := (GradedModule.sec_mk_eq D _).mp hfs0
      simp only [map_zero, add_zero] at heq
      have hK : GradedModule.monMul σ.F c x.num ∈ σ.K := by
        rw [LinearMap.mem_ker, GradedModule.Hom.map_monMul]; exact heq
      have hgr : GradedModule.monMul σ.F c x.num
          ∈ σ.F.grade (∑ j, ((c + x.denExp) j : ℤ)) := by
        have h := GradedModule.monMul_mem_grade σ.F c _ x.num x.hnum
        have hsum : (∑ j, (x.denExp j : ℤ)) + (∑ j, (c j : ℤ))
            = ∑ j, ((c + x.denExp) j : ℤ) := by
          simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]; ring
        rwa [hsum] at h
      refine ⟨GradedModule.sec.mk σ.ker _
        ⟨c + x.denExp, GradedModule.Frac.supp_add _ hc x.hden,
          GradedModule.monMul σ.F c x.num, ⟨hgr, hK⟩⟩, ?_⟩
      rw [← hx]
      refine (GradedModule.sec_mk_eq σ.F _).mpr ⟨0, fun _ _ => rfl, ?_⟩
      show GradedModule.monMul σ.F (0 + x.denExp) (GradedModule.monMul σ.F c x.num)
        = GradedModule.monMul σ.F (0 + (c + x.denExp)) x.num
      rw [zero_add, zero_add, ← GradedModule.monMul_add_apply, add_comm]
    choose g hg using hfs; exact ⟨g, funext hg⟩
  · rintro f ⟨g, rfl⟩
    refine LinearMap.mem_ker.mpr (funext fun s => ?_)
    obtain ⟨y, hy⟩ := Quotient.exists_rep (g s)
    show GradedModule.Hom.secMap σ.hom _
        (GradedModule.Hom.secMap (GradedModule.Presentation.kerIncl σ) _ (g s)) = 0
    rw [← hy]
    refine (GradedModule.sec_mk_eq D _).mpr ⟨0, fun _ _ => rfl, ?_⟩
    show GradedModule.monMul D 0 (σ.hom.toLinearMap y.num) = GradedModule.monMul D _ 0
    rw [LinearMap.mem_ker.mp y.hnum.2, map_zero, map_zero]

p2m_open_scoped "ProjSpaceCech.GradedModule" in

theorem GradedModule.snake_data (i : ℕ)
    (z : ↥(LinearMap.ker (GradedModule.d D i))) :
    ∃ (k₀ : ↥(LinearMap.ker (GradedModule.d σ.ker (i + 1))))
      (f₀ : GradedModule.cochain σ.F i),
        πC i f₀ = z.1 ∧ ιC (i + 1) k₀.1 = GradedModule.d σ.F i f₀ ∧
        ∀ f, πC i f = z.1 → ∃ h, ιC (i + 1) k₀.1
          = GradedModule.d σ.F i f + ιC (i + 1) (GradedModule.d σ.ker i h) := by
  obtain ⟨f₀, hf₀⟩ := GradedModule.piC_surjective σ i z.1
  have hdF : GradedModule.d σ.F i f₀ ∈ LinearMap.range (ιC (i + 1)) := by
    rw [← GradedModule.altC_exact]
    refine LinearMap.mem_ker.mpr ?_
    rw [← LinearMap.comp_apply, ← GradedModule.Hom.cochainMap_comm, LinearMap.comp_apply, hf₀]
    exact LinearMap.mem_ker.mp z.2
  obtain ⟨k₀, hk₀⟩ := hdF
  have hk₀c : k₀ ∈ LinearMap.ker (GradedModule.d σ.ker (i + 1)) := by
    refine LinearMap.mem_ker.mpr (GradedModule.iotaC_injective σ (i + 2) ?_)
    rw [← LinearMap.comp_apply, ← GradedModule.Hom.cochainMap_comm, LinearMap.comp_apply, hk₀,
      map_zero]
    exact LinearMap.congr_fun (GradedModule.d_sq σ.F i) f₀
  refine ⟨⟨k₀, hk₀c⟩, f₀, hf₀, hk₀, fun f hf => ?_⟩
  have hdiff : f₀ - f ∈ LinearMap.range (ιC i) := by
    rw [← GradedModule.altC_exact]
    exact LinearMap.mem_ker.mpr (by rw [map_sub, hf₀, hf, sub_self])
  obtain ⟨h, hh⟩ := hdiff
  refine ⟨h, ?_⟩
  rw [← LinearMap.comp_apply, ← GradedModule.Hom.cochainMap_comm, LinearMap.comp_apply, hh,
    map_sub, hk₀]
  abel

p2m_open_scoped "ProjSpaceCech.GradedModule" in

def GradedModule.delta0 (i : ℕ) :
    ↥(LinearMap.ker (GradedModule.d D i)) →ₗ[R] GradedModule.H σ.ker (i + 1) := by
  classical
  choose k₀ f₀ hf₀ hk₀ hany using GradedModule.snake_data σ i
  refine
    { toFun := fun z => Submodule.Quotient.mk (k₀ z)
      map_add' := fun z₁ z₂ => (Submodule.Quotient.eq _).mpr ?_
      map_smul' := fun r z => (Submodule.Quotient.eq _).mpr ?_ }
  · obtain ⟨h, hh⟩ := hany (z₁ + z₂) (f₀ z₁ + f₀ z₂) (by rw [map_add, hf₀, hf₀]; rfl)
    refine ⟨h, GradedModule.iotaC_injective σ (i + 1) ?_⟩
    simp only [Submodule.coe_subtype, AddSubgroupClass.coe_sub, AddSubmonoid.coe_add,
      Submodule.coe_toAddSubmonoid, map_sub, map_add]
    rw [hh, hk₀, hk₀, map_add]; abel
  · obtain ⟨h, hh⟩ := hany (r • z) (r • f₀ z) (by rw [map_smul, hf₀]; rfl)
    refine ⟨h, GradedModule.iotaC_injective σ (i + 1) ?_⟩
    simp only [Submodule.coe_subtype, AddSubgroupClass.coe_sub, SetLike.val_smul,
      map_sub, map_smul, RingHom.id_apply]
    rw [hh, hk₀, map_smul]; abel

p2m_open_scoped "ProjSpaceCech.GradedModule" in

theorem GradedModule.ker_delta0_le (i : ℕ) :
    LinearMap.ker (GradedModule.delta0 σ i)
      ≤ LinearMap.range (GradedModule.Hom.cochainMapKer σ.hom i) := by
  classical
  intro z hz

  simp only [GradedModule.delta0, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk] at hz

  obtain ⟨h', hh'⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  simp only [Submodule.coe_subtype] at hh'

  obtain ⟨f₀, hf₀, hk₀, _⟩ := Classical.choose_spec (GradedModule.snake_data σ i z)

  have hdF : GradedModule.d σ.F i (f₀ - ιC i h') = 0 := by
    have hchain := LinearMap.congr_fun
      (GradedModule.Hom.cochainMap_comm (GradedModule.Presentation.kerIncl σ) i) h'
    simp only [LinearMap.comp_apply] at hchain
    rw [map_sub, hchain, hh', hk₀, sub_self]

  refine ⟨⟨f₀ - ιC i h', LinearMap.mem_ker.mpr hdF⟩, Subtype.ext ?_⟩
  show πC i (f₀ - ιC i h') = z.1
  have hιker : πC i (ιC i h') = 0 :=
    LinearMap.mem_ker.mp (GradedModule.altC_exact σ i ▸ ⟨h', rfl⟩)
  rw [map_sub, hf₀, hιker, sub_zero]

p2m_open_scoped "ProjSpaceCech.GradedModule" in

theorem GradedModule.delta0_vanish_on_bdry (j : ℕ)
    (z : ↥(LinearMap.ker (GradedModule.d D (j + 1))))
    (hz : z.1 ∈ LinearMap.range (GradedModule.d D j)) :
    GradedModule.delta0 σ (j + 1) z = 0 := by
  classical
  obtain ⟨w, hw⟩ := hz
  obtain ⟨w', hw'⟩ := GradedModule.piC_surjective σ j w

  have hπf : πC (j + 1) (GradedModule.d σ.F j w') = z.1 := by
    rw [← LinearMap.comp_apply, ← GradedModule.Hom.cochainMap_comm, LinearMap.comp_apply, hw', hw]
  obtain ⟨_, _, _, hany⟩ :=
    Classical.choose_spec (GradedModule.snake_data σ (j + 1) z)
  obtain ⟨h, hh⟩ := hany _ hπf
  simp only [GradedModule.delta0, LinearMap.coe_mk, AddHom.coe_mk]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨h,
    GradedModule.iotaC_injective σ (j + 2) ?_⟩
  have hsq : (GradedModule.d σ.F (j + 1)) ((GradedModule.d σ.F j) w') = 0 := by
    have h0 := LinearMap.congr_fun (GradedModule.d_sq σ.F j) w'
    rwa [LinearMap.comp_apply, LinearMap.zero_apply] at h0
  simp only [Submodule.coe_subtype, hh, hsq, zero_add]

namespace GradedModule p2m_export "ProjSpaceCech.GradedModule" "monMul monMul_add_apply monMul_mem_grade Frac Frac.supp_add sec sec.mk sec_mk_eq cochain d H Hom Hom.map_monMul Hom.secMap Hom.cochainMap Hom.cochainMap_comm Hom.cochainMapKer Presentation Presentation.kerIncl mk grade d_sq" namespace Presentation p2m_export "ProjSpaceCech.GradedModule.Presentation" "F K ker kerIncl surj mk hom" end GradedModule.Presentation
p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation" in

theorem GradedModule.Presentation.subsingleton_cohomology_of_subsingleton_ker (i : ℕ)
    (hF : Subsingleton (GradedModule.H σ.F i))
    (hK : Subsingleton (GradedModule.H σ.ker (i + 1))) :
    Subsingleton (GradedModule.H D i) := by
  classical
  have hlift : ∀ z : ↥(LinearMap.ker (GradedModule.d D i)),
      ∃ y, GradedModule.Hom.cochainMapKer σ.hom i y = z := fun z =>
    GradedModule.ker_delta0_le σ i (LinearMap.mem_ker.mpr (@Subsingleton.elim _ hK _ _))
  rcases i with _ | j
  · change Subsingleton ↥(LinearMap.ker (GradedModule.d D 0))
    change Subsingleton ↥(LinearMap.ker (GradedModule.d σ.F 0)) at hF
    refine ⟨fun z₁ z₂ => ?_⟩
    obtain ⟨y₁, rfl⟩ := hlift z₁
    obtain ⟨y₂, rfl⟩ := hlift z₂
    rw [@Subsingleton.elim _ hF y₁ y₂]
  · dsimp only [GradedModule.H]
    dsimp only [GradedModule.H] at hF
    rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
    rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff'] at hF
    intro z
    obtain ⟨y, rfl⟩ := hlift z
    have hy := hF y
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hy ⊢
    obtain ⟨w, hw⟩ := hy
    refine ⟨GradedModule.Hom.cochainMap σ.hom j w, ?_⟩
    have hc := LinearMap.congr_fun (GradedModule.Hom.cochainMap_comm σ.hom j) w
    simp only [LinearMap.comp_apply, hw] at hc
    rw [hc]
    rfl

end SES

end ProjSpaceCech

theorem solution {R : Type u} [CommRing R] {n : ℕ} {D : ProjSpaceCech.GradedModule R n}
    (σ : ProjSpaceCech.GradedModule.Presentation D) (i : ℕ)
    (hF : Subsingleton (ProjSpaceCech.GradedModule.H σ.F i)) (hK : Subsingleton (ProjSpaceCech.GradedModule.H σ.ker (i + 1))) :
    Subsingleton (ProjSpaceCech.GradedModule.H D i) :=
  ProjSpaceCech.GradedModule.Presentation.subsingleton_cohomology_of_subsingleton_ker σ i hF hK

end
end CechVanishingShortExact
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ProjSpaceCech.GradedModule.Presentation.subsingleton_cohomology_of_shortExact {R : Type u} [CommRing R] {n : ℕ} {D : ProjSpaceCech.GradedModule R n}
    (σ : ProjSpaceCech.GradedModule.Presentation D) (i : ℕ)
    (hF : Subsingleton (ProjSpaceCech.GradedModule.H σ.F i)) (hK : Subsingleton (ProjSpaceCech.GradedModule.H σ.ker (i + 1))) :
    Subsingleton (ProjSpaceCech.GradedModule.H D i) := by p2m_exact_reverting @_root_.FermatProofs.CechVanishingShortExact.solution
end
section
namespace FermatProofs.S_ProjSpaceCech_GradedModule_subsingleton_cohomology_shift_of_isFG

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

universe u

noncomputable section

open Finset Function MvPolynomial

namespace ProjSpaceCech
p2m_export "ProjSpaceCech" "GradedModule GradedModule.sec GradedModule.H GradedModule.subsingleton_cohomology_of_lt GradedModule.freeGrade GradedModule.shift GradedModule.pi GradedModule.FD GradedModule.Hom GradedModule.Hom.secMap GradedModule.Hom.cochainMap GradedModule.Presentation GradedModule.IsFinitelyGeneratedGradedModule GradedModule.Presentation.F GradedModule.Presentation.ker Twist.subsingleton_cohomology_of_neg_le GradedModule.cohomologyMap_bijective_of_cochainMap_bijective GradedModule.nonempty_HEquiv_FD GradedModule.nonempty_HEquiv_pi GradedModule.Presentation.subsingleton_cohomology_of_shortExact GradedModule.Presentation.ker_isFG"
p2m_open "ProjSpaceCech"

section SerreVanishing

variable {R : Type u} [CommRing R] {n : ℕ}

namespace GradedModule p2m_export "ProjSpaceCech.GradedModule" "sec d H subsingleton_cohomology_of_lt freeGrade shift pi FD Hom Hom.secMap Hom.cochainMap Presentation IsFinitelyGeneratedGradedModule Presentation.F Presentation.ker M grade xMul_comm cohomologyMap_bijective_of_cochainMap_bijective nonempty_HEquiv_FD nonempty_HEquiv_pi Presentation.subsingleton_cohomology_of_shortExact Presentation.ker_isFG" end GradedModule
p2m_open_scoped "ProjSpaceCech.GradedModule" in

theorem GradedModule.subsingleton_H_pi_FD {ι : Type} [Fintype ι] (e : ι → ℤ) {i : ℕ} (hi : 1 ≤ i)
    (he : ∀ k, -(n : ℤ) ≤ e k) :
    Subsingleton (GradedModule.H (GradedModule.pi (fun k => GradedModule.FD R n (e k))) i) := by
  obtain ⟨epi⟩ := GradedModule.nonempty_HEquiv_pi (fun k => GradedModule.FD R n (e k)) i
  haveI : ∀ k, Subsingleton (GradedModule.H (GradedModule.FD R n (e k)) i) := fun k => by
    obtain ⟨eFD⟩ := GradedModule.nonempty_HEquiv_FD R n (e k) i
    haveI := Twist.subsingleton_cohomology_of_neg_le R n (he k) hi
    exact eFD.symm.toEquiv.subsingleton
  exact epi.toEquiv.subsingleton

variable {M : GradedModule R n}

namespace GradedModule p2m_export "ProjSpaceCech.GradedModule" "sec d H subsingleton_cohomology_of_lt freeGrade shift pi FD Hom Hom.secMap Hom.cochainMap Presentation IsFinitelyGeneratedGradedModule Presentation.F Presentation.ker M grade xMul_comm cohomologyMap_bijective_of_cochainMap_bijective nonempty_HEquiv_FD nonempty_HEquiv_pi Presentation.subsingleton_cohomology_of_shortExact Presentation.ker_isFG" namespace Presentation p2m_export "ProjSpaceCech.GradedModule.Presentation" "F K ker d₀ surj J hom subsingleton_cohomology_of_shortExact ker_isFG" end GradedModule.Presentation
namespace GradedModule.Presentation
p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation" in

private def _root_.ProjSpaceCech.GradedModule.Presentation.shiftP (σ : GradedModule.Presentation M) (d : ℤ) :
    GradedModule.Presentation (GradedModule.shift M d) where
  J := σ.J
  d₀ := fun k => σ.d₀ k + d
  hom :=
    { toLinearMap := σ.hom.toLinearMap
      mem_grade := fun c m hm => by
        change σ.hom.toLinearMap m ∈ M.grade (c + d)
        refine σ.hom.mem_grade (c + d) m ?_
        intro k hk
        have h := hm k hk
        change m k ∈ GradedModule.freeGrade R n (c + (σ.d₀ k + d)) at h
        change m k ∈ GradedModule.freeGrade R n (c + d + σ.d₀ k)
        rwa [show c + d + σ.d₀ k = c + (σ.d₀ k + d) by ring]
      xMul_comm := fun j => LinearMap.ext fun m => LinearMap.congr_fun (σ.hom.xMul_comm j) m }
  surj := fun c m hm => by
    obtain ⟨m', hm', h⟩ := σ.surj (c + d) m hm
    refine ⟨m', fun k hk => ?_, h⟩
    have h' := hm' k hk
    change m' k ∈ GradedModule.freeGrade R n (c + d + σ.d₀ k) at h'
    change m' k ∈ GradedModule.freeGrade R n (c + (σ.d₀ k + d))
    rwa [show c + (σ.d₀ k + d) = c + d + σ.d₀ k by ring]

end GradedModule.Presentation
p2m_export "ProjSpaceCech" "GradedModule.Presentation.shiftP"
namespace GradedModule.Presentation
p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation" in

private def _root_.ProjSpaceCech.GradedModule.Presentation.kerToShift (σ : GradedModule.Presentation M) (d : ℤ) :
    GradedModule.Hom (GradedModule.Presentation.ker (σ.shiftP d)) (GradedModule.shift σ.ker d) where
  toLinearMap := LinearMap.id
  mem_grade := fun c m hm => by
    refine ⟨fun k hk => ?_, hm.2⟩
    have h := hm.1 k hk
    change m k ∈ GradedModule.freeGrade R n (c + (σ.d₀ k + d)) at h
    change m k ∈ GradedModule.freeGrade R n (c + d + σ.d₀ k)
    rwa [show c + d + σ.d₀ k = c + (σ.d₀ k + d) by ring]
  xMul_comm := fun _ => rfl

end GradedModule.Presentation
p2m_export "ProjSpaceCech" "GradedModule.Presentation.kerToShift"
namespace GradedModule.Presentation
p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation" in
private def _root_.ProjSpaceCech.GradedModule.Presentation.shiftToKer (σ : GradedModule.Presentation M) (d : ℤ) :
    GradedModule.Hom (GradedModule.shift σ.ker d) (GradedModule.Presentation.ker (σ.shiftP d)) where
  toLinearMap := LinearMap.id
  mem_grade := fun c m hm => by
    refine ⟨fun k hk => ?_, hm.2⟩
    have h := hm.1 k hk
    change m k ∈ GradedModule.freeGrade R n (c + d + σ.d₀ k) at h
    change m k ∈ GradedModule.freeGrade R n (c + (σ.d₀ k + d))
    rwa [show c + (σ.d₀ k + d) = c + d + σ.d₀ k by ring]
  xMul_comm := fun _ => rfl

end GradedModule.Presentation
p2m_export "ProjSpaceCech" "GradedModule.Presentation.shiftToKer"
p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation" in
theorem GradedModule.Presentation.secMap_shiftToKer_kerToShift (σ : GradedModule.Presentation M) (d : ℤ)
    (I : Finset (Fin (n + 1))) (q : GradedModule.sec (GradedModule.Presentation.ker (σ.shiftP d)) I) :
    GradedModule.Hom.secMap (σ.shiftToKer d) I (GradedModule.Hom.secMap (σ.kerToShift d) I q) = q := by
  obtain ⟨x⟩ := q; rfl

p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation" in
theorem GradedModule.Presentation.secMap_kerToShift_shiftToKer (σ : GradedModule.Presentation M) (d : ℤ)
    (I : Finset (Fin (n + 1))) (q : GradedModule.sec (GradedModule.shift σ.ker d) I) :
    GradedModule.Hom.secMap (σ.kerToShift d) I (GradedModule.Hom.secMap (σ.shiftToKer d) I q) = q := by
  obtain ⟨x⟩ := q; rfl

p2m_open_scoped "ProjSpaceCech.GradedModule ProjSpaceCech.GradedModule.Presentation" in
theorem GradedModule.Presentation.cochainMap_kerToShift_bijective (σ : GradedModule.Presentation M) (d : ℤ)
    (i : ℕ) : Function.Bijective (GradedModule.Hom.cochainMap (σ.kerToShift d) i) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨GradedModule.Hom.cochainMap (σ.shiftToKer d) i, ?_, ?_⟩
  · intro f; funext s
    exact GradedModule.Presentation.secMap_shiftToKer_kerToShift σ d _ (f s)
  · intro f; funext s
    exact GradedModule.Presentation.secMap_kerToShift_shiftToKer σ d _ (f s)

p2m_open_scoped "ProjSpaceCech.GradedModule" in

theorem GradedModule.subsingleton_cohomology_shift_of_isFG' [IsNoetherianRing R]
    (M : GradedModule R n) (hM : GradedModule.IsFinitelyGeneratedGradedModule M) :
    ∃ d₀ : ℤ, ∀ d, d₀ ≤ d → ∀ i, 1 ≤ i →
      Subsingleton (GradedModule.H (GradedModule.shift M d) i) := by
  classical
  have main : ∀ i, 1 ≤ i → ∀ (M' : GradedModule R n), GradedModule.IsFinitelyGeneratedGradedModule M' →
      ∃ d₀ : ℤ, ∀ d, d₀ ≤ d → Subsingleton (GradedModule.H (GradedModule.shift M' d) i) := by
    intro i
    induction i using Nat.strong_decreasing_induction with
    | base =>
      refine ⟨n, fun m hm _ M' _ => ⟨0, fun d _ => ?_⟩⟩
      exact GradedModule.subsingleton_cohomology_of_lt (GradedModule.shift M' d) hm
    | step i IH =>
      intro hi M' hM'
      obtain ⟨σ⟩ := hM'
      obtain ⟨dK, hdK⟩ := IH (i + 1) (Nat.lt_succ_self i) (by omega) σ.ker
        (GradedModule.Presentation.ker_isFG σ)
      refine ⟨max (-(n : ℤ) + ∑ k, |σ.d₀ k|) dK, fun d hd => ?_⟩
      have hdF : ∀ k, -(n : ℤ) ≤ σ.d₀ k + d := fun k => by
        have h1 : |σ.d₀ k| ≤ ∑ j, |σ.d₀ j| :=
          Finset.single_le_sum (f := fun j => |σ.d₀ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
        have h2 : -σ.d₀ k ≤ |σ.d₀ k| := neg_le_abs _
        have h3 := le_of_max_le_left hd
        linarith
      have hF : Subsingleton (GradedModule.H (GradedModule.Presentation.F (σ.shiftP d)) i) :=
        GradedModule.subsingleton_H_pi_FD (fun k => σ.d₀ k + d) hi hdF
      have hK : Subsingleton
          (GradedModule.H (GradedModule.Presentation.ker (σ.shiftP d)) (i + 1)) := by
        haveI := hdK d (le_of_max_le_right hd)
        exact (GradedModule.cohomologyMap_bijective_of_cochainMap_bijective (σ.kerToShift d)
          (GradedModule.Presentation.cochainMap_kerToShift_bijective σ d) (i + 1)).1.subsingleton
      exact GradedModule.Presentation.subsingleton_cohomology_of_shortExact (σ.shiftP d) i hF hK
  have hall : ∀ i, ∃ d₀ : ℤ, ∀ d, d₀ ≤ d → 1 ≤ i →
      Subsingleton (GradedModule.H (GradedModule.shift M d) i) := by
    intro i
    by_cases hi : 1 ≤ i
    · obtain ⟨d₀, h⟩ := main i hi M hM
      exact ⟨d₀, fun d hd _ => h d hd⟩
    · exact ⟨0, fun d _ h => absurd h hi⟩
  choose f hf using hall
  refine ⟨∑ i ∈ Finset.range (n + 1), |f i|, fun d hd i hi => ?_⟩
  by_cases hin : n < i
  · exact GradedModule.subsingleton_cohomology_of_lt (GradedModule.shift M d) hin
  · refine hf i d ?_ hi
    have h1 : |f i| ≤ ∑ j ∈ Finset.range (n + 1), |f j| :=
      Finset.single_le_sum (f := fun j => |f j|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have h2 : f i ≤ |f i| := le_abs_self _
    linarith

end SerreVanishing

end ProjSpaceCech

theorem solution {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    (M : ProjSpaceCech.GradedModule R n) (hM : ProjSpaceCech.GradedModule.IsFinitelyGeneratedGradedModule M) :
    ∃ d₀ : ℤ, ∀ d, d₀ ≤ d → ∀ i, 1 ≤ i → Subsingleton (ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.shift M d) i) :=
  ProjSpaceCech.GradedModule.subsingleton_cohomology_shift_of_isFG' M hM

end
end S_ProjSpaceCech_GradedModule_subsingleton_cohomology_shift_of_isFG
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ProjSpaceCech.GradedModule.subsingleton_cohomology_shift_of_isFG {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    (M : ProjSpaceCech.GradedModule R n) (hM : ProjSpaceCech.GradedModule.IsFinitelyGeneratedGradedModule M) :
    ∃ d₀ : ℤ, ∀ d, d₀ ≤ d → ∀ i, 1 ≤ i → Subsingleton (ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.shift M d) i) := by p2m_exact_reverting @_root_.FermatProofs.S_ProjSpaceCech_GradedModule_subsingleton_cohomology_shift_of_isFG.solution
end
