import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModules.RationalLowestVector
import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.QuotientFibres
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowestWeightTensorModel
open ArtinGalois.Fam ArtinGaloisProofs.NormalizedDiagonalPreservesLattice ArtinGaloisProofs.CoefficientTransportOperators
variable {L : Type} [Field L] [CharZero L] {n m0 m : ℕ}

def app (m : ℕ) (d : Fin m0 → Fin n) (l : Fin n) : Fin (m0 + m) → Fin n :=
  fun q => if h : q.val < m0 then d ⟨q.val, h⟩ else l

def hd (K : Fin (m0 + m) → Fin n) : Fin m0 → Fin n := fun i => K (Fin.castAdd m i)

def LastEntriesEq (l : Fin n) (K : Fin (m0 + m) → Fin n) : Prop := ∀ j : Fin m, K (Fin.natAdd m0 j) = l

lemma hd_app_eq (d : Fin m0 → Fin n) (l : Fin n) : hd (app m d l) = d := by
  funext i; simp [hd, app]

lemma Tl_app_self (d : Fin m0 → Fin n) (l : Fin n) : LastEntriesEq l (app m d l) := by
  intro j; simp [app]

lemma append_init_of_lastEntriesEq {l : Fin n} {K : Fin (m0 + m) → Fin n} (h : LastEntriesEq l K) : app m (hd K) l = K := by
  funext q
  by_cases hq : q.val < m0
  · simp only [app, dif_pos hq, hd]; rfl
  · simp only [app, dif_neg hq]
    have := h ⟨q.val - m0, by have := q.isLt; omega⟩
    rw [← this]; congr 1; ext; simp; omega

lemma app_eq_iff (d : Fin m0 → Fin n) (l : Fin n) (K : Fin (m0 + m) → Fin n) :
    K = app m d l ↔ LastEntriesEq l K ∧ hd K = d := by
  constructor
  · rintro rfl; exact ⟨Tl_app_self d l, hd_app_eq d l⟩
  · rintro ⟨h1, rfl⟩; exact (append_init_of_lastEntriesEq h1).symm

variable (L m)
def X (l : Fin n) : TensorPowerDetModel L n m0 →ₗ[L] TensorPowerDetModel L n (m0 + m) := ∑ d, (co d).smulRight (StandardTensor (app m d l))
variable {L m}

lemma co_X (l : Fin n) (y : TensorPowerDetModel L n m0) (K : Fin (m0 + m) → Fin n) :
    co K (X L m l y) = if LastEntriesEq l K then co (hd K) y else 0 := by
  simp only [X, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul, co_Et, smul_eq_mul]
  simp only [app_eq_iff, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single (hd K)]
    · simp [h]
    · intro d _ hd'; simp [h, Ne.symm hd']
    · simp
  · simp [h]

lemma X_ne (l : Fin n) {y : TensorPowerDetModel L n m0} (hy : y ≠ 0) : X L m l y ≠ 0 := by
  intro h
  apply hy
  refine ext_co fun d => ?_
  have := co_X (m := m) l y (app m d l)
  rw [h, map_zero, if_pos (Tl_app_self d l), hd_app_eq] at this
  rw [← this, map_zero]

lemma Rt_X_of_Rt (l : Fin n) {y : TensorPowerDetModel L n m0} (hy : HasRationalCoords y) : HasRationalCoords (X L m l y) := by
  intro K; rw [co_X]; split_ifs
  · exact hy _
  · exact zero_mem _

lemma sum_ite_lastEntriesEq (l : Fin n) (F : (Fin (m0 + m) → Fin n) → L) :
    ∑ K, (if LastEntriesEq l K then F K else 0) = ∑ d : Fin m0 → Fin n, F (app m d l) := by
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun K : Fin (m0 + m) → Fin n => LastEntriesEq l K) = Finset.univ.image (fun d => app m d l) := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨hd K, append_init_of_lastEntriesEq h⟩
    · rintro ⟨d, -, rfl⟩; exact Tl_app_self d l
  rw [this, Finset.sum_image]
  intro d1 _ d2 _ e
  have := congrArg hd e
  rwa [hd_app_eq, hd_app_eq] at this

lemma tensorPowerDetRep_append_lowerTriangular (l : Fin n) (hl : ∀ i, i ≤ l) (k : ℕ) (b : GL (Fin n) L) (hb : ∀ i j, i < j → b.val i j = 0)
    (y : TensorPowerDetModel L n m0) :
    tensorPowerDetRep L n (m0 + m) k b (X L m l y) = (b.val l l ^ m) • X L m l (tensorPowerDetRep L n m0 k b y) := by
  refine ext_co fun K => ?_
  rw [co_rep, map_smul, smul_eq_mul, co_X]
  simp only [co_X, mul_ite, mul_zero]
  rw [sum_ite_lastEntriesEq]
  have hsplit : ∀ d : Fin m0 → Fin n, (∏ q, b.val (K q) (app m d l q)) =
      (∏ i, b.val (hd K i) (d i)) * ∏ j : Fin m, b.val (K (Fin.natAdd m0 j)) l := by
    intro d
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [app, hd]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [app]
  simp only [hsplit, hd_app_eq]
  split_ifs with hT
  · have hp : (∏ j : Fin m, b.val (K (Fin.natAdd m0 j)) l) = b.val l l ^ m := by
      have e : ∀ j : Fin m, b.val (K (Fin.natAdd m0 j)) l = b.val l l := fun j => by rw [hT j]
      rw [Finset.prod_congr rfl fun j _ => e j, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [co_rep]
    simp only [hp]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  · have hp : (∏ j : Fin m, b.val (K (Fin.natAdd m0 j)) l) = 0 := by
      simp only [LastEntriesEq, not_forall] at hT
      obtain ⟨j, hj⟩ := hT
      refine Finset.prod_eq_zero (Finset.mem_univ j) (hb _ _ (lt_of_le_of_ne (hl _) hj))
    simp [hp]

end ArtinGaloisProofs.LowestWeightTensorModel
