import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.SphericalInvariance
import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.ScalingConjugation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CasselmanShalikaKirillovPairing
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF}

theorem ev_of_det {n : ℕ} (f : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) (h : M.det ≠ 0) :
    LocalCorrespondence.ev f M = f (Matrix.GeneralLinearGroup.mkOfDetNeZero M h) := dif_pos h

theorem snoc_pow {m : ℕ} (ϖ : x.Kˣ) (a : Fin m → ℤ) :
    (Fin.snoc (α := fun _ => x.K) (fun i => ((ϖ ^ a i : x.Kˣ) : x.K)) 1 : Fin (m + 1) → x.K) =
      fun i => ((ϖ ^ (Fin.snoc (α := fun _ => ℤ) a 0 : Fin (m + 1) → ℤ) i : x.Kˣ) : x.K) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem ev_f_diag {m : ℕ} (W : x.G (m + 1) → ℂ) (ϖ : x.Kˣ) (a : Fin m → ℤ) :
    LocalCorrespondence.ev (fun h : x.G m => LocalCorrespondence.ev W (QL.d1 h.val) * conj (LocalCorrespondence.ev W (QL.d1 h.val)))
        (diagonal fun i => ((ϖ ^ a i : x.Kˣ) : x.K)) =
      LocalCorrespondence.ev W (diagonal fun i => ((ϖ ^ (Fin.snoc (α := fun _ => ℤ) a 0 : Fin (m + 1) → ℤ) i : x.Kˣ) : x.K)) *
        conj (LocalCorrespondence.ev W (diagonal fun i => ((ϖ ^ (Fin.snoc (α := fun _ => ℤ) a 0 : Fin (m + 1) → ℤ) i : x.Kˣ) : x.K))) := by
  have hdet : (diagonal fun i => ((ϖ ^ a i : x.Kˣ) : x.K)).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _
  rw [ev_of_det _ _ hdet]
  show LocalCorrespondence.ev W (QL.d1 (diagonal fun i => ((ϖ ^ a i : x.Kˣ) : x.K))) *
    conj (LocalCorrespondence.ev W (QL.d1 (diagonal fun i => ((ϖ ^ a i : x.Kˣ) : x.K)))) = _
  rw [d1_diag, snoc_pow]

theorem exp_eq (m : ℕ) (l : Fin (m + 1) → ℕ) (hl : l (Fin.last m) = 0) :
    (∑ i : Fin m, (((m : ℝ) - 1 - 2 * ((i : ℕ) : ℝ)) * (l i.castSucc : ℝ))) -
      ∑ i : Fin (m + 1), (((m : ℝ) + 1 - 1 - 2 * ((i : ℕ) : ℝ)) * (l i : ℝ)) = -(∑ i : Fin (m + 1), (l i : ℝ)) := by
  rw [Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) => (((m : ℝ) + 1 - 1 - 2 * ((i : ℕ) : ℝ)) * (l i : ℝ))),
    Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) => (l i : ℝ))]
  simp only [Fin.val_castSucc, hl, Nat.cast_zero, mul_zero, add_zero]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem q_pos : (0 : ℝ) < x.q :=
  Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

theorem weight {m : ℕ} (l : Fin (m + 1) → ℕ) (hl : l (Fin.last m) = 0) :
    (∏ i : Fin m, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * (l i.castSucc : ℤ))) *
      (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.borelModulusSqrt x (fun i => (l i : ℤ)) * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.borelModulusSqrt x (fun i => (l i : ℤ))) =
      ((x.q : ℂ)⁻¹) ^ (∑ i, l i) := by
  have hQ : (0 : ℝ) < x.q := q_pos
  have h1 : ∀ k : ℤ, (x.q : ℂ) ^ k = (((x.q : ℝ) ^ (k : ℝ) : ℝ) : ℂ) := fun k => by
    rw [Real.rpow_intCast, Complex.ofReal_zpow, Complex.ofReal_natCast]
  simp only [h1, ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.borelModulusSqrt]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_sum_of_pos hQ,
    ← Real.rpow_add hQ, ← Real.rpow_add hQ]
  have h2 : ((x.q : ℂ)⁻¹) ^ (∑ i, l i) = (((x.q : ℝ) ^ (-((∑ i, l i : ℕ) : ℝ)) : ℝ) : ℂ) := by
    rw [Real.rpow_neg hQ.le, Real.rpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, inv_pow]
  rw [h2]
  congr 2
  have := exp_eq m l hl
  push_cast at this ⊢
  linarith

theorem conj_borelModulusSqrt {N : ℕ} (l : Fin N → ℤ) : conj (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.borelModulusSqrt x l) = ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.borelModulusSqrt x l := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.borelModulusSqrt
  exact Complex.conj_ofReal _

theorem tsum_main {m : ℕ} (D : LocalCorrespondence.Ms x) (W : x.G (m + 1) → ℂ) (β : Fin (m + 1) → ℂ)
    (hval : ∀ l : Fin (m + 1) → ℤ, LocalCorrespondence.ev W (diagonal fun i => ((D.ϖ ^ l i : x.Kˣ) : x.K)) =
      if Antitone l then ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.borelModulusSqrt x l * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur l β else 0) :
    (∑' a : Fin m → ℤ, (∏ i, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)) *
      LocalCorrespondence.ev (fun h : x.G m => LocalCorrespondence.ev W (QL.d1 h.val) * conj (LocalCorrespondence.ev W (QL.d1 h.val)))
        (diagonal fun i => ((D.ϖ ^ a i : x.Kˣ) : x.K))) =
    ∑' l : {l : Fin (m + 1) → ℕ // Antitone l ∧ l (Fin.last m) = 0},
      ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur (fun i => (l.1 i : ℤ)) β *
        ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur (fun i => (l.1 i : ℤ)) (fun j => (x.q : ℂ)⁻¹ * conj (β j)) := by
  let g : {l : Fin (m + 1) → ℕ // Antitone l ∧ l (Fin.last m) = 0} → (Fin m → ℤ) :=
    fun l i => (l.1 i.castSucc : ℤ)
  have hsn : ∀ l : {l : Fin (m + 1) → ℕ // Antitone l ∧ l (Fin.last m) = 0},
      (Fin.snoc (α := fun _ => ℤ) (g l) 0 : Fin (m + 1) → ℤ) = fun i => (l.1 i : ℤ) := by
    intro l
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [g, l.2.2]
  have hanti : ∀ l : {l : Fin (m + 1) → ℕ // Antitone l ∧ l (Fin.last m) = 0},
      Antitone (fun i => (l.1 i : ℤ)) := fun l i j hij => Nat.cast_le.2 (l.2.1 hij)
  have hg : Function.Injective g := by
    intro l1 l2 h
    apply Subtype.ext
    have := congrArg (fun a => (Fin.snoc (α := fun _ => ℤ) a 0 : Fin (m + 1) → ℤ)) h
    simp only [hsn] at this
    funext i
    exact_mod_cast congrFun this i
  have hsupp : Function.support (fun a : Fin m → ℤ => (∏ i, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)) *
      LocalCorrespondence.ev (fun h : x.G m => LocalCorrespondence.ev W (QL.d1 h.val) * conj (LocalCorrespondence.ev W (QL.d1 h.val)))
        (diagonal fun i => ((D.ϖ ^ a i : x.Kˣ) : x.K))) ⊆ Set.range g := by
    intro a ha
    rw [Function.mem_support, ev_f_diag, hval] at ha
    split_ifs at ha with hA
    · have hb0 : ∀ i : Fin m, 0 ≤ a i := fun i => by
        have := hA (Fin.le_last i.castSucc)
        simpa using this
      refine ⟨⟨fun j => ((Fin.snoc (α := fun _ => ℤ) a 0 : Fin (m + 1) → ℤ) j).toNat,
        fun i j hij => Int.toNat_le_toNat (hA hij), by simp⟩, ?_⟩
      funext i
      simp [g, Int.toNat_of_nonneg (hb0 i)]
    · simp at ha
  rw [← hg.tsum_eq hsupp]
  refine tsum_congr fun l => ?_
  rw [ev_f_diag, hsn, hval, if_pos (hanti l), map_mul, conj_borelModulusSqrt, schur_conj _ l.2.2, schur_smul _ l.2.2,
    ← weight l.1 l.2.2]
  simp only [g]
  ring

theorem list_exists {m : ℕ} (α : Multiset ℂ) (hc : α.card = m + 1) :
    ∃ β : Fin (m + 1) → ℂ, Finset.univ.val.map β = α := by
  refine ⟨fun i => α.toList.get ⟨i, by rw [Multiset.length_toList, hc]; exact i.isLt⟩, ?_⟩
  conv_rhs => rw [← Multiset.coe_toList α]
  rw [Fin.univ_val_map]
  congr 1
  apply List.ext_get (by simp [hc])
  intro n h1 h2
  simp only [List.get_eq_getElem, List.getElem_ofFn]

end ArtinGaloisProofs.CasselmanShalikaKirillovPairing
