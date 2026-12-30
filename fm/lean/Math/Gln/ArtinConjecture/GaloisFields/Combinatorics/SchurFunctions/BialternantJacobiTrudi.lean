import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.JacobiTrudi
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.AsaiPeriodHypotheses
set_option autoImplicit false
open Matrix MvPolynomial Filter Topology
noncomputable section
namespace ArtinGaloisProofs.CasselmanShalikaJacobiTrudi
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces

def jt {N : ℕ} (l : Fin N → ℕ) : MvPolynomial (Fin N) ℤ :=
  (Matrix.of fun i j : Fin N =>
    if 0 ≤ (l i : ℤ) - (i : ℕ) + (j : ℕ) then hsymm (Fin N) ℤ ((l i : ℤ) - (i : ℕ) + (j : ℕ)).toNat else 0).det

theorem aeval_hsymm {N : ℕ} (y : Fin N → ℂ) (k : ℕ) : aeval y (hsymm (Fin N) ℤ k) = WhittakerFunctionals.CompleteHomogeneousEval y k := by
  simp [hsymm, WhittakerFunctionals.CompleteHomogeneousEval, map_multiset_prod, Multiset.map_map]

theorem aeval_jacobiTrudi {N : ℕ} (l : Fin N → ℕ) (y : Fin N → ℂ) :
    aeval y (jt l) = (Matrix.of fun i j : Fin N => SymplecticTransfer.hc y ((l i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  rw [jt, AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, WhittakerFunctionals.hc_eq]
  split_ifs <;> simp [aeval_hsymm]

theorem aeval_alt {N : ℕ} (e : Fin N → ℕ) (y : Fin N → ℂ) : aeval y (alt e) = WhittakerFunctionals.alt (fun i => (e i : ℤ)) y := by
  rw [alt, AlgHom.map_det, WhittakerFunctionals.alt]
  congr 1
  ext i j
  simp [zpow_natCast]

theorem eval_map_int {N : ℕ} (p : MvPolynomial (Fin N) ℤ) (y : Fin N → ℂ) :
    eval y (map (Int.castRingHom ℂ) p) = aeval y p := by
  rw [eval_map, aeval_def, algebraMap_int_eq]

theorem lastEntry_eq_lowest {N : ℕ} (l : Fin N → ℤ) : SymplecticTransfer.lastZ l = lo l := by
  rcases N with _ | n
  · simp [SymplecticTransfer.lastZ, lo, dotProduct]
  · rw [SymplecticTransfer.lastZ, dotProduct, Finset.sum_eq_single (Fin.last n)]
    · simp [SymplecticTransfer.eA, lo, Fin.last]
    · intro b _ hb
      rw [SymplecticTransfer.eA, if_neg (fun e => hb (Fin.ext (by simp; omega))), zero_mul]
    · simp

theorem key_pt {N : ℕ} (l : Fin N → ℕ) (hl : Antitone l) (h0 : ∀ i : Fin N, (i : ℕ) + 1 = N → l i = 0)
    {y : Fin N → ℂ} (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0) :
    aeval y (alt fun i : Fin N => l i + (N - 1 - (i : ℕ))) =
      aeval y (jt l) * aeval y (alt fun i : Fin N => N - 1 - (i : ℕ)) := by
  obtain ⟨-, h⟩ := WhittakerFunctionals.schur_alt hy hy0
  have hμ : Antitone fun i => (l i : ℤ) := fun i j hij => by show (l j : ℤ) ≤ l i; exact_mod_cast hl hij
  have e := h _ hμ
  have hz : SymplecticTransfer.lastZ (fun i => (l i : ℤ)) = 0 := by
    rw [SymplecticTransfer.lastZ, dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [SymplecticTransfer.eA]
    split_ifs with hi
    · simp [h0 i hi]
    · simp
  rw [SymplecticTransfer.schur, hz, zpow_zero, one_mul] at e
  rw [aeval_alt, aeval_alt, aeval_jacobiTrudi]
  have c1 : (fun i : Fin N => ((l i + (N - 1 - (i : ℕ)) : ℕ) : ℤ)) = fun i => (l i : ℤ) + ((N : ℤ) - 1 - (i : ℕ)) := by
    funext i; have := i.2; omega
  have c2 : (fun i : Fin N => ((N - 1 - (i : ℕ) : ℕ) : ℤ)) = fun i : Fin N => (N : ℤ) - 1 - ((i : ℕ) : ℤ) := by
    funext i; have := i.2; omega
  rw [c1, c2, ← e]
  congr 2

theorem ev_ne (a b : ℂ) (hb : b ≠ 0) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), a + t * b ≠ 0 := by
  by_cases ha : a = 0
  · subst ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using mul_ne_zero ht hb
  · have hc : Continuous fun t : ℂ => a + t * b := by fun_prop
    have := hc.tendsto 0
    simp only [zero_mul, add_zero] at this
    exact (this.eventually_ne ha).filter_mono nhdsWithin_le_nhds

theorem dense_good (N : ℕ) : Dense {y : Fin N → ℂ | Function.Injective y ∧ ∀ i, y i ≠ 0} := by
  intro y
  let u : ℂ → Fin N → ℂ := fun t i => y i + t * (((i : ℕ) : ℂ) + 1)
  have hc : Continuous u := by fun_prop
  have tt : Tendsto u (𝓝[≠] 0) (𝓝 y) := by
    have := hc.tendsto 0
    have e : u 0 = y := by funext i; simp [u]
    rw [e] at this
    exact this.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto tt
  have e1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i, u t i ≠ 0 :=
    eventually_all.2 fun i => ev_ne (y i) _ (Nat.cast_add_one_ne_zero _)
  have e2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ p : Fin N × Fin N, p.1 ≠ p.2 → u t p.1 ≠ u t p.2 := by
    refine eventually_all.2 fun p => ?_
    by_cases hp : p.1 = p.2
    · exact Eventually.of_forall fun _ h => (h hp).elim
    have hb : (((p.1 : ℕ) : ℂ) + 1) - (((p.2 : ℕ) : ℂ) + 1) ≠ 0 := by
      intro h
      apply hp
      ext
      have : ((p.1 : ℕ) : ℂ) = ((p.2 : ℕ) : ℂ) := by linear_combination h
      exact_mod_cast this
    filter_upwards [ev_ne (y p.1 - y p.2) _ hb] with t ht _ e
    apply ht
    simp only [u] at e
    linear_combination e
  filter_upwards [e1, e2] with t h1 h2
  exact ⟨fun i j e => by_contra fun hij => h2 (i, j) hij e, h1⟩

theorem key_poly {N : ℕ} (l : Fin N → ℕ) (hl : Antitone l) (h0 : ∀ i : Fin N, (i : ℕ) + 1 = N → l i = 0) :
    alt (fun i : Fin N => l i + (N - 1 - (i : ℕ))) = jt l * alt (fun i : Fin N => N - 1 - (i : ℕ)) := by
  apply MvPolynomial.map_injective (Int.castRingHom ℂ) (Int.castRingHom ℂ).injective_int
  rw [map_mul]
  apply MvPolynomial.funext
  intro y
  have hf : Continuous fun y : Fin N → ℂ => eval y (map (Int.castRingHom ℂ) (alt fun i : Fin N => l i + (N - 1 - (i : ℕ)))) :=
    continuous_eval _
  have hg : Continuous fun y : Fin N → ℂ => eval y (map (Int.castRingHom ℂ) (jt l) *
      map (Int.castRingHom ℂ) (alt fun i : Fin N => N - 1 - (i : ℕ))) := continuous_eval _
  refine congrFun (Continuous.ext_on (dense_good N) hf hg fun z hz => ?_) y
  simp only [map_mul, eval_map_int]
  exact key_pt l hl h0 hz.1 hz.2

theorem alt_delta_ne (N : ℕ) : alt (fun i : Fin N => N - 1 - (i : ℕ)) ≠ 0 := by
  intro h
  let y : Fin N → ℂ := fun i => ((i : ℕ) : ℂ) + 1
  have hy : Function.Injective y := fun i j e => by
    ext
    have : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := by simpa [y] using e
    exact_mod_cast this
  have hy0 : ∀ i, y i ≠ 0 := fun i => Nat.cast_add_one_ne_zero _
  apply (WhittakerFunctionals.schur_alt hy hy0).1
  have := congrArg (aeval y) h
  rw [aeval_alt, map_zero] at this
  rw [← this]
  congr 1
  funext i
  have := i.2
  omega

theorem schurPolynomial_eq_jacobiTrudi {N : ℕ} (l : Fin N → ℕ) (hl : Antitone l) (h0 : ∀ i : Fin N, (i : ℕ) + 1 = N → l i = 0) :
    sP l = jt l := by
  have h : ∃ P, alt (fun i : Fin N => l i + (N - 1 - i.val)) = P * alt (fun i : Fin N => N - 1 - i.val) :=
    ⟨jt l, key_poly l hl h0⟩
  rw [sP, dif_pos h]
  exact mul_right_cancel₀ (alt_delta_ne N) (h.choose_spec.symm.trans (key_poly l hl h0))

theorem schur_eq {N : ℕ} (l : Fin N → ℤ) (hl : Antitone l) (α : Fin N → ℂ) : schur l α = SymplecticTransfer.schur l α := by
  have hle : ∀ i, lo l ≤ l i := fun i => by rw [← lastEntry_eq_lowest]; exact WhittakerFunctionals.lastEntry_le_of_antitone hl i
  have hA : Antitone fun i => (l i - lo l).toNat := fun i j hij => Int.toNat_le_toNat (by linarith [hl hij])
  have h0 : ∀ i : Fin N, (i : ℕ) + 1 = N → (l i - lo l).toNat = 0 := fun i hi => by
    have : lo l = l i := by
      rw [lo, dif_pos (by omega)]
      congr 1
      ext
      simp
      omega
    rw [this, sub_self]
    rfl
  rw [schur, schurPolynomial_eq_jacobiTrudi _ hA h0, aeval_jacobiTrudi, SymplecticTransfer.schur, lastEntry_eq_lowest]
  congr 2
  ext i j
  simp only [Matrix.of_apply]
  rw [Int.toNat_of_nonneg (by linarith [hle i])]

end ArtinGaloisProofs.CasselmanShalikaJacobiTrudi
