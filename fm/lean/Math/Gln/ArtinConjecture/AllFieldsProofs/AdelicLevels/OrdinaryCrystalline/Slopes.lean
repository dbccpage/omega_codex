import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.OrdinaryCrystalline.Triangularity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open DworkFamily.St ArtinGalois.Data
namespace ArtinAllFieldsProofs.SlopesEqualWeights

theorem first_le {n : ℕ} (y : Fin n → ℝ) (hy : Monotone y) (S : Finset (Fin n)) (i : ℕ) (hS : S.card = i) (hi : i ≤ n) :
    ∑ k : Fin i, y (Fin.castLE hi k) ≤ ∑ a ∈ S, y a := by
  have e : ∑ a ∈ S, y a = ∑ k : Fin i, y (S.orderEmbOfFin hS k) := by
    conv_lhs => rw [← S.image_orderEmbOfFin_univ hS]
    rw [Finset.sum_image fun a _ b _ h => (S.orderEmbOfFin hS).injective h]
  rw [e]
  refine Finset.sum_le_sum fun k _ => hy ?_
  have h : ∀ (j : ℕ) (hj : j < i), j ≤ (S.orderEmbOfFin hS ⟨j, hj⟩ : ℕ) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hlt : (⟨j, by omega⟩ : Fin i) < ⟨j + 1, hj⟩ := by simp [Fin.lt_def]
      have h1 : (S.orderEmbOfFin hS ⟨j, by omega⟩ : ℕ) < (S.orderEmbOfFin hS ⟨j + 1, hj⟩ : ℕ) :=
        (S.orderEmbOfFin hS).strictMono hlt
      have h2 := ih (by omega)
      omega
  exact h k.1 k.2

theorem mem_of_sums {n : ℕ} (x : Fin n → ℝ) (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hge : ∀ i, 0 < i → i < n → ∀ S : Finset (Fin n), S.card = i → 0 ≤ (∑ a ∈ S, x a) + c i)
    (hex : ∀ i, 0 < i → i < n → ∃ S : Finset (Fin n), S.card = i ∧ (∑ a ∈ S, x a) + c i = 0)
    (j : ℕ) (hj : j + 1 < n) : c j - c (j + 1) ∈ (Finset.univ : Finset (Fin n)).val.map x := by
  let σ := Tuple.sort x
  have hy : Monotone (x ∘ σ) := Tuple.monotone_sort x
  have P : ∀ i (hi : i < n), ∑ k : Fin i, (x ∘ σ) (Fin.castLE hi.le k) = -c i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simp [hc0]
    · obtain ⟨S, hS, hS0⟩ := hex i h0 hi
      have l1 := first_le (x ∘ σ) hy (S.map σ.symm.toEmbedding) i (by rw [Finset.card_map, hS]) hi.le
      simp only [Finset.sum_map, Equiv.coe_toEmbedding, Function.comp_apply, Equiv.apply_symm_apply] at l1
      have l2 := hge i h0 hi (Finset.univ.map ((Fin.castLEEmb hi.le).trans σ.toEmbedding)) (by simp)
      simp only [Finset.sum_map, Function.Embedding.trans_apply, Fin.castLEEmb_apply, Equiv.coe_toEmbedding] at l2
      simp only [Function.comp_apply]
      linarith
  have h1 := P (j + 1) hj
  rw [Fin.sum_univ_castSucc] at h1
  have h2 := P j (by omega)
  have h3 : (x ∘ σ) (Fin.castLE hj.le (Fin.last j)) = c j - c (j + 1) := by
    simp only [Fin.castLE_castSucc] at h1
    linarith
  rw [← h3]
  exact Multiset.mem_map_of_mem _ (Finset.mem_univ (σ _))

variable {p : ℕ} [Fact p.Prime]

theorem slopes_mem (b κ : ℕ) (hκ : 0 < κ) (hev : 2 ∣ κ) {H : Subgroup (Γ p)} (U : LocalGaloisMatrixFunction p (2 * b + 1)) (hcr : IsCrystallineRep H U)
    (hHT : ∀ τ, HasHodgeTateWeightMultiset H U τ (stepWeights b κ)) (hb : ∀ i, 0 < i → i < 2 * b + 1 → Break H U κ i)
    {s : Multiset ℝ} (hs : Slopes H U s) (a : ℕ) (ha : 0 < a) (ha' : a < 2 * b + 1) :
    ((-((κ : ℤ) * ((a : ℤ) - b)) : ℤ) : ℝ) ∈ s := by
  classical
  obtain ⟨r, hr⟩ := ArtinGalois.AutomorphyLiftingGlobalData.potCrystallineHasWeilDeligne_holds p _ H H U hcr.1 le_rfl hcr
  obtain ⟨γ, hγ, f, hf, hdeg⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open hcr.1.1
  obtain ⟨d, hd, -⟩ := ArtinGaloisProofs.B3break.roots_cmp (F := PadicAlgClosure p) 0 1 (r γ)
  have hdet := ArtinGaloisProofs.B3break.wd_det hr hγ hdeg
  have hR0 : ∀ α ∈ (r γ).charpoly.roots, α ≠ 0 := by
    intro α hmem h0
    subst h0
    have hroot := Polynomial.isRoot_of_mem_roots hmem
    apply hdet
    rw [Matrix.det_eq_sign_charpoly_coeff, Polynomial.coeff_zero_eq_eval_zero, hroot.eq_zero, mul_zero]
  have hd0 : ∀ a, d a ≠ 0 := fun a => hR0 _ (by rw [hd]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ a))
  set x : Fin (2 * b + 1) → ℝ := fun a => Real.logb p ‖d a‖ / f with hx
  have hseq : s = (Finset.univ : Finset (Fin (2 * b + 1))).val.map x := by
    obtain ⟨r', N', hwd', hs'⟩ := hs
    rw [hs' γ hγ f hf hdeg, (ArtinGalois.AutomorphyLiftingGlobalData.slopesUniq_holds p _ H U).1 r' N' r 0 hwd' hr γ hγ 0 f hdeg, hd, Multiset.map_map]
    rfl
  let C : ℕ → ℕ := fun i => κ * i * (2 * b + 1 - i) / 2
  have main : ∀ i, 0 < i → i < 2 * b + 1 →
      (∀ S : Finset (Fin (2 * b + 1)), S.card = i → 0 ≤ (∑ a ∈ S, x a) + (C i : ℝ)) ∧
      ∃ S : Finset (Fin (2 * b + 1)), S.card = i ∧ (∑ a ∈ S, x a) + (C i : ℝ) = 0 := by
    intro i hi0 hin
    obtain ⟨hWc, hWHT, -, hWD'⟩ := ArtinGalois.AutomorphyLiftingGlobalData.exteriorTwistWeilDeligne_holds p b κ i H U hκ hi0 hin hcr hHT
    obtain ⟨r', hr'WD, hr'γ⟩ := hWD' r hr
    obtain ⟨-, -, s0, hs0, h0⟩ := hb i hi0 hin
    have hnn := ArtinGalois.AutomorphyLiftingGlobalData.slNonneg_holds p _ H _ hWc (fun τ M hM m hm => by
      obtain ⟨M0, hM0, hle, -⟩ := hWHT τ
      exact hle m (by rwa [ht_uniq hM hM0] at hm)) s0 hs0
    obtain ⟨e, he, he'⟩ := ArtinGaloisProofs.B3break.roots_cmp (F := PadicAlgClosure p) i ((p : PadicAlgClosure p) ^ (f * C i))⁻¹ (r γ)
    have he0 : ∀ a, e a ≠ 0 := fun a => hR0 _ (by rw [he]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ a))
    have hs0' : s0 = (Finset.univ : Finset (PeriodModule.Sub (2 * b + 1) i)).val.map fun S =>
        (∑ a ∈ S.1, Real.logb p ‖e a‖ / f) + (C i : ℝ) := by
      obtain ⟨r'', N'', hwd'', hs''⟩ := hs0
      rw [hs'' γ hγ f hf hdeg, (ArtinGalois.AutomorphyLiftingGlobalData.slopesUniq_holds p _ H _).1 r'' N'' r' 0 hwd'' hr'WD γ hγ 0 f hdeg]
      have hr'roots : (r' γ).charpoly.roots = (Finset.univ : Finset (PeriodModule.Sub (2 * b + 1) i)).val.map
          fun S => ((p : PadicAlgClosure p) ^ (f * C i))⁻¹ * ∏ a ∈ S.1, e a := by
        rw [hr'γ γ hγ f hdeg, ← he']
        unfold ArtinGalois.AutomorphyLiftingGlobalData.lam
        rw [ArtinGaloisProofs.B3break.charpoly_smul_submatrix]
        rfl
      rw [hr'roots, Multiset.map_map]
      refine Multiset.map_congr rfl fun S _ => ?_
      simp only [Function.comp_apply]
      rw [ArtinGaloisProofs.B3break.slope_shift _ f (C i) hf (Finset.prod_ne_zero_iff.2 fun a _ => he0 a), norm_prod,
        Real.logb_prod _ _ (fun a _ => norm_ne_zero_iff.2 (he0 a)), Finset.sum_div]
    have hperm : (((Finset.univ : Finset (Fin (2 * b + 1))).val.map fun a => Real.logb p ‖e a‖ / f)) =
        (Finset.univ : Finset (Fin (2 * b + 1))).val.map x := by
      have := congrArg (Multiset.map fun α : PadicAlgClosure p => Real.logb p ‖α‖ / f) (he.symm.trans hd)
      simpa [Multiset.map_map, Function.comp_def, hx] using this
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (2 * b + 1)), ∀ a, x (π a) = Real.logb p ‖e a‖ / f := by
      have hc : ∀ t : ℝ, Fintype.card {a // Real.logb p ‖e a‖ / f = t} = Fintype.card {a // x a = t} := fun t => by
        have := congrArg (Multiset.count t) hperm
        rw [Multiset.count_map, Multiset.count_map] at this
        simp only [Fintype.card_subtype]
        rw [show (Finset.univ.filter fun a => Real.logb p ‖e a‖ / f = t) =
              Finset.univ.filter fun a => t = Real.logb p ‖e a‖ / f from Finset.filter_congr fun a _ => eq_comm,
          show (Finset.univ.filter fun a => x a = t) = Finset.univ.filter fun a => t = x a from
            Finset.filter_congr fun a _ => eq_comm]
        exact this
      exact ⟨Equiv.ofFiberEquiv fun t => Fintype.equivOfCardEq (hc t), fun a => Equiv.ofFiberEquiv_map _ a⟩
    refine ⟨fun S hS => ?_, ?_⟩
    · refine hnn _ ?_
      rw [hs0']
      refine Multiset.mem_map.2 ⟨⟨S.map π.symm.toEmbedding, by rw [Finset.card_map, hS]⟩, Finset.mem_univ_val _, ?_⟩
      simp [Finset.sum_map, ← hπ]
    · rw [hs0'] at h0
      obtain ⟨S, -, hS⟩ := Multiset.mem_map.1 h0
      refine ⟨S.1.map π.toEmbedding, by rw [Finset.card_map, S.2], ?_⟩
      simpa [Finset.sum_map, hπ] using hS
  have hC : ∀ i, i ≤ 2 * b + 1 → (C i : ℝ) = (κ : ℝ) * i * (2 * b + 1 - i) / 2 := by
    intro i hi
    simp only [C]
    rw [Nat.cast_div ((hev.mul_right i).mul_right _) (by norm_num), Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi]
    push_cast
    ring
  have h := mem_of_sums x (fun i => (C i : ℝ)) (by simp [C]) (fun i h h' => (main i h h').1)
    (fun i h h' => (main i h h').2) (2 * b - a) (by omega)
  rw [← hseq] at h
  convert h using 1
  rw [hC _ (by omega), hC _ (by omega)]
  push_cast [Nat.cast_sub (show a ≤ 2 * b by omega)]
  ring

end ArtinAllFieldsProofs.SlopesEqualWeights
