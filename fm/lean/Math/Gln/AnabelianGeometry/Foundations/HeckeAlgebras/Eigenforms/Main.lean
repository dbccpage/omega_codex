import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Eigenforms.CommutingOperators
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass

theorem hecke_eigenbasis_holds : DoubleCosetMass.M0 → DoubleCosetMass.MassUnfolding → Lo.ZMu → G0 → G1 → C0 → CuspFormsFiniteSupport → DoubleCosetMass.RationalSolutionsSpan → DoubleCosetMass.CommutingNormalRationalMatrices → DoubleCosetMass.MassHeckeAdjoint → LocalZetaHeckeIdentity → T3 → CuspFormTwistsAndAdjoints → FiniteCuspDataOfLevel := by
  intro m0 uf zm g0 g1 c0 fs _ nd ha zt _ _ ka K Om _ _ _ _ gen K0 om ψ k fr _ sq N e z hsq hN he az hz dz
  have := fr.2.2.2.1
  have := fr.1
  obtain ⟨-, gc, gN⟩ := g0 ka K Om gen K0 om ψ (k + 1) fr
  obtain ⟨gJ, -⟩ := gN N hN
  have hu : ∀ j u, AdV u → IsAdelicFamily (uj j u : Fam ka K (k + 1)) := fun j u hu =>
    (((c0 ka K Om gen K0 om ψ (k + 1) fr N 0).2 j).2 _ u ⟨hN, fun _ _ _ _ _ _ => rfl⟩ az hu).2.1
  have : ∀ V : P ka K, ∃ π : Kˣ, B.IsUnif V (π : K) := fun V => by
    obtain ⟨t, ht⟩ := fr.2.2.2.2.1.2.2.1 V
    exact ⟨Units.mk0 t fun h => B.Voc_unif_ne_zero V ht (by simp [h]), ht⟩
  choose pi hpi using this
  have cd := fun V => ((g1 ka K Om gen K0 om ψ (k + 1) fr).1 V _ (hpi V)).1
  choose ps lf _ using fun V => ((g1 ka K Om gen K0 om ψ (k + 1) fr).1 V _ (hpi V)).2
  have hr : ∀ V : P ka K, (sq ^ V.deg) ^ 2 = Nat.card (Lo.κ V.1) := fun V => by rw [cd, ← pow_mul, mul_comm, pow_mul, hsq, Nat.cast_pow]
  have fin : ∀ (V : P ka K) j, {c : GL (Fin (k + 1)) K ⧸ Lo.IntegralGeneralLinearSubgroup V.1 (k + 1) | c.out ∈ LocalHeckeDoubleCoset V.1 (pi V) (k + 1) j}.Finite := fun V j =>
    (zm K V.1 (pi V) Om _ (k + 1) (lf V) 0 j 1 fun _ _ _ => rfl).1.subset fun c hc => hc.1
  let Γ := RationalTimesCentralPowers ⟨z, hz⟩
  let J := AdelicCongruenceSubgroup (k + 1) N
  let C := InvariantCuspidalFunctions Om Γ J
  let q : P ka K → Fam ka K (k + 1) := fun V => LocalInclusionAtPlace _ V (Lo.pw (pi V) 1)
  have hq : ∀ V, q V ∈ Subgroup.center _ := fun V => Subgroup.mem_center_iff.2 fun g => funext fun W => by
    by_cases e : W = V
    · subst e; simpa [q] using (pw_one_mul_comm _).symm
    · simp [q, e]
  have aq : ∀ V, q V ∈ AdelicSubgroup ka K (k + 1) := fun V => adelic_mulSingle _ _
  have sup : ∀ f ∈ C, ∀ g, f g ≠ 0 → IsAdelicFamily g ∧ ∃ φ : Fam ka K (k + 1) → Om, IsCuspFormWithoutCentralCharacter N φ ∧ φ g ≠ 0 := fun f hf g h =>
    ⟨by_contra fun H => h (hf.1.1 g H), f, (cuspForm_of_mem_invariantCuspidal hN gJ hf).1, h⟩
  have it := fs_and_ms_eq_sum_itg m0 uf g0 fs fr hN he ⟨z, hz⟩ az dz
  have hF : {c : DoubleCosetQuotient₃ Γ J | ∃ f ∈ C, f (Quot.out c) ≠ 0}.Finite := by
    refine (it (fun g => if ∃ f ∈ C, f g ≠ 0 then 1 else 0) (fun g x hx h hh => if_congr (exists_congr fun f => and_congr_right fun hf => by rw [hf.2 g x hx h hh]) rfl rfl)
      fun g h => ?_).1.2.1.subset fun c hc => ?_
    · obtain ⟨f, hf, h⟩ := (ite_ne_right_iff.1 h).1
      exact sup f hf g h
    · exact ite_ne_right_iff.2 ⟨hc, one_ne_zero⟩
  obtain ⟨M, hM, cen⟩ := exists_central_pow_acts_trivially C (fun _ h => h.2) hF
  replace cen : ∀ y, IsAdelicFamily y → y ∈ Subgroup.center _ → ∀ f ∈ C, ∀ g, f (y ^ M * g) = f g := fun y ay hy => cen y hy fun f hf =>
    ⟨by simpa only [Subgroup.mem_center_iff.1 hy] using central_translate_mem_invariantCuspidalFunctions hf ay hy,
      by simpa only [Subgroup.mem_center_iff.1 (inv_mem hy)] using central_translate_mem_invariantCuspidalFunctions hf ((AdelicSubgroup ka K _).inv_mem ay) (inv_mem hy)⟩
  have cf : ∀ f ∈ C, IsFiniteOrderCuspForm N f := fun f hf => have a := (cuspForm_of_mem_invariantCuspidal hN gJ hf).1
    ⟨hN, a.2.1, a.2.2.1, ⟨M, hM, fun g y _ ay hy => cen y ay hy f hf g⟩, a.2.2.2⟩
  have t1 : ∀ V, N V = 0 → ∀ f : Fam ka K (k + 1) → Om, IsBiInvariant₂ Γ J f → ∀ j g, hk J (AdelicHeckeDoubleCoset J V (pi V) j) f g = Lo.LocalHeckeOperator₄ V.1 (pi V) j (fun x => f (g * LocalInclusionAtPlace _ V x)) 1 :=
    fun V hV f hf j g => by rw [← hk_adelicHeckeDoubleCoset_eq_tj gJ hV hf, map_one, mul_one]
  have t0 : ∀ V, N V = 0 → ∀ f ∈ C, ∀ g, hk J (AdelicHeckeDoubleCoset J V (pi V) 0) f g = f g ∧ hk J (AdelicHeckeDoubleCoset J V (pi V) (k + 1)) f g = f (g * q V) := fun V hV f hf g => by
    rw [t1 V hV f hf.2, t1 V hV f hf.2, local_hecke_operator_zero (hpi V).1 _ (rightInvariant_localInclusion gJ hV hf.2 g), (zt K V.1 (pi V) Om _ (k + 1) (lf V) _ (Multiset.replicate _ 0) _
      (rightInvariant_localInclusion gJ hV hf.2 g) (Multiset.card_replicate _ _) (hr V)).2, map_one, mul_one, one_mul]
    exact ⟨rfl, rfl⟩
  have eg : ∀ V, N V = 0 → ∀ f ∈ C, ∀ A : Multiset Om, A.card = k + 1 → (∀ (j : Fin (k + 1 + 1)) g, hk J (AdelicHeckeDoubleCoset J V (pi V) j) f g =
      (sq ^ V.deg) ^ (j * (k + 1 - j) : ℕ) * A.esymm j * f g) → EigAt sq f V A := fun V hV f hf A hA h => ⟨hA, fun n t ht g _ => by
    have := (zt K V.1 (pi V) Om _ (k + 1) (lf V) _ A _ (rightInvariant_localInclusion gJ hV hf.2 g) hA (hr V)).1.2 (fun j x => ?_) n 1
    · simp only [Lo.Zn, one_mul, map_one, mul_one, ← pow_mul] at this
      rw [valuation_eq_of_isUnif₅ ht (hpi V), mul_comm _ V.deg, mul_assoc V.deg]
      exact this
    · by_cases hj : j < k + 1 + 1
      · rw [← hk_adelicHeckeDoubleCoset_eq_tj gJ hV hf.2]; exact h ⟨j, hj⟩ _
      · rw [tj_eq_zero_of_lt (hpi V).1 (by omega), esymm_eq_zero_of_card_lt (by omega), mul_zero, zero_mul]⟩
  obtain ⟨n, f, f', la, la', E, hE, sp, H⟩ := exists_simultaneous_hecke_eigenbasis ha nd (I := {V // N V = 0} × Fin (k + 1 + 1)) C (fun _ h => h.2)
    (fun f hf L => ⟨comp_mem_cuspidalFunctions hf.1 L, fun g x hx h hh => congrArg L (hf.2 g x hx h hh)⟩) hF (fun f hf => (it f hf.2 (sup f hf)).1.2.2)
    (fun i => AdelicHeckeDoubleCoset J i.1 (pi i.1) i.2) (fun _ => mul_mem_adelicHeckeDoubleCoset gJ) (fun i => finite_cosets_adelicHeckeDoubleCoset gJ i.1.2 (fin _ _)) (fun i => (i.1, i.2.rev)) (fun i => q i.1) (fun _ => hq _)
    (fun i => inv_mem_adelicHeckeDoubleCoset_iff (by simp only [Fin.val_rev]; omega)) fun f hf ⟨⟨V, hV⟩, i⟩ => ⟨hk_mem_invariantCuspidalFunctions hf (mul_mem_adelicHeckeDoubleCoset gJ) (finite_cosets_adelicHeckeDoubleCoset gJ hV (fin _ _)) (ad_of_mem_adelicHeckeDoubleCoset gJ),
      central_translate_mem_invariantCuspidalFunctions hf (inv_mem (aq _)) (inv_mem (hq _)), fun ⟨⟨W, hW⟩, j⟩ => by
      by_cases e : V = W
      · subst e
        funext g
        rw [t1 V hV _ (hecke_operator_invariant (mul_mem_adelicHeckeDoubleCoset gJ) hf.2), t1 V hV _ (hecke_operator_invariant (mul_mem_adelicHeckeDoubleCoset gJ) hf.2)]
        simp only [hk_adelicHeckeDoubleCoset_eq_tj gJ hV hf.2]
        exact (zm K V.1 (pi V) Om _ (k + 1) (lf V) _ 0 1 (rightInvariant_localInclusion gJ hV hf.2 g)).2.2 i j
      · exact hk_adelicHeckeDoubleCoset_comm gJ hV hW e hf.2 (fin _ _) (fin _ _)⟩
  have q0 : Nat.card ka ≠ 0 := Nat.card_pos.ne'
  have s0 : sq ≠ 0 := by rintro rfl; exact q0 (by simpa using hsq.symm)
  have : FiniteDimensional ℚ ℚ⟮sq⟯ := adjoin.finiteDimensional (IsIntegral.of_pow two_pos (by rw [hsq]; exact isIntegral_natCast _))
  have main : ∀ a V, ∃ A : Multiset Om, N V = 0 → EigAt sq (f a) V A ∧ EigAt sq (f' a) V (A.map (·⁻¹)) ∧ IsOfFinOrder A.prod ∧
      (∀ j, A.esymm j ∈ E ⊔ ℚ⟮sq⟯ ∧ IsIntegral ℤ (sq ^ (V.deg * (j * (k + 1 - j))) * A.esymm j)) ∧
      ∀ io : Om →+* ℂ, A.map (fun a => (starRingEnd ℂ) (io a)) = A.map fun a => io a⁻¹ := fun a V => by
    by_cases hV : N V = 0
    swap
    · exact ⟨0, fun h => (hV h).elim⟩
    obtain ⟨m1, m2, d, h⟩ := H a
    obtain ⟨g₀, n0⟩ : ∃ g, f a g ≠ 0 := by
      by_contra! c
      simpa [ms, c] using d a
    replace h := fun j => h (⟨V, hV⟩, j)
    have p1 : ∀ g, f a (g * q V) = la a (⟨V, hV⟩, Fin.last _) * f a g := fun g => (t0 V hV _ m1 g).2.symm.trans ((h (Fin.last _)).2.2.1 g).1
    have p2 : ∀ g, f' a g = la a (⟨V, hV⟩, Fin.last _) * f' a (g * q V) := fun g => by
      have := ((h (Fin.last _)).2.2.1 g).2.1
      simp only [Fin.rev_last] at this
      exact (t0 V hV _ m2 g).1.symm.trans this
    have p3 : ∀ j : Fin (k + 1 + 1), la a (⟨V, hV⟩, j.rev) = la' a (⟨V, hV⟩, j) * la a (⟨V, hV⟩, Fin.last _) := fun j => by
      apply mul_right_cancel₀ n0
      rw [mul_assoc, ← p1]
      exact ((h _).2.2.1 g₀).1.symm.trans ((h j).2.2.1 g₀).2.2
    have p4 : ∀ m : ℕ, f a (q V ^ m * g₀) = la a (⟨V, hV⟩, Fin.last _) ^ m * f a g₀ := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', mul_assoc, ← Subgroup.mem_center_iff.1 (hq V), p1, ih, pow_succ', mul_assoc]
    obtain ⟨A, a1, a2, a3, a4⟩ := satakeParameters_conj_eq_inv (k + 1) _ M _ (by rw [cd]; exact pow_ne_zero _ q0) (hr V) (fun j => la a (⟨V, hV⟩, j)) (fun j => la' a (⟨V, hV⟩, j))
      (mul_right_cancel₀ n0 (((h 0).2.2.1 g₀).1.symm.trans ((t0 V hV _ m1 g₀).1.trans (one_mul _).symm))) hM
      (mul_right_cancel₀ n0 ((p4 M).symm.trans ((cen _ (aq V) (hq V) _ m1 _).trans (one_mul _).symm))) p3 fun j => (h j).2.2.2
    refine ⟨A, fun _ => ⟨eg V hV _ m1 A a1 fun j g => ?_, eg V hV _ m2 _ (by simpa using a1) fun j g => ?_, a2, fun j => ?_, a4⟩⟩
    · rw [(a3 j).1]; exact ((h j).2.2.1 g).1
    · have := ((h j.rev).2.2.1 g).2.1
      simp only [Fin.rev_rev] at this
      rw [(a3 j).2, p2 g, ← mul_assoc, ← p3]; exact this
    · by_cases hj : j < k + 1 + 1
      · have e := (a3 ⟨j, hj⟩).1
        rw [← pow_mul] at e
        refine ⟨?_, e ▸ (h ⟨j, hj⟩).2.1⟩
        rw [(eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ s0)).2 e]
        exact mul_mem (inv_mem (pow_mem ((le_sup_right : ℚ⟮sq⟯ ≤ _) (mem_adjoin_simple_self _ _)) _)) ((le_sup_left : E ≤ _) (h _).1)
      · rw [esymm_eq_zero_of_card_lt (by omega), mul_zero]; exact ⟨zero_mem _, isIntegral_zero⟩
  choose A hA using main
  refine ⟨n, f, f', A, E ⊔ ℚ⟮sq⟯, inferInstance, fun i j => ?_, fun φ a b => ?_, fun i => ⟨cf _ (H i).1, cf _ (H i).2.1,
    fun g _ => ⟨(cuspForm_of_mem_invariantCuspidal hN gJ (H i).1).2 g, (cuspForm_of_mem_invariantCuspidal hN gJ (H i).2.1).2 g⟩, hA i⟩⟩
  · rw [← (it (f i * f' j) (fun g x hx h hh => congrArg₂ (· * ·) ((H i).1.2 g x hx h hh) ((H j).2.1.2 g x hx h hh))
      fun g h => sup _ (H i).1 g (left_ne_zero_of_mul h)).2]
    exact (H i).2.2.1 j
  · obtain ⟨c, hc⟩ := sp _ (ite_ad_mem_invariantCuspidalFunctions gJ (fun γ => (gc γ).1) hu (z := ⟨z, hz⟩) az a b)
    exact ⟨c, fun g hg => by simpa [hg] using congrFun hc g⟩
end PadicSections.G.FunctionFieldLanglands.B2
