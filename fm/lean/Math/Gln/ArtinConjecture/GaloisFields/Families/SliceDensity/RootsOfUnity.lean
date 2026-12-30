import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.FiniteExtensionIntegers
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.MaximalUnramifiedCompletion
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.CompletedUltrapower
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinGalois.Fam ArtinGaloisProofs.F8R_O Polynomial
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.SliceExistenceAndDensity
variable {B : Base}

theorem norm_cst (x : Ql B.p) : ‖cstQ B.p x‖ = ‖x‖ := by
  show ‖algebraMap ℂ_[B.p] (PadicComplexUltrapower B.p) (algebraMap (Ql B.p) ℂ_[B.p] x)‖ = _
  exact (ArtinSoluble.Ultra.norm_const _).trans (norm_aC x)

theorem norm_zpow {c : Coef B} {π : Ql B.p} (h : Good (Oof B c.Ep) π) {x : Ql B.p} (hx : x ∈ c.Ep) (h0 : x ≠ 0) :
    ∃ m : ℤ, ‖x‖ = ‖π‖ ^ m := by
  have h1 : ∀ {y : Ql B.p}, y ∈ c.Ep → ‖y‖ ≤ 1 → y ≠ 0 → ∃ n : ℕ, ‖y‖ = ‖π‖ ^ n := fun {y} hy h1 hy0 => by
    obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : Oof B c.Ep, ϖ = ⟨π, h.mem⟩ := ⟨_, rfl⟩
    have := h.isDiscreteValuationRing_of_good
    obtain ⟨n, u, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨y, mem_Oof.2 ⟨hy, h1⟩⟩ : Oof B c.Ep)) (fun e => hy0 (congrArg Subtype.val e)) h.irreducible
    refine ⟨n, ?_⟩
    have := congrArg (fun z : Oof B c.Ep => ‖(z : Ql B.p)‖) hn
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow] at this
    rw [this, (h.isUnit_iff _).1 u.isUnit, one_mul]
  rcases le_total ‖x‖ 1 with hle | hle
  · obtain ⟨n, hn⟩ := h1 hx hle h0
    exact ⟨n, by rw [hn, zpow_natCast]⟩
  · obtain ⟨n, hn⟩ := h1 (inv_mem hx) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hle) (inv_ne_zero h0)
    exact ⟨-n, by rw [zpow_neg, zpow_natCast, ← hn, norm_inv, inv_inv]⟩

theorem sum_ne_zero {K : Type} [NormedAddCommGroup K] [IsUltrametricDist K] {ι : Type} [Fintype ι] {f : ι → K}
    {i0 : ι} (h0 : f i0 ≠ 0) (h : ∀ i j, f i ≠ 0 → f j ≠ 0 → ‖f i‖ = ‖f j‖ → i = j) : ∑ i, f i ≠ 0 := by
  classical
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => ‖f i‖) ⟨i0, Finset.mem_univ _⟩
  have hm0 : f m ≠ 0 := fun e => h0 (norm_le_zero_iff.1 (by simpa [e] using hm i0 (Finset.mem_univ _)))
  intro hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hs
  have hlt : ‖∑ i ∈ Finset.univ.erase m, f i‖ < ‖f m‖ := by
    refine Finset.sum_induction f (fun x => ‖x‖ < ‖f m‖)
      (fun a b ha hb => (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb))
      (by simpa using hm0) fun i hi => ?_
    rcases eq_or_ne (f i) 0 with e | e
    · rw [e, norm_zero]; exact norm_pos_iff.2 hm0
    · exact lt_of_le_of_ne (hm i (Finset.mem_univ _)) fun e' => (Finset.mem_erase.1 hi).1 (h i m e hm0 e')
  rw [eq_neg_of_add_eq_zero_left hs, norm_neg] at hlt
  exact lt_irrefl _ hlt

theorem norm_one_sub_pow (n : ℕ) {ζ : Ql B.p} (hζ : IsPrimitiveRoot ζ (B.p ^ (n + 1))) :
    ‖ζ - 1‖ ^ ((B.p - 1) * B.p ^ n) = ‖(B.p : Ql B.p)‖ := by
  have hp := B.fp.out
  have key : ∀ {a b : Ql B.p}, IsPrimitiveRoot a (B.p ^ (n + 1)) → IsPrimitiveRoot b (B.p ^ (n + 1)) →
      ‖b - 1‖ ≤ ‖a - 1‖ := fun {a b} ha hb => by
    have : NeZero (B.p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨i, -, rfl⟩ := ha.eq_pow_of_pow_eq_one hb.pow_eq_one
    rw [← mul_geom_sum a i, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_)
    have ha1 : ‖a‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero (n + 1) hp.ne_zero)).1
      (by rw [← norm_pow, ha.pow_eq_one, norm_one])
    rw [norm_pow, ha1, one_pow]
  have he := Polynomial.eval_one_cyclotomic_prime_pow (R := Ql B.p) (p := B.p) n
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod] at he
  rw [← he, norm_prod, Finset.prod_congr rfl (g := fun _ => ‖ζ - 1‖) fun μ hμ => by
    have hμ' := (mem_primitiveRoots (pow_pos hp.pos _)).1 hμ
    rw [eval_sub, eval_X, eval_C, norm_sub_rev]
    exact le_antisymm (key hζ hμ') (key hμ' hζ),
    Finset.prod_const, hζ.card_primitiveRoots, Nat.totient_prime_pow hp (Nat.succ_pos n)]
  congr 1
  rw [Nat.succ_sub_one, mul_comm]

theorem exists_scale {ι : Type} [Fintype ι] (x : ι → Ql B.p) : ∃ M : ℕ, ∀ j, ‖(B.p : Ql B.p)‖ ^ M * ‖x j‖ ≤ 1 := by
  obtain ⟨S, hS, hS1⟩ : ∃ S : ℝ, (∀ j, ‖x j‖ ≤ S) ∧ 0 < S :=
    ⟨(∑ j, ‖x j‖) + 1, fun j => by
      linarith [Finset.single_le_sum (f := fun j => ‖x j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)],
      lt_of_lt_of_le one_pos (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => norm_nonneg _))⟩
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hS1) (p_lt_one (B := B))
  exact ⟨M, fun j => (mul_le_mul hM.le (hS j) (norm_nonneg _) (inv_pos.2 hS1).le).trans_eq (inv_mul_cancel₀ hS1.ne')⟩

theorem exists_tot (c : Coef B) : ∃ c2 : Coef B, c.Ep ≤ c2.Ep ∧ ∀ n : ℕ, ∃ (I : ℕ) (w : Fin I → Ql B.p),
    (∀ z : Ql B.p, z ^ B.p ^ n = 1 → ∃ N : c2.O, N ≠ 0 ∧ ∃ q : Fin I → c2.O,
      (N : Ql B.p) * z = ∑ j, (q j : Ql B.p) * w j) ∧
    ∀ a : Fin I → c2.WW, ∑ j, (a j : PadicComplexUltrapower B.p) * cstQ B.p (w j) = 0 → a = 0 := by
  classical
  have hp := B.fp.out
  have prim : ∀ n : ℕ, ∃ ζ : Ql B.p, IsPrimitiveRoot ζ (B.p ^ n) := fun n => by
    have : NeZero ((B.p ^ n : ℕ) : Ql B.p) := ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ hp.ne_zero)⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot (Ql B.p) (B.p ^ n)
  let P : ℕ → Prop := fun a => ∃ (c2 : Coef B) (k : ℕ) (π ζ : Ql B.p), c.Ep ≤ c2.Ep ∧ Good (Oof B c2.Ep) π ∧
    IsPrimitiveRoot ζ (B.p ^ (k + 1)) ∧ ζ ∈ c2.Ep ∧ ‖ζ - 1‖ = ‖π‖ ^ a
  have cand : ∀ (c2 : Coef B) (k : ℕ) (π ζ : Ql B.p), c.Ep ≤ c2.Ep → Good (Oof B c2.Ep) π →
      IsPrimitiveRoot ζ (B.p ^ (k + 1)) → ζ ∈ c2.Ep → ∃ a, ‖ζ - 1‖ = ‖π‖ ^ a ∧ P a := by
    intro c2 k π ζ hle hπ hζ hmem
    have h0 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one (Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt))
    obtain ⟨m, hm⟩ := norm_zpow hπ (sub_mem hmem (one_mem _)) h0
    have hlt : ‖ζ - 1‖ < 1 := by
      by_contra hh
      have := norm_one_sub_pow k hζ
      exact absurd (this ▸ one_le_pow₀ (not_lt.1 hh)) (not_le.2 p_lt_one)
    have hm0 : 0 ≤ m := le_of_not_gt fun hneg => absurd hlt
      (not_lt.2 (hm ▸ one_le_zpow_of_nonpos₀ (norm_pos_iff.2 hπ.ne) hπ.lt_one.le hneg.le))
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    rw [zpow_natCast] at hm
    exact ⟨a, hm, c2, k, π, ζ, hle, hπ, hζ, hmem, hm⟩
  have hP : ∃ a, P a := by
    have := c.fin
    obtain ⟨ζ, hζ⟩ := prim 1
    have : FiniteDimensional ℚ_[B.p] (IntermediateField.adjoin ℚ_[B.p] {ζ}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
    let c1 : Coef B := ⟨c.Ep ⊔ IntermediateField.adjoin ℚ_[B.p] {ζ}, inferInstance⟩
    have := c1.fin
    obtain ⟨π, hπ⟩ := exists_good c1.Ep
    obtain ⟨a, -, ha⟩ := cand c1 0 π ζ le_sup_left hπ hζ
      ((le_sup_right : IntermediateField.adjoin ℚ_[B.p] {ζ} ≤ c1.Ep) (IntermediateField.mem_adjoin_simple_self _ _))
    exact ⟨a, ha⟩
  obtain ⟨c2, k, π, ζ, hle, hπ, hζ, hmem, ha0⟩ := Nat.find_spec hP
  refine ⟨c2, hle, fun n0 => ?_⟩
  have := c2.fin
  set n := n0 + k with hn
  obtain ⟨η, hη, hηζ⟩ : ∃ η : Ql B.p, IsPrimitiveRoot η (B.p ^ (n + 1)) ∧ η ^ B.p ^ n0 = ζ := by
    obtain ⟨η, hη⟩ := prim (n + 1)
    have h1 : IsPrimitiveRoot (η ^ B.p ^ n0) (B.p ^ (k + 1)) := hη.pow (pow_pos hp.pos _) (by rw [← pow_add, show n + 1 = n0 + (k + 1) by omega])
    have : NeZero (B.p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨i, -, hi⟩ := h1.eq_pow_of_pow_eq_one hζ.pow_eq_one
    have hic : i.Coprime (B.p ^ (k + 1)) := (h1.pow_iff_coprime (pow_pos hp.pos _) i).1 (hi ▸ hζ)
    refine ⟨η ^ i, hη.pow_of_coprime i ?_, by rw [← pow_mul, mul_comm, pow_mul, hi]⟩
    exact (Nat.coprime_pow_right_iff (Nat.succ_pos _) _ _).2 ((Nat.coprime_pow_right_iff (Nat.succ_pos _) _ _).1 hic)
  let L : IntermediateField c2.Ep (Ql B.p) := IntermediateField.adjoin c2.Ep {η}
  have hint : IsIntegral c2.Ep η := ⟨X ^ B.p ^ (n + 1) - 1, monic_X_pow_sub_C 1 (pow_ne_zero _ hp.ne_zero), by simp [hη.pow_eq_one]⟩
  have : FiniteDimensional c2.Ep L := IntermediateField.adjoin.finiteDimensional hint
  have hdeg : Module.finrank c2.Ep L ≤ B.p ^ n0 := by
    rw [IntermediateField.adjoin.finrank hint]
    refine (natDegree_le_of_dvd (minpoly.dvd c2.Ep η (p := X ^ B.p ^ n0 - C (⟨ζ, hmem⟩ : c2.Ep)) ?_)
      (X_pow_sub_C_ne_zero (pow_pos hp.pos _) _)).trans_eq (natDegree_X_pow_sub_C ..)
    simp [hηζ]
  have : FiniteDimensional ℚ_[B.p] L := Module.Finite.trans c2.Ep L
  let cn : Coef B := ⟨L.restrictScalars ℚ_[B.p], ‹FiniteDimensional ℚ_[B.p] L›⟩
  have := cn.fin
  have hsub : ∀ x ∈ c2.Ep, x ∈ cn.Ep := fun x hx => L.algebraMap_mem ⟨x, hx⟩
  obtain ⟨ρ, hρ⟩ := exists_good cn.Ep
  obtain ⟨a, ha, hPa⟩ := cand cn n ρ η (fun x hx => hsub x (hle hx)) hρ hη (IntermediateField.mem_adjoin_simple_self _ η)
  have hρ0 : 0 < ‖ρ‖ := norm_pos_iff.2 hρ.ne
  obtain ⟨J, hJ⟩ := norm_zpow hρ (hsub π (mem_Oof.1 hπ.mem).1) hπ.ne
  have hJ0 : 0 < J := lt_of_not_ge fun h => absurd hπ.lt_one
    (not_lt.2 (hJ ▸ one_le_zpow_of_nonpos₀ hρ0 hρ.lt_one.le h))
  obtain ⟨I, rfl⟩ := Int.eq_ofNat_of_zero_le hJ0.le
  rw [zpow_natCast] at hJ
  have hI0 : 0 < I := by exact_mod_cast hJ0
  let ρ' : L := ⟨ρ, (mem_Oof.1 hρ.mem).1⟩
  have hnorm : ∀ (x : Ql B.p) (j : ℕ) (m : ℤ), ‖x‖ = ‖π‖ ^ m → ‖x‖ * ‖ρ‖ ^ j = ‖ρ‖ ^ ((I : ℤ) * m + j) := by
    intro x j m hx
    rw [hx, hJ, ← zpow_natCast, ← zpow_natCast ‖ρ‖ j, ← zpow_mul, ← zpow_add₀ hρ0.ne']
  have hdist : ∀ (i j : Fin I) (m m' : ℤ), ‖ρ‖ ^ ((I : ℤ) * m + i) = ‖ρ‖ ^ ((I : ℤ) * m' + j) → i = j := by
    intro i j m m' h
    have h' := (zpow_right_strictAnti₀ hρ0 hρ.lt_one).injective h
    have := congrArg (fun z : ℤ => z % I) h'
    simp only [Int.add_comm ((I : ℤ) * _), Int.add_mul_emod_self_left] at this
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact Fin.ext (by exact_mod_cast this)
  have hli : LinearIndependent c2.Ep (fun j : Fin I => ρ' ^ (j : ℕ)) := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => by_contra fun hgi => ?_
    have hg' : ∑ j : Fin I, (g j : Ql B.p) * ρ ^ (j : ℕ) = 0 := by
      simpa [ρ', Algebra.smul_def] using congrArg (fun z : L => (z : Ql B.p)) hg
    refine sum_ne_zero (f := fun j : Fin I => (g j : Ql B.p) * ρ ^ (j : ℕ)) (i0 := i)
      (mul_ne_zero (fun e => hgi (Subtype.ext e)) (pow_ne_zero _ hρ.ne)) ?_ hg'
    intro u v hu hv huv
    obtain ⟨m, hm⟩ := norm_zpow hπ (g u).2 (left_ne_zero_of_mul hu)
    obtain ⟨m', hm'⟩ := norm_zpow hπ (g v).2 (left_ne_zero_of_mul hv)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hnorm _ _ _ hm, hnorm _ _ _ hm'] at huv
    exact hdist u v m m' huv
  have hId : I ≤ B.p ^ n0 := (by simpa using hli.fintype_card_le_finrank : I ≤ Module.finrank c2.Ep L).trans hdeg
  have hrel : a * B.p ^ n0 = I * Nat.find hP := by
    have h1 := (norm_one_sub_pow n hη).trans (norm_one_sub_pow k hζ).symm
    rw [ha, ha0, hJ, ← pow_mul, ← pow_mul, ← pow_mul] at h1
    have h2 := (pow_right_strictAnti₀ hρ0 hρ.lt_one).injective h1
    have : 0 < (B.p - 1) * B.p ^ k := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
    refine Nat.eq_of_mul_eq_mul_right this ?_
    rw [hn, pow_add] at h2
    linarith [h2]
  have hI : I = B.p ^ n0 := by
    have h1 := Nat.find_min' hP hPa
    have hpos : 0 < Nat.find hP := Nat.pos_of_ne_zero fun e => by
      have h2 := norm_one_sub_pow k hζ
      rw [ha0, e, pow_zero, one_pow] at h2
      exact p_lt_one.ne h2.symm
    refine le_antisymm hId (Nat.le_of_mul_le_mul_right ?_ hpos)
    calc B.p ^ n0 * Nat.find hP ≤ B.p ^ n0 * a := Nat.mul_le_mul_left _ h1
      _ = I * Nat.find hP := by rw [mul_comm, hrel]
  have hspan := hli.span_eq_top_of_card_eq_finrank' (le_antisymm hli.fintype_card_le_finrank
    (by rw [Fintype.card_fin]; omega))
  refine ⟨I, fun j => ρ ^ (j : ℕ), fun z hz => ?_, fun b hb => ?_⟩
  · obtain ⟨i, -, rfl⟩ : ∃ i, i < B.p ^ (n + 1) ∧ η ^ i = z := by
      have : NeZero (B.p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      refine hη.eq_pow_of_pow_eq_one ?_
      obtain ⟨d, hd⟩ := pow_dvd_pow B.p (show n0 ≤ n + 1 by omega)
      rw [hd, pow_mul, hz, one_pow]
    let η' : L := ⟨η, IntermediateField.mem_adjoin_simple_self _ η⟩
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun c2.Ep).1 (show η' ^ i ∈ Submodule.span c2.Ep (Set.range fun j : Fin I => ρ' ^ (j : ℕ)) by rw [hspan]; trivial)
    have hg' : ∑ j : Fin I, (g j : Ql B.p) * ρ ^ (j : ℕ) = η ^ i := by
      simpa [ρ', η', Algebra.smul_def] using congrArg (fun z : L => (z : Ql B.p)) hg
    obtain ⟨M, hM⟩ := exists_scale (B := B) fun j : Fin I => (g j : Ql B.p)
    refine ⟨(B.p : c2.O) ^ M, pow_ne_zero _ (fun e => hp.ne_zero ?_), fun j =>
      ⟨(B.p : Ql B.p) ^ M * g j, mem_Oof.2 ⟨mul_mem (pow_mem (natCast_mem _ _) _) (g j).2, by rw [norm_mul, norm_pow]; exact hM j⟩⟩, ?_⟩
    · simpa using congrArg Subtype.val e
    · simp only [SubmonoidClass.coe_pow, Subring.coe_natCast, ← hg', Finset.mul_sum, mul_assoc]
  · have hB := Obr_good hπ
    have hW := good_WW_of_good_Obr hB
    funext i
    by_contra hbi
    refine sum_ne_zero (f := fun j : Fin I => (b j : PadicComplexUltrapower B.p) * cstQ B.p (ρ ^ (j : ℕ))) (i0 := i)
      (mul_ne_zero (fun e => hbi (Subtype.ext e))
      ((_root_.map_ne_zero _).2 (pow_ne_zero _ hρ.ne))) ?_ hb
    intro u v hu hv huv
    have key : ∀ j : Fin I, (b j : PadicComplexUltrapower B.p) ≠ 0 → ∃ m : ℤ, ‖(b j : PadicComplexUltrapower B.p) * cstQ B.p (ρ ^ (j : ℕ))‖ = ‖ρ‖ ^ ((I : ℤ) * m + j) := by
      intro j hj
      have := hW.isDiscreteValuationRing_of_good
      obtain ⟨t, w, ht⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := b j) (fun e => hj (congrArg Subtype.val e)) hW.irreducible
      refine ⟨t, ?_⟩
      rw [ht, norm_mul, Subring.coe_mul, SubmonoidClass.coe_pow, norm_mul, (hW.isUnit_iff _).1 w.isUnit, one_mul,
        norm_pow, ArtinSoluble.Ultra.norm_const, norm_aC, norm_cst, norm_pow, ← norm_pow π]
      exact hnorm _ _ _ (by rw [norm_pow, zpow_natCast])
    obtain ⟨m, hm⟩ := key u (left_ne_zero_of_mul hu)
    obtain ⟨m', hm'⟩ := key v (left_ne_zero_of_mul hv)
    exact hdist u v m m' (hm.symm.trans (huv.trans hm'))

end ArtinGaloisProofs.SliceExistenceAndDensity
