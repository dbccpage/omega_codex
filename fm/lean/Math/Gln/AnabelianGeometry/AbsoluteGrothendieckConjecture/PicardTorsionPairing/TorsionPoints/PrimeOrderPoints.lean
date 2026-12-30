import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.DivisibilityTorsionPairing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.PrincipalDivisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.OrdersDivisible

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
open AbsoluteGrothendieck.ClassGroupPTorsion (Ind)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {X : Cv k} {l : ℕ} [hl : Fact l.Prime]

theorem exists_rep_isDiv_smul_of_dvd_ord {f : X.F} (hf : f ≠ 0) (h : ∀ V : Place k X.F, (l : ℤ) ∣ ord V f) :
    ∃ (x : J X) (D : Dv k X.F), Rep x D ∧ IsDiv X f ((l : ℤ) • D) := by
  let E : Dv k X.F := (dv k f).mapRange (fun a : ℤ => a / (l : ℤ)) (Int.zero_ediv _)
  have hE : (l : ℤ) • E = dv k f := Finsupp.ext fun V => Int.mul_ediv_cancel' (h V)
  have hd : deg E = 0 := by
    have h1 := congrArg deg hE
    rw [deg_smul, deg_principal_divisor_eq_zero₃] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hl.out.ne_zero)
  exact ⟨degreeZeroDivisorClass ⟨E, (mem_Dz_iff_deg_eq_zero E).2 hd⟩, E, ⟨_, rfl⟩, hE ▸ isDiv_dv_of_ne_zero hf⟩

theorem rep_zero_zero : Rep (0 : J X) 0 := by
  obtain ⟨D, hD⟩ := exists_divisorClass_rep (0 : J X)
  simpa using rep_zsmul hD 0

theorem nsmul_eq_zero_iff_exists_isDiv {x : J X} {D : Dv k X.F} (h : Rep x D) (n : ℕ) : n • x = 0 ↔ ∃ f : X.F, IsDiv X f ((n : ℤ) • D) := by
  rw [← natCast_zsmul, divisorClass_eq_iff_isDiv_sub_of_rep (rep_zsmul h n) rep_zero_zero, sub_zero]

theorem rep_eq_zero_iff_exists_eq_pow {x : J X} {D : Dv k X.F} {f : X.F} (h : Rep x D) (hf : IsDiv X f ((l : ℤ) • D)) :
    x = 0 ↔ ∃ g : X.F, f = g ^ l := by
  have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.out.ne_zero
  rw [divisorClass_eq_iff_isDiv_sub_of_rep h rep_zero_zero, sub_zero]
  constructor
  · rintro ⟨y, hy⟩
    have hyp : y ^ l ≠ 0 := pow_ne_zero _ hy.1
    obtain ⟨c, hc⟩ := const_of_regular (k := k) (f := f / y ^ l) fun V => by
      rw [ord_div V hf.1 hyp, ord_pow, ← hf.2 V, ← hy.2 V, Finsupp.smul_apply, smul_eq_mul, sub_self]
    obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hl.out.pos
    exact ⟨algebraMap k X.F d * y, by rw [mul_pow, ← map_pow, ← hc, div_mul_cancel₀ _ hyp]⟩
  · rintro ⟨g, rfl⟩
    refine ⟨g, fun h0 => hf.1 (by rw [h0, zero_pow hl.out.ne_zero]), fun V => ?_⟩
    have h1 := hf.2 V
    rw [ord_pow, Finsupp.smul_apply, smul_eq_mul] at h1
    exact mul_left_cancel₀ hl0 h1

theorem rep_sum_smul_and_isDiv_prod_pow {r : ℕ} {x : Fin r → J X} {D : Fin r → Dv k X.F} {f : Fin r → X.F} (h : ∀ i : Fin r, Rep (x i) (D i))
    (hf : ∀ i : Fin r, IsDiv X (f i) ((l : ℤ) • D i)) (a : Fin r → ℕ) (s : Finset (Fin r)) :
    Rep (∑ i ∈ s, a i • x i) (∑ i ∈ s, (a i : ℤ) • D i) ∧
      IsDiv X (∏ i ∈ s, f i ^ a i) ((l : ℤ) • ∑ i ∈ s, (a i : ℤ) • D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨rep_zero_zero, isDiv_one_zero⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, smul_add]
    refine ⟨divisorClass_rep_add (natCast_zsmul (x i) (a i) ▸ rep_zsmul (h i) (a i)) ih.1, isDiv_mul_add ?_ ih.2⟩
    refine ⟨pow_ne_zero _ (hf i).1, fun V => ?_⟩
    rw [ord_pow, ← (hf i).2 V]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    ring

theorem tor_finite_and_ncard_le_pow (d : ℕ) (hb : ∀ (r : ℕ) (f : Fin r → X.F), Ind l f →
    (∀ (i : Fin r) (V : Place k X.F), (l : ℤ) ∣ ord V (f i)) → r ≤ d) : (Tor X l).Finite ∧ (Tor X l).ncard ≤ l ^ d := by
  classical
  let P : ℕ → Prop := fun r => ∃ f : Fin r → X.F, Ind l f ∧ ∀ (i : Fin r) (V : Place k X.F), (l : ℤ) ∣ ord V (f i)
  have hb' : ∀ r, P r → r ≤ d := fun r ⟨f, hf, hd⟩ => hb r f hf hd
  have hP0 : P 0 := ⟨Fin.elim0, ⟨fun i => i.elim0, fun _ _ i => i.elim0⟩, fun i => i.elim0⟩
  obtain ⟨r, ⟨f, hf, hfd⟩, hmax⟩ : ∃ r, P r ∧ ¬ P (r + 1) :=
    ⟨_, Nat.findGreatest_spec (P := P) (Nat.zero_le d) hP0,
      fun h => Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hb' _ h) h⟩
  choose x D hx hD using fun i : Fin r => exists_rep_isDiv_smul_of_dvd_ord (hf.1 i) (hfd i)
  have hsub : Tor X l ⊆ (Finset.univ.image fun ρ : Fin r → Fin l => ∑ i : Fin r, (ρ i : ℕ) • x i : Finset (J X)) := by
    intro y hy
    obtain ⟨E, hE⟩ := exists_divisorClass_rep y
    obtain ⟨u, hu⟩ := (nsmul_eq_zero_iff_exists_isDiv hE l).1 hy
    obtain ⟨ρ, h, -, e⟩ := CurveSurfaceGroup.exists_eq_prod_pow_mul_pow_prime l f hf u hu.1 fun hi => hmax ⟨_, hi, fun i V => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        exact ⟨E V, (hu.2 V).symm⟩
      · simpa using hfd j V⟩
    obtain ⟨h1, h2⟩ := rep_sum_smul_and_isDiv_prod_pow hx hD (fun i => (ρ i : ℕ)) Finset.univ
    have h3 := isDiv_mul_add hu (isDiv_inv_neg h2)
    rw [← smul_neg, ← smul_add] at h3
    have h4 := (rep_eq_zero_iff_exists_eq_pow (divisorClass_rep_add hE (divisorClass_rep_neg h1)) h3).2 ⟨h, by rw [e]; field_simp [h2.1]⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨ρ, Finset.mem_univ _, (add_neg_eq_zero.1 h4).symm⟩)
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.pow_le_pow_right hl.out.pos (hb r f hf hfd)

theorem exists_finset_subset_tor_card_eq_pow (d : ℕ) (f : Fin d → X.F) (hf : Ind l f) (hfd : ∀ (i : Fin d) (V : Place k X.F), (l : ℤ) ∣ ord V (f i)) :
    ∃ S : Finset (J X), (S : Set (J X)) ⊆ Tor X l ∧ S.card = l ^ d := by
  classical
  choose x D hx hD using fun i : Fin d => exists_rep_isDiv_smul_of_dvd_ord (hf.1 i) (hfd i)
  have hl' : ∀ i : Fin d, l • x i = 0 := fun i => (nsmul_eq_zero_iff_exists_isDiv (hx i) l).2 ⟨_, hD i⟩
  refine ⟨Finset.univ.image fun ρ : Fin d → Fin l => ∑ i : Fin d, (ρ i : ℕ) • x i, fun y hy => ?_, ?_⟩
  · obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    show l • _ = 0
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, hl', smul_zero]
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    intro ρ ρ' e
    obtain ⟨h1, h2⟩ := rep_sum_smul_and_isDiv_prod_pow hx hD (fun i => ρ i + (l - ρ' i)) Finset.univ
    have h3 : ∑ i : Fin d, ((ρ i : ℕ) + (l - ρ' i)) • x i = 0 := by
      have h4 : ∑ i : Fin d, ((ρ' i : ℕ) + (l - ρ' i)) • x i = 0 := Finset.sum_eq_zero fun i _ => by
        rw [Nat.add_sub_cancel' (ρ' i).2.le, hl']
      simp only [add_smul, Finset.sum_add_distrib] at h4 ⊢
      rw [show ∑ i : Fin d, (ρ i : ℕ) • x i = ∑ i : Fin d, (ρ' i : ℕ) • x i from e, h4]
    have h5 := hf.2 _ ((rep_eq_zero_iff_exists_eq_pow h1 h2).1 h3)
    funext i
    obtain ⟨c, hc⟩ := h5 i
    have a1 := (ρ i).2
    have a2 := (ρ' i).2
    have hc1 : c = 1 := by
      have b1 : 0 < l * c := by omega
      have b2 : l * c < l * 2 := by omega
      have b3 := Nat.lt_of_mul_lt_mul_left b2
      rcases c with _ | c
      · simp at b1
      · omega
    rw [hc1] at hc
    exact Fin.ext (by omega)

theorem picTorsionPairing_Dic : Dic_Cut := fun _ _ _ _ _ _ d => ⟨tor_finite_and_ncard_le_pow d, exists_finset_subset_tor_card_eq_pow d⟩

end
end AbsoluteGrothendieck.PicTorsionPairing
