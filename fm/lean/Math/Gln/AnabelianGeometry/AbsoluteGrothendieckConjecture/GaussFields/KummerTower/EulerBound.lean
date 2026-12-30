import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.FiniteLevelStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.DiscriminantBounds.Main

open Polynomial

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.H0

universe u

section Normed

variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Field L] [Algebra K L] [FiniteDimensional K L]

variable (K) in
def normUnitBallSubring : Subring K where
  carrier := {a | ‖a‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; nlinarith [norm_nonneg a, norm_nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem spectralNorm_map_mul_eq (a b : L) :
    spectralNorm K L (a * b) = spectralNorm K L a * spectralNorm K L b :=
  spectralAlgNorm_mul a b

variable (K L) in
def spectralUnitBallSubring : Subring L where
  carrier := {y | spectralNorm K L y ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, spectralNorm_map_mul_eq] at *
    nlinarith [spectralNorm_nonneg (K := K) a, spectralNorm_nonneg (K := K) b]
  one_mem' := by simp [spectralNorm_one]
  add_mem' {a b} ha hb :=
    (isNonarchimedean_spectralNorm (K := K) (L := L) a b).trans (max_le ha hb)
  zero_mem' := by simp [spectralNorm_zero]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic a)]; exact ha

theorem norm_algebraTrace_le_one {w : L} (hw : spectralNorm K L w ≤ 1) : ‖Algebra.trace K L w‖ ≤ 1 := by
  have hm : ∀ n, ‖(minpoly K w).coeff n‖ ≤ 1 :=
    (spectralValue_le_one_iff (minpoly.monic (Algebra.IsIntegral.isIntegral w))).1 hw
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, norm_mul, norm_neg]
  have h1 : ‖((Module.finrank (IntermediateField.adjoin K {w}) L : ℕ) : K)‖ ≤ 1 :=
    IsUltrametricDist.norm_natCast_le_one K _
  have h2 : ‖(minpoly K w).nextCoeff‖ ≤ 1 := by
    rw [nextCoeff]; split_ifs
    · simp
    · exact hm _
  nlinarith [norm_nonneg ((Module.finrank (IntermediateField.adjoin K {w}) L : ℕ) : K),
    norm_nonneg (minpoly K w).nextCoeff]

theorem euler_derivative_mul_mem_adjoin_unitBall (x : L) (F : K[X]) (hF : F.Monic) (hFc : ∀ i, ‖F.coeff i‖ ≤ 1)
    (hFx : aeval x F = 0) (hx : Algebra.adjoin K {x} = ⊤) :
    (∀ i, ‖(minpoly K x).coeff i‖ ≤ 1) ∧ ∀ z : L, spectralNorm K L z ≤ 1 →
      aeval x (derivative F) * z ∈ polynomialAdjoinSubring (normUnitBallSubring K) x := by
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  obtain ⟨G, hG⟩ := minpoly.dvd K x hFx
  have hGm : G.Monic := by
    rw [hG] at hF; exact (minpoly.monic hint).of_mul_monic_left hF
  obtain ⟨hmc, hGc⟩ := gaussDiv_aux F (minpoly K x) G (minpoly.monic hint) hGm hFc hG
  have hx1 : spectralNorm K L x ≤ 1 := (spectralValue_le_one_iff (minpoly.monic hint)).2 hmc
  refine ⟨hmc, fun z hz => ?_⟩
  exact derivative_multiple_mul_mem_polynomialAdjoinSubring (normUnitBallSubring K) x hx hmc F G hG hGc z (fun i =>
    norm_algebraTrace_le_one (mul_mem (show z ∈ spectralUnitBallSubring K L from hz)
      (pow_mem (show x ∈ spectralUnitBallSubring K L from hx1) i)))

end Normed

theorem modByMonic_mem {R : Type*} [CommRing R] (O : Subring R) {p q : R[X]} (hq : q.Monic)
    (hp : ∀ i, p.coeff i ∈ O) (hqc : ∀ i, q.coeff i ∈ O) (i : ℕ) : (p %ₘ q).coeff i ∈ O := by
  obtain ⟨P, hP⟩ := (mem_lifts p).1
    ((lifts_iff_coeff_lifts (f := O.subtype) p).2 (fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩))
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := O.subtype) q).2 (fun n => ⟨⟨q.coeff n, hqc n⟩, rfl⟩)) hq
  rw [← hP, ← hQ, ← map_modByMonic _ hQm, coeff_map]
  exact SetLike.coe_mem _

theorem powerBasis_repr_aeval_eq_coeff {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (pb : PowerBasis R S)
    (q : R[X]) (hq : q.natDegree < pb.dim) (i : Fin pb.dim) :
    pb.basis.repr (aeval pb.gen q) i = q.coeff i := by
  rw [aeval_eq_sum_range' hq, Finset.sum_range (fun j => q.coeff j • pb.gen ^ j)]
  have h : (∑ j : Fin pb.dim, q.coeff (j : ℕ) • pb.gen ^ (j : ℕ)) =
      ∑ j : Fin pb.dim, (fun j : Fin pb.dim => q.coeff (j : ℕ)) j • pb.basis j := by
    simp [pb.coe_basis]
  rw [h, pb.basis.repr_sum_self]

section Scale

variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Field L] [Algebra K L] [FiniteDimensional K L]

theorem euler_norm_repr_derivative_mul_le (pb : PowerBasis K L) (F : K[X]) (hF : F.Monic)
    (hFc : ∀ i, ‖F.coeff i‖ ≤ 1) (hFx : aeval pb.gen F = 0) (a : L) (c : K) (hc : c ≠ 0)
    (hac : spectralNorm K L a ≤ ‖c‖) (i : Fin pb.dim) :
    ‖pb.basis.repr (aeval pb.gen (derivative F) * a) i‖ ≤ ‖c‖ := by
  obtain ⟨hmc, hE⟩ := euler_derivative_mul_mem_adjoin_unitBall pb.gen F hF hFc hFx pb.adjoin_gen_eq_top
  have hc' : algebraMap K L c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have hz : spectralNorm K L (algebraMap K L c⁻¹ * a) ≤ 1 := by
    rw [spectralNorm_map_mul_eq, spectralNorm_extends, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hc)]
    simpa using hac
  obtain ⟨p, hp, hpe⟩ := (mem_polynomialAdjoinSubring_iff _ _ _).1 (hE _ hz)
  have hint : IsIntegral K pb.gen := Algebra.IsIntegral.isIntegral _
  have hm1 : minpoly K pb.gen ≠ 1 := by
    intro h
    have := minpoly.natDegree_pos hint
    rw [h, natDegree_one] at this
    exact lt_irrefl _ this
  have hdeg : (p %ₘ minpoly K pb.gen).natDegree < pb.dim := by
    rw [← pb.natDegree_minpoly]; exact natDegree_modByMonic_lt p (minpoly.monic hint) hm1
  have heq : aeval pb.gen (derivative F) * a = c • aeval pb.gen (p %ₘ minpoly K pb.gen) := by
    rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval K _), hpe,
      Algebra.smul_def, map_inv₀]
    field_simp
  have h1 : ‖(p %ₘ minpoly K pb.gen).coeff i‖ ≤ 1 :=
    modByMonic_mem (normUnitBallSubring K) (minpoly.monic hint) hp hmc i
  rw [heq, map_smul, Finsupp.smul_apply, smul_eq_mul, powerBasis_repr_aeval_eq_coeff pb _ hdeg, norm_mul]
  nlinarith [norm_nonneg c, norm_nonneg ((p %ₘ minpoly K pb.gen).coeff i)]

end Scale

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

theorem isCompatiblePowRoots_pow_eq {a : CC} {r : ℕ → CC} (h : isCompatiblePowRoots p a r) (n : ℕ) :
    r n ^ (p ^ n) = a := by
  induction n with
  | zero => simpa using h.1
  | succ n ih => rw [pow_succ', pow_mul, h.2 n, ih]

theorem exists_constant_norm_mem_Ico (S : gaussFieldSetting p CC) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ c ∈ S.C', s ≤ ‖c‖ ∧ ‖c‖ < t := by
  have := S.C'_algClosed
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hts : 1 < t / s := by rw [one_lt_div hs]; exact hst
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (p : ℝ) hts
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; rw [pow_zero] at hm; linarith
    · exact h
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq ((p : S.C')⁻¹) hm0
  have hu' : ((u : CC)) ^ m = ((p : CC))⁻¹ := by
    have := congrArg (fun w : S.C' => (w : CC)) hu
    simpa using this
  have hlm : ‖(u : CC)‖ ^ m = p := by
    rw [← norm_pow, hu', norm_inv, S.norm_p, inv_inv]
  have hl1 : 1 < ‖(u : CC)‖ := by
    by_contra h; push Not at h
    have : ‖(u : CC)‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) h
    linarith
  have hlt : ‖(u : CC)‖ < t / s := by
    by_contra h; push Not at h
    have : (t / s) ^ m ≤ ‖(u : CC)‖ ^ m := pow_le_pow_left₀ (by positivity) h m
    linarith
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hs hl1
  refine ⟨(u : CC) ^ (n + 1), Subfield.zpow_mem S.C' u.2 _, ?_, ?_⟩
  · rw [norm_zpow]; exact hn2.le
  · have hl0 : ‖(u : CC)‖ ≠ 0 := by positivity
    rw [norm_zpow, zpow_add_one₀ hl0]
    calc ‖(u : CC)‖ ^ n * ‖(u : CC)‖ ≤ s * ‖(u : CC)‖ := by gcongr
      _ < s * (t / s) := by gcongr
      _ = t := by field_simp

open scoped IntermediateField in
theorem EulerTower_at_thm [IsUltrametricDist CC] [CompleteSpace CC]
    (S : gaussFieldSetting p CC) : eulerExpansionTowerAt S := by
  intro r hr n a ha
  set K0 : Subfield CC := Subfield.closure ((S.C' : Set CC) ∪ Set.range (fun i => r i n))
    with hK0
  set K : Subfield CC := K0.topologicalClosure with hKdef
  have hKset : (K : Set CC) = baseRootTowerLevel S r n := rfl
  have hKc : IsClosed (K : Set CC) := K0.isClosed_topologicalClosure
  have hK0K : K0 ≤ K := K0.le_topologicalClosure
  have hC'K : ∀ c ∈ S.C', c ∈ K := fun c hc => hK0K (Subfield.subset_closure (Or.inl hc))
  have hrK : ∀ i, r i n ∈ K := fun i => hK0K (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  have hFF0K : ∀ b ∈ S.FF0, b ∈ K := by
    intro b hb
    have hb' : b ∈ closure (Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y) : Set CC) := by
      rw [← S.FF0_eq]; exact hb
    have hle : Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y) ≤ K := by
      rw [Subfield.closure_le]
      rintro w (hw | ⟨i, rfl⟩)
      · exact hC'K w hw
      · rw [← isCompatiblePowRoots_pow_eq ((hr i)) n]; exact pow_mem (hrK i) _
    exact closure_minimal (fun w hw => hle hw) hKc hb'
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpK : ((p : CC))⁻¹ ∈ K := inv_mem (natCast_mem K p)
  let _ : NontriviallyNormedField K :=
    { (inferInstance : NormedField K) with
      non_trivial := ⟨⟨((p : CC))⁻¹, hpK⟩, by
        change 1 < ‖((p : CC))⁻¹‖
        rw [norm_inv, S.norm_p, inv_inv]; exact hp1⟩ }
  have : CompleteSpace K := hKc.completeSpace_coe
  have hFl : S.F ∈ Polynomial.lifts K.subtype :=
    (lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, hFF0K _ (S.F_coeff j).1⟩, rfl⟩
  obtain ⟨FK, hFKmap, hFKdeg, hFKm⟩ := lifts_and_natDegree_eq_and_monic hFl S.F_monic
  have hFKc : ∀ j, ‖FK.coeff j‖ ≤ 1 := fun j => by
    have := (S.F_coeff j).2
    rw [← hFKmap, coeff_map] at this
    exact this
  have hmapF : FK.map (algebraMap K CC) = S.F := hFKmap
  have hFKx : aeval S.x FK = 0 := by
    rw [aeval_def, ← eval_map, hmapF]; exact S.F_root
  have hxK : IsIntegral K S.x := ⟨FK, hFKm, by rw [← aeval_def]; exact hFKx⟩
  have hfd : FiniteDimensional K K⟮S.x⟯ := IntermediateField.adjoin.finiteDimensional hxK
  let pb := IntermediateField.adjoin.powerBasis hxK
  let f : AbsoluteValue K⟮S.x⟯ ℝ :=
    { toFun := fun b => ‖(b : CC)‖
      map_mul' := fun a b => by simp
      nonneg' := fun a => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le (a : CC) b }
  have hsn : ∀ w : K⟮S.x⟯, spectralNorm K K⟮S.x⟯ w = ‖(w : CC)‖ := fun w =>
    (spectralNorm_unique_field_norm_ext (K := K) (L := K⟮S.x⟯) (f := f) (fun k => rfl) w).symm
  have hcoe : ∀ q : K[X], ((aeval pb.gen q : K⟮S.x⟯) : CC) = aeval S.x q := fun q => by
    have := aeval_algebraMap_apply CC pb.gen q
    exact this.symm
  have hFKgen : aeval pb.gen FK = 0 := by
    apply Subtype.ext
    rw [hcoe, hFKx]; rfl
  have hbound : ∀ w : K⟮S.x⟯, ∀ i,
      ‖pb.basis.repr (aeval pb.gen (derivative FK) * w) i‖ ≤ ‖(w : CC)‖ := by
    intro w i
    by_contra hlt
    push Not at hlt
    by_cases hw : w = 0
    · rw [hw, mul_zero, map_zero, Finsupp.zero_apply, norm_zero] at hlt
      exact lt_irrefl _ (lt_of_le_of_lt (norm_nonneg _) hlt)
    have hwpos : 0 < ‖(w : CC)‖ := norm_pos_iff.2 (fun h => hw (Subtype.ext h))
    obtain ⟨c, hcC, hc1, hc2⟩ := exists_constant_norm_mem_Ico S hwpos hlt
    have hcK : c ∈ K := hC'K c hcC
    have hc0 : (⟨c, hcK⟩ : K) ≠ 0 := by
      intro h
      have h' : c = 0 := congrArg Subtype.val h
      rw [h', norm_zero] at hc1; linarith
    have := euler_norm_repr_derivative_mul_le pb FK hFKm hFKc hFKgen w ⟨c, hcK⟩ hc0 (by rw [hsn]; exact hc1) i
    exact lt_irrefl _ (lt_of_le_of_lt this hc2)
  have hKL : ∀ k ∈ K, k ∈ K⟮S.x⟯ := fun k hk => IntermediateField.algebraMap_mem K⟮S.x⟯ ⟨k, hk⟩
  have hxL : S.x ∈ K⟮S.x⟯ := IntermediateField.mem_adjoin_simple_self K S.x
  have hFFL : ∀ b ∈ S.FF, b ∈ K⟮S.x⟯ := by
    intro b hb
    rw [S.FF_eq] at hb
    have hle : Subfield.closure ((S.FF0 : Set CC) ∪ {S.x}) ≤ K⟮S.x⟯.toSubfield := by
      rw [Subfield.closure_le]
      rintro w (hw | hw)
      · exact hKL w (hFF0K w hw)
      · rw [Set.mem_singleton_iff.1 hw]; exact hxL
    exact hle hb
  have hLclosed : IsClosed ((K⟮S.x⟯ : IntermediateField K CC) : Set CC) := by
    have : FiniteDimensional K (K⟮S.x⟯.toSubalgebra.toSubmodule) := hfd
    exact (K⟮S.x⟯.toSubalgebra.toSubmodule).closed_of_finiteDimensional
  have haL : a ∈ K⟮S.x⟯ := by
    have hle : Subfield.closure ((S.FF : Set CC) ∪ Set.range fun i => r i n) ≤
        K⟮S.x⟯.toSubfield := by
      rw [Subfield.closure_le]
      rintro w (hw | ⟨i, rfl⟩)
      · exact hFFL w hw
      · exact hKL _ (hrK i)
    exact closure_minimal (fun w hw => hle hw) hLclosed ha
  set w : K⟮S.x⟯ := ⟨a, haL⟩ with hwdef
  set e := pb.basis.repr (aeval pb.gen (derivative FK) * w) with hedef
  have hdim : pb.dim ≤ S.F.natDegree := by
    rw [IntermediateField.adjoin.powerBasis_dim, ← hFKdeg]
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K S.x hFKm.ne_zero hFKx)
  have hde : S.de = ((aeval pb.gen (derivative FK) : K⟮S.x⟯) : CC) := by
    rw [hcoe, gaussFieldSetting.de, aeval_def, ← eval_map, ← derivative_map, hmapF]
  have hsum : ((aeval pb.gen (derivative FK) * w : K⟮S.x⟯) : CC) =
      ∑ j : Fin pb.dim, ((e j : K) : CC) * S.x ^ (j : ℕ) := by
    have := congrArg (fun v : K⟮S.x⟯ => (v : CC))
      (pb.basis.sum_repr (aeval pb.gen (derivative FK) * w))
    rw [← this, IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pb.coe_basis, IntermediateField.coe_smul, IntermediateField.coe_pow]
    rfl
  refine ⟨fun j => if h : j < pb.dim then ((e ⟨j, h⟩ : K) : CC) else 0, fun j => ?_, ?_⟩
  · by_cases h : j < pb.dim
    · simp only [h, dif_pos]
      exact ⟨hKset ▸ (e ⟨j, h⟩).2, hbound w ⟨j, h⟩⟩
    · simp only [h, dif_neg, not_false_eq_true, norm_zero]
      refine ⟨?_, norm_nonneg a⟩
      rw [← hKset]; exact zero_mem K
  · have hlhs : S.de * a = ((aeval pb.gen (derivative FK) * w : K⟮S.x⟯) : CC) := by
      rw [hde]; rfl
    rw [hlhs, hsum, ← Finset.sum_subset (Finset.range_mono hdim) (fun j _ hj => by
      simp only [Finset.mem_range] at hj; simp [hj]), Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.isLt]

theorem EulerTower_thm : eulerExpansionTower.{u} := by
  intro p _ CC _ _ _ _ _ S
  exact EulerTower_at_thm S

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
