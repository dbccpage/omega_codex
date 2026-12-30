import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.VirtualRepresentations.OpenNormalKernel
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.VirtualRepresentations.StableLattice
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.VirtualRepresentations.DegreeOneElement
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HE HR TraceDivisibilityCharacters.KOfA TraceDivisibilityCharacters.KOfC DegreeCharacterDensity SlopeDecompositionMain VirtualRepresentationBasic OpenNormalKernel StableLattice₂ DegreeOneElement PadicUnitBallPreimage
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K}
private theorem one (ok : IsAdmissibleCurveCoordinates C ka S) {e : ℕ} (he : 1 ≤ e) {R : Type} [CommRing R] (ρ : OO C.p →+* R) {c : ℕ} (hc : (C.p : R) ^ c = 0) [CompactSpace (ConstantExtensionFixingSubgroup C e)]
    (τ : MatrixRepresentation₂ (PadicAlgCl C.p) (ConstantExtensionFixingSubgroup C e)) (hτ : τ.HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra C.p (Ine C S e))) (u : PadicAlgCl C.p) : IsVirtualRepWithOpenKernel (ProductFormulaTraceTheory.InertiaOff₂ S) (ConstantExtensionFixingSubgroup C e) fun g P => ∃ (h : g ∈ ConstantExtensionFixingSubgroup C e) (k : ℕ) (s : _),
      Fr C.p g⁻¹ s (C.f * (e * k)) ∧ P = pp ((((τ.charpolyRoots₂ ⟨g, h⟩).map (u ^ k * ·)).filter (‖·‖ = 1)).map (rd ρ)) := by
  have n1 := TorsionDistinctUnits.eq1 e5_holds τ hτ
  obtain ⟨i1, i2, hf⟩ := chr ok
  have := AutomorphismDegreeMod.charP_cl (K := K) C.p
  by_cases hu : ‖u‖ = 1
  · obtain ⟨f, f1, f2, f3⟩ := lat ρ hc τ hτ
    obtain ⟨N, hN⟩ := expo _ (fd1 u)
    obtain ⟨N, hN⟩ : ∃ N : ℕ+, rd ρ u ^ (N : ℕ) = 1 := ⟨⟨_, Nat.mul_pos N.factorial_pos (pow_pos ok.1.pos c)⟩, hN R ρ c hc u (IntermediateField.mem_adjoin_simple_self _ u) hu⟩
    obtain ⟨d, -, d2, d3⟩ := deg ok he N
    let χ := (AddChar.zmodChar N hN).toMonoidHom.comp d
    have v := (IsVirtualRepTrivialOn.of (H := ⊤) (N := f.ker ⊓ d.ker) (f := f) ⟨f.map_one, fun a _ b _ => f.map_mul a b⟩ fun g hg => hg.1).tw χ (fun a _ b _ => χ.map_mul a b)
      fun g hg => by simp [χ, MonoidHom.mem_ker.1 hg.2]
    refine ⟨(f.ker ⊓ d.ker).map (ConstantExtensionFixingSubgroup C e).subtype, Subgroup.map_subtype_le _, (gc_open ok he).isOpenMap_subtype_val _ (f1.inter d2), fun g hg => ?_,
      (v.pull le_top (fun g => if h : g ∈ ConstantExtensionFixingSubgroup C e then ⟨g, h⟩ else 1) (fun _ _ => trivial) ?_ fun a ha b hb => ?_).mono le_rfl ?_⟩
    · obtain ⟨s, a, b⟩ := id hg
      refine ⟨⟨g, Iz_subset_Gc ok S he hg⟩, ⟨f2 ⟨s, a.1, a.2, b⟩, ?_⟩, rfl⟩
      have := d3 ⟨g, Iz_subset_Gc ok S he hg⟩ 0 fun x hx => by simpa using inertAt_fixes_constants ok.1 b hx
      rwa [map_inv, Nat.cast_zero, ofAdd_zero, inv_eq_one] at this
    · rintro _ ⟨g, hg, rfl⟩; simpa using hg
    · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb)]
      exact (inv_mul_cancel (⟨a * b, mul_mem ha hb⟩ : ConstantExtensionFixingSubgroup C e)).symm ▸ one_mem _
    · rintro g - _ ⟨h, k, s, hs, rfl⟩
      refine ⟨_, rfl, ?_⟩
      have := d3 ⟨g, h⟩⁻¹ k fun z ⟨M, hM, hz⟩ => AutomorphismDegreeMod.fr_apply C.p hs hM hz
      rw [inv_inv] at this
      have : χ ⟨g, h⟩ = rd ρ u ^ k := by
        simp only [χ, MonoidHom.comp_apply, this]; exact AddChar.zmodChar_apply' hN k
      rw [dif_pos h, f3, aeval_C_mul_X_pp, this, Multiset.filter_eq_self.2 (by simpa [hu] using n1 _), Multiset.map_map, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun b hb => reduction_pow_mul_of_norm_eq_one ρ hu (n1 _ b hb) k)
  · refine (IsVirtualRepWithOpenKernel.prod (gc_open ok he) (Iz_subset_Gc ok S he) (∅ : Finset Unit) (Y := fun _ _ _ => True) (by simp)).mono subset_rfl ?_
    rintro g - _ ⟨h, k, s, hs, rfl⟩
    have k0 : k ≠ 0 := by rintro rfl; simpa using hs.1
    rw [Multiset.filter_eq_nil.2 fun a ha => by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
      simpa [n1 _ b hb, pow_eq_one_iff_of_nonneg, k0] using hu]
    simp [pp]
theorem j8c_holds : J8c := by
  rintro - - hB - ka K _ _ _ C _ S PP r b e₀ A t ok hP ⟨⟨E, hE, fE⟩, fA⟩ hQ
  obtain ⟨j, hj⟩ := exists_ringHom_mem_iff_norm_le_one PP hP
  obtain rfl : PP = ball C.p j := ValuationSubring.ext _ _ hj
  obtain ⟨L, hL, hL'⟩ := KrasnerApproximation.bdd (p := C.p) (Module.finrank ℚ E * r)
  have := fd1 (j t)
  obtain ⟨N₀, hN₀⟩ := expo (L ⊔ IntermediateField.adjoin ℚ_[C.p] {j t}) inferInstance
  obtain ⟨e, e1, he⟩ := Nat.exists_infinite_primes (e₀ + N₀ + C.p + 1)
  obtain ⟨S', N, N', U, U', ga, ga', s1, sf, c1, c2, hq⟩ := hQ j e he (by omega)
  have ok' := okm ok s1 sf
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace (ConstantExtensionFixingSubgroup C e) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (gc_open ok he.pos)).isCompact
  choose τ t1 t2 using fun i => exists_matrixRep_with_frobenius_roots ok' (U i) (c1 i)
  choose τ' t1' t2' using fun i => exists_matrixRep_with_frobenius_roots ok' (U' i) (c2 i)
  let B : ℕ → ClosureCoordinateTuple C → Multiset (PadicAlgCl C.p) := fun n z => ((A n z).map (t.1 ^ n * ·)).map j
  have b1 : ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S' n, ∀ k, k ≠ 0 → B (n * k) z = (B n z).map (· ^ k) := fun n hn z hz k hk => by
    simp [B, (fA n hn z (mem_rationalChartPoints_of_subset s1 hz)).2.2.1 k (by omega), mul_pow, pow_mul]
  have b2 : ∀ k, ∀ z ∈ RationalChartPoints C S' (e * k), ∀ s (g : ConstantExtensionFixingSubgroup C e), ValuationLiesOverPoint C s z → Fr C.p g.1 s (C.f * (e * k)) →
      B (e * k) z + ∑ i, ((τ' i).charpolyRoots₂ g⁻¹).map ((j t ^ e * ga' i) ^ k * ·) = ∑ i, ((τ i).charpolyRoots₂ g⁻¹).map ((j t ^ e * ga i) ^ k * ·) := fun k z hz s g hs hg => by
    have := congrArg (Multiset.mapAddMonoidHom (j t ^ (e * k) * ·)) (hq _ (Nat.pos_of_mul_pos_left hg.1) ⟨k, rfl⟩ z hz)
    simp only [t2 _ _ z hz s g hs hg, t2' _ _ z hz s g hs hg, Nat.mul_div_cancel_left _ he.pos, map_add, map_sum] at this
    simpa [B, mul_pow, pow_mul, mul_assoc] using this
  set P := ‖(C.p : PadicAlgCl C.p)‖
  obtain ⟨k₀, k1, k2⟩ : ∃ k, 1 ≤ k ∧ ∀ i, ∀ x ∈ ({‖j t ^ e * ga i‖, ‖j t ^ e * ga i‖⁻¹} : Finset ℝ), x < 1 → x ^ k ≤ P :=
    ((Filter.eventually_ge_atTop 1).and (Filter.eventually_all.2 fun i => (Filter.eventually_all_finset _).2 fun x hx => Filter.eventually_imp_distrib_left.2 fun h =>
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by simp at hx; rcases hx with rfl | rfl <;> positivity) h).eventually (ge_mem_nhds p0))).exists
  obtain ⟨g₀, n₀, z₀, s₀, -, x1, x2, x3⟩ := (dense ok' he.pos).nonempty
  refine ⟨S', ((B (e * n₀) z₀).filter (‖·‖ = 1)).card, e * k₀, s1, sf, Nat.mul_pos he.pos k1, fun c hc => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_ringHom_quotient_extending_reduction j c
  have := RootsOfUnityModPrimePower.nontriv _ _ c hP hc
  have pc : (C.p : ball C.p j ⧸ Ideal.span {(C.p : ball C.p j) ^ c}) ^ c = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  let Y : GK K → Multiset _ → Prop := fun g D => ∃ n z s, z ∈ RationalChartPoints C S' n ∧ ValuationLiesOverPoint C s z ∧ Fr C.p g⁻¹ s (C.f * n) ∧ D = ((B n z).filter (‖·‖ = 1)).map (rd ρ)
  have y3 : ∀ g D, Y g D → ∀ a ∈ D, a ^ (N₀.factorial * C.p ^ c) = 1 := by
    rintro g _ ⟨n, z, s, hz, hs, hg, rfl⟩ a ha
    simp only [B, Multiset.mem_map, Multiset.mem_filter] at ha
    obtain ⟨_, ⟨⟨_, ⟨a, ha, rfl⟩, rfl⟩, h1⟩, rfl⟩ := ha
    have hn := Nat.pos_of_mul_pos_left hg.1
    refine hN₀ _ ρ c pc _ ?_ h1
    rw [map_mul, map_pow]
    exact mul_mem (pow_mem (le_sup_right (a := L) (IntermediateField.mem_adjoin_simple_self _ _)) _)
      (le_sup_left (a := L) (hL' _ ((fA n hn z (mem_rationalChartPoints_of_subset s1 hz)).1 ▸ dle j E _ (fE n hn _ (mem_rationalChartPoints_of_subset s1 hz)) a ha)))
  obtain ⟨M, m1, _, _, m2, m3, m4⟩ := (((IsVirtualRepWithOpenKernel.prod (gc_open ok he.pos) (Iz_subset_Gc ok S' he.pos) Finset.univ fun i _ => one ok' he.pos ρ pc (τ i) (t1 i) (j t ^ e * ga i)).div
    (IsVirtualRepWithOpenKernel.prod (gc_open ok he.pos) (Iz_subset_Gc ok S' he.pos) Finset.univ fun i _ => one ok' he.pos ρ pc (τ' i) (t1' i) (j t ^ e * ga' i))).mono subset_rfl
      (Z := fun g P => ∃ D, Y g D ∧ P = pp D) (by
    rintro g h _ ⟨_, ⟨n, z, s, hz, hs, hg, rfl⟩, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left (chr ok).2.2 ((fr_mem ok he.pos hg).1 (inv_mem h))
    refine ⟨_, ⟨_, fun i _ => ⟨h, k, s, hg, rfl⟩, ?_⟩, _, fun i _ => ⟨h, k, s, hg, rfl⟩, rfl⟩
    let F : Multiset (PadicAlgCl C.p) →+ _ := (Multiset.mapAddMonoidHom (rd ρ)).comp ⟨⟨Multiset.filter (‖·‖ = 1), rfl⟩, Multiset.filter_add _⟩
    have := congrArg F (b2 k z hz s ⟨g, h⟩⁻¹ hs hg)
    rw [inv_inv, map_add, map_sum, map_sum] at this
    rw [← multisetPolynomial_sum, ← multisetPolynomial_sum, ← multisetPolynomial_add₂]
    exact congrArg _ this)).nrm (conj_mem_inertia_set S')
  obtain ⟨m', V, V', v1, v2, v3⟩ := (brauer hB (ρ.comp ob) m1 he (Nat.Coprime.mul_right (he.coprime_factorial_of_lt (by omega))
    (Nat.Coprime.pow_right _ ((Nat.coprime_primes he ok.1).2 (by omega)))) (gc_pow ok he.pos) (by
      rintro g _ ⟨n, z, s, hz, hs, hg, rfl⟩ x
      have hn := Nat.pos_of_mul_pos_left hg.1
      refine ⟨n, _, _, galois_apply_mem_XQ x⁻¹ hz, valuationOverPoint_act _ hs, by convert fr_conj x⁻¹ _ _ hg using 1; group, ?_⟩
      simp only [B, inv_act ok hn (A n) (fun z hz => (fA n hn z hz).2.1) x⁻¹ (mem_rationalChartPoints_of_subset s1 hz)]) (by
      rintro g _ ⟨n, z, s, hz, hs, hg, rfl⟩ k hk
      refine ⟨n * k, z, s, mem_XQ_mul_of_mem ok hz k, hs, by rw [← inv_pow, ← mul_assoc]; exact fr_pow hg hk, ?_⟩
      rw [b1 n (Nat.pos_of_mul_pos_left hg.1) z hz k hk, Multiset.filter_map _ (· ^ k), Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr (Multiset.filter_congr fun a _ => by simp [pow_eq_one_iff_of_nonneg, hk]) fun a ha => ?_
      have := reduction_pow_mul_of_norm_eq_one ρ (x := a) (by simpa [pow_eq_one_iff_of_nonneg, hk] using (Multiset.mem_filter.1 ha).2) norm_one k
      rw [show rd ρ 1 = 1 from (reduction_coe₂ ρ 1).trans ρ.map_one, mul_one, mul_one] at this
      exact this.symm) y3 m4).out
    (fun g D h a ha => .of_pow_eq_one (y3 g D h a ha) (Nat.mul_pos N₀.factorial_pos (pow_pos ok.1.pos c)).ne') (g₀ := g₀.1⁻¹) ⟨_, _, _, x1, x2, by rwa [inv_inv], rfl⟩ (Multiset.card_map _ _)
  refine ⟨m', V, V', Subgroup.isOpen_mono v1 m2, Subgroup.isOpen_mono v2 m2, fun s a b g hg => ⟨v1 (m3 ⟨s, ⟨a, b⟩, hg⟩), v2 (m3 ⟨s, ⟨a, b⟩, hg⟩)⟩, fun n z hz s g hs hg => ⟨?_, fun a ha hv => ?_⟩⟩
  · rw [v3 _ _ ⟨n, z, s, hz, hs, by rwa [inv_inv], rfl⟩]
    simp only [B]
    rw [Multiset.filter_map _ j, Multiset.map_map, Multiset.map_map]
    congr 2
    refine Multiset.map_congr (Multiset.filter_congr fun a _ => (veq j a).symm) fun a ha => ?_
    have h : a ∈ ball C.p j := ((veq j a).1 (Multiset.mem_filter.1 ha).2).le
    rw [← hρ a h, ← reduction_coe₂]; rfl
  · have hg' := fr_pow hg he.ne_zero
    rw [mul_assoc, mul_comm n] at hg'
    have h1 := b2 n z (mul_comm n e ▸ mem_XQ_mul_of_mem ok hz e) s ⟨_, gc_pow ok he.pos g⟩ hs hg'
    rw [mul_comm e, b1 n (Nat.pos_of_mul_pos_left hg.1) z hz e he.ne_zero] at h1
    have h2 := h1 ▸ Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem j ha)))
    obtain ⟨i, -, h2⟩ := Multiset.mem_sum.1 h2
    obtain ⟨y, hy, h2⟩ := Multiset.mem_map.1 h2
    have h3 := congrArg norm h2
    rw [norm_mul, TorsionDistinctUnits.eq1 e5_holds _ (t1 i) _ y hy, mul_one, norm_pow, norm_pow] at h3
    simp only [vle, map_pow j, map_inv₀ j, map_natCast, norm_pow, norm_inv, pow_mul, ← h3, pow_right_comm _ n]
    simp only [← inv_pow]
    have := k2 i
    generalize hx : ‖j t ^ e * ga i‖ = x at this h3
    have x0 : 0 ≤ x := hx ▸ norm_nonneg _
    rcases lt_trichotomy x 1 with h | h | h
    · exact .inl (pow_le_pow_left₀ (by positivity) (this x (by simp) h) n)
    · exact (hv ((veq j a).2 (by simpa [h, eq_comm (a := (1 : ℝ)), pow_eq_one_iff_of_nonneg, he.ne_zero] using h3))).elim
    · exact .inr (pow_le_pow_left₀ (by positivity) (this x⁻¹ (by simp) (inv_lt_one_of_one_lt₀ h)) n)
end PadicSections.G.FunctionFieldLanglands
