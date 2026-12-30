import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.CurveGap
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusPoints.Main
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity.ArtinCharacter
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter WittVector
theorem as {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p] (h : ∀ c : R, ∃ x, x ^ p - x = c) (w : WittVector p R) : ∃ y, frobenius y - y = w := by
  choose r hr using h
  let nx : WittVector p R → WittVector p R := fun w => (w - (frobenius (teichmuller p (r (w.coeff 0))) - teichmuller p (r (w.coeff 0)))).shift 1
  let y : WittVector p R → WittVector p R := fun w => WittVector.mk p fun i => r ((nx^[i] w).coeff 0)
  have h1 : ∀ w, y w = teichmuller p (r (w.coeff 0)) + verschiebung (y (nx w)) := fun w => by
    ext i
    rw [coeff_add_of_disjoint _ _ _ fun n => by cases n <;> simp [teichmuller_coeff_pos]]
    cases i <;> simp [y, teichmuller_coeff_pos]
  have h2 : ∀ w, frobenius (y w) - y w - w = verschiebung (frobenius (y (nx w)) - y (nx w) - nx w) := fun w => by
    have := eq_iterate_verschiebung (n := 1) (x := w - (frobenius (teichmuller p (r (w.coeff 0))) - teichmuller p (r (w.coeff 0)))) fun i hi => by
      obtain rfl : i = 0 := by omega
      simp only [← constantCoeff_apply, map_sub]; simp [hr]
    change _ = verschiebung (nx w) at this
    rw [map_sub, map_sub, verschiebung_frobenius_comm, ← this, h1 w, map_add]; ring
  refine ⟨y w, sub_eq_zero.1 (WittVector.ext fun i => ?_)⟩
  induction i generalizing w with
  | zero => rw [h2, verschiebung_coeff_zero]; simp
  | succ i ih => rw [h2, verschiebung_coeff_succ, ih]; simp
theorem fp {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] [IsDomain R] [CharP R p] {w : WittVector p R} (h : frobenius w = w) : ∃ t : WittVector p (ZMod p), WittVector.map (ZMod.castHom dvd_rfl R) t = w := by
  have : ∀ i, ∃ t, ZMod.castHom (dvd_refl p) R t = w.coeff i := fun i => (Polynomial.splits_iff_card_roots.2 (by
      rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]; rfl)).mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) Fintype.one_lt_card)
        (i := ZMod.castHom (dvd_refl p) R) (by simp [← coeff_frobenius_charP, h])
  choose t ht using this
  exact ⟨WittVector.mk p t, WittVector.ext fun i => by simpa using ht i⟩
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
theorem chi (hb : Base ka kb l) {p f : ℕ} [hp : Fact p.Prime] (hq : Nat.card ka = p ^ f) (ψ : AddChar (WittVector p kb) (PadicAlgCl l)) {j : ℕ} (hj : ∀ w, ψ (p ^ j • w) = 1) (F : A) :
    ∃ χ : FractionFieldGaloisGroup A →* PadicAlgCl l, IsLocallyConstant χ ∧ ∀ n (z : A →ₐ[ka] kb) g, Frb z n g → χ g⁻¹ = ψ (∑ i ∈ Finset.range (f * n), teichmuller p (z F ^ p ^ i)) := by
  have := hb.1
  have := Fintype.ofFinite ka
  have : CharP ka p := charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hq)
  have : CharP kb p := charP_of_injective_algebraMap' ka p
  have : CharP (Ab A) p := charP_of_injective_ringHom ((algebraMap A (Ab A)).comp (algebraMap ka A)).injective p
  obtain ⟨y, hy⟩ := as (p := p) (R := Ab A) (fun c => by
    have hm : (Polynomial.X ^ p - (Polynomial.X + Polynomial.C c)).Monic := Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X_add_C]; exact_mod_cast hp.out.one_lt)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero (FractionFieldClosure A) (Polynomial.X ^ p - (Polynomial.X + Polynomial.C c)) (by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rw [Polynomial.degree_X_add_C, Polynomial.degree_X_pow]; exact_mod_cast hp.out.one_lt), Polynomial.degree_X_pow]
      exact_mod_cast hp.out.ne_zero)
    refine ⟨⟨x, isIntegral_trans (A := Ab A) x ⟨_, hm, hx⟩⟩, Subtype.ext ?_⟩
    simp at hx; change x ^ p - x = c; linear_combination hx) (teichmuller p (algebraMap A _ F))
  let s : FractionFieldGaloisGroup A → WittVector p (Ab A) →+* WittVector p (Ab A) := fun g => WittVector.map (RigD.ab g).toRingHom
  have cf : ∀ {S : Type} [CommRing S] [CharP S p] (φ : Ab A →+* S) (w : WittVector p (Ab A)), WittVector.map φ (frobenius w) = frobenius (WittVector.map φ w) := fun φ w => by ext; simp
  have cz : ∀ {S : Type} [CommRing S] [CharP S p] (φ : Ab A →+* S) (w : WittVector p (ZMod p)), WittVector.map φ (WittVector.map (ZMod.castHom dvd_rfl _) w) = WittVector.map (ZMod.castHom dvd_rfl S) w := fun φ w =>
    WittVector.ext fun i => RingHom.congr_fun (RingHom.ext_zmod (φ.comp (ZMod.castHom dvd_rfl _)) _) _
  choose t ht using fun g => fp (w := s g y - y) (by
    have := congrArg (s g) hy
    rw [map_sub, cf, map_teichmuller] at this
    erw [PtsA.ab_alg] at this
    rw [map_sub]; linear_combination this - hy)
  have ti := map_injective (p := p) _ (ZMod.castHom (dvd_refl p) (Ab A)).injective
  have t1 : ∀ g h, t (g * h) = t g + t h := fun g h => ti (by
    rw [map_add, ← cz (RigD.ab g).toRingHom (t h), ht, ht, ht, map_sub, show s (g * h) y = s g (s h y) from rfl]; ring)
  have t0 : t 1 = 0 := by simpa using t1 1 1
  let χ : FractionFieldGaloisGroup A →* PadicAlgCl l := ⟨⟨fun g => ψ (WittVector.map (ZMod.castHom dvd_rfl kb) (t g⁻¹)), by simp [t0]⟩, fun a b => by simp [t1, ψ.map_add_eq_mul, mul_comm]⟩
  refine ⟨χ, (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, fun n z g hg => ?_⟩
  · filter_upwards [(Filter.eventually_all_finset (Finset.range j)).2 fun i _ => ((FrobeniusDegreeDensity.lc (y.coeff i : FractionFieldClosure A)).comp_continuous continuous_inv).eventually_eq g] with h H
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 ((mem_span_p_pow_iff_le_coeff_eq_zero (t h⁻¹ - t g⁻¹) j).2 fun i hi => (ZMod.castHom (dvd_refl p) (Ab A)).injective (by
      rw [← map_coeff, map_sub, ht, ht, map_zero, sub_sub_sub_cancel_right]
      exact le_coeff_eq_iff_le_sub_coeff_eq_zero.1 (fun i hi => Subtype.ext (H i (Finset.mem_range.2 hi))) i hi))
    change ψ _ = ψ _
    have := hj (WittVector.map (ZMod.castHom dvd_rfl kb) u)
    rw [eq_add_of_sub_eq hu, map_add, ψ.map_add_eq_mul, ← one_mul (ψ (WittVector.map _ (t g⁻¹))), ← mul_assoc, mul_one, ← this]; simp
  · obtain ⟨ph, h1, h2⟩ := PtsA.Frb_iff_exists_ringHom.1 hg
    refine congrArg ψ ?_
    rw [inv_inv, ← cz ph, ht, map_sub, Finset.sum_congr rfl (g := fun i => WittVector.map (iterateFrobenius kb p (i + 1)) (WittVector.map ph y) - WittVector.map (iterateFrobenius kb p i) (WittVector.map ph y)) fun i _ => ?_,
      Finset.sum_range_sub fun i => WittVector.map (iterateFrobenius kb p i) (WittVector.map ph y)]
    · congr 1 <;> ext i
      · exact (h2 _).trans (by rw [hq, ← pow_mul]; simp [ iterateFrobenius_def])
      · simp
    · rw [← h1, ← iterateFrobenius_def, ← map_teichmuller, ← map_teichmuller, ← hy, map_sub, map_sub]
      congr 1; ext; simp [iterateFrobenius_def, ← pow_mul, pow_succ']
theorem _root_.PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.artin_teichmullerTraceCharacters_holds : TeichmullerTraceCharacters := by
  intro ka kb σ _ _ _ _ l p f _ _ Λ L hb hq hL I _
  obtain ⟨a, -, hN, -⟩ := (pts_holds ka kb l (MvPolynomial σ ka ⧸ I) hb inferInstance).1 1 one_ne_zero
  obtain ⟨χ, h1, h2⟩ : ∃ χ : FractionFieldGaloisGroup (MvPolynomial σ ka ⧸ I) →* PadicAlgCl l, IsLocallyConstant χ ∧ ∀ n (z : _ →ₐ[ka] kb) g, Frb z n g → χ g⁻¹ =
      (L.map fun y => y.1 (∑ i ∈ Finset.range (f * n), teichmuller p (z (Ideal.Quotient.mk I y.2) ^ p ^ i))).prod := by
    induction L with
    | nil => exact ⟨1, .const _, fun _ _ _ _ => rfl⟩
    | cons x L ih =>
      obtain ⟨χ, a1, a2⟩ := ih fun y hy => hL y (by simp [hy])
      obtain ⟨j, hj⟩ := hL x (by simp)
      obtain ⟨χ', b1, b2⟩ := chi hb hq x.1 hj (Ideal.Quotient.mk I x.2)
      exact ⟨χ' * χ, b1.mul a1, fun n z g hg => by rw [List.map_cons, List.prod_cons, ← a2 n z g hg, ← b2 n z g hg]; rfl⟩
  have := h1.range_finite.to_subtype
  let R := mk (d := 1) ((scalar (Fin 1)).toMonoidHom.comp χ) fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact ⟨h1.continuous, _, IntermediateField.finiteDimensional_adjoin (S := Set.range χ) fun x _ => Algebra.IsIntegral.isIntegral x, fun g => IntermediateField.subset_adjoin _ _ ⟨g, rfl⟩⟩
  have tr : ∀ g, (M R g).trace = χ g := fun g => trace_fin_one _
  have u : ∀ g, IsUnit (χ g) := fun g => (Group.isUnit g).map χ
  have hu : R.Unr kb ka a := fun z _ g hg => inv_eq_one.1 ((map_inv _ _).symm.trans (M_one.2 (by
    change scalar (Fin 1) (χ g⁻¹) = 1; simp [h2 0 z g hg])))
  refine ⟨a, hN, [(1, 1, R)], List.forall_mem_singleton.2 ⟨one_ne_zero, isAlgebraic_one, ⟨le_rfl, eq_top_iff.2 ((simple_one (A := MvPolynomial σ ka ⧸ I)).2.ge.trans (Submodule.span_mono ?_))⟩,
    h1.range_finite.subset ?_, hu, fun io n hn z hz x hx => ?_⟩, fun n hn z hz => ?_⟩
  · rintro _ ⟨g, rfl⟩; exact ⟨1, map_one (M R)⟩
  · rintro _ ⟨g, rfl⟩; exact ⟨g, (det_fin_one (scalar (Fin 1) (χ g))).symm⟩
  · have : IsPureOfModulus ka kb R a io 1 := fun n _ z _ g _ x hx => by
      rw [ps_inj (zero_notMem_system_eigenvalues R g⁻¹) (C := {χ g⁻¹}) (by simpa using (u _).ne_zero.symm) 0 fun n _ => by rw [powerSum_eigenvalues_eq_trace_pow, tr, ps_single, map_pow], Multiset.mem_singleton] at hx
      have : IsOfFinOrder (χ.toHomUnits g⁻¹) := finite_powers.1 ((h1.range_finite.preimage Units.val_injective.injOn).subset (by rintro _ ⟨k, rfl⟩; exact ⟨g⁻¹ ^ k, by simp⟩))
      rw [hx, one_pow]; exact ((io.toMonoidHom.comp (Units.coeHom _)).isOfFinOrder this).norm_eq_one
    simp [this.ev hn hz x hx]
  · obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ pts_holds hb hN hz
    have e : ∀ P, MvPolynomial.aeval (fun i => z (Ideal.Quotient.mk I (MvPolynomial.X i))) P = z (Ideal.Quotient.mk I P) :=
      AlgHom.congr_fun (MvPolynomial.algHom_ext (g := z.comp (Ideal.Quotient.mkₐ ka I)) fun i => by simp)
    simp only [e, ← h2 n z g hg, List.map_singleton, List.sum_singleton, tr_eq pts_holds hb hN hu hz.1 hg, tr]; simp
end PadicSections.G.FunctionFieldLanglands.GenericPurity.ArtinCharacter
