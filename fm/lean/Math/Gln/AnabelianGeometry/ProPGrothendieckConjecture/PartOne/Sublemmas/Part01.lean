import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part09

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open PadicSections.B PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open PadicSections.G.ArtinSchreierPicard (OnK IsPrincipalDivisorOf)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
theorem exists_valuation_eq_pow_of_orders_dvd {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] {L : IntermediateField K F} (ff : IsFunField K L) {n : ℕ} {f : L} (h : HasDivisibleDivisor₂ K n f) (V : ValuationSubring F) (pl : IsPlaceTrivialOnConstants K V) :
    ∃ u ∈ L, V.valuation (f : F) = V.valuation u ^ n := by
  obtain ⟨E, f0, hE⟩ := h
  obtain ⟨-, un, -, -⟩ := curveLemma_CI1_Base K L ff
  have tr := valuation_isEquiv_comap_of_mem_iff (e := algebraMap L F) (U := V.comap (algebraMap L F)) (V := V) fun _ => Iff.rfl
  by_cases top : V.comap (algebraMap L F) = ⊤
  · refine ⟨1, one_mem L, ?_⟩
    rw [map_one, one_pow]
    have f0' : (f : F) ≠ 0 := fun o => f0 (Subtype.ext o)
    exact (valuation_eq_one_iff_mem_and_inv_mem₃ V f0').2 ⟨(top ▸ ValuationSubring.mem_top f : f ∈ V.comap (algebraMap L F)), (top ▸ ValuationSubring.mem_top f⁻¹ : f⁻¹ ∈ V.comap (algebraMap L F))⟩
  · let Q : HPlace K L := ⟨V.comap (algebraMap L F), fun c => pl.2 _ (isAlgebraic_algebraMap c), top⟩
    obtain ⟨t, ht⟩ := un Q
    have q := hE Q t ht
    refine ⟨((t ^ E Q : L) : F), (t ^ E Q).2, ?_⟩
    have e : Q.1.valuation f = Q.1.valuation ((t ^ E Q) ^ n) := by
      rw [q, map_pow, map_zpow₀, Finsupp.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]
    have e' := tr.val_eq.1 e
    rwa [Valuation.comap_apply, Valuation.comap_apply, map_pow, map_pow] at e'
theorem a2_of (mi : SecondReductionStatement₂) : A2 := by
  intro p _ κ F _ _ _ b L nj cv q fx M f o kk orf w
  obtain ⟨i₀, W₀⟩ := w
  obtain ⟨c, c0, c1, J', hJ⟩ := mi p (Qb p) κ L b M ⟨i₀, W₀⟩
  obtain ⟨S, eS⟩ := cv.1
  have ff := isFunField_of_cv_empty cv
  have f0 : f ≠ 0 := kk.choose_spec.1
  obtain ⟨θ, σ, n, g, gL, hθ, hJθ, n0, kv, θf, key⟩ := fx f ⟨f.2, fun e => f0 (Subtype.ext e), exists_valuation_eq_pow_of_orders_dvd ff kk⟩ (J' ∪ S.subtype (· ∈ L)) c c0 (by rwa [← nj])
  obtain ⟨τ, on, hτ⟩ := exists_restrict_aut_of_fix_generators eS θ σ.toRingEquiv hθ fun z m => hJθ ⟨z, eS ▸ subset_adjoin _ _ m⟩ (Finset.mem_union_right _ (Finset.mem_subtype.2 m))
  obtain ⟨G, G0, hG⟩ : ∃ G : L, G ≠ 0 ∧ (G : F) ^ q = g ^ q := by
    by_cases z : g = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      by_cases q0 : q = 0
      · rw [q0, pow_zero, pow_zero]
      · exact absurd (by rw [z, zero_pow q0, mul_zero]) kv.2.1
    · exact ⟨⟨g, gL⟩, fun e => z (congrArg Subtype.val e), rfl⟩
  have e2 : ((f * G ^ q : L) : F) = f * g ^ q := by rw [IntermediateField.coe_mul, IntermediateField.coe_pow, hG]
  have F20 : f * G ^ q ≠ 0 := mul_ne_zero f0 (pow_ne_zero _ G0)
  have kk2 : HasDivisibleDivisor₂ (Qb p) n (f * G ^ q) := kk_of_forall_valuation_eq_pow ff n0 F20 fun V pl => by rw [e2]; exact kv.2.2 V pl
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have sc := (hM1 p (Qb p) κ L b M M.t (Or.inl rfl)).2.1
  choose cg hcg using fun i => sc i _ G0
  choose Eg hEg using fun i => (curveLemma_CI1_Base κ (M.Fb i) (M.rd i).1).2.2.1 _ (residueExtendedByZero_ne_zero (R := M.R i) (hcg i))
  choose cf Ef hEf hof using orf
  have or2 : M.IsResidueOrder (f * G ^ q) (fun w => Ef w.1 w.2 + q * Eg w.1 w.2) := fun i => by
    refine ⟨cf i * cg i ^ q, Ef i + q • Eg i, ?_, fun W => by simp⟩
    have id : algebraMap _ L (cf i * cg i ^ q) * (f * G ^ q) = (algebraMap _ L (cf i) * f) * (algebraMap _ L (cg i) * G) ^ q := by
      rw [map_mul, map_pow]; ring
    have m1 : algebraMap _ L (cf i) * f ∈ M.V i := by_contra fun h => (hEf i).1 (by rw [GaussModel.red, dif_neg h])
    have m2 : algebraMap _ L (cg i) * G ∈ M.V i := (ValuationSubring.valuation_le_one_iff _ _).1 (hcg i).le
    have pw := residueExtendedByZero_zpow (R := M.R i) (hcg i) (q : ℤ)
    rw [zpow_natCast, zpow_natCast] at pw
    have rd : M.red i (algebraMap _ L (cf i * cg i ^ q) * (f * G ^ q)) = M.red i (algebraMap _ L (cf i) * f) * residueExtendedByZero₂ (M.V i) (M.R i) (algebraMap _ L (cg i) * G) ^ q := by
      rw [id, ← pw]
      exact residueExtendedByZero_mul m1 (pow_mem m2 q)
    rw [rd]
    refine ⟨mul_ne_zero (hEf i).1 (pow_ne_zero _ (residueExtendedByZero_ne_zero (hcg i))), fun W t ht => ?_⟩
    rw [map_mul, map_pow, (hEf i).2 W t ht, hEg i W t ht, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, zpow_add₀ (Voc_unif_ne_zero W ht), mul_comm (q : ℤ), zpow_mul, zpow_natCast]
  obtain ⟨d, d0, gd, ed⟩ := hJ τ σ.toRingEquiv n (f * G ^ q) on (fun x => by rw [nj, nj]; exact isom_bar σ x)
    (fun z m => Subtype.ext ((hτ z).trans (hJθ z (Finset.mem_union_left _ m)))) n0 (Subtype.ext ((hτ _).trans (by rw [e2]; exact θf))) kk2 _ or2
  replace ed : ‖b.j c‖ ^ (Ef i₀ W₀ + q * Eg i₀ W₀) = ‖b.j d‖ ^ n := ed
  rw [nj, nj] at ed
  have dv := key _ d gd ed
  rw [hof i₀ W₀]
  exact (dvd_add_left (dvd_mul_right _ _)).1 dv
end ProPGrothendieck.PlaceModelReduction.L.K
