import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasureDefs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.PartialNorms.Padic
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Witt
noncomputable section
namespace ArtinAllFields.Kron.RestrictionOfScalars
open NumberField IsDedekindDomain Polynomial
open ArtinSoluble.Z.K (Af Pl CMTypeData Witt Induces)
open ArtinSoluble.Z.K.Ad
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] {p : ℕ} [hp : Fact p.Prime]
  {X : CMTypeData E p} {χ : Eˣ →* Witt p}

theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

theorem quad_one (q : IsQuad X χ) : ∃ σ, X.Φ = {σ} := Finset.card_eq_one.1 (by rw [X.card_Φ, q.rank])

theorem quad_iff (q : IsQuad X χ) {σ w} (h : Induces X.ι σ w) : σ ∈ X.Φ ↔ w ∈ X.conn :=
  ⟨fun m => ⟨σ, m, h⟩, fun m => by_contra fun n => Set.eq_empty_iff_forall_notMem.1 q.split w ⟨m, σ, n, h⟩⟩

theorem isSide (q : IsQuad X χ) : IsSide p (Module.finrank E K) (above K X.conn) := by
  classical
  have p0 := hp.out.ne_zero
  have wild : ∀ w ∈ above K X.conn, (p : 𝓞 K) ∈ w.asIdeal := by
    rintro w ⟨v, ⟨σ, -, h⟩, e⟩
    simpa [← e] using (exists_induces X.ι v).1 ⟨σ, h⟩
  refine ⟨wild, ?_, by rw [← q.rank, Module.finrank_mul_finrank]⟩
  have fin : {w : Pl K | (p : 𝓞 K) ∈ w.asIdeal}.Finite := by
    simpa using Ideal.finite_factors (I := Ideal.span {(p : 𝓞 K)}) (by simpa using p0)
  let z : (Af K)ˣ := Units.map (algebraMap K (Af K)).toMonoidHom (.mk0 (p : K) (by simpa using p0))
  have H := ArtinSoluble.X.Katz.PadicPartialNorm.norm_eq_one (ι := X.ι) (Φ := {τ : K →+* ℂ | τ.comp (algebraMap E K) ∈ X.Φ}) (T := above K X.conn)
    (S := {w : Pl K | (p : 𝓞 K) ∈ w.asIdeal}) (fun τ w h => ⟨(exists_induces X.ι w).1 ⟨τ, h⟩, by
      rw [Finset.mem_filter_univ, quad_iff q (σ := τ.comp (algebraMap E K)) (w := w.under (𝓞 E)) fun x => h (algebraMap _ _ x)]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨u, h, e⟩ => (HeightOneSpectrum.ext e : w.under (𝓞 E) = u) ▸ h⟩⟩) fin wild z
  have h1 : ∀ w, ‖z.val w‖ = FinitePlace.mk w (p : K) := fun w => rfl
  have h2 : ∀ τ, ArtinSoluble.Z.K.padicEmb X.ι τ z.val = p := fun τ => by
    obtain ⟨w, h, -⟩ := existsUnique_induces X.ι τ
    obtain ⟨e, -, a, -, b⟩ := padicEmb_spec h
    exact (b _).trans ((a p).trans (by simp))
  have h3 : Finset.card {τ : K →+* ℂ | τ.comp (algebraMap E K) ∈ X.Φ} = Module.finrank E K := by
    obtain ⟨σ, e⟩ := quad_one q
    let _ := σ.toAlgebra
    rw [← AlgHom.card E K ℂ, ← Fintype.card_subtype]
    simp only [e, Finset.mem_singleton]
    exact Fintype.card_congr ⟨fun τ => ⟨τ.1, RingHom.congr_fun τ.2⟩, fun τ => ⟨τ.1, τ.comp_algebraMap⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∏ᶠ w ∈ above K X.conn, FinitePlace.mk w (p : K) = (p : ℝ) ^ n := by
    refine finprod_mem_induction (fun r => ∃ n : ℤ, r = (p : ℝ) ^ n) ⟨0, by simp⟩ ?_ fun w hw => ?_
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (zpow_add₀ (by simpa using p0) _ _).symm⟩
    obtain ⟨n, hn⟩ := ArtinSoluble.X.Katz.PadicPartialNorm.norm_eq (ArtinSoluble.X.Katz.PadicPartialNorm.unit_ne z w)
    have := Ideal.absNorm_dvd_norm_of_mem (wild w hw)
    rw [← map_natCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap] at this
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 (show w.asIdeal.absNorm ∣ p ^ Module.finrank ℤ (𝓞 K) by exact_mod_cast this)
    exact ⟨k * n, by rw [← h1, hn, hk, zpow_mul]; simp⟩
  simp only [h1, h2, Finset.prod_const, h3, hn] at H
  rw [hn, ← inv_mul_eq_one₀ (zpow_ne_zero _ (by simpa using p0))]
  simpa [norm_p] using H

variable (p) in
def good : Submonoid ℂ_[p] where
  carrier := {x | ∃ n : ℤ, ‖x * (p : ℂ_[p]) ^ n - 1‖ < 1}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have add : ∀ {a b : ℂ_[p]}, ‖a‖ < 1 → ‖b‖ < 1 → ‖a + b‖ < 1 := fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
    convert add (add hm hn) ((norm_mul _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hm hn.le)) using 2
    rw [zpow_add₀ (by simpa using hp.out.ne_zero)]; ring

theorem zpow_good (n : ℤ) : (p : ℂ_[p]) ^ n ∈ good p := ⟨-n, by rw [← zpow_add₀ (by simpa using hp.out.ne_zero)]; simp⟩

theorem pow_good {c : ℚ_[p]} (h : c ≠ 0) : algebraMap ℚ_[p] ℂ_[p] c ^ (p - 1) ∈ good p := by
  have h1 : ‖c * (p : ℚ_[p]) ^ (-c.valuation)‖ = 1 := by
    rw [norm_mul, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation h, ← zpow_add₀ (by simpa using hp.out.ne_zero)]; simp
  let u : ℤ_[p] := ⟨_, h1.le⟩
  have h2 : u ^ (p - 1) - 1 ∈ RingHom.ker PadicInt.toZMod := by
    simp [ZMod.pow_card_sub_one_eq_one (((PadicInt.isUnit_iff (z := u)).2 h1).map PadicInt.toZMod).ne_zero]
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at h2
  change ‖(c * (p : ℚ_[p]) ^ (-c.valuation)) ^ (p - 1) - 1‖ < 1 at h2
  rw [← norm_algebraMap' ℂ_[p]] at h2
  refine ⟨-c.valuation * (p - 1 : ℕ), ?_⟩
  simpa only [zpow_mul, zpow_natCast, map_sub, map_pow, map_mul, map_zpow₀, map_natCast, map_one, mul_pow] using h2

theorem norm_root {ζ : ℂ_[p]} (h : IsPrimitiveRoot ζ p) : ‖ζ - 1‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
  have le : ∀ {a b : ℂ_[p]}, IsPrimitiveRoot a p → IsPrimitiveRoot b p → ‖1 - b‖ ≤ ‖1 - a‖ := fun {a b} ha hb => by
    obtain ⟨k, -, rfl⟩ := ha.eq_pow_of_pow_eq_one hb.pow_eq_one
    rw [← mul_neg_geom_sum, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      simp [(ha.isOfFinOrder hp.out.ne_zero).norm_eq_one])
  have e := Nat.sub_add_cancel hp.out.one_le
  have := IsPrimitiveRoot.prod_one_sub_pow_eq_order (n := p - 1) (μ := ζ) (by rwa [e])
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, e] at this
  rw [← norm_p, ← this, norm_prod, norm_sub_rev, Finset.prod_eq_pow_card (b := ‖1 - ζ‖), Finset.card_range]
  intro k hk
  have h' := h.pow_of_coprime (k + 1) (Nat.coprime_of_lt_prime (by omega) (by simp at hk; omega) hp.out).symm
  exact (le h h').antisymm (le h' h)

theorem norm_good [IsCyclotomicExtension {p} E K] (odd : p ≠ 2) (f : E →+* ℂ_[p]) (hf : ∀ c, ∃ r, algebraMap ℚ_[p] ℂ_[p] r = f c)
    {a : K} (ha : a ≠ 0) : f (Algebra.norm E a) ∈ good p := by
  classical
  let _ := f.toAlgebra
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have p0 : (0 : ℝ) < p := by linarith
  have N : ∀ a : K, f (Algebra.norm E a) = ∏ τ : K →ₐ[E] ℂ_[p], τ a := Algebra.norm_eq_prod_embeddings E ℂ_[p]
  have hv : ∀ c : E, c ≠ 0 → ∃ n : ℤ, ‖f c‖ ^ (p - 1) = (p : ℝ) ^ (n * (p - 1 : ℕ)) ∧ f c ^ (p - 1) ∈ good p := fun c hc => by
    obtain ⟨r, hr⟩ := hf c
    have r0 : r ≠ 0 := by rintro rfl; exact hc (f.injective (by simpa using hr.symm))
    exact ⟨-r.valuation, by rw [← hr, norm_algebraMap', Padic.norm_eq_zpow_neg_valuation r0, zpow_mul, zpow_natCast], hr ▸ pow_good r0⟩
  choose! v hv hg using hv
  obtain ⟨ζ, h⟩ : ∃ ζ : K, IsPrimitiveRoot ζ p := ⟨_, IsCyclotomicExtension.zeta_spec p E K⟩
  have π0 : ζ - 1 ≠ 0 := h.sub_one_ne_zero hp.out.one_lt
  have hπ : ∀ τ : K →ₐ[E] ℂ_[p], ‖τ (ζ - 1)‖ ^ (p - 1) = (p : ℝ)⁻¹ := fun τ => by
    rw [map_sub, map_one]; exact norm_root (h.map_of_injective (f := τ) τ.injective)
  have le : p - 1 ≤ Module.finrank E K := by
    have := hv (Algebra.norm E (ζ - 1)) (Algebra.norm_ne_zero_iff.2 π0)
    rw [N, norm_prod, ← Finset.prod_pow] at this
    simp only [hπ, Finset.prod_const, Finset.card_univ, AlgHom.card] at this
    rw [← zpow_natCast, inv_zpow', zpow_right_inj₀ p0 p1.ne'] at this
    exact Nat.le_of_dvd Module.finrank_pos (Int.natCast_dvd_natCast.1 (dvd_neg.1 (Dvd.intro_left _ this.symm)))
  have irr : Irreducible (cyclotomic p E) := by
    have i : IsIntegral E ζ := .of_finite _ _
    rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) (cyclotomic.monic p E) (minpoly.dvd _ _ ?_) ?_]
    · exact minpoly.irreducible i
    · rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]; exact h.isRoot_cyclotomic hp.out.pos
    · simpa [natDegree_cyclotomic, Nat.totient_prime hp.out, (h.powerBasis E).finrank] using le
  have rk : Module.finrank E K = p - 1 := by rw [IsCyclotomicExtension.finrank K irr, Nat.totient_prime hp.out]
  obtain ⟨n, hn, c, hc⟩ : ∃ n, n = p - 1 ∧ ∃ c : Fin n → E, ∑ i, c i • (ζ - 1) ^ i.1 = a := by
    obtain ⟨B, hB⟩ : ∃ B : PowerBasis E K, B.gen = ζ - 1 := ⟨h.subOnePowerBasis E, by simp⟩
    exact ⟨B.dim, B.finrank ▸ rk, B.basis.repr a, by simpa [hB] using B.basis.sum_repr a⟩
  obtain ⟨k, hk, mx⟩ := Finset.exists_max_image {i | c i ≠ 0} (fun i => v (c i) * n - i.1) (by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hc ▸ ha)
    exact ⟨i, by simpa using left_ne_zero_of_smul hi⟩)
  simp only [Finset.mem_filter_univ] at hk mx
  have tm : ∀ (τ : K →ₐ[E] ℂ_[p]) i, c i ≠ 0 → ‖τ (c i • (ζ - 1) ^ i.1)‖ ^ (p - 1) = (p : ℝ) ^ (v (c i) * n - i.1) := fun τ i hi => by
    rw [Algebra.smul_def, map_mul, show τ (algebraMap E K (c i)) = f (c i) from τ.commutes _, norm_mul, mul_pow, hv _ hi, map_pow, norm_pow,
      pow_right_comm, hπ, zpow_sub₀ p0.ne', ← hn]
    simp [div_eq_mul_inv]
  have t0 : c k • (ζ - 1) ^ k.1 ≠ 0 := smul_ne_zero hk (pow_ne_zero _ π0)
  rw [← div_mul_cancel₀ a t0, map_mul, map_mul]
  refine mul_mem ?_ ?_
  · rw [N]
    refine prod_mem fun τ _ => ⟨0, ?_⟩
    have pos := norm_pos_iff.2 ((_root_.map_ne_zero τ).2 t0)
    rw [zpow_zero, mul_one, ← map_one τ, ← map_sub, div_sub_one t0, map_div₀, norm_div, div_lt_one pos, ← hc,
      ← Finset.sum_erase_eq_sub (Finset.mem_univ k), map_sum]
    refine Finset.sum_induction _ (‖·‖ < _) (fun _ _ a b => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b))
      (by rwa [norm_zero]) fun i hi => ?_
    by_cases c0 : c i = 0
    · rwa [c0, zero_smul, map_zero, norm_zero]
    refine lt_of_pow_lt_pow_left₀ (p - 1) (norm_nonneg _) ?_
    rw [tm τ i c0, tm τ k hk]
    refine zpow_lt_zpow_right₀ p1 ((mx i c0).lt_of_ne fun e => Finset.ne_of_mem_erase hi (Fin.ext ?_))
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 ⟨v (c k) - v (c i), by linarith⟩) i.2 k.2
  · rw [Algebra.smul_def, map_mul, map_pow, h.norm_sub_one_of_prime_ne_two' irr odd, Algebra.norm_algebraMap, rk, map_mul, map_pow, map_pow]
    exact mul_mem (hg _ hk) (pow_mem (by simpa using zpow_good (p := p) 1) _)

theorem eps_lt (q : IsQuad X χ) {ζ : K} (h : IsPrimitiveRoot ζ p) (a : Kˣ) : ‖(χ (Units.map (Algebra.norm E) a) : ℂ_[p]) - 1‖ < 1 := by
  obtain ⟨σ, e⟩ := quad_one q
  have hf : ∀ c, ∃ r, algebraMap ℚ_[p] ℂ_[p] r = X.ι.comp σ c := fun c => by
    obtain ⟨r, hr⟩ := ArtinSoluble.X.Katz.PadicPartialNorm.prod_mem (ι := X.ι) (Φ := X.Φ) (S := .univ) (T := X.conn) (fun σ w h => ⟨trivial, quad_iff q h⟩) (algebraMap E _ c)
    obtain ⟨w, h, -⟩ := existsUnique_induces X.ι σ
    obtain ⟨_, -, a, -, b⟩ := padicEmb_spec h
    rw [e, Finset.prod_singleton] at hr
    exact ⟨r, hr.trans ((b _).trans (a c))⟩
  have := h.intermediateField_adjoin_isCyclotomicExtension E
  have g := norm_good X.odd _ hf (a := Algebra.norm (IntermediateField.adjoin E {ζ}) a.1) (Algebra.norm_ne_zero_iff.2 a.ne_zero)
  rw [Algebra.norm_norm] at g
  obtain ⟨n, hn⟩ := q.eps σ (by simp [e]) (Units.map (Algebra.norm E) a)
  obtain ⟨m, hm⟩ : (χ (Units.map (Algebra.norm E) a) : ℂ_[p]) ∈ good p := by rw [hn]; exact mul_mem g (zpow_good n)
  generalize Units.map (Algebra.norm E) a = u at hm ⊢
  have h1 : ‖(χ u : ℂ_[p])‖ = 1 := by
    have e : ‖(χ u : ℂ_[p])‖ * ‖(χ u⁻¹ : ℂ_[p])‖ = 1 := by rw [← norm_mul, ← Subring.coe_mul, ← map_mul]; simp
    have le : ∀ x : Witt p, ‖x.1‖ ≤ 1 := fun x => (ArtinSoluble.Z.WittSubring.norm_le_of_dvd (b := ⟨x.1, x.2⟩) (one_dvd _)).trans_eq (norm_one (α := ℂ_[p]))
    nlinarith [le (χ u), le (χ u⁻¹), norm_nonneg (χ u : ℂ_[p])]
  have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (y := (1 : ℂ_[p])) (hm.trans_eq norm_one.symm).ne
  rw [sub_add_cancel, norm_one, max_eq_right hm.le, norm_mul, h1, one_mul, norm_zpow, norm_p,
    zpow_eq_one_iff_right₀ (by positivity) (by simpa using hp.out.ne_one)] at h2
  simpa [h2] using hm

end ArtinAllFields.Kron.RestrictionOfScalars
