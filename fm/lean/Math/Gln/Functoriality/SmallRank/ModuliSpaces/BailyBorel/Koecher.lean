import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.ReversedPolynomial
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.ZariskiMainChart
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.BoundaryCharacters
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.GaloisCovers
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.MajorantNorms
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.NoetherNormalisation
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.MonodromySemidefinite
section
open Filter Topology MvPolynomial
noncomputable section
namespace UniformisedCompactification.KoecherMonicEquation

theorem monic_aux {R : Type} [CommRing R] (d : ℕ) (α : ℕ → R) :
    (Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (α i) * Polynomial.X ^ i : Polynomial R).Monic := by
  refine Polynomial.monic_X_pow_add ?_
  rw [← Polynomial.mem_degreeLT]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [Polynomial.mem_degreeLT]
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i (α i)) ?_
  exact_mod_cast Finset.mem_range.1 hi

theorem line_bound (hC : FiniteMapsAreProper) {D : Type} [CommRing D] [Algebra ℂ D] {e N : ℕ}
    (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] D) (hf : P.toRingHom.Finite)
    (f : MvPolynomial (Fin (e + 1)) ℂ) (g : MvPolynomial (Fin e) ℂ) (z0 z1 : D)
    (heq : z0 * P (rename Fin.succ g) ^ N = z1 * P f ^ N) (c : Fin e → ℂ) (R : ℝ)
    (hc : eval c g ≠ 0) : ∃ C : ℝ, ∀ χ : D →ₐ[ℂ] ℂ,
      (∀ i, χ (P (X (Fin.succ i))) = c i) → ‖χ (P (X 0))‖ ≤ R → χ (P f) ≠ 0 →
      ‖χ z0‖ ≤ C * ‖χ (P f)‖ ^ N := by
  obtain ⟨C, hC'⟩ := (hC (Fin (e + 1)) D P hf).1 z1 (|R| + ∑ i, ‖c i‖)
  have hp : 0 < ‖eval c g‖ ^ N := pow_pos (norm_pos_iff.2 hc) N
  refine ⟨C / ‖eval c g‖ ^ N, fun χ h1 h2 _ => ?_⟩
  have hg : χ (P (rename Fin.succ g)) = eval c g := by
    have : ((χ.comp P).comp (rename Fin.succ)) = aeval c := by
      ext i; simpa using h1 i
    have h3 := congrArg (fun h => h g) (congrArg DFunLike.coe this)
    simpa [aeval_eq_eval] using h3
  have hz1 : ‖χ z1‖ ≤ C := by
    refine hC' χ fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact h2.trans ((le_abs_self R).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)))
    · rw [h1 i]
      exact (Finset.single_le_sum (f := fun i => ‖c i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (abs_nonneg R))
  have h4 := congrArg (fun x => ‖χ x‖) heq
  simp only [map_mul, map_pow, norm_mul, norm_pow, hg] at h4
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, h4]
  exact mul_le_mul_of_nonneg_right hz1 (by positivity)

theorem prime_rel (hC : FiniteMapsAreProper) (hA : IntegralOfBoundedOnLines) {Γ : Type} [CommRing Γ] [Algebra ℂ Γ] (Bb : Subalgebra ℂ Γ)
    (p I : Ideal Bb) [hp : p.IsPrime] {e : ℕ} (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] Bb ⧸ p)
    (f : MvPolynomial (Fin (e + 1)) ℂ) (g : MvPolynomial (Fin e) ℂ) (hi : Function.Injective P)
    (hf : P.toRingHom.Finite) (fm : (finSuccEquiv ℂ e f).Monic) (g0 : g ≠ 0)
    (fI : P f ∈ I.map (Ideal.Quotient.mk p)) (gI : P (rename Fin.succ g) ∈ I.map (Ideal.Quotient.mk p)) (y : Γ)
    (hloc : ∀ x ∈ I, ∃ (N : ℕ) (b : Bb), (x : Γ) ^ N * y = b) :
    ∃ (Q : Polynomial Bb) (w u : Bb), Q.Monic ∧ w ∉ p ∧ u ∈ p ∧ (u : Γ) = w * Polynomial.aeval y Q := by
  classical
  have surj := Ideal.Quotient.mk_surjective (I := p)
  obtain ⟨ft, ftI, hft⟩ := (Ideal.mem_map_iff_of_surjective _ surj).1 fI
  obtain ⟨gt, gtI, hgt⟩ := (Ideal.mem_map_iff_of_surjective _ surj).1 gI
  obtain ⟨N1, b1, h1⟩ := hloc ft ftI
  obtain ⟨N2, b2, h2⟩ := hloc gt gtI
  obtain ⟨N, hN⟩ : ∃ N, N = N1 + N2 := ⟨_, rfl⟩
  let y0 : Bb := ft ^ N2 * b1
  let y1 : Bb := gt ^ N1 * b2
  have c0 : (y0 : Γ) = (ft : Γ) ^ N * y := by
    simp only [y0, hN, Subalgebra.coe_mul, Subalgebra.coe_pow, ← h1]; ring
  have c1 : (y1 : Γ) = (gt : Γ) ^ N * y := by
    simp only [y1, hN, Subalgebra.coe_mul, Subalgebra.coe_pow, ← h2]; ring
  have heq : y0 * gt ^ N = y1 * ft ^ N := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, c0, c1]; ring
  have heq' : Ideal.Quotient.mk p y0 * P (rename Fin.succ g) ^ N = Ideal.Quotient.mk p y1 * P f ^ N := by
    rw [← hgt, ← hft, ← map_pow, ← map_pow, ← map_mul, ← map_mul, heq]
  obtain ⟨d, a, hrel⟩ := hA e N (Bb ⧸ p) P f g (Ideal.Quotient.mk p y0) hi hf fm g0
    fun c R hc => line_bound hC P hf f g _ _ heq' c R hc
  choose α hα using fun i => surj (P (a i))
  have hf0 : Ideal.Quotient.mk p ft ≠ 0 := by
    rw [hft]
    intro h0
    have : f = 0 := hi (h0.trans (map_zero P).symm)
    rw [this, map_zero] at fm
    exact Polynomial.not_monic_zero fm
  have hfp : ft ∉ p := fun h => hf0 (Ideal.Quotient.eq_zero_iff_mem.2 h)
  refine ⟨Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (α i) * Polynomial.X ^ i, ft ^ (N * d),
    y0 ^ d + ∑ i ∈ Finset.range d, α i * ft ^ (N * (d - i)) * y0 ^ i, monic_aux d α,
    fun h => hfp (hp.mem_of_pow_mem _ h), ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← hrel]
    simp only [map_add, map_sum, map_mul, map_pow, hα, hft]
  · simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_pow, c0, mul_add,
      Finset.mul_sum]
    congr 1
    · rw [mul_pow, ← pow_mul]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i ≤ d := (Finset.mem_range.1 hi).le
      have : N * d = N * (d - i) + N * i := by rw [← mul_add, Nat.sub_add_cancel hid]
      have hal : algebraMap Bb Γ (α i) = (α i : Γ) := rfl
      rw [this, pow_add, mul_pow, ← pow_mul, hal]
      ring
end UniformisedCompactification.KoecherMonicEquation
end
end
section
open Filter Topology MvPolynomial
noncomputable section
namespace UniformisedCompactification.KoecherMonicEquation

theorem zero_of_min {B : Type} [CommRing B] [IsReduced B] (x : B) (h : ∀ q ∈ minimalPrimes B, x ∈ q) : x = 0 := by
  have h1 : x ∈ sInf (minimalPrimes B) := (Submodule.mem_sInf).2 fun q hq => h q hq
  have h2 : x ∈ (⊥ : Ideal B).radical := by
    rw [← Ideal.sInf_minimalPrimes]; exact h1
  obtain ⟨n, hn⟩ := h2
  exact IsNilpotent.eq_zero ⟨n, by simpa using hn⟩

theorem span_not_le {Γ : Type} [CommRing Γ] [Algebra ℂ Γ] (Bb : Subalgebra ℂ Γ) [IsNoetherianRing Bb] [IsReduced Bb]
    (G : Finset Γ) (hmem : ∀ g ∈ G, g ∈ Bb) (inj : ∀ y : Γ, (∀ g ∈ G, g * y = 0) → y = 0)
    (p : Ideal Bb) (hp : p ∈ minimalPrimes Bb) : ¬ Ideal.span {x : Bb | (x : Γ) ∈ G} ≤ p := by
  classical
  intro hI
  have hpp : p.IsPrime := hp.1.1
  have hfin : (minimalPrimes Bb).Finite := minimalPrimes.finite_of_isNoetherianRing Bb
  have hex : ∀ q, q ∈ minimalPrimes Bb → q ≠ p → ∃ w, w ∈ q ∧ w ∉ p := by
    intro q hq hne
    by_contra hc
    push_neg at hc
    have hle : q ≤ p := fun w hw => hc w hw
    exact hne (le_antisymm hle (hp.2 hq.1 hle))
  choose! w hw using hex
  let W : Bb := ∏ q ∈ hfin.toFinset.erase p, w q
  have hWp : W ∉ p := by
    intro h
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hpp)).1 h
    have := Finset.mem_erase.1 hq
    exact (hw q (hfin.mem_toFinset.1 this.2) this.1).2 hqp
  have hWq : ∀ q ∈ minimalPrimes Bb, q ≠ p → W ∈ q := by
    intro q hq hne
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem w (Finset.mem_erase.2 ⟨hne, hfin.mem_toFinset.2 hq⟩)
    change ∏ q ∈ hfin.toFinset.erase p, w q ∈ q
    rw [hc]
    exact q.mul_mem_right _ (hw q hq hne).1
  refine hWp ?_
  have h0 : (W : Γ) = 0 := by
    refine inj _ fun g hg => ?_
    have : (⟨g, hmem g hg⟩ : Bb) * W = 0 := by
      refine zero_of_min _ fun q hq => ?_
      by_cases hqp : q = p
      · subst hqp
        exact q.mul_mem_right _ (hI (Ideal.subset_span hg))
      · exact q.mul_mem_left _ (hWq q hq hqp)
    exact congrArg Subtype.val this
  have : W = 0 := Subtype.ext h0
  rw [this]; exact p.zero_mem

theorem conductor {Γ : Type} [CommRing Γ] [Algebra ℂ Γ] (Bb : Subalgebra ℂ Γ) (G : Finset Γ)
    (loc : ∀ g ∈ G, ∀ y : Γ, ∃ N : ℕ, g ^ N * y ∈ Bb) (y : Γ) :
    ∀ x ∈ Ideal.span {x : Bb | (x : Γ) ∈ G}, ∃ (N : ℕ) (b : Bb), (x : Γ) ^ N * y = b := by
  let L : Ideal Bb :=
    { carrier := {b | (b : Γ) * y ∈ Bb}
      add_mem' := fun {a b} ha hb => by
        simpa [add_mul] using Bb.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c {b} hb => by
        have := Bb.mul_mem c.2 hb
        simpa [mul_assoc] using this }
  have hle : Ideal.span {x : Bb | (x : Γ) ∈ G} ≤ L.radical := by
    refine Ideal.span_le.2 fun x hx => ?_
    obtain ⟨N, hN⟩ := loc _ hx y
    exact ⟨N, by simpa [L] using hN⟩
  intro x hx
  obtain ⟨N, hN⟩ := hle hx
  exact ⟨N, ⟨_, by simpa [L] using hN⟩, rfl⟩

theorem abs_main (hC : FiniteMapsAreProper) (hA : IntegralOfBoundedOnLines) {Γ : Type} [CommRing Γ] [Algebra ℂ Γ] [IsReduced Γ] (Bb : Subalgebra ℂ Γ)
    (G : Finset Γ) (hmem : ∀ g ∈ G, g ∈ Bb) (loc : ∀ g ∈ G, ∀ y : Γ, ∃ N : ℕ, g ^ N * y ∈ Bb)
    (inj : ∀ y : Γ, (∀ g ∈ G, g * y = 0) → y = 0) {M : ℕ} (ρ : MvPolynomial (Fin M) ℂ →ₐ[ℂ] Bb)
    (hρ : ρ.toRingHom.Finite) {ι N : Type} [Fintype ι] [Countable N] (O : N → Set (ι → ℂ))
    (ψ : N → (ι → ℂ) → Fin M → ℂ) (hψ : ∀ ν, IsOpen (O ν) ∧ DifferentiableOn ℂ (ψ ν) (O ν))
    (hcov : ∀ χ : Bb →ₐ[ℂ] ℂ, (∀ x : Bb, (x : Γ) ∈ G → χ x = 0) → ∃ ν, ∃ z ∈ O ν, ∀ j, χ (ρ (X j)) = ψ ν z j)
    (hdim : ∀ p ∈ minimalPrimes Bb, ((Fintype.card ι + 2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ (Bb ⧸ p)) (y : Γ) :
    IsIntegral Bb y := by
  classical
  have hft : Algebra.FiniteType ℂ Bb := by
    have h1 : (algebraMap ℂ Bb).FiniteType := by
      have : algebraMap ℂ Bb = ρ.toRingHom.comp (algebraMap ℂ (MvPolynomial (Fin M) ℂ)) := by
        ext z; simp
      rw [this]
      exact hρ.finiteType.comp (RingHom.finiteType_algebraMap.2 inferInstance)
    exact RingHom.finiteType_algebraMap.1 h1
  have hno : IsNoetherianRing Bb := Algebra.FiniteType.isNoetherianRing ℂ Bb
  have hrd : IsReduced Bb := isReduced_of_injective Bb.val Subtype.val_injective
  have hfin : (minimalPrimes Bb).Finite := minimalPrimes.finite_of_isNoetherianRing Bb
  let I : Ideal Bb := Ideal.span {x : Bb | (x : Γ) ∈ G}
  have key : ∀ p ∈ minimalPrimes Bb, ∃ (Q : Polynomial Bb) (w u : Bb), Q.Monic ∧ w ∉ p ∧ u ∈ p ∧
      (u : Γ) = w * Polynomial.aeval y Q := by
    intro p hp
    have hpp : p.IsPrime := hp.1.1
    have hJ : I.map (Ideal.Quotient.mk p) ≠ ⊥ := by
      intro h0
      refine span_not_le Bb G hmem inj p hp ?_
      have := (Ideal.map_eq_bot_iff_le_ker _).1 h0
      rwa [Ideal.mk_ker] at this
    let θ : MvPolynomial (Fin M) ℂ →ₐ[ℂ] Bb ⧸ p := (Ideal.Quotient.mkₐ ℂ p).comp ρ
    have hθ : θ.toRingHom.Finite :=
      RingHom.Finite.comp (g := (Ideal.Quotient.mkₐ ℂ p).toRingHom) (f := ρ.toRingHom)
        (RingHom.Finite.of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ p)) hρ
    obtain ⟨e, P, f, g, Pi, Pf, fm, g0, fJ, gJ⟩ := adapted θ hθ _ hJ O ψ hψ (fun χ hχ => by
      obtain ⟨ν, z, hz, hj⟩ := hcov (χ.comp (Ideal.Quotient.mkₐ ℂ p))
        (fun x hx => hχ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span hx)))
      exact ⟨ν, z, hz, fun j => hj j⟩) (hdim p hp)
    exact prime_rel hC hA Bb p I P f g Pi Pf fm g0 fJ gJ y (conductor Bb G loc y)
  choose! Q w u hQ hw hu hc using key
  let S := hfin.toFinset
  let Qt : Polynomial Bb := ∏ p ∈ S, Q p
  have hQt : Qt.Monic := Polynomial.monic_prod_of_monic _ _ fun p hp => hQ p (hfin.mem_toFinset.1 hp)
  have hv : Polynomial.aeval y Qt = 0 := by
    refine inj _ fun g hg => ?_
    choose Nf hNf using fun p => loc g hg (Polynomial.aeval y (Q p))
    let b : Ideal Bb → Bb := fun p => ⟨_, hNf p⟩
    let gb : Bb := ⟨g, hmem g hg⟩
    have hbq : ∀ q ∈ minimalPrimes Bb, b q ∈ q := by
      intro q hq
      have hqp : q.IsPrime := hq.1.1
      have h1 : w q * b q = gb ^ Nf q * u q := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, hc q hq, b, gb]
        ring
      have h2 : w q * b q ∈ q := by rw [h1]; exact q.mul_mem_left _ (hu q hq)
      exact (hqp.mem_or_mem h2).resolve_left (hw q hq)
    have ht : ∏ p ∈ S, b p = 0 := by
      refine zero_of_min _ fun q hq => ?_
      obtain ⟨c, hc'⟩ := Finset.dvd_prod_of_mem b (hfin.mem_toFinset.2 hq)
      rw [hc']
      exact q.mul_mem_right _ (hbq q hq)
    have hcoe : g ^ (∑ p ∈ S, Nf p) * Polynomial.aeval y Qt = 0 := by
      have h0 := congrArg Bb.val ht
      rw [map_prod, map_zero] at h0
      have h1 : ∏ p ∈ S, (g ^ Nf p * Polynomial.aeval y (Q p)) = 0 := h0
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at h1
      simpa [Qt, map_prod] using h1
    refine IsNilpotent.eq_zero ⟨∑ p ∈ S, Nf p + 1, ?_⟩
    rw [mul_pow, pow_succ g, pow_succ (Polynomial.aeval y Qt)]
    linear_combination (g * Polynomial.aeval y Qt ^ (∑ p ∈ S, Nf p)) * hcoe
  exact ⟨Qt, hQt, by simpa [Polynomial.aeval_def] using hv⟩
end UniformisedCompactification.KoecherMonicEquation
namespace UniformisedCompactification

theorem koecherPrinciple_of_proper_finite_maps : FiniteMapsAreProper → KoecherPrinciple := by
  intro hC hA Γ _ _ n M r G ι _ N _ O ψ h hc hψ hcov
  classical
  have hred := h.red
  let A0 := Algebra.adjoin ℂ (Set.range r)
  have hr : ∀ j, r j ∈ integralClosureAdjoin r := fun j => by
    have : IsIntegral A0 (algebraMap A0 Γ ⟨r j, Algebra.subset_adjoin ⟨j, rfl⟩⟩) := isIntegral_algebraMap
    exact this
  let r' : Fin M → integralClosureAdjoin r := fun j => ⟨r j, hr j⟩
  let ρ : MvPolynomial (Fin M) ℂ →ₐ[ℂ] integralClosureAdjoin r := aeval r'
  have hρv : ∀ q, (ρ q : Γ) = aeval r q := fun q => by
    have : (integralClosureAdjoin r).val.comp ρ = aeval r := by ext j; simp [ρ, r']
    exact congrArg (fun u => u q) (congrArg DFunLike.coe this)
  have hρ : ρ.toRingHom.Finite := by
    let ρ0 : MvPolynomial (Fin M) ℂ →ₐ[ℂ] A0 := aeval fun j => ⟨r j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
    have h0v : ∀ q, (ρ0 q : Γ) = aeval r q := fun q => by
      have : A0.val.comp ρ0 = aeval r := by ext j; simp [ρ0]
      exact congrArg (fun u => u q) (congrArg DFunLike.coe this)
    have s0 : Function.Surjective ρ0 := fun x => by
      have hx := x.2
      change (x : Γ) ∈ Algebra.adjoin ℂ (Set.range r) at hx
      rw [Algebra.adjoin_range_eq_range_aeval] at hx
      obtain ⟨q, hq⟩ := hx
      exact ⟨q, Subtype.ext ((h0v q).trans hq)⟩
    let τ : integralClosure A0 Γ →+* integralClosureAdjoin r :=
      { toFun := fun x => ⟨x.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have f1 : (algebraMap A0 (integralClosure A0 Γ)).Finite := RingHom.finite_algebraMap.2 h.fin
    have f2 : ρ0.toRingHom.Finite := RingHom.Finite.of_surjective _ s0
    have f3 : τ.Finite := RingHom.Finite.of_surjective _ fun x => ⟨⟨x.1, x.2⟩, rfl⟩
    have e : ρ.toRingHom = τ.comp ((algebraMap A0 (integralClosure A0 Γ)).comp ρ0.toRingHom) :=
      RingHom.ext fun q => Subtype.ext ((hρv q).trans (h0v q).symm)
    rw [e]
    exact f3.comp (f1.comp f2)
  have hall := KoecherMonicEquation.abs_main hC hA (integralClosureAdjoin r) G h.mem h.loc h.inj ρ hρ O ψ hψ
    (fun χ hχ => by
      obtain ⟨ν, z, hz, hj⟩ := hcov χ hχ
      exact ⟨ν, z, hz, fun j => hj j _ (by simpa using hρv (X j))⟩)
    fun p hp => (Nat.cast_le.2 hc).trans (h.dim p hp)
  rw [eq_top_iff]
  intro y _
  have h2 : IsIntegral (integralClosure A0 Γ) y := hall y
  exact isIntegral_trans (A := integralClosure A0 Γ) y h2
end UniformisedCompactification
end
end
section
open NumberField Matrix
noncomputable section
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def hermitianProduct₂ (v v' : RankFourIndex → F) : F := (fun i => cmConj F (v i)) ⬝ᵥ (Sfm F *ᵥ v')
def UniAt (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (t : ℕ) : Prop := ∃ c : F, c ≠ 0 ∧ ∀ v : RankFourIndex → F,
  (∃ s : ℕ, s.Coprime t ∧ s • v ∈ Λ) ↔
    ∀ v' ∈ Λ, ∃ (s : ℕ) (x : 𝓞 F), s.Coprime t ∧ (s : F) * (c * hermitianProduct₂ v v') = algebraMap (𝓞 F) F x
def AdaptBasis : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (Λ : Submodule (𝓞 F) (RankFourIndex → F))
  (t : ℕ) (g : GL RankFourIndex F) (one : Bool) (T₀ : ℕ), Λ.FG → Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤ → t.Prime → t ≠ 2 →
  UniAt Λ t → IsUni g → ∃ (g' a : GL RankFourIndex F) (r : ℕ), IsUni g' ∧ IsUni a ∧ cuspSubspace₂ g' one = cuspSubspace₂ g one ∧ T₀ ≤ t ^ r ∧
    a.val = leviElement g' one (t ^ r) ∧ (∀ v ∈ Λ, (t ^ r) • (a.val *ᵥ v) ∈ Λ ∧ (t ^ r) • (a⁻¹.val *ᵥ v) ∈ Λ) ∧
    ∀ (n : ℕ) (γ : GL RankFourIndex F), IsUni γ → (∀ v, γ.val *ᵥ v ∈ cuspSubspace₂ g one ↔ v ∈ cuspSubspace₂ g one) →
      (∀ v ∈ Λ, ∃ v' ∈ Λ, γ.val *ᵥ v - v = n • v') → ∀ v ∈ Λ, ∃ v' ∈ Λ, (a * γ * a⁻¹).val *ᵥ v - v = n • v'
end UniformisedCompactification
end
end
section
open NumberField Matrix nonZeroDivisors
noncomputable section
namespace UniformisedCompactification
namespace IntegersPrimeTo
variable (F : Type) [Field F] [NumberField F]
def intPrimeIdeal (t : ℕ) : Ideal ℤ := Ideal.span {(t : ℤ)}
instance intPrimeIdeal_prime (t : ℕ) [ht : Fact t.Prime] : (intPrimeIdeal t).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast ht.out.ne_zero)).2 (Nat.prime_iff_prime_int.1 ht.out)
def primeToSubmonoid (t : ℕ) [Fact t.Prime] : Submonoid (𝓞 F) := Algebra.algebraMapSubmonoid (𝓞 F) (intPrimeIdeal t).primeCompl
theorem primeToSubmonoid_le_nonZeroDivisors (t : ℕ) [Fact t.Prime] : primeToSubmonoid F t ≤ (𝓞 F)⁰ := by
  rintro x ⟨z, hz, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero ?_
  have hz0 : z ≠ 0 := fun h => hz (h ▸ (intPrimeIdeal t).zero_mem)
  simpa using hz0
def primeToDenominatorRing (t : ℕ) [Fact t.Prime] : Subalgebra (𝓞 F) F := Localization.subalgebra.ofField F (primeToSubmonoid F t) (primeToSubmonoid_le_nonZeroDivisors F t)
instance ringT_pid (t : ℕ) [ht : Fact t.Prime] : IsPrincipalIdealRing (primeToDenominatorRing F t) := by
  have h0 : intPrimeIdeal t ≠ ⊥ := by
    simp [intPrimeIdeal, ht.out.ne_zero]
  have : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 F) (intPrimeIdeal t).primeCompl) (primeToDenominatorRing F t) :=
    Localization.subalgebra.isLocalization_ofField F (primeToSubmonoid F t) (primeToSubmonoid_le_nonZeroDivisors F t)
  have : IsLocalization (primeToSubmonoid F t) (primeToDenominatorRing F t) := Localization.subalgebra.isLocalization_ofField F (primeToSubmonoid F t) (primeToSubmonoid_le_nonZeroDivisors F t)
  have : IsDedekindDomain (primeToDenominatorRing F t) := IsLocalization.isDedekindDomain (𝓞 F) (primeToSubmonoid_le_nonZeroDivisors F t) (primeToDenominatorRing F t)
  exact IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (R := ℤ) (S := 𝓞 F) (Sₚ := primeToDenominatorRing F t) (intPrimeIdeal t) h0
theorem mem_primeToDenominatorRing {t : ℕ} [ht : Fact t.Prime] {x : F} :
    x ∈ primeToDenominatorRing F t ↔ ∃ (s : ℕ) (a : 𝓞 F), s.Coprime t ∧ (s : F) * x = algebraMap (𝓞 F) F a := by
  constructor
  · rintro ⟨a, s, ⟨z, hz, rfl⟩, rfl⟩
    have hz0 : z ≠ 0 := fun h => hz (h ▸ (intPrimeIdeal t).zero_mem)
    have hc : z.natAbs.Coprime t := by
      have : ¬ (t : ℤ) ∣ z := fun h => hz (Ideal.mem_span_singleton.2 h)
      have h2 : ¬ t ∣ z.natAbs := fun h => this (Int.natCast_dvd.2 h)
      exact ((Nat.Prime.coprime_iff_not_dvd ht.out).2 h2).symm
    have hzF : (z : F) ≠ 0 := by exact_mod_cast hz0
    have hz2 : algebraMap (𝓞 F) F (algebraMap ℤ (𝓞 F) z) = (z : F) := by simp
    rcases Int.natAbs_eq z with h | h
    · refine ⟨z.natAbs, a, hc, ?_⟩
      have : ((z.natAbs : ℕ) : F) = (z : F) := by
        conv_rhs => rw [h]
        simp
      rw [this, hz2]
      field_simp
    · refine ⟨z.natAbs, -a, hc, ?_⟩
      have : ((z.natAbs : ℕ) : F) = -(z : F) := by
        conv_rhs => rw [h]
        simp
      rw [this, hz2, map_neg]
      field_simp
  · rintro ⟨s, a, hc, h⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact ht.out.one_lt.ne' (by simpa using hc)
    have hsF : (s : F) ≠ 0 := by exact_mod_cast hs0
    refine ⟨a, algebraMap ℤ (𝓞 F) s, ⟨s, ?_, rfl⟩, ?_⟩
    · intro hm
      have h2 : (t : ℤ) ∣ s := Ideal.mem_span_singleton.1 hm
      have h3 : t ∣ s := by exact_mod_cast h2
      exact (Nat.Prime.coprime_iff_not_dvd ht.out).1 hc.symm h3
    · have hz2 : algebraMap (𝓞 F) F (algebraMap ℤ (𝓞 F) s) = (s : F) := by simp
      rw [hz2, ← h]
      field_simp
variable {F}
theorem algebraMap_mem_primeToDenominatorRing {t : ℕ} [Fact t.Prime] (a : 𝓞 F) : algebraMap (𝓞 F) F a ∈ primeToDenominatorRing F t :=
  (mem_primeToDenominatorRing F).2 ⟨1, a, Nat.coprime_one_left t, by simp⟩
theorem inv_mem_primeToDenominatorRing {t : ℕ} [Fact t.Prime] {s : ℕ} (h : s.Coprime t) : ((s : F))⁻¹ ∈ primeToDenominatorRing F t := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact (Fact.out : t.Prime).one_lt.ne' (by simpa using h)
  have hsF : (s : F) ≠ 0 := by exact_mod_cast hs0
  exact (mem_primeToDenominatorRing F).2 ⟨s, 1, h, by simp [hsF]⟩
def localisedLattice₂ (t : ℕ) [Fact t.Prime] (Λ : Submodule (𝓞 F) (RankFourIndex → F)) : Submodule (primeToDenominatorRing F t) (RankFourIndex → F) where
  carrier := {v | ∃ s : ℕ, s.Coprime t ∧ s • v ∈ Λ}
  zero_mem' := ⟨1, Nat.coprime_one_left t, by simp⟩
  add_mem' := by
    rintro v v' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    refine ⟨s * s', Nat.Coprime.mul_left hs hs', ?_⟩
    have : (s * s') • (v + v') = s' • s • v + s • s' • v' := by
      rw [smul_add, mul_smul, mul_comm s s', mul_smul, smul_comm s' s v']
      simp only [smul_smul, mul_comm]
    rw [this]
    exact Λ.add_mem (Submodule.smul_of_tower_mem Λ s' h) (Submodule.smul_of_tower_mem Λ s h')
  smul_mem' := by
    rintro ⟨r, hr⟩ v ⟨s, hs, h⟩
    obtain ⟨s', a, hs', ha⟩ := (mem_primeToDenominatorRing F).1 hr
    refine ⟨s' * s, Nat.Coprime.mul_left hs' hs, ?_⟩
    have : (s' * s) • ((⟨r, hr⟩ : primeToDenominatorRing F t) • v) = a • (s • v) := by
      ext i
      have h1 : (a • (s • v)) i = algebraMap (𝓞 F) F a * ((s : F) * v i) := by
        simp [Algebra.smul_def]
      have h2 : ((s' * s) • ((⟨r, hr⟩ : primeToDenominatorRing F t) • v)) i = ((s' : F) * r) * ((s : F) * v i) := by
        simp [Subalgebra.smul_def, nsmul_eq_mul]
        ring
      rw [h1, h2, ha]
    rw [this]
    exact Λ.smul_mem a h
theorem mem_localisedLattice₂ {t : ℕ} [Fact t.Prime] {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {v : RankFourIndex → F} :
    v ∈ localisedLattice₂ t Λ ↔ ∃ s : ℕ, s.Coprime t ∧ s • v ∈ Λ := Iff.rfl
theorem mem_localisedLattice_of_mem₂ {t : ℕ} [Fact t.Prime] {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {v : RankFourIndex → F} (h : v ∈ Λ) :
    v ∈ localisedLattice₂ t Λ := ⟨1, Nat.coprime_one_left t, by simpa using h⟩
theorem localisedLattice_finite₂ {t : ℕ} [Fact t.Prime] {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hfg : Λ.FG) :
    Module.Finite (primeToDenominatorRing F t) (localisedLattice₂ t Λ) := by
  obtain ⟨G, hG⟩ := hfg
  rw [Module.Finite.iff_fg]
  refine ⟨G, le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.2 fun x hx => mem_localisedLattice_of_mem₂ ?_
    rw [← hG]
    exact Submodule.subset_span hx
  · rintro v ⟨s, hs, h⟩
    rw [← hG] at h
    have h1 := Submodule.span_le_restrictScalars (𝓞 F) (primeToDenominatorRing F t) (G : Set (RankFourIndex → F)) h
    have hs0 : (s : F) ≠ 0 := by
      have : s ≠ 0 := by
        rintro rfl
        exact (Fact.out : t.Prime).one_lt.ne' (by simpa using hs)
      exact_mod_cast this
    have h2 : v = (⟨(s : F)⁻¹, inv_mem_primeToDenominatorRing hs⟩ : primeToDenominatorRing F t) • (s • v) := by
      ext i
      simp [Subalgebra.smul_def, nsmul_eq_mul, hs0]
    rw [h2]
    exact Submodule.smul_mem _ _ h1
section conj
variable [IsCMField F]
theorem cmConj_cmConj (x : F) : cmConj F (cmConj F x) = x := IsCMField.complexConj_apply_apply F x
theorem conj_int_mem {t : ℕ} [Fact t.Prime] (a : 𝓞 F) : cmConj F (algebraMap (𝓞 F) F a) ∈ primeToDenominatorRing F t := by
  have h : IsIntegral ℤ (cmConj F (algebraMap (𝓞 F) F a)) :=
    (RingOfIntegers.isIntegral_coe a).map (cmConj F).toIntAlgHom
  obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 F)).1 h
  rw [← hb]
  exact algebraMap_mem_primeToDenominatorRing b
theorem conj_mem_primeToDenominatorRing {t : ℕ} [Fact t.Prime] {x : F} (hx : x ∈ primeToDenominatorRing F t) : cmConj F x ∈ primeToDenominatorRing F t := by
  obtain ⟨s, a, hs, ha⟩ := (mem_primeToDenominatorRing F).1 hx
  have hs0 : (s : F) ≠ 0 := by
    have : s ≠ 0 := by
      rintro rfl
      exact (Fact.out : t.Prime).one_lt.ne' (by simpa using hs)
    exact_mod_cast this
  have h1 : cmConj F x = ((s : F))⁻¹ * cmConj F (algebraMap (𝓞 F) F a) := by
    rw [← ha, map_mul, map_natCast]
    field_simp
  rw [h1]
  exact mul_mem (inv_mem_primeToDenominatorRing hs) (conj_int_mem a)
end conj
end IntegersPrimeTo
end UniformisedCompactification
end
end
section
open NumberField Matrix nonZeroDivisors
noncomputable section
namespace UniformisedCompactification
namespace IntegersPrimeTo
variable {F : Type} [Field F] [NumberField F]
theorem exists_basis {t ρ : ℕ} [Fact t.Prime] (P : Submodule (primeToDenominatorRing F t) (Fin ρ → F))
    [Module.Finite (primeToDenominatorRing F t) P] (hsp : Submodule.span F (P : Set (Fin ρ → F)) = ⊤) :
    ∃ β : Module.Basis (Fin ρ) F (Fin ρ → F), (∀ j, β j ∈ P) ∧ ∀ p ∈ P, ∀ j, β.repr p j ∈ primeToDenominatorRing F t := by
  have : Module.Free (primeToDenominatorRing F t) P := Module.free_of_finite_type_torsion_free'
  let β := Module.Free.chooseBasis (primeToDenominatorRing F t) P
  let b' : Module.Free.ChooseBasisIndex (primeToDenominatorRing F t) P → (Fin ρ → F) := fun i => (β i : Fin ρ → F)
  have li : LinearIndependent (primeToDenominatorRing F t) b' := β.linearIndependent.map' P.subtype (Submodule.ker_subtype P)
  have liF : LinearIndependent F b' := (LinearIndependent.iff_fractionRing (primeToDenominatorRing F t) F).1 li
  have hrep : ∀ p : P, (p : Fin ρ → F) = ∑ i, ((β.repr p i : primeToDenominatorRing F t) : F) • b' i := by
    intro p
    have h := congrArg (fun q : P => (q : Fin ρ → F)) (β.sum_repr p)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    exact h.symm
  have top : ⊤ ≤ Submodule.span F (Set.range b') := by
    rw [← hsp]
    refine Submodule.span_le.2 fun p hp => ?_
    rw [show p = ((⟨p, hp⟩ : P) : Fin ρ → F) from rfl, hrep ⟨p, hp⟩]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let βF := Module.Basis.mk liF top
  have hc : Fintype.card (Module.Free.ChooseBasisIndex (primeToDenominatorRing F t) P) = ρ := by
    have := Module.finrank_eq_card_basis βF
    simpa using this.symm
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨βF.reindex e, fun j => ?_, fun p hp j => ?_⟩
  · simp only [Module.Basis.reindex_apply, βF, Module.Basis.mk_apply]
    exact (β _).2
  · have key : ∀ (q : Fin ρ → F) (r : _ → F), q = ∑ i, r i • βF i → ⇑(βF.repr q) = r := by
      rintro q r rfl
      exact βF.repr_sum_self r
    have h2 := hrep ⟨p, hp⟩
    have h3 : ∀ i, b' i = βF i := fun i => by simp [βF, Module.Basis.mk_apply]
    simp only [h3] at h2
    rw [Module.Basis.repr_reindex_apply, key p _ h2]
    exact (β.repr ⟨p, hp⟩ _).2
section herm
variable [IsCMField F]
theorem hermitianProduct_eq_sum (a b : RankFourIndex → F) : hermitianProduct₂ a b = ∑ i, (cmConj F (a (Sum.inl i)) * b (Sum.inr i) +
    cmConj F (a (Sum.inr i)) * b (Sum.inl i)) := by
  simp [hermitianProduct₂, Sfm, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two]
  ring
theorem hermitianProduct_add_right (a b d : RankFourIndex → F) : hermitianProduct₂ a (b + d) = hermitianProduct₂ a b + hermitianProduct₂ a d := by
  simp only [hermitianProduct_eq_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem hermitianProduct_smul_right (x : F) (a b : RankFourIndex → F) : hermitianProduct₂ a (x • b) = x * hermitianProduct₂ a b := by
  simp only [hermitianProduct_eq_sum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem hermitianProduct_add_left (a b d : RankFourIndex → F) : hermitianProduct₂ (a + b) d = hermitianProduct₂ a d + hermitianProduct₂ b d := by
  simp only [hermitianProduct_eq_sum, ← Finset.sum_add_distrib, Pi.add_apply, map_add]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem hermitianProduct_smul_left₂ (x : F) (a b : RankFourIndex → F) : hermitianProduct₂ (x • a) b = cmConj F x * hermitianProduct₂ a b := by
  simp only [hermitianProduct_eq_sum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem conj_hermitianProduct₂ (a b : RankFourIndex → F) : cmConj F (hermitianProduct₂ a b) = hermitianProduct₂ b a := by
  simp only [hermitianProduct_eq_sum, map_sum, map_add, map_mul, cmConj_cmConj]
  exact Finset.sum_congr rfl fun i _ => by ring
def hermitianLinearForm (a : RankFourIndex → F) : (RankFourIndex → F) →ₗ[F] F where
  toFun := hermitianProduct₂ a
  map_add' := hermitianProduct_add_right a
  map_smul' := fun x b => by simp [hermitianProduct_smul_right]
theorem hermitianProduct_sum_right₂ {ι : Type} (S : Finset ι) (a : RankFourIndex → F) (f : ι → RankFourIndex → F) :
    hermitianProduct₂ a (∑ i ∈ S, f i) = ∑ i ∈ S, hermitianProduct₂ a (f i) := map_sum (hermitianLinearForm a) f S
theorem hermitianProduct_sum_left₂ {ι : Type} (S : Finset ι) (a : RankFourIndex → F) (f : ι → RankFourIndex → F) :
    hermitianProduct₂ (∑ i ∈ S, f i) a = ∑ i ∈ S, hermitianProduct₂ (f i) a := by
  rw [← conj_hermitianProduct₂, hermitianProduct_sum_right₂, map_sum]
  exact Finset.sum_congr rfl fun i _ => conj_hermitianProduct₂ _ _
theorem hermitianProduct_neg_right₂ (a b : RankFourIndex → F) : hermitianProduct₂ a (-b) = -hermitianProduct₂ a b := map_neg (hermitianLinearForm a) b
theorem hermitianProduct_sub_right₂ (a b d : RankFourIndex → F) : hermitianProduct₂ a (b - d) = hermitianProduct₂ a b - hermitianProduct₂ a d := map_sub (hermitianLinearForm a) b d
theorem hermitianProduct_sub_left₂ (a b d : RankFourIndex → F) : hermitianProduct₂ (a - b) d = hermitianProduct₂ a d - hermitianProduct₂ b d := by
  rw [← conj_hermitianProduct₂, hermitianProduct_sub_right₂, map_sub, conj_hermitianProduct₂, conj_hermitianProduct₂]
end herm
end IntegersPrimeTo
end UniformisedCompactification
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace IntegersPrimeTo
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem Sfm_mulVec (x : RankFourIndex → F) (k : RankFourIndex) : (Sfm F *ᵥ x) k = x k.swap := by
  rcases k with i | i <;> simp [Sfm, mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply, Matrix.one_apply]
theorem Sfm_sq : Sfm F * Sfm F = 1 := by
  simp [Sfm, fromBlocks_multiply]
theorem hermitianProduct_mulVec₂ (M : Matrix RankFourIndex RankFourIndex F) (a b : RankFourIndex → F) :
    hermitianProduct₂ (M *ᵥ a) (M *ᵥ b) = (fun i => cmConj F (a i)) ⬝ᵥ (((M.map (cmConj F))ᵀ * Sfm F * M) *ᵥ b) := by
  have h1 : (fun i => cmConj F ((M *ᵥ a) i)) = M.map (cmConj F) *ᵥ (fun i => cmConj F (a i)) := by
    ext i
    simp [mulVec, dotProduct, map_sum]
  rw [hermitianProduct₂, h1, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec b (Sfm F), ← mulVec_mulVec, dotProduct_comm,
    dotProduct_mulVec, dotProduct_comm, mulVec_transpose]
theorem hermitianProduct_mulVec_of_unitary {g : GL RankFourIndex F} (hg : IsUni g) (a b : RankFourIndex → F) :
    hermitianProduct₂ (g.val *ᵥ a) (g.val *ᵥ b) = hermitianProduct₂ a b := by
  rw [hermitianProduct_mulVec₂, show (g.val.map (cmConj F))ᵀ * Sfm F * g.val = Sfm F from hg, hermitianProduct₂]
def basisColumn (g : GL RankFourIndex F) (k : RankFourIndex) : RankFourIndex → F := g.val *ᵥ Pi.single k 1
theorem basisColumn_apply (g : GL RankFourIndex F) (k i : RankFourIndex) : basisColumn g k i = g.val i k := by
  simp [basisColumn]
theorem hermitianProduct_single₂ (k l : RankFourIndex) : hermitianProduct₂ (Pi.single k (1 : F)) (Pi.single l 1) = Sfm F k l := by
  rw [hermitianProduct₂, show (fun i => cmConj F ((Pi.single k (1 : F) : RankFourIndex → F) i)) = Pi.single k 1 from ?_]
  · rw [single_one_dotProduct, Sfm_mulVec]
    rcases k with i | i <;> rcases l with j | j <;> simp [Sfm, Pi.single_apply, Matrix.one_apply, eq_comm]
  · ext i
    by_cases h : i = k
    · subst h; simp
    · simp [h]
theorem gram {g : GL RankFourIndex F} (hg : IsUni g) (k l : RankFourIndex) : hermitianProduct₂ (basisColumn g k) (basisColumn g l) = Sfm F k l := by
  rw [basisColumn, basisColumn, hermitianProduct_mulVec_of_unitary hg, hermitianProduct_single₂]
theorem of_gram (b : RankFourIndex → RankFourIndex → F) (hb : ∀ k l, hermitianProduct₂ (b k) (b l) = Sfm F k l) :
    ∃ g : GL RankFourIndex F, IsUni g ∧ ∀ k, basisColumn g k = b k := by
  let M : Matrix RankFourIndex RankFourIndex F := Matrix.of fun i k => b k i
  have hM : (M.map (cmConj F))ᵀ * Sfm F * M = Sfm F := by
    ext k l
    rw [← hb k l, Matrix.mul_assoc, Matrix.mul_apply, hermitianProduct₂]
    simp only [dotProduct, Matrix.transpose_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [M, Matrix.mul_apply, mulVec, dotProduct]
  have h1 : (Sfm F * (M.map (cmConj F))ᵀ * Sfm F) * M = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Sfm F) M, hM, Sfm_sq]
  refine ⟨⟨M, Sfm F * (M.map (cmConj F))ᵀ * Sfm F, mul_eq_one_comm.1 h1, h1⟩, hM, fun k => ?_⟩
  ext i
  rw [basisColumn_apply]
  rfl
theorem inv_val {g : GL RankFourIndex F} (hg : IsUni g) : g⁻¹.val = Sfm F * (g.val.map (cmConj F))ᵀ * Sfm F := by
  have h1 : (Sfm F * (g.val.map (cmConj F))ᵀ * Sfm F) * g.val = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Sfm F) g.val,
      show (g.val.map (cmConj F))ᵀ * Sfm F * g.val = Sfm F from hg, Sfm_sq]
  exact Units.inv_eq_of_mul_eq_one_left h1
theorem inv_mulVec {g : GL RankFourIndex F} (hg : IsUni g) (v : RankFourIndex → F) (k : RankFourIndex) :
    (g⁻¹.val *ᵥ v) k = hermitianProduct₂ (basisColumn g k.swap) v := by
  rw [inv_val hg, Matrix.mul_assoc, ← mulVec_mulVec, Sfm_mulVec, hermitianProduct₂, ← mulVec_mulVec]
  simp [mulVec, dotProduct, basisColumn_apply]
end IntegersPrimeTo
end UniformisedCompactification
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace IsotropicPairUnitaryExtension
open IntegersPrimeTo
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem exists_dual (w : Fin 2 → RankFourIndex → F) (hw : LinearIndependent F w) (j : Fin 2) :
    ∃ x, ∀ i, hermitianProduct₂ (w i) x = if i = j then 1 else 0 := by
  let A : Matrix (Fin 2) RankFourIndex F := Matrix.of fun i k => cmConj F (w i k.swap)
  have hA : ∀ x i, (A *ᵥ x) i = hermitianProduct₂ (w i) x := by
    intro x i
    simp [A, hermitianProduct_eq_sum, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    ring
  have hrow : LinearIndependent F A.row := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h0 : ∑ i, cmConj F (g i) • w i = 0 := by
      ext k
      have h1 := congrFun hg k.swap
      have h2 := congrArg (cmConj F) h1
      simpa [A, Matrix.row, Finset.sum_apply, map_sum, cmConj_cmConj] using h2
    have h3 := Fintype.linearIndependent_iff.1 hw _ h0 i
    simpa using h3
  have hr : A.rank = 2 := by simpa using hrow.rank_matrix
  have htop : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [show Module.finrank F (LinearMap.range A.mulVecLin) = A.rank from rfl, hr]
    simp
  obtain ⟨x, hx⟩ : (Pi.single j 1 : Fin 2 → F) ∈ LinearMap.range A.mulVecLin := htop ▸ Submodule.mem_top
  refine ⟨x, fun i => ?_⟩
  rw [← hA, ← Matrix.mulVecLin_apply, hx]
  simp [Pi.single_apply]
theorem half_conj : cmConj F (2⁻¹ : F) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
theorem exists_uni (w0 w1 : RankFourIndex → F) (hi : LinearIndependent F ![w0, w1]) (h00 : hermitianProduct₂ w0 w0 = 0)
    (h01 : hermitianProduct₂ w0 w1 = 0) (h11 : hermitianProduct₂ w1 w1 = 0) :
    ∃ g : GL RankFourIndex F, IsUni g ∧ basisColumn g (Sum.inl 0) = w0 ∧ basisColumn g (Sum.inl 1) = w1 := by
  obtain ⟨x0, hx0⟩ := exists_dual _ hi 0
  obtain ⟨x1, hx1⟩ := exists_dual _ hi 1
  have a0 : hermitianProduct₂ w0 x0 = 1 := by simpa using hx0 0
  have a1 : hermitianProduct₂ w1 x0 = 0 := by simpa using hx0 1
  have b0 : hermitianProduct₂ w0 x1 = 0 := by simpa using hx1 0
  have b1 : hermitianProduct₂ w1 x1 = 1 := by simpa using hx1 1
  have h10 : hermitianProduct₂ w1 w0 = 0 := by rw [← conj_hermitianProduct₂, h01, map_zero]
  have a0' : hermitianProduct₂ x0 w0 = 1 := by rw [← conj_hermitianProduct₂, a0, map_one]
  have a1' : hermitianProduct₂ x0 w1 = 0 := by rw [← conj_hermitianProduct₂, a1, map_zero]
  have b0' : hermitianProduct₂ x1 w0 = 0 := by rw [← conj_hermitianProduct₂, b0, map_zero]
  have b1' : hermitianProduct₂ x1 w1 = 1 := by rw [← conj_hermitianProduct₂, b1, map_one]
  obtain ⟨a, ha⟩ : ∃ a, a = hermitianProduct₂ x0 x0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = hermitianProduct₂ x1 x1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = hermitianProduct₂ x0 x1 := ⟨_, rfl⟩
  have ca : cmConj F a = a := by rw [ha, conj_hermitianProduct₂]
  have cd : cmConj F d = d := by rw [hd, conj_hermitianProduct₂]
  have c2 : cmConj F (2⁻¹ : F) = 2⁻¹ := half_conj
  have t2 : (2⁻¹ : F) + 2⁻¹ = 1 := by norm_num
  let u0 : RankFourIndex → F := x0 + (-(a * 2⁻¹)) • w0
  let u1 : RankFourIndex → F := x1 + (-e) • w0 + (-(d * 2⁻¹)) • w1
  have r00 : hermitianProduct₂ w0 u0 = 1 := by
    simp only [u0, hermitianProduct_add_right, hermitianProduct_smul_right, a0, h00]; ring
  have r01 : hermitianProduct₂ w0 u1 = 0 := by
    simp only [u1, hermitianProduct_add_right, hermitianProduct_smul_right, b0, h00, h01]; ring
  have r10 : hermitianProduct₂ w1 u0 = 0 := by
    simp only [u0, hermitianProduct_add_right, hermitianProduct_smul_right, a1, h10]; ring
  have r11 : hermitianProduct₂ w1 u1 = 1 := by
    simp only [u1, hermitianProduct_add_right, hermitianProduct_smul_right, b1, h10, h11]; ring
  have s00 : hermitianProduct₂ u0 u0 = 0 := by
    simp only [u0, hermitianProduct_add_right, hermitianProduct_add_left, hermitianProduct_smul_right, hermitianProduct_smul_left₂, a0, a0', h00, ← ha,
      map_neg, map_mul, ca, c2]
    linear_combination (-a) * t2
  have s01 : hermitianProduct₂ u0 u1 = 0 := by
    simp only [u0, u1, hermitianProduct_add_right, hermitianProduct_add_left, hermitianProduct_smul_right, hermitianProduct_smul_left₂, a0', a1', h00, h01,
      b0, ← he, map_neg, map_mul, ca, c2]
    ring
  have s11 : hermitianProduct₂ u1 u1 = 0 := by
    simp only [u1, hermitianProduct_add_right, hermitianProduct_add_left, hermitianProduct_smul_right, hermitianProduct_smul_left₂, b0', b1', b0, b1, h00,
      h01, h10, h11, ← hd, map_neg, map_mul, cd, c2]
    linear_combination (-d) * t2
  have hconj : ∀ {p q : RankFourIndex → F} {t : F}, hermitianProduct₂ p q = t → hermitianProduct₂ q p = cmConj F t := fun h => by
    rw [← h, conj_hermitianProduct₂]
  obtain ⟨g, hg, hc⟩ := of_gram (Sum.elim ![w0, w1] ![u0, u1]) (by
    rintro (k | k) (l | l) <;> fin_cases k <;> fin_cases l <;>
      simp [Sfm, h00, h01, h10, h11, r00, r01, r10, r11, s00, s01, s11, hconj r00, hconj r01, hconj r10,
        hconj r11, hconj s01])
  exact ⟨g, hg, by simpa using hc (Sum.inl 0), by simpa using hc (Sum.inl 1)⟩
def partner (r : F) (v : RankFourIndex → F) : RankFourIndex → F :=
  Sum.elim ![-cmConj F (v (Sum.inr 1)), cmConj F (v (Sum.inr 0))]
    ![-(r * cmConj F (v (Sum.inl 1))), r * cmConj F (v (Sum.inl 0))]
theorem herm_partner (r : F) (v : RankFourIndex → F) : hermitianProduct₂ v (partner r v) = 0 := by
  simp [hermitianProduct_eq_sum, partner, Fin.sum_univ_two]
  ring
theorem partner_herm (r : F) (hr : cmConj F r = r) (v : RankFourIndex → F) (hv : hermitianProduct₂ v v = 0) :
    hermitianProduct₂ (partner r v) (partner r v) = 0 := by
  have h := hv
  simp only [hermitianProduct_eq_sum, Fin.sum_univ_two] at h
  simp [hermitianProduct_eq_sum, partner, Fin.sum_univ_two, cmConj_cmConj, hr]
  linear_combination r * h
theorem exists_partner (v : RankFourIndex → F) (hv : v ≠ 0) (hi : hermitianProduct₂ v v = 0) :
    ∃ u, LinearIndependent F ![v, u] ∧ hermitianProduct₂ v u = 0 ∧ hermitianProduct₂ u u = 0 := by
  by_cases h1 : ∀ a : F, a • v ≠ partner 1 v
  · exact ⟨_, (LinearIndependent.pair_iff' hv).2 h1, herm_partner _ _, partner_herm _ (map_one _) _ hi⟩
  by_cases h2 : ∀ a : F, a • v ≠ partner 2 v
  · exact ⟨_, (LinearIndependent.pair_iff' hv).2 h2, herm_partner _ _, partner_herm _ (map_ofNat _ 2) _ hi⟩
  exfalso
  push Not at h1 h2
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have a0 := congrFun ha (Sum.inl 0)
  have a1 := congrFun ha (Sum.inl 1)
  have a2 := congrFun ha (Sum.inr 0)
  have a3 := congrFun ha (Sum.inr 1)
  have b0 := congrFun hb (Sum.inl 0)
  have b1 := congrFun hb (Sum.inl 1)
  have b2 := congrFun hb (Sum.inr 0)
  have b3 := congrFun hb (Sum.inr 1)
  simp only [partner, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at a0 a1 a2 a3 b0 b1 b2 b3
  have l0 : v (Sum.inl 0) = 0 := by
    by_contra h
    have hab : a = b := mul_right_cancel₀ h (a0.trans b0.symm)
    subst hab
    have : cmConj F (v (Sum.inl 0)) = 0 := by linear_combination a3 - b3
    exact h ((map_eq_zero _).1 this)
  have l1 : v (Sum.inl 1) = 0 := by
    by_contra h
    have hab : a = b := mul_right_cancel₀ h (a1.trans b1.symm)
    subst hab
    have : cmConj F (v (Sum.inl 1)) = 0 := by linear_combination b2 - a2
    exact h ((map_eq_zero _).1 this)
  have r0 : v (Sum.inr 0) = 0 := by
    rw [l1, mul_zero] at a1
    exact (map_eq_zero _).1 a1.symm
  have r1 : v (Sum.inr 1) = 0 := by
    rw [l0, mul_zero] at a0
    exact (map_eq_zero _).1 (neg_eq_zero.1 a0.symm)
  apply hv
  ext (k | k) <;> fin_cases k <;> simp [l0, l1, r0, r1]
theorem span_basis {n : ℕ} (W : Submodule F (RankFourIndex → F)) (b : Module.Basis (Fin n) F W) :
    Submodule.span F (Set.range fun i => (b i : RankFourIndex → F)) = W := by
  have h := congrArg (Submodule.map W.subtype) b.span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
  exact h
theorem col_mul (g : GL RankFourIndex F) (k : RankFourIndex) : g.val.mulVecLin (Pi.single k 1) = basisColumn g k := rfl
end IsotropicPairUnitaryExtension
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open IsotropicPairUnitaryExtension IntegersPrimeTo in
theorem witt_isotropic_subspace_eq_cusp : WittIsotropicSubspaceIsCusp₂ F := by
  intro one W hW hiso
  have hiso' : ∀ v ∈ W, ∀ v' ∈ W, hermitianProduct₂ v v' = 0 := hiso
  cases one
  · have hW2 : Module.finrank F W = 2 := by simpa using hW
    let b := Module.finBasisOfFinrankEq F W hW2
    have hs := span_basis W b
    have hi : LinearIndependent F ![(b 0 : RankFourIndex → F), (b 1 : RankFourIndex → F)] := by
      have h := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
      have e : ![(b 0 : RankFourIndex → F), (b 1 : RankFourIndex → F)] = W.subtype ∘ b := by
        funext i
        fin_cases i <;> rfl
      rw [e]
      exact h
    obtain ⟨g, hg, c0, c1⟩ := exists_uni _ _ hi (hiso' _ (b 0).2 _ (b 0).2) (hiso' _ (b 0).2 _ (b 1).2)
      (hiso' _ (b 1).2 _ (b 1).2)
    refine ⟨g, hg, ?_⟩
    rw [← hs, cuspSubspace₂, standardIsotropicSubspace₂, if_neg (by simp), Submodule.map_span, Set.image_pair, col_mul, col_mul, c0, c1]
    congr 1
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  · have hW1 : Module.finrank F W = 1 := by simpa using hW
    let b := Module.finBasisOfFinrankEq F W hW1
    have hs := span_basis W b
    have hv : (b 0 : RankFourIndex → F) ≠ 0 := by
      simpa using b.ne_zero 0
    have h00 := hiso' _ (b 0).2 _ (b 0).2
    obtain ⟨u, hi, h01, h11⟩ := exists_partner _ hv h00
    obtain ⟨g, hg, c0, -⟩ := exists_uni _ _ hi h00 h01 h11
    refine ⟨g, hg, ?_⟩
    rw [← hs, cuspSubspace₂, standardIsotropicSubspace₂, if_pos rfl, Submodule.map_span, Set.image_singleton, col_mul, c0]
    congr 1
    ext x
    simp [Fin.exists_fin_one, eq_comm]
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness
noncomputable section
namespace UniformisedCompactification
namespace Ctx

theorem ext_char {A : Type} [CommRing A] [Algebra ℂ A] (S : Subalgebra ℂ A) (g : S) (χ : S →ₐ[ℂ] ℂ)
    (hN : ∀ y : A, ∃ N : ℕ, g.1 ^ N * y ∈ S) (h0 : χ g ≠ 0) :
    ∃ ψ : A →+* ℂ, ∀ x : S, ψ x.1 = χ x := by
  have key : ∀ (y : A) (N M : ℕ) (hN' : g.1 ^ N * y ∈ S) (hM : g.1 ^ M * y ∈ S),
      χ ⟨_, hN'⟩ / χ g ^ N = χ ⟨_, hM⟩ / χ g ^ M := by
    intro y N M hN' hM
    have e : (⟨_, hN'⟩ : S) * g ^ M = ⟨_, hM⟩ * g ^ N := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      ring
    have := congrArg χ e
    simp only [map_mul, map_pow] at this
    rw [div_eq_div_iff (pow_ne_zero _ h0) (pow_ne_zero _ h0)]
    exact this
  choose N hNs using hN
  let φ : A → ℂ := fun y => χ ⟨_, hNs y⟩ / χ g ^ N y
  have hφ : ∀ y M (hM : g.1 ^ M * y ∈ S), φ y = χ ⟨_, hM⟩ / χ g ^ M := fun y M hM => key y _ _ _ _
  have hS : ∀ x : S, φ x.1 = χ x := fun x => by
    have h : g.1 ^ 0 * x.1 ∈ S := by simp
    rw [hφ x.1 0 h]
    have e : (⟨_, h⟩ : S) = x := Subtype.ext (by simp)
    rw [e]; simp
  refine ⟨{ toFun := φ, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hS⟩
  · have := hS 1
    simpa using this
  · intro x y
    have h : g.1 ^ (N x + N y) * (x * y) ∈ S := by
      have := S.mul_mem (hNs x) (hNs y)
      convert this using 1
      ring
    have e : (⟨_, h⟩ : S) = ⟨_, hNs x⟩ * ⟨_, hNs y⟩ := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul]
      ring
    show φ (x * y) = φ x * φ y
    rw [hφ _ _ h, e, map_mul, pow_add]
    simp only [φ]
    rw [mul_div_mul_comm]
  · have := hS 0
    simpa using this
  · intro x y
    have h : g.1 ^ (N x + N y) * (x + y) ∈ S := by
      have := S.add_mem (S.mul_mem (hNs x) (S.pow_mem g.2 (N y))) (S.mul_mem (hNs y) (S.pow_mem g.2 (N x)))
      convert this using 1
      ring
    have e : (⟨_, h⟩ : S) = ⟨_, hNs x⟩ * g ^ N y + ⟨_, hNs y⟩ * g ^ N x := by
      apply Subtype.ext
      simp only [AddMemClass.coe_add, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      ring
    show φ (x + y) = φ x + φ y
    rw [hφ _ _ h, e, map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
    simp only [φ]
    have h1 := pow_ne_zero (N x) h0
    have h2 := pow_ne_zero (N y) h0
    field_simp

variable {Y : SmallScheme₂}

theorem open_compact [IsQuasiCompactSeparated Y] (f : Y ⟶ Sp ℂ) [LocallyOfFiniteType f] (U : Y.Opens) : IsCompact (U : Set Y) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian Y := {}
  exact NoetherianSpace.isCompact _

theorem opens_isQuasiSeparated [IsQuasiCompactSeparated Y] (f : Y ⟶ Sp ℂ) [LocallyOfFiniteType f] (U : Y.Opens) : IsQuasiSeparated (U : Set Y) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  exact IsQuasiSeparated.of_quasiSeparatedSpace _

theorem lift_char [IsQuasiCompactSeparated Y] (f : Y ⟶ Sp ℂ) [LocallyOfFiniteType f] {U : Y.Opens} (β : Γ(Y, U)) (χ : Γ(Y, U) →+* ℂ)
    (h : χ β ≠ 0) : ∃ χ' : Γ(Y, Y.basicOpen β) →+* ℂ, ∀ x, χ' (restrictSection₂ (Y.basicOpen_le β) x) = χ x := by
  have := isLocalization_basicOpen_of_qcqs (open_compact f U) (opens_isQuasiSeparated f U) β
  refine ⟨IsLocalization.Away.lift β (IsUnit.mk0 _ h), fun x => ?_⟩
  exact IsLocalization.Away.lift_eq β (IsUnit.mk0 _ h) x

theorem pt_two [IsQuasiCompactSeparated Y] (f : Y ⟶ Sp ℂ) [LocallyOfFiniteType f] (U : Y.Opens) :
    letI := (sectionsStructureHom f U).toAlgebra
    ∀ (S : Subalgebra ℂ Γ(Y, U)) (g : S) (χ : S →ₐ[ℂ] ℂ), IsAffineOpen (Y.basicOpen g.1) →
    (∀ y : Γ(Y, U), ∃ N : ℕ, g.1 ^ N * y ∈ S) → χ g ≠ 0 →
    ∃ (y : Sp ℂ ⟶ Y) (h : ⊤ ≤ y ⁻¹ᵁ U), y ≫ f = 𝟙 _ ∧ ∀ x : S, evalAt y U h x.1 = χ x := by
  letI := (sectionsStructureHom f U).toAlgebra
  intro S g χ hW hN h0
  obtain ⟨ψ, hψ⟩ := ext_char S g χ hN h0
  obtain ⟨σ, hσ⟩ := lift_char f g.1 ψ (by rw [hψ]; exact h0)
  have hc : ∀ c, σ (rho f _ c) = c := fun c => by
    rw [← rho_res (Y.basicOpen_le g.1) c]
    have e := hσ (rho f U c)
    have e2 := hψ (algebraMap ℂ S c)
    rw [AlgHom.commutes] at e2
    exact e.trans e2
  have hin := In_jp_of_isAffineOpen hW σ hc
  have hU : In (jp hW σ hc) U := hin.mono (Y.basicOpen_le _)
  refine ⟨(jp hW σ hc).1, hU, (jp hW σ hc).2, fun x => ?_⟩
  rw [← ev_of x.1 hU, ← ev_res (Y.basicOpen_le g.1) x.1 hin, eval_pointOfRingHom hW σ hc, ← hψ]
  exact hσ x.1

theorem pt_six [IsQuasiCompactSeparated Y] (f : Y ⟶ Sp ℂ) [LocallyOfFiniteType f] (U U₂ : Y.Opens) (β₁ : Γ(Y, U)) (u₂ : Γ(Y, U₂))
    (h₁ : Y.basicOpen β₁ ≤ Y.basicOpen u₂) (h₂ : Y.basicOpen u₂ ≤ U) :
    ∃ β₂ : Γ(Y, U₂), Y.basicOpen β₂ = Y.basicOpen β₁ := by
  obtain ⟨n, β', e⟩ := exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated Y U₂ (open_compact f U₂) (opens_isQuasiSeparated f U₂) u₂
    (restrictSection₂ h₂ β₁)
  refine ⟨β' * u₂, ?_⟩
  have hu : IsUnit (restrictSection₂ (Y.basicOpen_le u₂) u₂) := RingedSpace.isUnit_res_basicOpen Y.toRingedSpace u₂
  have e2 := congrArg Y.basicOpen e
  have e3 : Y.basicOpen (restrictSection₂ (Y.basicOpen_le u₂) β') = Y.basicOpen u₂ ⊓ Y.basicOpen β' := Scheme.basicOpen_res ..
  have e4 : Y.basicOpen (restrictSection₂ h₂ β₁) = Y.basicOpen u₂ ⊓ Y.basicOpen β₁ := Scheme.basicOpen_res ..
  have e5 : Y.basicOpen ((restrictSection₂ (Y.basicOpen_le u₂) u₂) ^ n) = Y.basicOpen u₂ := Scheme.basicOpen_of_isUnit _ (hu.pow n)
  change Y.basicOpen (restrictSection₂ (Y.basicOpen_le u₂) β') = Y.basicOpen ((restrictSection₂ (Y.basicOpen_le u₂) u₂) ^ n * restrictSection₂ h₂ β₁) at e2
  rw [Scheme.basicOpen_mul, e3, e4, e5] at e2
  rw [Scheme.basicOpen_mul, inf_comm, e2]
  simp [h₁]

end Ctx
open Ctx

theorem tPt : CharactersAndPoints := by
  intro Y _ f _ U
  refine ⟨fun y h hy => ⟨fun c => ?_, fun g => ?_⟩, pt_two f U, fun β V le e => ?_, fun V hV => ?_, fun hr x x' h => ?_,
    fun U₂ β₁ u₂ h₁ h₂ => pt_six f U U₂ β₁ u₂ h₁ h₂⟩
  · exact (ev_of (f := f) (y := ⟨y, hy⟩) (rho f U c) h).symm.trans (ev_rho (f := f) c (y := ⟨y, hy⟩) h)
  · have e := in_basicOpen (f := f) g (y := ⟨y, hy⟩) h
    have e2 := ev_of (f := f) (y := ⟨y, hy⟩) g h
    rw [e2] at e
    exact e
  · subst e
    refine ⟨fun χ h => lift_char f β χ h, fun x => ?_, RingedSpace.isUnit_res_basicOpen Y.toRingedSpace β⟩
    obtain ⟨n, y, e⟩ := exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated Y U (open_compact f U) (opens_isQuasiSeparated f U) β x
    exact ⟨n, y, e⟩
  · exact opens_le_of_complexPoints (f := f) fun y hy => hV y.1 y.2 hy
  · have := hr
    refine ext_ev (f := f) fun y hy => ?_
    rw [ev_of (f := f) (y := y) x hy, ev_of (f := f) (y := y) x' hy]
    exact h y.1 hy y.2
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev rho jp In_jp_of_isAffineOpen eval_pointOfRingHom complexPointsOver_ext_of_ev_eq ev_of ev_res rho_res in_basicOpen fromSpec_f)
noncomputable section
namespace UniformisedCompactification.Cdx

theorem fin_chars {A₀ A : Type} [CommRing A₀] [CommRing A] (φ : A₀ →+* A) (hf : φ.Finite) (χ₀ : A₀ →+* ℂ) :
    {ρ : A →+* ℂ | ρ.comp φ = χ₀}.Finite := by
  let _ := φ.toAlgebra
  have : Module.Finite A₀ A := hf
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule A₀ A).FG)
  have hint : ∀ a : A, ∃ p : Polynomial A₀, p.Monic ∧ Polynomial.eval₂ φ a p = 0 :=
    fun a => (Algebra.IsIntegral.isIntegral a : IsIntegral A₀ a)
  choose p hp1 hp2 using hint
  have hroot : ∀ ρ : A →+* ℂ, ρ.comp φ = χ₀ → ∀ a, ρ a ∈ ((p a).map χ₀).rootSet ℂ := by
    intro ρ h a
    rw [Polynomial.mem_rootSet]
    refine ⟨((hp1 a).map _).ne_zero, ?_⟩
    have := congrArg ρ (hp2 a)
    rw [Polynomial.hom_eval₂, map_zero, h] at this
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using this
  have hfin : (Set.pi Set.univ fun a : S => ((p a).map χ₀).rootSet ℂ).Finite :=
    Set.Finite.pi fun a => Polynomial.rootSet_finite _ _
  refine Set.Finite.of_injOn (f := fun ρ (a : S) => ρ a.1) ?_ ?_ hfin
  · intro ρ h a _
    exact hroot ρ h a
  · intro ρ h ρ' h' e
    ext a
    have ha : a ∈ Submodule.span A₀ (S : Set A) := by rw [hS]; trivial
    induction ha using Submodule.span_induction with
    | mem x hx => exact congrFun e ⟨x, hx⟩
    | zero => simp
    | add x y _ _ h1 h2 => simp [h1, h2]
    | smul c x _ h1 =>
      have e1 : ρ (algebraMap A₀ A c) = χ₀ c := by rw [← show ρ.comp φ = χ₀ from h]; rfl
      have e2 : ρ' (algebraMap A₀ A c) = χ₀ c := by rw [← show ρ'.comp φ = χ₀ from h']; rfl
      rw [Algebra.smul_def, map_mul, map_mul, h1, e1, e2]

theorem eps_ex {e : ℕ} {η : MvPolynomial (Fin (e + 1)) ℂ} (mon : (MvPolynomial.finSuccEquiv ℂ e η).Monic)
    (c : Fin (e + 1) → ℂ) : ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε →
      MvPolynomial.eval (c + Pi.single 0 s) η ≠ 0 := by
  let p : Polynomial ℂ := (MvPolynomial.finSuccEquiv ℂ e η).map (MvPolynomial.eval (Fin.tail c))
  have hp : p.Monic := mon.map _
  have hev : ∀ s, MvPolynomial.eval (c + Pi.single 0 s) η = p.eval (c 0 + s) := by
    intro s
    have : c + Pi.single 0 s = Fin.cons (c 0 + s) (Fin.tail c) := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp [Fin.tail]
    rw [this, MvPolynomial.eval_eq_eval_mv_eval']
  have hfin : {s : ℂ | s ≠ 0 ∧ p.eval (c 0 + s) = 0}.Finite := by
    refine ((p.roots.toFinset.finite_toSet).image (fun w => w - c 0)).subset ?_
    rintro s ⟨-, h⟩
    refine ⟨c 0 + s, ?_, by simp⟩
    simpa [hp.ne_zero] using h
  have hmem : {s : ℂ | s ≠ 0 ∧ p.eval (c 0 + s) = 0}ᶜ ∈ 𝓝 (0 : ℂ) :=
    hfin.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨ε, hε, fun s hs hlt h0 => hb (by simpa using hlt) ⟨hs, ?_⟩⟩
  rw [← hev]; exact h0

theorem log_ex {ε : ℝ} (hε : 0 < ε) {s : ℂ} (hs : s ≠ 0) (hlt : ‖s‖ < ε) :
    ∃ v : ℂ, 0 < v.im ∧ |v.re| ≤ 1 ∧ s = ε * Complex.exp (2 * Real.pi * Complex.I * v) ∧
      ‖s‖ = ε * Real.exp (-(2 * Real.pi) * v.im) := by
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hq : s / ε ≠ 0 := div_ne_zero hs hε'
  set w := Complex.log (s / ε) with hw
  have hpi := Real.pi_pos
  have hnorm : ‖s / ε‖ = ‖s‖ / ε := by simp [abs_of_pos hε]
  have hre : w.re < 0 := by
    rw [hw, Complex.log_re, hnorm]
    exact Real.log_neg (div_pos (norm_pos_iff.2 hs) hε) ((div_lt_one hε).2 hlt)
  let v : ℂ := ⟨w.im / (2 * Real.pi), -w.re / (2 * Real.pi)⟩
  have hv : 2 * Real.pi * Complex.I * v = w := by
    apply Complex.ext
    · simp [v]; field_simp
    · simp [v]; field_simp
  have hexp : s = ε * Complex.exp (2 * Real.pi * Complex.I * v) := by
    rw [hv, hw, Complex.exp_log hq]; field_simp
  refine ⟨v, div_pos (by linarith) (by linarith), ?_, hexp, ?_⟩
  · have h1 : |w.im| ≤ Real.pi := by rw [hw, Complex.log_im]; exact Complex.abs_arg_le_pi _
    show |w.im / (2 * Real.pi)| ≤ 1
    rw [abs_div, abs_of_pos (by linarith : 0 < 2 * Real.pi), div_le_one (by linarith)]
    linarith
  · have e1 : -(2 * Real.pi) * v.im = w.re := by
      show -(2 * Real.pi) * (-w.re / (2 * Real.pi)) = w.re
      field_simp
    rw [e1, hw, Complex.log_re, hnorm, Real.exp_log (div_pos (norm_pos_iff.2 hs) hε)]
    field_simp

section pts
variable {Y : SmallScheme₂} [IsQuasiCompactSeparated Y] {f : Y ⟶ Sp ℂ} [LocallyOfFiniteType f]

theorem arc_map {U : Y.Opens} (g : Γ(Y, U)) (hW : IsAffineOpen (Y.basicOpen g)) {T : Type} [CommRing T]
    [Algebra ℂ T] (lam : Γ(Y, U) →+* T) (hc : ∀ c, lam (sectionsStructureHom f U c) = algebraMap ℂ T c) (hg : IsUnit (lam g)) :
    ∃ yT : Sp T ⟶ Y, yT ≫ f = specMapOfRingHom₂ (algebraMap ℂ T) ∧ ∀ χ : T →ₐ[ℂ] ℂ, ∃ p : ComplexPointsOver f,
      p.1 = specMapOfRingHom₂ χ.toRingHom ≫ yT ∧ In p (Y.basicOpen g) ∧ ∀ t, ev U t p = χ (lam t) := by
  have := isLocalization_basicOpen_of_qcqs (Ctx.open_compact f U) (Ctx.opens_isQuasiSeparated f U) g
  let σ : Γ(Y, Y.basicOpen g) →+* T := IsLocalization.Away.lift g hg
  have hσ : ∀ x, σ (restrictSection₂ (Y.basicOpen_le g) x) = lam x := fun x => IsLocalization.Away.lift_eq g hg x
  have hσc : ∀ c, σ (rho f _ c) = algebraMap ℂ T c := fun c => by
    rw [← rho_res (Y.basicOpen_le g) c]; exact (hσ _).trans (hc c)
  refine ⟨Spec.map (CommRingCat.ofHom σ) ≫ hW.fromSpec, ?_, fun χ => ?_⟩
  · rw [Category.assoc, fromSpec_f, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext hσc
  · let σ' : Γ(Y, Y.basicOpen g) →+* ℂ := χ.toRingHom.comp σ
    have hc' : ∀ c, σ' (rho f _ c) = c := fun c => by
      show χ (σ _) = c
      rw [hσc]; exact χ.commutes c
    refine ⟨jp hW σ' hc', ?_, In_jp_of_isAffineOpen hW σ' hc', fun t => ?_⟩
    · show Spec.map (CommRingCat.ofHom σ') ≫ hW.fromSpec = _
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    · have hin := In_jp_of_isAffineOpen hW σ' hc'
      have hU : In (jp hW σ' hc') U := hin.mono (Y.basicOpen_le _)
      rw [← ev_res (Y.basicOpen_le g) t hin, eval_pointOfRingHom hW σ' hc']
      show χ (σ _) = _
      rw [show σ _ = lam t from hσ t]

theorem char_pt (hP : CharactersAndPoints) {U : Y.Opens} (g : Γ(Y, U)) (hW : IsAffineOpen (Y.basicOpen g)) (χ : Γ(Y, U) →+* ℂ)
    (hχ : ∀ c, χ (sectionsStructureHom f U c) = c) (hg : χ g ≠ 0) : ∃ p : ComplexPointsOver f, In p U ∧ ∀ t, ev U t p = χ t := by
  let _ := (sectionsStructureHom f U).toAlgebra
  let χa : Γ(Y, U) →ₐ[ℂ] ℂ := { toRingHom := χ, commutes' := hχ }
  obtain ⟨y, hyU, hyo, hyv⟩ := (hP Y f U).2.1 ⊤ ⟨g, trivial⟩ (χa.comp (⊤ : Subalgebra ℂ Γ(Y, U)).val) hW
    (fun y => ⟨0, trivial⟩) hg
  refine ⟨⟨y, hyo⟩, hyU, fun t => ?_⟩
  rw [ev_of t (y := ⟨y, hyo⟩) hyU]
  exact hyv ⟨t, trivial⟩

theorem point_eq_of_values_eq (hP : CharactersAndPoints) {U : Y.Opens} (g : Γ(Y, U)) (hW : IsAffineOpen (Y.basicOpen g)) {p p' : ComplexPointsOver f}
    (h : In p (Y.basicOpen g)) (h' : In p' (Y.basicOpen g)) (H : ∀ t : Γ(Y, U), ev U t p = ev U t p') : p = p' := by
  refine complexPointsOver_ext_of_ev_eq hW h h' fun b => ?_
  obtain ⟨K, t', e⟩ := ((hP Y f U).2.2.1 g _ (Y.basicOpen_le g) rfl).2.1 b
  have key : ∀ q : ComplexPointsOver f, In q (Y.basicOpen g) → ev U t' q = ev U g q ^ K * ev _ b q := fun q hq => by
    have hU := hq.mono (Y.basicOpen_le g)
    have := congrArg (fun u => ev _ u q) e
    beta_reduce at this
    rwa [ev_res _ _ hq, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_mul _ _ hq, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_pow _ _ hq, ev_res _ _ hq] at this
  have hne := (in_basicOpen g (h.mono (Y.basicOpen_le g))).1 h
  have e1 := key p h
  rw [H t', key p' h', H g] at e1
  exact (mul_left_cancel₀ (pow_ne_zero K (by rw [← H g]; exact hne)) e1).symm

end pts

theorem aff_pre {Y' Y : SmallScheme₂} (q : Y' ⟶ Y) [IsAffineHom q] {U : Y.Opens} (g : Γ(Y, U))
    (hW : IsAffineOpen (Y.basicOpen g)) : Y'.basicOpen (q.appLE U (q ⁻¹ᵁ U) le_rfl g) = q ⁻¹ᵁ Y.basicOpen g ∧
      IsAffineOpen (Y'.basicOpen (q.appLE U (q ⁻¹ᵁ U) le_rfl g)) := by
  have e : Y'.basicOpen (q.appLE U (q ⁻¹ᵁ U) le_rfl g) = q ⁻¹ᵁ Y.basicOpen g := by
    rw [Scheme.basicOpen_appLE]
    exact inf_eq_right.2 (q.preimage_mono (Y.basicOpen_le g))
  exact ⟨e, e ▸ hW.preimage q⟩

theorem fib_fin {Y' Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {f' : Y' ⟶ Sp ℂ} (q : Y' ⟶ Y) [IsFinite q] {W : Y.Opens}
    (hW : IsAffineOpen W) (p₀ : ComplexPointsOver f) (h0 : In p₀ W) : {p : ComplexPointsOver f' | p.1 ≫ q = p₀.1}.Finite := by
  have hW' : IsAffineOpen (q ⁻¹ᵁ W) := hW.preimage q
  have h0' : ⊤ ≤ p₀.1 ⁻¹ᵁ W := h0
  have hfin : (q.app W).hom.Finite := IsFinite.finite_app q W hW
  have hin : ∀ p : ComplexPointsOver f', p.1 ≫ q = p₀.1 → ⊤ ≤ p.1 ⁻¹ᵁ (q ⁻¹ᵁ W) := fun p e => by
    have : ⊤ ≤ (p.1 ≫ q) ⁻¹ᵁ W := by rw [e]; exact h0
    simpa only [Scheme.Hom.comp_preimage] using this
  have hc : ∀ (p : ComplexPointsOver f') (e : p.1 ≫ q = p₀.1),
      (pointEvalRingHom p.1 _ (hin p e)).comp (q.app W).hom = pointEvalRingHom p₀.1 W h0' := fun p e => by
    ext t
    show pointEvalRingHom p.1 _ _ (q.app W t) = pointEvalRingHom p₀.1 W h0' t
    rw [pointEvalRingHom_apply, pointEvalRingHom_apply, Scheme.Hom.app_eq_appLE, Cfx.evalAt_appLE q le_rfl p.1 (hin p e) (by rw [e]; exact h0') t]
    exact Cfx.ev_congr e _ _ t
  have := (fin_chars _ hfin (pointEvalRingHom p₀.1 W h0')).to_subtype
  let J : {p : ComplexPointsOver f' | p.1 ≫ q = p₀.1} → {ρ : Γ(Y', q ⁻¹ᵁ W) →+* ℂ | ρ.comp (q.app W).hom = pointEvalRingHom p₀.1 W h0'} :=
    fun p => ⟨pointEvalRingHom p.1.1 _ (hin p.1 p.2), hc p.1 p.2⟩
  have hJ : Function.Injective J := fun p p' e => by
    apply Subtype.ext
    refine complexPointsOver_ext_of_ev_eq hW' (hin p.1 p.2) (hin p'.1 p'.2) fun b => ?_
    rw [ev_of b (hin p.1 p.2), ev_of b (hin p'.1 p'.2)]
    exact congrArg (fun ρ : Γ(Y', q ⁻¹ᵁ W) →+* ℂ => ρ b) (congrArg Subtype.val e)
  have := Finite.of_injective J hJ
  exact Set.toFinite _
end UniformisedCompactification.Cdx
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
namespace UniformisedCompactification.Cdx
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem act_mul (a b : GL RankFourIndex F) (Z : Frame₃ F) : actF (a * b).val Z = actF a.val (actF b.val Z) := by
  funext w
  simp [actF, Matrix.map_mul, Matrix.mul_assoc]

theorem act_one (Z : Frame₃ F) : actF (1 : GL RankFourIndex F).val Z = Z := by
  funext w
  simp [actF]

theorem act_chg (a : GL RankFourIndex F) (Z : Frame₃ F) (h : PlacewiseMatrixTwo F) : actF a.val (changeFrame₃ Z h) = changeFrame₃ (actF a.val Z) h := by
  funext w
  simp [actF, changeFrame₃, Matrix.mul_assoc]

theorem act_inv (a : GL RankFourIndex F) (Z : Frame₃ F) : actF a⁻¹.val (actF a.val Z) = Z := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem chg_inv {h : PlacewiseMatrixTwo F} (hh : detProd h ≠ 0) (Z : Frame₃ F) : changeFrame₃ (changeFrame₃ Z h) (fun w => (h w)⁻¹) = Z := by
  funext w
  have h1 : (h w).det ≠ 0 := Finset.prod_ne_zero_iff.1 hh w (Finset.mem_univ _)
  simp only [changeFrame₃]
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h1), Matrix.mul_one]

section coset
variable {X Y Y' : SmallScheme₂} {f : Y ⟶ Sp ℂ} {f' : Y' ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} {a' : Y' ⟶ X}

theorem pi_act (hN : StandardSequenceProperties) (u : Unif F f ω a) {j : u.J} {Z : Frame₃ F} (hZ : IsNeg Z) {γ : GL RankFourIndex F} (hγ : γ ∈ u.Γ j) :
    u.π j (actF γ.val Z) = u.π j Z :=
  BoundaryCharacterLemmas.pi_frame u hZ ((hN F).2.1 Z γ ((u.ari j).uni γ hγ) hZ) hγ (h := fun _ => 1) (by simp [detProd])
    (by funext w; simp [changeFrame₃])

theorem coset_ex (hN : StandardSequenceProperties) (u : Unif F f ω a) (u' : Unif F f' ω a') (jj : u.J) (j' : u'.J) (q : Y' ⟶ Y) [IsFinite q]
    (sub : u'.Γ j' ≤ u.Γ jj) (pi : ∀ Z, IsNeg Z → u'.π j' Z ≫ q = u.π jj Z) {W : Y.Opens} (hW : IsAffineOpen W)
    {Z₀ : Frame₃ F} (hZ₀ : IsNeg Z₀) (h0 : ⊤ ≤ u.π jj Z₀ ⁻¹ᵁ W) (γs : ℕ → GL RankFourIndex F) (hγ : ∀ n, γs n ∈ u.Γ jj) :
    ∃ γ₀ ∈ u.Γ jj, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ m, ∃ γ' ∈ u'.Γ j', γs (ψ m) = γ' * γ₀ := by
  have hneg : ∀ n, IsNeg (actF (γs n).val Z₀) := fun n => (hN F).2.1 _ _ ((u.ari jj).uni _ (hγ n)) hZ₀
  let p₀ : ComplexPointsOver f := ⟨u.π jj Z₀, u.ovr jj Z₀ hZ₀⟩
  have hfin := fib_fin (f := f) (f' := f') q hW p₀ h0
  have := hfin.to_subtype
  let w : ℕ → {p : ComplexPointsOver f' | p.1 ≫ q = p₀.1} := fun n =>
    ⟨⟨u'.π j' (actF (γs n).val Z₀), u'.ovr j' _ (hneg n)⟩, by
      show u'.π j' _ ≫ q = u.π jj Z₀
      rw [pi _ (hneg n), pi_act hN u hZ₀ (hγ n)]⟩
  obtain ⟨t, ψ, hψ, ht⟩ := BoundaryCharacterLemmas.exists_const_subseq w
  refine ⟨γs (ψ 0), hγ _, ψ, hψ, fun m => ?_⟩
  have e0 : u'.π j' (actF (γs (ψ m)).val Z₀) = u'.π j' (actF (γs (ψ 0)).val Z₀) := by
    have := (ht m).trans (ht 0).symm
    exact congrArg Subtype.val (congrArg Subtype.val this)
  obtain ⟨-, γ', hγ', h, hh, e⟩ := (u'.eq_iff j' j' _ _ (hneg _) (hneg _)).1 e0
  have hfree := ((freeProperlyDiscontinuous_holds F) _ _ _ (u.ari jj)).1 ((γs (ψ 0))⁻¹ * (γ' * γs (ψ m)))
    (mul_mem (inv_mem (hγ _)) (mul_mem (sub hγ') (hγ _))) Z₀ hZ₀ (fun w => (h w)⁻¹) (by
      rw [act_mul, act_mul]
      have e2 := congrArg (fun A => changeFrame₃ A fun w => (h w)⁻¹) e
      simp only [chg_inv hh] at e2
      rw [← e2, act_chg, act_inv])
  refine ⟨γ'⁻¹, inv_mem hγ', ?_⟩
  have e3 : γ' * γs (ψ m) = γs (ψ 0) := by
    have := congrArg (fun A => γs (ψ 0) * A) hfree
    simpa [mul_assoc] using this
  rw [← e3]; group
end coset

section conv
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

theorem not_conv' (hT : UniformisationContinuousOpen) (hS : SectionsOfCocyclePowers) [IsQuasiCompactSeparated Y] [SmoothOfRelativeDimension (domainDim F) f] [IsAffineHom a]
    (u : Unif F f ω a) {k M : ℕ} {s : Fin M → LocalSectionFamily₂ ω a} {φ : Fin M → u.J → Frame₃ F → ℂ} (fam : u.Fam k M s φ)
    (i : Fin M) (r : Fin M → Γ(Y, ω.nz a (s i))) (G : Finset Γ(Y, ω.nz a (s i)))
    (hr : ∀ l, IsRat ω a (s i) (s l) 1 (r l)) (hsup : ⨆ g ∈ G, Y.basicOpen g = ω.nz a (s i))
    (j : u.J) (W : ℕ → Frame₃ F) (hW : ∀ m, IsNeg (W m)) (W₀ : Frame₃ F) (hW₀ : IsNeg W₀)
    (tW : Tendsto W atTop (𝓝 W₀)) (h : ∀ m, ⊤ ≤ u.π j (W m) ⁻¹ᵁ ω.nz a (s i)) (c : Fin M → ℂ)
    (hc : ∀ l, Tendsto (fun m => evalAt _ _ (h m) (r l)) atTop (𝓝 (c l))) :
    ∃ g' ∈ G, ¬ Tendsto (fun m => evalAt _ _ (h m) g') atTop (𝓝 0) := by
  have hs' : Smooth f := SmoothOfRelativeDimension.smooth (domainDim F) f
  have hlft : LocallyOfFiniteType f := inferInstance
  have hln : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hrep : ∀ l, u.Rep (k * 1) (s l) (φ l) := fun l => by simpa using fam.rep l
  have heq : ∀ l m, evalAt _ _ (h m) (r l) * φ i j (W m) = φ l j (W m) :=
    fun l m => by
      simpa using (rep_rat u hS (fam.sec i) (fam.rep i) (hrep l) (hr l) j (hW m)).2 (h m)
  have hlim : ∀ l, Tendsto (fun m => φ l j (W m)) atTop (𝓝 (φ l j W₀)) :=
    fun l => (((fam.fam j).mf l).hol.continuousOn _ hW₀).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tW, Eventually.of_forall hW⟩)
  have hval : ∀ l, φ l j W₀ = c l * φ i j W₀ := fun l =>
    tendsto_nhds_unique (hlim l) (((hc l).mul (hlim i)).congr fun m => heq l m)
  obtain ⟨l, hl⟩ := (fam.fam j).int _ hW₀
  have hi : φ i j W₀ ≠ 0 := fun e => hl (by rw [hval l, e, mul_zero])
  have h₀ := (BoundaryCharacterLemmas.rep_nz u hS (fam.sec i) (fam.rep i) j hW₀).2 hi
  obtain ⟨g', hg', hne⟩ := BoundaryCharacterLemmas.mem_sup (f := f) (y := ⟨_, u.ovr j _ hW₀⟩) hsup h₀
  refine ⟨g', hg', fun hz => hne ?_⟩
  have := ((hT F X Y f ω a u).1 j _ _ _ h₀ hW hW₀ tW).2 h g'
  have e := tendsto_nhds_unique this hz
  exact (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of (f := f) (y := ⟨_, u.ovr j _ hW₀⟩) g' h₀).trans e
end conv
end UniformisedCompactification.Cdx
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
namespace UniformisedCompactification.Cdx
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω} (y : AdaptedCorrespondenceData x c)

structure ArcSequenceData₂ (D : ℕ) (x' : ℕ → (y.B →ₐ[ℂ] ℂ)) (s : ℕ → ℂ) (ε : ℝ) (Zf : ℂ → Frame₃ F) (γ : GL RankFourIndex F)
    (v : ℕ → ℂ) (ψ : ℕ → ℕ) : Prop where
  hol : DifferentiableOn ℂ Zf {v | 0 < v.im}
  neg : ∀ v : ℂ, 0 < v.im → IsNeg (Zf v)
  mem : γ ∈ x.u.Γ (y.ι y.j')
  mon : ∀ v : ℂ, 0 < v.im → ∃ h, detProd h ≠ 0 ∧ Zf (v + (D.factorial : ℝ)) = changeFrame₃ (actF γ.val (Zf v)) h
  mono : StrictMono ψ
  im : ∀ n, 0 < (v n).im
  re : ∀ n, |(v n).re| ≤ 1
  nrm : ∀ n, ‖s (ψ n)‖ = ε * Real.exp (-(2 * Real.pi) * (v n).im)
  pt : ∀ n, ∃ h : ⊤ ≤ y.u'.π y.j' (Zf (v n)) ⁻¹ᵁ y.U₁, ∀ b : Γ(y.y.Y, y.U₁), evalAt _ _ h b = x' (ψ n) b

include y in
theorem val_pt {Z : Frame₃ F} (hZ : IsNeg Z) (h : ⊤ ≤ y.u'.π y.j' Z ⁻¹ᵁ y.U₁) (d : y.B →ₐ[ℂ] ℂ)
    (hd : ∀ b : Γ(y.y.Y, y.U₁), evalAt _ _ h b = d b) :
    ∃ hU : ⊤ ≤ x.u.π (y.ι y.j') Z ⁻¹ᵁ x.U, ∀ t : Γ(x.XC, x.U), evalAt _ _ hU t = d (y.pull t) := by
  have e := y.π₁ y.j' Z hZ
  have h' : ⊤ ≤ (y.u'.π y.j' Z ≫ y.y.q₁) ⁻¹ᵁ x.U := by
    simpa only [Scheme.Hom.comp_preimage] using h
  refine ⟨e ▸ h', fun t => ?_⟩
  rw [← Cfx.ev_congr e h', ← Cfx.evalAt_appLE y.y.q₁ le_rfl _ h h' t, hd]
  rfl

theorem arc_data (hN : StandardSequenceProperties) (hT : UniformisationContinuousOpen) (hS : SectionsOfCocyclePowers) (hI : BaseVarietyProperties₂) {D : ℕ} {x' : ℕ → (y.B →ₐ[ℂ] ℂ)} {s : ℕ → ℂ} {ε : ℝ}
    {Zf : ℂ → Frame₃ F} {γ : GL RankFourIndex F} {v : ℕ → ℂ} {ψ : ℕ → ℕ} (A : ArcSequenceData₂ y D x' s ε Zf γ v ψ) (χ : y.B →ₐ[ℂ] ℂ)
    (hχ : ∀ b, Tendsto (fun n => x' n b) atTop (𝓝 (χ b))) (hG : ∀ g ∈ x.G x.i, χ (y.pull g) = 0)
    {L : Matrix RankFourIndex (Fin 2) F} {m : ℕ} {β : Γ(y.y.Y, y.U₁)} (hB : y.IsSeriesQuotientExtended L m β) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hb : ∀ n, ε₁ ≤ ‖x' (ψ n) β‖) : ∃ R ε₂ : ℝ, 0 < R ∧ 0 < ε₂ ∧ NoLim (x.u.Γ (y.ι y.j')) (fun n => Zf (v n)) ∧
      (∀ n, ε₂ * familySupNorm₂ (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ^ m ≤
        ‖poincareEisenstein (y.u'.Γ y.j') L (2 * x.k * m) (Zf (v n))‖) ∧
      (∀ n, familySupNorm₂ (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ≤ R * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖) ∧
      ∀ n, x.φ x.i (y.ι y.j') (Zf (v n)) ≠ 0 := by
  obtain ⟨⟨i1, i2, i3, i4, -⟩, -⟩ := hI F x
  have hneg : ∀ n, IsNeg (Zf (v n)) := fun n => A.neg _ (A.im n)
  choose h hh using A.pt
  have hvp := fun n => val_pt y (hneg n) (h n) (x' (ψ n)) (hh n)
  choose hU hv using hvp
  have conv : ∀ t : Γ(x.XC, x.U), Tendsto (fun n => evalAt _ _ (hU n) t) atTop (𝓝 (χ (y.pull t))) := fun t =>
    ((hχ (y.pull t)).comp A.mono.tendsto_atTop).congr fun n => (hv n t).symm
  have hrep : ∀ l, x.u.Rep (x.k * 1) (x.s l) (x.φ l) := fun l => by simpa using x.fam.rep l
  have heq : ∀ l n, evalAt _ _ (hU n) (x.r x.i l) * x.φ x.i (y.ι y.j') (Zf (v n)) = x.φ l (y.ι y.j') (Zf (v n)) :=
    fun l n => by
      simpa using (rep_rat x.u hS (x.fam.sec x.i) (x.fam.rep x.i) (hrep l) (x.good.rat x.i l) _ (hneg n)).2 (hU n)
  have hbd : ∀ l, ∃ R : ℝ, ∀ n, ‖evalAt _ _ (hU n) (x.r x.i l)‖ ≤ R := fun l => by
    obtain ⟨R, hR⟩ := (conv (x.r x.i l)).norm.bddAbove_range
    exact ⟨R, fun n => hR ⟨n, rfl⟩⟩
  choose R₀ hR₀ using hbd
  let R : ℝ := 1 + ∑ l, |R₀ l|
  have hRpos : 0 < R := by
    have : 0 ≤ ∑ l, |R₀ l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [R]; linarith
  have hR : ∀ l n, ‖evalAt _ _ (hU n) (x.r x.i l)‖ ≤ R := fun l n => by
    have h1 : |R₀ l| ≤ ∑ l, |R₀ l| := Finset.single_le_sum (f := fun l => |R₀ l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    have h2 := le_abs_self (R₀ l)
    have h3 := hR₀ l n
    simp only [R]; linarith
  have : Nonempty (Fin x.M) := ⟨x.i⟩
  have hsup : ∀ n, familySupNorm₂ (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ≤ R * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ := fun n =>
    ciSup_le fun l => by
      show ‖x.φ l (y.ι y.j') (Zf (v n))‖ ≤ _
      rw [← heq l n, norm_mul]
      exact mul_le_mul_of_nonneg_right (hR l n) (norm_nonneg _)
  have hnn : ∀ n, 0 ≤ familySupNorm₂ (fun i => x.φ i (y.ι y.j')) (Zf (v n)) := fun n =>
    Real.iSup_nonneg fun _ => norm_nonneg _
  have hne : ∀ n, x.φ x.i (y.ι y.j') (Zf (v n)) ≠ 0 := fun n =>
    (BoundaryCharacterLemmas.rep_nz x.u hS (x.fam.sec x.i) (x.fam.rep x.i) _ (hneg n)).1 (hU n)
  refine ⟨R, ε₁ / R ^ m, hRpos, div_pos hε₁ (pow_pos hRpos m), ?_, fun n => ?_, hsup, hne⟩
  · intro Z₀ φ' γ' h' hZ₀ hφ' hγ' hh' ht
    let W' : ℕ → Frame₃ F := fun m => changeFrame₃ (actF (γ' m).val (Zf (v (φ' m)))) (h' m)
    have hW' : ∀ m, IsNeg (W' m) := fun m => (hN F).2.2.1 _ _ (hh' m)
      ((hN F).2.1 _ _ ((x.u.ari _).uni _ (hγ' m)) (hneg _))
    have hπ : ∀ m, x.u.π (y.ι y.j') (W' m) = x.u.π (y.ι y.j') (Zf (v (φ' m))) := fun m =>
      ((x.u.eq_iff _ _ _ _ (hneg _) (hW' m)).2 ⟨rfl, γ' m, hγ' m, h' m, hh' m, rfl⟩).symm
    have h'' : ∀ m, ⊤ ≤ x.u.π (y.ι y.j') (W' m) ⁻¹ᵁ x.U := fun m => by rw [hπ]; exact hU _
    have conv' : ∀ t : Γ(x.XC, x.U), Tendsto (fun m => evalAt _ _ (h'' m) t) atTop (𝓝 (χ (y.pull t))) := fun t =>
      ((conv t).comp hφ'.tendsto_atTop).congr fun m => Cfx.ev_congr (hπ m).symm _ _ t
    obtain ⟨g', hg', hnot⟩ := not_conv' hT hS x.u x.fam x.i (x.r x.i) (x.G x.i) (x.good.rat x.i) (x.good.sup x.i)
      (y.ι y.j') W' hW' Z₀ hZ₀ ht h'' _ fun l => conv' (x.r x.i l)
    exact hnot (by simpa [hG g' hg'] using conv' g')
  · have e1 := hB.2.2.2 y.j' (Zf (v n)) (h n) (hneg n)
    rw [if_pos rfl, hh n] at e1
    rw [← e1, norm_mul, norm_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hRpos m)]
    have h2 : familySupNorm₂ (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ^ m ≤ (R * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖) ^ m :=
      pow_le_pow_left₀ (hnn n) (hsup n) m
    rw [mul_pow] at h2
    calc ε₁ * familySupNorm₂ (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ^ m
        ≤ ε₁ * (R ^ m * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ ^ m) := mul_le_mul_of_nonneg_left h2 hε₁.le
      _ ≤ ‖x' (ψ n) β‖ * (R ^ m * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ ^ m) :=
        mul_le_mul_of_nonneg_right (hb n) (by positivity)
      _ = _ := by ring

theorem arc_fin {D : ℕ} {x' : ℕ → (y.B →ₐ[ℂ] ℂ)} {s : ℕ → ℂ} {ε : ℝ} (hε : 0 < ε)
    {Zf : ℂ → Frame₃ F} {γ : GL RankFourIndex F} {v : ℕ → ℂ} {ψ : ℕ → ℕ} (A : ArcSequenceData₂ y D x' s ε Zf γ v ψ) {e K : ℕ} {τ : Frame₃ F → ℂ}
    {z : Γ(y.y.Y, y.U₁)} (hz : y.IsVal e τ z) {R C : ℝ}
    (hsup : ∀ n, familySupNorm₂ (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ≤ R * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖)
    (hne : ∀ n, x.φ x.i (y.ι y.j') (Zf (v n)) ≠ 0)
    (hC : ∀ n, ‖τ (actF y.lev (Zf (v n)))‖ ≤ C * Real.exp (-(2 * Real.pi * K) * (v n).im) *
      familySupNorm₂ (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ^ e) :
    ∃ C' : ℝ, ∀ n, ‖x' (ψ n) z‖ ≤ C' * ‖s (ψ n)‖ ^ K := by
  have hκ : 0 < ‖y.κ ^ (x.k * e)‖ := norm_pos_iff.2 (pow_ne_zero _ y.κne)
  refine ⟨|C| * R ^ e / ‖y.κ ^ (x.k * e)‖ / ε ^ K, fun n => ?_⟩
  obtain ⟨h, hh⟩ := A.pt n
  have hneg := A.neg _ (A.im n)
  have e1 := hz (Zf (v n)) h hneg
  rw [hh] at e1
  have hφ : 0 < ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ ^ e := pow_pos (norm_pos_iff.2 (hne n)) e
  have hnn : 0 ≤ familySupNorm₂ (fun i => x.φ i (y.ι y.j')) (Zf (v n)) := Real.iSup_nonneg fun _ => norm_nonneg _
  have hE : Real.exp (-(2 * Real.pi * K) * (v n).im) = (‖s (ψ n)‖ / ε) ^ K := by
    rw [A.nrm n, mul_div_cancel_left₀ _ hε.ne', ← Real.exp_nat_mul]
    congr 1; ring
  have h2 : familySupNorm₂ (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ^ e ≤ R ^ e * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ ^ e := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hnn (hsup n) e
  have h3 := hC n
  rw [← e1, norm_mul, norm_mul, norm_pow _ e, hE] at h3
  have h4 : ‖y.κ ^ (x.k * e)‖ * ‖x' (ψ n) z‖ * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ ^ e ≤
      |C| * R ^ e * (‖s (ψ n)‖ / ε) ^ K * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ ^ e := by
    refine h3.trans ?_
    have hq : 0 ≤ (‖s (ψ n)‖ / ε) ^ K := by positivity
    calc C * (‖s (ψ n)‖ / ε) ^ K * familySupNorm₂ (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ^ e
        ≤ |C| * (‖s (ψ n)‖ / ε) ^ K * familySupNorm₂ (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ^ e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hq) (pow_nonneg hnn e)
      _ ≤ |C| * (‖s (ψ n)‖ / ε) ^ K * (R ^ e * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ ^ e) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_right h4 hφ
  rw [div_pow] at h5
  rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hεK : 0 < ε ^ K := pow_pos hε K
  have h6 : ‖y.κ ^ (x.k * e)‖ * ‖x' (ψ n) z‖ * ε ^ K ≤ |C| * R ^ e * ‖s (ψ n)‖ ^ K := by
    have := mul_le_mul_of_nonneg_right h5 hεK.le
    rwa [mul_assoc (|C| * R ^ e), div_mul_cancel₀ _ hεK.ne'] at this
  nlinarith [h6]
end UniformisedCompactification.Cdx
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev ev_of in_basicOpen)
noncomputable section
namespace UniformisedCompactification.Cdx
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

instance rngN (x : BaseVarietyData F) (ν : BlowupChartEtaleData x.B (x.G x.i)) : CommRing ν.T := ν.rng
instance algN (x : BaseVarietyData F) (ν : BlowupChartEtaleData x.B (x.G x.i)) : Algebra ℂ ν.T := ν.alg

section diff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def frameActionContinuousLinearMap (g : Matrix RankFourIndex RankFourIndex F) : Frame₃ F →L[ℂ] Frame₃ F where
  toFun := actF g
  map_add' Z W := by funext w; simp [actF, Matrix.mul_add]
  map_smul' c Z := by funext w; simp [actF]
  cont := continuous_pi fun w => Continuous.matrix_mul continuous_const (continuous_apply w)

theorem act_diff {Z : ℂ → Frame₃ F} {S : Set ℂ} (g : Matrix RankFourIndex RankFourIndex F) (h : DifferentiableOn ℂ Z S) :
    DifferentiableOn ℂ (fun v => actF g (Z v)) S :=
  fun u hu => show DifferentiableWithinAt ℂ ((frameActionContinuousLinearMap g) ∘ Z) S u from
    ((frameActionContinuousLinearMap g).differentiableAt).comp_differentiableWithinAt u (h u hu)
end diff

theorem im_tendsto {s : ℕ → ℂ} {v : ℕ → ℂ} {ε : ℝ} (hε : 0 < ε) (hs : Tendsto s atTop (𝓝 0))
    (hn : ∀ n, ‖s n‖ = ε * Real.exp (-(2 * Real.pi) * (v n).im)) : Tendsto (fun n => (v n).im) atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  have hpos : 0 < ε * Real.exp (-(2 * Real.pi) * R) := mul_pos hε (Real.exp_pos _)
  filter_upwards [hs.norm.eventually_lt_const (by simpa using hpos)] with n hlt
  rw [hn n] at hlt
  have h1 := lt_of_mul_lt_mul_left hlt hε.le
  have h2 := Real.exp_lt_exp.1 h1
  have hpi := Real.pi_pos
  nlinarith

theorem step (hS : SectionsOfCocyclePowers) (hP : CharactersAndPoints) (hI : BaseVarietyProperties₂) {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω} (y : AdaptedCorrespondenceData x c)
    (ν : BlowupChartEtaleData x.B (x.G x.i)) {L : Matrix RankFourIndex (Fin 2) F} {m : ℕ} {β : Γ(y.y.Y, y.U₁)} (hB : y.IsSeriesQuotientExtended L m β)
    (d : y.B →ₐ[ℂ] ℂ) (χT : ν.T →ₐ[ℂ] ℂ) (h1 : χT.comp ν.lam = d.comp y.pull) (hβ : d β ≠ 0) (p : ComplexPointsOver x.fC)
    (hp : In p (x.XC.basicOpen (show Γ(x.XC, x.U) from ν.g))) (hv : ∀ t : Γ(x.XC, x.U), ev x.U t p = χT (ν.lam t)) :
    ∃ Z', IsNeg Z' ∧ (∃ h : ⊤ ≤ y.u'.π y.j' Z' ⁻¹ᵁ y.U₁, ∀ b : Γ(y.y.Y, y.U₁), evalAt _ _ h b = d b) ∧
      x.u.π (y.ι y.j') Z' = p.1 := by
  obtain ⟨⟨i1, i2, i3, i4, -⟩, hY⟩ := hI F x
  obtain ⟨j1, j2, j3, j4, j5, j6, -⟩ := hY l c y
  have hs₁ : Smooth x.fC := SmoothOfRelativeDimension.smooth (domainDim F) x.fC
  have hl₁ : LocallyOfFiniteType x.fC := inferInstance
  have hs₂ : Smooth y.y.g := SmoothOfRelativeDimension.smooth (domainDim F) y.y.g
  have hl₂ : LocallyOfFiniteType y.y.g := inferInstance
  have isAffineOpen_coverInter : IsAffineOpen (x.XC.basicOpen (show Γ(x.XC, x.U) from ν.g)) := x.good.aff x.i ν.g ν.gm
  have hdg : d (y.pull ν.g) ≠ 0 := by
    have e : χT (ν.lam ν.g) = d (y.pull ν.g) := DFunLike.congr_fun h1 ν.g
    rw [← e]
    exact (ν.gu.map χT).ne_zero
  obtain ⟨p', hpU, hpv⟩ := char_pt (f := y.y.g) hP (U := y.U₁) (y.y.q₁.appLE x.U y.U₁ le_rfl (show Γ(x.XC, x.U) from ν.g))
    (aff_pre y.y.q₁ _ isAffineOpen_coverInter).2 d.toRingHom (fun c => d.commutes c) hdg
  obtain ⟨m', Z, hZ, e⟩ := y.u'.surj p'.1 p'.2
  have hin : ∀ m'', y.u'.π m'' Z = p'.1 → ⊤ ≤ x.u.π (y.ι m'') Z ⁻¹ᵁ x.U := fun m'' e' => by
    rw [← y.π₁ m'' Z hZ, e', Scheme.Hom.comp_preimage]; exact hpU
  have hm : m' = y.j' := by
    by_contra hne
    have hU' : ⊤ ≤ y.u'.π m' Z ⁻¹ᵁ y.U₁ := e ▸ hpU
    have e1 := hB.2.2.2 m' Z hU' hZ
    rw [if_neg hne] at e1
    have hφ := (BoundaryCharacterLemmas.rep_nz x.u hS (x.fam.sec x.i) (x.fam.rep x.i) (y.ι m') hZ).1 (hin m' e)
    have e2 : evalAt _ _ hU' β = d β := by
      rw [Cfx.ev_congr e hU' hpU β, ← UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of (y := p') β hpU]; exact hpv β
    rw [e2] at e1
    exact (mul_ne_zero hβ (pow_ne_zero m hφ)) e1
  subst hm
  have hU' : ⊤ ≤ y.u'.π y.j' Z ⁻¹ᵁ y.U₁ := e ▸ hpU
  have hval : ∀ b : Γ(y.y.Y, y.U₁), evalAt _ _ hU' b = d b := fun b => by
    rw [Cfx.ev_congr e hU' hpU b, ← UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of (y := p') b hpU]; exact hpv b
  obtain ⟨hU, hvU⟩ := val_pt y hZ hU' d hval
  refine ⟨Z, hZ, ⟨hU', hval⟩, ?_⟩
  let P' : ComplexPointsOver x.fC := ⟨x.u.π (y.ι y.j') Z, x.u.ovr _ _ hZ⟩
  have hev : ∀ t : Γ(x.XC, x.U), ev x.U t P' = ev x.U t p := fun t => by
    rw [hv t, ev_of (y := P') t hU, hvU t]
    exact (DFunLike.congr_fun h1 t).symm
  have hinP : In P' (x.XC.basicOpen (show Γ(x.XC, x.U) from ν.g)) := by
    refine (in_basicOpen (y := P') _ hU).2 ?_
    rw [hev]
    exact (in_basicOpen _ (hp.mono (x.XC.basicOpen_le _))).1 hp
  exact congrArg Subtype.val (point_eq_of_values_eq hP _ isAffineOpen_coverInter hinP hp hev)

theorem branch_ex (hB : BranchLiftsWithMonodromy) (hI : BaseVarietyProperties₂) (x : BaseVarietyData F) (ν : BlowupChartEtaleData x.B (x.G x.i)) (c : Fin (ν.e + 1) → ℂ) :
    ∃ (ε : ℝ) (_ : 0 < ε) (Bt : Type) (_ : Finite Bt) (j : Bt → x.u.J) (Z : Bt → ℂ → Frame₃ F) (γ : Bt → GL RankFourIndex F),
      (∀ b, DifferentiableOn ℂ (Z b) {v | 0 < v.im} ∧ γ b ∈ x.u.Γ (j b) ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z b v) ∧
        ∃ h, detProd h ≠ 0 ∧ Z b (v + (ν.D.factorial : ℝ)) = changeFrame₃ (actF (γ b).val (Z b v)) h) ∧
      ∀ (χ : ν.T →ₐ[ℂ] ℂ) (v : ℂ), 0 < v.im →
        (∀ i, χ (ν.P (MvPolynomial.X i)) =
          (c + Pi.single 0 (ε * Complex.exp (2 * Real.pi * Complex.I * v)) : Fin (ν.e + 1) → ℂ) i) →
        ∃ b, ∃ p : ComplexPointsOver x.fC, p.1 = x.u.π (j b) (Z b v) ∧ In p (x.XC.basicOpen (show Γ(x.XC, x.U) from ν.g)) ∧
          ∀ t : Γ(x.XC, x.U), ev x.U t p = χ (ν.lam t) := by
  obtain ⟨⟨i1, i2, i3, i4, -⟩, -⟩ := hI F x
  have hs₁ : Smooth x.fC := SmoothOfRelativeDimension.smooth (domainDim F) x.fC
  have hl₁ : LocallyOfFiniteType x.fC := inferInstance
  obtain ⟨yT, hy, hyp⟩ := arc_map (f := x.fC) (U := x.U) (show Γ(x.XC, x.U) from ν.g) (x.good.aff x.i ν.g ν.gm)
    ν.lam.toRingHom (fun c => ν.lam.commutes c) ν.gu
  obtain ⟨ε, hε, hne⟩ := eps_ex ν.mon c
  obtain ⟨Bt, hBt, j, Z, γ, h1, h2⟩ := hB F x.X x.XC x.fC x.ω x.b x.u ν.e ν.D ν.T ν.P ν.η ν.hη yT hy ν.fin ν.et ν.card c ε hε
    (fun s hs hlt => hne s hs hlt)
  refine ⟨ε, hε, Bt, hBt, j, Z, γ, h1, fun χ v hv hχ => ?_⟩
  obtain ⟨b, hb⟩ := h2 χ v hv hχ
  obtain ⟨p, e, hin, hval⟩ := hyp χ
  exact ⟨b, p, e.trans hb.symm, hin, hval⟩
end UniformisedCompactification.Cdx
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
namespace UniformisedCompactification
namespace Cdx
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem arc_ex (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) (hP : CharactersAndPoints) (hI : BaseVarietyProperties₂) {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω} (y : AdaptedCorrespondenceData x c)
    (ν : BlowupChartEtaleData x.B (x.G x.i)) (cc : Fin (ν.e + 1) → ℂ) {ε : ℝ} (hε : 0 < ε) {Bt : Type} [Finite Bt] (j : Bt → x.u.J)
    (Z : Bt → ℂ → Frame₃ F) (γ : Bt → GL RankFourIndex F)
    (hbr : ∀ b, DifferentiableOn ℂ (Z b) {v | 0 < v.im} ∧ γ b ∈ x.u.Γ (j b) ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z b v) ∧
        ∃ h, detProd h ≠ 0 ∧ Z b (v + (ν.D.factorial : ℝ)) = changeFrame₃ (actF (γ b).val (Z b v)) h)
    (hpt : ∀ (χ : ν.T →ₐ[ℂ] ℂ) (v : ℂ), 0 < v.im →
        (∀ i, χ (ν.P (MvPolynomial.X i)) =
          (cc + Pi.single 0 (ε * Complex.exp (2 * Real.pi * Complex.I * v)) : Fin (ν.e + 1) → ℂ) i) →
        ∃ b, ∃ p : ComplexPointsOver x.fC, p.1 = x.u.π (j b) (Z b v) ∧ In p (x.XC.basicOpen (show Γ(x.XC, x.U) from ν.g)) ∧
          ∀ t : Γ(x.XC, x.U), ev x.U t p = χ (ν.lam t))
    (x' : ℕ → (y.B →ₐ[ℂ] ℂ)) (xs : ℕ → (ν.T →ₐ[ℂ] ℂ)) (χ : y.B →ₐ[ℂ] ℂ) (s : ℕ → ℂ)
    (h1 : ∀ n, (xs n).comp ν.lam = (x' n).comp y.pull)
    (h2 : ∀ n i, xs n (ν.P (MvPolynomial.X i)) = (cc + Pi.single 0 (s n) : Fin (ν.e + 1) → ℂ) i)
    (h3 : ∀ n, s n ≠ 0) (h4 : Tendsto s atTop (𝓝 0)) (h5 : ∀ b, Tendsto (fun n => x' n b) atTop (𝓝 (χ b)))
    {L : Matrix RankFourIndex (Fin 2) F} {m : ℕ} {β : Γ(y.y.Y, y.U₁)} (hB : y.IsSeriesQuotientExtended L m β) (hχ : χ β ≠ 0) :
    ∃ (Zf : ℂ → Frame₃ F) (γ' : GL RankFourIndex F) (v : ℕ → ℂ) (ψ : ℕ → ℕ), ArcSequenceData₂ y ν.D x' s ε Zf γ' v ψ ∧
      ∀ n, ‖χ β‖ / 2 ≤ ‖x' (ψ n) β‖ := by
  obtain ⟨⟨i1, i2, i3, i4, -⟩, hY⟩ := hI F x
  obtain ⟨j1, j2, j3, j4, j5, j6, -⟩ := hY l c y
  have hχ2 : 0 < ‖χ β‖ / 2 := half_pos (norm_pos_iff.2 hχ)
  have ev1 : ∀ᶠ n in atTop, ‖s n‖ < ε := h4.norm.eventually_lt_const (by simpa using hε)
  have ev2 : ∀ᶠ n in atTop, ‖χ β‖ / 2 < ‖x' n β‖ :=
    (h5 β).norm.eventually_const_lt (half_lt_self (norm_pos_iff.2 hχ))
  obtain ⟨N, hNn⟩ := eventually_atTop.1 (ev1.and ev2)
  have hlog := fun n => log_ex hε (h3 (n + N)) (hNn _ (Nat.le_add_left _ _)).1
  choose v hv1 hv2 hv3 hv4 using hlog
  have hbp := fun n => hpt (xs (n + N)) (v n) (hv1 n) fun i => by rw [h2, ← hv3 n]
  choose b p hp1 hp2 hp3 using hbp
  have hβ : ∀ n, x' (n + N) β ≠ 0 := fun n =>
    norm_pos_iff.1 (hχ2.trans (hNn _ (Nat.le_add_left _ _)).2)
  have hst := fun n => step hS hP hI y ν hB (x' (n + N)) (xs (n + N)) (h1 _) (hβ n) (p n) (hp2 n) (hp3 n)
  choose Z' hZ' hh hπ using hst
  choose hU hUv using hh
  obtain ⟨b₀, ψ₁, hψ₁, hb₀⟩ := BoundaryCharacterLemmas.exists_const_subseq b
  have hneg₀ : ∀ v : ℂ, 0 < v.im → IsNeg (Z b₀ v) := fun v hv => ((hbr b₀).2.2 v hv).1
  have hπ' : ∀ m, x.u.π (j b₀) (Z b₀ (v (ψ₁ m))) = x.u.π (y.ι y.j') (Z' (ψ₁ m)) := fun m => by
    rw [hπ, hp1, hb₀]
  have hj : j b₀ = y.ι y.j' := ((x.u.eq_iff _ _ _ _ (hneg₀ _ (hv1 _)) (hZ' _)).1 (hπ' 0)).1
  have hfr : ∀ m, ∃ γ₁ ∈ x.u.Γ (y.ι y.j'), ∃ h, detProd h ≠ 0 ∧
      Z' (ψ₁ m) = changeFrame₃ (actF γ₁.val (Z b₀ (v (ψ₁ m)))) h := fun m => by
    obtain ⟨-, γ₁, hγ₁, h, hh, e⟩ := (x.u.eq_iff _ _ _ _ (hneg₀ _ (hv1 _)) (hZ' _)).1 (hπ' m)
    exact ⟨γ₁, hj ▸ hγ₁, h, hh, e⟩
  choose γs hγs hc hhc hec using hfr
  have hγb : γ b₀ ∈ x.u.Γ (y.ι y.j') := hj ▸ (hbr b₀).2.1
  have hin0 : ⊤ ≤ x.u.π (y.ι y.j') (Z b₀ (v (ψ₁ 0))) ⁻¹ᵁ x.XC.basicOpen (show Γ(x.XC, x.U) from ν.g) := by
    rw [← hj, ← hb₀ 0, ← hp1]; exact hp2 _
  obtain ⟨γ₀, hγ₀, ψ₂, hψ₂, hcos⟩ := coset_ex hN x.u y.u' (y.ι y.j') y.j' y.y.q₁ (y.sub y.j')
    (fun Z hZ => y.π₁ y.j' Z hZ) (x.good.aff x.i ν.g ν.gm) (hneg₀ _ (hv1 (ψ₁ 0))) hin0 γs hγs
  have huni : IsUni γ₀ := (x.u.ari _).uni _ hγ₀
  refine ⟨fun w => actF γ₀.val (Z b₀ w), γ₀ * γ b₀ * γ₀⁻¹, fun m => v (ψ₁ (ψ₂ m)), fun m => ψ₁ (ψ₂ m) + N, ?_,
    fun n => (hNn _ (Nat.le_add_left _ _)).2.le⟩
  exact
  { hol := act_diff _ (hbr b₀).1
    neg := fun w hw => (hN F).2.1 _ _ huni (hneg₀ w hw)
    mem := mul_mem (mul_mem hγ₀ hγb) (inv_mem hγ₀)
    mon := fun w hw => by
      obtain ⟨h, hh, e⟩ := ((hbr b₀).2.2 w hw).2
      refine ⟨h, hh, ?_⟩
      show actF γ₀.val (Z b₀ _) = changeFrame₃ (actF (γ₀ * γ b₀ * γ₀⁻¹).val (actF γ₀.val (Z b₀ w))) h
      rw [e, act_chg, ← act_mul (γ₀ * γ b₀ * γ₀⁻¹), show γ₀ * γ b₀ * γ₀⁻¹ * γ₀ = γ₀ * γ b₀ by group, act_mul]
    mono := fun a b' hab => Nat.add_lt_add_right (hψ₁ (hψ₂ hab)) N
    im := fun n => hv1 _
    re := fun n => hv2 _
    nrm := fun n => hv4 _
    pt := fun n => by
      obtain ⟨γ', hγ', e⟩ := hcos n
      have hW : IsNeg (actF γ₀.val (Z b₀ (v (ψ₁ (ψ₂ n))))) := (hN F).2.1 _ _ huni (hneg₀ _ (hv1 _))
      have e1 : y.u'.π y.j' (actF γ₀.val (Z b₀ (v (ψ₁ (ψ₂ n))))) = y.u'.π y.j' (Z' (ψ₁ (ψ₂ n))) :=
        (y.u'.eq_iff _ _ _ _ hW (hZ' _)).2 ⟨rfl, γ', hγ', hc (ψ₂ n), hhc (ψ₂ n), by
          rw [hec (ψ₂ n), e, act_mul]⟩
      exact ⟨e1 ▸ hU _, fun b' => by rw [Cfx.ev_congr e1 _ (hU _) b']; exact hUv _ b'⟩ }
end Cdx

open Cdx in
theorem analyticBoundaryDecay_of_cuspFormArcDecay : StandardSequenceProperties → CuspFormArcDecay → BranchLiftsWithMonodromy → UniformisationContinuousOpen → CharactersAndPoints → SectionsOfCocyclePowers → BaseVarietyProperties₂ → AnalyticBoundaryDecay := by
  intro hN hA hB hT hP hS hI F _ _ _ x ν
  obtain ⟨c₀, hc₀, H⟩ := hA F x.sieg
  have hp : (0 : ℝ) < (ν.D.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (2 * Real.pi * ν.K * (ν.D.factorial : ℝ) / c₀)
  refine ⟨T₀, ?_⟩
  intro l c y hTy L m β e τ z hBi hmf hcusp hbd hinv hz
  intro x' xs χ cc s h1 h2 h3 h4 h5 hG hχ
  have hNp : 2 * Real.pi * ν.K * (ν.D.factorial : ℝ) < c₀ * (y.T : ℝ) ^ 2 := by
    have t1 : (T₀ : ℝ) ≤ y.T := by exact_mod_cast hTy
    have t2 : (1 : ℝ) ≤ y.T := by exact_mod_cast y.ParameterPos
    have t3 : 2 * Real.pi * ν.K * (ν.D.factorial : ℝ) < (y.T : ℝ) * c₀ :=
      (div_lt_iff₀ hc₀).1 (hT₀.trans_le t1)
    have t4 : (y.T : ℝ) ≤ (y.T : ℝ) ^ 2 := by nlinarith
    have t5 := mul_le_mul_of_nonneg_left t4 hc₀.le
    linarith
  obtain ⟨ε, hε, Bt, hBt, j, Z, γ, hbr, hpt⟩ := branch_ex hB hI x ν cc
  obtain ⟨Zf, γ', v, ψ, A, hlow⟩ := arc_ex hN hS hP hI y ν cc hε j Z γ hbr hpt x' xs χ s h1 h2 h3 h4 h5 hBi hχ
  obtain ⟨R, ε₂, hR, hε₂, hNL, heis, hsup, hne⟩ := arc_data y hN hT hS hI A χ h5 hG hBi
    (half_pos (norm_pos_iff.2 hχ)) hlow
  have him := im_tendsto hε (h4.comp A.mono.tendsto_atTop) A.nrm
  obtain ⟨C, hC⟩ := H (x.u.Γ (y.ι y.j')) (y.u'.Γ y.j') (x.u.Λ _) x.u.n (y.u'.Λ _) y.u'.n (x.u.ari _) (y.u'.ari _)
    (y.sub _) y.g y.one y.T (ν.D.factorial : ℝ) (2 * Real.pi * ν.K) y.uni y.ParameterPos hp hNp (2 * x.k) e m x.M
    (fun i => x.φ i (y.ι y.j')) τ L (x.fam.fam _) hmf hcusp hbd hinv hBi.1 hBi.2.1 hBi.2.2.1 Zf γ' v ε₂ 1 A.hol A.neg
    A.mem A.mon (fun i => ⟨A.im i, A.re i⟩) him hNL hε₂ heis
  obtain ⟨C', hC'⟩ := arc_fin y hε A hz hsup hne hC
  exact ⟨C', ψ, A.mono, hC'⟩
end UniformisedCompactification
end
end
section
namespace UniformisedCompactification
theorem standardSequenceProperties_holds : StandardSequenceProperties := standardSequenceProperties_of_forall fun F _ _ _ => standardSequencePropertiesOver_of_witt F (htInfA F) witt_isotropic_subspace_eq_cusp
end UniformisedCompactification
end
section
namespace UniformisedCompactification
theorem coreC_of' (hqa : ZariskiMainTheoremChart) (h3 : RingTheoreticFiniteness) (eis : EisensteinSeriesBoundaryValues) (nz : ExistsAdaptedSeries) (arc : CuspFormArcDecay) (aeis : EisensteinSeriesAreSections) (aform : SectionsAreForms)
    (afam : ExistsSectionFamily) (atop : UniformisationContinuousOpen) (abr : BranchLiftsWithMonodromy) (aint : IntegralOfBoundedOnLines) : CoreC :=
  have good := tGood standardSequenceProperties_holds atop aint tPt tSec hqa (koecherPrinciple_of_proper_finite_maps tCpt)
  have inst := tInst standardSequenceProperties_holds
  have fin := tFinY standardSequenceProperties_holds tSec good inst tPt
  have fn := tFun standardSequenceProperties_holds aeis tPt tSec inst
  coreC_of standardSequenceProperties_holds afam aint tVal h3 tPt good (boundaryCharactersAreLimits_of_properties standardSequenceProperties_holds atop tPt tSec) adaptedCorrespondenceDataExists_holds inst fin fn
    (boundaryPointEstimates_of_properties eis nz standardSequenceProperties_holds atop tPt tSec inst fin fn) (boundaryEquationsFromCuspForms_of_properties standardSequenceProperties_holds aform atop tPt tSec inst)
    (analyticBoundaryDecay_of_cuspFormArcDecay standardSequenceProperties_holds arc abr atop tPt tSec inst)
end UniformisedCompactification
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UniformisedCompactification
namespace SemidefiniteMonodromy
open MajorantStandardSequence MajorantFiniteness
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem emb_form (w : InfinitePlace F) (v v' : RankFourIndex → F) :
    w.embedding ((fun i => cmConj F (v i)) ⬝ᵥ (Sfm F *ᵥ v')) = hC (embedVector₂ w v) (embedVector₂ w v') := by
  rw [RingHom.map_dotProduct]
  unfold hC
  congr 1
  · funext i; exact conj_place w (v i)
  · have := embedVector_mulVec w (Sfm F) v'
    rw [MajorantStandardSequence.splitForm_map_place_embedding₂] at this
    exact this

theorem exists_place : Nonempty (InfinitePlace F) := inferInstance

theorem normal_form {E : Matrix RankFourIndex RankFourIndex F} (h : IsUnitaryMonodromy₂ E) (wit : WittIsotropicSubspaceIsCusp₂ F) :
    ∃ (g : GL RankFourIndex F) (one : Bool) (B : Matrix (Fin 2) (Fin 2) F), IsUni g ∧
      g⁻¹.val * E * g.val = fromBlocks 0 B 0 0 ∧ UpperRightBlockData B one := by
  obtain ⟨wt⟩ := exists_place (F := F)
  set W := LinearMap.range E.mulVecLin with hWd
  have hiso : ∀ v ∈ W, ∀ v' ∈ W, (fun i => cmConj F (v i)) ⬝ᵥ (Sfm F *ᵥ v') = 0 := by
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩
    apply wt.embedding.injective
    rw [emb_form, map_zero]
    simp only [mulVecLin_apply]
    rw [embedVector_mulVec, embedVector_mulVec, hC_E (h.skew wt), mulVec_mulVec, h.sq wt]
    simp [hC]
  have hker : W ≤ LinearMap.ker E.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    simp [mulVec_mulVec, h.mon.2.1]
  have hdim : Module.finrank F W + Module.finrank F (LinearMap.ker E.mulVecLin) = 4 := by
    rw [hWd, LinearMap.finrank_range_add_finrank_ker]; simp
  have hle := Submodule.finrank_mono hker
  have hne : Module.finrank F W ≠ 0 := by
    intro h0
    apply h.mon.1
    have hb : W = ⊥ := Submodule.finrank_eq_zero.mp h0
    have : ∀ v, E *ᵥ v = 0 := fun v => by
      have : E *ᵥ v ∈ W := ⟨v, rfl⟩
      rw [hb] at this
      simpa using this
    ext i j
    have := congrFun (this (Pi.single j 1)) i
    simpa using this
  obtain ⟨one, hone⟩ : ∃ one : Bool, Module.finrank F W = if one then 1 else 2 := by
    have : Module.finrank F W = 1 ∨ Module.finrank F W = 2 := by omega
    rcases this with h1 | h1
    · exact ⟨true, by simpa using h1⟩
    · exact ⟨false, by simpa using h1⟩
  obtain ⟨g, hg, hgW⟩ := wit one W hone hiso
  have hgi : ∀ v : RankFourIndex → F, g.val *ᵥ (g⁻¹.val *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, val_mul_inv, one_mulVec]
  have hig : ∀ v : RankFourIndex → F, g⁻¹.val *ᵥ (g.val *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, val_inv_mul, one_mulVec]
  have hW : ∀ v, (g⁻¹.val * E * g.val) *ᵥ v ∈ standardIsotropicSubspace₂ F one := by
    intro v
    have : E *ᵥ (g.val *ᵥ v) ∈ cuspSubspace₂ g one := by rw [hgW]; exact ⟨_, rfl⟩
    rw [← hgi (E *ᵥ (g.val *ᵥ v)), mem_cusp] at this
    simpa [mulVec_mulVec, Matrix.mul_assoc] using this
  have hS : ∀ v ∈ standardIsotropicSubspace₂ F one, ∃ x, (g⁻¹.val * E * g.val) *ᵥ x = v := by
    intro v hv
    have : g.val *ᵥ v ∈ W := by rw [← hgW, mem_cusp]; exact hv
    obtain ⟨x, hx⟩ := this
    refine ⟨g⁻¹.val *ᵥ x, ?_⟩
    simp only [mulVecLin_apply] at hx
    rw [← mulVec_mulVec, ← mulVec_mulVec, hgi, hx, hig]
  obtain ⟨B, hB, hD⟩ := blk_of (h.conj hg) one hW hS wt
  exact ⟨g, one, B, hg, hB, hD⟩

theorem frame_std {g : GL RankFourIndex F} (hg : IsUni g) {Z : Frame₃ F} (hZ : IsNeg Z) :
    ∃ (ζ : PlacewiseMatrixTwo F) (h : PlacewiseMatrixTwo F), InDom ζ ∧ detProd h ≠ 0 ∧ Z = changeFrame₃ (actF g.val (standardFrame₂ ζ)) h := by
  have hZ' : IsNeg (actF g⁻¹.val Z) := act_neg (uni_inverse hg) hZ
  refine ⟨fun w => (actF g⁻¹.val Z w).toRows₁ * (actF g⁻¹.val Z w).toRows₂⁻¹, fun w => (actF g⁻¹.val Z w).toRows₂,
    fun w => (frame_split _ (hZ' w)).2, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun w _ => neg_low_det _ (hZ' w)
  · funext w
    have e := (frame_split _ (hZ' w)).1
    have h2 : g.val.map w.embedding * g⁻¹.val.map w.embedding = 1 := by
      rw [← Matrix.map_mul, val_mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    have e' : Z w = g.val.map w.embedding * actF g⁻¹.val Z w := by
      simp only [actF]; rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    calc Z w = g.val.map w.embedding * actF g⁻¹.val Z w := e'
      _ = g.val.map w.embedding * (((actF g⁻¹.val Z w).toRows₁ * (actF g⁻¹.val Z w).toRows₂⁻¹).fromRows 1 *
          (actF g⁻¹.val Z w).toRows₂) := congrArg _ e
      _ = _ := by simp only [changeFrame₃, actF, standardFrame₂, Matrix.mul_assoc]

theorem blk_row (ζ B : Matrix (Fin 2) (Fin 2) ℂ) (u : ℂ) :
    (1 + u • (fromBlocks 0 B 0 0 : Matrix RankFourIndex RankFourIndex ℂ)) * fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      fromRows (ζ + u • B) 1 := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  ext i j
  rcases i with i | i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply]

theorem arc_std {E : Matrix RankFourIndex RankFourIndex F} {g : GL RankFourIndex F} {B : Matrix (Fin 2) (Fin 2) F}
    (hB : g⁻¹.val * E * g.val = fromBlocks 0 B 0 0) (ζ h : PlacewiseMatrixTwo F) (u : ℂ) :
    complexFrameAction₂ (unipotentAtPlaces E u) (changeFrame₃ (actF g.val (standardFrame₂ ζ)) h) = changeFrame₃ (actF g.val (standardFrame₂ (translateByMatrix ζ B u))) h := by
  funext w
  have h1 : g.val * g⁻¹.val = 1 := val_mul_inv g
  have hE : E = g.val * fromBlocks 0 B 0 0 * g⁻¹.val := by
    rw [← hB]
    calc E = (g.val * g⁻¹.val) * E * (g.val * g⁻¹.val) := by rw [h1]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have h2 : g⁻¹.val.map w.embedding * g.val.map w.embedding = 1 := by
    rw [← Matrix.map_mul, val_inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hm : (fromBlocks 0 B 0 0 : Matrix RankFourIndex RankFourIndex F).map w.embedding = fromBlocks 0 (B.map w.embedding) 0 0 := by
    rw [fromBlocks_map]; simp
  have hc : (1 + u • E.map w.embedding) * g.val.map w.embedding =
      g.val.map w.embedding * (1 + u • (fromBlocks 0 (B.map w.embedding) 0 0 : Matrix RankFourIndex RankFourIndex ℂ)) := by
    rw [hE, Matrix.map_mul, Matrix.map_mul, hm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h2, Matrix.mul_one]
  simp only [complexFrameAction₂, unipotentAtPlaces, changeFrame₃, actF, standardFrame₂, translateByMatrix]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc (g.val.map w.embedding), blk_row]

end SemidefiniteMonodromy
end UniformisedCompactification
end
end
