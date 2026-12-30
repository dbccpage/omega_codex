import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.ReductionAtLargePrimes
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.LabelledFrobenius

open NumberField IsDedekindDomain
open GaussianVarieties GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Motives.Fields Filter Topology MeasureTheory Setting Ground

noncomputable section
namespace GeneralLinearForms.Link.BettiHodgeNumbers.Labels
open VarietiesAutomorphy
variable {K : Type} [Field K] [NumberField K]

theorem exists_conj (i τ : K →+* Qbar) : ∃ σ : Qbar ≃+* Qbar, σ.toRingHom.comp i = τ := by
  let _ := i.toAlgebra
  have : Normal ℚ Qbar := inferInstance
  let f := τ.toRatAlgHom.liftNormal Qbar
  exact ⟨(AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)).toRingEquiv, RingHom.ext fun x => τ.toRatAlgHom.liftNormal_commutes Qbar x⟩

variable [Ground] (s : Scene)

theorem ψ_mul (u v) : s.ψ (u * v) = s.ψ v * s.ψ u := by
  simp only [s.ψ_eq]; exact Prod.ext (by simp [s.Y.pos_mul, mul_comm]) (by simp)
theorem ψ_pow (u) (n : ℕ) : s.ψ (u ^ n) = s.ψ u ^ n := by
  simp only [s.ψ_eq]; exact Prod.ext (by simp [s.Y.pos_pow, ← ofAdd_nsmul]) (by simp)
theorem ψ_one : s.ψ 1 = 1 := by simpa using ψ_pow s 1 0
theorem ψ_cont : Continuous s.ψ := by
  rw [funext s.ψ_eq]; exact (continuous_ofAdd.comp s.Y.continuous_pos).prodMk s.e.continuous.inv

theorem isOpen (i : K →+* Qbar) {T : Subgroup s.Y} (h : ∀ u, u ∈ T ↔ mv (s.ψ u) i = i) : IsOpen (T : Set s.Y) := by
  convert (isOpen_iInter_of_finite fun k => (isLocallyConstant_gal (i (integralBasis K k))).isOpen_fiber (i (integralBasis K k))).preimage (ψ_cont s)
  refine Set.ext fun u => (h u).trans (Iff.trans ⟨fun h k => RingHom.congr_fun h _, fun h => RingHom.ext ?_⟩ Set.mem_iInter.symm)
  exact LinearMap.congr_fun (f := (mv (s.ψ u) i).toRatAlgHom.toLinearMap) (g := i.toRatAlgHom.toLinearMap) ((integralBasis K).ext h)

theorem exists_stabiliser (i : K →+* Qbar) : ∃ T : Subgroup s.Y, (∀ u, u ∈ T ↔ mv (s.ψ u) i = i) ∧ T.index = Module.finrank ℚ K := by
  let _ : MulAction s.Y (K →+* Qbar) := {
    smul u τ := mv (s.ψ u⁻¹) τ
    one_smul τ := by
      change mv (s.ψ 1⁻¹) τ = τ
      rw [inv_one, ψ_one, mv, map_one]; rfl
    mul_smul u v τ := by
      change mv (s.ψ (u * v)⁻¹) τ = mv (s.ψ u⁻¹) (mv (s.ψ v⁻¹) τ)
      rw [mul_inv_rev, ψ_mul, mv, map_mul]; rfl }
  have : MulAction.IsPretransitive s.Y (K →+* Qbar) := ⟨fun a b => by
    obtain ⟨σ, rfl⟩ := exists_conj a b
    obtain ⟨u, rfl⟩ := s.onto σ
    refine ⟨u⁻¹, ?_⟩
    change mv (s.ψ u⁻¹⁻¹) a = _
    rw [inv_inv]⟩
  refine ⟨MulAction.stabilizer s.Y i, fun u => ?_, ?_⟩
  · rw [← inv_mem_iff]
    change mv (s.ψ u⁻¹⁻¹) i = i ↔ _
    rw [inv_inv]
  · rw [MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card, Embeddings.card]

theorem likely_fixes (i : K →+* Qbar) : ∀ᶠ x in likely Θ.primes, ∀ w, Over i x w → ∀ θ ∈ s.N.act.periods x.2, s.Y.pos θ = Real.log x.1 →
    mv (s.ψ (θ ^ LanglandsGroupTheory.primeDegree w)) i = i := by
  filter_upwards [likely_of (frobeniusPlaceSelection_holds K i ∅)] with x h w o θ m l
  obtain ⟨_, _, -, _, -, k⟩ := h (s.ψ θ) (by
    rw [s.ψ_eq]; exact (congrArg Real.exp l).trans (Real.exp_log (by exact_mod_cast x.1.2.pos))) (s.fixes _ θ m)
  rw [ψ_pow]
  exact (k w o _).2.2 dvd_rfl

omit s in
theorem ae_under {k : Type} [Field k] [NumberField k] (i : K →+* Qbar) (f : k →+* K) (𝔭 : Ideles.Place K) :
    ∀ᵐ v, 0 < order (RayClassTheory.primeDiv matrices i 𝔭) v → 0 < order (RayClassTheory.primeDiv matrices (i.comp f) (NumberFieldEmbedding.under f 𝔭)) v := by
  classical
  have e := matrices.sum_part i f (some (NumberFieldEmbedding.under f 𝔭))
  rw [← Finset.add_sum_erase _ _ ((Maass.Adic.mem_placesAbove₂ f (v := some 𝔭) (u := some (NumberFieldEmbedding.under f 𝔭))).2 rfl)] at e
  filter_upwards [order_add (matrices.part_nonneg i (some 𝔭)) (Finset.sum_nonneg (s := (Maass.Adic.placesAbove₂ f (some (NumberFieldEmbedding.under f 𝔭))).erase (some 𝔭)) fun v _ => matrices.part_nonneg i v),
    order_smul ((Maass.Legs.factors matrices (D := matrices.splitting.toPrimeDivisors) (fun _ => rfl) (i.comp f)).nonneg (NumberFieldEmbedding.under f 𝔭)) (Nat.cast_nonneg (NumberFieldEmbedding.weight (some (NumberFieldEmbedding.under f 𝔭)))),
    order_smul ((Maass.Legs.factors matrices (D := matrices.splitting.toPrimeDivisors) (fun _ => rfl) i).nonneg 𝔭) (Nat.cast_nonneg (NumberFieldEmbedding.weight (some 𝔭)))] with v a b c pos
  rw [e] at a
  replace pos : 0 < order (matrices.part i (some 𝔭)) v := (mul_pos (Nat.cast_pos.2 (Motives.Fields.NumberFieldEmbedding.weight_pos _)) pos).trans_eq c.symm
  exact pos_of_mul_pos_left ((add_pos_of_pos_of_nonneg pos (order_nonneg ..)).trans_eq (a.symm.trans (b.trans (mul_comm ..)))) (Nat.cast_nonneg _)

omit s in
theorem likely_under {k : Type} [Field k] [NumberField k] [Algebra k K] (i : K →+* Qbar) :
    ∀ᶠ x in likely Θ.primes, ∀ w, Over i x w → Over (i.comp (algebraMap k K)) x (w.under (𝓞 k)) := by
  have h : ∀ᶠ x in likely Θ.primes, ∀ 𝔭, 0 < order (RayClassTheory.primeDiv matrices i 𝔭) x.2 →
      0 < order (RayClassTheory.primeDiv matrices (i.comp (algebraMap k K)) (NumberFieldEmbedding.under (algebraMap k K) 𝔭)) x.2 :=
    likely_of_ae (.of_forall fun p => (withDensity_absolutelyContinuous ..).ae_le (ae_all_iff.2 fun 𝔭 => ae_under i _ 𝔭))
  filter_upwards [h, (Maass.Legs.factors matrices (D := Θ.primes) (fun p => by rw [primes_eq]) (i.comp (algebraMap k K))).likely_selects] with x h ⟨v, hv⟩ w o
  have e : NumberFieldEmbedding.under (algebraMap k K) w = w.under (𝓞 k) := HeightOneSpectrum.ext (Ideal.ext fun _ => Iff.rfl)
  have := h w o.2
  rw [e] at this
  obtain rfl : w.under (𝓞 k) = v := by_contra fun n => this.ne' (hv.other _ n)
  exact hv

omit s [Ground] in
theorem primeDegree_under {k : Type} [Field k] [NumberField k] [Algebra k K] (w : Ideles.Place K) :
    LanglandsGroupTheory.primeDegree w = LanglandsGroupTheory.primeDegree (w.under (𝓞 k)) * w.asIdeal.inertiaDeg (𝓞 k) := by
  have := w.isPrime
  rw [LanglandsGroupTheory.primeDegree, Ideles.pnorm, ← Ideal.absNorm_pow_inertiaDeg (w.asIdeal.under (𝓞 k)) w.asIdeal, ArithmeticFunction.cardFactors_pow, mul_comm]
  rfl

omit s [Ground] in
theorem roots_pow {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ) : (U ^ n).val.charpoly.roots = U.val.charpoly.roots.map (· ^ n) :=
  Local.Mod.ps_inj fun j => by
    rw [LanglandsGroupStatements.FunctorialLifts₂.ps, LanglandsGroupStatements.uni_pow, ← pow_mul, ← LanglandsGroupStatements.uni_pow, LanglandsGroupStatements.FunctorialLifts₂.ps, Multiset.map_map]
    simp [pow_mul]

end GeneralLinearForms.Link.BettiHodgeNumbers.Labels
