import Gln.AutomorphicForms.GeneralLinear.Group01.Part01
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.AsaiHeckeTransport

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticConjugateForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [Algebra k' k]

theorem alg_alg (h2 : ∀ x : k', algebraMap k k' (algebraMap k' k x) = x) (x : 𝓞 k') :
    algebraMap (𝓞 k) (𝓞 k') (algebraMap (𝓞 k') (𝓞 k) x) = x := by
  apply RingOfIntegers.ext
  exact h2 _

theorem under_under (h2 : ∀ x : k', algebraMap k k' (algebraMap k' k x) = x) (w : Pl k') :
    (w.under (𝓞 k)).under (𝓞 k') = w := by
  apply HeightOneSpectrum.ext
  ext x
  show algebraMap (𝓞 k) (𝓞 k') (algebraMap (𝓞 k') (𝓞 k) x) ∈ w.asIdeal ↔ _
  rw [alg_alg h2]

omit [Algebra k' k] in
theorem inclusion_mixedEmbedding (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (X : Ext k k') (ξ : k) :
    X.ιE (mixedEmbedding k ξ) = mixedEmbedding k' (algebraMap k k' ξ) := by
  rw [← (hb.alg ξ).1, ← X.inf, X.alg, (hb'.alg _).1]

theorem iotaE_iotaE_eq_self_of_inverse (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (X : Ext k k') (Y : Ext k' k)
    (h1 : ∀ x : k, algebraMap k' k (algebraMap k k' x) = x) (x : EE k) : Y.ιE (X.ιE x) = x := by
  have : (Y.ιE.comp X.ιE).toLinearMap = LinearMap.id := by
    apply (mixedEmbedding.latticeBasis k).ext
    intro i
    simp only [mixedEmbedding.latticeBasis_apply]
    show Y.ιE (X.ιE _) = _
    rw [inclusion_mixedEmbedding hb hb', inclusion_mixedEmbedding hb' hb, h1]
    rfl
  exact LinearMap.congr_fun this x

omit [Algebra k' k] in
theorem loc_alg (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (X : Ext k k') (w : Pl k') (v : Pl k) (h : w.under (𝓞 k) = v) (ξ : k) :
    X.loc w v h (algebraMap k _ ξ) = algebraMap k' _ (algebraMap k k' ξ) := by
  rw [← (hb.alg ξ).2.1 v, ← X.fin, X.alg, (hb'.alg _).2.1]

omit [Field k'] [NumberField k'] [Algebra k k'] [Algebra k' k] in
theorem end_id (hb : AdeleComponentProperties k) (v : Pl k) (L : v.adicCompletion k →+* v.adicCompletion k) (N : ℕ)
    (hN : ∀ x, Valued.v (L x) = Valued.v x ^ N) (hL : ∀ ξ : k, L (algebraMap k _ ξ) = algebraMap k _ ξ) :
    N = 1 ∧ ∀ x, L x = x := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have hπ' : Valued.v (algebraMap k (v.adicCompletion k) π) = WithZero.exp (-1 : ℤ) := by
    rw [← hπ]; exact v.valuedAdicCompletion_eq_valuation' π
  have h1 : N = 1 := by
    have := hN (algebraMap k _ π)
    rw [hL, hπ', ← WithZero.exp_nsmul] at this
    have := WithZero.exp_injective this
    simp at this
    omega
  subst h1
  refine ⟨rfl, ?_⟩
  have hn : ∀ x, ‖L x‖ = ‖x‖ := fun x => le_antisymm (((hb.nrm v (L x)).2.2 x).1.2 (by rw [hN, pow_one]))
    (((hb.nrm v x).2.2 (L x)).1.2 (by rw [hN, pow_one]))
  have hc : Continuous L := (AddMonoidHomClass.isometry_of_norm L hn).continuous
  have hd : DenseRange (algebraMap k (v.adicCompletion k)) := HeightOneSpectrum.denseRange_algebraMap k v
  intro x
  exact congrFun (hd.equalizer hc continuous_id (funext hL)) x

theorem loc_inv (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (X : Ext k k') (Y : Ext k' k)
    (h1 : ∀ x : k, algebraMap k' k (algebraMap k k' x) = x) (w : Pl k') (v : Pl k) (h : w.under (𝓞 k) = v)
    (h' : v.under (𝓞 k') = w) :
    (∀ x, Valued.v (X.loc w v h x) = Valued.v x) ∧ ∀ x, Y.loc v w h' (X.loc w v h x) = x := by
  have := end_id hb v ((Y.loc v w h').comp (X.loc w v h))
    (w.asIdeal.ramificationIdx (𝓞 k) * v.asIdeal.ramificationIdx (𝓞 k')) (fun x => by
      show Valued.v (Y.loc v w h' (X.loc w v h x)) = _
      rw [Y.val, X.val, pow_mul]) (fun ξ => by
      show Y.loc v w h' (X.loc w v h _) = _
      rw [loc_alg hb hb', loc_alg hb' hb, h1])
  refine ⟨fun x => ?_, this.2⟩
  rw [X.val, Nat.dvd_one.1 ⟨_, this.1.symm⟩, pow_one]

theorem i_inv (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (X : Ext k k') (Y : Ext k' k)
    (h1 : ∀ x : k, algebraMap k' k (algebraMap k k' x) = x) (x : Ad k) : Y.ι (X.ι x) = x := by
  apply hb.ext
  · rw [Y.inf, X.inf, iotaE_iotaE_eq_self_of_inverse hb hb' X Y h1]
  · intro v
    have h' : (v.under (𝓞 k')).under (𝓞 k) = v := under_under h1 v
    rw [Y.fin v _ rfl, X.fin _ v h', (loc_inv hb hb' X Y h1 _ v h' rfl).2]

theorem q_eq (h1 : ∀ x : k, algebraMap k' k (algebraMap k k' x) = x)
    (h2 : ∀ x : k', algebraMap k k' (algebraMap k' k x) = x) (w : Pl k') : q (w.under (𝓞 k)) = q w := by
  let e : 𝓞 k' ≃+* 𝓞 k := RingEquiv.ofRingHom (algebraMap (𝓞 k') (𝓞 k)) (algebraMap (𝓞 k) (𝓞 k'))
    (RingHom.ext (alg_alg h1)) (RingHom.ext (alg_alg h2))
  have hJ : (w.under (𝓞 k)).asIdeal = w.asIdeal.map (e : 𝓞 k' →+* 𝓞 k) := by
    rw [Ideal.map_comap_of_equiv]; rfl
  unfold q
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact congrArg _ (Nat.card_congr (Ideal.quotientEquiv _ _ e hJ).toEquiv).symm
end

end GeneralLinearForms.Proofs₂.QuadraticConjugateForms
