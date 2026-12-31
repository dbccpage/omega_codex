import Gln.AutomorphicForms.GeneralLinear.EveryPlace.UnramifiedToEveryPlace
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.SatakeParameterComparison
import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.Conclusions
import Gln.AutomorphicForms.GeneralLinear.TemperedCorollaries.RiemannHypothesisForPairs
import Gln.AutomorphicForms.GeneralLinear.TemperedCorollaries.ClassicalMaassForms
import Gln.AutomorphicForms.GeneralLinear.TemperedCorollaries.TotallyRealFields
import Gln.AutomorphicForms.GeneralLinear.SelbergClass.TracePolynomials
import Gln.AutomorphicForms.GeneralLinear.TemperedSphericalParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.GammaPoleCount.Statement
import Gln.AutomorphicForms.GeneralLinear.TraceMeans.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Main.Ends
open GeneralLinearForms.SatakeSystemBackground

theorem main : AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.St_box → AdelicAnalysis.St_sa → AdelicAnalysis.St_avg → AdelicAnalysis.St_cusp → NumberFieldPlaces.St_q1 → SatakeUniqueness.SatakeParametersUnique₂ → WhittakerExponentBound.CMFieldGaloisOverTotallyReal → SolubleTowerLemmas.St_q2 → ProductsFromTransfers.St_hLI → WeakTransferTowers.WeakInductionsCompose → SphericalVectors.St_hI1 → ClassicalHecke.MaassFormHasAdelicCuspForm → TraceMeans.RefinedMultiplicityOneStatement → TemperedEverywhere.ExponentBoundOfHeckeEigenvalueBound → TemperedEverywhere.St_ev → ExactTransfers.St_rep → BoundedCoefficients.St_Bd → TemperedCorollaries.TotallyRealTemperednessStatement → TemperedCorollaries.St_Cor → TemperedCorollaries.ClassicalMaassFormsStatement → LiftsWithoutProducts.WeakLiftInductionConsequencesHold → SelbergMembership.St_all → SelbergMembership.St_Sel → SelbergMembership.St_pol → TemperedSphericalParameters.SphericalParametersImaginary → GammaPoleCount.ExponentsAdditiveHalfIntegral → GammaPoleCount.St_R3 → GammaPoleCount.St_W2 → Bridge := by
  intro adl bx sa av cu q1 sU cKG q2 hLI gdI i1 cl1 rm t1u ev rep bd evT cor clu wk all sel pol sphT ft r3 w2 H
  have U : ∀ (k : Type) [Field k] [NumberField k], Unramified k := fun k _ _ => SatakeParameterComparison.unramified adl bx sa av cu H
  have ae : ∀ {k : Type} [Field k] [NumberField k] (f : Form k), Eigen f → f.IsTemperedAtAlmostAllPlaces := fun f h => h.mono fun v ⟨a, ha⟩ => ⟨a, ha, U _ f v a ha⟩
  have fl : ∀ (k : Type) [Field k] [NumberField k] n, TemperedAlmostEverywhereInRank k n := fun k _ _ n f _ => ae f
  have fin : ∀ (k : Type) [Field k] [NumberField k], FinitePlaceBoundOfAlmostEverywhere k → FinitePlaces k := fun k _ _ h f v => by
    obtain ⟨h1, -, h3⟩ := h f 0 (Or.inr fun g _ hg => (ae g hg).mono fun u ⟨a, ha, h⟩ => ⟨a, ha, fun z hz => by rw [h z hz, Real.rpow_zero]⟩) v
    obtain ⟨ψ, a, b, c⟩ := h1 (by norm_num)
    rw [show (2 : ℝ) / (1 - 2 * 0) = 2 by norm_num] at c
    exact ⟨⟨ψ, a, b, c⟩, fun i c p r s => by simpa using h3 i c p r s⟩
  have evw : ∀ (k : Type) [Field k] [NumberField k], (∀ f : Form k, f.Tempered) → C2 k → Everywhere k := fun k _ _ t c2 => by
    refine ⟨t, fun τ f l hl hs => sphT k τ f l hl hs (Or.inr fun g _ => t g), fun f f' => ?_, cor.1 k t c2,
      fun S r f a h => pol k S ((cor.1 k t c2).1 S) r f a fun i => ⟨h i, fun v hv => U k _ v _ (h i v hv)⟩⟩
    obtain ⟨g, e, hE, h2, h3⟩ := rep k f
    obtain ⟨S, s1, s2, s3⟩ := c2 g f'
    exact ⟨S, e ▸ s1, (s3 (Or.inl (ae g hE))).1, fun v a a' h => s2 v a a' (h2 v a h), fun τ l l' h => (s3 (Or.inl (ae g hE))).2 τ l l' ((h3 τ).2 l h)⟩
  have wp : ∀ (k : Type) [Field k] [NumberField k], C2 k → WPr k := fun k _ _ c2 c d hc hd => by
    obtain ⟨S, -, h, -⟩ := c2 c d
    exact ⟨S, (hc.and hd).mono fun v ⟨⟨a, ha⟩, b, hb⟩ => ⟨a, b, ha, hb, h v a b ha hb⟩⟩
  have sc : ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], ProductLFunctionInSelbergClass k K → SelbergClass k K := fun k K _ _ _ _ _ h r f => by
    choose g e hE h2 _ using fun i => rep K (f i)
    obtain ⟨T, c, F, β, a1, a2, a3, a4, a5⟩ := h r g fun i => ae _ (hE i)
    simp only [e] at a2
    exact ⟨T, c, F, β, a1, a2, a3, a4, fun v a h => a5 v a fun w hw => ⟨(h w hw).1, fun i => h2 i w _ ((h w hw).2 i)⟩⟩
  have lap : HalfIntegralExponents → Laplace := fun hT n N φ => ⟨fun l h => clu.1 hT n N l φ h (fl ℚ n), fun c h => (clu.2.1 hT n N c φ h).imp fun x hx => ⟨hx.1, hx.2 (fl ℚ n)⟩⟩
  refine ⟨⟨fun n N χ l φ h => ?_, fun k _ _ => ⟨U k, fl k, fun S f g a b ha hb => rm k S f g a b ha hb fun v hv z hz =>
    (Multiset.mem_add.1 hz).elim (U k f v _ (ha v hv) z) (U k g v _ (hb v hv) z)⟩⟩,
    fun h0 k _ _ h => fin k (h.elim (fun _ => (evT h0 k).1) fun h => bd.2.1 h0 h.1 k h.2), fun h0 hA hL => ⟨lap (ft.2 h0 hA hL), fun k _ _ hk => ?_⟩, fun h0 hW => ?_, fun hC => ?_⟩
  · obtain ⟨f, S, a, e, -, ha, -, h2, h3⟩ := cl1 n N χ l φ h
    refine ⟨fun m c hc => by simpa using h2 m c 0 hc fun v hv z hz => by rw [ht, U ℚ f v _ (ha v hv) z hz, Real.log_one, zero_div], fun p c hp hc => ?_⟩
    obtain ⟨v, hv, -, hs⟩ := h3 p c hp hc
    refine ⟨_, by rw [Multiset.card_map, (ha v hv).1, e], hs, fun z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, Complex.norm_conj, U ℚ f v _ (ha v hv) y hy, mul_one]
    exact χ.unit_norm_eq_one (ZMod.unitOfCoprime p (pow_one p ▸ (hc 1).2.1))
  · obtain ⟨pl, -, c16⟩ := r3 h0 hA hL k hk
    have c2 := pl.2.2.2.2.2 (fl k)
    have s := (sel h0 (ft.2 h0 hA hL)).1
    let C : ∀ (k : Type) [Field k] [NumberField k], Prop := fun k _ _ => Reach k ∧ ∃ (k₀ : Type) (_ : Field k₀) (_ : NumberField k₀) (_ : Algebra k₀ k), IsTotallyReal k₀ ∧ WeakTransferTowers.HasWeakInductions k₀ k
    have up : ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [IsGalois k L], Group.IsSolvable Gal(L/k) → C k → C L := by
      rintro k L _ _ _ _ _ _ hs ⟨hk, k₀, _, _, _, hr, hi⟩
      obtain ⟨r, -, hi'⟩ := hLI hA hL k L hk hs
      let _ : Algebra k₀ L := ((algebraMap k L).comp (algebraMap k₀ k)).toAlgebra
      have : IsScalarTower k₀ k L := .of_algebraMap_eq' rfl
      exact ⟨r, k₀, _, _, _, hr, gdI k₀ k L hi hi'⟩
    have tr : ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k], C k := fun k _ _ h => ⟨fun _ h1 _ => h1 k (Or.inl h), k, _, _, _, h, i1 k k (Module.finrank_self k)⟩
    obtain ⟨-, k₀, _, _, _, hr, hi⟩ : C k := hk C (fun k _ _ hk => hk.elim (fun _ => tr k) fun _ => by
      obtain ⟨k0, _, _, _, _, hG, h2⟩ := cKG k
      exact up k0 k (q2 k0 k h2).2 (tr k0)) up
    exact ⟨evw k (fun f => pl.1.2 f (fl k _)) c2, fun _ => sc k k (s k).1, ⟨k₀, _, _, _, hr, sc k₀ k ((s k₀).2 k (wp k c2) (Proofs₂.ExactTransfers_ends.wi sU hi))⟩, c16⟩
  · have hE : FieldsBelow.TransfersInClass fun _ _ _ => True := fun k K _ _ _ _ _ _ _ => (wk k K (hW k K).1 (hW k K).2).2
    have hT : HalfIntegralExponents := ft.2 h0 (fun k K _ _ _ _ _ _ N S S' _ _ a b c d e => (hE k K trivial trivial N S S' ⟨a, b, d⟩ ⟨a, c, e⟩).2)
      fun k K _ _ _ _ _ _ N S S' _ _ a b c d e => (hE k K trivial trivial N S S' ⟨a, b, d⟩ ⟨a, c, e⟩).1
    obtain ⟨t1, t2⟩ := w2 h0 hW
    exact ⟨lap hT, fun k _ _ => ⟨evw k (t2 k (fl k) k).1 (t2 k (fl k) k).2, sc ℚ k (t1 k).2.2.1, (cor.2 h0 hT ft.1 hE k (fl k) k).2, (t1 k).2.2.2⟩⟩
  · have t : ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (f : Form k), Eigen f → f.Tempered := fun k _ _ _ f h =>
      have := (q1 k).2.1
      (hC k).2.1 f (Or.inl (ae f h).exists)
    have hT : HalfIntegralExponents := fun k _ _ _ f hf τ => by
      obtain ⟨g, -, hE, h2, h3⟩ := rep k f
      obtain ⟨l, hl⟩ := (h3 τ).1
      exact ⟨g, l, hf.mono fun v ⟨a, ha, _⟩ => ⟨a, ha, h2 v a ha⟩, hl, (t k g hE).2.2.2.2.2 τ l hl⟩
    refine ⟨lap hT, fun k _ _ _ => ?_⟩
    have t1 : WhittakerExponentBound.T1F k := t1u k fun v f δ c hn hb _ hc => by
      have := (q1 k).2.1
      obtain ⟨u, a, ha, h⟩ := hb.exists
      obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (ha.1 ▸ f.pos : 0 < a.card)
      have h1 : (1 : ℝ) ≤ q u ^ δ := U k f u a ha z hz ▸ h z hz
      have h2 : 0 ≤ δ := not_lt.1 fun e => (Real.rpow_lt_one_of_one_lt_of_neg (by linarith [(q1 k).1 u]) e).not_ge h1
      have h3 := (t k f (hb.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩)).2.2.2.2.1 v 1 c one_pos hn hc
      rw [one_mul] at h3
      exact h3.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith [(q1 k).1 v]) h2))
    have e := ev k (wp k (hC k).1) t1 (hT k)
    exact ⟨evw k (fun f => e.2 f (fl k _)) (hC k).1, sc k k (all k k t1 (hT k) (wp k (hC k).1) e (Proofs₂.ExactTransfers_ends.wi sU (i1 k k (Module.finrank_self k))))⟩

end GeneralLinearForms.Main.Ends
