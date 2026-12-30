import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Lemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.SatakeRelations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.CuspFormComparison

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical ComplexConjugate ENNReal NNReal Pointwise ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc Splits Eta)
open RamanujanBound.Statement (HasSatake)
open Module (finrank)

section
variable {G G' H L : Type} [Group G] [Group G'] [Group H] [Group L] {ι : H →* G} {ι' : H →* G'} {φ : G → ℂ} {w : G' → ℂ}
theorem like_pre (h : Like ι φ ι' w) (f : L →* H) : Like (ι.comp f) φ (ι'.comp f) w := fun B hB g => by
  have := h (B.mapDomain f) (fun g => by rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_mul ..]; exact hB g) g
  rwa [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_mul ..] at this
theorem like_eig (h : Like ι φ ι' w) (y : H) (c : ℂ) (hy : ∀ g, φ (g * ι y) = c * φ g) (g) : w (g * ι' y) = c * w g := by
  have e : ∀ {G : Type} [Group G] (ι : H →* G) (w : G → ℂ) g, ((Finsupp.single y (1 : ℂ) - Finsupp.single 1 c).sum fun y c => c * w (g * ι y)) = w (g * ι y) - c * w g := by
    intro G _ ι w g
    rw [Finsupp.sum_sub_index fun _ _ _ => sub_mul ..]; simp
  exact sub_eq_zero.1 ((e ι' w g).symm.trans (h _ (fun g => by rw [e, hy, sub_self]) g))
end

theorem isBoundedInvariantOfLevel_of_inClass {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {α} {φ : G k m → ℂ} (hm : 0 < m) (h : Arcs.InClass α φ) (h0 : φ ≠ 0) (z : IsPositiveScalarInvariant φ) : IsBoundedInvariantOfLevel φ :=
  let ⟨⟨_, c, _⟩, _⟩ := h
  ⟨c.1, c.2, fun γ g _ => c.3 γ g, z, (Arcs.LocalZetaIntegralTheory.cl_of hm h (Arcs.LocalZetaIntegralTheory.cusp_of h h0) h h0).2.2⟩

theorem s_all (H : ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [AdeleTopologyProperties k] [AdeleTopologyProperties K],
    St_ad k K ∧ (∀ X : CyclicTwistData k K, St_core X ∧ St_carry X) ∧ St_eig K ∧ St_sign k ∧ St_twist k K ∧ TwistedCentralCharacter k K) : St_all := by
  rintro k K _ _ _ _ _ _ _ m hm u u' α φ hu ⟨hφ, h0, hz, δ, ϖ, hδ, hϖ, eq⟩ su η
  have := s_Ra_adelesLocallyCompact k
  have := s_Ra_adelesLocallyCompact K
  obtain ⟨ad, hX, eig, sg, tw, ce⟩ := H k K
  obtain ⟨X⟩ := @ad _ _
  obtain ⟨co, ca⟩ := hX X
  have m0 : 0 < m := by omega
  obtain ⟨J, χ, g, Y⟩ := converseParameterLists_ty_holds k m u δ ϖ hm hδ hϖ
  obtain ⟨ζ, hζ, e⟩ := sg m hm u δ ϖ J χ g α φ hδ hϖ Y hφ h0 hz eq
  obtain ⟨⟨T, cu, sat⟩, -⟩ := id hφ
  have hT := (insert u T).eventually_cofinite_notMem.mono fun v hv => (not_or.1 (mt Finset.mem_insert.2 hv)).imp_right (sat v)
  obtain ⟨w, w0, wv, ⟨δ', ϖ', hδ', hϖ', eq'⟩, lk⟩ := co m hm u ⟨u', hu⟩ δ ϖ J χ g φ ζ su hδ hϖ Y (isBoundedInvariantOfLevel_of_inClass m0 hφ h0 fun _ => hz _) h0 eq hζ fun w wv we wl =>
    tw m hm u δ ϖ J χ g α φ ζ η hδ hϖ Y hφ h0 e w wv we (hT.mono fun v hv s => s_like k m v φ w _ hv.2 (wl v hv.1 s))
  have up : Tendsto (fun x : Pl K => x.under (𝓞 k)) cofinite cofinite := Tendsto.cofinite_of_finite_preimage_singleton fun v => (X.fib v).1
  obtain ⟨φ', β, ⟨⟨T', cu', sat'⟩, lev⟩, -, nz, l'⟩ := eig m m0 w {x | Splits K (x.under (𝓞 k))} wv
    (converseParameterLists_cu_holds K m u' δ' ϖ' w hδ' hϖ' wv.1 wv.2.2.1 eq') w0
    ((up.eventually hT).mono fun x hx s => ⟨_, (ca.like m _ ⟨x, rfl⟩ φ w s (lk _ hx.1 s _)).1 _ hx.2⟩)
  have key : ∀ (x : Pl K) v, x.under (𝓞 k) = v → Splits K v → v ≠ u → (∀ a, HasSatake v φ a → HasSatake x φ' a) ∧ (IsSteinbergVectorAt v φ → IsSteinbergVectorAt x φ') := fun x v h s n =>
    ca.like m v ⟨x, h⟩ φ φ' s fun B hB => like_pre (l' x (show Splits K _ from h ▸ s)) _ B (lk v n s _ B hB)
  have cl : Arcs.InClass (fun x => if Splits K (x.under (𝓞 k)) then α (x.under (𝓞 k)) else β x) φ' := by
    refine ⟨⟨T' ∪ (eventually_cofinite.1 (up.eventually hT)).toFinset, cu', fun x hx => ?_⟩, lev⟩
    rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred, not_not] at hx
    split_ifs with s
    exacts [(key x _ rfl s hx.2.1).1 _ hx.2.2, sat' x hx.1]
  refine ⟨_, φ', ⟨cl, fun h => nz (by simp [h, GodementJacquet.ip]), @ce _ m m0 α φ _ φ' hφ h0 hz cl fun x s => ite_eq_left s, δ', ϖ', hδ', hϖ', fun a x y hx => ?_⟩, ?_⟩
  · exact like_eig (l' u' (show Splits K _ from hu ▸ su)) x _ (fun y => eq' a x y hx) y
  · rintro x _ rfl s
    exact ⟨ite_eq_left s, key x _ rfl s⟩

theorem twisted_of (h : St_all) : NoTransfers.St_twisted := by
  rintro k K _ _ _ _ _ _ _ _ - m hm ℓ u α ⟨φ, hφ, h0, hz, ⟨δ, ϖ, hu, ty⟩, st⟩ su sl η
  obtain ⟨P, hP, e⟩ := u.asIdeal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 K) (by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 k) (𝓞 K))).1 (FaithfulSMul.algebraMap_injective _ _)]; exact bot_le)
  have eu : HeightOneSpectrum.under (𝓞 k) ⟨P, hP, fun h => u.ne_bot (by rw [← e, h]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _))⟩ = u :=
    HeightOneSpectrum.ext e
  have l : ∀ x : Pl K, (ℓ : 𝓞 K) ∈ x.asIdeal → (ℓ : 𝓞 k) ∈ (x.under (𝓞 k)).asIdeal := fun x hx => Ideal.mem_comap.2 (by rwa [map_natCast])
  obtain ⟨α', φ', ⟨a, b, c, δ', ϖ', d⟩, f⟩ := h k K m hm u _ α φ eu ⟨hφ, h0, hz, δ, ϖ, ty⟩ su η
  exact ⟨_, α', eu, ⟨φ', a, b, c, ⟨δ', ϖ', fun h => hu (eu ▸ l _ h), d⟩, fun x hx => ((f x _ rfl (sl _ (l x hx))).2 fun e => hu (e ▸ l x hx)).2 (st _ (l x hx))⟩,
    .of_forall fun x s => (f x _ rfl s).1⟩

end GeneralLinearForms.TwistedTrace
