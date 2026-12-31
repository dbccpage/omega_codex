import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.Continuation
import Gln.Functoriality.SmallRank.LFunctions.ExteriorSquare.LittlewoodCombinatorics
import Gln.Functoriality.SmallRank.LFunctions.Asai.SphericalHeckeEigenfunctions
namespace ArtinSoluble.X.Fr.Pos
open NumberField Matrix Filter AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange CyclicBaseChange.A CyclicBaseChange.A.DistinguishedPeriods
open scoped Classical
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (IntegralGLSubgroup)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ} (E : Emb K L)
  {z : ℂ} {ψ : G L n → ℂ} {v : Pl K} {w : Pl L} {π : Cusp L (Fin n)}

theorem cen (pos : 0 < n) (sc : RankinSelbergTheory.IsSmoothBoundedCuspidal ψ) (fw : ∀ k ∈ IntegralGLSubgroup w (Fin n), SymplecticTransfer.rt (finitePlaceEmbeddingGL w k) ψ = ψ) (hz : z.re = 0) (hC : Cen π.1 z) (hψ : ψ ∈ π.1)
    {α : Fin n → ℂ} (hα : HeckeM (π.loc w) α) {ϖ : (Fv L w)ˣ} (hϖ : ‖ϖ.val‖ = (SymplecticTransfer.qv w)⁻¹) (g : G L n) :
    ψ (g * finitePlaceEmbeddingGL w (InitialScalarDiagonal n n ϖ)) = (ms α).esymm n * ψ g := by
  have H := hkE L n π w α pos ⟨z, hz, hC⟩ hα ψ hψ sc fw ϖ hϖ n le_rfl g
  have O : MulAction.orbit (IntegralGLSubgroup w (Fin n)) ((InitialScalarDiagonal n n ϖ : GLv (Fin n) w) : GLv (Fin n) w ⧸ IntegralGLSubgroup w (Fin n)) =
      {((InitialScalarDiagonal n n ϖ : GLv (Fin n) w) : GLv (Fin n) w ⧸ IntegralGLSubgroup w (Fin n))} := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * InitialScalarDiagonal n n ϖ : GLv (Fin n) w) : GLv (Fin n) w ⧸ IntegralGLSubgroup w (Fin n)) = _
      refine QuotientGroup.eq.2 ?_
      rw [← initialScalarDiagonal_comm, _root_.mul_inv_rev, mul_inv_cancel_left]
      exact inv_mem k.2
    · rintro rfl; exact MulAction.mem_orbit_self _
  rw [O, finsum_mem_singleton] at H
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (IntegralGLSubgroup w (Fin n)) (InitialScalarDiagonal n n ϖ : GLv (Fin n) w)
  rw [hc, map_mul, ← mul_assoc] at H
  have e := congrFun (fw c.1 c.2) (g * finitePlaceEmbeddingGL w (InitialScalarDiagonal n n ϖ))
  simp only [SymplecticTransfer.rt] at e
  rw [e] at H
  simpa using H

theorem ι_inert (hw : w ∈ placesOver₃ L v) (hs : ∀ u ∈ placesOver₃ L v, w = u) (h : GLv (Fin n) v) :
    E.ι (finitePlaceEmbeddingGL v h) = finitePlaceEmbeddingGL w (GeneralLinearGroup.map (CMBaseChange.lcm ⟨w, hw⟩) h) := by
  refine Prod.ext ?_ (Loc.gl_ext fun u => ?_)
  · rw [RankinSelbergTheory.AsC.ι_fst E (finitePlaceEmbeddingGL v h), show (((finitePlaceEmbeddingGL v h).1, 1) : G K n) = 1 from rfl, map_one]; rfl
  rw [show Loc.cp u (E.ι (finitePlaceEmbeddingGL v h)).2 = _ from RankinSelbergTheory.AsC.localComponent_baseChange E ⟨u, mem_dn.2 rfl⟩ (finitePlaceEmbeddingGL v h)]
  by_cases c : (SimpleTraceFormula.CompletionExtension₄.dn u : Pl K) = v
  · subst c
    obtain rfl := hs u (mem_dn.2 rfl)
    rw [Loc.cp_jF_snd, Loc.cp_jF_snd]
  · rw [Loc.localComponent_finiteEmbedding_of_ne₂ c, Loc.localComponent_finiteEmbedding_of_ne₂ fun e : u = w => c (e ▸ mem_dn.1 hw), map_one]

theorem asai (h2 : Module.finrank K L = 2) (hn : 0 < n) (hc : Cen π.1 0) : ∃ (S : Finset (Pl K)) (α : Pl L → Fin n → ℂ),
    (∀ v ∉ S, ∀ w ∈ placesOver₃ L v, HeckeM (π.loc w) (α w)) ∧ ∀ S' ⊇ S, ∃ (f : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ f ∧
      (∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v : {v // v ∉ S'} => ((asaiEulerPolynomial (placesOver₃ L v.1) fun w => ms (α w)).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) a ∧
        f s = (s - 1) * a) ∧ (f 1 ≠ 0 → ∀ᶠ v : Pl K in cofinite, ∀ w, placesOver₃ L v = {w} → HeckeM (π.loc w) (α w) ∧ (ms (α w)).prod = 1) := by
  obtain ⟨E⟩ := CyclicBaseChange.embAll K L h2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hn
  obtain ⟨S, α, hα, H⟩ := AsaiPoleTheorem.partialL_continuation_period_of_ne_zero E (globP CyclicBaseChange.A.dominatedFamilyContinuation_holds) CMBaseChange.cmp CMBaseChange.conj (CMBaseChange.locU CMBaseChange.lit) (CMBaseChange.asaiLocalIntegralAnyPlace_holds CMBaseChange.cmp) (RankinSelbergTheory.ArchimedeanIwasawa.arch CMBaseChange.cmp) (π := π) (z := 0) rfl hc
  refine ⟨S, α, hα, fun S' h => ?_⟩
  obtain ⟨f, x, d, e, per⟩ := H S' h
  simp only [zero_div, add_zero, sub_zero] at e per
  refine ⟨f, x, d, e, fun ne => ?_⟩
  obtain ⟨μ, D, _, fd, ψ, mem, sc, ne⟩ := per ne
  obtain ⟨T, fix⟩ := fix_ae sc
  filter_upwards [E.ae, S.eventually_cofinite_notMem, (T.finite_toSet.image fun w => (SimpleTraceFormula.CompletionExtension₄.dn w : Pl K)).compl_mem_cofinite] with v c s t w q
  have hw : w ∈ placesOver₃ L v := q ▸ Finset.mem_singleton_self w
  obtain ⟨a, b⟩ := (c.resolve_left fun h => by simpa [q] using h.1).2 ⟨w, hw⟩
  have C := cen hn sc (fix w fun k => t ⟨w, k, mem_dn.1 hw⟩) rfl hc mem (hα v s w hw) (ϖ := (SymplecticTransfer.unif v).map (CMBaseChange.lcm ⟨w, hw⟩).toMonoidHom)
    ((b _).trans (by rw [SymplecticTransfer.norm_unif, inv_pow, ← a]))
  have P := productFunction_rt E hn fd ⟨sc, hc ψ mem⟩ (finitePlaceEmbeddingGL v (InitialScalarDiagonal (m + 1) (m + 1) (SymplecticTransfer.unif v)))
  rw [ι_inert E hw (by simp [q]), Tt_map, show SymplecticTransfer.rt _ ψ = _ from funext C, FundamentalDomainPeriod, MeasureTheory.integral_const_mul, zero_mul, Complex.exp_zero, esymm_multiset_eq_elementary, esymm_card_eq_prod₃] at P
  exact ⟨hα v s w hw, mul_right_cancel₀ ne P⟩

end ArtinSoluble.X.Fr.Pos
