import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.FunctionalEquation
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.RankinSelbergPair
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FactorsFromGamma
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.SimpleSupercuspidalChoice
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Niceness
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.DegreeOnePlaces
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open BaseChangeAndInduction.Ai (hasProd_group hasProd_compl fp_split fpS)
theorem ks {K : Fld} [NumberField K] {n m : ℕ} {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)} (hn : 0 < n) (hm : 0 < m)
    (hnm : n ≠ m) (u : π.Unitary) (u' : π'.Unitary) {a b : ℂ → ℂ} (hG : RankinSelbergTheory.Gam π π' a b) {P Pd ε}
    (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) :
    ∃ (f fd : ℂ → ℂ) (F : Finset (AutomorphicTensorProduct.Pl K)), Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ Differentiable ℂ fd ∧ RankinSelbergTheory.Poly fd ∧
      (∀ s : ℂ, 2 ≤ s.re → HasProd (fun w => (evq w (P w) s)⁻¹) (f s) ∧ HasProd (fun w => (evq w (Pd w) s)⁻¹) (fd s)) ∧
      (∀ s, f (1 - s) * b (1 - s) = a (1 - s) * (∏ᶠ w, ε w (1 - s)) * fd s) ∧ (∀ w ∉ F, ∀ s, ε w s = 1) ∧
      ∀ w, Continuous (ε w) := by
  obtain ⟨f, fd, d1, p1, d2, p2, h1, h2, fe⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.fe2 RankinSelbergTheory.Main.sha RankinSelbergTheory.Main.part RankinSelbergTheory.Main.ent RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds hn hm u u' J
    (fun t ⟨e, _⟩ => hnm e) hG
  obtain ⟨F, hF, hc⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.eps_fin RankinSelbergTheory.Main.sha hn hm J
  exact ⟨f, fd, F, d1, p1, d2, p2, fun s hs => ⟨h1 s (by linarith), h2 s (by linarith)⟩, fe,
    fun w hw s => by rw [hF w hw]; rfl, hc⟩
section
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k')
theorem hp_group {S : Finset (AutomorphicTensorProduct.Pl k)} {Q : AutomorphicTensorProduct.Pl k' → Polynomial ℂ} {L : {v // v ∉ S} → ℂ} {x s : ℂ}
    (h1 : ∀ w, und h w ∈ S → Q w = 1) (hp : HasProd (fun w => (evq w (Q w) s)⁻¹) x)
    (hL : ∀ v : {v // v ∉ S}, L v = (∏ w ∈ ov h v.1, evq w (Q w) s)⁻¹) : HasProd L x := by
  have one : ∀ v ∈ S, ∏ w ∈ ov h v, (evq w (Q w) s)⁻¹ = 1 := fun v hv => Finset.prod_eq_one fun w hw => by
    rw [h1 w (by rw [BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact hv)]; simp [evq]
  have g1 := hasProd_group (und h) (ov h) (fun w v => BaseChangeAndInduction.mem_placesOver₆) hp
  have g2 := hasProd_compl S (fun v hv => by rw [one v hv]; exact one_ne_zero) g1
  rw [Finset.prod_eq_one fun v hv => by rw [one v hv, inv_one], mul_one] at g2
  convert g2 using 1
  funext v
  rw [hL v, Finset.prod_inv_distrib]
theorem functional_equation_regrouped_over_base {S : Finset (AutomorphicTensorProduct.Pl k)} {f fd aa bb g : ℂ → ℂ} (F : Finset (AutomorphicTensorProduct.Pl k')) {εK : AutomorphicTensorProduct.Pl k' → ℂ → ℂ}
    {c C₁ : AutomorphicTensorProduct.Pl k → ℂ} {m : ℕ} {C₀ : ℂ} {Y e : AutomorphicTensorProduct.Pl k → ℂ → ℂ} {α : ℝ}
    (hf : Differentiable ℂ f) (hfd : Differentiable ℂ fd) (hbb : Differentiable ℂ bb) (hb0 : bb ≠ 0)
    (hFE : ∀ s, f s * bb s = aa s * (∏ᶠ w, εK w s) * fd (1 - s))
    (hε : ∀ w ∉ F, ∀ s, εK w s = 1) (hεc : ∀ w, Continuous (εK w))
    (hc : ∀ v, c v ≠ 0) (hc1 : ∀ᶠ v in cofinite, c v = 1)
    (hS : ∀ v ∈ S, ∀ s, ∏ w ∈ ov h v, εK w s = c v ^ m * C₁ v * Y v s)
    (hL : ∀ v ∉ S, ∀ s, c v ^ m * e v s = ∏ w ∈ ov h v, εK w s)
    (hA : ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt g s ∧ (∏ᶠ v, c v) ^ m * aa s = C₀ * g s * bb s) :
    ∀ s : ℂ, α < s.re → s.re < 1 - α → f s = (C₀ * ∏ u ∈ S, C₁ u) * (∏ u ∈ S, Y u s) * g s *
      (∏ᶠ v : {v // v ∉ S}, e v s) * fd (1 - s) := by
  have hfin : {v | c v ≠ 1}.Finite := Filter.eventually_cofinite.1 hc1
  set B : Finset (AutomorphicTensorProduct.Pl k) := F.image (und h) ∪ S ∪ hfin.toFinset with hB
  have hSB : S ⊆ B := fun v hv => by simp [hB, hv]
  have hFB : ∀ w, und h w ∉ B → w ∉ F := fun w hw hF =>
    hw (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hF)))
  have hCB : ∀ v, v ∉ B → c v = 1 := fun v hv => by
    by_contra hc'; exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 hc'))
  set SK := S.biUnion (ov h) with hSK
  set R : ℂ → ℂ := fun t => ∏ v ∈ B \ S, ∏ w ∈ ov h v, εK w t with hR
  set Cc := ∏ᶠ v, c v with hCc
  have hCc' : Cc = (∏ v ∈ S, c v) * ∏ v ∈ B \ S, c v := by
    rw [hCc, finprod_eq_prod_of_mulSupport_subset (s := B) c ?_, mul_comm, Finset.prod_sdiff hSB]
    intro v hv
    by_contra hvB; exact hv (hCB v hvB)
  have hCc0 : Cc ≠ 0 := by
    rw [hCc']
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => hc v) (Finset.prod_ne_zero_iff.2 fun v _ => hc v)
  have e1 : ∀ t, R t = (∏ v ∈ B \ S, c v) ^ m * ∏ᶠ v : {v // v ∉ S}, e v t := by
    intro t
    have hg : ∀ v, v ∉ B → v ∉ S → e v t = 1 := fun v hvB hvS => by
      have := hL v hvS t
      rw [hCB v hvB, one_pow, one_mul] at this
      rw [this]
      exact Finset.prod_eq_one fun w hw => hε w (hFB w (by rw [BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact hvB)) t
    rw [BaseChangeAndInduction.Ai.fpS (fun v => e v t) B hg, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v hv => (hL v (Finset.mem_sdiff.1 hv).2 t).symm
  have e2 : ∀ t, ∏ᶠ w, εK w t = (∏ w ∈ SK, εK w t) * R t := fun t =>
    fp_split h (fun w => εK w t) B hSB fun w hw => hε w (hFB w hw) t
  have e3 : ∀ t, ∏ w ∈ SK, εK w t = (∏ v ∈ S, c v) ^ m * (∏ v ∈ S, C₁ v) * ∏ v ∈ S, Y v t := fun t => by
    rw [hSK, Finset.prod_biUnion (fun v _ v' _ hv => BaseChangeAndInduction.Ai.disjoint_ov_of_ne h v v' hv), Finset.prod_congr rfl fun v hv => hS v hv t,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  have e4 : ∀ t, ∏ᶠ w, εK w t = Cc ^ m * (∏ v ∈ S, C₁ v) * (∏ v ∈ S, Y v t) * ∏ᶠ v : {v // v ∉ S}, e v t := fun t => by
    rw [e2, e3, e1, hCc', mul_pow]; ring
  have hG : Continuous fun t => ∏ᶠ w, εK w t := by
    have : (fun t => ∏ᶠ w, εK w t) = fun t => (∏ w ∈ SK, εK w t) * R t := funext e2
    rw [this]
    exact (continuous_finsetProd _ fun w _ => hεc w).mul
      (continuous_finsetProd _ fun v _ => continuous_finsetProd _ fun w _ => hεc w)
  have key : ∀ s : ℂ, α < s.re → s.re < 1 - α → f s * Cc ^ m = C₀ * g s * (∏ᶠ w, εK w s) * fd (1 - s) := by
    intro s h1 h2
    have hz : ∀ᶠ u in 𝓝[≠] s, bb u ≠ 0 := by
      rcases (hbb.analyticAt s).eventually_eq_zero_or_eventually_ne_zero with hh | hh
      · exfalso; apply hb0
        have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := bb) (U := Set.univ)
          (fun w _ => hbb.analyticAt w) isPreconnected_univ (Set.mem_univ s) hh
        funext w; exact this (Set.mem_univ w)
      · exact hh
    have hst : ∀ᶠ u in 𝓝[≠] s, α < u.re ∧ u.re < 1 - α := by
      have o : IsOpen {u : ℂ | α < u.re ∧ u.re < 1 - α} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
      exact nhdsWithin_le_nhds (o.mem_nhds ⟨h1, h2⟩)
    have hl : Tendsto (fun u => f u * Cc ^ m) (𝓝[≠] s) (𝓝 (f s * Cc ^ m)) :=
      ((hf.continuous.mul continuous_const).tendsto s).mono_left nhdsWithin_le_nhds
    have hr : Tendsto (fun u => C₀ * g u * (∏ᶠ w, εK w u) * fd (1 - u)) (𝓝[≠] s)
        (𝓝 (C₀ * g s * (∏ᶠ w, εK w s) * fd (1 - s))) := by
      have c1 : ContinuousAt (fun u => fd (1 - u)) s :=
        (hfd.continuous.comp (by fun_prop : Continuous fun u : ℂ => 1 - u)).continuousAt
      have c2 : ContinuousAt (fun u => C₀ * g u * (∏ᶠ w, εK w u) * fd (1 - u)) s :=
        ((continuousAt_const.mul (hA s h1 h2).1).mul hG.continuousAt).mul c1
      exact c2.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hl (hr.congr' ?_)
    filter_upwards [hz, hst] with u hu hu'
    have a1 := (hA u hu'.1 hu'.2).2
    have a2 := hFE u
    apply mul_right_cancel₀ hu
    linear_combination (-(∏ᶠ w, εK w u) * fd (1 - u)) * a1 - Cc ^ m * a2
  intro s h1 h2
  have hk := key s h1 h2
  rw [e4 s] at hk
  have hm0 : Cc ^ m ≠ 0 := pow_ne_zero _ hCc0
  apply mul_right_cancel₀ hm0
  rw [hk]; ring
end
end TotallyRealFunctoriality
end
end
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k'] {s₀ : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem nice_q (hu : UPq) (ht : TemperedAtInfinityOfSimpleSupercuspidal) (h1 : InductionGoodLocalFactors) (h3 : InductionSupercuspidalFactors) (C : CycExt k k' 2 s₀ σ η) (hk : IsTotallyRealOrCM₂ k) (b : CF k')
    (hb : b.f.Unitary) {n : ℕ} (hn0 : 0 < n) (hodd : Odd n) (hlt : b.rk < n) (S : Finset (AutomorphicTensorProduct.Pl k))
    (hS : ∀ v ∉ S, GoodAt C.le b v) (v₀ : AutomorphicTensorProduct.Pl k) (hv₀ : v₀ ∈ S) (hsp : SplitIn C.le v₀) (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n)
    (φ : CD S (n + 1)) (hφ : ∀ v, φ.D v = Ai.Dat C.le η 2 b v) {𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ)} {α : ℝ} {C₀ : ℂ}
    (hα0 : 0 ≤ α) (hα : α < 1 / 2) (hC₀ : C₀ ≠ 0)
    (harch : ∀ (ρ : Cusp k (Fin n)) T c x y, IsExactLiftWithConstants C.le η hn0 ρ T c → TpA ρ → RankinSelbergTheory.Gam T b.f x y → ∃ g, ArchFE 𝒲 ρ α g ∧
      ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt g s ∧ (∏ᶠ v, c v) ^ b.rk * x s = C₀ * g s * y s) :
    IsNiceForAllTwists t φ 𝒲 2 := by
  have hM := fun u => h3 k k' s₀ σ η C hk b n hn0 u (t u) hb hodd hlt
  choose C₁ f hC₁ hM using hM
  refine ⟨C₀ * ∏ u ∈ S, C₁ u, f, mul_ne_zero hC₀ (Finset.prod_ne_zero_iff.2 fun u _ => hC₁ u), ?_⟩
  rintro ρ l ⟨hρ, hin⟩
  obtain ⟨T, hT, hw, hx⟩ := hu k k' s₀ σ η C hk n hn0 ρ v₀ (t v₀) (l v₀) hodd hρ hsp (hin v₀ hv₀)
  have htp : TpA ρ := ht k n ρ v₀ (t v₀) (l v₀) hk hodd hρ (hin v₀ hv₀)
  obtain ⟨c, c0, c1, cl', cg⟩ := BaseChangeAndInduction.g1B BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.p1 k k' 2 s₀ σ η C Nat.prime_two
    (cf ρ hn0) (cf T hn0) hρ hT hw
  have uh1 : UH (Hecke.one k) := (Hecke.unitary_iff _).1 BaseChangeAndInduction.Ar.one_unitary
  have hGB : IsExactLiftWithConstants C.le η hn0 ρ T c := ⟨hρ, hT, hw, hx, c0, c1, cl', fun x y x' y' a b' => cg (Hecke.one k) x y x' y' uh1 a b'⟩
  obtain ⟨aa, bb, hab⟩ := RankinSelbergTheory.Main.fe k' n b.rk T b.f hn0 b.2 hT hb
  have hG : RankinSelbergTheory.Gam T b.f aa bb := hab T b.f hT hb (RankinSelbergTheory.WhittakerModels.same_self T) (RankinSelbergTheory.WhittakerModels.same_self b.f)
  obtain ⟨PK, PdK, εK, J⟩ := Ai.localFactors_ex' BaseChangeAndInduction.Main.glob T b.f hn0 b.2
  obtain ⟨E, Ed, F, d1, p1, d2, p2, hprod, fe, hF, hc⟩ := ks hn0 b.2 hlt.ne' hT hb hG J
  obtain ⟨g, hgA, hg⟩ := harch ρ T c aa bb hGB htp hG
  have hmono := fun u (hu' : u ∈ S) => hM u ρ T c (l u) hGB (hin u hu') PK PdK εK J
  obtain ⟨-, hbd, -, hb0, -⟩ := hG
  have hPK : ∀ w, und C.le w ∈ S → PK w = 1 ∧ PdK w = 1 := fun w hw' =>
    (hmono _ hw').1 w (BaseChangeAndInduction.mem_placesOver₆.2 rfl)
  refine ⟨α, g, E, Ed, hα0, hα, hgA, d1, p1, d2, p2, fun P Pd ε hl => ?_⟩
  have hloc := fun v (hv : v ∉ S) => h1 k k' s₀ σ η C hk b n hn0 ρ T c hb hGB PK PdK εK J v (hS v hv) (P v) (Pd v) (ε v)
    (fun a ha => hl v hv a (by rw [hφ]; exact ha))
  refine ⟨fun s hs => ⟨?_, ?_⟩, ?_⟩
  · refine hp_group C.le (fun w hw' => (hPK w hw').1) (hprod s hs).1 fun v => ?_
    rw [hφ, (hloc v.1 v.2 s).1]
  · refine hp_group C.le (fun w hw' => (hPK w hw').2) (hprod s hs).2 fun v => ?_
    rw [hφ, (hloc v.1 v.2 s).2.1]
  · refine functional_equation_regrouped_over_base C.le (m := b.rk) (C₀ := C₀) (C₁ := C₁) (c := c) (Y := fun u s => (l u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u)
      (e := fun v s => ((φ.D v).map fun a => ε v a s).prod) F d1 d2 hbd hb0 (fun s => ?_) hF hc c0 c1 ?_ ?_ hg
    · have := fe (1 - s)
      simpa using this
    · intro v hv s
      exact (hmono v hv).2 s
    · intro v hv s
      rw [hφ]
      exact (hloc v hv s).2.2
theorem one_sol (hc : ConverseTheoremSupercuspidalTwists) (hu : UPq) (ht : TemperedAtInfinityOfSimpleSupercuspidal) (h1 : InductionGoodLocalFactors) (h3 : InductionSupercuspidalFactors) (h4 : InductionArchimedeanFactor) (h5 : InductionDatumIrreducible)
    (C : CycExt k k' 2 s₀ σ η) (hk : IsTotallyRealOrCM₂ k) (b : CF k') (hb : b.f.Unitary) (hr : 2 ≤ b.rk) (v₀ : AutomorphicTensorProduct.Pl k)
    (hsp : SplitIn C.le v₀) : ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction C.le {b} A ∧
      (∀ᶠ v in cofinite, satI A v = (Ai.InductionDatumUnramifiedExponents C.le η 2 b v).map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z))) ∧
      ∀ v, v ≠ v₀ → SplitIn C.le v → ∀ p : ∀ w, Cl (ptV k' w) → Cl (ptV k v),
        (∀ w ∈ ov C.le v, ∃ e, IsSplitCompletionIso (incl C.le) v w e ∧ p w = pull e.toRingHom) →
        isobaricSupport A v = ∑ w ∈ ov C.le v, (isobaricSupport {b} w).map (p w) := by
  have glob := BaseChangeAndInduction.Main.glob
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = 2 * b.rk := ⟨2 * b.rk - 1, by omega⟩
  have hn0 : 0 < n := by omega
  have hodd : Odd n := ⟨b.rk - 1, by omega⟩
  obtain ⟨ω, 𝒲, α, C₀, uω, fw, hα0, hα, hC₀, hcc, harch⟩ := h4 k k' s₀ σ η C hk b n hn0 hb hn
  have tn : ∀ u : AutomorphicTensorProduct.Pl k, Nonempty (SimpleTraceFormula.SimpleSupercuspidalType u n) := fun u => by
    obtain ⟨t, -⟩ := Ai.SimpleSupercuspidalChoice.exists_cuspidal_class_of_simpleSupercuspidalType SimpleTraceFormula.simpleSupercuspidal_types k u hn0
    exact ⟨t⟩
  have t := fun u => (tn u).some
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hae⟩ := glob k' b.rk b.f (Classical.arbitrary _) b.2
  have hgood : ∀ᶠ v in cofinite, GoodAt C.le b v := (BaseChangeAndInduction.eventually_iff_forall_placesOver.1 hae).mono fun v h => Or.inr h
  have hfin := Filter.eventually_cofinite.1 hgood
  set S : Finset (AutomorphicTensorProduct.Pl k) := insert v₀ hfin.toFinset with hSd
  have hS : ∀ v ∉ S, GoodAt C.le b v := fun v hv => by
    by_contra h
    exact hv (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 h))
  have hsplit : ∀ v, v ≠ v₀ → SplitIn C.le v → v ∉ S := fun v h1' h2 hv => by
    rcases Finset.mem_insert.1 hv with h | h
    · exact h1' h
    · exact (hfin.mem_toFinset.1 h) (Or.inl h2)
  let φ : CD S (n + 1) := ⟨fun v => Ai.Dat C.le η 2 b v, fun v hv =>
    have d := Ai.dat_gen AutomorphicTensorProduct.places glob C Nat.prime_two b v (hS v hv)
    ⟨d.1, d.2.trans hn.symm⟩, Ai.dat_unr glob BaseChangeAndInduction.Main.exponentBounds_holds C Nat.prime_two b hb⟩
  obtain ⟨A, -, hA⟩ := hc k n S t φ ω 𝒲 2 (by omega) ⟨v₀, Finset.mem_insert_self _ _⟩ uω
    (fun v hv => ⟨h5 k k' s₀ σ η C hk b v hb (hS v hv), hcc v (hS v hv)⟩) fw
    (nice_q hu ht h1 h3 C hk b hb hn0 hodd (by omega) S hS v₀ (Finset.mem_insert_self _ _) hsp t φ (fun _ => rfl)
      hα0 hα hC₀ harch)
  have hw := Ai.isWeakInduction_of_datum AutomorphicTensorProduct.places glob C Nat.prime_two b A S hA
  have hub : AutomorphicTensorProduct.Unit {b} := fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact hb
  exact ⟨A, (BaseChangeAndInduction.Main.uniW k k' 2 s₀ σ η C Nat.prime_two A {b}).2 hub hw, hw,
    (Ai.out_sat AutomorphicTensorProduct.places glob C Nat.prime_two b A S hA).mono fun v h => h.1,
    fun v h1' h2 p hp => Ai.out_ex glob C Nat.prime_two b A S hA v (hsplit v h1' h2) h2 p hp⟩
end
theorem automorphic_induction_quadratic_step (hc : ConverseTheoremSupercuspidalTwists) (h2 : BaseChangeAndInduction.AI2) (hu : UPq) (ht : TemperedAtInfinityOfSimpleSupercuspidal) (h1 : InductionGoodLocalFactors) (h3 : InductionSupercuspidalFactors) (h4 : InductionArchimedeanFactor) (h5 : InductionDatumIrreducible) : AIq := by
  intro k k' _ _ _ s₀ σ η C hk b hb
  by_cases hr : b.rk = 1
  · exact h2 k k' s₀ σ η C inferInstance b hr hb
  have hr2 : 2 ≤ b.rk := by
    have : 0 < b.rk := b.2
    omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := (BaseChangeAndInduction.splInf C).nontrivial
  obtain ⟨A₁, uA₁, wA₁, sA₁, eA₁⟩ := one_sol hc hu ht h1 h3 h4 h5 C hk b hb hr2 v₁ hv₁
  obtain ⟨A₂, uA₂, -, sA₂, eA₂⟩ := one_sol hc hu ht h1 h3 h4 h5 C hk b hb hr2 v₂ hv₂
  have e : A₁ = A₂ := BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ k A₁ A₂ uA₁ uA₂ ((sA₁.and sA₂).mono fun v h => h.1.trans h.2.symm)
  refine ⟨A₁, uA₁, wA₁, fun v p hp => ?_⟩
  obtain ⟨w, hw⟩ := BaseChangeAndInduction.placesOver_nonempty C.le v
  obtain ⟨e', he', -⟩ := hp w hw
  have hs : SplitIn C.le v := BaseChangeAndInduction.splitIn_of_completionEquiv C Nat.prime_two he'
  by_cases h : v = v₁
  · have : v ≠ v₂ := fun h' => hne (h.symm.trans h')
    rw [e]; exact eA₂ v this hs p hp
  · exact eA₁ v h hs p hp
end TotallyRealFunctoriality
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section
variable {k₁ k₂ k₃ : Fld} [NumberField k₁] [NumberField k₂] [NumberField k₃] (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ k₃)
theorem isWeakInduction_iff_eulerPoly {h : k₁ ≤ k₂} {A : Isob k₁} {A' : Isob k₂} : IsWeakAutomorphicInduction h A' A ↔ ∀ᶠ v in cofinite,
    eulerPolynomial₂ (satI A v) = ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (satI A' w)) := by
  simp only [IsWeakAutomorphicInduction, BaseChangeAndInduction.setOf_placeUnder_eq_placesOver₂, finprod_mem_coe_finset]
theorem isWeakInduction_trans {h₁ : k₁ ≤ k₂} {h₂ : k₂ ≤ k₃} {A A' A''} (b : IsWeakAutomorphicInduction h₁ A' A) (b' : IsWeakAutomorphicInduction h₂ A'' A') :
    IsWeakAutomorphicInduction (h₁.trans h₂) A'' A := by
  rw [isWeakInduction_iff_eulerPoly] at *
  filter_upwards [b, (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h₁)).1 b'] with v e e'
  rw [e, ← Finset.prod_fiberwise_of_maps_to (g := und h₂) (t := ov h₁ v) fun u hu =>
    BaseChangeAndInduction.mem_placesOver₆.2 ((BaseChangeAndInduction.placeUnder_trans₂ h₁ h₂ u).symm.trans (BaseChangeAndInduction.mem_placesOver₆.1 hu))]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [e' w hw, map_prod]
  refine Finset.prod_congr ?_ fun u hu => ?_
  · ext u
    simp only [Finset.mem_filter, BaseChangeAndInduction.mem_placesOver₆, BaseChangeAndInduction.placeUnder_trans₂ h₁ h₂]
    exact ⟨fun e => ⟨by rw [e]; exact BaseChangeAndInduction.mem_placesOver₆.1 hw, e⟩, And.right⟩
  · rw [expand_expand, BaseChangeAndInduction.fd_trans h₁ h₂, (Finset.mem_filter.1 hu).2]
theorem placesOver_trans (v : AutomorphicTensorProduct.Pl k₁) : ov (h₁.trans h₂) v = (ov h₁ v).biUnion (ov h₂) := by
  ext w
  simp only [Finset.mem_biUnion, BaseChangeAndInduction.mem_placesOver₆, BaseChangeAndInduction.placeUnder_trans₂ h₁ h₂]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨u, hu, e⟩ => by rw [e]; exact hu⟩
theorem spl_factor {v : AutomorphicTensorProduct.Pl k₁} {u : AutomorphicTensorProduct.Pl k₂} {w : AutomorphicTensorProduct.Pl k₃} (hu : und h₁ u = v) (hw : und h₂ w = u)
    {e : (ptV k₁ v).K ≃+* (ptV k₃ w).K} (he : IsSplitCompletionIso (incl (h₁.trans h₂)) v w e) :
    ∃ e₁ : (ptV k₁ v).K ≃+* (ptV k₂ u).K, IsSplitCompletionIso (incl h₁) v u e₁ ∧ IsSplitCompletionIso (incl h₂) u w (e₁.symm.trans e) := by
  have o₁ : WeilDeligneTheory.F.PlaceLiesOverAlong₂ (incl h₁) v u := (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 hu).symm
  have o₂ : WeilDeligneTheory.F.PlaceLiesOverAlong₂ (incl h₂) u w := (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 hw).symm
  obtain ⟨F₁, hF₁⟩ := o₁.ex
  obtain ⟨F₂, hF₂⟩ := o₂.ex
  have c : F₂.comp F₁ = e.toRingHom := (WeilDeligneTheory.F.Ex.comp hF₂ hF₁).uniq he
  have bij : Function.Bijective F₁ := ⟨F₁.injective, fun x => ⟨e.symm (F₂ x), F₂.injective (by
    have t : F₂ (F₁ (e.symm (F₂ x))) = e (e.symm (F₂ x)) := RingHom.congr_fun c (e.symm (F₂ x))
    exact t.trans (e.apply_symm_apply _))⟩⟩
  have h1 : IsSplitCompletionIso (incl h₁) v u (RingEquiv.ofBijective F₁ bij) := hF₁
  exact ⟨_, h1, BaseChangeAndInduction.SplitPlaceTransport.localIso_symm_trans_of_comp h1 he o₂⟩
def pp {k k' : Fld} [NumberField k] [NumberField k'] (f : k →+* k') (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k') : Cl (ptV k' w) → Cl (ptV k v) :=
  if hx : ∃ e, IsSplitCompletionIso f v w e then pull hx.choose.toRingHom else fun _ => ch 1
theorem localPullback_eq_pull_of_split {k k' : Fld} [NumberField k] [NumberField k'] {f : k →+* k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e}
    (he : IsSplitCompletionIso f v w e) : pp f v w = pull e.toRingHom := by
  have hx : ∃ e, IsSplitCompletionIso f v w e := ⟨e, he⟩
  rw [pp, dif_pos hx, BaseChangeAndInduction.isSplitCompletionIso_unique hx.choose_spec he]
theorem map_fs {α β ι : Type*} (f : α → β) (T : Finset ι) (F : ι → Multiset α) :
    (∑ i ∈ T, F i).map f = ∑ i ∈ T, (F i).map f := map_sum (Multiset.mapAddMonoidHom f) F T
theorem ex_tr {h₁ : k₁ ≤ k₂} {h₂ : k₂ ≤ k₃} {A₂ : Isob k₁} {A₁ : Isob k₂} {B : Isob k₃} (x₁ : ExactInductionAtSplit h₁ A₁ A₂) (x₂ : ExactInductionAtSplit h₂ B A₁) :
    ExactInductionAtSplit (h₁.trans h₂) B A₂ := by
  intro v p hp
  have mem : ∀ {u : AutomorphicTensorProduct.Pl k₂} {w : AutomorphicTensorProduct.Pl k₃}, u ∈ ov h₁ v → w ∈ ov h₂ u → w ∈ ov (h₁.trans h₂) v := fun hu hw => by
    rw [placesOver_trans h₁ h₂]; exact Finset.mem_biUnion.2 ⟨_, hu, hw⟩
  have H1 : ∀ u ∈ ov h₁ v, ∃ e₁, IsSplitCompletionIso (incl h₁) v u e₁ := fun u hu => by
    obtain ⟨w, hw⟩ := BaseChangeAndInduction.placesOver_nonempty h₂ u
    obtain ⟨e, he, -⟩ := hp w (mem hu hw)
    obtain ⟨e₁, h, -⟩ := spl_factor h₁ h₂ (BaseChangeAndInduction.mem_placesOver₆.1 hu) (BaseChangeAndInduction.mem_placesOver₆.1 hw) he
    exact ⟨e₁, h⟩
  have H2 : ∀ u ∈ ov h₁ v, ∀ w ∈ ov h₂ u, ∃ e₂, IsSplitCompletionIso (incl h₂) u w e₂ ∧
      ∀ c, pp (incl h₁) v u (pull e₂.toRingHom c) = p w c := fun u hu w hw => by
    obtain ⟨e, he, hpw⟩ := hp w (mem hu hw)
    obtain ⟨e₁, a1, a2⟩ := spl_factor h₁ h₂ (BaseChangeAndInduction.mem_placesOver₆.1 hu) (BaseChangeAndInduction.mem_placesOver₆.1 hw) he
    refine ⟨_, a2, fun c => ?_⟩
    rw [localPullback_eq_pull_of_split a1, hpw, BaseChangeAndInduction.pull_pull]
    congr 1
    refine RingHom.ext fun x => ?_
    simp
  rw [x₁ v (pp (incl h₁) v) (fun u hu => let ⟨e₁, h⟩ := H1 u hu; ⟨e₁, h, localPullback_eq_pull_of_split h⟩), placesOver_trans h₁ h₂,
    Finset.sum_biUnion fun a _ b _ hab => BaseChangeAndInduction.Ai.disjoint_ov_of_ne h₂ a b hab]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [x₂ u (pp (incl h₂) u) (fun w hw => let ⟨e₂, h, _⟩ := H2 u hu w hw; ⟨e₂, h, localPullback_eq_pull_of_split h⟩), map_fs]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨e₂, h, hc⟩ := H2 u hu w hw
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun c _ => ?_
  simp only [Function.comp_apply, localPullback_eq_pull_of_split h, hc c]
theorem cuspidalSupport_add {k : Fld} [NumberField k] (X Y : Isob k) (v : AutomorphicTensorProduct.Pl k) : isobaricSupport (X + Y) v = isobaricSupport X v + isobaricSupport Y v := by
  simp [isobaricSupport, Multiset.add_bind]
theorem compatible_with_add {h : k₁ ≤ k₂} {B₁ B₂ : Isob k₂} (a₁ : HasAutomorphicInduction h B₁) (a₂ : HasAutomorphicInduction h B₂) : HasAutomorphicInduction h (B₁ + B₂) := by
  obtain ⟨A₁, u₁, w₁, x₁⟩ := a₁
  obtain ⟨A₂, u₂, w₂, x₂⟩ := a₂
  refine ⟨A₁ + A₂, fun π hπ => (Multiset.mem_add.1 hπ).elim (u₁ π) (u₂ π),
    ((BaseChangeAndInduction.Main.wOps k₁ k₂ h A₁ A₂ B₁ B₂).1 w₁).1 w₂, fun v p hp => ?_⟩
  rw [cuspidalSupport_add, x₁ v p hp, x₂ v p hp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by rw [cuspidalSupport_add, Multiset.map_add]
theorem hasAutomorphicInduction_zero (h : k₁ ≤ k₂) : HasAutomorphicInduction h (0 : Isob k₂) := by
  refine ⟨0, fun π hπ => absurd hπ (Multiset.notMem_zero _), isWeakInduction_iff_eulerPoly.2 (Eventually.of_forall fun v => ?_), fun v p _ => ?_⟩
  · simp [satI, eulerPolynomial₂]
  · simp [isobaricSupport]
theorem hasAutomorphicInduction_of_unitary₂ {h : k₁ ≤ k₂} (H : ∀ b : CF k₂, b.f.Unitary → HasAutomorphicInduction h {b}) (B : Isob k₂) (uB : AutomorphicTensorProduct.Unit B) : HasAutomorphicInduction h B := by
  induction B using Multiset.induction_on with
  | empty => exact hasAutomorphicInduction_zero h
  | cons a s ih =>
    rw [← Multiset.singleton_add]
    exact compatible_with_add (H a (uB a (Multiset.mem_cons_self _ _))) (ih fun π hπ => uB π (Multiset.mem_cons_of_mem hπ))
end
theorem ai4 (h : AIq) : BiquadraticInduction := by
  intro F _ Q hF B uB
  obtain ⟨A₁, u₁, w₁, x₁⟩ := hasAutomorphicInduction_of_unitary₂ (fun b hb => h Q.E Q.k _ _ _ Q.C₂ (Or.inr inferInstance) b hb) B uB
  obtain ⟨A₂, u₂, w₂, x₂⟩ := hasAutomorphicInduction_of_unitary₂ (fun b hb => h F Q.E _ _ _ Q.C₁ hF b hb) A₁ u₁
  exact ⟨A₂, u₂, isWeakInduction_trans w₂ w₁, ex_tr x₂ x₁⟩
end TotallyRealFunctoriality
end
end
