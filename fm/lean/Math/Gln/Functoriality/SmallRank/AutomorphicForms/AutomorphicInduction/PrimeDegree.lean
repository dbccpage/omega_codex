import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.FunctionalEquation
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.QuadraticSteps
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.GL2
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalCharacters
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.PrimeDegreeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TwS IsNiceForAllTwists ConverseTheoremSupercuspidalTwists GoodAt ArchFE TpA hp_group functional_equation_regrouped_over_base ks)
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s₀ : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem nice_o (C : CycExt k k' d s₀ σ η) (hd : d.Prime) (b : CF k') (hb : b.f.Unitary) {n : ℕ} (hn0 : 0 < n)
    (hcop : n.Coprime d) (hlt : b.rk < n) (h1 : CyclicInductionLocalCompatibility) (h3 : CyclicInductionMonomialFactors) (S : Finset (AutomorphicTensorProduct.Pl k))
    (hS : ∀ v ∉ S, GoodAt C.le b v) (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n)
    (φ : CD S (n + 1)) (hφ : ∀ v, φ.D v = Ai.Dat C.le η d b v) {𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ)} {α : ℝ} {C₀ : ℂ}
    (hα0 : 0 ≤ α) (hα : α < 1 / 2) (hC₀ : C₀ ≠ 0)
    (hlift : ∀ (ρ : Cusp k (Fin n)) l, TwS S t ρ l → TpA ρ ∧ ∃ T : Cusp k' (Fin n), T.Unitary ∧
      WBC C.le {cf ρ hn0} {cf T hn0} ∧ IsExactAtSplitPlaces C.le {cf ρ hn0} {cf T hn0})
    (harch : ∀ (ρ : Cusp k (Fin n)) T c x y, IsCyclicBaseChangePair C.le η d hn0 ρ T c → TpA ρ → RankinSelbergTheory.Gam T b.f x y → ∃ g, ArchFE 𝒲 ρ α g ∧
      ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt g s ∧ (∏ᶠ v, c v) ^ b.rk * x s = C₀ * g s * y s) :
    IsNiceForAllTwists t φ 𝒲 2 := by
  have hM := fun u => h3 k k' d s₀ σ η C hd b n hn0 u (t u) hb hcop hlt
  choose C₁ f hC₁ hM using hM
  refine ⟨C₀ * ∏ u ∈ S, C₁ u, f, mul_ne_zero hC₀ (Finset.prod_ne_zero_iff.2 fun u _ => hC₁ u), ?_⟩
  rintro ρ l hTw
  have hρ := hTw.1
  have hin := hTw.2
  obtain ⟨htp, T, hT, hw, hx⟩ := hlift ρ l hTw
  obtain ⟨c, c0, c1, cl', cg⟩ := BaseChangeAndInduction.g1B BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.p1 k k' d s₀ σ η C hd
    (cf ρ hn0) (cf T hn0) hρ hT hw
  have uh1 : UH (Hecke.one k) := (Hecke.unitary_iff _).1 BaseChangeAndInduction.Ar.one_unitary
  have hGB : IsCyclicBaseChangePair C.le η d hn0 ρ T c :=
    ⟨hρ, hT, hw, hx, c0, c1, cl', fun x y x' y' a b' => cg (Hecke.one k) x y x' y' uh1 a b'⟩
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
  have hloc := fun v (hv : v ∉ S) => h1 k k' d s₀ σ η C hd b n hn0 ρ T c hb hGB PK PdK εK J v (hS v hv) (P v) (Pd v) (ε v)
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
theorem one_sol (hc : ConverseTheoremSupercuspidalTwists) (h1 : CyclicInductionLocalCompatibility) (h3 : CyclicInductionMonomialFactors) (h5 : CyclicInductionLocalIrreducibility) (C : CycExt k k' d s₀ σ η) (hd : d.Prime) (b : CF k')
    (hb : b.f.Unitary) {n : ℕ} (hn : n + 1 = d * b.rk) (hn2 : 2 ≤ n) (hcop : n.Coprime d) (hlt : b.rk < n)
    (h4 : ArchAt C.le η d) (S₀ : Finset (AutomorphicTensorProduct.Pl k)) (hS₀ : S₀.Nonempty)
    (hlift : ∀ (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n) (hn0 : 0 < n) (ρ : Cusp k (Fin n)) l, TwS S₀ t ρ l → TpA ρ ∧
      ∃ T : Cusp k' (Fin n), T.Unitary ∧ WBC C.le {cf ρ hn0} {cf T hn0} ∧ IsExactAtSplitPlaces C.le {cf ρ hn0} {cf T hn0}) :
    ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction C.le {b} A ∧
      (∀ᶠ v in cofinite, satI A v = (Ai.InductionDatumUnramifiedExponents C.le η d b v).map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z))) ∧
      ∀ v, v ∉ S₀ → SplitIn C.le v → ∀ p : ∀ w, Cl (ptV k' w) → Cl (ptV k v),
        (∀ w ∈ ov C.le v, ∃ e, IsSplitCompletionIso (incl C.le) v w e ∧ p w = pull e.toRingHom) →
        isobaricSupport A v = ∑ w ∈ ov C.le v, (isobaricSupport {b} w).map (p w) := by
  have glob := BaseChangeAndInduction.Main.glob
  have hn0 : 0 < n := by omega
  obtain ⟨ω, 𝒲, α, C₀, uω, fw, hα0, hα, hC₀, hcc, harch⟩ := h4 b n hn0 hb hn
  have tn : ∀ u : AutomorphicTensorProduct.Pl k, Nonempty (SimpleTraceFormula.SimpleSupercuspidalType u n) := fun u => by
    obtain ⟨t, -⟩ := Ai.SimpleSupercuspidalChoice.exists_cuspidal_class_of_simpleSupercuspidalType SimpleTraceFormula.simpleSupercuspidal_types k u hn0
    exact ⟨t⟩
  have t := fun u => (tn u).some
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hae⟩ := glob k' b.rk b.f (Classical.arbitrary _) b.2
  have hgood : ∀ᶠ v in cofinite, GoodAt C.le b v := (BaseChangeAndInduction.eventually_iff_forall_placesOver.1 hae).mono fun v h => Or.inr h
  have hfin := Filter.eventually_cofinite.1 hgood
  set S : Finset (AutomorphicTensorProduct.Pl k) := S₀ ∪ hfin.toFinset with hSd
  have hS : ∀ v ∉ S, GoodAt C.le b v := fun v hv => by
    by_contra h
    exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 h))
  have hsplit : ∀ v, v ∉ S₀ → SplitIn C.le v → v ∉ S := fun v h1' h2 hv => by
    rcases Finset.mem_union.1 hv with h | h
    · exact h1' h
    · exact (hfin.mem_toFinset.1 h) (Or.inl h2)
  let φ : CD S (n + 1) := ⟨fun v => Ai.Dat C.le η d b v, fun v hv =>
    have dd := Ai.dat_gen AutomorphicTensorProduct.places glob C hd b v (hS v hv)
    ⟨dd.1, dd.2.trans hn.symm⟩, Ai.dat_unr glob BaseChangeAndInduction.Main.exponentBounds_holds C hd b hb⟩
  have hsub : S₀ ⊆ S := Finset.subset_union_left
  obtain ⟨A, -, hA⟩ := hc k n S t φ ω 𝒲 2 hn2 (hS₀.mono hsub) uω
    (fun v hv => ⟨h5 k k' d s₀ σ η C hd b v hb (hS v hv), hcc v (hS v hv)⟩) fw
    (nice_o C hd b hb hn0 hcop hlt h1 h3 S hS t φ (fun _ => rfl) hα0 hα hC₀
      (fun ρ l hw => hlift t hn0 ρ l ⟨hw.1, fun u hu => hw.2 u (hsub hu)⟩) harch)
  have hw := Ai.isWeakInduction_of_datum AutomorphicTensorProduct.places glob C hd b A S hA
  have hub : AutomorphicTensorProduct.Unit {b} := fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact hb
  exact ⟨A, (BaseChangeAndInduction.Main.uniW k k' d s₀ σ η C hd A {b}).2 hub hw, hw,
    (Ai.out_sat AutomorphicTensorProduct.places glob C hd b A S hA).mono fun v h => h.1,
    fun v h1' h2 p hp => Ai.out_ex glob C hd b A S hA v (hsplit v h1' h2) h2 p hp⟩
end
end UnitaryConverseTheorem.SolubleBaseChangeInduction.PrimeDegreeInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TwS ConverseTheoremSupercuspidalTwists GoodAt TpA)
namespace PrimeDegreeInduction
section
variable {E k k' M : Fld} [NumberField E] [NumberField k] [NumberField k'] [NumberField M]
theorem spl_dn (hE : E ≤ k) (h : k ≤ k') (h' : k' ≤ M) (hEM : E ≤ M) {p : AutomorphicTensorProduct.Pl E} (hp : SplitIn hEM p) {v : AutomorphicTensorProduct.Pl k}
    (hv : und hE v = p) : SplitIn h v := by
  refine (BaseChangeAndInduction.Q.splitIn_iff h v).2 fun P hP e => ?_
  have := hP
  have e' : P.under (𝓞 E) = p.asIdeal := by rw [← hv]; exact TotallyRealFunctoriality.QuadraticStepLifting.under_tr hE e
  have := (BaseChangeAndInduction.Q.splitIn_iff hEM p).1 hp P hP e'
  exact (inf_le_inf_left _ (Gal_anti hE)).trans (this.trans (Gal_anti h'))
theorem spl_up (h' : k' ≤ M) (hEk : E ≤ k') (hEM : E ≤ M) {p : AutomorphicTensorProduct.Pl E} (hp : SplitIn hEM p) : SplitIn hEk p :=
  spl_dn (le_refl E) hEk h' hEM hp (AutomorphicTensorProduct.placeUnder_refl₃ p)
end
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s₀ : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem pair_sol (hc : ConverseTheoremSupercuspidalTwists) (hu : UPo) (h1 : CyclicInductionLocalCompatibility) (h3 : CyclicInductionMonomialFactors) (h5 : CyclicInductionLocalIrreducibility) (C : CycExt k k' d s₀ σ η) (hd : d.Prime)
    (hO : IsTotallyComplex k ∨ (d = 2 ∧ IsTotallyComplex k')) (b : CF k') (hb : b.f.Unitary) {n : ℕ} (hn : n + 1 = d * b.rk)
    (hn2 : 2 ≤ n) (hcop : n.Coprime d) (hlt : b.rk < n) (hor : IsTotallyComplex k ∨ Odd n) (h4 : ArchAt C.le η d)
    {N M : Fld} [NumberField N] [NumberField M] (hNM : N ≤ M) (hkM : k' ≤ M)
    (hN : ∀ p p' : AutomorphicTensorProduct.Pl Q0, p ≠ p' → SplitIn (rationals_le N) p → SplitIn (rationals_le N) p' → ∀ (n : ℕ) (ρ : Cusp k (Fin n)) t l, 2 ≤ n →
      IsTotallyComplex k ∨ Odd n → TwS (ov2 k p p') t ρ l → TpA ρ)
    {p p' : AutomorphicTensorProduct.Pl Q0} (hne : p ≠ p') (hp : SplitIn (rationals_le M) p) (hp' : SplitIn (rationals_le M) p') :
    ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction C.le {b} A ∧
      (∀ᶠ v in cofinite, satI A v = (Ai.InductionDatumUnramifiedExponents C.le η d b v).map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z))) ∧
      ∀ v, v ∉ ov2 k p p' → SplitIn C.le v → ∀ q : ∀ w, Cl (ptV k' w) → Cl (ptV k v),
        (∀ w ∈ ov C.le v, ∃ e, IsSplitCompletionIso (incl C.le) v w e ∧ q w = pull e.toRingHom) →
        isobaricSupport A v = ∑ w ∈ ov C.le v, (isobaricSupport {b} w).map (q w) := by
  obtain ⟨v, hv⟩ := BaseChangeAndInduction.placesOver_nonempty (rationals_le k) p
  obtain ⟨v', hv'⟩ := BaseChangeAndInduction.placesOver_nonempty (rationals_le k) p'
  have m1 : v ∈ ov2 k p p' := Finset.mem_union_left _ hv
  have m2 : v' ∈ ov2 k p p' := Finset.mem_union_right _ hv'
  have hvv : v ≠ v' := fun e => hne ((BaseChangeAndInduction.mem_placesOver₆.1 hv).symm.trans (by rw [e]; exact BaseChangeAndInduction.mem_placesOver₆.1 hv'))
  have s1 : SplitIn C.le v := spl_dn (rationals_le k) C.le hkM (rationals_le M) hp (BaseChangeAndInduction.mem_placesOver₆.1 hv)
  have s2 : SplitIn C.le v' := spl_dn (rationals_le k) C.le hkM (rationals_le M) hp' (BaseChangeAndInduction.mem_placesOver₆.1 hv')
  refine one_sol hc h1 h3 h5 C hd b hb hn hn2 hcop hlt h4 (ov2 k p p') ⟨v, m1⟩ fun t hn0 ρ l tw => ⟨?_, ?_⟩
  · exact hN p p' hne (spl_up hNM (rationals_le N) (rationals_le M) hp) (spl_up hNM (rationals_le N) (rationals_le M) hp') n ρ t l hn2 hor tw
  · obtain ⟨T, hT, hw, hx, -⟩ := hu k k' d s₀ σ η C hd hO n hn0 ρ v v' (t v) (t v') (l v) (l v') hor tw.1 hvv s1 s2
      (tw.2 v m1) (tw.2 v' m2)
    exact ⟨T, hT, hw, hx⟩
theorem arith {d r : ℕ} (hd : d.Prime) (hr : 0 < r) (h : ¬ (d = 2 ∧ r = 1)) {n : ℕ} (hn : n + 1 = d * r) :
    2 ≤ n ∧ n.Coprime d ∧ r < n := by
  have hd2 := hd.two_le
  have h3 : r + 2 ≤ d * r := by
    rcases Nat.lt_or_ge 2 d with h' | h'
    · nlinarith
    · have e : d = 2 := by omega
      subst e
      omega
  refine ⟨?_, ?_, by omega⟩
  · nlinarith
  · have hc : Nat.Coprime n (n + 1) := by simp
    exact (Nat.Coprime.coprime_dvd_right (Dvd.intro _ hn.symm) hc)
theorem odd_of {r n : ℕ} (hn : n + 1 = 2 * r) : Odd n := ⟨r - 1, by omega⟩
end
end PrimeDegreeInduction
open PrimeDegreeInduction
theorem automorphicInduction_primeDegree (hc : ConverseTheoremSupercuspidalTwists) (hu : UPo) (h1 : CyclicInductionLocalCompatibility) (h3 : CyclicInductionMonomialFactors) (h5 : CyclicInductionLocalIrreducibility) (h4c : ArchInductionComplex) (h4m : QuadraticArchimedeanCompatibility) : AIo := by
  intro k k' _ _ d s₀ σ η C hd hO ⟨N, _, hkN, hN⟩ b hb
  have tc' : d = 2 → IsTotallyComplex k' := fun e => by
    rcases hO with h | h
    · let _ := (incl C.le).toAlgebra
      exact CMBaseChange.isTotallyComplex_of_extension h
    · exact h.2
  by_cases hr : d = 2 ∧ b.rk = 1
  · obtain ⟨rfl, hr⟩ := hr
    exact BaseChangeAndInduction.Main.ai2 k k' s₀ σ η C (tc' rfl) b hr hb
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = d * b.rk := ⟨d * b.rk - 1, by
    have : 0 < d * b.rk := Nat.mul_pos hd.pos b.2
    omega⟩
  obtain ⟨hn2, hcop, hlt⟩ := arith hd b.2 hr hn
  have hor : IsTotallyComplex k ∨ Odd n := by
    rcases hO with h | ⟨rfl, -⟩
    · exact Or.inl h
    · exact Or.inr (odd_of hn)
  have h4 : ArchAt C.le η d := by
    by_cases tk : IsTotallyComplex k
    · exact h4c k k' d s₀ σ η C hd tk
    · have e : d = 2 := by
        rcases hO with h | h
        · exact absurd h tk
        · exact h.1
      exact h4m k k' d s₀ σ η C hd e (tc' e)
  set M : Fld := N ⊔ k' with hM
  have : NumberField M := LocalLanglandsCorrespondence.mr.nf_sup N k'
  have hNM : N ≤ M := le_sup_left
  have hkM : k' ≤ M := le_sup_right
  have hinf := BaseChangeAndInduction.splInf_le (rationals_le M)
  obtain ⟨p₁, m₁⟩ := hinf.nonempty
  obtain ⟨p₂, m₂, n₂⟩ := hinf.exists_notMem_finset {p₁}
  obtain ⟨p₃, m₃, n₃⟩ := hinf.exists_notMem_finset {p₁, p₂}
  obtain ⟨p₄, m₄, n₄⟩ := hinf.exists_notMem_finset {p₁, p₂, p₃}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n₂ n₃ n₄
  have sol := fun {p p'} => pair_sol (p := p) (p' := p') hc hu h1 h3 h5 C hd hO b hb hn hn2 hcop hlt hor h4 hNM hkM hN
  obtain ⟨A₁, uA₁, wA₁, sA₁, eA₁⟩ := sol (Ne.symm n₂) m₁ m₂
  obtain ⟨A₂, uA₂, -, sA₂, eA₂⟩ := sol (Ne.symm n₄.2.2) m₃ m₄
  have e : A₁ = A₂ := BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ k A₁ A₂ uA₁ uA₂ ((sA₁.and sA₂).mono fun v h => h.1.trans h.2.symm)
  refine ⟨A₁, uA₁, wA₁, fun v q hq => ?_⟩
  obtain ⟨w, hw⟩ := BaseChangeAndInduction.placesOver_nonempty C.le v
  obtain ⟨e', he', -⟩ := hq w hw
  have hs : SplitIn C.le v := BaseChangeAndInduction.splitIn_of_completionEquiv C hd he'
  have mem : ∀ {p p'}, v ∈ ov2 k p p' → und (rationals_le k) v = p ∨ und (rationals_le k) v = p' := fun h => by
    rcases Finset.mem_union.1 h with h | h
    · exact Or.inl (BaseChangeAndInduction.mem_placesOver₆.1 h)
    · exact Or.inr (BaseChangeAndInduction.mem_placesOver₆.1 h)
  by_cases h : v ∈ ov2 k p₁ p₂
  · have : v ∉ ov2 k p₃ p₄ := fun h' => by
      rcases mem h with a | a <;> rcases mem h' with c | c
      · exact n₃.1 (c.symm.trans a)
      · exact n₄.1 (c.symm.trans a)
      · exact n₃.2 (c.symm.trans a)
      · exact n₄.2.1 (c.symm.trans a)
    rw [e]; exact eA₂ v this hs q hq
  · exact eA₁ v h hs q hq
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
