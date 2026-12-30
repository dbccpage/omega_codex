import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.PrimeDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.MeromorphicStrip
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.WeakBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.StabilityStatements
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TwS GoodAt hp_group ks WhittakerFamily)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (IsCyclicBaseChangePair CyclicInductionLocalCompatibility CyclicInductionMonomialFactors CyclicInductionLocalIrreducibility UPo Q0 rationals_le ov2)
namespace AutomorphicInductionNiceness
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s₀ : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem le_trans' {a f g : ℂ → ℂ} (h1 : OrderLeInCriticalStrip a f) (h2 : OrderLeInCriticalStrip f g) : OrderLeInCriticalStrip a g := fun s x y => (h1 s x y).trans (h2 s x y)
theorem pi_id (h : k ≤ k') {S : Finset (AutomorphicTensorProduct.Pl k)} (F : Finset (AutomorphicTensorProduct.Pl k')) {εK : AutomorphicTensorProduct.Pl k' → ℂ → ℂ}
    {c C₁ : AutomorphicTensorProduct.Pl k → ℂ} {m : ℕ} {Y e : AutomorphicTensorProduct.Pl k → ℂ → ℂ}
    (hε : ∀ w ∉ F, ∀ s, εK w s = 1)
    (hc : ∀ v, c v ≠ 0) (hc1 : ∀ᶠ v in cofinite, c v = 1)
    (hS : ∀ v ∈ S, ∀ s, ∏ w ∈ ov h v, εK w s = c v ^ m * C₁ v * Y v s)
    (hL : ∀ v ∉ S, ∀ s, c v ^ m * e v s = ∏ w ∈ ov h v, εK w s) :
    (∏ᶠ v, c v) ≠ 0 ∧ ∀ t, ∏ᶠ w, εK w t =
      (∏ᶠ v, c v) ^ m * (∏ v ∈ S, C₁ v) * (∏ v ∈ S, Y v t) * ∏ᶠ v : {v // v ∉ S}, e v t := by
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
    BaseChangeAndInduction.Ai.fp_split h (fun w => εK w t) B hSB fun w hw => hε w (hFB w hw) t
  have e3 : ∀ t, ∏ w ∈ SK, εK w t = (∏ v ∈ S, c v) ^ m * (∏ v ∈ S, C₁ v) * ∏ v ∈ S, Y v t := fun t => by
    rw [hSK, Finset.prod_biUnion (fun v _ v' _ hv => BaseChangeAndInduction.Ai.disjoint_ov_of_ne h v v' hv), Finset.prod_congr rfl fun v hv => hS v hv t,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  refine ⟨hCc0, fun t => ?_⟩
  rw [e2, e3, e1, hCc', mul_pow]; ring
theorem functional_equation_regroup_places (h : k ≤ k') {S : Finset (AutomorphicTensorProduct.Pl k)} {f fd aa bb a a' : ℂ → ℂ} (F : Finset (AutomorphicTensorProduct.Pl k')) {εK : AutomorphicTensorProduct.Pl k' → ℂ → ℂ}
    {c C₁ : AutomorphicTensorProduct.Pl k → ℂ} {m : ℕ} {C₀ : ℂ} {Y e : AutomorphicTensorProduct.Pl k → ℂ → ℂ}
    (hbb : Differentiable ℂ bb) (hb0 : bb ≠ 0)
    (hFE : ∀ s, f s * bb s = aa s * (∏ᶠ w, εK w s) * fd (1 - s))
    (hε : ∀ w ∉ F, ∀ s, εK w s = 1)
    (hc : ∀ v, c v ≠ 0) (hc1 : ∀ᶠ v in cofinite, c v = 1)
    (hS : ∀ v ∈ S, ∀ s, ∏ w ∈ ov h v, εK w s = c v ^ m * C₁ v * Y v s)
    (hL : ∀ v ∉ S, ∀ s, c v ^ m * e v s = ∏ w ∈ ov h v, εK w s)
    (hA : MeromorphicEq (fun s => (∏ᶠ v, c v) ^ m * aa s * a' s) fun s => C₀ * a s * bb s) :
    MeromorphicEq (fun s => f s * a' s) fun s => (C₀ * ∏ u ∈ S, C₁ u) * (∏ u ∈ S, Y u s) * a s *
      (∏ᶠ v : {v // v ∉ S}, e v s) * fd (1 - s) := by
  obtain ⟨hc0, e4⟩ := pi_id h F hε hc hc1 hS hL
  have hA' : ∀ᶠ s in codiscrete ℂ, (∏ᶠ v, c v) ^ m * aa s * a' s = C₀ * a s * bb s := hA
  show ∀ᶠ s in codiscrete ℂ, _ = _
  filter_upwards [hA', TotallyRealFunctoriality.InductionCentralCharacter.nz_ev hbb hb0] with s h1 h2
  have a2 := hFE s
  rw [e4 s] at a2
  apply mul_right_cancel₀ (mul_ne_zero h2 (pow_ne_zero m hc0))
  linear_combination ((∏ᶠ v, c v) ^ m * a' s) * a2 + ((∏ᶠ v, c v) ^ m * (∏ v ∈ S, C₁ v) * (∏ v ∈ S, Y v s) *
    (∏ᶠ v : {v // v ∉ S}, e v s) * fd (1 - s)) * h1
theorem nice_x (C : CycExt k k' d s₀ σ η) (hd : d.Prime) (b : CF k') (hb : b.f.Unitary) {n : ℕ} (hn0 : 0 < n)
    (hcop : n.Coprime d) (hlt : b.rk < n) (h1 : CyclicInductionLocalCompatibility) (h3 : CyclicInductionMonomialFactors) (hTZ : CriticalStripHolomorphy k') (S : Finset (AutomorphicTensorProduct.Pl k))
    (hS : ∀ v ∉ S, GoodAt C.le b v) (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n)
    (φ : CD S (n + 1)) (hφ : ∀ v, φ.D v = Ai.Dat C.le η d b v) {𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ)} {C₀ : ℂ}
    (hC₀ : C₀ ≠ 0)
    (hlift : ∀ (ρ : Cusp k (Fin n)) l, TwS S t ρ l → ∃ T : Cusp k' (Fin n), T.Unitary ∧
      WBC C.le {cf ρ hn0} {cf T hn0} ∧ IsExactAtSplitPlaces C.le {cf ρ hn0} {cf T hn0})
    (harch : ∀ (ρ : Cusp k (Fin n)) T c x y, IsCyclicBaseChangePair C.le η d hn0 ρ T c → RankinSelbergTheory.Gam T b.f x y → ∃ a a', ArchEntireContinuation 𝒲 ρ a a' ∧ IAb a a' ∧
      OrderLeInCriticalStrip a (invArchRankinSelbergL T b.f) ∧ MeromorphicEq (fun s => (∏ᶠ v, c v) ^ b.rk * x s * a' s) fun s => C₀ * a s * y s) :
    NiceX t φ 𝒲 2 := by
  have hM := fun u => h3 k k' d s₀ σ η C hd b n hn0 u (t u) hb hcop hlt
  choose C₁ f hC₁ hM using hM
  refine ⟨C₀ * ∏ u ∈ S, C₁ u, f, mul_ne_zero hC₀ (Finset.prod_ne_zero_iff.2 fun u _ => hC₁ u), ?_⟩
  rintro ρ l hTw
  have hρ := hTw.1
  have hin := hTw.2
  obtain ⟨T, hT, hw, hx⟩ := hlift ρ l hTw
  obtain ⟨c, c0, c1, cl', cg⟩ := BaseChangeAndInduction.g1B BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.p1 k k' d s₀ σ η C hd
    (cf ρ hn0) (cf T hn0) hρ hT hw
  have uh1 : UH (Hecke.one k) := (Hecke.unitary_iff _).1 BaseChangeAndInduction.Ar.one_unitary
  have hGB : IsCyclicBaseChangePair C.le η d hn0 ρ T c :=
    ⟨hρ, hT, hw, hx, c0, c1, cl', fun x y x' y' a b' => cg (Hecke.one k) x y x' y' uh1 a b'⟩
  obtain ⟨aa, bb, hab⟩ := RankinSelbergTheory.Main.fe k' n b.rk T b.f hn0 b.2 hT hb
  have hG : RankinSelbergTheory.Gam T b.f aa bb := hab T b.f hT hb (RankinSelbergTheory.WhittakerModels.same_self T) (RankinSelbergTheory.WhittakerModels.same_self b.f)
  obtain ⟨PK, PdK, εK, J⟩ := Ai.localFactors_ex' BaseChangeAndInduction.Main.glob T b.f hn0 b.2
  obtain ⟨E, Ed, F, d1, p1, d2, p2, hprod, fe, hF, hc⟩ := ks hn0 b.2 hlt.ne' hT hb hG J
  obtain ⟨a, a', hA, hI, hLe, hEq⟩ := harch ρ T c aa bb hGB hG
  have hmono := fun u (hu' : u ∈ S) => hM u ρ T c (l u) hGB (hin u hu') PK PdK εK J
  obtain ⟨-, hbd, -, hb0, -⟩ := hG
  have hPK : ∀ w, und C.le w ∈ S → PK w = 1 ∧ PdK w = 1 := fun w hw' =>
    (hmono _ hw').1 w (BaseChangeAndInduction.mem_placesOver₆.2 rfl)
  have hLf : RankinSelbergTheory.HasEulerProductFarRight PK 1 E := ⟨2, fun s hs => ⟨E s, (hprod s hs.le).1, by simp⟩⟩
  refine ⟨a, a', E, Ed, hA, hI, le_trans' hLe (hTZ n b.rk T b.f PK PdK εK E hlt b.2 hT hb J d1 hLf), d1, p1, d2, p2,
    fun P Pd ε hl => ?_⟩
  have hloc := fun v (hv : v ∉ S) => h1 k k' d s₀ σ η C hd b n hn0 ρ T c hb hGB PK PdK εK J v (hS v hv) (P v) (Pd v) (ε v)
    (fun a ha => hl v hv a (by rw [hφ]; exact ha))
  refine ⟨fun s hs => ⟨?_, ?_⟩, ?_⟩
  · refine hp_group C.le (fun w hw' => (hPK w hw').1) (hprod s hs).1 fun v => ?_
    rw [hφ, (hloc v.1 v.2 s).1]
  · refine hp_group C.le (fun w hw' => (hPK w hw').2) (hprod s hs).2 fun v => ?_
    rw [hφ, (hloc v.1 v.2 s).2.1]
  · refine functional_equation_regroup_places C.le (m := b.rk) (C₀ := C₀) (C₁ := C₁) (c := c) (Y := fun u s => (l u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u)
      (e := fun v s => ((φ.D v).map fun a => ε v a s).prod) F hbd hb0 (fun s => ?_) hF c0 c1 ?_ ?_ hEq
    · have := fe (1 - s)
      simpa using this
    · intro v hv s
      exact (hmono v hv).2 s
    · intro v hv s
      rw [hφ]
      exact (hloc v hv s).2.2
end
end AutomorphicInductionNiceness
end CyclicBaseChange.C
end
end
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TwS GoodAt WhittakerFamily)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (IsCyclicBaseChangePair CyclicInductionLocalCompatibility CyclicInductionMonomialFactors CyclicInductionLocalIrreducibility UPo Q0 rationals_le ov2 AllAutomorphicInduction)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.PrimeDegreeInduction (spl_dn spl_up arith odd_of)
namespace AutomorphicInductionNiceness
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s₀ : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem one_sol (hc : ConverseTheoremEntire) (h1 : CyclicInductionLocalCompatibility) (h3 : CyclicInductionMonomialFactors) (h5 : CyclicInductionLocalIrreducibility) (C : CycExt k k' d s₀ σ η) (hd : d.Prime) (b : CF k')
    (hb : b.f.Unitary) {n : ℕ} (hn : n + 1 = d * b.rk) (hn2 : 2 ≤ n) (hcop : n.Coprime d) (hlt : b.rk < n)
    (h4 : ArchAtX C.le η d) (hTZ : CriticalStripHolomorphy k') (S₀ : Finset (AutomorphicTensorProduct.Pl k)) (hS₀ : S₀.Nonempty)
    (hlift : ∀ (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n) (hn0 : 0 < n) (ρ : Cusp k (Fin n)) l, TwS S₀ t ρ l →
      ∃ T : Cusp k' (Fin n), T.Unitary ∧ WBC C.le {cf ρ hn0} {cf T hn0} ∧ IsExactAtSplitPlaces C.le {cf ρ hn0} {cf T hn0}) :
    ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction C.le {b} A ∧
      (∀ᶠ v in cofinite, satI A v = (Ai.InductionDatumUnramifiedExponents C.le η d b v).map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z))) ∧
      ∀ v, v ∉ S₀ → SplitIn C.le v → ∀ p : ∀ w, Cl (ptV k' w) → Cl (ptV k v),
        (∀ w ∈ ov C.le v, ∃ e, IsSplitCompletionIso (incl C.le) v w e ∧ p w = pull e.toRingHom) →
        isobaricSupport A v = ∑ w ∈ ov C.le v, (isobaricSupport {b} w).map (p w) := by
  have glob := BaseChangeAndInduction.Main.glob
  have hn0 : 0 < n := by omega
  obtain ⟨ω, 𝒲, C₀, uω, fw, hC₀, hcc, harch⟩ := h4 b n hn0 hb hn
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
    (nice_x C hd b hb hn0 hcop hlt h1 h3 hTZ S hS t φ (fun _ => rfl) hC₀
      (fun ρ l hw => hlift t hn0 ρ l ⟨hw.1, fun u hu => hw.2 u (hsub hu)⟩) harch)
  have hw := Ai.isWeakInduction_of_datum AutomorphicTensorProduct.places glob C hd b A S hA
  have hub : AutomorphicTensorProduct.Unit {b} := fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact hb
  exact ⟨A, (BaseChangeAndInduction.Main.uniW k k' d s₀ σ η C hd A {b}).2 hub hw, hw,
    (Ai.out_sat AutomorphicTensorProduct.places glob C hd b A S hA).mono fun v h => h.1,
    fun v h1' h2 p hp => Ai.out_ex glob C hd b A S hA v (hsplit v h1' h2) h2 p hp⟩
theorem pair_sol (hc : ConverseTheoremEntire) (hu : UPo) (h1 : CyclicInductionLocalCompatibility) (h3 : CyclicInductionMonomialFactors) (h5 : CyclicInductionLocalIrreducibility) (C : CycExt k k' d s₀ σ η) (hd : d.Prime)
    (hO : IsTotallyComplex k ∨ (d = 2 ∧ IsTotallyComplex k')) (b : CF k') (hb : b.f.Unitary) {n : ℕ} (hn : n + 1 = d * b.rk)
    (hn2 : 2 ≤ n) (hcop : n.Coprime d) (hlt : b.rk < n) (hor : IsTotallyComplex k ∨ Odd n) (h4 : ArchAtX C.le η d)
    (hTZ : CriticalStripHolomorphy k') {p p' : AutomorphicTensorProduct.Pl Q0} (hne : p ≠ p') (hp : SplitIn (rationals_le k') p) (hp' : SplitIn (rationals_le k') p') :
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
  have s1 : SplitIn C.le v := spl_dn (rationals_le k) C.le (le_refl k') (rationals_le k') hp (BaseChangeAndInduction.mem_placesOver₆.1 hv)
  have s2 : SplitIn C.le v' := spl_dn (rationals_le k) C.le (le_refl k') (rationals_le k') hp' (BaseChangeAndInduction.mem_placesOver₆.1 hv')
  refine one_sol hc h1 h3 h5 C hd b hb hn hn2 hcop hlt h4 hTZ (ov2 k p p') ⟨v, m1⟩ fun t hn0 ρ l tw => ?_
  obtain ⟨T, hT, hw, hx, -⟩ := hu k k' d s₀ σ η C hd hO n hn0 ρ v v' (t v) (t v') (l v) (l v') hor tw.1 hvv s1 s2
    (tw.2 v m1) (tw.2 v' m2)
  exact ⟨T, hT, hw, hx⟩
end
end AutomorphicInductionNiceness
end CyclicBaseChange.C
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TwS WhittakerFamily GoodAt IsExactInductionWithConstants SplitPlacesInExtension G1g BaseChangeLocalFactors)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (IsSplitOrSphericalAt DwI AllAutomorphicInduction)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.EA
namespace AutomorphicInductionNiceness
theorem dprod {ι : Type*} (M : Multiset ι) (g : ι → ℂ → ℂ) (h : ∀ i, Differentiable ℂ (g i)) :
    Differentiable ℂ fun s => (M.map fun i => g i s).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h a).mul ih
theorem differentiable_invLComplex (φ ψ : Multiset (ℤ × ℂ)) : Differentiable ℂ (iLC φ ψ) := by
  have e : iLC φ ψ = fun s => (φ.map fun x => (ψ.map fun y => RankinSelbergTheory.iC (x.1 + y.1) (s + (x.2 + y.2))).prod).prod :=
    funext fun s => by rw [iLC, Multiset.prod_bind]
  rw [e]
  exact dprod φ _ fun x => dprod ψ _ fun y => (RankinSelbergTheory.E5.differentiable_iC _).comp (differentiable_id.add_const _)
theorem differentiable_invLReal (φ ψ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Differentiable ℂ (iLR φ ψ) := (laws_real.diff_L _).1
theorem differentiable_invArchRankinSelbergL {K : Type} [Field K] [NumberField K] {n m : ℕ} (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) :
    Differentiable ℂ (invArchRankinSelbergL π π') :=
  (Differentiable.fun_finsetProd fun w _ => differentiable_invLReal _ _).mul (Differentiable.fun_finsetProd fun w _ => differentiable_invLComplex _ _)
theorem le_mul {a b f g : ℂ → ℂ} (da : Differentiable ℂ a) (db : Differentiable ℂ b) (df : Differentiable ℂ f)
    (dg : Differentiable ℂ g) (h1 : OrderLeInCriticalStrip a f) (h2 : OrderLeInCriticalStrip b g) : OrderLeInCriticalStrip (fun s => a s * b s) fun s => f s * g s := fun s x y => by
  show analyticOrderAt (a * b) s ≤ analyticOrderAt (f * g) s
  rw [analyticOrderAt_mul (da.analyticAt s) (db.analyticAt s), analyticOrderAt_mul (df.analyticAt s) (dg.analyticAt s)]
  exact add_le_add (h1 s x y) (h2 s x y)
section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem rk_ge (h1 : SplitPlacesInExtension) {n : ℕ} (hn : 0 < n) {h : k ≤ k'} {ρ : Cusp k' (Fin n)} {X : Isob k}
    (Ex : ExactInductionAtSplit h {cf ρ hn} X) {v : AutomorphicTensorProduct.Pl k} (hsp : SplitIn h v)
    (hcu : ∀ w ∈ ov h v, Cu (localComponentClass ρ w)) : ∀ σ ∈ X, n ≤ σ.rk := by
  intro σ hσ
  have hsE : ∀ w ∈ ov h v, ∃ e, IsSplitCompletionIso (incl h) v w e := fun w hw => ((h1 k k' h).2.1 v hsp w (BaseChangeAndInduction.mem_placesOver₆.1 hw)).2
  have e := Ex v (TotallyRealFunctoriality.pp (incl h) v) fun w hw => by
    obtain ⟨e, he⟩ := hsE w hw
    exact ⟨e, he, TotallyRealFunctoriality.localPullback_eq_pull_of_split he⟩
  have p0 : 0 < dm (localComponentClass σ.f v) := BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent_pos σ v
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (supp_ne_zero p0)
  have hbX : b ∈ isobaricSupport X v := Multiset.mem_bind.2 ⟨σ, hσ, hb⟩
  rw [e] at hbX
  obtain ⟨w, hw, hbw⟩ := Multiset.mem_sum.1 hbX
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hbw
  have hcc : c = localComponentClass ρ w := by
    have : c ∈ supp (localComponentClass ρ w) := by simpa [isobaricSupport] using hc
    rw [(hcu w hw).supp] at this
    exact Multiset.mem_singleton.1 this
  obtain ⟨e', he'⟩ := hsE w hw
  have hT : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e' := splE_incl he' (TotallyRealFunctoriality.NonGaloisBaseChange.residueDegree_eq_one_of_splitIso he')
  have hd : dm (TotallyRealFunctoriality.pp (incl h) v w c) = n := by
    rw [TotallyRealFunctoriality.localPullback_eq_pull_of_split he', rank_pull_class hT, hcc]
    exact BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent ρ w
  have hs := (LocalHarmonicAnalysis.LinkedSegments.ex_supp p0).2
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent σ.f v] at hs
  rw [hs, ← hd]
  exact Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem dm hb)
theorem ksZ (hZ : CriticalStripHolomorphy k) (M : Multiset (CF k × CF k)) (x y : CF k × CF k → ℂ → ℂ) (P Pd : CF k × CF k → AutomorphicTensorProduct.Pl k → Polynomial ℂ)
    (ε : CF k × CF k → AutomorphicTensorProduct.Pl k → ℂ → ℂ) :
    (∀ p ∈ M, p.1.f.Unitary ∧ p.2.f.Unitary ∧ p.2.rk < p.1.rk ∧ RankinSelbergTheory.Gam p.1.f p.2.f (x p) (y p) ∧
      RankinSelbergTheory.AreFiniteLocalFactors p.1.f p.2.f (P p) (Pd p) (ε p)) →
    ∃ (f fd : ℂ → ℂ) (F₀ : Finset (AutomorphicTensorProduct.Pl k)), Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ Differentiable ℂ fd ∧ RankinSelbergTheory.Poly fd ∧
      (∀ s : ℂ, 2 ≤ s.re → HasProd (fun u => (evq u ((M.map fun p => P p u).prod) s)⁻¹) (f s) ∧
        HasProd (fun u => (evq u ((M.map fun p => Pd p u).prod) s)⁻¹) (fd s)) ∧
      (∀ᶠ s in codiscrete ℂ, f s = (M.map fun p => x p s / y p s).prod *
        (∏ᶠ u, (M.map fun p => ε p u s).prod) * fd (1 - s)) ∧
      (∀ u ∉ F₀, ∀ s, (M.map fun p => ε p u s).prod = 1) ∧
      OrderLeInCriticalStrip (fun s => (M.map fun p => invArchRankinSelbergL p.1.f p.2.f s).prod) f := by
  induction M using Multiset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => 1, fun _ => 1, ∅, differentiable_const _, fun a b => ⟨1, 0, fun s _ _ => by simp⟩,
      differentiable_const _, fun a b => ⟨1, 0, fun s _ _ => by simp⟩, fun s _ => ?_, .of_forall fun s => by simp,
      by simp, fun s _ _ => by simp⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, TotallyRealFunctoriality.NonGaloisBaseChange.evalResidueCardPow_one, inv_one]
    exact ⟨hasProd_one, hasProd_one⟩
  | cons p M ih =>
    intro H
    obtain ⟨u1, u2, hD, hg, hJ⟩ := H p (Multiset.mem_cons_self p M)
    obtain ⟨f', fd', F', a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih fun q hq => H q (Multiset.mem_cons_of_mem hq)
    obtain ⟨f, fd, b1, b2, b3, b4, b5, b6, fe⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.fe2 RankinSelbergTheory.Main.sha RankinSelbergTheory.Main.part RankinSelbergTheory.Main.ent RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds p.1.2 p.2.2
      u1 u2 hJ (fun t ⟨e, _⟩ => hD.ne' e) hg
    obtain ⟨F₁, hF, hc⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.eps_fin RankinSelbergTheory.Main.sha p.1.2 p.2.2 hJ
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hg.2.2.2.1
    have hy0 := (isMeromorphicNowhereLocallyZero_of_entire hg.2.1 hz).ne
    have hLf : RankinSelbergTheory.HasEulerProductFarRight (P p) 1 f := ⟨2, fun s hs => ⟨f s, b5 s (by linarith), by simp⟩⟩
    refine ⟨fun s => f s * f' s, fun s => fd s * fd' s, F₁ ∪ F', b1.mul a1, BaseChangeAndInduction.Cv.poly_mul b2 a2, b3.mul a3,
      BaseChangeAndInduction.Cv.poly_mul b4 a4, fun s hs => ?_, ?_, ?_, ?_⟩
    · obtain ⟨c1, c2⟩ := a5 s hs
      simp only [Multiset.map_cons, Multiset.prod_cons, TotallyRealFunctoriality.NonGaloisBaseChange.evalAtResiduePow_mul, mul_inv]
      exact ⟨(b5 s (by linarith)).mul c1, (b6 s (by linarith)).mul c2⟩
    · filter_upwards [a6, hy0] with s e1 e3
      have hf1 : (Function.mulSupport fun u => ε p u s).Finite := F₁.finite_toSet.subset fun u hu => by
        by_contra hc'
        exact hu (show ε p u s = 1 by rw [hF u (by simpa using hc')]; rfl)
      have hf2 : (Function.mulSupport fun u => (M.map fun q => ε q u s).prod).Finite :=
        F'.finite_toSet.subset fun u hu => by
          by_contra hc'
          exact hu (a7 u (by simpa using hc') _)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [finprod_mul_distrib hf1 hf2, e1]
      have e4 := fe (1 - s)
      rw [sub_sub_cancel] at e4
      have e5 : f s = x p s / y p s * (∏ᶠ u, ε p u s) * fd (1 - s) := by
        field_simp
        linear_combination e4
      rw [e5]; ring
    · intro u hu s
      have h1 : u ∉ F₁ := fun h' => hu (Finset.mem_union_left _ h')
      have h2 : u ∉ F' := fun h' => hu (Finset.mem_union_right _ h')
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [hF u h1, a7 u h2 s, mul_one]
      rfl
    · simp only [Multiset.map_cons, Multiset.prod_cons]
      exact le_mul (differentiable_invArchRankinSelbergL _ _) (dprod M _ fun q => differentiable_invArchRankinSelbergL _ _) b1 a1
        (hZ _ _ p.1.f p.2.f _ _ _ f hD p.2.2 u1 u2 hJ b1 hLf) a8
theorem functional_equation_over_extension_places (h : k ≤ k') {Sk : Finset (AutomorphicTensorProduct.Pl k)} {S' : Finset (AutomorphicTensorProduct.Pl k')} (hS' : ∀ w, w ∈ S' ↔ und h w ∈ Sk)
    {f fd G a a' : ℂ → ℂ} (F : Finset (AutomorphicTensorProduct.Pl k)) {εK : AutomorphicTensorProduct.Pl k → ℂ → ℂ} {c C₁ : AutomorphicTensorProduct.Pl k → ℂ} {m : ℕ} {C₀ : ℂ}
    {Y : AutomorphicTensorProduct.Pl k → ℂ → ℂ} {eW : AutomorphicTensorProduct.Pl k' → ℂ → ℂ} (da : Differentiable ℂ a') (a0 : a' ≠ 0)
    (hFE : ∀ᶠ s in codiscrete ℂ, f s = G s * (∏ᶠ u, εK u s) * fd (1 - s))
    (hε : ∀ u ∉ F, ∀ s, εK u s = 1)
    (hc : ∀ᶠ v in cofinite, c v = 1)
    (hG : MeromorphicEq G fun s => (∏ᶠ v, c v) ^ m * C₀ * (a s / a' s))
    (hS : ∀ v ∈ Sk, ∀ s, c v ^ m * εK v s = C₁ v * Y v s)
    (hL : ∀ v ∉ Sk, ∀ s, ∏ w ∈ ov h v, eW w s = c v ^ m * εK v s)
    (hW : {w | ∃ t, eW w t ≠ 1}.Finite) :
    MeromorphicEq (fun s => f s * a' s) fun s => (C₀ * ∏ u ∈ Sk, C₁ u) * (∏ u ∈ Sk, Y u s) * a s *
      (∏ᶠ w : {w // w ∉ S'}, eW w s) * fd (1 - s) := by
  have hcf : {v | c v ≠ 1}.Finite := Filter.eventually_cofinite.1 hc
  set B : Finset (AutomorphicTensorProduct.Pl k) := F ∪ Sk ∪ hcf.toFinset ∪ hW.toFinset.image (und h) with hB
  have hSB : Sk ⊆ B := fun u hu => by simp [hB, hu]
  have hFB : ∀ u, u ∉ B → u ∉ F := fun u hu hF => hu (by simp [hB, hF])
  have hCB : ∀ u, u ∉ B → c u = 1 := fun u hu => by
    by_contra hc'
    exact hu (by simp [hB, hc'])
  have hWB : ∀ w, und h w ∉ B → ∀ t, eW w t = 1 := fun w hw t => by
    by_contra hne
    exact hw (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hW.mem_toFinset.2 ⟨t, hne⟩)))
  have hSo : ∀ u ∉ Sk, ∀ w ∈ ov h u, w ∉ S' := fun u hu w hw hwS => hu (by rw [← BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact (hS' w).1 hwS)
  have e1 : ∀ t, ∏ᶠ w : {w // w ∉ S'}, eW w t = ∏ u ∈ B \ Sk, ∏ w ∈ ov h u, eW w t := by
    intro t
    have : (∏ᶠ w : {w // w ∉ S'}, eW w t) = ∏ᶠ w ∈ {w | w ∉ S'}, eW w t :=
      finprod_subtype_eq_finprod_cond (f := fun w => eW w t) (fun w => w ∉ S')
    rw [this, finprod_mem_eq_prod_of_subset (fun w => eW w t) (t := (B \ Sk).biUnion (ov h))]
    · rw [Finset.prod_biUnion (fun u _ u' _ hu => BaseChangeAndInduction.Ai.disjoint_ov_of_ne h u u' hu)]
    · rintro w ⟨hw2, hw1⟩
      simp only [Finset.coe_biUnion, Finset.coe_sdiff, Set.mem_iUnion, Finset.mem_coe, Set.mem_sdiff]
      have hwB : und h w ∈ B := by
        by_contra hB'
        exact hw1 (hWB w hB' t)
      exact ⟨und h w, ⟨hwB, fun hS'' => hw2 ((hS' w).2 hS'')⟩, BaseChangeAndInduction.mem_placesOver₆.2 rfl⟩
    · intro w hw
      simp only [Finset.coe_biUnion, Finset.coe_sdiff, Set.mem_iUnion, Finset.mem_coe, Set.mem_sdiff] at hw
      obtain ⟨u, ⟨-, hu⟩, hwu⟩ := hw
      exact hSo u hu w hwu
  have eC : ∏ᶠ v, c v = ∏ v ∈ B, c v := finprod_eq_prod_of_mulSupport_subset c fun v hv => by
    by_contra hvB
    exact hv (hCB v hvB)
  have eE : ∀ t, ∏ᶠ u, εK u t = ∏ u ∈ B, εK u t := fun t =>
    finprod_eq_prod_of_mulSupport_subset (fun u => εK u t) fun u hu => by
      by_contra hvB
      exact hu (hε u (hFB u hvB) t)
  have key : ∀ t, (∏ᶠ v, c v) ^ m * ∏ᶠ u, εK u t =
      (∏ u ∈ Sk, C₁ u) * (∏ u ∈ Sk, Y u t) * ∏ᶠ w : {w // w ∉ S'}, eW w t := by
    intro t
    rw [eC, eE, e1, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_sdiff hSB,
      Finset.prod_congr rfl fun u hu => hS u hu t, ← Finset.prod_mul_distrib,
      Finset.prod_congr (s₁ := B \ Sk) rfl fun u hu => hL u (Finset.mem_sdiff.1 hu).2 t, mul_comm]
  have hG' : ∀ᶠ s in codiscrete ℂ, G s = (∏ᶠ v, c v) ^ m * C₀ * (a s / a' s) := hG
  show ∀ᶠ s in codiscrete ℂ, _ = _
  filter_upwards [hFE, hG', TotallyRealFunctoriality.InductionCentralCharacter.nz_ev da a0] with s e2 e3 e5
  have k1 := key s
  rw [e2, e3]
  field_simp
  linear_combination (C₀ * a s * fd (1 - s)) * k1
end
end AutomorphicInductionNiceness
end CyclicBaseChange.C
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TwS WhittakerFamily GoodAt IsExactInductionWithConstants SplitPlacesInExtension G1g BaseChangeLocalFactors)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (IsSplitOrSphericalAt DwI AllAutomorphicInduction)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.EA
namespace AutomorphicInductionNiceness
section
variable {k k' : Fld} [NumberField k] [NumberField k']
set_option maxHeartbeats 1000000 in
theorem nice_induction_datum (hG : Glob) (hE : LocalExponentBounds) (h1 : SplitPlacesInExtension) (h2 : G1g) (h3 : BaseChangeLocalFactors) (hMD : DatumEulerProductMultipliable) (hZ : CriticalStripHolomorphy k) {h : k ≤ k'} (hAI : AllAutomorphicInduction h)
    {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) {n : ℕ} (hn : 0 < n) (hr : rank A = n + 1)
    {Sk : Finset (AutomorphicTensorProduct.Pl k)} {S' : Finset (AutomorphicTensorProduct.Pl k')} (hS' : ∀ w, w ∈ S' ↔ und h w ∈ Sk)
    (hGd : ∀ v ∉ Sk, IsSplitOrSphericalAt h A v) (t : ∀ w : AutomorphicTensorProduct.Pl k', SimpleTraceFormula.SimpleSupercuspidalType w n) (φ : CD S' (n + 1)) (hφ : ∀ w, φ.D w = DwI h A w)
    {𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k' (n + 1) → ℂ)} {C₀ : ℂ} (hC₀ : C₀ ≠ 0)
    (harch : ∀ (τ : Cusp k' (Fin n)) (X : Isob k) c G, IsExactInductionWithConstants h (cf τ hn) X c → IsIsobaricArchimedeanGamma X A G → ∃ a a', ArchEntireContinuation 𝒲 τ a a' ∧ IAb a a' ∧
      OrderLeInCriticalStrip a (fun s => (X.map fun σ => (A.map fun π => invArchRankinSelbergL σ.f π.f s).prod).prod) ∧
      MeromorphicEq G fun s => (∏ᶠ v, c v) ^ (n + 1) * C₀ * (a s / a' s))
    (hRk : ∀ ρ l, TwS S' t ρ l → ∀ X, ExactInductionAtSplit h {cf ρ hn} X → ∀ σ ∈ X, ∀ a ∈ A, a.rk < σ.rk)
    (C₁ : AutomorphicTensorProduct.Pl k → ℂ) (hC₁ : ∀ v ∈ Sk, C₁ v ≠ 0) (f : AutomorphicTensorProduct.Pl k' → ℤ)
    (hM : ∀ v ∈ Sk, ∀ (τ : Cusp k' (Fin n)) (X : Isob k) c (l : AutomorphicTensorProduct.Pl k' → ℂ), IsExactInductionWithConstants h (cf τ hn) X c →
      (∀ w ∈ ov h v, (t w).In (τ.loc w) (l w)) → ∀ (Q Qd : CF k → CF k → Polynomial ℂ) (ε : CF k → CF k → ℂ → ℂ),
      (∀ σ ∈ X, ∀ a ∈ A, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (σ.f.loc v) (a.f.loc v) (ψv v) (Q σ a) (Qd σ a) (ε σ a)) →
      (∀ σ ∈ X, ∀ a ∈ A, Q σ a = 1 ∧ Qd σ a = 1) ∧ ∀ s, c v ^ (n + 1) * (X.map fun σ => (A.map fun a => ε σ a s).prod).prod =
        C₁ v * ∏ w ∈ ov h v, (l w * (SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ f w) :
    NiceX t φ 𝒲 3 := by
  refine ⟨C₀ * ∏ u ∈ Sk, C₁ u, f, mul_ne_zero hC₀ (Finset.prod_ne_zero_iff.2 hC₁), fun ρ l hT => ?_⟩
  have uρ := hT.1
  obtain ⟨X, uX, WX, EX⟩ := hAI (cf ρ hn) uρ
  obtain ⟨c, I⟩ := h2 k k' h (cf ρ hn) X uρ uX WX EX
  have hRk' := hRk ρ l hT X EX
  have exG : ∀ p : CF k × CF k, ∃ x y, p.1.f.Unitary → p.2.f.Unitary → RankinSelbergTheory.Gam p.1.f p.2.f x y := fun p => by
    by_cases hσ : p.1.f.Unitary ∧ p.2.f.Unitary
    · obtain ⟨x, y, hxy⟩ := RankinSelbergTheory.Main.fe k p.1.rk p.2.rk p.1.f p.2.f p.1.2 p.2.2 hσ.1 hσ.2
      exact ⟨x, y, fun _ _ => hxy _ _ hσ.1 hσ.2 (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
    · exact ⟨0, 0, fun a b => absurd ⟨a, b⟩ hσ⟩
  choose x y hxy using exG
  have exJ := fun p : CF k × CF k => Ai.localFactors_ex' hG p.1.f p.2.f p.1.2 p.2.2
  choose Q Qd ε' hJ using exJ
  have memM : ∀ p ∈ X ×ˢ A, p.1 ∈ X ∧ p.2 ∈ A := fun p hp => Multiset.mem_product.1 hp
  obtain ⟨E, Ed, F₀, d1, p1, d2, p2, hprod, fe, hF, hLE⟩ := ksZ hZ (X ×ˢ A) x y Q Qd ε' fun p hp =>
    ⟨uX _ (memM p hp).1, uA _ (memM p hp).2, hRk' _ (memM p hp).1 _ (memM p hp).2,
      hxy p (uX _ (memM p hp).1) (uA _ (memM p hp).2), hJ p⟩
  have gI : IsIsobaricArchimedeanGamma X A fun s => ((X ×ˢ A).map fun p => x p s / y p s).prod :=
    ⟨fun σ a => x (σ, a), fun σ a => y (σ, a), fun π hπ π' hπ' => hxy (π, π') (uX π hπ) (uA π' hπ'),
      funext fun s => prod_pairs X A _⟩
  obtain ⟨a, a', hA, hIb, hLe, hgE⟩ := harch ρ X c _ I gI
  have hLe' : OrderLeInCriticalStrip a E := le_trans' hLe (by
    have e : (fun s => (X.map fun σ => (A.map fun π => invArchRankinSelbergL σ.f π.f s).prod).prod) =
        fun s => ((X ×ˢ A).map fun p => invArchRankinSelbergL p.1.f p.2.f s).prod :=
      funext fun s => (prod_pairs X A fun p => invArchRankinSelbergL p.1.f p.2.f s).symm
    rw [e]
    exact hLE)
  have hmono := fun v (hv : v ∈ Sk) => hM v hv ρ X c l I
    (fun w hw => hT.2 w ((hS' w).2 (by rw [BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact hv)))
    (fun σ a => Q (σ, a) v) (fun σ a => Qd (σ, a) v) (fun σ a => ε' (σ, a) v) (fun σ _ a _ => hJ (σ, a) v)
  have hPK : ∀ u ∈ Sk, ((X ×ˢ A).map fun p => Q p u).prod = 1 ∧ ((X ×ˢ A).map fun p => Qd p u).prod = 1 := fun u hu => by
    have H := (hmono u hu).1
    constructor
    · refine Multiset.prod_eq_one fun P hP => ?_
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hP
      exact (H p.1 (memM p hp).1 p.2 (memM p hp).2).1
    · refine Multiset.prod_eq_one fun P hP => ?_
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hP
      exact (H p.1 (memM p hp).1 p.2 (memM p hp).2).2
  refine ⟨a, a', E, Ed, hA, hIb, hLe', d1, p1, d2, p2, fun P Pd ε hl => ?_⟩
  have hSo : ∀ u ∉ Sk, ∀ w ∈ ov h u, w ∉ S' := fun u hu w hw hwS => hu (by rw [← BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact (hS' w).1 hwS)
  have hloc := fun u (hu : u ∉ Sk) s => loc_sum h3 I uA (hGd u hu) P Pd ε (fun p => Q p u) (fun p => Qd p u)
    (fun p => ε' p u) (fun w hw a ha d hd => hl w (hSo u hu w hw) d (by rw [hφ]; exact Multiset.mem_bind.2 ⟨a, ha, hd⟩))
    (fun σ _ a _ => hJ (σ, a) u) s
  have hmd := fun a (ha : a ∈ A) =>
    hMD k k' h a (cf ρ hn) (uA a ha) uρ S' (cuspidalConverseDatum hG hE h1 h a (uA a ha) S' fun w hw =>
      (hGd _ fun hu => hw ((hS' w).2 hu)).elim Or.inr fun q => Or.inl (q a ha)) (fun _ => rfl) P Pd ε
      fun w hw d hd => hl w hw d (by rw [hφ]; exact Multiset.mem_bind.2 ⟨a, ha, hd⟩)
  have hMul : ∀ s : ℂ, 3 ≤ s.re →
      Multipliable (fun w : {w // w ∉ S'} => ((φ.D w.1).map fun d => evq w.1 (P w.1 d) s).prod⁻¹) ∧
      Multipliable (fun w : {w // w ∉ S'} => ((φ.D w.1).map fun d => evq w.1 (Pd w.1 d) s).prod⁻¹) := fun s hs => by
    simp only [hφ]
    exact ⟨mult_bind h A (fun w d => evq w (P w d) s) fun a ha => ((hmd a ha).1 s hs).1,
      mult_bind h A (fun w d => evq w (Pd w d) s) fun a ha => ((hmd a ha).1 s hs).2⟩
  have hfin : {w | ∃ t, ((φ.D w).map fun d => ε w d t).prod ≠ 1}.Finite := by
    simp only [hφ]
    exact fin_bind h A ε fun a ha => (hmd a ha).2
  refine ⟨fun s hs => ⟨?_, ?_⟩, ?_⟩
  · have g0 := BaseChangeAndInduction.Ai.hasProd_compl Sk (x := fun u => (evq u (((X ×ˢ A).map fun p => Q p u).prod) s)⁻¹)
      (fun u hu => by rw [(hPK u hu).1]; simp [evq]) (hprod s (by linarith)).1
    rw [Finset.prod_eq_one (fun u hu => by rw [(hPK u hu).1]; simp [evq]), mul_one] at g0
    refine hasProd_fib h hS' (X := fun w => ((φ.D w).map fun d => evq w (P w d) s).prod⁻¹) (hMul s hs).1
      (y := fun u => (evq u (((X ×ˢ A).map fun p => Q p u).prod) s)⁻¹) (fun u hu => ?_) g0
    rw [Finset.prod_inv_distrib]
    simp only [hφ]
    rw [(hloc u hu s).1]
  · have g0 := BaseChangeAndInduction.Ai.hasProd_compl Sk (x := fun u => (evq u (((X ×ˢ A).map fun p => Qd p u).prod) s)⁻¹)
      (fun u hu => by rw [(hPK u hu).2]; simp [evq]) (hprod s (by linarith)).2
    rw [Finset.prod_eq_one (fun u hu => by rw [(hPK u hu).2]; simp [evq]), mul_one] at g0
    refine hasProd_fib h hS' (X := fun w => ((φ.D w).map fun d => evq w (Pd w d) s).prod⁻¹) (hMul s hs).2
      (y := fun u => (evq u (((X ×ˢ A).map fun p => Qd p u).prod) s)⁻¹) (fun u hu => ?_) g0
    rw [Finset.prod_inv_distrib]
    simp only [hφ]
    rw [(hloc u hu s).2.1]
  · have a0 : a' ≠ 0 := fun e => hIb.2.2.2 (-1 : ℂ) (by norm_num) (congrFun e _)
    have H := functional_equation_over_extension_places h hS' F₀ (m := n + 1) (C₀ := C₀) (C₁ := C₁) (c := c) (a := a) (a' := a')
      (Y := fun u s => ∏ w ∈ ov h u, (l w * (SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ f w)
      (eW := fun w s => ((φ.D w).map fun d => ε w d s).prod) hIb.2.1 a0 fe hF I.2.2.2.2.2.1 hgE
      (fun v hv s => by
        rw [prod_pairs X A fun p => ε' p v s]
        exact (hmono v hv).2 s)
      (fun v hv s => by
        simp only [hφ]
        rw [(hloc v hv s).2.2, hr]) hfin
    have eS : S' = Sk.biUnion (ov h) := by
      ext w
      rw [hS', Finset.mem_biUnion]
      exact ⟨fun q => ⟨_, q, BaseChangeAndInduction.mem_placesOver₆.2 rfl⟩, fun ⟨u, hu, e⟩ => by rw [BaseChangeAndInduction.mem_placesOver₆.1 e]; exact hu⟩
    have eP : ∀ s : ℂ, ∏ u ∈ S', (l u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u =
        ∏ u ∈ Sk, ∏ w ∈ ov h u, (l w * (SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ f w := fun s => by
      rw [eS, Finset.prod_biUnion fun u _ u' _ hu => BaseChangeAndInduction.Ai.disjoint_ov_of_ne h u u' hu]
    have H' : ∀ᶠ s in codiscrete ℂ, _ = _ := H
    show ∀ᶠ s in codiscrete ℂ, _ = _
    filter_upwards [H'] with s hs
    rw [hs, eP s]
end
end AutomorphicInductionNiceness
end CyclicBaseChange.C
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TwS WhittakerFamily GoodAt IsExactInductionWithConstants SplitPlacesInExtension G1g BaseChangeLocalFactors)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (IsSplitOrSphericalAt DwI AllAutomorphicInduction Q0 rationals_le ov2 BaseChangeMonomialFactors BaseChangeLocalIrreducibility)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.EA
namespace AutomorphicInductionNiceness
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
set_option maxHeartbeats 1000000 in
theorem exists_weakBaseChange_exact_outside_two_primes (hIn : AutomorphicTensorProduct.In) (h1 : SplitPlacesInExtension) (h2 : G1g) (h3 : BaseChangeLocalFactors) (hc : ConverseTheoremEntire) (hMo : BaseChangeMonomialFactors) (hI : BaseChangeLocalIrreducibility)
    (C : CycExt k k' d s σ η) (hd : d.Prime) (hyp : IsTotallyComplex k ∨ (d = 2 ∧ IsTotallyComplex k'))
    (hAr : ArchBAtX C.le) (hZ : CriticalStripHolomorphy k) (hAI : AllAutomorphicInduction C.le)
    {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) {n : ℕ} (hn2 : 2 ≤ n) (hr : rank A = n + 1) (hlt : ∀ a ∈ A, a.rk < n)
    {p p' : AutomorphicTensorProduct.Pl Q0} (ne : p ≠ p')
    (sp : SplitIn (rationals_le k') p) (sp' : SplitIn (rationals_le k') p') (hsph : ∀ v ∈ ov2 k p p', SphI A v) :
    ∃ A' : Isob k', AutomorphicTensorProduct.Unit A' ∧ WBC C.le A A' ∧ ExOut C.le A A' (↑(ov2 k p p') : Set (AutomorphicTensorProduct.Pl k)) := by
  have hG := hIn.glob
  have hE := hIn.exp
  have hn : 0 < n := by omega
  obtain ⟨ω, 𝒲, C₀, uω, fw, hC₀, hcc, harch⟩ := hAr A n hn uA hr
  have hfin : {v | ¬ IsSplitOrSphericalAt C.le A v}.Finite := Filter.eventually_cofinite.1 ((sph_ev hG A).mono fun v hv => Or.inr hv)
  set Sk : Finset (AutomorphicTensorProduct.Pl k) := ov2 k p p' ∪ hfin.toFinset with hSk
  set S' : Finset (AutomorphicTensorProduct.Pl k') := Sk.biUnion (ov C.le) with hS'd
  have memS : ∀ w, w ∈ S' ↔ und C.le w ∈ Sk := fun w => by
    simp only [hS'd, Finset.mem_biUnion, BaseChangeAndInduction.mem_placesOver₆]
    exact ⟨fun ⟨u, hu, e⟩ => e ▸ hu, fun hw => ⟨_, hw, rfl⟩⟩
  have hGd : ∀ v ∉ Sk, IsSplitOrSphericalAt C.le A v := fun v hv => by
    by_contra hc'
    exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 hc'))
  have hMS : ∀ v ∈ Sk, SplitIn C.le v → SphI A v := fun v hv hs => by
    rcases Finset.mem_union.1 hv with a | a
    · exact hsph v a
    · exact absurd (Or.inl hs) (hfin.mem_toFinset.1 a)
  have : Nonempty (∀ w : AutomorphicTensorProduct.Pl k', SimpleTraceFormula.SimpleSupercuspidalType w n) := ⟨fun w => (simpleSupercuspidal_ne w hn).some⟩
  have hmo := fun v (hv : v ∈ Sk) => hMo k k' d s σ η C hd hyp A n hn v uA hn2 hr (hMS v hv)
  choose! t C₁ f hC₁ hM using hmo
  let t' : ∀ w : AutomorphicTensorProduct.Pl k', SimpleTraceFormula.SimpleSupercuspidalType w n := fun w => t (und C.le w) w
  let f' : AutomorphicTensorProduct.Pl k' → ℤ := fun w => f (und C.le w) w
  have hgood : ∀ w ∉ S', IsSplitOrSphericalAt C.le A (und C.le w) := fun w hw => hGd _ fun hu => hw ((memS w).2 hu)
  let φ : CD S' (n + 1) := isobaricConverseDatum hG hE h1 C.le A uA hr S' hgood
  obtain ⟨v₀, hv₀⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ (rationals_le k) p
  have hvo : v₀ ∈ ov2 k p p' := mem_placesOverPair_of_under_eq_left hv₀
  obtain ⟨w₀, hw₀⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ C.le v₀
  have hRk : ∀ ρ l, TwS S' t' ρ l → ∀ X, ExactInductionAtSplit C.le {cf ρ hn} X → ∀ σ ∈ X, ∀ a ∈ A, a.rk < σ.rk :=
    fun ρ l tw X Ex σ hσ a ha => (hlt a ha).trans_le (rk_ge h1 hn Ex (splitIn_of_splitIn_of_mem_placesOverPair C.le (le_refl k') sp sp' hvo) (fun w hw =>
      ⟨_, _, TotallyRealFunctoriality.supercuspidal_of_simpleType hn (t' w) (hG _ _ ρ w hn).1 (tw.2 w ((memS w).2 (by
        rw [BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact Finset.mem_union_left _ hvo))), rfl⟩) σ hσ)
  have hM' : ∀ v ∈ Sk, ∀ (τ : Cusp k' (Fin n)) (X : Isob k) c (l : AutomorphicTensorProduct.Pl k' → ℂ), IsExactInductionWithConstants C.le (cf τ hn) X c →
      (∀ w ∈ ov C.le v, (t' w).In (τ.loc w) (l w)) → ∀ (Q Qd : CF k → CF k → Polynomial ℂ) (ε : CF k → CF k → ℂ → ℂ),
      (∀ σ ∈ X, ∀ a ∈ A, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (σ.f.loc v) (a.f.loc v) (ψv v) (Q σ a) (Qd σ a) (ε σ a)) →
      (∀ σ ∈ X, ∀ a ∈ A, Q σ a = 1 ∧ Qd σ a = 1) ∧ ∀ s, c v ^ (n + 1) * (X.map fun σ => (A.map fun a => ε σ a s).prod).prod =
        C₁ v * ∏ w ∈ ov C.le v, (l w * (SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ f' w := by
    intro v hv τ X c l I hin Q Qd ε hJ
    have R := hM v hv τ X c l I (fun w hw => by
      have q : (t (und C.le w) w).In (τ.loc w) (l w) := hin w hw
      rwa [BaseChangeAndInduction.mem_placesOver₆.1 hw] at q) Q Qd ε hJ
    refine ⟨R.1, fun s => ?_⟩
    rw [R.2 s]
    congr 1
    refine Finset.prod_congr rfl fun w hw => ?_
    have e : f' w = f v w := by
      show f (und C.le w) w = _
      rw [BaseChangeAndInduction.mem_placesOver₆.1 hw]
    rw [e]
  obtain ⟨A', -, hA'⟩ := hc k' n S' t' φ ω 𝒲 3 hn2 ⟨w₀, (memS w₀).2 (by rw [hw₀]; exact Finset.mem_union_left _ hvo)⟩ uω
    (fun w hw => ⟨hI k k' d s σ η C hd A w uA (hgood w hw), hcc w (hgood w hw)⟩) fw
    (nice_induction_datum hG hE h1 h2 h3 (AutomorphicTensorProduct.baseChange_datum_multipliable hG hE) hZ hAI uA hn hr memS hGd t' φ (fun _ => rfl) hC₀ harch hRk C₁ hC₁ f' hM')
  have hcz : ∀ w ∉ S', isobaricSupport A' w = (DwI C.le A w).bind supp ∧ (UnrS (DwI C.le A w) → SphI A' w) := hA'
  have W := weakBaseChange_of_converse hG C.le A A' S' hcz
  refine ⟨A', (BaseChangeAndInduction.Main.uniW k k' d s σ η C hd A A').1 uA W, W, exactOutside_of_converse hG C.le A A' S' hcz _ fun v w e hv hs hwS => ?_⟩
  have hu := placeUnder_eq_of_splE hs
  have m := (memS w).1 hwS
  rw [hu] at m
  rcases Finset.mem_union.1 m with a | a
  · exact hv a
  · exact (hfin.mem_toFinset.1 a) (Or.inl (BaseChangeAndInduction.splitIn_of_completionEquiv C hd hs))
theorem hasBaseChange_pad (hIn : AutomorphicTensorProduct.In) (h1 : SplitPlacesInExtension) (h2 : G1g) (h3 : BaseChangeLocalFactors) (hc : ConverseTheoremEntire) (hMo : BaseChangeMonomialFactors) (hI : BaseChangeLocalIrreducibility)
    (C : CycExt k k' d s σ η) (hd : d.Prime) (hyp : IsTotallyComplex k ∨ (d = 2 ∧ IsTotallyComplex k'))
    (hAr : ArchBAtX C.le) (hZ : CriticalStripHolomorphy k) (hAI : AllAutomorphicInduction C.le) (a : CF k) (ua : a.f.Unitary) : HasBaseChange C.le (addTwoTrivialCharacters a) := by
  have uA := unit_pad ua
  have hn2 : 2 ≤ a.rk + 1 := Nat.succ_le_succ a.2
  have hlt : ∀ b ∈ addTwoTrivialCharacters a, b.rk < a.rk + 1 := fun b hb => by
    have one : ∀ b ∈ oneI k, b.rk < a.rk + 1 := fun b hb => by
      have e : b = cf (Hecke.one k).cusp one_pos := Multiset.mem_singleton.1 hb
      rw [e]
      exact hn2
    rcases Multiset.mem_add.1 hb with h | h
    · rcases Multiset.mem_add.1 h with h | h
      · rw [Multiset.mem_singleton.1 h]; omega
      · exact one b h
    · exact one b h
  have hInf : {p : AutomorphicTensorProduct.Pl Q0 | SplitIn (rationals_le k') p ∧ ∀ v ∈ ov (rationals_le k) p, SphI (addTwoTrivialCharacters a) v}.Infinite := by
    have e1 := BaseChangeAndInduction.splInf_le (rationals_le k')
    have e2 : {p : AutomorphicTensorProduct.Pl Q0 | ¬ ∀ v ∈ ov (rationals_le k) p, SphI (addTwoTrivialCharacters a) v}.Finite :=
      Filter.eventually_cofinite.1 (BaseChangeAndInduction.eventually_iff_forall_placesOver.1 (sph_ev hIn.glob (addTwoTrivialCharacters a)))
    exact (e1.sdiff e2).mono fun p hp => ⟨hp.1, not_not.1 hp.2⟩
  obtain ⟨p₁, m₁, -⟩ := hInf.exists_notMem_finset ∅
  obtain ⟨p₂, m₂, n₂⟩ := hInf.exists_notMem_finset {p₁}
  obtain ⟨p₃, m₃, n₃⟩ := hInf.exists_notMem_finset {p₁, p₂}
  obtain ⟨p₄, m₄, n₄⟩ := hInf.exists_notMem_finset {p₁, p₂, p₃}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n₂ n₃ n₄
  have hs : ∀ {p p' : AutomorphicTensorProduct.Pl Q0}, (∀ v ∈ ov (rationals_le k) p, SphI (addTwoTrivialCharacters a) v) → (∀ v ∈ ov (rationals_le k) p', SphI (addTwoTrivialCharacters a) v) →
      ∀ v ∈ ov2 k p p', SphI (addTwoTrivialCharacters a) v := fun x y v hv => (Finset.mem_union.1 hv).elim (x v) (y v)
  obtain ⟨A₁, u₁, w₁, e₁⟩ := exists_weakBaseChange_exact_outside_two_primes hIn h1 h2 h3 hc hMo hI C hd hyp hAr hZ hAI uA hn2 (rank_pad a) hlt (Ne.symm n₂) m₁.1 m₂.1
    (hs m₁.2 m₂.2)
  obtain ⟨A₂, u₂, w₂, e₂⟩ := exists_weakBaseChange_exact_outside_two_primes hIn h1 h2 h3 hc hMo hI C hd hyp hAr hZ hAI uA hn2 (rank_pad a) hlt (Ne.symm n₄.2.2) m₃.1 m₄.1
    (hs m₃.2 m₄.2)
  refine hasBaseChange_of_two hIn.smo (Set.disjoint_left.2 fun v x y => ?_) u₁ u₂ w₁ w₂ e₁ e₂
  have r₁ : und (rationals_le k) v = p₁ ∨ und (rationals_le k) v = p₂ := (Finset.mem_union.1 x).imp BaseChangeAndInduction.mem_placesOver₆.1 BaseChangeAndInduction.mem_placesOver₆.1
  have r₂ : und (rationals_le k) v = p₃ ∨ und (rationals_le k) v = p₄ := (Finset.mem_union.1 y).imp BaseChangeAndInduction.mem_placesOver₆.1 BaseChangeAndInduction.mem_placesOver₆.1
  rcases r₁ with r₁ | r₁ <;> rcases r₂ with r₂ | r₂
  · exact n₃.1 (r₂.symm.trans r₁)
  · exact n₄.1 (r₂.symm.trans r₁)
  · exact n₃.2 (r₂.symm.trans r₁)
  · exact n₄.2.1 (r₂.symm.trans r₁)
end
end AutomorphicInductionNiceness
end CyclicBaseChange.C
end
end
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le ov2)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.PrimeDegreeInduction (arith odd_of)
open AutomorphicInductionNiceness
theorem aIx (hc : ConverseTheoremEntire) (hu : UnitaryConverseTheorem.SolubleBaseChangeInduction.UPo) (h1 : UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInductionLocalCompatibility) (h3 : UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInductionMonomialFactors) (h5 : UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInductionLocalIrreducibility) : AIx := by
  intro k k' _ _ d s₀ σ η C hd hO h4 hTZ b hb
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
  have hinf := BaseChangeAndInduction.splInf_le (rationals_le k')
  obtain ⟨p₁, m₁⟩ := hinf.nonempty
  obtain ⟨p₂, m₂, n₂⟩ := hinf.exists_notMem_finset {p₁}
  obtain ⟨p₃, m₃, n₃⟩ := hinf.exists_notMem_finset {p₁, p₂}
  obtain ⟨p₄, m₄, n₄⟩ := hinf.exists_notMem_finset {p₁, p₂, p₃}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n₂ n₃ n₄
  have sol := fun {p p'} => pair_sol (p := p) (p' := p') hc hu h1 h3 h5 C hd hO b hb hn hn2 hcop hlt hor h4 hTZ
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
theorem bCx (I : AutomorphicTensorProduct.In) (hc : ConverseTheoremEntire) (hMo : UnitaryConverseTheorem.SolubleBaseChangeInduction.BaseChangeMonomialFactors) (hI : UnitaryConverseTheorem.SolubleBaseChangeInduction.BaseChangeLocalIrreducibility) : BCx := by
  intro k k' _ _ d s σ η C hd hyp hAr hZ hAI a ua
  exact UnitaryConverseTheorem.SolubleBaseChangeInduction.EA.remove I C hd ua (hasBaseChange_pad I TotallyRealFunctoriality.split_places_finite_extension (TotallyRealFunctoriality.g1g I) (TotallyRealFunctoriality.local_identities_at_split_place I) hc hMo hI C hd hyp hAr hZ hAI a ua)
end CyclicBaseChange.C
end
end
