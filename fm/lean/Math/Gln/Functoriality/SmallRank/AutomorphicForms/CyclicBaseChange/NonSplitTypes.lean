import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplitExactness
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Datum
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.FunctionalEquation
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
section
open NumberField Filter
open scoped Classical SimpleTraceFormula.SpectralComparison
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CyclicBaseChange₃
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem exists_supercuspidal_class_of_rank (hS : SimpleTraceFormula.SimpleSupercuspidalProperties) (K : Fld) [NumberField K] (w : AutomorphicTensorProduct.Pl K) {N : ℕ} (hN : 0 < N) :
    ∃ t : Cl (ptV K w), Cu t ∧ dm t = N := by
  obtain ⟨⟨t⟩, h⟩ := hS K w N (SimpleTraceFormula.SpectralComparison.mv N w) hN
  obtain ⟨ρ, hg, hin, -⟩ := (h t).1 1 one_ne_zero
  obtain ⟨-, hsc, -⟩ := ((h t).2.2 ρ hg).2 1 hin
  exact ⟨cl ρ, ⟨N, ρ, hsc, rfl⟩, (LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := ptV K w) hg).trans (Fintype.card_fin N)⟩

theorem splitIn_conj_iff [IsCMField k] [IsCMField k'] (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : SplitIn h (cv v) ↔ SplitIn h v := by
  have e : {w | und h w = cv v} = cv '' {w | und h w = v} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hw; exact ⟨cv w, by rw [placeBelow_conjPlace, hw, conjPlace_conjPlace₂], conjPlace_conjPlace₂ w⟩
    · rintro ⟨w', hw', rfl⟩; rw [placeBelow_conjPlace, hw']
  unfold SplitIn
  rw [e, Set.ncard_image_of_injective _ (Function.LeftInverse.injective conjPlace_conjPlace₂)]

def typ (N : ℕ) (w : AutomorphicTensorProduct.Pl k') : Cl (ptV k' w) :=
  if h : ∃ t : Cl (ptV k' w), Cu t ∧ dm t = N ∧ (∀ e, IsSplitCompletionIso σ.toRingHom w w e → cc (pull e.toRingHom t) ≠ cc t)
  then h.choose else ch 1

theorem cuspidal_type_spec (hS : SimpleTraceFormula.SimpleSupercuspidalProperties) (C : CycExt k k' d s σ η) (hd : d.Prime) {N : ℕ} (hN : 0 < N) (w : AutomorphicTensorProduct.Pl k') :
    Cu (typ (σ := σ) N w) ∧ dm (typ (σ := σ) N w) = N ∧
      (∀ e, IsSplitCompletionIso σ.toRingHom w w e → cc (pull e.toRingHom (typ (σ := σ) N w)) ≠ cc (typ (σ := σ) N w)) := by
  have ex : ∃ t : Cl (ptV k' w), Cu t ∧ dm t = N ∧ (∀ e, IsSplitCompletionIso σ.toRingHom w w e →
      cc (pull e.toRingHom t) ≠ cc t) := by
    obtain ⟨t0, hc0, hd0⟩ := exists_supercuspidal_class_of_rank hS k' w hN
    by_cases he : ∃ e, IsSplitCompletionIso σ.toRingHom w w e
    · obtain ⟨e0, he0⟩ := he
      obtain ⟨t, ht1, ht2, ht3⟩ := type_ex (completionEquiv_ne_refl (sigma_ne C hd) he0) (splE_aut he0) hN hc0 hd0
      refine ⟨t, ht1, ht2, fun e he' => ?_⟩
      have : e = e0 := RingEquiv.toRingHom_injective (WeilDeligneTheory.F.Ex.uniq he' he0)
      rw [this]; exact ht3
    · exact ⟨t0, hc0, hd0, fun e he' => absurd ⟨e, he'⟩ he⟩
  unfold typ
  rw [dif_pos ex]
  exact ex.choose_spec
structure Setup [IsCMField k] [IsCMField k'] (C : CycExt k k' d s σ η) (a : CF k) (N : ℕ) where
  T : Types k' N
  Sk : Finset (AutomorphicTensorProduct.Pl k)
  hS : ∀ w, w ∈ T.S ↔ und C.le w ∈ Sk
  hns : ∀ u ∈ Sk, ¬ SplitIn C.le u
  hsp : ∀ u ∈ Sk, Split u
  hbad : ∀ u, ¬ SplitIn C.le u → ¬ (a.f.loc u).Sph → u ∈ Sk
  hSk : Sk = T.S.image (und C.le)
  hinj : Set.InjOn (und C.le) (T.S : Set (AutomorphicTensorProduct.Pl k'))
  distinguishedPlace : AutomorphicTensorProduct.Pl k'
  distinguishedPlace_mem : distinguishedPlace ∈ T.S1
  hty : ∀ w ∈ T.S1, ∀ e, IsSplitCompletionIso σ.toRingHom w w e → cc (pull e.toRingHom (T.τ0 w)) ≠ cc (T.τ0 w)

theorem setup_ex [IsCMField k] [IsCMField k'] (hG : Glob) (hSS : SimpleTraceFormula.SimpleSupercuspidalProperties) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (a : CF k) (hyp : ∀ v, ¬ SplitIn C.le v → Split v ∨ (a.f.loc v).Sph) {N : ℕ} (hN : 0 < N) :
    Nonempty (Setup C a N) := by
  have P := AutomorphicTensorProduct.places
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hev⟩ := hG k a.rk a.f (Classical.arbitrary _) a.2
  have hfin : {u | ¬ (a.f.loc u).Sph}.Finite := Filter.eventually_cofinite.1 hev
  obtain ⟨u₀, hu₀⟩ := (infinite_nonsplit_places_cm C hd).nonempty
  set U : Finset (AutomorphicTensorProduct.Pl k) := insert u₀ (hfin.toFinset.filter fun u => ¬ SplitIn C.le u) with hU
  have hU1 : ∀ u ∈ U, ¬ SplitIn C.le u ∧ Split u := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hu₀
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
      have h1' : ¬ (a.f.loc u).Sph := by simpa using h1
      exact ⟨h2, (hyp u h2).resolve_right h1'⟩
  set Sk := U ∪ U.image cv with hSkd
  have memSk : ∀ u, u ∈ Sk ↔ u ∈ U ∨ cv u ∈ U := fun u => by
    simp only [hSkd, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨v, hv, rfl⟩); exact Or.inl h; exact Or.inr (by rwa [conjPlace_conjPlace₂])
    · rintro (h | h); exact Or.inl h; exact Or.inr ⟨cv u, h, conjPlace_conjPlace₂ u⟩
  have hnsp : ∀ u ∈ Sk, ¬ SplitIn C.le u ∧ Split u := by
    intro u hu
    rcases (memSk u).1 hu with h | h
    · exact hU1 u h
    · obtain ⟨h1, h2⟩ := hU1 _ h
      refine ⟨fun h3 => h1 ((splitIn_conj_iff C.le u).2 h3), fun e => h2 ?_⟩
      rw [conjPlace_conjPlace₂, e]
  have cvSk : ∀ u ∈ Sk, cv u ∈ Sk := fun u hu => (memSk _).2 (by rw [conjPlace_conjPlace₂]; exact ((memSk u).1 hu).symm)
  obtain ⟨U1, hU1S, hU1p, hU1c⟩ := Ai.pick_pairs cv conjPlace_conjPlace₂ Sk fun v hv => (hnsp v hv).2
  let wOf : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k' := fun u => Classical.epsilon fun w => ov C.le u = {w}
  have hwOf : ∀ u ∈ Sk, ov C.le u = {wOf u} := fun u hu =>
    Classical.epsilon_spec ((not_splitIn_iff_placesOver_eq_singleton P C hd u).1 (hnsp u hu).1)
  have uwOf : ∀ u ∈ Sk, und C.le (wOf u) = u := fun u hu => mem_placesOver₆.1 (by rw [hwOf u hu]; exact Finset.mem_singleton_self _)
  have ovSk : ∀ u ∈ Sk, ∀ w, und C.le w = u → w = wOf u := fun u hu w hw => by
    have := mem_placesOver₆.2 hw; rw [hwOf u hu] at this; exact Finset.mem_singleton.1 this
  set S1 := U1.image wOf
  have huZeroMem : u₀ ∈ Sk := (memSk u₀).2 (Or.inl (Finset.mem_insert_self _ _))
  set ust := if u₀ ∈ U1 then u₀ else cv u₀
  have hust : ust ∈ U1 := by
    simp only [ust]; split_ifs with h
    · exact h
    · exact (hU1c u₀ huZeroMem).resolve_left h
  set distinguishedPlace := wOf ust
  have sp : ∀ w ∈ S1, cv w ∉ S1 := by
    intro w hw hcw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨u', hu', e⟩ := Finset.mem_image.1 hcw
    have e2 : und C.le (wOf u') = und C.le (cv (wOf u)) := by rw [e]
    rw [uwOf u' (hU1S hu'), placeBelow_conjPlace, uwOf u (hU1S hu)] at e2
    exact hU1p u hu (e2 ▸ hu')
  let τ0f : ∀ w : AutomorphicTensorProduct.Pl k', Cl (ptV k' w) := typ (σ := σ) N
  have hτ0 : ∀ w, Cu (τ0f w) ∧ dm (τ0f w) = N := fun w => ⟨(cuspidal_type_spec hSS C hd hN w).1, (cuspidal_type_spec hSS C hd hN w).2.1⟩
  let T : Types k' N := { S1 := S1, ne := ⟨distinguishedPlace, Finset.mem_image_of_mem _ hust⟩, sp := sp, τ0 := τ0f, cu := fun w _ => hτ0 w }
  have memS1 : ∀ w, w ∈ S1 ↔ ∃ u ∈ U1, wOf u = w := fun w => Finset.mem_image
  have memS : ∀ w, w ∈ T.S ↔ w ∈ S1 ∨ ∃ w' ∈ S1, cv w' = w := fun w => by
    show w ∈ S1 ∪ S1.image cv ↔ _
    rw [Finset.mem_union]
    exact Iff.or Iff.rfl Finset.mem_image
  have hS : ∀ w, w ∈ T.S ↔ und C.le w ∈ Sk := by
    intro w
    rw [memS]
    simp only [memS1]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨w', ⟨u, hu, rfl⟩, rfl⟩)
      · rw [uwOf u (hU1S hu)]; exact hU1S hu
      · rw [placeBelow_conjPlace, uwOf u (hU1S hu)]; exact cvSk u (hU1S hu)
    · intro hw
      rcases hU1c _ hw with h | h
      · exact Or.inl ⟨_, h, (ovSk _ hw w rfl).symm⟩
      · refine Or.inr ⟨wOf (cv (und C.le w)), ⟨_, h, rfl⟩, ?_⟩
        have := ovSk _ (cvSk _ hw) (cv w) (by rw [placeBelow_conjPlace])
        rw [← this, conjPlace_conjPlace₂]
  have hinj : Set.InjOn (und C.le) (T.S : Set (AutomorphicTensorProduct.Pl k')) := by
    intro w1 h1 w2 h2 e
    have h1' := (hS w1).1 h1
    rw [ovSk _ h1' w1 rfl, ovSk _ h1' w2 e.symm]
  have hSk : Sk = T.S.image (und C.le) := by
    ext u
    simp only [Finset.mem_image]
    constructor
    · intro hu; exact ⟨wOf u, (hS _).2 (by rw [uwOf u hu]; exact hu), uwOf u hu⟩
    · rintro ⟨w, hw, rfl⟩; exact (hS w).1 hw
  have hbad : ∀ u, ¬ SplitIn C.le u → ¬ (a.f.loc u).Sph → u ∈ Sk := by
    intro u h1 h2
    refine (memSk u).2 (Or.inl (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨?_, h1⟩)))
    simpa using h2
  have hns : ∀ u ∈ Sk, ¬ SplitIn C.le u := fun u hu => (hnsp u hu).1
  have hsp : ∀ u ∈ Sk, Split u := fun u hu => (hnsp u hu).2
  have distinguishedPlace_mem : distinguishedPlace ∈ T.S1 := Finset.mem_image_of_mem _ hust
  have hty : ∀ w ∈ T.S1, ∀ e, IsSplitCompletionIso σ.toRingHom w w e → cc (pull e.toRingHom (T.τ0 w)) ≠ cc (T.τ0 w) :=
    fun w _ => (cuspidal_type_spec hSS C hd hN w).2.2
  exact ⟨⟨T, Sk, hS, hns, hsp, hbad, hSk, hinj, distinguishedPlace, distinguishedPlace_mem, hty⟩⟩
end CyclicBaseChange₃
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CyclicBaseChange₃
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem pow_fix' (C : CycExt k k' d s σ η) (j : ℕ) : (σ ^ j).toRingHom.comp (incl C.le) = incl C.le := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine RingHom.ext fun a => ?_
    have h := RingHom.congr_fun ih a
    show (σ ^ (j + 1)) (incl C.le a) = _
    rw [pow_succ]
    show (σ ^ j) (σ (incl C.le a)) = _
    rw [cyc_fix C a]
    exact h

theorem below_pow (C : CycExt k k' d s σ η) {u : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le u = {w}) (j : ℕ) :
    below (σ ^ j).toRingHom w = w := by
  have h1 : und C.le (below (σ ^ j).toRingHom w) = und C.le w := by
    show below (incl C.le) (below (σ ^ j).toRingHom w) = below (incl C.le) w
    rw [← below_comp, pow_fix' C j]
  have h2 : below (σ ^ j).toRingHom w ∈ ov C.le u := by
    rw [mem_placesOver₆, h1]; exact mem_placesOver₆.1 (by rw [hw]; exact Finset.mem_singleton_self w)
  rw [hw] at h2; exact Finset.mem_singleton.1 h2

theorem unit_single {K : Fld} [NumberField K] {π : CF K} (h : π.f.Unitary) : AutomorphicTensorProduct.Unit ({π} : Isob K) :=
  fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact h

theorem unit_orb {K : Fld} [NumberField K] (g : K ≃+* K) (d : ℕ) {B : Isob K} (h : AutomorphicTensorProduct.Unit B) : AutomorphicTensorProduct.Unit (orb g d B) := by
  intro π hπ
  obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 hπ
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hj
  exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary (h b hb) _

theorem orb_supp (hG : Glob) (C : CycExt k k' d s σ η) {u : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le u = {w}) (τ : CF k')
    (hc : Cu (localComponentClass τ.f w)) : ∀ b ∈ isobaricSupport (orb σ d {τ}) w, Cu b ∧ dm b = dm (localComponentClass τ.f w) := by
  intro b hb
  simp only [isobaricSupport, orb] at hb
  obtain ⟨π, hπ, hj⟩ := Multiset.mem_bind.1 hb
  obtain ⟨j, -, hπj⟩ := Multiset.mem_sum.1 hπ
  simp only [cjI, Multiset.map_singleton, Multiset.mem_singleton] at hπj
  subst hπj
  obtain ⟨-, -, -, -, -, -, -, -, hcj, -⟩ := hG k' τ.rk τ.f w τ.2
  obtain ⟨⟨e, he⟩, hce⟩ := hcj (σ ^ j)
  have hbw := below_pow C hw j
  revert e he
  rw [hbw]
  intro e he
  have hT := splE_aut he
  have e1 : localComponentClass (τ.f.cj (σ ^ j)) w = pull e.toRingHom (localComponentClass τ.f w) := hce w e he
  rw [e1, supp_pull hT hc.pos, hc.supp, Multiset.map_singleton, Multiset.mem_singleton] at hj
  rw [hj]
  exact ⟨cuspidal_pull_class hT hc, rank_pull_class hT _⟩
theorem placesOver_placeUnder_eq_singleton_of_mem_S [IsCMField k] [IsCMField k'] {C : CycExt k k' d s σ η} (hd : d.Prime) {a : CF k} {N : ℕ}
    (St : Setup C a N) {w : AutomorphicTensorProduct.Pl k'} (hw : w ∈ St.T.S) : ov C.le (und C.le w) = {w} := by
  obtain ⟨w', hw'⟩ := (not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd _).1 (St.hns _ ((St.hS w).1 hw))
  have : w ∈ ov C.le (und C.le w) := mem_placesOver₆.2 rfl
  rw [hw', Finset.mem_singleton] at this
  rw [hw', this]

theorem twist_supercuspidal_and_dim [IsCMField k'] (hG : Glob) (hTw : TwistComponentsAgree) {m : ℕ} (T : Types k' (2 * m + 1)) {l : ArithProgressionWeights k'}
    {τ : Cusp k' (Fin (2 * m + 1))} {z : AutomorphicTensorProduct.Pl k' → ℂ} (hz : TwZ T l τ z) {w : AutomorphicTensorProduct.Pl k'} (hw : w ∈ T.S) :
    Cu (localComponentClass τ w) ∧ dm (localComponentClass τ w) = 2 * m + 1 := by
  obtain ⟨-, -, -, hdm, -⟩ := hG k' (2 * m + 1) τ w (by omega)
  refine ⟨?_, hdm⟩
  rcases Finset.mem_union.1 hw with h | h
  · rw [hz.2.2.2 w h]; exact (T.cu w h).1.tw (nu_cont _)
  · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 h
    exact ((hTw k' m T l τ z τ z hz hz).2 w' hw').2.1

theorem induction_support_singleton_of_moved (hL : WeakLiftNonSplitProperties) (C : CycExt k k' d s σ η) (hd : d.Prime) {u : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    (hw : ov C.le u = {w}) (τ : CF k') (A : Isob k) (hτ : τ.f.Unitary) (hA : AutomorphicTensorProduct.Unit A) (hW : IsWeakAutomorphicInduction C.le {τ} A)
    (hc : Cu (localComponentClass τ.f w)) (hne : supp (localComponentClass (τ.f.cj σ) w) ≠ {localComponentClass τ.f w}) : ∃ a, isobaricSupport A u = {a} := by
  have h1 : isobaricSupport {τ} w = {localComponentClass τ.f w} := by rw [isobaricSupport_singleton₄, hc.supp]
  have h2 : isobaricSupport (cjI σ {τ}) w ≠ {localComponentClass τ.f w} := by
    simp only [cjI, Multiset.map_singleton]
    rw [isobaricSupport_singleton₄]; exact hne
  obtain ⟨a, ha, -⟩ := (hL k k' d s σ η C hd u w hw).2 {τ} A (unit_single hτ) hA hW |>.2.2.2 _ h1 h2
  exact ⟨a, ha⟩

theorem support_galoisConj_twist_ne [IsCMField k] [IsCMField k'] (hG : Glob) (C : CycExt k k' d s σ η) (hd : d.Prime) {a : CF k} {m : ℕ}
    (St : Setup C a (2 * m + 1)) {l : ArithProgressionWeights k'} {τ : Cusp k' (Fin (2 * m + 1))} {z : AutomorphicTensorProduct.Pl k' → ℂ}
    (hz : TwZ St.T l τ z) {w : AutomorphicTensorProduct.Pl k'} (hw1 : w ∈ St.T.S1) : supp (localComponentClass (τ.cj σ) w) ≠ {localComponentClass τ w} := by
  have hN : 0 < 2 * m + 1 := by omega
  have hov := placesOver_placeUnder_eq_singleton_of_mem_S hd St (Finset.mem_union_left _ hw1)
  have hct : localComponentClass τ w = tw (nu _ (z w)) (St.T.τ0 w) := hz.2.2.2 _ hw1
  obtain ⟨-, -, -, -, -, -, -, -, hcj, -⟩ := hG k' (2 * m + 1) τ w hN
  obtain ⟨⟨e, he⟩, hce⟩ := hcj σ
  have hbw : below σ.toRingHom w = w := by
    have := below_pow C hov 1; rwa [pow_one] at this
  revert e he
  rw [hbw]
  intro e he
  rw [hce _ e he, hct]
  exact supp_pull_ne (splE_aut he) (St.T.cu w hw1).1 (St.hty w hw1 e he) _

theorem sig_ex [IsCMField k] [IsCMField k'] (hG : Glob) (hL : WeakLiftNonSplitProperties) (hTw : TwistComponentsAgree) (hWO : WeakLiftFormalProperties) (hCD : InductionConjSelfDual)
    (C : CycExt k k' d s σ η) (hd : d.Prime) (a : CF k) {m : ℕ}
    (St : Setup C a (2 * m + 1)) (hAI : ∀ b : CF k', b.f.Unitary → HasAutomorphicInduction C.le {b}) {l : ArithProgressionWeights k'}
    {τ : Cusp k' (Fin (2 * m + 1))} {z : AutomorphicTensorProduct.Pl k' → ℂ} (hz : TwZ St.T l τ z) :
    ∃ Sg : CF k, Sg.f.Unitary ∧ IsWeakAutomorphicInduction C.le {cf τ (by omega)} {Sg} ∧ ExactInductionAtSplit C.le {cf τ (by omega)} {Sg} ∧
      ∀ u ∈ St.Sk, ∀ b ∈ isobaricSupport {Sg} u, 2 * m + 1 ≤ dm b ∧ Cu b := by
  have hN : 0 < 2 * m + 1 := by omega
  obtain ⟨A, hA, hW, hE⟩ := hAI (cf τ hN) hz.1
  have hws : St.distinguishedPlace ∈ St.T.S := Finset.mem_union_left _ St.distinguishedPlace_mem
  obtain ⟨a0, ha0⟩ := induction_support_singleton_of_moved hL C hd (placesOver_placeUnder_eq_singleton_of_mem_S hd St hws) (cf τ hN) A hz.1 hA hW
    (twist_supercuspidal_and_dim hG hTw St.T hz hws).1 (support_galoisConj_twist_ne hG C hd St hz St.distinguishedPlace_mem)
  obtain ⟨Sg, rfl⟩ := bind_single ha0 fun π _ => supp_ne_zero (by
    obtain ⟨-, -, -, hdm, -⟩ := hG k π.rk π.f _ π.2
    rw [hdm]; exact π.2)
  have hSg : Sg.f.Unitary := hA Sg (Multiset.mem_singleton_self _)
  have hrk : 2 * m + 1 ≤ Sg.rk := by
    have e := ((hWO k k' C.le {Sg} {Sg} {cf τ hN} {cf τ hN}).1 hW).2.1
    simp only [rank, Multiset.map_singleton, Multiset.sum_singleton] at e
    have hp : 0 < Sg.rk := Sg.2
    rw [e] at hp ⊢
    have : 0 < k.relfinrank k' := Nat.pos_of_mul_pos_left hp
    calc 2 * m + 1 = (cf τ hN).rk * 1 := by simp
      _ ≤ (cf τ hN).rk * k.relfinrank k' := Nat.mul_le_mul_left _ this
  have hS1 : ∀ w ∈ St.T.S1, ∀ b ∈ isobaricSupport {Sg} (und C.le w), 2 * m + 1 ≤ dm b ∧ Cu b ∧ isobaricSupport {Sg} (und C.le w) = {b} := by
    intro w hw1 b hb
    have hw : w ∈ St.T.S := Finset.mem_union_left _ hw1
    obtain ⟨b', hb'⟩ := induction_support_singleton_of_moved hL C hd (placesOver_placeUnder_eq_singleton_of_mem_S hd St hw) (cf τ hN) {Sg} hz.1 hA hW
      (twist_supercuspidal_and_dim hG hTw St.T hz hw).1 (support_galoisConj_twist_ne hG C hd St hz hw1)
    rw [hb', Multiset.mem_singleton] at hb
    subst hb
    obtain ⟨-, -, -, hdm, -⟩ := hG k Sg.rk Sg.f (und C.le w) Sg.2
    have p0 : 0 < dm (localComponentClass Sg.f (und C.le w)) := by rw [hdm]; exact Sg.2
    rw [isobaricSupport_singleton₄] at hb'
    have e1 := rk_supp p0
    rw [hb'] at e1
    simp only [rk, Multiset.map_singleton, Multiset.sum_singleton] at e1
    refine ⟨by rw [e1, hdm]; exact hrk, ?_, by rw [isobaricSupport_singleton₄, hb']⟩
    have := allCuspidal_support p0; rw [hb'] at this; exact this _ (Multiset.mem_singleton_self _)
  refine ⟨Sg, hSg, hW, hE, fun u huS b hb => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (St.hSk ▸ huS)
  rcases Finset.mem_union.1 hw with h1 | h2
  · exact ⟨(hS1 w h1 b hb).1, (hS1 w h1 b hb).2.1⟩
  · obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.1 h2
    set u1 := und C.le w1
    have hcu : und C.le (cv w1) = cv u1 := placeBelow_conjPlace C.le w1
    revert b hb
    rw [hcu]
    intro b hb
    have hcd := hCD k k' d s σ η C hd (cf τ hN) Sg hz.1 hSg hW hz.2.1
    obtain ⟨-, -, -, -, -, -, -, -, hcj, -⟩ := hG k Sg.rk Sg.f u1 Sg.2
    obtain ⟨⟨e, he⟩, hce⟩ := hcj (IsCMField.complexConj k).toRingEquiv
    have hbc : below (IsCMField.complexConj k).toRingEquiv.toRingHom u1 = cv u1 := rfl
    revert e he
    rw [hbc]
    intro e he
    have e1 := hce _ e he
    rw [hcd] at e1
    obtain ⟨-, -, -, -, -, hdual, -⟩ := hG k Sg.rk Sg.f (cv u1) Sg.2
    rw [hdual] at e1
    have hT := splE_aut he
    obtain ⟨-, -, -, hdm1, -⟩ := hG k Sg.rk Sg.f u1 Sg.2
    have p1 : 0 < dm (localComponentClass Sg.f u1) := by rw [hdm1]; exact Sg.2
    have e2 : localComponentClass Sg.f (cv u1) = LocalHarmonicAnalysis.ClassTwistDual.mirrorClass (pull e.toRingHom (localComponentClass Sg.f u1)) := by
      rw [← e1, LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_mirrorClass]
    rw [isobaricSupport_singleton₄, e2, support_classDual (by rw [rank_pull_class hT]; exact p1), supp_pull hT p1, Multiset.map_map] at hb
    obtain ⟨b1, hb1, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨h1, h2, -⟩ := hS1 w1 hw1 b1 (by rw [isobaricSupport_singleton₄]; exact hb1)
    exact ⟨by simp only [Function.comp_apply]; rw [rank_classDual, rank_pull_class hT]; exact h1,
      (cuspidal_pull_class hT h2).dualClass_supercuspidal⟩
end CyclicBaseChange₃
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CyclicBaseChange₃
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem residueCard_cast_real (w : AutomorphicTensorProduct.Pl k') : ((ptV k' w).q : ℝ) = SymplecticTransfer.qv w := by
  rw [residueCard_eq_absNorm₇]; rfl

def TwistShift [IsCMField k'] (S1 : Finset (AutomorphicTensorProduct.Pl k')) (z z₀ : AutomorphicTensorProduct.Pl k' → ℂ) (w : AutomorphicTensorProduct.Pl k') : ℂ :=
  if w ∈ S1 then z w - z₀ w else -(z (cv w) - z₀ (cv w))

theorem localComponentClass_eq_twist_twistShift [IsCMField k'] (hTw : TwistComponentsAgree) {m : ℕ} (T : Types k' (2 * m + 1)) {l : ArithProgressionWeights k'}
    {τ τ₀ : Cusp k' (Fin (2 * m + 1))} {z z₀ : AutomorphicTensorProduct.Pl k' → ℂ} (hz : TwZ T l τ z) (hz₀ : TwZ T l τ₀ z₀)
    {w : AutomorphicTensorProduct.Pl k'} (hw : w ∈ T.S) : localComponentClass τ w = tw (nu _ (TwistShift T.S1 z z₀ w)) (localComponentClass τ₀ w) := by
  unfold TwistShift
  rcases Finset.mem_union.1 hw with h | h
  · rw [if_pos h, hz.2.2.2 w h, hz₀.2.2.2 w h, tw_tw, ← nu_add, sub_add_cancel]
  · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 h
    rw [if_neg (T.sp w' hw'), conjPlace_conjPlace₂, ((hTw k' m T l τ₀ z₀ τ z hz₀ hz).2 w' hw').2.2]
    congr 2; ring

theorem gam_S_twist [IsCMField k] [IsCMField k'] (hG : Glob) (hL : WeakLiftNonSplitProperties) (hDL : DivLoc) (hTw : TwistComponentsAgree)
    (C : CycExt k k' d s σ η) (hd : d.Prime) (a : CF k) {m : ℕ} (hn : a.rk ≤ m) (St : Setup C a (2 * m + 1))
    {l : ArithProgressionWeights k'} {τ₀ : Cusp k' (Fin (2 * m + 1))} {z₀ : AutomorphicTensorProduct.Pl k' → ℂ} (hz₀ : TwZ St.T l τ₀ z₀) (Sg₀ : CF k)
    (hS₀ : Sg₀.f.Unitary) (hW₀ : IsWeakAutomorphicInduction C.le {cf τ₀ (by omega)} {Sg₀})
    (hd₀ : ∀ u ∈ St.Sk, ∀ b ∈ isobaricSupport {Sg₀} u, 2 * m + 1 ≤ dm b ∧ Cu b) :
    ∃ g : AutomorphicTensorProduct.Pl k' → ℤ, ∀ (τ : Cusp k' (Fin (2 * m + 1))) (z : AutomorphicTensorProduct.Pl k' → ℂ), TwZ St.T l τ z → ∀ Sg : CF k,
      Sg.f.Unitary → IsWeakAutomorphicInduction C.le {cf τ (by omega)} {Sg} → ∀ w ∈ St.T.S,
      MeromorphicEq (gam (localComponentClass Sg.f (und C.le w)) (localComponentClass a.f (und C.le w)) (ψv (und C.le w)))
        fun t => gam (localComponentClass Sg₀.f (und C.le w)) (localComponentClass a.f (und C.le w)) (ψv (und C.le w)) t *
          (SymplecticTransfer.qv w : ℂ) ^ (-((g w : ℂ) * TwistShift St.T.S1 z z₀ w)) := by
  have hN : 0 < 2 * m + 1 := by omega
  have key : ∀ w ∈ St.T.S, ∃ g : ℤ, ∀ Δ : ℂ,
      MeromorphicEq (multisetGammaFactor ((supp (localComponentClass Sg₀.f (und C.le w))).map (tw (nu _ Δ))) (supp (localComponentClass a.f (und C.le w))) (ψv (und C.le w)))
        fun t => multisetGammaFactor (supp (localComponentClass Sg₀.f (und C.le w))) (supp (localComponentClass a.f (und C.le w))) (ψv (und C.le w)) t *
          (SymplecticTransfer.qv w : ℂ) ^ (-((g : ℂ) * Δ)) := by
    intro w hw
    set u := und C.le w
    have hu : u ∈ St.Sk := (St.hS w).1 hw
    have hov := placesOver_placeUnder_eq_singleton_of_mem_S hd St hw
    obtain ⟨-, -, hGP, hdm0, -⟩ := hG k Sg₀.rk Sg₀.f u Sg₀.2
    obtain ⟨-, -, -, hdma, -⟩ := hG k a.rk a.f u a.2
    have p0 : 0 < dm (localComponentClass Sg₀.f u) := by rw [hdm0]; exact Sg₀.2
    have pa : 0 < dm (localComponentClass a.f u) := by rw [hdma]; exact a.2
    have hc0 := allCuspidal_support p0
    have hca := allCuspidal_support pa
    have hFF : ∀ t, FF (supp (localComponentClass Sg₀.f u)) (supp (localComponentClass a.f u)) t = 0 := fun t => twistDualCount_eq_zero_iff.2 fun b hb c hc e => by
      have h1 := (hd₀ u hu b (by rw [isobaricSupport_singleton₄]; exact hb)).1
      have h2 : dm c ≤ a.rk := by
        rw [← hdma, ← rk_supp pa]
        exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem dm hc)
      have h3 := congrArg dm e
      rw [rank_class_twist (nu_cont t), rank_classDual] at h3
      omega
    have hf := fd_pos C.le w
    have hper : supp (localComponentClass Sg₀.f u) = (supp (localComponentClass Sg₀.f u)).map (tw (nu (ptV k u)
        (2 * Real.pi * Complex.I / (fd C.le w * Real.log (SymplecticTransfer.qv (ptV k u).v))))) := by
      have e1 : nu (ptV k' w) (2 * Real.pi * Complex.I / (fd C.le w * Real.log (SymplecticTransfer.qv (ptV k u).v))) = 1 := by
        have hq : 1 < ((ptV k' w).q : ℝ) := by rw [residueCard_cast_real]; exact SymplecticTransfer.one_lt_residueCard₇ w
        have := nu_period (ptV k' w) hq
        convert this using 3
        rw [residueCard_cast_real, qv_eq_qv_placeUnder_pow_residueDegree C.le w, Real.log_pow]
        push_cast; rfl
      have := induction_support_unramified_twist hL C hd hov (cf τ₀ hN) (cf τ₀ hN) {Sg₀} {Sg₀} hz₀.1 hz₀.1 (unit_single hS₀) (unit_single hS₀)
        hW₀ hW₀ _ (by show localComponentClass τ₀ w = _; rw [e1, tw_one]) (twist_supercuspidal_and_dim hG hTw St.T hz₀ hw).1.pos
      simpa only [isobaricSupport_singleton₄] using this
    obtain ⟨g, hg⟩ := gammaProduct_shift_support hDL (WeilDeligneTheory.F.psi_good _) hc0 hca hFF hf hper
    refine ⟨g, fun Δ => (hg Δ).trans (MeromorphicEq.of_eq fun t => ?_)⟩
    show _ * _ = _ * _
    congr 2
    rw [qv_ptV_v_eq_qv, ← qv_eq_qv_placeUnder_pow_residueDegree]
  choose! g hg using key
  refine ⟨g, fun τ z hz Sg hSg hW w hw => ?_⟩
  set u := und C.le w
  have hov := placesOver_placeUnder_eq_singleton_of_mem_S hd St hw
  have e := induction_support_unramified_twist hL C hd hov (cf τ₀ hN) (cf τ hN) {Sg₀} {Sg} hz₀.1 hz.1 (unit_single hS₀) (unit_single hSg)
    hW₀ hW _ (localComponentClass_eq_twist_twistShift hTw St.T hz hz₀ hw) (twist_supercuspidal_and_dim hG hTw St.T hz₀ hw).1.pos
  simp only [isobaricSupport_singleton₄] at e
  obtain ⟨-, -, -, hdm, hGP, -⟩ := hG k Sg.rk Sg.f u Sg.2
  obtain ⟨-, -, -, hdm0, hGP0, -⟩ := hG k Sg₀.rk Sg₀.f u Sg₀.2
  obtain ⟨-, -, -, hdma, hGPa, -⟩ := hG k a.rk a.f u a.2
  have G := WeilDeligneTheory.F.psi_good (ptV k u)
  have p := gam_supp G (by rw [hdm]; exact Sg.2) (by rw [hdma]; exact a.2) hGP hGPa
  have p0 := gam_supp G (by rw [hdm0]; exact Sg₀.2) (by rw [hdma]; exact a.2) hGP0 hGPa
  rw [e] at p
  exact p.trans ((hg w hw _).trans (p0.symm.mul MeromorphicEq.rfl))
end CyclicBaseChange₃
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CyclicBaseChange₃

theorem finprod_split {α : Type*} (c : α → ℂ) (hc : {v | c v ≠ 1}.Finite) (S : Finset α) :
    ∏ᶠ v, c v = (∏ v ∈ S, c v) * ∏ᶠ u : {u // u ∉ S}, c u := by
  set B := hc.toFinset ∪ S
  have h1 : ∏ᶠ v, c v = ∏ v ∈ B, c v := finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
    simp only [B, Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inl hv
  have h2 : ∏ᶠ u : {u // u ∉ S}, c u = ∏ v ∈ B \ S, c v := by
    rw [finprod_subtype_eq_finprod_cond]
    refine finprod_mem_eq_prod_of_subset c ?_ ?_
    · rintro v ⟨hv2, hv1⟩
      simp only [B, Finset.coe_sdiff, Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_sdiff, Set.mem_union,
        Finset.mem_coe]
      exact ⟨Or.inl hv1, hv2⟩
    · intro v hv
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hv
      exact hv.2
  rw [h1, h2, ← Finset.prod_sdiff (Finset.subset_union_right : S ⊆ B), mul_comm]

theorem finprod_pow' {α : Type*} (c : α → ℂ) (hc : {v | c v ≠ 1}.Finite) (S : Finset α) (r : ℕ) :
    ∏ᶠ u : {u // u ∉ S}, c u ^ r = (∏ᶠ u : {u // u ∉ S}, c u) ^ r := by
  have hc' : (Function.mulSupport fun u : {u // u ∉ S} => c u).Finite :=
    (hc.preimage Subtype.val_injective.injOn).subset fun u hu => hu
  exact (finprod_pow hc' r).symm

theorem const_indep {α : Type*} (c c₀ : α → ℂ) (hc : {v | c v ≠ 1}.Finite) (hc₀ : {v | c₀ v ≠ 1}.Finite)
    (S : Finset α) (h0 : ∀ v ∈ S, c₀ v ≠ 0) (h2 : ∏ᶠ v, c v = ∏ᶠ v, c₀ v) (h3 : ∀ v ∈ S, c v = c₀ v) (r : ℕ) :
    ∏ᶠ u : {u // u ∉ S}, c u ^ r = ∏ᶠ u : {u // u ∉ S}, c₀ u ^ r := by
  rw [finprod_pow' c hc, finprod_pow' c₀ hc₀]
  congr 1
  rw [finprod_split c hc S, finprod_split c₀ hc₀ S, Finset.prod_congr rfl h3] at h2
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 h0) h2
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem cG_eq [IsCMField k] [IsCMField k'] (hG : Glob) (hL : WeakLiftNonSplitProperties) (hTw : TwistComponentsAgree) (C : CycExt k k' d s σ η)
    (hd : d.Prime) {a : CF k} {m : ℕ} (St : Setup C a (2 * m + 1)) {l : ArithProgressionWeights k'}
    {τ τ₀ : Cusp k' (Fin (2 * m + 1))} {z z₀ : AutomorphicTensorProduct.Pl k' → ℂ} (hz : TwZ St.T l τ z) (hz₀ : TwZ St.T l τ₀ z₀)
    (Sg Sg₀ : CF k) (hSg : Sg.f.Unitary) (hSg₀ : Sg₀.f.Unitary) (hW : IsWeakAutomorphicInduction C.le {cf τ (by omega)} {Sg})
    (hW₀ : IsWeakAutomorphicInduction C.le {cf τ₀ (by omega)} {Sg₀}) {v : AutomorphicTensorProduct.Pl k} (hv : v ∈ St.Sk) (c c₀ : ℂ)
    (hc : MeromorphicEq (fun s => ∏ w ∈ ov C.le v, gam (localComponentClass τ w) (ch (cN C.le w (1 : Chr (ptV k v)))) (ψv w) s)
      fun s => c * (({Sg} : Isob k).map fun π => gam (localComponentClass π.f v) (ch (1 : Chr (ptV k v))) (ψv v) s).prod)
    (hc₀ : MeromorphicEq (fun s => ∏ w ∈ ov C.le v, gam (localComponentClass τ₀ w) (ch (cN C.le w (1 : Chr (ptV k v)))) (ψv w) s)
      fun s => c₀ * (({Sg₀} : Isob k).map fun π => gam (localComponentClass π.f v) (ch (1 : Chr (ptV k v))) (ψv v) s).prod) : c = c₀ := by
  have hN : 0 < 2 * m + 1 := by omega
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (St.hSk ▸ hv)
  have hov := placesOver_placeUnder_eq_singleton_of_mem_S hd St hw
  simp only [hov, Finset.prod_singleton, Multiset.map_singleton, Multiset.prod_singleton, characterCompNorm_one] at hc hc₀
  set Δ := TwistShift St.T.S1 z z₀ w
  have e1 := localComponentClass_eq_twist_twistShift hTw St.T hz hz₀ hw
  have Gw := WeilDeligneTheory.F.psi_good (ptV k' w)
  have Gu := WeilDeligneTheory.F.psi_good (ptV k (und C.le w))
  obtain ⟨-, -, -, hdmτ, hgpτ, -⟩ := hG k' (2 * m + 1) τ₀ w hN
  have pτ : 0 < dm (localComponentClass τ₀ w) := by rw [hdmτ]; exact hN
  have p1 : 0 < dm (ch (1 : Chr (ptV k' w))) := by rw [dim_charClass continuous_const]; exact one_pos
  have g1 : IsGenericClass (ψv w) (ch (1 : Chr (ptV k' w))) := LocalHarmonicAnalysis.LinkedSegments.Cu.gp Gw (cuspidal_charClass continuous_const)
  have eτ : gam (localComponentClass τ w) (ch 1) (ψv w) = fun s => gam (localComponentClass τ₀ w) (ch 1) (ψv w) (s + Δ) := by
    rw [e1]; exact gam_nu Gw Δ pτ p1 hgpτ g1
  have eS := induction_support_unramified_twist hL C hd hov (cf τ₀ hN) (cf τ hN) {Sg₀} {Sg} hz₀.1 hz.1 (unit_single hSg₀) (unit_single hSg)
    hW₀ hW _ e1 pτ
  simp only [isobaricSupport_singleton₄] at eS
  obtain ⟨-, -, -, hdm, hGP, -⟩ := hG k Sg.rk Sg.f (und C.le w) Sg.2
  obtain ⟨-, -, -, hdm0, hGP0, -⟩ := hG k Sg₀.rk Sg₀.f (und C.le w) Sg₀.2
  have q1 : 0 < dm (ch (1 : Chr (ptV k (und C.le w)))) := by rw [dim_charClass continuous_const]; exact one_pos
  have h1 : IsGenericClass (ψv (und C.le w)) (ch (1 : Chr (ptV k (und C.le w)))) := LocalHarmonicAnalysis.LinkedSegments.Cu.gp Gu (cuspidal_charClass continuous_const)
  have q0 : 0 < dm (localComponentClass Sg₀.f (und C.le w)) := by rw [hdm0]; exact Sg₀.2
  have ps := gam_supp Gu (by rw [hdm]; exact Sg.2) q1 hGP h1
  have ps0 := gam_supp Gu q0 q1 hGP0 h1
  rw [eS, multisetGamma_twist_absValuePow Gu Δ (allCuspidal_support q0) (allCuspidal_support q1)] at ps
  have A1 : MeromorphicEq (fun s => c * gam (localComponentClass Sg₀.f (und C.le w)) (ch 1) (ψv (und C.le w)) (s + Δ))
      fun s => c₀ * gam (localComponentClass Sg₀.f (und C.le w)) (ch 1) (ψv (und C.le w)) (s + Δ) := by
    have B1 : MeromorphicEq (fun s => gam (localComponentClass τ w) (ch 1) (ψv w) s)
        fun s => c * gam (localComponentClass Sg₀.f (und C.le w)) (ch 1) (ψv (und C.le w)) (s + Δ) :=
      hc.trans (MeromorphicEq.rfl.mul (ps.trans (ps0.shift Δ).symm))
    have B2 := hc₀.shift Δ
    rw [eτ] at B1
    exact B1.symm.trans B2
  have A2 := A1.shift (-Δ)
  simp only [neg_add_cancel_right] at A2
  have mer := isMeromorphicNowhereLocallyZero_gamma Gu q0 q1 hGP0 h1
  have A3 := MeromorphicEq.cancel_right mer (f := fun _ => c) (g := fun _ => c₀) A2
  exact congrFun (A3.eq_of_cont continuous_const continuous_const) 0
end CyclicBaseChange₃
end BaseChangeAndInduction
end
end
