import Gln.Functoriality.ClassesOfFields.ExactTransferClass
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinSoluble.H.Twist
section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem model {𝒞 : Fld → Prop} (up : AdmissibleClasses.Q.Up 𝒞) (I : In) (T : SolubleTowers.TwF) (art : SolubleTowers.ArtinReciprocityForCharacters) (D : CyclicBaseChange.A.Dua) (pk : CyclicBaseChange.A.PlK)
    (bT : ∀ (k : Fld) [NumberField k] (π : UC k), TotallyRealAndCMFunctoriality.Tempered π → RamanujanSelberg.TpR π)
    (t4 : ∀ (K : Fld) [NumberField K], 𝒞 K → ∀ π : UC K, CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π)
    (h : ∀ (K : Fld) [NumberField K], 𝒞 K → ∀ π : UC K, π.1.1 ≤ 6 → TotallyRealAndCMFunctoriality.Tempered π)
    {k : Fld} [NumberField k] (ad : 𝒞 k) (x y : UC k) (hx : x.1.1 ≤ 12) (hy : y.1.1 = 1)
    (tw : ∀ᶠ u in cofinite, ∃ c, ArtinSatoTate.sa y u = {c} ∧ (ArtinSatoTate.sa x u).map (c * ·) = ArtinSatoTate.sa x u)
    (nt : ¬ ∀ᶠ u in cofinite, ArtinSatoTate.sa y u = {1}) : TotallyRealAndCMFunctoriality.Tempered x := by
  obtain ⟨-, -, -, d4, -⟩ := D k
  obtain ⟨χ, uχ, hχ⟩ := d4 y hy
  have sI : ∀ v, satI {TotallyRealFunctoriality.ofUnitaryCusp x} v = ArtinSatoTate.sa x v := fun v => Multiset.singleton_bind _ _
  have hc : ∀ᶠ v in cofinite, (ArtinSatoTate.sa x v).map (CyclicBaseChange.A.cx χ v * ·) = ArtinSatoTate.sa x v := by
    filter_upwards [tw, hχ] with v ⟨c, e, f⟩ g
    rw [g] at e
    rw [Multiset.singleton_inj.1 e]
    exact f
  have fx : twI χ {TotallyRealFunctoriality.ofUnitaryCusp x} = {TotallyRealFunctoriality.ofUnitaryCusp x} := CyclicBaseChange.SelfTwistTempered.twFix I χ _ (hc.mono fun v e => by rw [sI]; exact e)
  have ord : ∀ᶠ v in cofinite, CyclicBaseChange.A.cx χ v ^ x.1.1 = 1 := by
    filter_upwards [hc, ArtinSatoTate.Wt.sa_card I.glob x] with v e ⟨c, nz⟩
    have e1 := congrArg Multiset.prod e
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', c] at e1
    exact mul_right_cancel₀ (Multiset.prod_ne_zero fun m => nz 0 m rfl) (e1.trans (one_mul _).symm)
  have fo : IsOfFinOrder χ.χ := by
    have p := CyclicBaseChange.SelfTwistTempered.pow_one_of I χ ord
    have e : χ.χ ^ ((x.1.1 : ℕ) : ℤ) = χ.χ ^ x.1.1 := MonoidHom.ext fun g => by simp
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨x.1.1, x.2.1, by rw [← e]; exact congrArg Hecke.χ p⟩
  obtain ⟨ψ, fl, ar⟩ := (art k).2.1 χ fo
  have ne : ∃ g, ψ g ≠ 1 := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    have e1 : ψ = 1 := MonoidHom.ext hn
    have χ1 : χ = Hecke.one k := Hecke.ext' fun z => by
      rw [ar z, e1, ClassFieldsTheory.D.hecke_one]
      rfl
    apply nt
    filter_upwards [hχ, SolubleTowers.BaseChangeFibres₂.sat_cusp I (Hecke.one k)] with v e f
    have o := (one_sat I.glob v).2
    rw [f.2] at o
    rw [e, χ1]
    exact o
  obtain ⟨k₁, _, d, s, σ, η, j, hd, C, rfl⟩ := CyclicBaseChange.SelfTwistTempered.exStep T fl ar ne
  have ft := CyclicBaseChange.SelfTwistTempered.fix_pow χ _ fx j
  obtain ⟨AI, BC, Fm⟩ := AdmissibleClasses.Q.aCa k k₁ d s σ _ C hd trivial
  have ua : AutomorphicTensorProduct.Unit {TotallyRealFunctoriality.ofUnitaryCusp x} := fun π m => by rw [Multiset.mem_singleton.1 m]; exact x.2.2
  obtain ⟨A', uA', wA', -⟩ := BC (TotallyRealFunctoriality.ofUnitaryCusp x) x.2.2
  obtain ⟨b, ub, -, -, wb⟩ := (Fm.1 _ A' ua uA' wA').2 ft
  have ub' : b.f.Unitary := ub b (Multiset.mem_singleton_self _)
  have rk : x.1.1 = b.rk * d := by
    rw [← relfinrank_cyc C hd]
    exact CyclicBaseChange₃.rank_of_isWeakInduction I.wops C.le b _ wb
  have bl : b.rk ≤ 6 := by
    have h2 := hd.two_le
    nlinarith
  let bu : UC k₁ := ⟨b.1, b.2, ub'⟩
  have ad₁ : 𝒞 k₁ := up k k₁ 1 ad (.step 0 k k k₁ d s σ _ C (.refl 0 k) hd)
  have Tb := bT k₁ bu (h k₁ ad₁ bu bl)
  obtain ⟨ev, fb⟩ := (pk k₁).2.2 bu
  have tb : ∀ᶠ w in cofinite, ∀ β ∈ satI {b} w, ‖β‖ = 1 := by
    filter_upwards [ev] with w sw β hβ
    have e1 : satI {b} w = ArtinSatoTate.sa bu w := Multiset.singleton_bind _ _
    rw [e1, (fb w sw).1] at hβ
    exact (Tb.1 w sw).2 β hβ
  refine t4 k ad x ?_
  filter_upwards [sph_ev I {TotallyRealFunctoriality.ofUnitaryCusp x}, BaseChangeAndInduction.eventually_iff_forall_placesOver.1 tb, wb, ArtinSatoTate.Wt.sa_card I.glob x] with v sv t W ⟨_, nz⟩
  refine ⟨sv, fun α hα => CyclicBaseChange.SelfTwistTempered.norm_of C.le W t hα (nz α (sI v ▸ hα))⟩
end

theorem tempered {𝒞} (cl : Cls 𝒞) {k : CharactersWithLocalConditions.Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) (ad : 𝒞 k)
    (f : RamanujanSelberg.Form K) (hn : f.n ≤ 12) : CyclicBaseChange.Dihedral f → f.Tempered := by
  intro ⟨η, hη, nt, tw⟩
  obtain ⟨π, hπn, hsπ, -, -, ht⟩ := RamanujanSelberg.dnF K f
  obtain ⟨ω, hωn, hsω, -, -, -⟩ := RamanujanSelberg.dnF K η
  obtain ⟨pl, hq, hd, hu⟩ := RamanujanSelberg.ClauseTransportFieldIso.setup RamanujanSelberg.tr σ
  obtain ⟨x, r⟩ := hd π
  obtain ⟨y, r'⟩ := hd ω
  have bT : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (π : AutomorphicRepresentationsGL.UC k), TotallyRealAndCMFunctoriality.Tempered π → RamanujanSelberg.TpR π := (RamanujanSelberg.b3 RamanujanSelberg.parU RamanujanSelberg.jacB).1
  have pk := CyclicBaseChange.A.plK'
  have sa_x : ∀ v a, RamanujanSelberg.Sat v f.φ a → ArtinSatoTate.sa x (pl v) = a := fun v a s => by
    obtain ⟨s1, s2⟩ := hsπ v a s
    rw [((pk k).2.2 x).2 _ ((r.hsph v).2 s1) |>.1, r.hsat v s1, s2]
  have sa_y : ∀ v a, RamanujanSelberg.Sat v η.φ a → ArtinSatoTate.sa y (pl v) = a := fun v a s => by
    obtain ⟨s1, s2⟩ := hsω v a s
    rw [((pk k).2.2 y).2 _ ((r'.hsph v).2 s1) |>.1, r'.hsat v s1, s2]
  refine ht (RamanujanSelberg.ClauseTransportFieldIso.temperedCondition_of_rel r (bT k x (model cl.up SolubleTowers.M.I SolubleTowers.twF SolubleTowers.art CyclicBaseChange.A.dual_cusp_form_properties pk bT cl.t4
    (fun K _ a π h => cl.class_conditions_hold.c67 K a π (.inl h)) ad x y ?_ ?_ ?_ ?_)))
  · rw [r.hn, hπn]; exact hn
  · rw [r'.hn, hωn]; exact hη
  · filter_upwards [pl.symm.injective.tendsto_cofinite.eventually tw] with u ⟨a', c, s1, s2, e⟩
    have e1 := sa_x _ _ s1
    have e2 := sa_y _ _ s2
    simp only [Equiv.apply_symm_apply] at e1 e2
    exact ⟨c, e2, by rw [e1]; exact e⟩
  · intro H
    apply nt
    filter_upwards [pl.injective.tendsto_cofinite.eventually H, tw] with v e ⟨a', c, s1, s2, _⟩
    have e2 := sa_y _ _ s2
    rw [e] at e2
    rw [Multiset.singleton_inj.1 e2]
    exact s2

end ArtinSoluble.H.Twist
