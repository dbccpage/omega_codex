import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.PrimeRankMember
import Gln.Functoriality.Statements.AutomorphicForms.SatakeFamilies.MackeyFormula
import Gln.Functoriality.Statements.NumberFields.Places.Fibres
import Gln.Functoriality.Statements.Statements.Cuspidality.PrimeBaseChange
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.RankOneMemberNotCuspidal
set_option linter.unusedSectionVars false

section one
variable {L : Type} [Field L] [NumberField L]

theorem autN (D : DecompositionFacts L) (x : Fam L) (hx : Aut x) (N : ℕ) : Aut (N • x) := by
  induction N with
  | zero => simpa using D.zero
  | succ N ih => rw [succ_nsmul]; exact D.add _ _ ih hx

theorem ipN (P : Pairing L) (D : DecompositionFacts L) (d x : Fam L) (hd : Aut d) (hx : Aut x) (N : ℕ) :
    homPoleOrder d (N • x) = N * homPoleOrder d x := by
  induction N with
  | zero => simp [P.zeroR]
  | succ N ih => rw [succ_nsmul, P.addR _ _ _ hd (autN D x hx N) hx, ih]; ring

theorem isoN (L0 : SatakeFamilyIdentities₂ L) (x y : Fam L) (h : Iso x y) (N : ℕ) : Iso (N • x) (N • y) := by
  induction N with
  | zero => simpa using L0.refl 0
  | succ N ih => rw [succ_nsmul, succ_nsmul]; exact L0.addI _ _ _ _ ih h

theorem rankTw (c : Pl L → ℂ) (b : Fam L) (n : ℕ) (h : Rank b n) : Rank (tw c b) n := by
  unfold Rank at *
  filter_upwards [h] with v hv
  simp [tw, hv]
end one

section two
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem notCusp (k : CuspidalityInputs) (Ad : Adj F L) (h6 : BaseChangeExists F L) (hG : IsGalois F L) (f : Form F) (a : Fam F)
    (ha : Par f a) (hp : f.n.Prime) (d : Fam L) (hd : IsCuspidalFamily d) (hd1 : Rank d 1) (N e : ℕ) (he : 0 < e)
    (hI : Iso (N • bc L a) (e • bc L (automorphicInductionSatake F d))) : ¬ IsCuspidalFamily (bc L a) := by
  intro hc
  have P := k.pr L
  have D := k.dec L
  have L0 := k.l0 L
  have L1 := k.l1 F L
  have L2 := k.l2 F L
  have hA : Aut (bc L a) := Ad.bc h6 a ((k.dec F).ofCusp a ⟨f, ha⟩)
  have hdA : Aut d := D.ofCusp d hd
  choose cg hcg using fun g : Gal(L/F) => L2.ex g d
  have hM := L2.mackey hG d cg hcg
  have hcA : ∀ g, Aut (cg g) := fun g => (Ad.conj g d (cg g) (hcg g)).1 hdA
  have h1 : Iso d (cg 1) := (L2.one d (cg 1)).1 (hcg 1)
  have hc1 : IsCuspidalFamily (cg 1) := (Ad.conj 1 d (cg 1) (hcg 1)).2 hd
  have hsA : Aut (∑ g, cg g) := by
    have := RankOneMemberStabiliser.homPoleOrder_finset_sum (ι := Gal(L/F)) P D d hdA cg hcA Finset.univ
    clear this
    induction (Finset.univ : Finset Gal(L/F)) using Finset.induction_on with
    | empty => simpa using D.zero
    | insert j s hj ih => rw [Finset.sum_insert hj]; exact D.add _ _ (hcA j) ih
  have hchain : Iso (N • bc L a) (e • ∑ g, cg g) := L0.trans _ _ _ hI (isoN L0 _ _ hM e)
  have hip : homPoleOrder d (N • bc L a) = homPoleOrder d (e • ∑ g, cg g) := P.iso _ _ _ _ (L0.refl d) hchain
  rw [ipN P D d _ hdA hA, ipN P D d _ hdA hsA, RankOneMemberStabiliser.homPoleOrder_finset_sum P D d hdA cg hcA] at hip
  have hge : 1 ≤ ∑ g, homPoleOrder d (cg g) := by
    have : homPoleOrder d (cg 1) = 1 := by rw [P.cusp _ _ hd hc1, if_pos h1]
    rw [← this]
    exact Finset.single_le_sum (f := fun g => homPoleOrder d (cg g)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)
  have hpos : 0 < homPoleOrder d (bc L a) := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, mul_zero] at hip
    have : 0 < e * ∑ g, homPoleOrder d (cg g) := Nat.mul_pos he (by omega)
    omega
  rw [P.cusp _ _ hd hc] at hpos
  split_ifs at hpos with hiso
  · have hn := L1.rank_baseChangeSatake a f.n ((k.dec F).rankP f a ha)
    have h1' := L0.rankI _ _ _ hiso hd1
    have := D.rankU _ _ _ hn h1'
    exact hp.ne_one this
  · exact absurd hpos (lt_irrefl 0)
end two
end TransferCuspidality.RankOneMemberNotCuspidal
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Polynomial
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.BaseChangeInductionTower
set_option linter.unusedSectionVars false

section
variable {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]

theorem degEq [IsGalois F L] (w w' : Pl L) (h : w'.under (𝓞 F) = w.under (𝓞 F)) :
    w'.asIdeal.inertiaDeg (𝓞 F) = w.asIdeal.inertiaDeg (𝓞 F) := by
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have : w'.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨by rw [← h]; rfl⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (w.under (𝓞 F)).asIdeal w.asIdeal
    w'.asIdeal Gal(L/F)
  have e : w' = InducedFamilyMackeyFormula.act σ w := (InducedFamilyMackeyFormula.act_eq_iff σ w w').1 hσ.symm
  rw [e, InducedFamilyMackeyFormula.deg_act]

theorem underT (w : Pl L) : (w.under (𝓞 K)).under (𝓞 F) = w.under (𝓞 F) := by
  ext1
  exact Ideal.under_under (A := 𝓞 F) (B := 𝓞 K) w.asIdeal

theorem inertiaDeg_tower₂ (w : Pl L) : w.asIdeal.inertiaDeg (𝓞 F) =
    (w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 K) := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  exact Ideal.inertiaDeg_tower (R := 𝓞 F) (S := 𝓞 K) _ _

theorem mapSum {ι : Type} (s : Finset ι) (G : ι → Multiset ℂ) (g : ℂ → ℂ) :
    (∑ x ∈ s, G x).map g = ∑ x ∈ s, (G x).map g :=
  map_sum (Multiset.mapAddMonoidHom g) G s

theorem pt [IsGalois F L] (e : ℕ) (he : 0 < e) (Y : Fam K) (d : Fam L) (v : Pl F)
    (hY : ∀ u : Pl K, u.under (𝓞 F) = v → (Y u).card = e)
    (hK : ∀ u : Pl K, u.under (𝓞 F) = v → ∀ w : Pl L, w.under (𝓞 K) = u →
      ∃ δ, d w = {δ} ∧ ∀ y ∈ Y u, y ^ w.asIdeal.inertiaDeg (𝓞 K) = δ)
    (hU : ∀ u : Pl K, u.under (𝓞 F) = v → ∀ w : Pl L, w.under (𝓞 K) = u →
      w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (w : Pl L) (hw : w.under (𝓞 F) = v) :
    Module.finrank K L • bc L (automorphicInductionSatake F Y) w = e • bc L (automorphicInductionSatake F (automorphicInductionSatake K d)) w := by
  unfold bc
  rw [hw, PlacesOfExtension.aiE, PlacesOfExtension.aiE, mapSum, mapSum, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hu' : u.under (𝓞 F) = v := PlacesOfExtension.mem_fib.mp hu
  have hsplit : ∀ w' : Pl L, w'.under (𝓞 K) = u →
      w.asIdeal.inertiaDeg (𝓞 F) = u.asIdeal.inertiaDeg (𝓞 F) * w'.asIdeal.inertiaDeg (𝓞 K) := by
    intro w' hw'
    have h1 : w'.under (𝓞 F) = w.under (𝓞 F) := by rw [← underT (K := K) w', hw', hu', hw]
    rw [← degEq w w' h1, inertiaDeg_tower₂ (K := K) w', hw']
  have hfu : 0 < u.asIdeal.inertiaDeg (𝓞 F) := PlacesOfExtension.degPos u
  obtain ⟨w1, hw1⟩ := PlacesOfExtension.fibSurj (F := K) (K := L) u
  obtain ⟨δ, hd1, hδ⟩ := hK u hu' w1 hw1
  obtain ⟨y0, hy0⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < (Y u).card by rw [hY u hu']; exact he)
  have hcst : ∀ w' : Pl L, w'.under (𝓞 K) = u → w'.asIdeal.inertiaDeg (𝓞 K) = w1.asIdeal.inertiaDeg (𝓞 K) := by
    intro w' hw'
    have := (hsplit w' hw').symm.trans (hsplit w1 hw1)
    exact Nat.eq_of_mul_eq_mul_left hfu this
  have hL : ((Y u).bind (nthRoots (u.asIdeal.inertiaDeg (𝓞 F)))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) =
      Multiset.replicate (e * u.asIdeal.inertiaDeg (𝓞 F)) δ := by
    rw [Multiset.eq_replicate]
    constructor
    · rw [Multiset.card_map, Multiset.card_bind]
      simp [PlacesOfExtension.cardRoots, hY u hu']
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨y, hy, hr'⟩ := Multiset.mem_bind.1 hr
      have h2 := (mem_nthRoots hfu).1 hr'
      rw [hsplit w1 hw1, pow_mul, h2, hδ y hy]
  have hcardA : (automorphicInductionSatake K d u).card = Module.finrank K L := by
    rw [PlacesOfExtension.aiE, Multiset.card_sum, ← PlacesOfExtension.sum_inertiaDeg_fibre_eq_finrank (hU u hu')]
    apply Finset.sum_congr rfl
    intro w' hw'
    obtain ⟨δ', hd', -⟩ := hK u hu' w' (PlacesOfExtension.mem_fib.mp hw')
    rw [hd', Multiset.singleton_bind, PlacesOfExtension.cardRoots]
  have hR : ((automorphicInductionSatake K d u).bind (nthRoots (u.asIdeal.inertiaDeg (𝓞 F)))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) =
      Multiset.replicate (Module.finrank K L * u.asIdeal.inertiaDeg (𝓞 F)) δ := by
    rw [Multiset.eq_replicate]
    constructor
    · rw [Multiset.card_map, Multiset.card_bind]
      simp [PlacesOfExtension.cardRoots, hcardA]
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨s, hs, hr'⟩ := Multiset.mem_bind.1 hr
      have h2 := (mem_nthRoots hfu).1 hr'
      obtain ⟨w', hw', z, hz, hsz⟩ := PlacesOfExtension.mem_induction_iff.1 hs
      obtain ⟨δ', hd', hδ'⟩ := hK u hu' w' hw'
      rw [hd', Multiset.mem_singleton] at hz
      rw [hsplit w' hw', pow_mul, h2, hsz, hz, ← hδ' y0 hy0, hcst w' hw', hδ y0 hy0]
  rw [hL, hR, Multiset.nsmul_replicate, Multiset.nsmul_replicate]
  congr 1
  ring
end
end TransferCuspidality.BaseChangeInductionTower
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise Topology
noncomputable section
namespace TransferCuspidality.RestrictedCharacterContinuity
set_option linter.unusedSectionVars false

section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {Ω : Type} [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] [Algebra K Ω] [IsScalarTower K L Ω]

def resHom : Gal(Ω/L) →* Gal(Ω/K) where
  toFun (g : Ω ≃ₐ[L] Ω) := g.restrictScalars K
  map_one' := rfl
  map_mul' _ _ := rfl

theorem resCont : Continuous (resHom (K := K) (L := L) (Ω := Ω)) := by
  apply continuous_of_continuousAt_one
  intro s hs
  rw [map_one] at hs
  obtain ⟨E, hfin, hE⟩ := (krullTopology_mem_nhds_one_iff K (Ω) s).1 hs
  let b := Module.finBasis K E
  let T : Set Gal(Ω/L) := ⋂ i, (MulAction.stabilizer Gal(Ω/L) ((b i : E) : Ω) : Set _)
  have hT : IsOpen T := isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _
  have h1 : (1 : Gal(Ω/L)) ∈ T := Set.mem_iInter.2 fun i => Subgroup.one_mem _
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (hT.mem_nhds h1) ?_
  intro g hg
  apply hE
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hgi : ∀ i, g ((b i : E) : Ω) = ((b i : E) : Ω) := fun i =>
    (Set.mem_iInter.1 hg i)
  have hx' : (⟨x, hx⟩ : E) = ∑ i, (b.repr ⟨x, hx⟩ i) • b i := (b.sum_repr _).symm
  have hxx : x = ∑ i, (b.repr ⟨x, hx⟩ i) • ((b i : E) : Ω) := by
    have h := congrArg E.val hx'
    rw [map_sum] at h
    exact h
  change (g.restrictScalars K) x = x
  rw [hxx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, AlgEquiv.commutes]
  change _ * g _ = _
  rw [hgi i]

theorem chiCont {e : ℕ} (χ : Gal(Ω/L) →* ℂˣ) (θ : Gal(Ω/K) →* GL (Fin e) ℂ)
    (h : NonSolubleDescent.Over χ θ) : Continuous χ := by
  obtain ⟨hθ, he, -, hs⟩ := h
  have i0 : Fin e := ⟨0, he⟩
  have hent : Continuous fun g : Gal(Ω/L) => (θ (resHom g)).val i0 i0 :=
    Continuous.matrix_elem (Units.continuous_val.comp (hθ.comp resCont)) i0 i0
  have hval : ∀ g, (θ (resHom g)).val i0 i0 = ((χ g)⁻¹ : ℂˣ) := by
    intro g
    change (θ (g.restrictScalars K)).val i0 i0 = _
    rw [hs g]
    simp
  rw [Units.continuous_iff]
  constructor
  · have : (fun g => ((χ g : ℂˣ) : ℂ)) = fun g => (θ (resHom g⁻¹)).val i0 i0 := by
      funext g
      rw [hval, map_inv, inv_inv]
    change Continuous fun g => ((χ g : ℂˣ) : ℂ)
    rw [this]
    exact hent.comp continuous_inv
  · have : (fun g => (((χ g)⁻¹ : ℂˣ) : ℂ)) = fun g => (θ (resHom g)).val i0 i0 := by
      funext g; rw [hval]
    rw [this]
    exact hent
end
end TransferCuspidality.RestrictedCharacterContinuity
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Polynomial
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.FrobeniusChoiceIndependence
set_option linter.unusedSectionVars false

section
variable {F K Ω : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [Field Ω] [Algebra K Ω]

def term {e : ℕ} (θ : (Ω ≃ₐ[K] Ω) →* GL (Fin e) ℂ) (m : Pl K → ℂ) (σ : Pl K → Ω ≃ₐ[K] Ω) (u : Pl K) : Multiset ℂ :=
  (({m u} : Multiset ℂ).bind fun z => (θ (σ u)).val.charpoly.roots.map (z * ·)).bind
    (nthRoots (u.asIdeal.inertiaDeg (𝓞 F)))

theorem nsmulCancel (f : ℕ) (hf : 0 < f) (M M' : Multiset ℂ) (h : f • M = f • M') : M = M' := by
  ext z
  have := congrArg (Multiset.count z) h
  simp only [Multiset.count_nsmul] at this
  exact Nat.eq_of_mul_eq_mul_left hf this

theorem indep (f : Form F) (huniq : ∀ v a a', Sat v f.φ a → Sat v f.φ a' → a = a') {e : ℕ}
    (θ : (Ω ≃ₐ[K] Ω) →* GL (Fin e) ℂ) (m : Pl K → ℂ) (v : Pl F)
    (hv : ∀ σ : Pl K → Ω ≃ₐ[K] Ω, (∀ u : Pl K, u.under (𝓞 F) = v → NonSolubleDescent.IsFrobeniusOverPlace₂ u (σ u)) →
      Sat v f.φ (∑ᶠ u ∈ {u : Pl K | u.under (𝓞 F) = v}, term (F := F) θ m σ u))
    (σ0 : Pl K → Ω ≃ₐ[K] Ω) (h0 : ∀ u, NonSolubleDescent.IsFrobeniusOverPlace₂ u (σ0 u))
    (u : Pl K) (hu : u.under (𝓞 F) = v) (σ : Ω ≃ₐ[K] Ω) (h1 : NonSolubleDescent.IsFrobeniusOverPlace₂ u σ) :
    (θ (σ0 u)).val.charpoly.roots.map (m u * ·) = (θ σ).val.charpoly.roots.map (m u * ·) := by
  let s1 := Function.update σ0 u σ
  have hs1 : ∀ u' : Pl K, u'.under (𝓞 F) = v → NonSolubleDescent.IsFrobeniusOverPlace₂ u' (s1 u') := by
    intro u' _
    by_cases h : u' = u
    · subst h; simp [s1, h1]
    · simp [s1, h, h0]
  have e0 := hv σ0 (fun u' _ => h0 u')
  have e1 := hv s1 hs1
  have heq := huniq _ _ _ e0 e1
  rw [finsum_mem_eq_finite_toFinset_sum _ (PlacesOfExtension.fibFinite v),
    finsum_mem_eq_finite_toFinset_sum _ (PlacesOfExtension.fibFinite v)] at heq
  have hmem : u ∈ (PlacesOfExtension.fibFinite (K := K) v).toFinset := by simp [hu]
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at heq
  have hrest : ∑ x ∈ (PlacesOfExtension.fibFinite (K := K) v).toFinset.erase u, term (F := F) θ m σ0 x =
      ∑ x ∈ (PlacesOfExtension.fibFinite (K := K) v).toFinset.erase u, term (F := F) θ m s1 x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxu : x ≠ u := Finset.ne_of_mem_erase hx
    simp [term, s1, hxu]
  rw [hrest] at heq
  have ht := add_right_cancel heq
  have hf : 0 < u.asIdeal.inertiaDeg (𝓞 F) := PlacesOfExtension.degPos u
  have h2 := congrArg (Multiset.map (· ^ u.asIdeal.inertiaDeg (𝓞 F))) ht
  simp only [term, Multiset.singleton_bind, s1, Function.update_self] at h2
  rw [InducedFamilyMackeyFormula.bind_nth _ _ hf, InducedFamilyMackeyFormula.bind_nth _ _ hf] at h2
  exact nsmulCancel _ hf _ _ h2
end
end TransferCuspidality.FrobeniusChoiceIndependence
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.FrobeniusEigenvaluePowers
set_option linter.unusedSectionVars false

section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {Ω : Type} [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] [Algebra K Ω] [IsScalarTower K L Ω]

variable (L) in
include L in
theorem isGalois_over_intermediate : IsGalois K Ω := by
  have : Algebra.IsAlgebraic K (Ω) := Algebra.IsAlgebraic.trans K L (Ω)
  have : IsSepClosure K (Ω) := ⟨inferInstance, inferInstance⟩
  infer_instance

theorem frobAt [IsGalois K Ω] (u : Pl K) (P : Ideal (𝓞 (Ω))) (hPm : P.IsMaximal) (hlies : P.LiesOver u.asIdeal) :
    ∃ σ : Gal(Ω/K), ∀ x : 𝓞 (Ω),
      σ • x - x ^ Ideal.absNorm u.asIdeal ∈ P := by
  have hv : u.asIdeal.IsMaximal := u.isMaximal
  let _ := Ideal.Quotient.field u.asIdeal
  let _ := Ideal.Quotient.field P
  have hfin : Finite (𝓞 K ⧸ u.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ u.ne_bot
  let _ : Fintype (𝓞 K ⧸ u.asIdeal) := Fintype.ofFinite _
  have hint : Algebra.IsIntegral (𝓞 K ⧸ u.asIdeal) (𝓞 (Ω) ⧸ P) := inferInstance
  let Θ := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ u.asIdeal) (𝓞 (Ω) ⧸ P)
  obtain ⟨σ, -, hx⟩ := (ArtinSatoTate.profiniteHilbertTheory_holds K (Ω) P hPm.isPrime).2 Θ.toRingEquiv (fun a => by
    have h := Θ.commutes (Ideal.Quotient.mk u.asIdeal a)
    exact h)
  refine ⟨σ, fun x => ?_⟩
  rw [← Ideal.Quotient.eq, hx x, map_pow]
  have hq : Ideal.absNorm u.asIdeal = Fintype.card (𝓞 K ⧸ u.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [hq]
  rfl

theorem eigPow {e : ℕ} (M : Matrix (Fin e) (Fin e) ℂ) (f : ℕ) (lam : ℂ) (h : M ^ f = lam • 1) (z : ℂ)
    (hz : z ∈ M.charpoly.roots) : z ^ f = lam := by
  have h1 : z ∈ spectrum ℂ M := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hz)
  have h2 : z ^ f ∈ spectrum ℂ (M ^ f) := spectrum.pow_mem_pow M f h1
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    simp [Matrix.charpoly_isEmpty] at hz
  · have : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
    rw [h, ← Algebra.algebraMap_eq_smul_one, spectrum.scalar_eq] at h2
    exact h2
end
end TransferCuspidality.FrobeniusEigenvaluePowers
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.FrobeniusPowerCard
set_option linter.unusedSectionVars false

section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {Ω : Type} [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [IsGalois K L]

theorem quotient_mk_pow_smul_eq_pow (P : Ideal (𝓞 (Ω))) (σ : Gal(Ω/K)) (N : ℕ)
    (hσ : ∀ x : 𝓞 (Ω), σ • x - x ^ N ∈ P) (k : ℕ) (x : 𝓞 (Ω)) :
    Ideal.Quotient.mk P ((σ ^ k) • x) = Ideal.Quotient.mk P x ^ (N ^ k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul]
    have h1 : Ideal.Quotient.mk P (σ • ((σ ^ k) • x)) = Ideal.Quotient.mk P ((σ ^ k) • x) ^ N := by
      rw [← map_pow]; exact Ideal.Quotient.eq.2 (hσ _)
    rw [h1, ih, ← pow_mul, pow_succ]

theorem coeMap (g : Gal(Ω/K)) (y : 𝓞 L) :
    ((algebraMap (𝓞 L) (𝓞 (Ω)) ((g.restrictNormal L) • y) : 𝓞 (Ω)) :
      Ω) = ((g • algebraMap (𝓞 L) (𝓞 (Ω)) y : 𝓞 (Ω)) :
      Ω) := by
  change algebraMap L (Ω) ((g.restrictNormal L) (y : L)) = g (algebraMap L _ (y : L))
  exact AlgEquiv.restrictNormal_commutes g L (y : L)

theorem smulCoe (τ : Gal(Ω/L)) (x : 𝓞 (Ω)) :
    ((τ • x : 𝓞 (Ω)) : Ω) = τ (x : Ω) := rfl

theorem smulCoeK (σ : Gal(Ω/K)) (x : 𝓞 (Ω)) :
    ((σ • x : 𝓞 (Ω)) : Ω) = σ (x : Ω) := rfl

theorem inertTriv (w : Pl L) (he : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    Ideal.inertia Gal(L/K) w.asIdeal = ⊥ := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have : (w.under (𝓞 K)).asIdeal.IsMaximal := (w.under (𝓞 K)).isMaximal
  have : w.asIdeal.IsMaximal := w.isMaximal
  rw [← Subgroup.card_eq_one, Ideal.card_inertia_eq_ramificationIdxIn (w.under (𝓞 K)).asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx (w.under (𝓞 K)).asIdeal w.asIdeal Gal(L/K)]
  exact he

theorem powCard (w : Pl L) (y : 𝓞 L) : y ^ Ideal.absNorm w.asIdeal - y ∈ w.asIdeal := by
  have hw : w.asIdeal.IsMaximal := w.isMaximal
  let _ := Ideal.Quotient.field w.asIdeal
  have hfin : Finite (𝓞 L ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  let _ : Fintype (𝓞 L ⧸ w.asIdeal) := Fintype.ofFinite _
  have hq : Ideal.absNorm w.asIdeal = Fintype.card (𝓞 L ⧸ w.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [← Ideal.Quotient.eq, map_pow, hq]
  exact FiniteField.pow_card _

theorem powFrob (w : Pl L) (he : w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (P : Ideal (𝓞 (Ω))) (hP : P.IsPrime) (hlies : P.LiesOver w.asIdeal)
    (σ : Gal(Ω/K))
    (hσ : ∀ x : 𝓞 (Ω), σ • x - x ^ Ideal.absNorm (w.under (𝓞 K)).asIdeal ∈ P) :
    ∃ τ : Gal(Ω/L), τ.restrictScalars K = σ ^ w.asIdeal.inertiaDeg (𝓞 K) ∧ NonSolubleDescent.IsFrobeniusOverPlace₂ w τ := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have hNw : Ideal.absNorm (w.under (𝓞 K)).asIdeal ^ w.asIdeal.inertiaDeg (𝓞 K) = Ideal.absNorm w.asIdeal :=
    Ideal.absNorm_pow_inertiaDeg (R := 𝓞 K) (w.under (𝓞 K)).asIdeal w.asIdeal
  have hpow : ∀ x : 𝓞 (Ω), (σ ^ w.asIdeal.inertiaDeg (𝓞 K)) • x - x ^ Ideal.absNorm w.asIdeal ∈ P := by
    intro x
    rw [← Ideal.Quotient.eq, map_pow, quotient_mk_pow_smul_eq_pow P σ _ hσ, hNw]
  set g := (σ ^ w.asIdeal.inertiaDeg (𝓞 K)).restrictNormal L with hgdef
  have hg : g ∈ Ideal.inertia Gal(L/K) w.asIdeal := by
    intro y
    have h1 : g • y - y ^ Ideal.absNorm w.asIdeal ∈ w.asIdeal := by
      have hiff : ∀ z, z ∈ w.asIdeal ↔ algebraMap (𝓞 L) (𝓞 (Ω)) z ∈ P := fun z => by
        rw [hlies.over]; rfl
      rw [hiff]
      have e1 : algebraMap (𝓞 L) (𝓞 (Ω)) (g • y) =
          (σ ^ w.asIdeal.inertiaDeg (𝓞 K)) • algebraMap (𝓞 L) (𝓞 (Ω)) y :=
        RingOfIntegers.ext (coeMap _ y)
      rw [map_sub, map_pow, e1]
      exact hpow _
    have := add_mem h1 (powCard w y)
    rwa [sub_add_sub_cancel] at this
  have hg1 : g = 1 := by
    rw [inertTriv w he] at hg
    exact Subgroup.mem_bot.1 hg
  have hfix : ∀ l : L, (σ ^ w.asIdeal.inertiaDeg (𝓞 K)).toRingEquiv (algebraMap L (Ω) l) =
      algebraMap L (Ω) l := by
    intro l
    change (σ ^ w.asIdeal.inertiaDeg (𝓞 K)) (algebraMap L (Ω) l) = _
    rw [← AlgEquiv.restrictNormal_commutes, ← hgdef, hg1]
    rfl
  refine ⟨AlgEquiv.ofRingEquiv (f := (σ ^ w.asIdeal.inertiaDeg (𝓞 K)).toRingEquiv) hfix,
    AlgEquiv.ext fun x => rfl, P, hP, hlies.over.symm, fun x => ?_⟩
  exact hpow x
end
end TransferCuspidality.FrobeniusPowerCard
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.FrobeniusEigenvalueResidueDegree
set_option linter.unusedSectionVars false

section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {Ω : Type} [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [IsGalois K L]

theorem faith : FaithfulSMul (𝓞 L) (𝓞 (Ω)) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    intro a b h
    apply RingOfIntegers.ext
    exact (algebraMap L (Ω)).injective (congrArg (fun y : 𝓞 (Ω) =>
      (y : Ω)) h))

theorem exists_frobenius_eigenvalue_pow_inertiaDeg {e : ℕ} (θ : Gal(Ω/K) →* GL (Fin e) ℂ) (χ : Gal(Ω/L) →* ℂˣ)
    (hover : NonSolubleDescent.Over χ θ) (c : Pl L → ℂ) (w : Pl L) (hrec : ∀ τ, NonSolubleDescent.IsFrobeniusOverPlace₂ w τ → c w = χ τ)
    (he : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    ∃ σ : Gal(Ω/K), NonSolubleDescent.IsFrobeniusOverPlace₂ (w.under (𝓞 K)) σ ∧
      ∀ z ∈ (θ σ).val.charpoly.roots, z ^ w.asIdeal.inertiaDeg (𝓞 K) = (c w)⁻¹ := by
  have := faith (L := L) (Ω := Ω)
  have := FrobeniusEigenvaluePowers.isGalois_over_intermediate (K := K) L (Ω := Ω)
  have : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨P, hPm, hlies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (Ω)) w.asIdeal
  have hw : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have hlu : P.LiesOver (w.under (𝓞 K)).asIdeal := Ideal.LiesOver.trans P w.asIdeal _
  obtain ⟨σ, hσ⟩ := FrobeniusEigenvaluePowers.frobAt (w.under (𝓞 K)) P hPm hlu
  obtain ⟨τ, hτ, hfr⟩ := FrobeniusPowerCard.powFrob w he P hPm.isPrime hlies σ hσ
  refine ⟨σ, ⟨P, hPm.isPrime, hlu.over.symm, hσ⟩, fun z hz => ?_⟩
  have hs := hover.2.2.2 τ
  rw [hτ, map_pow, Units.val_pow_eq_pow_val] at hs
  rw [FrobeniusEigenvaluePowers.eigPow _ _ _ hs z hz, hrec τ hfr]
end
end TransferCuspidality.FrobeniusEigenvalueResidueDegree
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Polynomial
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.ScaledEigenvalueCard
set_option linter.unusedSectionVars false

theorem cardY {e : ℕ} (M : Matrix (Fin e) (Fin e) ℂ) (z : ℂ) : (M.charpoly.roots.map (z * ·)).card = e := by
  rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

end TransferCuspidality.ScaledEigenvalueCard

theorem TransferCuspidality.primeRank_baseChange_of_induced : TransferCuspidality.CuspidalityInputs → TransferCuspidality.AdjunctionInExtensions → TransferCuspidality.AdmissibleTransfers → TransferCuspidality.SubfieldAdmissible → TransferCuspidality.BaseChangeInductionTransitive → TransferCuspidality.RankOneAlmostUnramified → TransferCuspidality.AbsoluteGaloisCharacterReciprocity → TransferCuspidality.PrimeRankInducedBaseChange := by
  intro k adj trf suba trans rk1 continuous_galois_character_reciprocity F L _ _ _ _ _ hG hL f a hpar hp K μ e θ χ hμ hover hlift
  have := hG
  have hF := suba F L hL
  have hK := suba K L hL
  have hLL := suba L L hL
  have h6FL : BaseChangeExists F L := (trf.2 F L ⟨hF, hLL⟩).2
  have h6KL : BaseChangeExists K L := (trf.2 K L ⟨hK, hLL⟩).2
  have he : 0 < e := hover.2.1
  have Obj15 := k.l1 F K
  have Obj17 := k.l1 K L
  have Obj16 := k.l1 F L
  have L0L := k.l0 L
  obtain ⟨m, hm⟩ := rk1 K μ hμ
  obtain ⟨c, hc, hrec⟩ := continuous_galois_character_reciprocity L χ (RestrictedCharacterContinuity.chiCont χ θ hover)
  have := FrobeniusEigenvaluePowers.isGalois_over_intermediate (K := K) L (Ω := AlgebraicClosure L)
  let σ0 : Pl K → Gal(AlgebraicClosure L/K) := fun u => ((ArtinSatoTate.sanFrob K (AlgebraicClosure L) u).some.σ : _)
  have h0 : ∀ u, NonSolubleDescent.IsFrobeniusOverPlace₂ u (σ0 u) := by
    intro u
    let Φ := (ArtinSatoTate.sanFrob K (AlgebraicClosure L) u).some
    exact ⟨Φ.P, Φ.prime, Φ.lies.over.symm, Φ.frob⟩
  have huniq : ∀ v a a', Sat v f.φ a → Sat v f.φ a' → a = a' := (k.ops F).2.1 f
  let Y : Fam K := fun u => (θ (σ0 u)).val.charpoly.roots.map (m u * ·)
  let d : Fam L := tw c⁻¹ (bc L (sing m))
  have hU1 : ∀ᶠ u : Pl K in cofinite, ∀ w : Pl L, w.under (𝓞 K) = u →
      w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ ∀ τ, NonSolubleDescent.IsFrobeniusOverPlace₂ w τ → c w = χ τ := by
    filter_upwards [Obj17.unr, Obj17.down _ hrec] with u h1 h2
    exact fun w hw => ⟨h1 w hw, (h2 w hw).2⟩
  have hV := Obj15.down _ (hm.and hU1)
  have hgood : ∀ᶠ v : Pl F in cofinite, a v = automorphicInductionSatake F Y v ∧ ∀ w : Pl L, w.under (𝓞 F) = v →
      Module.finrank K L • bc L (automorphicInductionSatake F Y) w = e • bc L (automorphicInductionSatake F (automorphicInductionSatake K d)) w := by
    filter_upwards [hlift, hpar, hV] with v h1 h2 h3
    have hv' : ∀ σ : Pl K → Gal(AlgebraicClosure L/K), (∀ u : Pl K, u.under (𝓞 F) = v → NonSolubleDescent.IsFrobeniusOverPlace₂ u (σ u)) →
        Sat v f.φ (∑ᶠ u ∈ {u : Pl K | u.under (𝓞 F) = v}, FrobeniusChoiceIndependence.term (F := F) θ m σ u) :=
      fun σ hσ => h1 (fun u => {m u}) σ (fun u hu => ⟨(h3 u hu).1, hσ u hu⟩)
    refine ⟨?_, ?_⟩
    · have hS := hv' σ0 (fun u _ => h0 u)
      have := huniq v _ _ h2 hS
      rw [this]
      unfold automorphicInductionSatake
      simp only [FrobeniusChoiceIndependence.term, Multiset.singleton_bind, Y]
    · intro w hw
      refine BaseChangeInductionTower.pt e he Y d v (fun u _ => ScaledEigenvalueCard.cardY _ _) ?_ (fun u hu w hw => ((h3 u hu).2 w hw).1) w hw
      intro u hu w hw
      obtain ⟨hram, hrw⟩ := (h3 u hu).2 w hw
      obtain ⟨σ, hfr, hz⟩ := FrobeniusEigenvalueResidueDegree.exists_frobenius_eigenvalue_pow_inertiaDeg θ χ hover c w hrw hram
      rw [hw] at hfr
      refine ⟨c⁻¹ w * m u ^ w.asIdeal.inertiaDeg (𝓞 K), ?_, ?_⟩
      · simp [d, tw, bc, sing, hw]
      · intro y hy
        have hind := FrobeniusChoiceIndependence.indep f huniq θ m v hv' σ0 h0 u hu σ hfr
        change y ∈ (θ (σ0 u)).val.charpoly.roots.map (m u * ·) at hy
        rw [hind] at hy
        obtain ⟨z, hz', rfl⟩ := Multiset.mem_map.1 hy
        rw [mul_pow, hz z hz', Pi.inv_apply, mul_comm]
  have haY : Iso a (automorphicInductionSatake F Y) := hgood.mono fun v h => h.1
  have hpt : Iso (Module.finrank K L • bc L (automorphicInductionSatake F Y)) (e • bc L (automorphicInductionSatake F (automorphicInductionSatake K d))) := by
    unfold Iso
    filter_upwards [Obj16.up _ hgood] with w hw
    exact hw.2 w rfl
  have e1 : automorphicInductionSatake F (automorphicInductionSatake K d) = automorphicInductionSatake F d := (trans F K L).2 d
  rw [e1] at hpt
  have hI : Iso (Module.finrank K L • bc L a) (e • bc L (automorphicInductionSatake F d)) :=
    L0L.trans _ _ _ (RankOneMemberNotCuspidal.isoN L0L _ _ (Obj16.bcI _ _ haY) _) hpt
  have hmC : IsCuspidalFamily (sing m) := ⟨μ, hm⟩
  have hbA : Aut (bc L (sing m)) := (adj K L).bc h6KL _ ((k.dec K).ofCusp _ hmC)
  have hcinv : IsUnitaryHeckeCharacter₂ c⁻¹ := ((k.dec L).chr c hc).2.1
  have hdA : Aut d := (k.dec L).twA _ _ hcinv hbA
  have hd1 : Rank d 1 := RankOneMemberNotCuspidal.rankTw _ _ _ (Obj17.rank_baseChangeSatake _ _ ((k.l0 K).rankS m))
  obtain ⟨c', hc', hdc'⟩ := (k.dec L).rank1 d hdA hd1
  have hdC : IsCuspidalFamily d := (k.dec L).isoC _ _ (L0L.symm _ _ hdc') hc'
  exact RankOneMemberNotCuspidal.notCusp k (adj F L) h6FL hG f a hpar hp d hdC hd1 _ e he hI

end
end
