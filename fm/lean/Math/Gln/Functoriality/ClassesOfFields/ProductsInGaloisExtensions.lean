import Gln.Functoriality.ClassesOfFields.SeparationOfCharacters
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.ExactLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ExactTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ConjugateSystems
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinSoluble.H.Up
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.N
open SolubleTowers.Qb (FiniteLevelCharacters GaloisCosetSpace FourFieldConfiguration lm cj)
open SolubleTowers.M (I Z ws)
variable {k M : Fld} [NumberField k] [NumberField M]

abbrev AlgebraicIntegerMaximalIdeal : Type := {P : Ideal Zb // P.IsMaximal}
abbrev pl (k : Fld) [NumberField k] (p : AlgebraicIntegerMaximalIdeal) : AutomorphicTensorProduct.Pl k := (PolarisedDeformation.pt k p.1 p.2).v

variable (M) in
def rd : PrimeIndexedFunctionSystem →+* ∀ p : AlgebraicIntegerMaximalIdeal, WW M p.1 → ℂ := ⟨⟨⟨fun Θ p g => Θ p.1 g, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

@[reducible] def act : MulAction (FiniteLevelCharacters M) (CF M) := (Qb.exAct (K := M) I ws art syA).choose
attribute [local instance] act

def toG {p : AlgebraicIntegerMaximalIdeal} : WW M p.1 →* Gal M := Subgroup.inclusion fun _ => InductionMatching.W_le p.1 p.2

def chr : FiniteLevelCharacters M →* ∀ p : AlgebraicIntegerMaximalIdeal, WW M p.1 → ℂ := ⟨⟨fun χ _ g => χ.1 (toG g), rfl⟩, fun _ _ => rfl⟩

theorem rd_cS_eq_chr (χ : FiniteLevelCharacters M) : rd M (cS M χ.1) = chr χ := by
  funext p g
  exact (DeepCharacterCliffordTheory.cS_of p.2 g.2).trans (subgroupExtendByZero_of_mem₂ _ (toG g).2)

theorem isobaricParameter_zero₂ : wS (0 : Isob M) = 0 := by simpa using (ws M 0 0).2.1

theorem sum_isobaricParameter (A : Isob M) : (A.map fun y => rd M (wS {y})).sum = rd M (wS A) := by
  induction A using Multiset.induction_on with
  | empty => simp [isobaricParameter_zero₂]
  | cons a A ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, ← Multiset.singleton_add, (ws M {a} A).2.1, map_add]

variable (M) in
def small (p : AlgebraicIntegerMaximalIdeal) : Filter (WW M p.1) where
  sets := {s | ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ u : WW M p.1, u.1 ∈ Ine p.1 → u.1 ∈ Gal N → u ∈ s}
  univ_sets := ⟨⊥, inferInstance, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨N, f, h⟩ le => ⟨N, f, fun u a b => le (h u a b)⟩
  inter_sets := fun ⟨N, _, h⟩ ⟨N', _, h'⟩ =>
    ⟨N ⊔ N', inferInstance, fun u a b => ⟨h u a (Gal_anti le_sup_left b), h' u a (Gal_anti le_sup_right b)⟩⟩

theorem smooth {p : AlgebraicIntegerMaximalIdeal} {n θ} (h : IsCh M p.1 n θ) : ∀ᶠ u : WW M p.1 in small M p, ∀ g : WW M p.1, θ (g * u).1 = θ g.1 := by
  obtain ⟨ρ, ⟨N, f, s⟩, rfl⟩ := h
  refine ⟨N, f, fun u a b g => ?_⟩
  rw [WeilDeligneTheory.ch, SolubleArtinAutomorphy.e0, SolubleArtinAutomorphy.e0, map_mul, s u ⟨a, (toG u).2⟩ b, mul_one]

theorem const_on_inertia_iff (p : AlgebraicIntegerMaximalIdeal) (θ : G → ℂ) : Qb.IsConstantOnInertia (PolarisedDeformation.pt M p.1 p.2) θ ↔ ∀ g : WW M p.1, g.1 ∈ Ine p.1 → θ g = θ 1 :=
  ⟨fun h g a => h g ⟨a, (toG g).2⟩, fun h g a => h ⟨g, (weil.le (PolarisedDeformation.pt M p.1 p.2)).1 a⟩ a.1⟩

def ctx (h : k ≤ M) : CharacterSeparation₃.Ctx (FiniteLevelCharacters M) (CF M) (AutomorphicTensorProduct.Pl k) fun p : AlgebraicIntegerMaximalIdeal => WW M p.1 where
  b := pl k
  I p := {g | g.1 ∈ Ine p.1}
  J := small M
  c := chr
  w y := rd M (wS {y})
  inf s hs := by
    have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
    obtain ⟨v, m⟩ := nonempty_of_mem hs
    obtain ⟨P, hP, rfl⟩ := S1.ex_pt v
    exact ⟨⟨P, hP⟩, m⟩
  I_mem p := ⟨⊥, inferInstance, fun _ a _ => a⟩
  c_mul χ p g u := by simp [chr]
  w_smul χ y := by
    rw [← rd_cS_eq_chr, ← map_mul, mul_comm]
    exact congrArg _ ((Qb.exAct (K := M) I ws art syA).choose_spec χ y)
  w_one y p := by
    obtain ⟨ρ, -, e⟩ : IsCh M p.1 _ _ := (ws M {y} 0).1.1 p.1 p.2
    show wS {y} p.1 (1 : WW M p.1) ≠ 0
    rw [e, WeilDeligneTheory.ch, SolubleArtinAutomorphy.e0, map_one, Matrix.trace_one, Fintype.card_fin]
    simpa [rank] using y.2.ne'
  smooth_character y p := smooth ((ws M {y} 0).1.1 p.1 p.2)
  strongMultiplicityOne₁₅ A B e := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I M A B <| by
    filter_upwards [UnitarityOfLifts.all_sph I.glob A, UnitarityOfLifts.all_sph I.glob B, BaseChangeAndInduction.eventually_placeUnder (h := h) e] with v a b e
    obtain ⟨P, hP, rfl⟩ := S1.ex_pt v
    have e := e ⟨P, hP⟩ (S1.under_place_eq h P hP).symm
    rw [sum_isobaricParameter, sum_isobaricParameter] at e
    exact InductionMatching.sat_eq (k := M) P hP fun g hg =>
      (SystemsOfFormsBasic.weilSystem_spherical_eq_satake_sum I Z A P hP a hg).symm.trans ((congrFun e ⟨g, hg⟩).trans (SystemsOfFormsBasic.weilSystem_spherical_eq_satake_sum I Z B P hP b hg))
  mem A p c y m := by
    rw [sum_isobaricParameter] at c
    exact (const_on_inertia_iff p _).1 (Qb.isConstantOnInertia_singleton_of_mem ws p.2 A ((const_on_inertia_iff p _).2 c) y m)

variable (g : GalOver k M)
include g

theorem st : FourFieldConfiguration k M k M := ⟨le_rfl, g, g.1, le_rfl, fun _ _ h => h⟩

theorem good_chr (χ : FiniteLevelCharacters M) : chr χ ∈ (ctx g.1).Good := by
  obtain ⟨N, f, h⟩ := χ.2
  refine ⟨fun p => ⟨N, f, fun u _ b x => by simp [chr, h (toG u) b]⟩, ?_⟩
  show ∀ᶠ r : AutomorphicTensorProduct.Pl k in cofinite, ∀ p : AlgebraicIntegerMaximalIdeal, pl k p = r → _ ∈ (ctx g.1).UnramifiedSubring p
  filter_upwards [ClassFieldsTheory.A.ram_ae k N]
  rintro _ a p rfl u m
  simp [chr, h (toG u) (a p.1 (PolarisedDeformation.pt k p.1 p.2).ov m)]

def conj (A : Isob M) (i : GaloisCosetSpace k M) : ∀ p : AlgebraicIntegerMaximalIdeal, WW M p.1 → ℂ := rd M fun P => cj (wS A) P i

theorem good_conj (A : Isob M) (i : GaloisCosetSpace k M) : conj A i ∈ (ctx g.1).Good := by
  refine ⟨fun p => smooth (Qb.isCharacter_conj_system g (ws M A 0).1 p.2 i.out.2), ?_⟩
  show ∀ᶠ r : AutomorphicTensorProduct.Pl k in cofinite, ∀ p : AlgebraicIntegerMaximalIdeal, pl k p = r → _ ∈ (ctx g.1).UnramifiedSubring p
  filter_upwards [(BaseChangeAndInduction.eventually_iff_forall_placesOver (h := g.1)).1 (UnitarityOfLifts.all_sph I.glob A)]
  rintro _ a p rfl u m
  have hP := DeepCharacterCliffordTheory.mx p.2 (i.out : G)⁻¹
  have s := a (PolarisedDeformation.pt M _ hP).v (AutomorphicTensorProduct.mem_placesOver₅.2 ((S1.under_place_eq g.1 _ hP).trans (Qb.place_smul_eq_of_mem_gal₃ p.2 (inv_mem i.out.2))))
  refine ((Qb.isUnramifiedWithClasses_satake I Z hP s).cn _ ⟨Qb.inv_conj_mem_inertia m, Qb.inv_conj_mem_gal g i.out.2 _ (toG u).2⟩).trans ?_
  exact congrArg (wS A _) (by simp)

theorem deep : (ctx g.1).Deep (lm (st g)) := by
  rintro p r ne t ⟨N₀, _, ht⟩
  obtain ⟨N, f, le, nr⟩ := exists_normal (N₀ ⊔ M)
  have lM := le_sup_right.trans le
  obtain ⟨ψ, fl, d, un⟩ := deep_characters_unramified_at_places xH art k M g.1 N {p.1} {r} ⟨f, ⟨g.1.trans lM, fun s _ => nr s⟩, lM⟩ fun P m => by
    obtain rfl := Finset.mem_singleton.1 m
    exact ⟨p.2, fun m => ne (Finset.mem_singleton.1 m)⟩
  refine ⟨⟨ψ, fl⟩, fun i q e u m => ?_, fun i j n => ?_⟩
  · rw [CharacterSeparation₃.Ctx.c_one]
    exact congrArg Units.val (un _ (DeepCharacterCliffordTheory.mx q.2 (i.out : G)⁻¹) (Finset.mem_singleton.2 ((Qb.place_smul_eq_of_mem_gal₃ q.2 (inv_mem i.out.2)).trans e))
      ⟨_, Qb.inv_conj_mem_gal g i.out.2 _ (toG u).2⟩ (Qb.inv_conj_mem_inertia m))
  obtain ⟨u, m, h⟩ := d _ (Finset.mem_singleton_self _) _ i.out.2 _ j.out.2 fun m => n (by
    rw [← i.out_eq, ← j.out_eq]; exact QuotientGroup.eq.2 m)
  have uM := Gal_anti lM m.2
  refine ⟨⟨u, (weil.le (PolarisedDeformation.pt M p.1 p.2)).1 ⟨m.1, uM⟩⟩, ht _ m.1 (Gal_anti (le_sup_left.trans le) m.2), fun e => h ?_⟩
  rw [subgroupExtendByZero_of_mem₂ _ (Qb.inv_conj_mem_gal g i.out.2 _ uM), subgroupExtendByZero_of_mem₂ _ (Qb.inv_conj_mem_gal g j.out.2 _ uM)]
  exact congrArg Units.val (inv_mul_eq_one.1 (Units.ext e)).symm

theorem mackey (ai : AIx k M) {A : Isob M} (u : AutomorphicTensorProduct.Unit A) (ψ : FiniteLevelCharacters M) :
    ∃ B : Isob k, AutomorphicTensorProduct.Unit B ∧ rd M (wS B) = ∑ i, chr (lm (st g) i ψ) * conj A i := by
  obtain ⟨μ, a, uμ⟩ := SystemInvariantPart.exists_unitary_artin_heckeChar art ψ.2
  obtain ⟨B, uB, e⟩ := ai _ (CuspFormLocalComponents₂.unitary_isobaricTwist uμ u)
  refine ⟨B, uB, ?_⟩
  rw [e, (ws M A A).2.2.2.1 ψ.1 μ ψ.2 a]
  funext p x
  refine (congrFun (Qb.ind_eq (st g) (ws M A 0).1 p.2 ψ) x).trans ?_
  simp only [Finset.sum_apply, ← rd_cS_eq_chr]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit g in
theorem conj_one (A : Isob M) : conj A (QuotientGroup.mk 1 : GaloisCosetSpace k M) = rd M (wS A) := by
  have m := DeepCharacterCliffordTheory.q_eq (QuotientGroup.out_eq' (QuotientGroup.mk 1 : GaloisCosetSpace k M))
  funext p x
  have := (ws M A 0).1.2.2 _ m p.1 x
  simp only [OneMemClass.coe_one, mul_one, inv_inv] at this
  exact this

theorem exists_product_of_exact_transfers (ai : AIx k M) (bc : ∀ A : Isob k, ∃ A' : Isob M, wS A' = CharacterSystemRestriction M (wS A))
    (tp : ∀ X Y : Isob k, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Y → ∃ B : Isob k, wS B = wS X * wS Y)
    (X Y : Isob M) (uX : AutomorphicTensorProduct.Unit X) (uY : AutomorphicTensorProduct.Unit Y) : ∃ B : Isob M, wS B = wS X * wS Y := by
  have sep := (ctx g.1).sep (lm (st g)) (good_chr g) (deep g)
  let o : GaloisCosetSpace k M := QuotientGroup.mk 1
  have key : (ctx g.1).Aut (conj X o * conj Y o) := by
    refine sep (fun j => conj X o * conj Y j) (fun j => mul_mem (good_conj g X o) (good_conj g Y j)) (fun ψ' => ?_) o
    simp only [mul_left_comm _ (conj X o), ← Finset.mul_sum]
    refine sep (fun i => conj X i * ∑ j, chr (lm (st g) j ψ') * conj Y j)
      (fun i => mul_mem (good_conj g X i) (sum_mem fun j _ => mul_mem (good_chr g _) (good_conj g Y j))) (fun ψ => ?_) o
    obtain ⟨A, uA, a⟩ := mackey g ai uX ψ
    obtain ⟨B, uB, b⟩ := mackey g ai uY ψ'
    obtain ⟨C, c⟩ := tp A B uA uB
    obtain ⟨D, d⟩ := bc C
    refine ⟨D, (sum_isobaricParameter D).trans ?_⟩
    have : rd M (CharacterSystemRestriction M (wS C)) = rd M (wS C) := by
      funext p x
      exact (restrictConjCharacter_of_mem x.2).trans (congrArg (wS C p.1) (by simp))
    rw [d, this, c, map_mul, a, b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  obtain ⟨B, e⟩ := key
  have e := (sum_isobaricParameter B).symm.trans e
  rw [conj_one, conj_one] at e
  refine ⟨B, ?_⟩
  funext P x
  by_cases hP : P.IsMaximal
  swap; · simp [wS, hP]
  by_cases m : x ∈ WW M P
  · exact congrFun (congrFun e ⟨P, hP⟩) ⟨x, m⟩
  · simp [SystemInvariantPart.characterSystem_eq_zero_off_weilGroup (ws M B 0).1 m, SystemInvariantPart.characterSystem_eq_zero_off_weilGroup (ws M X 0).1 m]

end ArtinSoluble.H.Up
