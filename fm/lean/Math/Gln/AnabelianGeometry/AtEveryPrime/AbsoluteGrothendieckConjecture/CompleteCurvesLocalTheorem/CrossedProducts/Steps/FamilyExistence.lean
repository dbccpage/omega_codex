import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Steps.FamilyExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Statements.Tower


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Fm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

theorem eventually_scaled_step_approximant_atEveryPrime (hI : InAtEveryPrime p) (t : ℕ) {M M' : L0.ModAtEveryPrime X} {z0 : PtAtEveryPrime M} {z1 : PtAtEveryPrime M'} (s : StepAtEveryPrime z0 z1) (h0 : z0.Level) :
    ∀ᶠ N in atTop, IsFineStep₂AtEveryPrime t (s.pt N) (s.scale N) := by
  obtain ⟨⟨μ0, h1, h2⟩, ⟨C, h3⟩, h4⟩ := hI.step X M M' z0 z1 s
  have hp : (0 : ℝ) < (p : ℝ) ^ (-(t : ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have a1 := h3 (min μ0 ((p : ℝ) ^ (-(t : ℝ)))) (lt_min h1 hp) fun κ κ' a b c => h2 κ κ' a b (c.trans (min_le_left _ _))
  have a2 := Classical.epsilon_spec (hI.hi X M) z0 M' z1 s
  have a3 := (((hI.pair.2 X M).2.2 z0).2 M' M M' z1 z0 z1 s s).2.2
  filter_upwards [a1, a2, a3, h4 h0] with N b1 b2 b3 b4
  exact ⟨b4, ⟨_, C, min_le_right _ _, b1⟩, b2, b3⟩

theorem exists_scaling_exponents_step_atEveryPrime (hI : InAtEveryPrime p) (t : ℕ) {M M' : L0.ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')
    (e : Fin (M.d + 1) → ℕ) (h0 : (scAtEveryPrime z e).Level) :
    ∃ (e' : Fin (M'.d + 1) → ℕ) (h : ∀ j, e' (s.ι j) = e j), (∀ j, j ∉ Set.range s.ι → t ≤ e' j) ∧
      (∀ j j', j ∉ Set.range s.ι → j' ∉ Set.range s.ι → e' j = e' j') ∧ IsFineStep₂AtEveryPrime t (scAtEveryPrime z' e') (scSAtEveryPrime s e e' h) := by
  classical
  have h1 : ∀ j, Function.extend s.ι e (fun _ => 0) (s.ι j) = e j := fun j => s.ι.injective.extend_apply _ _ _
  obtain ⟨N, hN, hQ⟩ := ((eventually_ge_atTop t).and (eventually_scaled_step_approximant_atEveryPrime hI t (scSAtEveryPrime s e _ h1) h0)).exists
  have h2 : ∀ j, j ∉ Set.range s.ι → Function.extend s.ι e (fun _ => N) j = N := fun j hj =>
    Function.extend_apply' _ _ _ hj
  have h3 : ∀ j, Function.extend s.ι e (fun _ => N) (s.ι j) = e j := fun j => s.ι.injective.extend_apply _ _ _
  refine ⟨_, h3, fun j hj => (h2 j hj).symm ▸ hN, fun j j' a b => (h2 j a).trans (h2 j' b).symm, ?_⟩
  refine step_property_change_forms_atEveryPrime (IsFineStep₂AtEveryPrime t) _ ((scSAtEveryPrime s e _ h1).scale N) (scAtEveryPrime z' (Function.extend s.ι e fun _ => N)).c
    (funext fun j => ?_) _ _ (scSAtEveryPrime s e _ h3).hc hQ
  simp only [PtAtEveryPrime.scale, scAtEveryPrime]
  by_cases hj : j ∈ Set.range s.ι
  · rw [if_pos (show j ∈ Set.range (scSAtEveryPrime s e _ h1).ι from hj)]
    obtain ⟨i, rfl⟩ := hj
    rw [h1, h3, one_smul]
  · rw [if_neg (show j ∉ Set.range (scSAtEveryPrime s e _ h1).ι from hj), h2 j hj, Function.extend_apply' _ _ _ hj, pow_zero,
      one_smul]

theorem exists_crossedTowerApproximants_atEveryPrime (hI : InAtEveryPrime p) (S : ScAtEveryPrime A) : ∃ Φ : ApAtEveryPrime A, Φ.toScAtEveryPrime = S ∧ (∀ t, Φ.e t 0 = fun _ => 0) ∧
    (∀ t l, (Φ.zt t l).Level) ∧ ∀ t l, IsFineStep₂AtEveryPrime t (Φ.zt t (l + 1)) (Φ.st t l) := by
  choose f h1 h2 h3 h4 using fun t l (e : {e : S.J l → ℕ // (scAtEveryPrime (S.z l) e).Level}) => exists_scaling_exponents_step_atEveryPrime hI t (S.s l) e.1 e.2
  let E : ∀ t l : ℕ, {e : S.J l → ℕ // (scAtEveryPrime (S.z l) e).Level} := fun t l =>
    Nat.rec ⟨fun _ => 0, (scale_zero_eq_self_atEveryPrime (S.z 0)).symm ▸ S.lev0⟩ (fun l e => ⟨f t l e, (h4 t l e).1⟩) l
  exact ⟨⟨S, fun t l => (E t l).1, fun _ _ => rfl, fun t l => h1 t l (E t l), fun t l => h2 t l (E t l),
    fun t l => h3 t l (E t l)⟩, rfl, fun _ => rfl, fun t l => (E t l).2, fun t l => h4 t l (E t l)⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Fm

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Fm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

open Classical in
theorem approximantFamilyExists_holds₆_atEveryPrime (hI : InAtEveryPrime p) : ApproximantFamilyExistsAtEveryPrime p := by
  intro X A
  refine ⟨fun S => ?_, fun Φ => hI.cof X Φ.M Φ.k fun j => ⟨Φ.full j, ⟨_, Φ.lev 0 j⟩, Φ.kpos j, (Φ.s j).hV⟩⟩
  obtain ⟨Φ, rfl, e0, hlev, hQ⟩ := exists_crossedTowerApproximants_atEveryPrime hI S
  choose XX hXX using fun (l : ℕ) (e : Φ.J l → ℕ) => (hI.cl X (Φ.M l) (scAtEveryPrime (Φ.z l) e)).2.2.2.1
  have hsum := fun (l : ℕ) (e : Φ.J l → ℕ) => (hI.cl X (Φ.M l) (scAtEveryPrime (Φ.z l) e)).2.2.2.2.1 _ (hXX l e)
  have hcard : ∀ l e, (XX l e).card < (Φ.M l).R := fun l e => by
    have := Finset.card_nsmul_le_sum (XX l e) (scAtEveryPrime (Φ.z l) e).m 1 fun x hx => (hXX l e).1 x hx
    rw [smul_eq_mul, mul_one] at this
    exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le this) (hsum l e)
  choose n hn using fun l => exists_eventually_eq_of_eventually_lt (fun t => (XX l (Φ.e t l)).card) _ (Eventually.of_forall fun t => hcard l _)
  let en : ∀ (l : ℕ) (e : Φ.J l → ℕ), Fin (n l) → Φ.C l := fun l e x =>
    if h : (XX l e).card = n l then (((XX l e).equivFinOfCardEq h).symm x : (scAtEveryPrime (Φ.z l) e).G.CC) else 0
  have hen : ∀ l e, (XX l e).card = n l → Function.Injective (en l e) ∧ Finset.univ.image (en l e) = XX l e := by
    intro l e h
    have e1 : en l e = fun x => (((XX l e).equivFinOfCardEq h).symm x : (scAtEveryPrime (Φ.z l) e).G.CC) :=
      funext fun x => dif_pos h
    rw [e1]
    refine ⟨Subtype.val_injective.comp (Equiv.injective _), Finset.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
      exact Subtype.property _
    · exact Finset.mem_image.2 ⟨(XX l e).equivFinOfCardEq h ⟨x, hx⟩, Finset.mem_univ _, by simp⟩
  have hmem : ∀ l x, ∀ᶠ t in NonprincipalUltrafilter, en l (Φ.e t l) x ∈ XX l (Φ.e t l) := fun l x => (hn l).mono fun t ht =>
    (hen l _ ht).2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)
  choose m hm using fun l x => exists_eventually_eq_of_eventually_lt (fun t => (Φ.zt t l).m (en l (Φ.e t l) x)) (Φ.M l).R
    ((hmem l x).mono fun t ht => by
      have h1 := Finset.single_le_sum (f := (Φ.zt t l).m) (fun _ _ => Nat.zero_le _) ht
      have h2 := hsum l (Φ.e t l)
      exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le h1) h2)
  have hcl : ∀ l (x' : Fin (n (l + 1))), ∃ u : Fin (n l) × (Fin (Φ.M l).h → ZMod (p ^ Φ.k l)), ∀ᶠ t in NonprincipalUltrafilter,
      (Φ.st t l).Clu (en (l + 1) (Φ.e t (l + 1)) x')
        (en l (Φ.e t l) u.1 + show Φ.C l from (Φ.zt t l).β fun i => ((u.2 i).val : ℤ_[p])) := fun l x' => by
    haveI : NeZero (p ^ Φ.k l) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    refine Ultrafilter.eventually_exists_iff.1 ?_
    filter_upwards [hmem (l + 1) x', hn l] with t h1 h2
    obtain ⟨μ, C, -, h3⟩ := (hQ t l).2.1
    obtain ⟨x, h4, r, h5⟩ := exists_representative_cluster_atEveryPrime (Φ.st t l) h3 (hXX l _) ((hXX (l + 1) _).1 _ h1)
    rw [← (hen l _ h2).2] at h4
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h4
    exact ⟨(u, r), h5⟩
  choose u hu using hcl
  exact ⟨⟨Φ, hlev, fun t l => (hQ t l).2.1, fun t l => (hQ t l).2.2.1, fun t l => (hQ t l).2.2.2, n,
    fun l x t => en l (Φ.e t l) x, fun l => (hn l).mono fun t ht => ⟨(hen l _ ht).1, (hen l _ ht).2.symm ▸ hXX l _⟩,
    fun x t => by simp only [e0], m, hm, fun l x' => (u l x').1, fun l x' i => ((u l x').2 i).val, hu⟩, rfl⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Fm

end
