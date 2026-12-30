import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.ScalingLemmas

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Fm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase}

theorem step_property_change_forms {M M' : L0.Mod X} {z0 : Pt M} (Q : ∀ z1 : Pt M', Step z0 z1 → Prop) (z1 : Pt M') (s : Step z0 z1)
    (c : Fin (M'.d + 1) → Fin M'.h → ℂ_[p]) (h : c = z1.c) (wt : ∀ j, M'.ClosedFormHasWeight 1 (c j)) (ind : LinearIndependent ℂ_[p] c)
    (hc : ∀ j a, form (c (s.ι j)) a = form (z0.c j) (s.π a)) (hQ : Q z1 s) :
    Q ⟨c, wt, ind, z1.G⟩ ⟨s.k, s.hV, s.π, s.hπ, s.ι, hc, s.φ, s.φ_norm, s.mapCompEmbedding, s.φ_θ⟩ := by
  subst h
  exact hQ

theorem scale_zero_eq_self {M : L0.Mod X} (z : Pt M) : sc z (fun _ => 0) = z := by
  have h : ∀ (c : Fin (M.d + 1) → Fin M.h → ℂ_[p]) (_ : c = z.c) wt ind, (⟨c, wt, ind, z.G⟩ : Pt M) = z := by
    intro c h wt ind
    subst h
    rfl
  exact h _ (funext fun j => by simp) _ _

def IsFineStep₂ (t : ℕ) {M M' : L0.Mod X} {z0 : Pt M} (z1 : Pt M') (s : Step z0 z1) : Prop :=
  z1.Level ∧ (∃ μ C : ℝ, μ ≤ (p : ℝ) ^ (-(t : ℝ)) ∧ s.Fine μ C) ∧
  (∀ x', z1.Cl x' → ∀ i j, ‖z1.eta x' i (s.ι j)‖ ≤ (p : ℝ) ^ ((s.k : ℝ) + cH M)) ∧
  ∀ (T : Tr z0 z0) (T' : Tr z1 z1) (v : X.F), T'.y.Conj v → s.Compat s T T' → ∀ x' κ, z1.Cl x' →
    s.Clu x' κ → s.Clu (T'.map x') (T.map κ)

theorem eventually_isFineStep_scale₂ (hI : In p) (t : ℕ) {M M' : L0.Mod X} {z0 : Pt M} {z1 : Pt M'} (s : Step z0 z1) (h0 : z0.Level) :
    ∀ᶠ N in atTop, IsFineStep₂ t (s.pt N) (s.scale N) := by
  obtain ⟨⟨μ0, h1, h2⟩, ⟨C, h3⟩, h4⟩ := hI.step X M M' z0 z1 s
  have hp : (0 : ℝ) < (p : ℝ) ^ (-(t : ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have a1 := h3 (min μ0 ((p : ℝ) ^ (-(t : ℝ)))) (lt_min h1 hp) fun κ κ' a b c => h2 κ κ' a b (c.trans (min_le_left _ _))
  have a2 := Classical.epsilon_spec (hI.hi X M) z0 M' z1 s
  have a3 := (((hI.pair.2 X M).2.2 z0).2 M' M M' z1 z0 z1 s s).2.2
  filter_upwards [a1, a2, a3, h4 h0] with N b1 b2 b3 b4
  exact ⟨b4, ⟨_, C, min_le_right _ _, b1⟩, b2, b3⟩

theorem exists_exponents_isFineStep₂ (hI : In p) (t : ℕ) {M M' : L0.Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z')
    (e : Fin (M.d + 1) → ℕ) (h0 : (sc z e).Level) :
    ∃ (e' : Fin (M'.d + 1) → ℕ) (h : ∀ j, e' (s.ι j) = e j), (∀ j, j ∉ Set.range s.ι → t ≤ e' j) ∧
      (∀ j j', j ∉ Set.range s.ι → j' ∉ Set.range s.ι → e' j = e' j') ∧ IsFineStep₂ t (sc z' e') (scS s e e' h) := by
  classical
  have h1 : ∀ j, Function.extend s.ι e (fun _ => 0) (s.ι j) = e j := fun j => s.ι.injective.extend_apply _ _ _
  obtain ⟨N, hN, hQ⟩ := ((eventually_ge_atTop t).and (eventually_isFineStep_scale₂ hI t (scS s e _ h1) h0)).exists
  have h2 : ∀ j, j ∉ Set.range s.ι → Function.extend s.ι e (fun _ => N) j = N := fun j hj =>
    Function.extend_apply' _ _ _ hj
  have h3 : ∀ j, Function.extend s.ι e (fun _ => N) (s.ι j) = e j := fun j => s.ι.injective.extend_apply _ _ _
  refine ⟨_, h3, fun j hj => (h2 j hj).symm ▸ hN, fun j j' a b => (h2 j a).trans (h2 j' b).symm, ?_⟩
  refine step_property_change_forms (IsFineStep₂ t) _ ((scS s e _ h1).scale N) (sc z' (Function.extend s.ι e fun _ => N)).c
    (funext fun j => ?_) _ _ (scS s e _ h3).hc hQ
  simp only [Pt.scale, sc]
  by_cases hj : j ∈ Set.range s.ι
  · rw [if_pos (show j ∈ Set.range (scS s e _ h1).ι from hj)]
    obtain ⟨i, rfl⟩ := hj
    rw [h1, h3, one_smul]
  · rw [if_neg (show j ∉ Set.range (scS s e _ h1).ι from hj), h2 j hj, Function.extend_apply' _ _ _ hj, pow_zero,
      one_smul]

theorem exists_towerApproximants_isFineStep (hI : In p) (S : Sc A) : ∃ Φ : Ap A, Φ.toSc = S ∧ (∀ t, Φ.e t 0 = fun _ => 0) ∧
    (∀ t l, (Φ.zt t l).Level) ∧ ∀ t l, IsFineStep₂ t (Φ.zt t (l + 1)) (Φ.st t l) := by
  choose f h1 h2 h3 h4 using fun t l (e : {e : S.J l → ℕ // (sc (S.z l) e).Level}) => exists_exponents_isFineStep₂ hI t (S.s l) e.1 e.2
  let E : ∀ t l : ℕ, {e : S.J l → ℕ // (sc (S.z l) e).Level} := fun t l =>
    Nat.rec ⟨fun _ => 0, (scale_zero_eq_self (S.z 0)).symm ▸ S.lev0⟩ (fun l e => ⟨f t l e, (h4 t l e).1⟩) l
  exact ⟨⟨S, fun t l => (E t l).1, fun _ _ => rfl, fun t l => h1 t l (E t l), fun t l => h2 t l (E t l),
    fun t l => h3 t l (E t l)⟩, rfl, fun _ => rfl, fun t l => (E t l).2, fun t l => h4 t l (E t l)⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Fm
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Fm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase}

theorem exists_representative_cluster {M M' : L0.Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z') {μ C : ℝ} (h : s.Fine μ C)
    {XX : Finset z.G.CC} (hX : z.Reps XX) {x' : z'.G.CC} (hx : z'.Cl x') :
    ∃ x ∈ XX, ∃ r : Fin M.h → ZMod (p ^ s.k), s.Clu x' (x + z.β fun i => ((r i).val : ℤ_[p])) := by
  obtain ⟨κ, h1, -⟩ := h.2.2.2.1 x' hx
  obtain ⟨x, h2, a, rfl⟩ := hX.2.2 κ h1.1
  have : ∀ i, ∃ b : ℤ_[p], ((PadicInt.toZModPow s.k (a i)).val : ℤ_[p]) - a i = (p : ℤ_[p]) ^ s.k * b := fun i => by
    haveI : NeZero (p ^ s.k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    refine Ideal.mem_span_singleton.1 ?_
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  choose b hb using this
  refine ⟨x, h2, fun i => PadicInt.toZModPow s.k (a i), _, b, h1, ?_⟩
  rw [add_assoc, ← top_beta_add]
  congr 2
  funext i
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hb]
  ring

open Classical in
theorem approximantFamilyExists_holds₅ (hI : In p) : ApproximantFamilyExists p := by
  intro X A
  refine ⟨fun S => ?_, fun Φ => hI.cof X Φ.M Φ.k fun j => ⟨Φ.full j, ⟨_, Φ.lev 0 j⟩, Φ.kpos j, (Φ.s j).hV⟩⟩
  obtain ⟨Φ, rfl, e0, hlev, hQ⟩ := exists_towerApproximants_isFineStep hI S
  choose XX hXX using fun (l : ℕ) (e : Φ.J l → ℕ) => (hI.cl X (Φ.M l) (sc (Φ.z l) e)).2.2.2.1
  have hsum := fun (l : ℕ) (e : Φ.J l → ℕ) => (hI.cl X (Φ.M l) (sc (Φ.z l) e)).2.2.2.2.1 _ (hXX l e)
  have hcard : ∀ l e, (XX l e).card < (Φ.M l).R := fun l e => by
    have := Finset.card_nsmul_le_sum (XX l e) (sc (Φ.z l) e).m 1 fun x hx => (hXX l e).1 x hx
    rw [smul_eq_mul, mul_one] at this
    exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le this) (hsum l e)
  choose n hn using fun l => exists_eventually_eq_of_eventually_lt (fun t => (XX l (Φ.e t l)).card) _ (Eventually.of_forall fun t => hcard l _)
  let en : ∀ (l : ℕ) (e : Φ.J l → ℕ), Fin (n l) → Φ.C l := fun l e x =>
    if h : (XX l e).card = n l then (((XX l e).equivFinOfCardEq h).symm x : (sc (Φ.z l) e).G.CC) else 0
  have hen : ∀ l e, (XX l e).card = n l → Function.Injective (en l e) ∧ Finset.univ.image (en l e) = XX l e := by
    intro l e h
    have e1 : en l e = fun x => (((XX l e).equivFinOfCardEq h).symm x : (sc (Φ.z l) e).G.CC) :=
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
    obtain ⟨x, h4, r, h5⟩ := exists_representative_cluster (Φ.st t l) h3 (hXX l _) ((hXX (l + 1) _).1 _ h1)
    rw [← (hen l _ h2).2] at h4
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h4
    exact ⟨(u, r), h5⟩
  choose u hu using hcl
  exact ⟨⟨Φ, hlev, fun t l => (hQ t l).2.1, fun t l => (hQ t l).2.2.1, fun t l => (hQ t l).2.2.2, n,
    fun l x t => en l (Φ.e t l) x, fun l => (hn l).mono fun t ht => ⟨(hen l _ ht).1, (hen l _ ht).2.symm ▸ hXX l _⟩,
    fun x t => by simp only [e0], m, hm, fun l x' => (u l x').1, fun l x' i => ((u l x').2 i).val, hu⟩, rfl⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Fm
end
