import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.OneGroupStatement

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem t0_fn (i : T0I) (j : T0J) : T0 := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9
  obtain ⟨B, i⟩ := i p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  choose f j using j p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  have ke := fun V l o O l' c => ((deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 V l o).2 O l' c).1
  generalize κ.range = G at *
  choose! m mB n i using i
  obtain ⟨U₁, ⟨l1, c1⟩, mx⟩ := (measure fun O => B - m O).wf.has_min {O | O ≤ U₀ ∧ IsOpenCharacteristicSubgroup O} ⟨U₀, le_rfl, h9⟩
  have key : ∀ O ≤ U₁, IsOpen (O : Set Q) → HoldsForDeepAutomorphismGroups p G fun K => ∀ V, O ≤ V → V ≤ U₁ → K ≤ HomologyTrivialStabilizer p G V ∧ f K V V ≤ m U₁ * V.relIndex U₀ ∧ m U₁ * V.relIndex U₀ ≤ f K U₁ V := fun O l o => by
    obtain ⟨W, w, c⟩ := exists_characteristic_le_of_proPSurfaceGroup h2 h3 ⟨O, o⟩
    have w1 : W ≤ U₁ := w.trans l
    refine (HoldsForDeepAutomorphismGroups.and (HoldsForDeepAutomorphismGroups.and (R := fun K => HoldsOffThinSet fun ψ : Pt p U₁ => hasPureChain (rs K U₁) ψ (R2' U₁ (rs K U₁) ψ) _ (ContinuousTwistedCocycles ψ) _) (R' := fun K => HoldsOffThinSet fun ψ : Pt p W => hasPureChain (rs K W) ψ (R2' W (rs K W) ψ) _ (ContinuousTwistedCocycles ψ) _) (i U₁ l1 c1) (i W (w1.trans l1) c))
      (R' := fun K => ∀ V, W ≤ V → V ≤ U₀ → K ≤ HomologyTrivialStabilizer p G V) ⟨W, 0, c, fun O' l' d _ c' V x y => (dr_le_self d).trans (ke V y (Subgroup.isOpen_mono x c.1) O' (l'.trans x) c')⟩).mono fun K ⟨⟨t1, t2⟩, k⟩ V x y => ?_
    replace x : W ≤ V := w.trans x
    replace j := fun V x y => j K V y (Subgroup.isOpen_mono x c.1) (k V x y)
    have ri : ∀ V ≤ U₀, ∀ V' ≤ V, W ≤ V' → V'.relIndex V * f K V V ≤ f K V V' := fun V y V' l' x => open_subgroup_induction_abelian_steps h2 (Subgroup.isOpen_mono x c.1) l' (fun T => W ≤ T → T.relIndex V * f K V V ≤ f K V T) (by simp) (fun T t S s r x => by
      rw [← Subgroup.relIndex_mul_relIndex S T V s.2.1 t, mul_assoc]
      exact (Nat.mul_le_mul_left _ (r (x.trans s.2.1))).trans (((j T (x.trans s.2.1) (t.trans y)).2 V t).2.2 S s (k S x (s.2.1.trans (t.trans y)))).1) x
    have := W.quotient_finite_of_isOpen c.1
    have : W.FiniteIndex := W.finiteIndex_of_finite_quotient
    have lm : m W ≤ m U₁ := by
      have : ¬ B - m W < B - m U₁ := mx W ⟨w1.trans l1, c⟩
      have := mB W (w1.trans l1) c
      omega
    refine ⟨k V x (y.trans l1), Nat.le_of_mul_le_mul_left ((ri V (y.trans l1) W x le_rfl).trans ((((j W le_rfl (w1.trans l1)).2 W le_rfl).1 V x).trans ?_)) (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero), le_trans ?_ (ri U₁ l1 V y x)⟩
    · rw [(j W le_rfl (w1.trans l1)).1 _ _ t2, mul_left_comm, Subgroup.relIndex_mul_relIndex W V U₀ x (y.trans l1)]
      exact Nat.mul_le_mul_right _ lm
    · rw [(j U₁ w1 l1).1 _ _ t1, mul_left_comm, Subgroup.relIndex_mul_relIndex V U₁ U₀ y l1]
  refine ⟨U₁, l1, c1, fun U l o => ⟨?_, fun O h M' M t r' r le e => ?_⟩⟩
  · obtain ⟨W, d, k⟩ := key U l o
    refine ⟨W, d, k.1, fun O' x s y z => ?_⟩
    obtain ⟨k1, k2, k3⟩ := k.2 O' x s y z U le_rfl l
    exact ((j _ U (l.trans l1) o k1).2 U₁ l).2.1 (k2.trans k3)
  obtain ⟨W, d, c, e⟩ := ev_and₂ (ev_and₂ r'.2 r.2) e
  obtain ⟨W', d', c', k⟩ := key O (h.2.1.trans l) h.1
  refine ⟨W ⊓ W', max d d', cr_inf₂ c c', fun O' x s y z => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ := e O' (x.trans inf_le_left) s (by omega) z
  replace k := k O' (x.trans inf_le_right) s (by omega) z
  obtain ⟨k1, -, k3⟩ := k U h.2.1 l
  obtain ⟨k4, k5, -⟩ := k O le_rfl (h.2.1.trans l)
  refine (((j _ U (l.trans l1) o k1).2 U₁ l).2.2 O h k4).2 ((((j _ O (h.2.1.trans (l.trans l1)) h.1 k4).2 O le_rfl).1 U₁ (h.2.1.trans l)).trans (k5.trans (le_trans ?_ (Nat.mul_le_mul_left _ k3)))) M' M t (fun ψ c => ⟨e1 ψ c, e2 ψ c⟩) le e3
  rw [mul_left_comm, Subgroup.relIndex_mul_relIndex O U U₀ h.2.1 (l.trans l1)]
end ProPGrothendieck.VirtuallySolubleAction
