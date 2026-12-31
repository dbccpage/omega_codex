import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PolynomialFunctions.OrbitUpperBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.B ProPGrothendieck.SurfaceGroupOuterActions.C
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
section
variable {Q A : Type} [Group Q] [AddCommGroup A] (O : Subgroup Q)
def lyV (k : ℕ) (f : Q → A) : Prop := ∀ x y (l : List O), l.length = k → IteratedDifference₂ (l.map O.subtype) (fun v => f (x * v)) y = 0
theorem Dl_translate_comm (l' l : List Q) (f : Q → A) (y : Q) : ∀ x, IteratedDifference₂ l' (fun v => IteratedDifference₂ l f (x * v)) y = IteratedDifference₂ l (fun x => IteratedDifference₂ l' (fun v => f (x * v)) y) x := by
  induction l with
  | nil => exact fun _ => rfl
  | cons a l ih =>
    intro x
    simp only [IteratedDifference₂]
    rw [← ih, ← ih]
    simp only [mul_assoc]
    exact congrFun (iteratedDifference_sub₅ l' _ _) y
theorem differenceDegreeBelow_mul [O.Normal] {c : ℕ} (h : ∀ f : Q ⧸ O → A, differenceDegreeBelow c f) : ∀ (k : ℕ) (f : Q → A), lyV O k f → differenceDegreeBelow (c * k) f
  | 0, f, v => fun l e => by
    obtain rfl : l = [] := by simpa using e
    funext y
    simpa [IteratedDifference₂] using v 1 y [] rfl
  | k + 1, f, v => fun l e => by
    rw [← l.take_append_drop (c * k), dl_append]
    refine differenceDegreeBelow_mul h k _ (fun x y l' e' => ?_) _ (by simp [e, mul_add])
    rw [Dl_translate_comm]
    have : (fun x => IteratedDifference₂ (l'.map O.subtype) (fun v => f (x * v)) y) = (fun q : Q ⧸ O => IteratedDifference₂ (l'.map O.subtype) (fun v => f (q.out * v)) y) ∘ QuotientGroup.mk' O := by
      funext x
      obtain ⟨o, ho⟩ := QuotientGroup.mk_out_eq_mul O x
      have := v x y (l' ++ [o]) (by simp [e'])
      rw [List.map_append, dl_append] at this
      simp only [Function.comp_apply, QuotientGroup.mk'_apply, ho, mul_assoc]
      exact (sub_eq_zero.1 ((congrFun (iteratedDifference_sub₅ _ _ _) y).symm.trans this)).symm
    rw [this, iteratedDifference_comp_monoidHom, h _ _ (by simp [e, mul_add])]
    rfl
variable [TopologicalSpace Q] [IsTopologicalGroup Q] [TopologicalSpace A] {O}
theorem exists_extension_of_additive_on_open (hO : IsOpen (O : Set Q)) (g : O → A) (c : Continuous g) (a : ∀ x y, g (x * y) = g x + g y) : ∃ f : Q → A, IsZeroExtendedHom O f ∧ ∀ x : O, f x = g x := by
  classical
  refine ⟨fun x => if h : x ∈ O then g ⟨x, h⟩ else 0, ⟨?_, fun x h => dif_neg h, fun x hx y hy => ?_⟩, fun x => dif_pos x.2⟩
  · rw [← continuousOn_univ, ← Set.union_compl_self (O : Set Q)]
    refine ContinuousOn.union_of_isClosed (continuousOn_iff_continuous_domRestrict.2 (c.congr fun x => Eq.symm (dif_pos (show x.1 ∈ O from x.2))))
      (continuousOn_const.congr fun x h => dif_neg h) (O.isClosed_of_isOpen hO) hO.isClosed_compl
  · simp only [dif_pos hx, dif_pos hy, dif_pos (O.mul_mem hx hy)]
    exact a ⟨x, hx⟩ ⟨y, hy⟩
end
theorem surface_relation_eq_one_of_comm {P : Type} [CommGroup P] {g : ℕ} (a b : Fin g → P) : rel a b = 1 := by
  simp [rel]
theorem abelianTowerOverLayer_holds : AbelianTowerOverLayer := by
  classical
  intro p _ X O hO
  have : O.Normal := ⟨fun u hu g => hO.2 (MulAut.conj g) (show Continuous fun v => g * v * g⁻¹ by fun_prop) u hu⟩
  obtain ⟨r, hr⟩ := X.pro O hO.1 this
  have : Finite (X.Q ⧸ O) := Nat.finite_of_card_ne_zero (hr.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  obtain ⟨c, hc⟩ := exists_iteratedDifference_eq_zero_of_isPGroup p (X.Q ⧸ O) (.of_card hr)
  obtain ⟨h, a, b, hS, he⟩ := ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_genus_add_index p X.pro _ _ (isProPSurfaceGroup_surfaceSystem_top X.sf) O hO.1
  replace hS := ((SurfaceActionWeightCriterion.surfSys_iff_sf a b).1 hS).2.2
  refine ⟨c * (3 * (h + h + 1)), fun n => ?_⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have cP : Nat.card (Multiplicative (Fin (h + h) → ZMod (p ^ n))) = p ^ (n * (h + h)) := by simp [pow_mul]
  obtain ⟨φ, ⟨k, ha, hb⟩, -⟩ := hS _ (.of_card cP) (fun i => ofAdd (Pi.single (i.castAdd h) 1)) (fun i => ofAdd (Pi.single (i.natAdd h) 1)) (surface_relation_eq_one_of_comm _ _)
  have hz : ∀ i, φ (Fin.append a b i) = ofAdd (Pi.single i 1) := Fin.addCases (fun i => by simpa using congrFun ha i) fun i => by rw [Fin.append_right]; exact congrFun hb i
  have mem : ∀ y, y ∈ φ.ker.map O.subtype ↔ y ∈ O ∧ ∀ f : X.Q → ZMod (p ^ n), IsZeroExtendedHom O f → f y = 0 := fun y => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, fun f hf => ?_⟩
      let t : O →* Multiplicative (ZMod (p ^ n)) := .mk' (fun x => ofAdd (f x)) fun u v => congrArg ofAdd (hf.2.2 _ u.2 _ v.2)
      let s : Multiplicative (Fin (h + h) → ZMod (p ^ n)) →* Multiplicative (ZMod (p ^ n)) :=
        .mk' (fun v => ofAdd (∑ i, v.toAdd i * f (Fin.append a b i : O))) fun u v => by simp [add_mul, Finset.sum_add_distrib]
      have e : ∀ i, s (φ (Fin.append a b i)) = t (Fin.append a b i) := fun i => by
        rw [hz]
        exact congrArg ofAdd (by simp [Pi.single_apply])
      have := (hS (Multiplicative (ZMod (p ^ n))) (.of_card (n := n) (by simp)) (t ∘ a) (t ∘ b) (surface_relation_eq_one_of_comm _ _)).unique (y₁ := t) (y₂ := s.comp φ)
        ⟨(IsLocallyConstant.iff_continuous _).2 (continuous_ofAdd.comp (hf.1.comp continuous_subtype_val)), rfl, rfl⟩
        ⟨k.comp s, funext fun i => by simpa using e (i.castAdd h), funext fun i => by have := e (i.natAdd h); rwa [Fin.append_right] at this⟩
      have := DFunLike.congr_fun this y
      rw [MonoidHom.comp_apply, show φ y = 1 from hy, map_one] at this
      exact this
    · rintro ⟨hy, v⟩
      refine ⟨⟨y, hy⟩, funext fun i => ?_, rfl⟩
      obtain ⟨f, hf, e⟩ := exists_extension_of_additive_on_open hO.1 (fun x => (φ x).toAdd i) (k.comp fun v => v.toAdd i).continuous fun x y => by simp
      exact (e ⟨y, hy⟩).symm.trans (v f hf)
  have cr : IsOpenCharacteristicSubgroup (φ.ker.map O.subtype) := ⟨hO.1.isOpenMap_subtype_val _ (k.isOpen_fiber 1), fun κ hκ u hu => by
    rw [mem] at hu ⊢
    refine ⟨hO.2 κ hκ u hu.1, fun f hf => ?_⟩
    obtain ⟨f', hf', e⟩ := exists_extension_of_additive_on_open hO.1 (fun x => f (κ x)) (hf.1.comp (hκ.comp continuous_subtype_val))
      fun x y => by rw [Subgroup.coe_mul, map_mul]; exact hf.2.2 _ (hO.2 κ hκ _ x.2) _ (hO.2 κ hκ _ y.2)
    exact (e ⟨u, hu.1⟩).symm.trans (hu.2 f' hf')⟩
  refine ⟨_, mem, cr, fun f hf => differenceDegreeBelow_mono (differenceDegreeBelow_mul O hc ((2 + 1) * ((h + h) * p ^ n + 1)) f fun x y l e => ?_) ?_, ?_⟩
  · have := differenceDegreeBelow_of_factorsThrough p n (h + h) 2 (fun o => (φ o).toAdd) (fun l e => by
        obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 e
        funext y
        simp [IteratedDifference₂]) ((fun v => f (x * (v * y))) ∘ O.subtype) (fun u v w => by
        have := hf (x * (u * y)) _ (cr.2 (MulAut.conj y⁻¹) (show Continuous fun v => y⁻¹ * v * y⁻¹⁻¹ by fun_prop) _
          ⟨u⁻¹ * v, show φ _ = 1 by rw [map_mul, map_inv, toAdd.injective w, inv_mul_cancel], rfl⟩)
        simpa [mul_assoc] using this.symm) l e
    rw [iteratedDifference_comp_monoidHom, iteratedDifference_mul_right₃ _ y fun v => f (x * v)] at this
    simpa using congrFun this 1
  · have : 1 ≤ p ^ n := pow_pos (Fact.out : p.Prime).pos n
    rw [mul_assoc, mul_assoc, add_one_mul (h + h)]
    gcongr
  · have su : φ.range = ⊤ := by
      refine eq_top_iff.2 fun v _ => ?_
      rw [← ofAdd_toAdd v, ← Finset.univ_sum_single v.toAdd, ofAdd_sum]
      refine prod_mem fun i _ => ?_
      obtain ⟨m, hm⟩ := ZMod.natCast_zmod_surjective (v.toAdd i)
      exact ⟨Fin.append a b i ^ m, by rw [map_pow, hz, ← ofAdd_nsmul, ← Pi.single_nsmul, nsmul_one, hm]⟩
    rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective O.subtype_injective, Subgroup.index_ker, su, Subgroup.card_top, cP]
    obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le' X.sf.1
    rw [hg] at he ⊢
    congr 2
    rw [show 2 * (g + 2) - 2 = 2 * g + 2 by omega]
    nlinarith
end ProPGrothendieck.IR
