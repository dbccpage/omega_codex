import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.MovingPoints.ProductMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.MovingPoints.DerivativeRowsSpan
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res PowerSeries Finsupp AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical
theorem coeff_laurentExpansion_smul {k F : Type} [Field k] [Field F] [Algebra k F] (θ : F →ₐ[k] LaurentSeries k) (c : k) (y : F) (n : ℤ) : (θ (c • y)).coeff n = c * (θ y).coeff n := by
  have := HahnSeries.coeff_single_mul_add (r := c) (x := θ y) (a := n) (b := 0)
  rwa [add_zero, ← algebraMap_laurentSeries_eq_single₂, ← AlgHom.commutes θ, ← map_mul, ← Algebra.smul_def] at this
theorem f1_xi {k : Type} [Field k] {g p : ℕ} (hp : p ≠ 0) : Function.Injective (MvPowerSeries.expand p hp : MvPowerSeries (Fin g) k →ₐ[k] _) := fun a b e => by
  ext n
  rw [← MvPowerSeries.coeff_expand_smul p hp a n, e, MvPowerSeries.coeff_expand_smul]
section
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k}
def f1_O (V : Place k Y.F) : Subalgebra k Y.F := { V.1.toSubring with algebraMap_mem' := V.2.1 }
theorem f1_neg {V : Place k Y.F} {u : Y.F} {θ : Y.F →ₐ[k] LaurentSeries k} (h : IsExpansionAtPlace V u θ) (f : Y.F) (hf : f ∈ f1_O V) (n : ℤ) (hn : n < 0) : (θ f).coeff n = 0 :=
  (h.2.2 f 0).1 (Or.inr ((mem_iff_ord V f).1 hf)) n hn
theorem deg_sum_single_one {g : ℕ} (q : Fin g → Place k Y.F) : deg (∑ i, single (q i) 1 : Dv k Y.F) = g := by
  have : ∀ s : Finset (Fin g), deg (∑ i ∈ s, single (q i) 1 : Dv k Y.F) = s.card := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact deg_zero
    | cons a s n h => rw [Finset.sum_cons, deg_add, h, deg_single, Finset.card_cons]; push_cast; ring
  simpa using this Finset.univ
omit [IsAlgClosed k] in
theorem f1_sa {g : ℕ} (q : Fin g → Place k Y.F) (V : Place k Y.F) : (∑ i, single (q i) 1 : Dv k Y.F) V = (Finset.univ.filter fun i => q i = V).card := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
theorem f1_fin {Z : Type} (ν : Z → Place k Y.F) (hν : Function.Injective ν) (u : Z → Y.F) (θ : Z → Y.F →ₐ[k] LaurentSeries k) (h : ∀ z, IsExpansionAtPlace (ν z) (u z) (θ z)) (f : Y.F) (f0 : f ≠ 0) :
    {z : Z | ¬ ∃ m : f ∈ f1_O (ν z), f1_ev (θ z) (f1_O (ν z)) (f1_neg (h z)) ⟨f, m⟩ ≠ 0}.Finite := by
  refine ((ord_finite f).preimage hν.injOn).subset fun z n o => ?_
  have mem : f ∈ f1_O (ν z) := (mem_iff_ord _ _).2 (le_of_eq (Eq.symm o))
  refine n ⟨mem, fun c => ?_⟩
  have ge : OrderAtPlaceBound (ν z) 1 f := ((h z).2.2 f 1).2 fun j hj => by
    rcases (show j < 0 ∨ j = 0 by omega) with l | rfl
    · exact f1_neg (h z) f mem j l
    · exact c
  rcases ge with e | e
  · exact f0 e
  · have : ord (ν z) f = 0 := o
    omega
end
theorem f1_of : HS → FunctionFieldAuxiliaryStatement → NonspecialPointsExist → NoExactFormAtMovingPoint → F1 := by
  intro hs hl ns ij p _ k _ _ _ Y d x dx g t K hg hT hK
  obtain ⟨-, -, bad, -⟩ := hs p k Y d x dx
  obtain ⟨P, Pi, hP⟩ := ns p k Y d x dx g t K hg hT hK bad.toFinset
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have du : ∀ c : k, d (x - algebraMap k Y.F c) = 1 := fun c => by rw [map_sub, dx, Derivation.map_algebraMap, sub_zero]
  have ex : ∀ V : Place k Y.F, (∃ c, IsUnif V (x - algebraMap k _ c)) → ∃ (u : Y.F) (θ : Y.F →ₐ[k] LaurentSeries k), IsExpansionAtPlace V u θ ∧ d u = 1 ∧ ∀ a j, (θ (d a)).coeff j = (j + 1) * (θ a).coeff (j + 1) := fun V ⟨c, hc⟩ => by
    obtain ⟨⟨θ, hθ⟩, h2⟩ := hl p k Y d x dx V _ hc
    refine ⟨_, θ, hθ, du c, fun a j => ?_⟩
    have := h2 θ hθ a j
    rwa [du, div_one] at this
  have KV : ∀ (V : Place k Y.F) (u : Y.F) (θ' : Y.F →ₐ[k] LaurentSeries k), IsExpansionAtPlace V u θ' → d u = 1 → K V = 0 := fun V u _ h e => by rw [(hK V u h.1).2, e, ord_one, neg_zero]
  choose u θ hLx hdu hder using fun i : Fin g => ex (P (some i)) (by simpa using (hP (some i)).1)
  obtain ⟨D, hD⟩ : ∃ D : Dv k Y.F, D = ∑ i, single (P (some i)) 1 := ⟨_, rfl⟩
  have hdm : dm k (LL D) = 1 := by
    have := (hP none).2
    rwa [Fintype.sum_option, add_sub_cancel_left, ← hD] at this
  have Pj : Function.Injective fun i : Fin g => P (some i) := fun a b e => Option.some_injective _ (Pi e)
  have IJ' := ij p k Y d x dx g t K hg hT hK (fun i => P (some i)) u θ D Pj (fun i => ⟨hLx i, hdu i⟩) hD hdm
  have DV : ∀ V, (K + p • D) V = K V + p * D V := fun V => by simp
  have fd : FiniteDimensional k (RiemannRochSubmodule₅ (K + p • D)) := finiteDimensional_riemannRochSpace₂ _
  obtain ⟨U, hU⟩ : ∃ U : Submodule k Y.F, U = RiemannRochSubmodule₅ (K + p • D) ⊓ LinearMap.range (d : Y.F →ₗ[k] Y.F) := ⟨_, rfl⟩
  have fU : FiniteDimensional k U := hU ▸ Submodule.finiteDimensional_inf_left _ _
  obtain ⟨m, ⟨b⟩⟩ : ∃ m : ℕ, Nonempty (Module.Basis (Fin m) k U) := ⟨_, ⟨Module.finBasis k U⟩⟩
  have bU : ∀ a, (b a).1 ∈ RiemannRochSubmodule₅ (K + p • D) ⊓ LinearMap.range (d : Y.F →ₗ[k] Y.F) := fun a => hU ▸ (b a).2
  choose f hf using fun a => (bU a).2
  replace hf : ∀ a, d (f a) = (b a).1 := hf
  have hLL : ∀ a, d (f a) ∈ LL (K + p • D) := fun a => (mem_riemannRochSpace _ _).1 (hf a ▸ (bU a).1)
  have hli : LinearIndependent k fun a => d (f a) := by
    have := b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
    exact (funext hf : (fun a => d (f a)) = U.subtype ∘ b) ▸ this
  have low : ∀ i a, ∀ n < -(p : ℤ), (θ i (d (f a))).coeff n = 0 := fun i a => ((hLx i).2.2 _ _).1 ((hLL a).imp_right fun h => by
    have := h (P (some i))
    have c : (Finset.univ.filter fun j => P (some j) = P (some i)) = {i} := by
      ext j; simpa using ⟨fun e => Pj e, fun e => e ▸ rfl⟩
    rw [DV, KV _ _ _ (hLx i) (hdu i), hD, f1_sa, c] at this
    simpa using this)
  have dom : IsDomain (MvPowerSeries (Fin g) k) := NoZeroDivisors.to_isDomain _
  obtain ⟨κ, hκ⟩ : ∃ κ : MvPowerSeries (Fin g) k →ₐ[k] FractionRing (MvPowerSeries (Fin g) k), Function.Injective κ := ⟨IsScalarTower.toAlgHom k _ _, IsFractionRing.injective _ _⟩
  have gen : ∀ w : Fin m → FractionRing (MvPowerSeries (Fin g) k), (∀ i (r : Fin p), ∑ a, ((laurentSeriesInVariable i κ hκ).comp (θ i)) (d^[r] (d (f a))) * w a = 0) → w = 0 := fun w e => by
    refine f1_tr (κ.toRingHom.comp (MvPowerSeries.expand p hp).toRingHom) (hκ.comp (f1_xi hp)) (fun (x : Fin g × Fin p) a => al θ p x.1 x.2 (d (f a))) (fun v hv => IJ' m f v hLL hli fun i r hr => ?_) w (funext fun x => ?_)
    · have := congrFun hv (i, ⟨r, hr⟩)
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    · exact f1_row x.1 κ hκ hp d (θ x.1) (hder x.1) (hLx x.1).2.1 (fun a => d (f a)) (low x.1) w (fun s hs => e x.1 ⟨s, hs⟩) x.2.2
  have iZ : Infinite {V : Place k Y.F // ∃ c, IsUnif V (x - algebraMap k _ c)} := by
    have := infinite_places (k := k) (F := Y.F)
    exact (bad.infinite_compl.mono fun V n => not_not.1 n).to_subtype
  choose uz θz zLx zdu zder using fun z : {V : Place k Y.F // ∃ c, IsUnif V (x - algebraMap k _ c)} => ex z.1 z.2
  obtain ⟨z, zS, hm, hz⟩ := f1_pts (fun z : {V : Place k Y.F // ∃ c, IsUnif V (x - algebraMap k _ c)} => f1_O z.1) (fun z => f1_ev (θz z) (f1_O z.1) (f1_neg (zLx z)))
    (f1_fin _ Subtype.val_injective uz θz zLx) ((Set.finite_range fun i => P (some i)).preimage Subtype.val_injective.injOn) (fun _ (r : Fin p) a => d^[r] (d (f a))) (fun i => (laurentSeriesInVariable i κ hκ).comp (θ i)) gen
  refine ⟨D - ∑ i, single (z i).1 1, by rw [deg_sub, hD, deg_sum_single_one, deg_sum_single_one, sub_self], fun ⟨y, y0, ym⟩ => y0 ?_⟩
  have EV : ∀ V, (K + p • (D - ∑ i, single (z i).1 1) : Dv k Y.F) V = K V + p * (D V - (Finset.univ.filter fun i => (z i).1 = V).card) := fun V => by
    rw [← f1_sa]; simp
  have ym' := ym.resolve_left y0
  have yU : d y ∈ U := hU ▸ ⟨(mem_riemannRochSpace _ _).2 (.inr fun V => le_trans (by
    rw [DV, EV]
    have : (0 : ℤ) ≤ p * ((Finset.univ.filter fun i => (z i).1 = V).card : ℤ) := by positivity
    linarith) (ym' V)), y, rfl⟩
  have yc : d y = ∑ a, b.repr ⟨d y, yU⟩ a • d (f a) := by
    conv_lhs => rw [show d y = U.subtype ⟨d y, yU⟩ from rfl, ← b.sum_repr ⟨d y, yU⟩, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, hf]; rfl
  have c0 : (fun a => b.repr ⟨d y, yU⟩ a) = 0 := hz _ fun i r => by
    change ∑ a, (θz (z i) (d^[r] (d (f a)))).coeff 0 * b.repr ⟨d y, yU⟩ a = 0
    have v : (θz (z i) (d y)).coeff r = 0 := ((zLx (z i)).2.2 (d y) p).1 (.inr (by
      have := ym' (z i).1
      have c : 1 ≤ (Finset.univ.filter fun j => (z j).1 = (z i).1).card := Finset.card_pos.2 ⟨i, by simp⟩
      have e : (Finset.univ.filter fun j => P (some j) = (z i).1) = ∅ := Finset.filter_eq_empty_iff.2 fun j _ q => zS i ⟨j, q⟩
      rw [EV, KV _ _ _ (zLx (z i)) (zdu (z i)), hD, f1_sa, e] at this
      have c' : (p : ℤ) * 1 ≤ p * ((Finset.univ.filter fun j => (z j).1 = (z i).1).card : ℤ) := mul_le_mul_of_nonneg_left (by exact_mod_cast c) (by positivity)
      simp only [Finset.card_empty, Nat.cast_zero] at this
      linarith)) r (by exact_mod_cast r.2)
    rw [yc, map_sum, HahnSeries.coeff_sum] at v
    simp only [coeff_laurentExpansion_smul] at v
    simp only [coeff_zero_iterate_derivation d (θz (z i)) (zder (z i))]
    rw [← mul_zero ((r : ℕ).factorial : k), ← v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [yc]
  exact Finset.sum_eq_zero fun a _ => by rw [show b.repr ⟨d y, yU⟩ a = 0 from congrFun c0 a, zero_smul]
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
