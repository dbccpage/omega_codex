import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.SubfieldBasis

noncomputable section
namespace ProPGrothendieck.SO.C
open ProPGrothendieck.IR ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.B ProPGrothendieck.SurfaceGroupOuterActions.C
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {k : MulAut Q}
theorem isLocallyConstant_difference_append {h : Q → ZMod p} (c : IsLocallyConstant h) (l : List Q) (y) : IsLocallyConstant fun q => IteratedDifference₂ (l ++ [q]) h y := by
  induction l generalizing y with
  | nil => exact (c.comp_continuous (continuous_id.mul continuous_const)).sub (.const _)
  | cons x l ih => exact (ih _).sub (ih _)
theorem differenceDegreeBelow_comp_sub (e : IsFrattiniTrivial p k) (n : ℕ) : ∀ h : Q → ZMod p, IsLocallyConstant h → differenceDegreeBelow (n + 1) h → differenceDegreeBelow n (h ∘ k - h) := by
  induction n with
  | zero =>
    intro h _ K l n
    obtain rfl := List.length_eq_zero_iff.1 n
    funext y
    simpa [IteratedDifference₂] using congrFun (K [k y * y⁻¹] rfl) y
  | succ n ih =>
    intro h c K l m
    obtain ⟨l, x, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left (by rintro rfl; simp at m)
    have n' : l.length = n := by simpa using m
    have E : IteratedDifference₂ [x] (h ∘ k - h) = (IteratedDifference₂ [k x] h ∘ k - IteratedDifference₂ [k x] h) + (IteratedDifference₂ [k x] h - IteratedDifference₂ [x] h) := funext fun y => by
      simp only [IteratedDifference₂, Pi.sub_apply, Pi.add_apply, Function.comp, map_mul]; ring
    rw [dl_append, E, iteratedDifference_add₄, ih (IteratedDifference₂ [k x] h) ((c.comp_continuous (continuous_const.mul continuous_id)).sub c) (differenceDegreeBelow_iteratedDifference_singleton K _) l n', zero_add, iteratedDifference_sub₅, ← dl_append, ← dl_append, sub_eq_zero]
    refine funext fun y => congrFun (e.2 _ ⟨(isLocallyConstant_difference_append c l y).continuous, by simp, fun a _ b _ => ?_⟩) x
    have : IteratedDifference₂ [a * b] h = IteratedDifference₂ [b, a] h + (IteratedDifference₂ [a] h + IteratedDifference₂ [b] h) := funext fun y => by simp only [IteratedDifference₂, Pi.add_apply, mul_assoc]; ring
    rw [dl_append, this, iteratedDifference_add₄, iteratedDifference_add₄, ← dl_append, ← dl_append, ← dl_append, K _ (by simp [n']), zero_add, Pi.add_apply]
theorem comp_pow_eq_of_differenceDegreeBelow (e : IsFrattiniTrivial p k) {L n : ℕ} (l : L ≤ p ^ n) {h : Q → ZMod p} (c : IsLocallyConstant h) (z : differenceDegreeBelow L h) : h ∘ ⇑(k ^ p ^ n) = h := by
  let A : Module.End (ZMod p) (Q → ZMod p) := LinearMap.funLeft _ _ k
  have a : ∀ n h, (A ^ n) h = h ∘ ⇑(k ^ n) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n i => intro h; rw [pow_succ, Module.End.mul_apply, i, pow_succ']; rfl
  have b : ∀ L (h : Q → ZMod p), IsLocallyConstant h → differenceDegreeBelow L h → ((A - 1) ^ L) h = 0 := fun L => by
    induction L with
    | zero => exact fun h _ z => z [] rfl
    | succ L i => exact fun h c z => by rw [pow_succ]; exact i _ ((c.comp_continuous e.1).sub c) (differenceDegreeBelow_comp_sub e L h c z)
  have : CharP (Module.End (ZMod p) (Q → ZMod p)) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have d := Module.End.pow_map_zero_of_le l (b L h c z)
  rwa [sub_pow_char_pow_of_commute _ _ (Commute.one_right A), one_pow, LinearMap.sub_apply, a, sub_eq_zero] at d
variable [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem dp_gen (pr : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q) : ∃ z : {f : Q → ZMod p // IsZeroExtendedHom ⊤ f} → Q, ∀ D : Subgroup Q, IsClosed (D : Set Q) → (∀ i, z i ∈ D) → ∀ y, y ∈ D := by
  have : ∀ f : {f : Q → ZMod p // IsZeroExtendedHom ⊤ f}, ∃ z, f.1 z = 0 → ∀ y, f.1 y = 0 := fun f => by_contra fun o => by
    push Not at o
    exact (o 1).2.elim fun y => fun n => n (o y).1
  choose z hz using this
  refine ⟨z, fun D c m y => by_contra fun n => ?_⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (c.isOpen_compl.preimage (continuous_const_mul y)) (by simpa using n)
  have := N.isNormal'
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  obtain ⟨f, f1, f2⟩ := exists_surjective_zmod_le_ker_of_isPGroup ((pr _ N.isOpen ‹_›).elim fun _ => IsPGroup.of_card) (H := D.map (QuotientGroup.mk' N.toSubgroup)) fun t => by
    obtain ⟨d, a, b⟩ := t.ge (Subgroup.mem_top (y : Q ⧸ N.toSubgroup))
    exact hN (QuotientGroup.eq.1 b.symm) (by simpa using a)
  have := QuotientGroup.discreteTopology N.isOpen
  obtain ⟨w, e⟩ := (f1.comp QuotientGroup.mk_surjective) (.ofAdd 1)
  exact one_ne_zero ((congrArg Multiplicative.toAdd e).symm.trans (hz ⟨fun y => (f y).toAdd, (continuous_of_discreteTopology (f := fun y => (f y).toAdd)).comp QuotientGroup.continuous_mk, by simp, by simp⟩
    (f2 (Subgroup.mem_map_of_mem _ (m _))) w))
theorem dp_of : ProfiniteDepthStatement := by
  intro p hp Q _ _ _ _ _ U pr _ cr
  classical
  have := normal_of_Cr cr
  obtain ⟨z, hz⟩ := dp_gen pr
  obtain ⟨G, g1, g2, g3⟩ := VirtuallySolubleAction.exists_finite_topological_generators hz cr.1
  have := g1.to_subtype
  let M := Submodule.span ℤ_[p] {l : Q → ℤ_[p] | IsZeroExtendedHom U l}
  have : Module.Finite ℤ_[p] M := .of_injective ((LinearMap.funLeft ℤ_[p] ℤ_[p] ((↑) : G → Q)).domRestrict M) ((injective_iff_map_eq_zero _).2 fun l o => Subtype.ext (funext fun y => by
    have h := Ho_of_mem_span l.2
    have h1 : l.1 1 = 0 := by simpa using h.2.2 1 U.one_mem 1 U.one_mem
    exact (em (y ∈ U)).elim (fun m => (g3 ⟨⟨⟨{y | y ∈ U ∧ l.1 y = 0}, fun {a b} s t => ⟨mul_mem s.1 t.1, by rw [h.2.2 a s.1 b t.1, s.2, t.2, add_zero]⟩⟩, U.one_mem, h1⟩,
      fun {a} s => ⟨inv_mem s.1, by simpa [s.2, h1] using (h.2.2 a s.1 _ (inv_mem s.1)).symm⟩⟩ ((U.isClosed_of_isOpen cr.1).inter (isClosed_eq h.1 continuous_const))
      (fun g m => ⟨g2 m, congrFun o ⟨g, m⟩⟩) m).2) (h.2.1 y)))
  obtain ⟨d, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := M)
  have := U.quotient_finite_of_isOpen cr.1
  obtain ⟨c, hc⟩ := exists_iteratedDifference_eq_zero_of_isPGroup p (Q ⧸ U) ((pr U cr.1 ‹_›).elim fun _ => .of_card)
  refine ⟨2 * (c * (3 * (d + 1))), fun k pk n O hO => ?_⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let φ : Q → Fin d → ZMod (p ^ n) := fun y i => PadicInt.toZModPow n ((s i).1 y)
  have dv : ∀ a : ℤ_[p], PadicInt.toZModPow n a = 0 ↔ (p : ℤ_[p]) ^ n ∣ a := fun a => by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  have ad : ∀ u ∈ U, ∀ v ∈ U, φ (u * v) = φ u + φ v := fun u a v b => funext fun i => by simp [φ, (Ho_of_mem_span (s i).2).2.2 u a v b]
  have mem : ∀ y, y ∈ O ↔ y ∈ U ∧ φ y = 0 := fun y => (hO y).trans (and_congr_right fun _ => ⟨fun h => funext fun i => (dv _).2 (h _ (Ho_of_mem_span (s i).2)), fun h l o => by
    obtain ⟨a, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hs.ge (Submodule.mem_top (x := ⟨l, Submodule.subset_span o⟩)))
    rw [show l y = ∑ i, a i * (s i).1 y by simpa using (congrFun (congrArg Subtype.val e) y).symm]
    exact Finset.dvd_sum fun i _ => ((dv _).1 (congrFun h i)).mul_left _⟩)
  have nO : O.Normal := ⟨fun y m q => (hO _).2 ⟨Subgroup.Normal.conj_mem ‹_› _ ((hO y).1 m).1 q, fun l o =>
    ((hO y).1 m).2 _ (isForm_comp_of_isOpenInvariant (k := MulAut.conj q) o (show Continuous fun z => q * z * q⁻¹ by fun_prop) ⟨cr.1, fun z => ⟨fun a => Subgroup.Normal.mem_comm ‹_› a |> fun b => by simpa using b, fun a => Subgroup.Normal.conj_mem ‹_› _ a q⟩⟩)⟩⟩
  have oO : IsOpen (O : Set Q) := by
    rw [show (O : Set Q) = (U : Set Q) ∩ φ ⁻¹' {0} from Set.ext mem]
    exact cr.1.inter ((isOpen_discrete _).preimage (continuous_pi fun i => (A.continuous_toZModPow_reduction n).comp (Ho_of_mem_span (s i).2).1))
  have ly : ∀ f : Q → ZMod p, (∀ y, ∀ q ∈ O, f (y * q) = f y) → differenceDegreeBelow (c * (3 * (d + 1)) * p ^ n) f := fun f hf => differenceDegreeBelow_mono (differenceDegreeBelow_mul U hc ((2 + 1) * (d * p ^ n + 1)) f fun x y l e => by
    have := differenceDegreeBelow_of_factorsThrough p n d 2 (fun o : U => φ o) (fun l e => by
        obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 e
        funext y
        simp [IteratedDifference₂, ad _ v.2 _ (mul_mem u.2 y.2), ad _ v.2 _ y.2, ad _ u.2 _ y.2]) ((fun v => f (x * (v * y))) ∘ U.subtype) (fun u v w => by
        have := hf (x * (u * y)) _ (nO.conj_mem _ ((mem (u⁻¹ * v)).2 ⟨(u⁻¹ * v).2, by
          have := ad _ u.2 _ (u⁻¹ * v).2
          simpa [show φ v = φ u from w.symm] using this⟩) y⁻¹)
        simpa [mul_assoc] using this.symm) l e
    rw [iteratedDifference_comp_monoidHom, iteratedDifference_mul_right₃ _ y fun v => f (x * v)] at this
    simpa using congrFun this 1) (by
      have : 1 ≤ p ^ n := pow_pos hp.out.pos n
      rw [mul_assoc, mul_assoc, add_one_mul d]
      gcongr)
  generalize c * (3 * (d + 1)) = L at *
  have b : L * p ^ n + L * p ^ n ≤ p ^ (n + 2 * L) := by
    rw [← two_mul, ← mul_assoc, pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_self hp.out.one_lt).le
  refine ⟨fun y => ?_, fun f h => comp_pow_eq_of_differenceDegreeBelow pk b ((IsLocallyConstant.iff_continuous _).2 h.1) fun u m => ?_⟩
  · have := congrFun (comp_pow_eq_of_differenceDegreeBelow pk (le_self_add.trans b) (h := fun v => Set.indicator (O : Set Q) 1 (y⁻¹ * v)) ((IsLocallyConstant.iff_continuous _).2
      ((IsClopen.continuous_indicator ⟨O.isClosed_of_isOpen oO, oO⟩ continuous_one).comp (continuous_const_mul _))) (ly _ fun x q m => by
        simp [Set.indicator, ← mul_assoc, O.mul_mem_cancel_right m])) y
    exact (Set.indicator_eq_one_iff_mem (ZMod p)).1 (this.trans ((Set.indicator_eq_one_iff_mem (ZMod p)).2 (by simp)))
  · rw [← List.take_append_drop (L * p ^ n) u, dl_append]
    refine ly _ (fun x q a => ?_) _ (by simp [m])
    have := ly ((fun v => f (v * q)) - f) (fun v r s => ?_) (u.drop (L * p ^ n)) (by simp [m])
    · rw [iteratedDifference_sub₅, iteratedDifference_mul_right₃] at this
      exact sub_eq_zero.1 (congrFun this x)
    simp only [Pi.sub_apply]
    by_cases t : v ∈ O
    · rw [h.2.2 _ (mul_mem t s) _ a, h.2.2 _ t _ a]; ring
    · have w : ∀ x ∉ O, ∀ z ∈ O, x * z ∉ O := fun x i z j => mt (O.mul_mem_cancel_right j).1 i
      rw [h.2.1 _ (w _ (w v t r s) q a), h.2.1 _ (w v t r s), h.2.1 _ (w v t q a), h.2.1 _ t]
end ProPGrothendieck.SO.C
