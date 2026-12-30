import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part45
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part24

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.B Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime]
theorem mem_valuationSubring_of_isIntegral₇ {F : Type} [Field F] (U : ValuationSubring F) {A : Subring F} (h : A ≤ U.toSubring) {a : F} (ha : IsIntegral A a) : a ∈ U := by
  have : IsIntegral U a := isIntegral_of_subring_le (S := U.toSubring) h ha
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact b.2
theorem d0_ad {F : Type} [Field F] {w : AbsoluteValue F ℝ} (na : IsNonarchimedean w) {a b : F} {r : ℝ} (ha : w a < r) (hb : w b < r) : w (a + b) < r ∧ w (a - b) < r :=
  ⟨(na a b).trans_lt (max_lt ha hb), by rw [sub_eq_add_neg]; exact (na a (-b)).trans_lt (max_lt ha (by rwa [AbsoluteValue.map_neg]))⟩
variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q}
theorem d0_tr (R : Subring T.KK) (hR : ∀ d, ∀ a ∈ R, T.af d a ∈ R) (P P' : Ideal R) [P.IsPrime] [P'.IsPrime] (h : ∀ a : R, (∀ d, T.af d a = a) → (a ∈ P ↔ a ∈ P')) :
    ∃ d, ∀ a : R, a ∈ P ↔ (⟨_, hR d a.1 a.2⟩ : R) ∈ P' := by
  let _ := MulSemiringAction.compHom T.KK T.af
  have : IsInvariantSubring Y.Q R := ⟨fun d a m => hR d a m⟩
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : ContinuousSMul Y.Q R := continuousSMul_iff_stabilizer_isOpen.2 fun a => by
    convert T.lin.2 a using 1
    exact Set.ext fun d => Subtype.ext_iff
  have : Algebra.IsInvariant (FixedPoints.subring R Y.Q) R Y.Q := ⟨fun b o => ⟨⟨b, o⟩, rfl⟩⟩
  obtain ⟨d, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := FixedPoints.subring R Y.Q) (G := Y.Q) P P' (Ideal.ext fun a => h a fun d => congrArg Subtype.val (a.2 d))
  exact ⟨d, fun a => (Ideal.smul_mem_pointwise_smul_iff (a := d) (S := P) (x := a)).symm⟩
variable {v w : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {W : ResidueDisc₂ T.KK} {s x : T.KK} {ρ : ℝ} {t : Y.Q →* Y.Q}
theorem isIntegral_action_of_fixes_discRing (f : ∀ a ∈ W.A, ∀ d, T.af d a = a) (d) {a} (i : IsIntegral W.A a) : IsIntegral W.A (T.af d a) := by
  obtain ⟨P, m, e⟩ := i
  have k := Polynomial.hom_eval₂ P (algebraMap W.A T.KK) (T.af d).toRingHom a
  rw [e, map_zero, show (T.af d).toRingHom.comp (algebraMap W.A T.KK) = algebraMap W.A T.KK from RingHom.ext fun a => f a a.2 d] at k
  exact ⟨P, m, k.symm⟩
variable (T W w) in
def d0C : Prop := ∀ a, IsIntegral W.A a → w a ≤ 1 ∧ (w a < 1 ↔ W.valuation a < 1)
theorem d0_w1 (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (dk : IsDiscParameter₂ v D (fx (Qb p) T.af ⊤) W s) (ρ1 : ρ < 1) (h : LiesOverCircle T W s ρ w) {a} (m : a ∈ W.A) : w a < 1 ↔ W.valuation a < 1 := by
  have s0 : s ≠ 0 := fun o => by simpa [o] using (disc_parameter_eq_one_and_ne_algebraMap dk).1
  obtain ⟨b, a', m', rfl⟩ := layerCount_sp dk s0 m
  have ws : w (s * a') < 1 := by
    have := (h.2.1 0).2
    rw [map_zero, sub_zero, norm_zero] at this
    rw [map_mul, this]
    exact mul_lt_one_of_nonneg_of_lt_one_left (le_max_right _ _) (max_lt ρ1 one_pos) (h.2.2 _ m')
  have vs : W.valuation (s * a') < 1 := valuation_mul_lt_one_of_lt_one_of_mem dk.2.1.2.1 (dk.2.2.2.1 a' m')
  refine ⟨fun o => W.valuation.map_add_lt (valuation_lt_one_of_absoluteValue_lt_one dk.1 ?_) vs, fun o => (d0_ad h.1 ?_ ws).1⟩
  · have := (d0_ad h.1 o ws).2
    rw [add_sub_cancel_right, (h.2.1 b).1] at this
    rwa [vc]
  · have k := W.valuation.map_sub_lt o vs
    rw [add_sub_cancel_right] at k
    rw [(h.2.1 b).1]
    refine not_le.1 fun n => inv_notMem_valuationSubring_of_lt_one k (fun z => by simp [(map_eq_zero _).1 z] at n; linarith) ?_
    rw [← map_inv₀]
    exact dk.1.2.2.1 _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ n)
theorem exists_translate_circle_over_disc (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (dk : IsDiscParameter₂ v D (fx (Qb p) T.af ⊤) W s) (ρ1 : ρ < 1) (h : LiesOverCircle T W s ρ w) :
    ∃ q, LiesOverCircle T W s ρ (w.comp (T.af q).toRingHom.injective) ∧ d0C T (w.comp (T.af q).toRingHom.injective) W := by
  have f : ∀ a ∈ W.A, ∀ d, T.af d a = a := fun a m d => (tower_mem_fixedField_iff T ⊤ a).1 (dk.mL m) d trivial
  have le : ∀ {w : AbsoluteValue T.KK ℝ}, LiesOverCircle T W s ρ w → ∀ a, IsIntegral W.A a → w a ≤ 1 := fun h a i => mem_valuationSubring_of_isIntegral₇ (abvValuationSubring _ h.1) (fun a m => h.2.2 a m) i
  have lW : ∀ a, IsIntegral W.A a → a ∈ W.W := fun a i => mem_valuationSubring_of_isIntegral₇ W.W (fun a m => dk.2.2.2.1 a m) i
  let R : Subring T.KK := (integralClosure W.A T.KK).toSubring
  have hR : ∀ d, ∀ a ∈ R, T.af d a ∈ R := fun d a m => isIntegral_action_of_fixes_discRing f d m
  have sP : ∀ c a : R, w a.1 < 1 → w (c.1 * a.1) < 1 := fun c a m => by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (le h _ c.2) (w.nonneg _) m
  have sP' : ∀ c a : R, W.valuation a.1 < 1 → W.valuation (c.1 * a.1) < 1 := fun c a m => by rw [mul_comm]; exact valuation_mul_lt_one_of_lt_one_of_mem m (lW _ c.2)
  let P : Ideal R := { carrier := {a | w a.1 < 1}, add_mem' := fun a b => (d0_ad h.1 a b).1, zero_mem' := by simp, smul_mem' := fun c a m => sP c a m }
  let P' : Ideal R := { carrier := {a | W.valuation a.1 < 1}, add_mem' := fun a b => W.valuation.map_add_lt a b, zero_mem' := by simp, smul_mem' := fun c a m => sP' c a m }
  have : P.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun o => absurd (show w (1 : T.KK) < 1 from o) (by simp), fun {a b} o => by
    by_contra n
    rw [not_or] at n
    have o : w (a.1 * b.1) < 1 := o
    rw [map_mul, (le h _ a.2).antisymm (not_lt.1 n.1), (le h _ b.2).antisymm (not_lt.1 n.2)] at o
    simp at o⟩
  have : P'.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun o => absurd (show W.valuation (1 : T.KK) < 1 from o) (by simp), fun {a b} o => by
    by_contra n
    rw [not_or] at n
    have o : W.valuation (a.1 * b.1) < 1 := o
    rw [map_mul, ((W.W.valuation_le_one_iff _).2 (lW _ a.2)).antisymm (not_lt.1 n.1), ((W.W.valuation_le_one_iff _).2 (lW _ b.2)).antisymm (not_lt.1 n.2)] at o
    simp at o⟩
  obtain ⟨d, k⟩ := d0_tr R hR P P' fun a o => d0_w1 vc dk ρ1 h ((dk.2.2.1 a).2 ⟨(tower_mem_fixedField_iff T ⊤ a).2 fun d _ => o d, mem_valuationSubring_of_isIntegral₇ (abvValuationSubring v na) (fun _ m => dk.le m) a.2,
    fun V z => mem_valuationSubring_of_isIntegral₇ V (fun b m => let ⟨_, o, _⟩ := z.2 b m; mem_of_valuation_sub_algebraMap_lt_one z.1 o) a.2⟩)
  have ck := Ck_comp_ringAut h (T.af d⁻¹) (g := 1) (fun c => T.lin.1 _ c) (f s dk.sA _) (Set.ext fun a => ⟨by rintro ⟨b, m, rfl⟩; rwa [f b m], fun m => ⟨a, m, f a m _⟩⟩)
  refine ⟨d⁻¹, ck, fun a i => ⟨le ck a i, (k ⟨_, hR d⁻¹ a i⟩).trans ?_⟩⟩
  show W.valuation (T.af d (T.af d⁻¹ a)) < 1 ↔ _
  rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply]
variable (T v D x t W s) in
structure d0K : Prop where
  fl : A.P.CentralizerFixesRootsOfUnity T
  na : IsNonarchimedean v
  vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖
  hx : x ∈ fx (Qb p) T.af ⊤
  dx : D x = 1
  iv : ∀ d a, v (T.af d a) = v a
  gd : ∀ U : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ U → Gd v D (fx (Qb p) T.af U) x
  pk : ∀ W d, IsSpecialFibrePoint₂ p v W → Kv (T.af d) W → d ∈ DistinguishedElements T v
  ct : Continuous t
  tk : (t.ker : Set Y.Q) = DistinguishedElements T v
  dk : IsDiscParameter₂ v D (fx (Qb p) T.af ⊤) W s
  hA : (W.A : Set T.KK) = ModelLocalRing (fx (Qb p) T.af ⊤) x W.W
theorem d0K.yA (K : d0K T v D W s x t) {y} (hy : y ∈ W.W) (e : y = x ∨ y = x⁻¹) : integralPolynomialRing p y ≤ W.A := by
  have yL : y ∈ fx (Qb p) T.af ⊤ := by rcases e with rfl | rfl; exacts [K.hx, inv_mem K.hx]
  refine Subring.closure_le.2 (Set.insert_subset (K.hA.ge ⟨y, hy, e, 1, one_mem (dsB _ y), map_one _, ?_⟩) (by rintro _ ⟨c, hc, rfl⟩; exact algebraMap_mem_disc_ring_of_norm_le_one K.vc K.dk hc))
  rw [mul_one]; exact mem_dsB_of_mem_integralPolynomialRing yL self_mem_integralPolynomialRing
theorem d0_in (K : d0K T v D W s x t) (h : LiesOverCircle T W s ρ w) (c : d0C T w W) : DistinguishedElements T w ⊆ DistinguishedElements T v := fun d hd => by
  have f : ∀ a ∈ W.A, ∀ d, T.af d a = a := fun a m d => (tower_mem_fixedField_iff T ⊤ a).1 (K.dk.mL m) d trivial
  have lW : ∀ a, IsIntegral W.A a → a ∈ W.W := fun a i => mem_valuationSubring_of_isIntegral₇ W.W (fun a m => K.dk.2.2.2.1 a m) i
  have st : ∀ a, IsIntegral W.A a → (W.valuation (T.af d a) < 1 ↔ W.valuation a < 1) := fun a i => by
    rw [← (c a i).2, ← (c _ (isIntegral_action_of_fixes_discRing f d i)).2]
    have := hd a (c a i).1
    exact ⟨fun o => by simpa using (d0_ad h.1 o this).2, fun o => by simpa using (d0_ad h.1 this o).1⟩
  have key : ∀ z ∈ fx (Qb p) T.af t.ker, (z ∈ W.W → T.af d z ∈ W.W) ∧ (W.valuation z < 1 → W.valuation (T.af d z) < 1) := fun z mz => by
    let U₀ : Subgroup Y.Q := { carrier := {q | T.af q z = z}, mul_mem' := fun {a b} ha hb => (by rw [map_mul, RingAut.mul_apply, hb, ha] : T.af (a * b) z = z), one_mem' := by simp, inv_mem' := fun {a} ha => (by simpa [← RingAut.mul_apply, ← map_mul] using (congrArg (T.af a⁻¹) ha).symm : T.af a⁻¹ z = z) }
    let U : OpenSubgroup Y.Q := ⟨U₀, T.lin.2 z⟩
    have iU : DistinguishedElements T v ⊆ U := fun q hq => (tower_mem_fixedField_iff T _ z).1 mz q (K.tk.ge hq)
    have main : z ∈ W.W → ∃ b, v (z - b) < 1 ∧ T.af d b ∈ W.W ∧ (W.valuation b < 1 → W.valuation (T.af d b) < 1) := fun hz => by
      obtain ⟨b, ⟨y, hy, e, c2, m2, u2, m1⟩, hb⟩ := (K.gd U iU).2.2 W.W K.dk.1 z ((tower_mem_fixedField_iff T _ z).2 fun q hq => hq) hz
      have i2 := isIntegral_of_subring_le (K.yA hy e) m2.2
      have i1 := isIntegral_of_subring_le (K.yA hy e) m1.2
      have u : W.valuation (T.af d c2) = 1 := ((W.W.valuation_le_one_iff _).2 (lW _ (isIntegral_action_of_fixes_discRing f d i2))).antisymm (not_lt.1 fun o => ((st c2 i2).1 o).ne u2)
      have e1 : W.valuation (T.af d b) = W.valuation (T.af d (b * c2)) := by rw [map_mul, map_mul, u, mul_one]
      exact ⟨b, hb, (W.W.valuation_le_one_iff _).1 (e1 ▸ (W.W.valuation_le_one_iff _).2 (lW _ (isIntegral_action_of_fixes_discRing f d i1))), fun o => e1 ▸ (st _ i1).2 (by rw [map_mul, u2, mul_one]; exact o)⟩
    have sm : ∀ b, v (z - b) < 1 → W.valuation (T.af d (z - b)) < 1 := fun b hb => valuation_lt_one_of_absoluteValue_lt_one K.dk.1 (by rwa [K.iv])
    refine ⟨fun hz => ?_, fun o => ?_⟩
    · obtain ⟨b, hb, k, -⟩ := main hz
      simpa using add_mem ((W.W.valuation_le_one_iff _).1 (sm b hb).le) k
    · obtain ⟨b, hb, -, k⟩ := main ((W.W.valuation_le_one_iff _).1 o.le)
      simpa using W.valuation.map_add_lt (sm b hb) (k (by simpa using W.valuation.map_sub_lt o (valuation_lt_one_of_absoluteValue_lt_one K.dk.1 hb)))
  obtain ⟨u, hu, k⟩ := section02_lemma2 T t.ker (by rw [MonoidHom.coe_ker]; exact isClosed_singleton.preimage K.ct) W.W (W.W.comap (T.af d).toRingHom) fun z mz => ⟨(key z mz).1, fun o => by_contra fun n => by
    have z0 : z ≠ 0 := fun e => n (e ▸ zero_mem _)
    refine inv_notMem_valuationSubring_of_lt_one ((key z⁻¹ (inv_mem mz)).2 ((valuation_lt_one_iff_eq_zero_or_inv_notMem W.W _).2 (.inr (by rwa [inv_inv])))) (by simpa using z0) ?_
    rw [map_inv₀, inv_inv]; exact o⟩
  have := K.tk.ge (K.pk W.W (d * u) K.dk.1 fun a => by rw [map_mul]; exact k a)
  exact K.tk.le ((Subgroup.mul_mem_cancel_right _ hu).1 this)
theorem holdsNearBoundary_inertia_subset (K : d0K T v D W s x t) : HoldsNearBoundary T W s (DistinguishedElements T · ⊆ DistinguishedElements T v) := eventually_mem_nhdsWithin.mono fun ρ ρ1 _ w _ h d hd => by
  obtain ⟨q, h', c⟩ := exists_translate_circle_over_disc K.na K.vc K.dk ρ1 h
  have e : t (q⁻¹ * d * q) = 1 := K.tk.ge (d0_in K h' c fun a ha => by
    have := hd (T.af q a) ha
    rw [← RingAut.mul_apply, ← map_mul] at this
    show w (T.af q (T.af (q⁻¹ * d * q) a - a)) < 1
    rwa [map_sub, ← RingAut.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel_left])
  rw [map_mul, map_mul, map_inv] at e
  have := conj_eq_one_iff (a := (t q)⁻¹) (b := t d)
  rw [inv_inv] at this
  exact K.tk.le (this.1 e)
end ProPGrothendieck.CurveTowers.W
