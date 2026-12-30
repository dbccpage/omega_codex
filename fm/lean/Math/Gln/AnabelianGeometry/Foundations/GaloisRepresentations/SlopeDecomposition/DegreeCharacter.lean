import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.VirtualRepresentations
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.FrobeniusPoints
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.AutomorphismDegree
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.InertiaFrobenius
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFields.FrobeniusDegree
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.Density
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.FrobeniusLift
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.ResidueConstant
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.FrobeniusAndInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.DegreeCharacterDensity
open HE AutomorphismDegreeMod ResiduePowerAction InertiaFrobeniusResidue
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K}
theorem chr (h : IsAdmissibleCurveCoordinates C ka S) : CharP ka C.p ∧ CharP K C.p ∧ 1 ≤ C.f := by
  have := h.2.2.1
  have := Fintype.ofFinite ka
  have h1 : CharP ka C.p := charP_of_card_eq_prime_pow (f := C.f) (by rw [← h.2.1, Nat.card_eq_fintype_card])
  refine ⟨h1, charP_of_injective_algebraMap (algebraMap ka K).injective _, Nat.pos_of_ne_zero fun e => ?_⟩
  have := Finite.one_lt_card (α := ka)
  rw [h.2.1, e] at this; simp at this
omit [Fact C.p.Prime] in
theorem mem_gc {c : ℕ} {g : GK K} : g ∈ ConstantExtensionFixingSubgroup C c ↔ ∀ x : Cl K, x ^ C.p ^ (C.f * c) = x → g x = x := mem_fixingSubgroup_iff _
theorem fr_conj {p n : ℕ} (σ g : GK K) (w : ValuationSubring (Cl K)) (h : Fr p g w n) : Fr p (σ * g * σ⁻¹) (act σ w) n := by
  obtain ⟨h0, h1, h2⟩ := h
  have hm : ∀ a, a ∈ act σ w ↔ σ⁻¹ a ∈ w := by
    intro a; simp [act, ValuationSubring.mem_comap, AlgEquiv.aut_inv]
  have e : ∀ a, σ⁻¹ (σ (g (σ⁻¹ a))) = g (σ⁻¹ a) := by simp [AlgEquiv.aut_inv]
  refine ⟨h0, fun a => ?_, fun a ha => ?_⟩
  · rw [hm, hm]
    simp only [AlgEquiv.mul_apply, e]
    exact h1 _
  · rw [FrobeniusConjugation₂.valuation_act_lt_one_iff₂]
    simp only [AlgEquiv.mul_apply, map_sub, map_pow, e]
    exact h2 _ ((hm a).1 ha)
omit [Fact C.p.Prime] in
theorem off (h : IsAdmissibleCurveCoordinates C ka S) {S' : ValuationSubringSet K} {n : ℕ} {z : ClosureCoordinateTuple C} (hz : z ∈ RationalChartPoints C S' n) {s : ValuationSubring (Cl K)} (hs : ValuationLiesOverPoint C s z) : below s ∉ S' := by
  obtain ⟨⟨s', a, b⟩, -⟩ := hz
  obtain ⟨g, -, rfl⟩ := h.2.2.2.2.2.2 s' s z a hs
  rwa [FrobeniusConjugation₂.below_act]
theorem ev_eq {r : ℕ} [Fact r.Prime] (h : IsAdmissibleCurveCoordinates C ka S) {S' : ValuationSubringSet K} (R : Sys C r S') {n : ℕ} {z : ClosureCoordinateTuple C} (hz : z ∈ RationalChartPoints C S' n) {s : ValuationSubring (Cl K)} (hs : ValuationLiesOverPoint C s z)
    (g : ConstantExtensionFixingSubgroup C R.c) (hg : Fr C.p g.1 s (C.f * n)) : R.ev n z = (R.ρ g⁻¹).val.charpoly.roots := by
  have ex : ∃ g : ConstantExtensionFixingSubgroup C R.c, ∃ s, ValuationLiesOverPoint C s z ∧ Fr C.p (g : GK K) s (C.f * n) := ⟨g, s, hs, hg⟩
  rw [Sys.ev, dif_pos ex]
  obtain ⟨s', a, b⟩ := ex.choose_spec
  generalize ex.choose = g' at b
  obtain ⟨σ, hσ, rfl⟩ := h.2.2.2.2.2.2 s' s z a hs
  let τ : ConstantExtensionFixingSubgroup C R.c := ⟨σ, mem_gc.2 fun x hx => hσ.2 x ⟨_, Nat.mul_pos (chr h).2.2 R.hc, hx⟩⟩
  have := R.unr _ hs.1 (off h hz hs) (τ * g' * τ⁻¹ * g⁻¹) ((inert_iff _ _).2 (inert_of (fr_conj σ _ _ b).2 hg.2))
  rw [map_mul, map_inv, mul_inv_eq_one] at this
  rw [map_inv _ g, ← this, ← map_inv, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, map_mul, map_mul, map_inv _ τ, Units.val_mul, Units.val_mul,
    Matrix.coe_units_inv, Matrix.charpoly_units_conj]

theorem ex_fr (h : IsAdmissibleCurveCoordinates C ka S) {n : ℕ} (hn : 1 ≤ n) {z : ClosureCoordinateTuple C} (hz : z ∈ RationalChartPoints C S n) : ∃ s g, ValuationLiesOverPoint C s z ∧ Fr C.p g s (C.f * n) := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have := charP_cl (K := K) C.p
  obtain ⟨⟨s, hs, hS⟩, hx⟩ := hz
  obtain ⟨hp, hc, hfin, -, -, hl, -⟩ := h
  obtain ⟨ht, hl⟩ := hl _ hS
  set V := below s
  set Q := C.p ^ (C.f * n) with hQ
  have Q0 : Q ≠ 0 := pow_ne_zero _ hp.ne_zero
  have sm : ∀ a ∈ V, ∀ b, V.valuation b < 1 → V.valuation (a * b) < 1 := fun a ha b hb => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff a).2 ha)).trans_lt hb
  have h1 : ∀ b ∈ Algebra.adjoin ka (Set.range C.t), b ∈ V ∧ V.valuation (b ^ Q - b) < 1 := fun b hb => by
    induction hb using Algebra.adjoin_induction with
    | mem x hx' =>
      obtain ⟨i, rfl⟩ := hx'
      refine ⟨ht i, (comap_valuation_lt_one_iff_map _ s _).2 ?_⟩
      have : algebraMap K (Cl K) (C.t i ^ Q - C.t i) = (algebraMap K _ (C.t i) - z i) ^ Q - (algebraMap K _ (C.t i) - z i) := by
        rw [hQ, sub_pow_char_pow, hx i]; simp
      rw [this]
      exact Valuation.map_sub_lt _ (by rw [map_pow]; exact pow_lt_one₀ zero_le (hs.2 i).2 Q0) (hs.2 i).2
    | algebraMap c =>
      refine ⟨FunctionFieldLFunctionRoots.algebraMap_finiteField_mem_valuationSubring₃ hp V c, ?_⟩
      have := Fintype.ofFinite ka
      rw [← map_pow, hQ, pow_mul, ← hc, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]; simp
    | add x y _ _ a b =>
      refine ⟨add_mem a.1 b.1, ?_⟩
      rw [hQ, add_pow_char_pow, add_sub_add_comm]
      exact Valuation.map_add_lt _ a.2 b.2
    | mul x y _ _ a b =>
      refine ⟨mul_mem a.1 b.1, ?_⟩
      rw [show (x * y) ^ Q - x * y = x ^ Q * (y ^ Q - y) + y * (x ^ Q - x) by rw [mul_pow]; ring]
      exact Valuation.map_add_lt _ (sm _ (pow_mem a.1 _) _ b.2) (sm _ b.1 _ a.2)
  have h2 : ∀ y : IsLocalRing.ResidueField V, y ^ Q = y := fun y => by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨b, hb, c, hc, v, rfl⟩ := hl x x.2
    have : V.valuation ((x.1 ^ Q - x) * c) < 1 := by
      rw [show (x.1 ^ Q - x) * c = ((x * c) ^ Q - x * c) - x ^ Q * (c ^ Q - c) by rw [mul_pow]; ring]
      exact Valuation.map_sub_lt _ (h1 _ hb).2 (sm _ (pow_mem x.2 _) _ (h1 _ hc).2)
    rw [map_mul, v, mul_one, lt_iff V (pow_mem x.2 Q) x.2, res_pow] at this
    exact this
  have := res_finite C.p _ hp (Nat.mul_pos hf hn) h2
  obtain ⟨d, -, hd⟩ := PuncturedLineFrobeniusOrbits.exists_card_residueField_eq_prime_pow₂ C.p hp (CharP.cast_eq_zero K _) V Nat.card_pos.ne'
  have := Fintype.ofFinite (IsLocalRing.ResidueField V)
  obtain ⟨k, hk⟩ := res_dvd C.p d _ hp (by rw [← hd, Nat.card_eq_fintype_card]) h2
  obtain ⟨g, a, b⟩ := exists_frobenius_algClosure_pow_card s k
  exact ⟨s, g, hs, Nat.mul_pos hf hn, a, by rwa [hd, ← pow_mul, ← hk] at b⟩

theorem fr_mem (h : IsAdmissibleCurveCoordinates C ka S) {e : ℕ} (he : 1 ≤ e) {g : GK K} {s : ValuationSubring (Cl K)} {D : ℕ} (hg : Fr C.p g s D) : g ∈ ConstantExtensionFixingSubgroup C e ↔ C.f * e ∣ D := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have ha := Nat.mul_pos hf he
  rw [mem_gc]
  constructor
  · intro H
    have := (autDegreeMod_eq_ofAdd C.p ha g D fun x hx => fr_apply C.p hg ha hx).symm.trans (autDegreeMod_eq_ofAdd C.p ha g 0 (by simpa using H))
    exact (ZMod.natCast_eq_zero_iff _ _).1 (by simpa using this)
  · rintro ⟨k, rfl⟩ x hx
    rw [fr_apply C.p hg ha hx]; simpa using pow_iter C.p hx k 0
theorem gc_open (h : IsAdmissibleCurveCoordinates C ka S) {e : ℕ} (he : 1 ≤ e) : IsOpen (ConstantExtensionFixingSubgroup C e : Set (GK K)) := by
  obtain ⟨i1, i2, hf⟩ := chr h
  refine Subgroup.isOpen_mono (fun g hg => mem_gc.2 fun x hx => ?_) (isOpen_ker_autDegreeMod C.p (Nat.mul_pos hf he))
  rw [apply_eq_pow_autDegreeMod C.p (Nat.mul_pos hf he) g hx, MonoidHom.mem_ker.1 hg]; simp

theorem dense (h : IsAdmissibleCurveCoordinates C ka S) {e : ℕ} (he : 1 ≤ e) : Dense {g : ConstantExtensionFixingSubgroup C e | ∃ k z s, 1 ≤ k ∧ z ∈ RationalChartPoints C S (e * k) ∧ ValuationLiesOverPoint C s z ∧ Fr C.p g.1 s (C.f * (e * k))} := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have := charP_cl (K := K) C.p
  have := h.2.2.1
  intro g
  rw [mem_closure_iff_nhds]
  intro t ht
  have h1 : (g.1 * ·) ⁻¹' (Subtype.val '' t) ∈ nhds (1 : GK K) :=
    (continuous_const_mul _).continuousAt.preimage_mem_nhds (by rw [mul_one]; exact (gc_open h he).isOpenMap_subtype_val.image_mem_nhds ht)
  obtain ⟨E, hE, hN⟩ := (krullTopology_mem_nhds_one_iff K (Cl K) _).1 h1
  obtain ⟨x, hx, ph, ⟨w, hw, hF⟩, hp⟩ := FunctionFieldLFunctionRoots.cFDenL_holds C.p h.1 ka K h.2.2.2.1 _ E.fixingSubgroup_isOpen g
    (h.2.2.2.2.1.preimage (f := fun x : B.HPlace ka K => x.1) Subtype.val_injective.injOn).toFinset
  obtain ⟨g', hg', e'⟩ := hN hp
  have e' : g'.1 = ph := by simpa using e'
  subst e'
  obtain ⟨D, hD, -⟩ := PuncturedLineFrobeniusOrbits.exists_frobenius_degree_of_frobAt C.p h.1 _ w hF
  obtain ⟨k, rfl⟩ := (fr_mem h he hD).1 g'.2
  rw [mul_assoc] at hD
  have hS : below w ∉ S := by rw [hw]; simpa using hx
  have h2 : ∀ i, w.valuation (algebraMap K (Cl K) (C.t i) ^ C.p ^ (C.f * (e * k)) - algebraMap K _ (C.t i)) < 1 := fun i => by
    have := hD.2.2 (algebraMap K _ (C.t i)) ((h.2.2.2.2.2.1 _ hS).1 i)
    rwa [AlgEquiv.commutes, Valuation.map_sub_swap] at this
  choose z z1 z2 using fun i => FamCut.exists_const_congr_of_pow_sub_self_lt_one (p := C.p) w hD.1 (h2 i)
  have ho : ValuationLiesOverPoint C w z := ⟨by rintro rfl; exact x.2.2 hw.symm, fun i => ⟨z1 i, z2 i⟩⟩
  refine ⟨g', hg', k, z, w, Nat.pos_of_ne_zero (by rintro rfl; simpa using hD.1), ⟨⟨w, ho, hS⟩, fun i => ?_⟩, ho, hD⟩
  obtain ⟨M, hM, hz⟩ := z1 i
  refine sub_eq_zero.1 (eq_of_val_lt C.p hM (by rw [sub_pow_char_pow, pow_right_comm, hz]) w ?_)
  set t := algebraMap K (Cl K) (C.t i)
  rw [show z i ^ C.p ^ (C.f * (e * k)) - z i = (t - z i) - (t - z i) ^ C.p ^ (C.f * (e * k)) + (t ^ C.p ^ (C.f * (e * k)) - t) by rw [sub_pow_char_pow]; ring]
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (z2 i) (by rw [map_pow]; exact pow_lt_one₀ zero_le (z2 i) (pow_ne_zero _ h.1.ne_zero))) (h2 i)

theorem deg (h : IsAdmissibleCurveCoordinates C ka S) {e : ℕ} (he : 1 ≤ e) (n : ℕ+) : ∃ d : ConstantExtensionFixingSubgroup C e →* Multiplicative (ZMod n), Function.Surjective d ∧ IsOpen (d.ker : Set (ConstantExtensionFixingSubgroup C e)) ∧
    ∀ (g : ConstantExtensionFixingSubgroup C e) k, (∀ x ∈ kSet (K := K) C.p, g.1 x = x ^ C.p ^ (C.f * (e * k))) → d g⁻¹ = Multiplicative.ofAdd (k : ZMod n) := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have := h.2.2.1
  have ha := Nat.mul_pos hf he
  have han := Nat.mul_pos ha n.pos
  have ex : ∀ g : ConstantExtensionFixingSubgroup C e, ∃ k : ℕ, autDegreeMod C.p han g.1 = Multiplicative.ofAdd ((C.f * e * k : ℕ) : ZMod _) := fun g => by
    have := (autDegreeMod_eq_ofAdd C.p ha g.1 _ fun x hx => apply_eq_pow_autDegreeMod C.p han g.1 (by simpa using pow_iter C.p hx n 0)).symm.trans
      (autDegreeMod_eq_ofAdd C.p ha g.1 0 (by simpa using mem_gc.1 g.2))
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).1 ((Multiplicative.ofAdd.injective this).trans Nat.cast_zero)
    have : NeZero (C.f * e * n) := ⟨han.ne'⟩
    exact ⟨k, by rw [← hk, ZMod.natCast_zmod_val]; rfl⟩
  choose κ hκ using ex
  have un : ∀ (g : ConstantExtensionFixingSubgroup C e) (k : ℕ), autDegreeMod C.p han g.1 = Multiplicative.ofAdd ((C.f * e * k : ℕ) : ZMod _) → (κ g : ZMod n) = k := fun g k hk =>
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.mul_left_cancel' ha.ne' ((ZMod.natCast_eq_natCast_iff _ _ _).1 (Multiplicative.ofAdd.injective ((hκ g).symm.trans hk))))
  let d : ConstantExtensionFixingSubgroup C e →* Multiplicative (ZMod n) := MonoidHom.mk' (fun g => Multiplicative.ofAdd (κ g : ZMod n)) fun a b => by
    rw [un (a * b) (κ a + κ b) (by rw [Subgroup.coe_mul, map_mul, hκ, hκ, ← ofAdd_add, mul_add, Nat.cast_add]), Nat.cast_add, ofAdd_add]
  have h3 : ∀ (g : ConstantExtensionFixingSubgroup C e) k, (∀ x ∈ kSet (K := K) C.p, g.1 x = x ^ C.p ^ (C.f * (e * k))) → d⁻¹ g⁻¹ = Multiplicative.ofAdd (k : ZMod n) := fun g k H => by
    rw [MonoidHom.inv_apply, map_inv, inv_inv, ← un g k (autDegreeMod_eq_ofAdd C.p han g.1 _ fun x hx => by rw [mul_assoc]; exact H x ⟨_, han, hx⟩)]; rfl
  refine ⟨d⁻¹, fun y => ?_, ?_, h3⟩
  · obtain ⟨g, hg⟩ := FunctionFieldLFunctionRoots.exists_galois_frobenius_on_constSet C.p h.1 ka K h.2.2.2.1
    have h4 : ∀ k, ∀ x ∈ kSet (K := K) C.p, (g ^ k) x = x ^ C.p ^ (C.f * k) := fun k x ⟨M, hM, hx⟩ => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hg x ⟨M, hM, by rw [h.2.1, ← pow_mul, mul_comm]; simpa using pow_iter C.p hx C.f 0⟩, h.2.1, ← pow_mul, ← pow_add]
        congr 2; ring
    refine ⟨_, (h3 ⟨g ^ (e * y.toAdd.val), mem_gc.2 fun x hx => ?_⟩ _ (h4 _)).trans (by simp)⟩
    rw [h4 _ x ⟨_, ha, hx⟩, ← mul_assoc]; simpa using pow_iter C.p hx _ 0
  · refine Subgroup.isOpen_mono (H₁ := (autDegreeMod C.p han).ker.comap (ConstantExtensionFixingSubgroup C e).subtype) (fun g hg => ?_) ((isOpen_ker_autDegreeMod C.p han).preimage continuous_subtype_val)
    have := un g 0 (by simpa using MonoidHom.mem_ker.1 hg)
    simp [d, this]
end PadicSections.G.FunctionFieldLanglands.DegreeCharacterDensity
