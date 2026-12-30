import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.LiftingPresentations
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Integral
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Contraction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Rigidity StableReduction
open Polynomial (aeval)
open scoped Polynomial

variable {k G : Type} [Field k] [Group G] [Fintype G] {n g : ℕ} {T : Trait k}

namespace StableReduction

open Polynomial in
theorem separable_of_special {Δ : T.O[X]} (hΔ : Δ.Monic) (h : (Δ.map (T.special : T.O →+* k)).Separable) : Δ.Separable := by
  refine (isUnit_resultant_iff_isCoprime hΔ).1 (.of_map (T.special : T.O →+* k) _ ?_)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := (T.special : T.O →+* k)) (p := Δ.derivative))
  rw [← resultant_map_map, hd, resultant_add_right_deg _ _ _ _ _ le_rfl, ← hΔ.natDegree_map (T.special : T.O →+* k),
    (hΔ.map _).coeff_natDegree, one_pow, one_mul, ← derivative_map]
  exact (isUnit_resultant_iff_isCoprime (hΔ.map _)).2 h

theorem fractions_map {A B : Type} [CommRing A] [CommRing B] {W : Cover G n A} (φ : A →+* B) {w : Series G n A}
    (hw : w ∈ W.fractions) : map φ w ∈ (W.map φ).fractions :=
  let ⟨_, hp, h⟩ := hw
  ⟨_, hp.map φ, by simpa only [map_mul, map_poly] using W.map_mem φ h⟩

theorem exists_fraction_lift (W : Cover G n T.O) {a : Series G n k} (ha : a ∈ (W.map (T.special : T.O →+* k)).fractions) :
    ∃ w ∈ W.fractions, map (T.special : T.O →+* k) w = a := by
  obtain ⟨p, hp, h⟩ := ha
  obtain ⟨w, hw, e⟩ := exists_map_special_eq W h
  obtain ⟨w, rfl⟩ := (isUnit_poly (hp.map (algebraMap k T.O))).dvd (a := w)
  rw [map_mul, map_poly, Polynomial.map_map, AlgHom.comp_algebraMap, Algebra.algebraMap_self, Polynomial.map_id] at e
  exact ⟨w, ⟨_, hp.map _, hw⟩, (isUnit_poly hp).mul_left_cancel e⟩

namespace NormalCover
variable {F Γ : Type} [Field F] [Algebra T.K F] [IsFunctionField T.K F] [MulSemiringAction G F] {N : NormalCover T.K G n F}
  [LinearOrderedCommGroupWithZero Γ] {ν : Valuation F Γ} {f u : F} {a b : Series G n k} {W : Cover G n T.O}

variable (N) in
def HasResidue (f : F) (a : Series G n k) : Prop := ∀ i, T.Reduces (sheet i (N.expand f)) (sheet i a)

namespace HasResidue

theorem of_eq {w : Series G n T.O} (h : N.expand f = map (algebraMap T.O T.K) w) :
    N.HasResidue f (map (T.special : T.O →+* k) w) := fun i => h ▸ (specializes_map w i).reduces

variable (N) in
theorem const (c : T.O) : N.HasResidue (algebraMap T.K F (algebraMap T.O T.K c)) (algebraMap k _ (T.special c)) := by
  simpa using of_eq (w := algebraMap _ _ c) (N.expand.commutes _ |>.trans (map_algebraMap _ c).symm)

theorem add (h : N.HasResidue f a) (h' : N.HasResidue u b) : N.HasResidue (f + u) (a + b) :=
  fun i => by simpa only [map_add] using (h i).add (h' i)

theorem mul (h : N.HasResidue f a) (h' : N.HasResidue u b) : N.HasResidue (f * u) (a * b) :=
  fun i => by simpa only [map_mul] using (h i).mul (h' i)

theorem smul (h : N.HasResidue f a) (γ : G) : N.HasResidue (γ • f) (γ • a) :=
  fun i => by simpa only [N.expand_smul, sheet_smul] using h _

theorem unique (h : N.HasResidue f a) (h' : N.HasResidue f b) : a = b := ext_sheet fun i => (h i).unique (h' i)

theorem gauss_le (h : N.HasResidue f a) (i) : N.gauss i f ≤ 1 := (h i).gauss_le

end HasResidue

variable (N) in
theorem gauss_isEquiv (i) : ((N.gauss i).comap (algebraMap T.K F)).IsEquiv T.abs :=
  .of_eq (Valuation.ext (N.gauss_algebraMap i))

section valuations
variable (hν : (ν.comap (algebraMap T.K F)).IsEquiv T.abs) (hx : IsGauss T.K ν N.x)
include hν hx

theorem valuation_le_one (h : ∀ i, N.gauss i f ≤ 1) : ν f ≤ 1 := by
  obtain ⟨q, hq, hf⟩ := exists_primitive_denominator (N.range_eq.le (N.expand.mem_range_self f))
  rw [← N.expand_aeval, ← map_mul] at hf
  have := N.valuation_le_pow (ν := ν) (fun c => hν.le_one_iff_le_one.2 (T.abs_le_one c)) hf
    (fun i => by rw [map_mul, N.gauss_aeval i hq, one_mul]; exact h i) (exists_mem_degreeLE _).choose_spec
  rw [hx.eq_one, max_self, one_pow, map_mul] at this
  obtain ⟨l, hl⟩ := Polynomial.support_nonempty.2 hq
  refine (le_mul_of_one_le_left' (le_trans (hν.one_le_iff_one_le.2 ?_) (hx.coeff_le _ l))).trans this
  rw [Polynomial.coeff_map, T.abs_eq_one (by simpa using hl)]

theorem valuation_lt_one (h : ∀ i, N.gauss i f < 1) : ν f < 1 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨c, hc, i, hi⟩ := N.exists_gauss_eq_one hf
  refine not_le.1 fun H => hi.not_lt ?_
  have := N.valuation_le_one hν hx hc
  rw [Algebra.smul_def, map_mul] at this
  rw [N.gauss_smul]
  exact (mul_le_of_le_one_left' (hν.le_one_iff_le_one.1 ((le_mul_of_one_le_right' H).trans this))).trans_lt (h i)

end valuations

section model
variable (e : N.cover = W.map (algebraMap T.O T.K))
include e

theorem exists_hasResidue (h : ∀ i, N.gauss i f ≤ 1) : ∃ a ∈ (W.map (T.special : T.O →+* k)).fractions, N.HasResidue f a :=
  exists_reduces W (e ▸ N.range_eq.le (N.expand.mem_range_self f)) h

theorem exists_expand_eq_map {w : Series G n T.O} (hw : w ∈ W.fractions) : ∃ f, N.expand f = map (algebraMap T.O T.K) w :=
  N.range_eq.ge (e ▸ fractions_map _ hw)

theorem exists_lift_residue (ha : a ∈ (W.map (T.special : T.O →+* k)).fractions) : ∃ f, N.HasResidue f a := by
  obtain ⟨w, hw, rfl⟩ := exists_fraction_lift W ha
  exact (exists_expand_eq_map e hw).imp fun _ => .of_eq

variable {E : Type} [Field E] [Algebra k E]

theorem gauss_eq_gauss {j₀ : E →ₐ[k] Series G n k} (hj : j₀.range = (W.map (T.special : T.O →+* k)).fractions) (i j) :
    N.gauss i = N.gauss j := Valuation.ext fun f => by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨c, hc, i₀, hi⟩ := N.exists_gauss_eq_one hf
  obtain ⟨a, ha, H⟩ := exists_hasResidue e hc
  obtain ⟨a, rfl⟩ := j₀.mem_range.1 (hj.ge ha)
  have h₀ : a ≠ 0 := fun h => hi.not_lt ((H i₀).gauss_lt_iff.2 (by simp [h]))
  have key (i) : N.gauss i f = (T.abs c)⁻¹ :=
    eq_inv_of_mul_eq_one_right ((N.gauss_smul ..).symm.trans ((H i).gauss_eq ((h₀.isUnit.map j₀).map _).ne_zero))
  rw [key, key]

theorem isEquiv_gauss {j₀ : E →ₐ[k] Series G n k} (hj : j₀.range = (W.map (T.special : T.O →+* k)).fractions)
    (hν : (ν.comap (algebraMap T.K F)).IsEquiv T.abs) (hx : IsGauss T.K ν N.x) : ν.IsEquiv (N.gauss N.first) := by
  refine Valuation.isEquiv_of_val_le_one fun f => ⟨fun h => not_lt.1 fun H => h.not_gt ?_,
    fun h => valuation_le_one hν hx fun i => gauss_eq_gauss e hj i N.first ▸ h⟩
  have hf := (Valuation.ne_zero_iff _).1 H.ne_zero
  rw [Valuation.one_lt_val_iff _ hf] at H ⊢
  exact valuation_lt_one hν hx fun i => gauss_eq_gauss e hj i N.first ▸ H

theorem exists_component [IsAlgClosed k] [CharZero k] (r : ConstantReduction T F E) (hx : IsGauss T.K r.ring.valuation N.x) :
    ∃ π : (W.map (T.special : T.O →+* k)).fractions →ₐ[k] E, Function.Surjective π ∧
      ∀ {f} a, N.HasResidue f a.1 → r.Maps f (π a) := by
  obtain ⟨π, key⟩ : ∃ π : (W.map (T.special : T.O →+* k)).fractions →ₐ[k] E, ∀ {f} a, N.HasResidue f a.1 → r.Maps f (π a) := by
    choose s hs using fun a : (W.map (T.special : T.O →+* k)).fractions => exists_lift_residue e a.2
    choose π hπ using fun a => r.exists_maps (valuation_le_one r.isEquiv hx (hs a).gauss_le)
    have key {f} (a) (h : N.HasResidue f (Subtype.val a)) : r.Maps f (π a) := by
      simpa using (r.maps_zero_of_lt (valuation_lt_one (f := f - s a) r.isEquiv hx fun i => by
        simpa only [gauss_apply, map_sub] using ((h i).sub (hs a i)).gauss_lt_iff.2 (sub_self _))).add (hπ a)
    have const (c : k) : π (algebraMap k _ c) = algebraMap k E c := by
      simpa using (key (algebraMap k _ _) (.const N (algebraMap k _ c))).unique (r.maps_const _)
    exact ⟨⟨.mk' ⟨⟨π, by simpa using const 1⟩, fun a b => (key (a * b) ((hs a).mul (hs b))).unique ((hπ a).mul (hπ b))⟩
      fun a b => (key (a + b) ((hs a).add (hs b))).unique ((hπ a).add (hπ b)), const⟩, key⟩
  refine ⟨π, fun f₀ => ?_, key⟩
  obtain ⟨f, m⟩ := r.exists_lift f₀
  have far (i) : {c : k | N.gauss i (f - algebraMap T.K F (algebraMap T.O T.K (algebraMap k _ c))) < 1}.Subsingleton :=
    fun c hc d hd => by
      have := (N.gauss i).map_sub_lt hd hc
      rw [sub_sub_sub_cancel_left, ← map_sub, ← map_sub, N.gauss_algebraMap, T.abs_lt_one_iff] at this
      simpa [sub_eq_zero] using this
  obtain ⟨c, hc⟩ := (Set.finite_iUnion fun i => (far i).finite).exists_notMem
  rcases eq_or_ne f₀ (algebraMap k E c) with rfl | h₀
  · exact ⟨_, π.commutes c⟩
  obtain ⟨a, ha, H⟩ := exists_hasResidue e fun i =>
    (map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ (not_lt.1 fun h => hc (Set.mem_iUnion.2 ⟨i, h⟩)))
  have h₁ := (key ⟨a, ha⟩ H).unique ((m.sub (r.maps_const _)).inv (by simpa [sub_eq_zero]))
  generalize (⟨a, ha⟩ : (W.map (T.special : T.O →+* k)).fractions) = a at h₁
  obtain ⟨b, hb⟩ := Nodal.exists_restrict_eq (k := k) fun c => (c.restrict a)⁻¹
  have h₂ := congrArg π (Nodal.ext_restrict k (f := a * a * b) (h := a) fun c => by simp [hb])
  refine ⟨b + algebraMap k _ c, ?_⟩
  simp only [map_mul, h₁, AlgHom.commutes, Algebra.algebraMap_self_apply] at h₂
  rw [map_add, π.commutes, ← eq_sub_iff_add_eq]
  have := sub_ne_zero.2 h₀
  field_simp at h₂
  exact h₂

variable [CharZero k] [SMulCommClass G T.K F] {Δ : T.O[X]} {y h : F} (hg : 2 ≤ g) (hW : W.IsStable g Δ)
  (hν : (ν.comap (algebraMap T.K F)).IsEquiv T.abs)
include hg hW hν

omit hg in
theorem valuation_branch_mul_sq (hh : h ∈ sections (canonicalDivisor T.K N.x)) (h₁ : ∀ i, N.gauss i h ≤ 1) :
    ν (aeval N.x (Δ.map (algebraMap T.O T.K))) * ν h ^ 2 ≤ max 1 (ν N.x) ^ (Δ.natDegree - 4) := by
  let := Algebra.compHom T.O (Rat.castHom k)
  have hd : N.expand h ∈ degreeLE G n T.K (-2) := N.mem_degreeLE.2 fun i => (hh _).trans_eq <| by
    rw [canonicalDivisor_apply_of_ord_ne_zero 0] <;> simp [Place.ord, N.valuation_pole]
  rw [← map_pow, ← map_mul]
  refine N.valuation_le_pow (fun c => hν.le_one_iff_le_one.2 (T.abs_le_one c)) ?_ (fun i => ?_) ?_ <;> rw [map_mul, map_pow]
  · rw [N.expand_aeval]
    exact (e ▸ hW.toIsAdmissible.map _).poly_mul_mem (Submodule.pow_mem_pow _ (N.mem_dualizing.2 fun v _ => hh v) 2)
  · exact mul_le_one' (N.gauss_aeval i (hW.monic.map _).ne_zero).le (pow_le_one' (h₁ i) 2)
  · rw [N.expand_aeval, sq]
    exact degreeLE_mono (by rw [hW.monic.natDegree_map]; omega)
      (mul_mem_degreeLE (poly_mem_degreeLE _) (mul_mem_degreeLE hd hd))

theorem valuation_differential_le (hy : IsGauss T.K ν y) (hh : h ∈ sections (canonicalDivisor T.K N.x))
    (h₁ : ∀ i, N.gauss i h ≤ 1) : ν (h * derivative T.K y N.x) ≤ 1 ∧
      (Δ.Separable → ν (h * derivative T.K y N.x) = 1 → IsGauss T.K ν N.x) := by
  have H := valuation_branch_mul_sq e hW hν hh h₁
  have le := hy.derivative_le fun m hm => by simpa using hν.eq_one_iff_eq_one.2 (T.abs_natCast hm)
  let ev : T.O[X] →+* F := Polynomial.eval₂RingHom ((algebraMap T.K F).comp (algebraMap T.O T.K)) N.x
  have hev (p : T.O[X]) : aeval N.x (p.map (algebraMap T.O T.K)) = ev p := Polynomial.eval₂_map ..
  have bound {p d} (hp : Polynomial.natDegree p ≤ d) : ν (ev p) ≤ max 1 (ν N.x) ^ d :=
    valuation_eval₂_le (ν := ν) (φ := (algebraMap T.K F).comp (algebraMap T.O T.K))
      (fun c => hν.le_one_iff_le_one.2 (T.abs_le_one c)) _ hp
  rw [hev] at H
  rw [map_mul]
  rcases lt_or_ge 1 (ν N.x) with hx | hx
  · suffices ν h * ν (derivative T.K y N.x) < 1 from ⟨this.le, fun _ e => (this.ne e).elim⟩
    have := hW.natDegree; have := hW.pos
    simp only [max_eq_right hx.le] at H bound
    have : ν (ev Δ) = ν (N.x ^ Δ.natDegree) := ν.map_eq_of_sub_lt <| by
      have := (bound Δ.eraseLead_natDegree_le).trans_lt (pow_lt_pow_right₀ hx (show _ < Δ.natDegree by omega))
      rw [← Polynomial.self_sub_C_mul_X_pow, map_sub, hW.monic] at this
      simpa [ev] using this
    refine (mul_le_mul' le_rfl (le _)).trans_lt (not_le.1 fun h => H.not_gt ?_)
    rw [this, map_pow, ← pow_sub_mul_pow _ (show 2 ≤ Δ.natDegree by omega), mul_assoc, ← mul_pow, mul_comm (ν N.x)]
    exact (pow_lt_pow_right₀ hx (by omega)).trans_le (le_mul_of_one_le_right' (one_le_pow₀ h))
  simp only [max_eq_left hx, one_pow] at H bound
  set d := ν (derivative T.K y N.x)
  have hd (c : Γ) : c * d ≤ c := mul_le_of_le_one_right' ((le _).trans hx)
  have step (p : T.O[X]) : ν (ev p.derivative) * d ≤ ν (ev p) := by
    simpa only [← hev, Derivation.map_aeval, smul_eq_mul, map_mul, Polynomial.derivative_map] using le (ev p)
  have span {s : Set T.O[X]} (hs : 1 ∈ Ideal.span s) (c : Γ) (hc : ∀ p ∈ s, ν (ev p) * c ≤ ν (ev Δ)) : c * ν h ^ 2 ≤ 1 := by
    suffices ν (ev 1) * c ≤ ν (ev Δ) from (mul_le_mul' (by simpa) le_rfl).trans H
    refine Submodule.span_induction hc (by simp) (fun p q _ _ hp hq => ?_) (fun p q _ hq => ?_) hs
    · rw [map_add]
      rcases ν.map_add' (ev p) (ev q) with h | h
      exacts [(mul_le_mul' h le_rfl).trans hp, (mul_le_mul' h le_rfl).trans hq]
    · rw [smul_eq_mul, map_mul, map_mul, mul_assoc]
      exact mul_le_of_le_one_of_le (bound le_rfl) hq
  refine ⟨(pow_le_one_iff two_ne_zero).1 ?_, fun hs e => .of_le hx fun a => le_trans ?_ (le _)⟩
  · rw [mul_pow, mul_comm]
    refine span (hW.nodal.ge trivial) _ ?_
    rintro p (rfl | rfl | rfl) <;> rw [sq, ← mul_assoc]
    exacts [(hd _).trans (hd _), (hd _).trans (step _), (mul_le_mul' (step _) le_rfl).trans (step _)]
  · have := span (Ideal.mem_span_pair.2 hs) d (by rintro p (rfl | rfl); exacts [hd _, step _])
    rw [sq, ← mul_assoc, mul_comm d, e, one_mul] at this
    rw [map_sub, Derivation.map_algebraMap, sub_zero, ← e]
    exact mul_le_of_le_one_left' this

end model
end NormalCover

variable [IsAlgClosed k] [CharZero k]

theorem separable_of_component {E : Type} [CommRing E] [Algebra k E] [Nodal.IsFunctionRing k E] [MulSemiringAction G E]
    [SMulCommClass G k E] {W : Cover G n k} {Δ : k[X]} (hW : W.IsStable g Δ) (φ : E →ₐ[k] Series G n k)
    (hφ : Function.Injective φ) (hG : ∀ (γ : G) f, φ (γ • f) = γ • φ f) (hr : φ.range = W.fractions)
    {C : GaloisCurve k g G} (π : E →ₐ[k] C.F) (hπ : Function.Surjective π) : Δ.Separable ∧ Function.Injective π := by
  obtain ⟨j, rfl⟩ := W.exists_coordinate φ hφ hG hr
  obtain ⟨X, hX, hs⟩ := hW.exists_models j hr
  have e : X.degree (.ofHom π hπ) = ∑ c, X.degree c + (X.branchesOn (.ofHom π hπ)).card := by
    rw [hs.sum_degree, Nodal.Gluing.degree, genus_eq_of_equiv (Nodal.Component.equivOfHom π hπ)]
    linarith [C.genus_eq]
  have only (c : Nodal.Component k E) : c = .ofHom π hπ := by_contra fun h => by
    have := Finset.single_lt_sum h (Finset.mem_univ _) (Finset.mem_univ _) (hs.degree_pos c) fun c _ _ => (hs.degree_pos c).le
    omega
  refine ⟨hX.separable_iff.2 (Finset.eq_empty_of_forall_notMem fun ⟨c, v⟩ h => ?_), (injective_iff_map_eq_zero π).2
    fun f hf => Nodal.IsFunctionRing.eq_zero f fun c => only c ▸ Nodal.Component.restrict_ofHom_eq_zero.2 hf⟩
  have := Finset.card_pos.2 ⟨v, show v ∈ X.branchesOn c from Finset.mem_preimage.2 h⟩
  have := Finset.single_le_sum (fun c _ => (hs.degree_pos c).le) (Finset.mem_univ c)
  rw [← only c] at e
  omega

variable {C : GaloisCurve T.K g G} {C₀ : GaloisCurve k g G} {W : Cover G n T.O} {Δ : T.O[X]}

omit [IsAlgClosed k] in
theorem NormalCover.exists_of_isStable (hW : W.IsStable g Δ) (j : C.Presentation (W.map (algebraMap T.O T.K))) :
    ∃ N : NormalCover T.K G n C.F, N.expand = j.expand ∧ N.cover = W.map (algebraMap T.O T.K) :=
  let := Algebra.compHom T.O (Rat.castHom k)
  have := (sheet (A := T.K) ((1 : G), (⟨0, hW.pos⟩ : Fin n))).domain_nontrivial
  NormalCover.exists_of_isSmooth ⟨_, hW.map _, (separable_of_component (hW.map _) j.expand j.expand.injective
    j.expand_smul j.range_eq (.id _ _) Function.surjective_id).1⟩ j

variable (r : C.Reduction T C₀) {m : ℕ} {W₀ : Cover G m k} (hW₀ : W₀.IsSmooth g) (j₀ : C₀.Presentation W₀)
include hW₀ j₀

theorem exists_smooth_model : ∃ (N : NormalCover T.K G m C.F) (W : Cover G m T.O), N.cover = W.map (algebraMap T.O T.K) ∧
    W.IsSmooth g ∧ ∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation C.F Γ},
      (ν.comap (algebraMap T.K C.F)).IsEquiv T.abs → IsGauss T.K ν N.x → ν.IsEquiv r.ring.valuation := by
  let := Algebra.compHom T.O (Rat.castHom k)
  obtain ⟨W, j, rfl, H⟩ := r.exists_model hW₀ j₀
  obtain ⟨N₀, hj₀, -⟩ := NormalCover.exists_of_isSmooth hW₀ j₀
  obtain ⟨Δ₀, h₀, hs⟩ := hW₀
  obtain ⟨Δ, hW⟩ := Cover.exists_isStable_of_isLocalHom _ h₀
  obtain rfl := (hW.toIsAdmissible.map _).unique h₀.toIsAdmissible
  obtain ⟨N, hj, e⟩ := NormalCover.exists_of_isStable hW j
  obtain ⟨⟨x, mem⟩, h₁, h₂⟩ := H coord ⟨1, Polynomial.monic_one, by simpa using W.coord_mem⟩
  rw [map_coord] at h₁ h₂
  obtain rfl : x = N.x := N.injective (by rwa [N.expand_x, hj])
  have : (constantReduction r).Maps N.x N₀.x := ⟨mem, N₀.injective (by rwa [N₀.expand_x, hj₀])⟩
  exact ⟨N, W, e, ⟨Δ, hW, separable_of_special hW.monic hs⟩, fun hν hx => (N.isEquiv_gauss e j₀.range_eq hν hx).trans
    (N.isEquiv_gauss e j₀.range_eq (constantReduction r).isEquiv (this.isGauss N₀.transcendental)).symm⟩

theorem isGauss_of_isStable (hg : 2 ≤ g) (hW : W.IsStable g Δ) {N : NormalCover T.K G n C.F}
    (e : N.cover = W.map (algebraMap T.O T.K)) : IsGauss T.K r.ring.valuation N.x := by
  obtain ⟨N', W', e', ⟨Δ', hW', hs⟩, H⟩ := exists_smooth_model r hW₀ j₀
  obtain ⟨h, hh, h₁, i, hi⟩ : ∃ h ∈ sections (canonicalDivisor T.K N.x), (∀ i, N.gauss i h ≤ 1) ∧ ∃ i, N.gauss i h = 1 := by
    obtain ⟨h, hh, e⟩ := exists_mem_sections_canonicalDivisor
      (by have := C.genus_eq; zify at hg ⊢; nlinarith) N.transcendental (N.pole N.first)
    obtain ⟨c, hc⟩ := N.exists_gauss_eq_one ((Valuation.ne_zero_iff _).1 (e.trans_ne WithZero.exp_ne_zero))
    exact ⟨_, Submodule.smul_mem _ c hh, hc⟩
  have hh' : h * derivative T.K N'.x N.x ∈ sections (canonicalDivisor T.K N'.x) := by
    simpa [canonicalDivisor_eq N'.transcendental N.transcendental] using mul_mem_sections hh
      (mem_sections (D := -principalDivisor T.K (derivative T.K N'.x N.x)) (f := derivative T.K N'.x N.x).2 (by simp))
  have := H (N.gauss_isEquiv i) <| (N'.valuation_differential_le e' hg hW' (N.gauss_isEquiv i) (N.isGauss i) hh'
    fun j => (N.valuation_differential_le e hg hW (N'.gauss_isEquiv j) (N'.isGauss j) hh h₁).1).2 hs <| by
      rwa [mul_assoc, derivative_mul_derivative N'.transcendental, derivative_self N.transcendental, mul_one]
  exact .of_le (this.le_one_iff_le_one.1 (N.gauss_x i).le) fun a => this.one_le_iff_one_le.1 ((N.isGauss i).one_le a)

theorem isSmooth_of_reduction (hg : 2 ≤ g) (hW : W.IsStable g Δ) (j : C.Presentation (W.map (algebraMap T.O T.K))) :
    Δ.Separable ∧ ∃ j₀ : C₀.Presentation (W.map (T.special : T.O →+* k)), r.Compatible W j j₀.expand := by
  let := Algebra.compHom T.O (Rat.castHom k)
  obtain ⟨N, hj, e⟩ := NormalCover.exists_of_isStable hW j
  obtain ⟨π, hπ, H⟩ := N.exists_component e (constantReduction r) (isGauss_of_isStable r hW₀ j₀ hg hW e)
  obtain ⟨hs, inj⟩ := separable_of_component (hW.map (T.special : T.O →+* k)) (Subalgebra.val _) Subtype.val_injective
    (fun _ _ => rfl) (Subalgebra.range_val _) π hπ
  obtain ⟨φ, hφ⟩ : ∃ φ : C₀.F →ₐ[k] Series G n k, ∀ a, φ (π a) = a :=
    ⟨(Subalgebra.val _).comp (AlgEquiv.ofBijective π ⟨inj, hπ⟩).symm.toAlgHom,
      fun a => congrArg Subtype.val ((AlgEquiv.ofBijective π ⟨inj, hπ⟩).symm_apply_apply a)⟩
  refine ⟨separable_of_special hW.monic hs, ⟨φ, fun γ => hπ.forall.2 fun a => ?_, SetLike.ext fun a => ?_⟩, fun w hw => ?_⟩
  · obtain ⟨f, hf⟩ := N.exists_lift_residue e a.2
    rw [(maps_smul r γ (H a hf)).unique (H (γ • a) (hf.smul γ)), hφ, hφ]; rfl
  · simp [hπ.exists, hφ]
  · obtain ⟨f, hf⟩ := N.exists_expand_eq_map e hw
    obtain ⟨mem, h⟩ := H ⟨_, fractions_map _ hw⟩ (.of_eq hf)
    exact ⟨⟨f, mem⟩, hj ▸ hf, (congrArg φ h).trans (hφ _)⟩

end StableReduction

theorem GaloisCurve.exists_reduction [IsAlgClosed k] [CharZero k] {C : GaloisCurve T.K g G} {C₀ : GaloisCurve k g G}
    {W : Cover G n T.O} (hW : W.IsSmooth g) (j : C.Presentation (W.map (algebraMap T.O T.K)))
    (j₀ : C₀.Presentation (W.map (T.special : T.O →+* k))) : ∃ r : Reduction T C C₀, r.Compatible W j j₀.expand := by
  obtain ⟨N, hj, e⟩ := NormalCover.exists_of_isStable hW.choose_spec.1 j
  have := (sheet (A := k) N.first).domain_nontrivial
  obtain ⟨R, hR⟩ : ∃ R : ValuationSubring C.F, ∀ {f}, f ∈ R ↔ ∀ i, N.gauss i f ≤ 1 :=
    ⟨(N.gauss N.first).valuationSubring, fun h i => N.gauss_eq_gauss e j₀.range_eq i N.first ▸ h, fun h => h _⟩
  have (f : R) : ∃ a, N.HasResidue f (j₀.expand a) := by
    simpa [← j₀.range_eq] using N.exists_hasResidue e (hR.1 f.2)
  choose ρ hρ using this
  have key {f a} (h : N.HasResidue f (j₀.expand a)) : ∃ mem : f ∈ R, ρ ⟨f, mem⟩ = a :=
    ⟨hR.2 h.gauss_le, j₀.expand.injective ((hρ _).unique h)⟩
  obtain ⟨ρ, rfl⟩ : ∃ ρ' : R →+* C₀.F, ρ' = ρ := by
    refine ⟨.mk' ⟨⟨ρ, (key ?_).2⟩, fun a b => (key ?_).2⟩ fun a b => (key ?_).2, rfl⟩
    · simpa using NormalCover.HasResidue.const N 1
    · simpa using (hρ a).mul (hρ b)
    · simpa using (hρ a).add (hρ b)
  have surj : Function.Surjective ρ := fun a =>
    let ⟨_, hf⟩ := N.exists_lift_residue e (j₀.range_eq.le (j₀.expand.mem_range_self a))
    ⟨_, (key hf).2⟩
  refine ⟨⟨R, ρ, surj, fun c => key (by simpa using NormalCover.HasResidue.const N c),
    fun γ f => key (j₀.expand_smul γ _ ▸ (hρ f).smul γ)⟩, fun w hw => ?_⟩
  obtain ⟨f, hf⟩ := N.exists_expand_eq_map e hw
  have h := NormalCover.HasResidue.of_eq hf
  obtain ⟨f, rfl⟩ : ∃ f' : R, f' = f := ⟨⟨f, hR.2 h.gauss_le⟩, rfl⟩
  dsimp only
  rw [← hj]
  exact ⟨f, hf, (hρ f).unique h⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli
