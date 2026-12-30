import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CompressionIndependence
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.HeckeRingRegularity
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.ThetaValues
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials.HeckeFractionArc
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open MonoidAlgebra (single)
open Polynomial (aeval)

section
variable {P B : Type*} [Monoid P] {U R : Type} [CommRing U] [CommRing R] [Ring B] [Algebra R B]
theorem commute (f : B) (Q Q' : Polynomial R) : Commute (aeval f Q) (aeval f Q') := (Commute.all Q Q').map _
theorem mp_word (x : U →+* R) (f : P) (Q : Polynomial U) : mp x (aeval (single f 1) Q) = aeval (single f (1 : R)) (Q.map x) := by
  rw [mp_aeval, mp_single, x.map_one]

theorem form_agree [IsLocalRing R] {v v' : P → R} (c : IsCoef (ev v)) (c' : IsCoef (ev v')) (M : Submonoid P) (e : ∀ T ∈ M, v T = v' T) {f T : P} (hf : f ∈ M) (hT : T ∈ M)
    {Q Q' : Polynomial R} (s : IsRankOneElement (ev v) (aeval (single f 1) Q)) (s' : IsRankOneElement (ev v') (aeval (single f 1) Q')) :
    form (ev v) (aeval (single f 1) Q) (single T 1) = form (ev v') (aeval (single f 1) Q') (single T 1) := by
  let N := Algebra.adjoin R (M.map (MonoidAlgebra.of R P) : Set (MonoidAlgebra R P))
  have eq {x} (m : x ∈ N) : ev v x = ev v' x := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at m
    exact LinearMap.eqOn_span (by rintro _ ⟨T, m, rfl⟩; simp [e T m]) m
  have w {T} (m : T ∈ M) : single T 1 ∈ N := Algebra.subset_adjoin ⟨T, m, rfl⟩
  have q (Q : Polynomial R) : aeval (single f 1) Q ∈ N := Algebra.adjoin_le (Set.singleton_subset_iff.2 (w hf)) (Polynomial.aeval_mem_adjoin_singleton R _)
  have k := commute (single f (1 : R)) Q Q'
  have i := q Q; have i' := q Q'
  generalize aeval (single f (1 : R)) Q = g, aeval (single f (1 : R)) Q' = g' at *
  have a := s.form_eq c g' (single T 1) g'; have b := s'.form_eq c' g (single T 1) g
  rw [← eq (mul_mem (mul_mem i (mul_mem (mul_mem i' (w hT)) i')) i), ← eq (mul_mem (mul_mem i (mul_mem i' i')) i)] at b
  refine (c.unit_mul (c.unit_mul (eq i' ▸ s'.1) (s.sq c)) (eq i' ▸ s'.1 : IsUnit (ev v g')) : IsUnit (ev v (g' * (g * g) * g'))).mul_left_inj.1 ?_
  simp only [mul_assoc, k.left_comm, k.eq] at a b ⊢
  rw [← a, b]

theorem arc_ribbon [IsDomain R] [IsDiscreteValuationRing R] {w : R} (ir : Irreducible w) : IsRibbon w (fun m => Ideal.span {w ^ m}) (maximalIdeal R) where
  prime := inferInstance
  zero := by simp
  one := by rw [pow_one, ir.maximalIdeal_eq]
  anti _ _ l := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ l)
  mul m r := by simp only [Ideal.mem_span_singleton, pow_succ', mul_dvd_mul_iff_left ir.ne_zero]
  cancel m r u n := (Ideal.unit_mul_mem_iff_mem _ (not_not.1 n)).1
  flat m r h := by
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.1 h
    exact ⟨1, by simp, s, by simp⟩

theorem exists_quot [IsLocalRing R] {a : R} (h : a ∈ maximalIdeal R) :
    ∃ (R' : Type) (_ : CommRing R') (_ : IsLocalRing R') (φ : R →+* R'), IsLocalHom φ ∧ ∀ x, φ x = 0 ↔ a ∣ x :=
  have : Nontrivial (R ⧸ Ideal.span {a}) := Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top h)
  have su := Ideal.Quotient.mk_surjective (I := Ideal.span {a})
  ⟨_, _, .of_surjective' _ su, _, .of_surjective _ su, fun _ => Ideal.Quotient.eq_zero_iff_dvd ..⟩

open Sh in
theorem over_sub {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {n} (X : ArtinAllFields.Cx.Side p K) {L} (lev : ArtinAllFields.Cx.IsLev p L) (φ : R →+* R) {T T' : Oper n R X L} :
    T.Over φ T → T'.Over φ T' → (T - T').Over φ (T - T') := by
  obtain ⟨f, e, -⟩ := Oper.exists_push (N := n) X lev φ lev le_rfl
  simp only [Oper.over_iff X lev φ lev le_rfl, ← e]
  exact fun a b => by rw [f.map_sub, a, b]
end

variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}
variable {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'] {𝔥 : Ideal (𝕋 (OO W) D.K n)}

theorem const (L : IsHighLevel X n b S) {T} (h : T ∈ words X n S) : (X.𝔱.fr n S).IsConst T.1 := by
  have lev (i : Pat.StageIndex₂) := X.𝔱.𝔫.isLev S i.2
  have one : (X.𝔱.fr n S).IsConst (1 : X.Ops n S) := .of_forall fun i φ => (Ex.over_rules X.𝔱.𝔫.X (lev i) φ.toRingHom).1
  have sub {T T' : X.Ops n S} (a : (X.𝔱.fr n S).IsConst T) (b : (X.𝔱.fr n S).IsConst T') : (X.𝔱.fr n S).IsConst (T - T') :=
    (Filter.Eventually.and a b).mono fun i k φ => over_sub X.𝔱.𝔫.X (lev i) φ.toRingHom (k.1 φ) (k.2 φ)
  have zero : (X.𝔱.fr n S).IsConst (0 : X.Ops n S) := sub_self (1 : X.Ops n S) ▸ sub one one
  have neg {T : X.Ops n S} (a : (X.𝔱.fr n S).IsConst T) : (X.𝔱.fr n S).IsConst (-T) := zero_sub T ▸ sub zero a
  induction h using Subring.closure_induction with
  | mem T m =>
    obtain m | ⟨v, k, e⟩ := m
    · exact (L.letter _ m).const
    · rw [e]; exact .of_forall fun i φ => (Ex.over_rules X.𝔱.𝔫.X (lev i) φ.toRingHom).2.1 _ k
  | zero => exact zero
  | one => exact one
  | add T T' _ _ a b => rw [Subring.coe_add, ← sub_neg_eq_add]; exact sub a (neg b)
  | neg T _ a => exact neg a
  | mul T T' _ _ a b => exact (Filter.Eventually.and a b).mono fun i k φ => (Ex.over_rules X.𝔱.𝔫.X (lev i) φ.toRingHom).2.2 _ _ (k.1 φ) (k.2 φ)

seal Frame.cx Frame.op ComplexChoices.crit Frame.ord
theorem reads {g : 𝕋 (OO W) D.K n →+* R} {e val} (r : X.𝔱.Reads (X.Z n S) (X.𝔜.pt 0 n) b g e val) (c : (maximalIdeal R).comap g = 𝔥) (reg : Reg X b S 𝔥)
    (φ : R →+* R') [IsLocalHom φ] (z : φ (g (uT (OO W) D.K n).w ^ m) = 0) :
    Reads X b (φ.comp g) (φ ∘ val) ∧ (maximalIdeal R').comap (φ.comp g) = 𝔥 ∧ fam X n b m S ≤ RingHom.ker (φ.comp g) := by
  have k : (maximalIdeal R').comap (φ.comp g) = 𝔥 := by rw [← Ideal.comap_comap, maximalIdeal_comap, c]
  refine ⟨⟨k ▸ reg, ⟨_, fun T m => r.poly T (Finsupp.support_mapRange m), r.on_.map φ⟩, fun T m α β h => ?_⟩, k, fun x h => zero_dvd_iff.1 (z ▸ map_dvd φ (r.mem m x h))⟩
  have := (residue_eq_zero_iff _).2 (map_nonunit φ _ (r.theta T m α β h))
  rwa [φ.map_sub, φ.map_mul, RingHom.map_sub, RingHom.map_mul, sub_eq_zero] at this

theorem frac (L : IsHighLevel X n b S) (pos : 0 < m) {𝔭 𝔯 : Ideal (PlainUniversalRingEmpty (OO W) D n)} (q : 𝔯.IsPrime) (ge : X.PlainLocus n b S ≤ 𝔯) (le : 𝔯 ≤ overK 𝔭) (e : 𝔯.comap (plainDataHom (OO W) D n) = 𝔥)
    (reg : RegAt (RankInduction₂.hecke (X.Y n b S)) 𝔥) {f} (s : Simple X b m 𝔭 f) {Q : Polynomial (PlainUniversalRingEmpty (OO W) D n)} {c} (k : X.IsForm b m 𝔭 (aeval (single f 1 : X.Poly n S) Q) c)
    {y : 𝕋 (OO W) D.K n →+* R} {val : X.Ops n S → R} (r : Reads X b y val ∧ (maximalIdeal R).comap y = 𝔥 ∧ fam X n b m S ≤ RingHom.ker y) :
    ∃ E : Polynomial R, IsRankOneElement (lin X val) (aeval (single f 1) E) ∧ ∀ T : X.polys n S, ∃ α, ∃ β ∉ 𝔥,
      plainDataHom (OO W) D n β * c T.1 - plainDataHom (OO W) D n α * c 1 ∈ X.C n b m S ∧ y β * form (lin X val) (aeval (single f 1) E) (single T 1) = y α := by
  subst e
  obtain ⟨E, t⟩ := s.hecke 𝔯 q ge le reg
  choose α β ne H using fun T => t.spec L pos ⟨R, _, _, y, val, r.2.1, r.1⟩ (single T 1)
  simp only [mp_word, mp_single, RingHom.map_one] at H
  have h (T) := H T R y val r.1 r.2.1.le r.2.2
  refine ⟨_, (h 1).1, fun T => ⟨α T, β T, ne T, ?_, (h T).2⟩⟩
  obtain ⟨γ⟩ := L.nonempty pos
  obtain ⟨g, pt, ker⟩ := L.gen γ
  obtain ⟨sl, a⟩ := H T _ _ _ g (pt.le.trans reg.le) ker.ge
  rw [isForm_iff L (ge.trans le), isThin_iff L (ge.trans le)] at k
  have sl' := k.1.2 γ
  have a' := k.2.2 γ T
  rw [mp_word] at sl' a'
  rw [sl.form_comm (g.isCoef L) sl' (commute ..)] at a
  rw [← γ.ker, RingHom.mem_ker, γ.x.map_sub, γ.x.map_mul, γ.x.map_mul, ← a', sub_eq_zero, mul_left_comm, mul_comm]
  exact congrArg (· * _) a

end ArtinAllFields.EF.Rat.ThinPolynomials.HeckeFractionArc
