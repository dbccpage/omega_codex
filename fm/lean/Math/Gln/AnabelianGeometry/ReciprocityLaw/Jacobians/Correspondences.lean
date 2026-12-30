import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
open ProPGrothendieck.FW

namespace Correspondence
variable {k F F' L L' : Type} [Field k] [Field F] [Field F'] [Field L] [Field L'] [Algebra k F]
  [Algebra k F'] [Algebra k L] [Algebra k L']

variable (k) in
def HasPush (e : F →+* L) : Prop :=
  ∃ r : Pl k L → Pl k F, (∀ W, (r W).1 = W.1.comap e) ∧ ∀ E : Pl k L →₀ ℤ, (E : Pic k L) = 0 →
    ((E.mapDomain r : Pl k F →₀ ℤ) : Pic k F) = 0

namespace HasPush
variable {e : F →+* L} (h : HasPush k e)

def pic : Pic k L →+ Pic k F :=
  QuotientAddGroup.map _ _ (Finsupp.mapDomain.addMonoidHom h.choose) fun E hE =>
    AddSubgroup.mem_comap.2 <| (QuotientAddGroup.eq_zero_iff _).1 <|
      h.choose_spec.2 E ((QuotientAddGroup.eq_zero_iff _).2 hE)

def push : To k L →+ To k F :=
  (h.pic.comp (AddSubgroup.subtype _)).codRestrict _ fun y => h.pic.isOfFinAddOrder y.2

theorem coe_push {y : To k L} {E : Pl k L →₀ ℤ} (hE : y.1 = E) :
    (h.push y).1 = (E.mapDomain h.choose : Pl k F →₀ ℤ) :=
  congrArg h.pic hE

theorem pushforwardRel_iff_push_eq {y : To k L} {x : To k F} : Ph e y x ↔ h.push y = x := by
  constructor
  · rintro ⟨E, r, hr, hy, hx⟩
    obtain rfl : r = h.choose :=
      funext fun W => Subtype.ext ((hr W).trans (h.choose_spec.1 W).symm)
    exact Subtype.ext ((h.coe_push hy).trans hx.symm)
  · rintro rfl
    obtain ⟨E, hE⟩ := QuotientAddGroup.mk_surjective y.1
    exact ⟨E, _, h.choose_spec.1, hE.symm, h.coe_push hE.symm⟩

theorem pushforwardRel_push (y : To k L) : Ph e y (h.push y) := h.pushforwardRel_iff_push_eq.2 rfl

theorem pushforwardRel_comp {e' : L →+* L'} {z : To k L'} {y : To k L} (hz : Ph e' z y) :
    Ph (e'.comp e) z (h.push y) := by
  obtain ⟨E, r, hr, hz, hy⟩ := hz
  refine ⟨E, h.choose ∘ r, fun W => ?_, hz, ?_⟩
  · rw [Function.comp_apply, h.choose_spec.1, hr, ValuationSubring.comap_comap]
  · rw [h.coe_push hy, Finsupp.mapDomain_comp]

theorem comp {e' : L →+* L'} (h' : HasPush k e') (h : HasPush k e) : HasPush k (e'.comp e) := by
  obtain ⟨r, hr, hp⟩ := h
  obtain ⟨r', hr', hp'⟩ := h'
  refine ⟨r ∘ r', fun W => ?_, fun E hE => ?_⟩
  · rw [Function.comp_apply, hr, hr', ValuationSubring.comap_comap]
  · rw [Finsupp.mapDomain_comp]
    exact hp _ (hp' E hE)

include h in
theorem pushforwardRel_of_comp {e' : L →+* L'} (h' : HasPush k e') {z : To k L'} {x : To k F}
    (hz : Ph (e'.comp e) z x) : Ph e (h'.push z) x :=
  h.pushforwardRel_iff_push_eq.2 (((h'.comp h).pushforwardRel_iff_push_eq.1 (h.pushforwardRel_comp (h'.pushforwardRel_push z))).symm.trans
    ((h'.comp h).pushforwardRel_iff_push_eq.1 hz))

end HasPush

section semilinear
variable (e : F ≃+* L) (g : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k L (g c))

include he in
theorem symm_algebraMap (c : k) : e.symm (algebraMap k L c) = algebraMap k F (g.symm c) := by
  rw [e.symm_apply_eq, he, g.apply_symm_apply]

def comapPlace (W : Pl k L) : Pl k F :=
  ⟨W.1.comap e.toRingHom, fun c => show e _ ∈ W.1 from he c ▸ W.2.1 _, fun h => W.2.2 <|
    top_unique fun x _ => by simpa using h.ge (ValuationSubring.mem_top (e.symm x))⟩

theorem comapPlace_bijective : Function.Bijective (comapPlace e g he) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨comapPlace e.symm g.symm (symm_algebraMap e g he), ?_, ?_⟩ <;>
  exact fun W => Subtype.ext (by ext; simp [comapPlace])

include he in
theorem hasPush_ringEquiv : HasPush k e.toRingHom := by
  refine ⟨comapPlace e g he, fun _ => rfl, fun E hE => ?_⟩
  rw [QuotientAddGroup.eq_zero_iff] at hE ⊢
  rw [← Finsupp.mapDomain.addMonoidHom_apply, ← AddSubgroup.mem_comap]
  refine (AddSubgroup.closure_le _).2 ?_ hE
  rintro D ⟨f, hf, hD⟩
  refine AddSubgroup.subset_closure ⟨e.symm f, by simpa using hf, fun V t ht => ?_⟩
  obtain ⟨W, rfl⟩ := (comapPlace_bijective e g he).2 V
  have hv : (comapPlace e g he W).1.valuation.IsEquiv (W.1.valuation.comap e.toRingHom) :=
    Valuation.isEquiv_of_val_le_one fun x =>
      (ValuationSubring.valuation_le_one_iff _ x).trans (W.1.valuation_le_one_iff (e x)).symm
  have hu : Un W (e t) := ⟨hv.lt_one_iff_lt_one.1 ht.1, e.surjective.forall.2 fun a ha =>
    (hv a t).1 (ht.2 a (hv.lt_one_iff_lt_one.2 ha))⟩
  rw [Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.mapDomain_apply_of_injective (comapPlace_bijective e g he).1, ← map_zpow₀, hv.eq_iff]
  simpa using hD W _ hu

end semilinear

theorem fg_fieldRange (hF : Fn k F) (e : F →ₐ[k] L) : e.fieldRange.FG := by
  obtain ⟨s, hs⟩ := hF.1
  rw [e.fieldRange_eq_map, ← hs, IntermediateField.adjoin_map]
  exact IntermediateField.fg_adjoin_of_finite (s.finite_toSet.image _)

theorem exists_compositum (hF : Fn k F) (hL : Fn k L) (hL' : Fn k L') (a : F →ₐ[k] L)
    (a' : F →ₐ[k] L') : ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (b : L →ₐ[k] M)
      (b' : L' →ₐ[k] M), Fn k M ∧ b.comp a = b'.comp a' := by
  algebraize [a.toRingHom, a'.toRingHom]
  have : Algebra.IsAlgebraic F L' := by
    have h := trdeg_add_eq k F (A := L')
    rw [hF.2, hL'.2] at h
    exact trdeg_eq_zero_iff.1 (Cardinal.eq_of_add_eq_add_left (h.trans (add_zero _).symm)
      Cardinal.one_lt_aleph0)
  let b := IsScalarTower.toAlgHom k L (AlgebraicClosure L)
  let j : L' →ₐ[F] AlgebraicClosure L := IsAlgClosed.lift
  let b' := j.restrictScalars k
  let M := b.fieldRange ⊔ b'.fieldRange
  let i : L →ₐ[k] M := b.codRestrict M.toSubalgebra fun x => (le_sup_left : _ ≤ M) ⟨x, rfl⟩
  let i' : L' →ₐ[k] M := b'.codRestrict M.toSubalgebra fun x => (le_sup_right : _ ≤ M) ⟨x, rfl⟩
  refine ⟨M, inferInstance, inferInstance, i, i', ⟨?_, le_antisymm ?_ ?_⟩,
    AlgHom.ext fun x => Subtype.ext (j.commutes x).symm⟩
  · exact IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2
      (IntermediateField.fg_sup (fg_fieldRange hL b) (fg_fieldRange hL' b')))
  · refine (trdeg_le_of_injective M.val Subtype.val_injective).trans ?_
    rw [← trdeg_add_eq k L, hL.2, trdeg_eq_zero, add_zero]
  · exact hL.2.ge.trans (trdeg_le_of_injective i i.injective)

theorem exists_twist {k' : Type} [Field k'] (g : k ≃+* k') (hL : Fn k L) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra k' M) (t : L ≃+* M), Fn k' M ∧
      ∀ c, t (algebraMap k L c) = algebraMap k' M (g c) := by
  algebraize [g.symm.toRingHom, (algebraMap k L).comp g.symm.toRingHom]
  have : Module.Finite k' k := .of_surjective (Algebra.linearMap k' k) g.symm.surjective
  have := IntermediateField.fg_top_iff.1 hL.1
  refine ⟨L, inferInstance, inferInstance, .refl L,
    ⟨IntermediateField.fg_top_iff.2 (.comp k' k L), ?_⟩,
    fun c => congrArg (algebraMap k L) (g.symm_apply_apply c).symm⟩
  rw [← trdeg_add_eq k' k, hL.2, trdeg_eq_zero, zero_add]

theorem fn_family (X : Fam k) (i : Fin X.r) : Fn k (X.F i) := ⟨⟨_, (X.gen i).1⟩, (X.gen i).2⟩

theorem co_zero (hF : Fn k F) : Co (0 : To k F →+ To k F') :=
  ⟨F, inferInstance, inferInstance, 0, .id k F, Fin.elim0, Fin.elim0, hF, by simp⟩

variable [CharZero k] [IsAlgClosed k]

theorem hasPush (hP : PushForward) (hF : Fn k F) (hL : Fn k L) (e : F →ₐ[k] L) :
    HasPush k e.toRingHom := hP k F L hF hL e

theorem co_add (hP : PushForward) (hF : Fn k F) (hF' : Fn k F') {φ ψ : To k F →+ To k F'}
    (hφ : Co φ) (hψ : Co ψ) : Co (φ + ψ) := by
  obtain ⟨L, _, _, n, a, c, m, hL, hφ⟩ := hφ
  obtain ⟨L', _, _, n', a', c', m', hL', hψ⟩ := hψ
  obtain ⟨M, _, _, b, b', hM, hb⟩ := exists_compositum hF hL hL' a a'
  refine ⟨M, inferInstance, inferInstance, n + n', b.comp a,
    Fin.append (fun i => b.comp (c i)) (fun i => b'.comp (c' i)), Fin.append m m', hM,
    fun y x z hx hz => ?_⟩
  simp only [Fin.forall_fin_add, Fin.append_left, Fin.append_right] at hz
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, AddMonoidHom.add_apply]
  congr 1
  · exact hφ _ _ _ ((hasPush hP hF hL a).pushforwardRel_of_comp (hasPush hP hL hM b) hx) fun i =>
      (hasPush hP hF' hL (c i)).pushforwardRel_of_comp _ (hz.1 i)
  · rw [hb] at hx
    exact hψ _ _ _ ((hasPush hP hF hL' a').pushforwardRel_of_comp (hasPush hP hL' hM b') hx) fun i =>
      (hasPush hP hF' hL' (c' i)).pushforwardRel_of_comp _ (hz.2 i)

theorem co_conj (hP : PushForward) (hF : Fn k F) (hF' : Fn k F') (g : k ≃+* k) (s : F ≃+* F)
    (s' : F' ≃+* F') (hs : ∀ c, s (algebraMap k F c) = algebraMap k F (g.symm c))
    (hs' : ∀ c, s' (algebraMap k F' c) = algebraMap k F' (g c)) (p : HasPush k s.symm.toRingHom)
    (p' : HasPush k s'.symm.toRingHom) {φ : To k F →+ To k F'} (hφ : Co φ) :
    Co (p'.push.comp (φ.comp p.push)) := by
  obtain ⟨L, _, _, n, a, c, m, hL, hφ⟩ := hφ
  obtain ⟨M, _, _, t, hM, ht⟩ := exists_twist g hL
  have pt := hasPush_ringEquiv t g ht
  have pc := fun i => hasPush hP hF' hL (c i)
  refine ⟨M, inferInstance, inferInstance, n,
    ⟨(t.toRingHom.comp a.toRingHom).comp s.toRingHom, by simp [hs, ht]⟩,
    fun i => ⟨t.toRingHom.comp ((c i).toRingHom.comp s'.symm.toRingHom), by
      simp [symm_algebraMap s' g hs', ht]⟩, m, hM, fun y x z hx hz => ?_⟩
  have hx' : Ph (t.toRingHom.comp a.toRingHom) y (p.push x) := by
    convert p.pushforwardRel_comp hx using 1
    ext
    simp
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    hφ _ _ _ ((hasPush hP hF hL a).pushforwardRel_of_comp pt hx') fun i => (pc i).pushforwardRel_push _, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, p'.pushforwardRel_iff_push_eq.1 (p'.pushforwardRel_of_comp (pc i) (((pc i).comp p').pushforwardRel_of_comp pt (hz i)))]

end Correspondence

open Correspondence in
theorem correspondences_of (hP : PushForward) : Correspondences := by
  intro k _ _ _ X Y
  refine ⟨⟨fun _ _ => 0, fun i _ => co_zero (fn_family X i), by simp⟩, ?_, ?_⟩
  · rintro φ φ' ⟨ψ, hψ, h⟩ ⟨ψ', hψ', h'⟩
    exact ⟨fun i j => ψ i j + ψ' i j,
      fun i j => co_add hP (fn_family X i) (fn_family Y j) (hψ i j) (hψ' i j),
      by simp [h, h', Finset.sum_add_distrib]⟩
  · rintro g u u' φ ⟨-, hu⟩ ⟨-, hu'⟩ ⟨ψ, hψ, h⟩
    choose s hs _ hu using hu
    choose s' hs' _ hu' using hu'
    have p := fun i => hasPush_ringEquiv _ _ (symm_algebraMap _ _ (hs i))
    have p' := fun j => hasPush_ringEquiv _ _ (symm_algebraMap _ _ (hs' j))
    refine ⟨_, fun i j => co_conj hP (fn_family X i) (fn_family Y j) g (s i) (s' j) (hs i) (hs' j)
      (p i) (p' j) (hψ i j), fun x j => ?_⟩
    simp only [AddMonoidHom.comp_apply]
    rw [← (p' j).pushforwardRel_iff_push_eq.1 (hu' j _), h, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(p i).pushforwardRel_iff_push_eq.1 (hu i x)]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
