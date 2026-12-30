import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Ideals.GenericFibreIrreducible
section
namespace FermatProofs.S_IntermediateField_mem_adjoin_sum_mul_of_isSeparable_of_algebraicIndependent

set_option autoImplicit false

open Polynomial

namespace BertiniForFieldExtensions

section Transport

variable {R₁ R₂ L L' : Type*} [Field R₁] [Field R₂] [Field L] [Field L']
  [Algebra R₁ L] [Algebra R₂ L']

theorem isSeparable_transport (e : R₁ ≃+* R₂) (σ : L →+* L')
    (he : ∀ r, algebraMap R₂ L' (e r) = σ (algebraMap R₁ L r)) {y : L}
    (h : IsSeparable R₁ y) : IsSeparable R₂ (σ y) := by
  have hp : (minpoly R₁ y).Separable := h
  have hmap : ((minpoly R₁ y).map e.toRingHom).Separable := hp.map
  have hroot : aeval (σ y) ((minpoly R₁ y).map e.toRingHom) = 0 := by
    rw [aeval_def, eval₂_map]
    have hcomp : (algebraMap R₂ L').comp e.toRingHom = σ.comp (algebraMap R₁ L) := by
      ext r; simp [he]
    rw [hcomp, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  exact hmap.of_dvd (minpoly.dvd R₂ (σ y) hroot)

end Transport

section TransportSub

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

theorem isSeparable_of_le {E₁ E₂ : IntermediateField k L} (h : E₁ ≤ E₂) {y : L}
    (hy : IsSeparable E₁ y) : IsSeparable E₂ y := by
  have hp : (minpoly E₁ y).Separable := hy
  set ι : E₁ →+* E₂ := (IntermediateField.inclusion h).toRingHom
  have hmap : ((minpoly E₁ y).map ι).Separable := hp.map
  have hroot : aeval y ((minpoly E₁ y).map ι) = 0 := by
    rw [aeval_def, eval₂_map]
    have hcomp : (algebraMap E₂ L).comp ι = algebraMap E₁ L := by
      ext r; rfl
    rw [hcomp, ← aeval_def, minpoly.aeval]
  exact hmap.of_dvd (minpoly.dvd E₂ y hroot)

theorem transcendental_of_le {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {S₁ S₂ : Subalgebra R A} (h : S₁ ≤ S₂) {t : A} (ht : Transcendental S₂ t) :
    Transcendental S₁ t := by
  rintro ⟨p, hp0, hp⟩
  apply ht
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (Subalgebra.inclusion_injective h)).mpr hp0
  · rw [aeval_def, eval₂_map]
    have hcomp : (algebraMap S₂ A).comp (Subalgebra.inclusion h).toRingHom = algebraMap S₁ A := by
      ext r; rfl
    rw [hcomp, ← aeval_def, hp]

theorem transcendental_of_le' {E₁ E₂ : IntermediateField k L} (h : E₁ ≤ E₂) {t : L}
    (ht : Transcendental E₂ t) : Transcendental E₁ t := by
  rintro ⟨p, hp0, hp⟩
  apply ht
  refine ⟨p.map (IntermediateField.inclusion h).toRingHom, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (IntermediateField.inclusion_injective h)).mpr hp0
  · rw [aeval_def, eval₂_map]
    have hcomp : (algebraMap E₂ L).comp (IntermediateField.inclusion h).toRingHom =
        algebraMap E₁ L := by
      ext r; rfl
    rw [hcomp, ← aeval_def, hp]

theorem restrictScalars_adjoin_eq (K : Type*) [Field K] [Algebra k K] [Algebra K L]
    [IsScalarTower k K L] (S : Set L) :
    (IntermediateField.adjoin K S).restrictScalars k =
      IntermediateField.adjoin k (Set.range (algebraMap K L) ∪ S) := by
  apply IntermediateField.toSubfield_injective
  rw [IntermediateField.restrictScalars_toSubfield, IntermediateField.adjoin_toSubfield,
    IntermediateField.adjoin_toSubfield]
  apply le_antisymm
  · apply Subfield.closure_mono
    exact Set.subset_union_right
  · apply Subfield.closure_le.mpr
    rintro z (⟨a, rfl⟩ | hz)
    · apply Subfield.subset_closure
      exact Or.inl ⟨algebraMap k K a, (IsScalarTower.algebraMap_apply k K L a).symm⟩
    · exact Subfield.subset_closure hz

end TransportSub

theorem separable_scaleRoots {K : Type*} [Field K] {p : K[X]} (hp : p.Separable) {c : K}
    (hc : c ≠ 0) : (p.scaleRoots c).Separable := by
  let E := AlgebraicClosure K
  have hp0 : p ≠ 0 := hp.ne_zero
  rw [← Polynomial.separable_map (algebraMap K E)] at hp ⊢
  have hlc : algebraMap K E p.leadingCoeff ≠ 0 := by
    rw [_root_.map_ne_zero]; exact leadingCoeff_ne_zero.mpr hp0
  rw [map_scaleRoots _ _ _ hlc]
  have hp0' : p.map (algebraMap K E) ≠ 0 := Polynomial.map_ne_zero hp0
  have hc' : IsUnit (algebraMap K E c) := (IsUnit.mk0 c hc).map _
  rw [← nodup_roots_iff_of_splits (scaleRoots_ne_zero hp0' _) (IsAlgClosed.splits _),
    roots_scaleRoots _ hc']
  exact (nodup_roots hp).map (mul_right_injective₀ hc'.ne_zero)

section SC1

variable {F M L : Type*} [Field F] [Field M] [Field L] [Algebra F L] [Algebra M L]

open IntermediateField in

theorem mem_adjoin_simple_of_isSeparable_of_transcendental [Infinite F]
    (φ : F →+* M) (hφ : ∀ a, algebraMap M L (φ a) = algebraMap F L a)
    (hsc : ∀ m : M, IsSeparable F (algebraMap M L m) → ∃ a, φ a = m)
    {t : L} (ht : Transcendental M t) {y : L} (hy : y ∈ M⟮t⟯)
    (hsep : IsSeparable F⟮t⟯ y) : y ∈ F⟮t⟯ := by
  classical

  set Ft : IntermediateField F L := F⟮t⟯ with hFt
  let ιF : F[X] →ₐ[F] L := aeval t
  let ιM : M[X] →ₐ[M] L := aeval t
  have hcompRing : (algebraMap M L).comp φ = algebraMap F L := RingHom.ext hφ
  have hcomp : ∀ p : F[X], ιM (p.map φ) = ιF p := by
    intro p
    change aeval t (p.map φ) = aeval t p
    rw [aeval_def, eval₂_map, hcompRing, ← aeval_def]
  have hιM_inj : Function.Injective ιM := transcendental_iff_injective.mp ht
  have htF : Transcendental F t := by
    rw [transcendental_iff_injective]
    intro p q hpq
    have : ιM (p.map φ) = ιM (q.map φ) := by rw [hcomp, hcomp]; exact hpq
    exact Polynomial.map_injective φ φ.injective (hιM_inj this)
  have hιF_inj : Function.Injective ιF := transcendental_iff_injective.mp htF
  have hιF_mem : ∀ p : F[X], ιF p ∈ Ft := fun p =>
    algebra_adjoin_le_adjoin F {t} (aeval_mem_adjoin_singleton F t)

  set q : Ft[X] := minpoly Ft y with hq
  have hyint : IsIntegral Ft y := hsep.isIntegral
  have hqmonic : q.Monic := minpoly.monic hyint
  have hqsep : q.Separable := hsep
  have hqy : aeval y q = 0 := minpoly.aeval Ft y
  set d : ℕ := q.natDegree with hd

  have hrep : ∀ i : ℕ, ∃ r s : F[X], ιF s ≠ 0 ∧ (q.coeff i : L) * ιF s = ιF r := by
    intro i
    have hmem : (q.coeff i : L) ∈ F⟮t⟯ := (q.coeff i).2
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff F _).mp hmem
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, ?_, ?_⟩
      · change aeval t (1 : F[X]) ≠ 0; simp
      · rw [hrs, hs, div_zero, zero_mul]; change (0 : L) = aeval t (0 : F[X]); simp
    · refine ⟨r, s, hs, ?_⟩
      rw [hrs]; change aeval t r / aeval t s * aeval t s = aeval t r
      exact div_mul_cancel₀ _ hs
  choose r s hs hrs using hrep

  set c : F[X] := ∏ i ∈ Finset.range d, s i with hc
  have hcL : ιF c = ∏ i ∈ Finset.range d, ιF (s i) := by simp [hc, map_prod]
  have hcL0 : ιF c ≠ 0 := by
    rw [hcL]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hs i
  set qL : L[X] := q.map (algebraMap Ft L) with hqL
  have hqLmonic : qL.Monic := hqmonic.map _
  have hqLdeg : qL.natDegree = d := by rw [hqL, hqmonic.natDegree_map]
  have hqLsep : qL.Separable := hqsep.map
  set QL : L[X] := qL.scaleRoots (ιF c) with hQL
  set y₁ : L := ιF c * y with hy₁
  have hQLy₁ : aeval y₁ QL = 0 := by
    have h1 : aeval y qL = 0 := by rw [hqL, aeval_map_algebraMap]; exact hqy
    have := scaleRoots_aeval_eq_zero (r := ιF c) h1
    simpa using this
  have hQLsep : QL.Separable := separable_scaleRoots hqLsep hcL0
  have hQLmonic : QL.Monic := (monic_scaleRoots_iff _).mpr hqLmonic
  have hQLdeg : QL.natDegree = d := by rw [hQL, natDegree_scaleRoots, hqLdeg]

  have hQLlifts : QL ∈ Polynomial.lifts (ιF : F[X] →+* L) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [hQL, coeff_scaleRoots, hqLdeg]
    rcases lt_trichotomy i d with hi | rfl | hi
    ·
      have hdi : d - i = (d - 1 - i) + 1 := by omega
      have hi' : i ∈ Finset.range d := Finset.mem_range.mpr hi
      have key : (algebraMap Ft L (q.coeff i)) * ιF c =
          ιF (r i) * ∏ j ∈ (Finset.range d).erase i, ιF (s j) := by
        rw [hcL, ← Finset.mul_prod_erase _ _ hi', ← mul_assoc]
        exact congrArg (· * _) (hrs i)
      refine ⟨r i * (∏ j ∈ (Finset.range d).erase i, s j) * c ^ (d - 1 - i), ?_⟩
      change ιF _ = _
      rw [hqL, coeff_map, map_mul, map_mul, map_pow, map_prod, hdi, pow_succ', ← mul_assoc, key]
    · exact ⟨1, by
        change ιF 1 = _
        rw [map_one, Nat.sub_self, pow_zero, mul_one]
        change (1 : L) = ((q.map (algebraMap Ft L)).coeff q.natDegree)
        rw [coeff_map, hqmonic.coeff_natDegree, map_one]⟩
    · refine ⟨0, ?_⟩
      change ιF 0 = _
      rw [map_zero, coeff_eq_zero_of_natDegree_lt (hqLdeg ▸ hi), zero_mul]
  obtain ⟨Q, hQmap, -, hQmonic⟩ := lifts_and_degree_eq_and_monic hQLlifts hQLmonic
  have hQdeg : Q.natDegree = d := by
    rw [← hQLdeg, ← hQmap, hQmonic.natDegree_map]

  let KM := FractionRing M[X]
  let lamM : KM →ₐ[M] L := IsFractionRing.liftAlgHom (K := KM) hιM_inj
  have hlamM_alg : ∀ p : M[X], lamM (algebraMap M[X] KM p) = ιM p := fun p => by
    simp [lamM]
  have hlamM_range : lamM.fieldRange = M⟮t⟯ :=
    IsFractionRing.liftAlgHom_fieldRange_eq_of_range_eq hιM_inj
      (Algebra.adjoin_singleton_eq_range_aeval M t).symm
  obtain ⟨Y, hY⟩ : ∃ Y : KM, lamM Y = y := by
    have : y ∈ lamM.fieldRange := hlamM_range ▸ hy
    exact AlgHom.mem_fieldRange.mp this
  set QM : M[X][X] := Q.map (mapRingHom φ) with hQM
  have hQMmonic : QM.Monic := hQmonic.map _
  have hcompHom : (ιM : M[X] →+* L).comp (mapRingHom φ) = (ιF : F[X] →+* L) := by
    ext p
    · simp [ιM, ιF, hφ]
    · simp [ιM, ιF]
  have hevalQM : eval₂ (ιM : M[X] →+* L) y₁ QM = 0 := by
    rw [hQM, eval₂_map, hcompHom]
    have : eval₂ (ιF : F[X] →+* L) y₁ Q = aeval y₁ (Q.map (ιF : F[X] →+* L)) := by
      rw [aeval_def, eval₂_map]; rfl
    rw [this, hQmap, hQLy₁]
  set Y₁ : KM := algebraMap M[X] KM (c.map φ) * Y with hY₁
  have hlamY₁ : lamM Y₁ = y₁ := by
    rw [hY₁, map_mul, hlamM_alg, hY, hcomp]
  have hY₁root : aeval Y₁ QM = 0 := by
    apply (lamM : KM →+* L).injective
    rw [map_zero, aeval_def, hom_eval₂]
    have : (lamM : KM →+* L).comp (algebraMap M[X] KM) = (ιM : M[X] →+* L) := by
      ext p
      · simp [hlamM_alg]
      · simp [hlamM_alg, ιM]
    rw [this]
    change eval₂ _ (lamM Y₁) QM = 0
    rw [hlamY₁, hevalQM]
  obtain ⟨w, hw⟩ : ∃ w : M[X], algebraMap M[X] KM w = Y₁ :=
    isInteger_of_is_root_of_monic hQMmonic hY₁root
  have hy₁w : y₁ = ιM w := by rw [← hlamY₁, ← hw, hlamM_alg]

  have hQMw : QM.eval w = 0 := by
    apply hιM_inj
    rw [map_zero]
    change (ιM : M[X] →+* L) (QM.eval w) = 0
    rw [← eval₂_at_apply]
    change eval₂ (ιM : M[X] →+* L) (ιM w) QM = 0
    rw [← hy₁w, hevalQM]

  have hspec : ∀ a : F, eval₂ φ (w.eval (φ a)) (Q.map (evalRingHom a)) = 0 := by
    intro a
    have h1 : eval₂ (evalRingHom (φ a)) (w.eval (φ a)) QM = 0 := by
      rw [show w.eval (φ a) = evalRingHom (φ a) w from rfl, eval₂_at_apply, hQMw, map_zero]
    rw [hQM, eval₂_map] at h1
    have hcomm : (evalRingHom (φ a)).comp (mapRingHom φ) = φ.comp (evalRingHom a) := by
      ext p
      · simp
      · simp
    rw [hcomm, ← eval₂_map] at h1
    exact h1

  set Res : F[X] := Q.resultant (derivative Q) with hRes
  have hRes0 : Res ≠ 0 := by
    intro h0
    have h1 : (ιF : F[X] →+* L) Res = 0 := by rw [h0, map_zero]
    rw [hRes, ← resultant_map_map, ← derivative_map, hQmap] at h1

    have hle : (derivative QL).natDegree ≤ (derivative Q).natDegree := by
      rw [← hQmap, derivative_map]; exact natDegree_map_le
    obtain ⟨kk, hkk⟩ := Nat.exists_eq_add_of_le hle
    rw [hkk, resultant_add_right_deg _ _ _ _ _ le_rfl, hQdeg, ← hQLdeg,
      hQLmonic.coeff_natDegree, one_pow, one_mul] at h1
    exact resultant_ne_zero _ _ hQLsep h1
  have hgood : ∀ a : F, Res.eval a ≠ 0 → (Q.map (evalRingHom a)).Separable := by
    intro a ha
    set Qa := Q.map (evalRingHom a) with hQa
    have hQamonic : Qa.Monic := hQmonic.map _
    have hQadeg : Qa.natDegree = d := by rw [hQa, hQmonic.natDegree_map, hQdeg]
    have h1 : (evalRingHom a) Res ≠ 0 := ha
    rw [hRes, ← resultant_map_map, ← derivative_map] at h1
    have hle : (derivative Qa).natDegree ≤ (derivative Q).natDegree := by
      rw [hQa, derivative_map]; exact natDegree_map_le
    obtain ⟨kk, hkk⟩ := Nat.exists_eq_add_of_le hle
    rw [← hQa, hkk, resultant_add_right_deg _ _ _ _ _ le_rfl, hQdeg, ← hQadeg,
      hQamonic.coeff_natDegree, one_pow, one_mul] at h1
    exact (isUnit_resultant_iff_isCoprime hQamonic).mp (Ne.isUnit h1)

  have hval : ∀ a : F, Res.eval a ≠ 0 → ∃ b : F, φ b = w.eval (φ a) := by
    intro a ha
    apply hsc
    set z : L := algebraMap M L (w.eval (φ a))
    have hz : aeval z (Q.map (evalRingHom a)) = 0 := by
      rw [aeval_def, ← hcompRing]
      change eval₂ ((algebraMap M L).comp φ) (algebraMap M L (w.eval (φ a))) _ = 0
      rw [← hom_eval₂, hspec a, map_zero]
    exact (hgood a ha).of_dvd (minpoly.dvd F z hz)

  obtain ⟨S, hSsub, hScard⟩ : ∃ S : Finset F, (↑S : Set F) ⊆ {a | Res.eval a ≠ 0} ∧
      S.card = w.natDegree + 1 := by
    have hfin : {a : F | Res.eval a = 0}.Finite := by
      have : {a : F | Res.eval a = 0} ⊆ ↑Res.roots.toFinset := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha
        simp [mem_roots hRes0, ha]
      exact (Finset.finite_toSet _).subset this
    have hinf : {a : F | Res.eval a ≠ 0}.Infinite := by
      have := hfin.infinite_compl
      convert this using 1
      ext a; simp
    exact hinf.exists_subset_card_eq _
  have hSgood : ∀ a ∈ S, ∃ b : F, φ b = w.eval (φ a) := fun a ha => hval a (hSsub ha)
  choose! b hb using hSgood
  set w₀ : F[X] := Lagrange.interpolate S id b with hw₀
  have hw₀deg : w₀.degree < S.card := Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
  have hw₀eval : ∀ a ∈ S, w₀.eval a = b a := fun a ha =>
    Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) ha
  have hww₀ : w = w₀.map φ := by
    apply eq_of_degrees_lt_of_eval_finset_eq (S.image φ)
    · rw [Finset.card_image_of_injective _ φ.injective, hScard]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    · rw [Finset.card_image_of_injective _ φ.injective, degree_map]
      exact hw₀deg
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      rw [eval_map, eval₂_at_apply, hw₀eval a ha, hb a ha]

  have hy₁mem : y₁ ∈ Ft := by
    rw [hy₁w, hww₀, hcomp]; exact hιF_mem w₀
  have : y = (ιF c)⁻¹ * y₁ := by
    rw [hy₁, ← mul_assoc, inv_mul_cancel₀ hcL0, one_mul]
  rw [this]
  exact mul_mem (inv_mem (hιF_mem c)) hy₁mem

end SC1

open IntermediateField

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

def SepClosedIn (F M : IntermediateField k L) : Prop :=
  ∀ y : L, y ∈ M → IsSeparable F y → y ∈ F

theorem SepClosedIn.mono_right {F M M' : IntermediateField k L} (h : SepClosedIn F M)
    (hM : M' ≤ M) : SepClosedIn F M' := fun y hy hs => h y (hM hy) hs

theorem adjoin_coe_adjoin_union (S T : Set L) :
    adjoin k ((adjoin k S : Set L) ∪ T) = adjoin k (S ∪ T) := by
  rw [← restrictScalars_adjoin, adjoin_adjoin_left]

theorem SepClosedIn.adjoin_transcendental [Infinite k] {F M : IntermediateField k L}
    (hFM : F ≤ M) (h : SepClosedIn F M) {t : L} (ht : Transcendental M t) :
    SepClosedIn ((adjoin F {t}).restrictScalars k) ((adjoin M {t}).restrictScalars k) := by
  intro y hy hsep
  haveI : Infinite F := Infinite.of_injective (algebraMap k F) (algebraMap k F).injective
  let φ : F →+* M := (IntermediateField.inclusion hFM).toRingHom
  have hφ : ∀ a, algebraMap M L (φ a) = algebraMap F L a := fun a => rfl
  have hsc : ∀ m : M, IsSeparable F (algebraMap M L m) → ∃ a, φ a = m := by
    intro m hm
    have hmF : (m : L) ∈ F := h m m.2 hm
    exact ⟨⟨m, hmF⟩, Subtype.ext rfl⟩
  have hy' : y ∈ adjoin M {t} := hy
  have hsep' : IsSeparable (adjoin F {t}) y := hsep
  exact mem_adjoin_simple_of_isSeparable_of_transcendental φ hφ hsc ht hy' hsep'

theorem SepClosedIn.adjoin_transcendental' [Infinite k] {S T : Set L}
    (hST : S ⊆ T) (h : SepClosedIn (adjoin k S) (adjoin k T)) {t : L}
    (ht : Transcendental (adjoin k T) t) :
    SepClosedIn (adjoin k (S ∪ {t})) (adjoin k (T ∪ {t})) := by
  have := h.adjoin_transcendental (adjoin.mono k _ _ hST) ht
  rwa [adjoin_adjoin_left, adjoin_adjoin_left] at this

theorem isSeparable_of_isSeparable_bot {y : L} (h : IsSeparable (⊥ : IntermediateField k L) y) :
    IsSeparable k y := by
  have := isSeparable_transport (L := L) (L' := L) (botEquiv k L).toRingEquiv (RingHom.id L)
    (fun r => ?_) h
  · simpa using this
  · obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp r.2
    have hr : r = algebraMap k (⊥ : IntermediateField k L) a := Subtype.ext ha.symm
    rw [hr]
    change algebraMap k L (botEquiv k L (algebraMap k _ a)) = (algebraMap k (⊥ : IntermediateField k L) a : L)
    rw [botEquiv_def]
    rfl

section Permanence

variable [Infinite k] (K : Type*) [Field K] [Algebra k K] [Algebra K L] [IsScalarTower k K L]

theorem sepClosedIn_adjoin_image
    (hsc : ∀ θ : K, IsSeparable k θ → θ ∈ (⊥ : IntermediateField k K))
    {ι : Type*} (x : ι → L) (hx : AlgebraicIndependent K x) (s : Finset ι) :
    SepClosedIn (adjoin k (x '' ↑s)) (adjoin k (Set.range (algebraMap K L) ∪ x '' ↑s)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro y hy hsep
    have hE : adjoin k (x '' ((∅ : Finset ι) : Set ι)) = (⊥ : IntermediateField k L) := by simp

    have hle : adjoin k (Set.range (algebraMap K L) ∪ x '' ((∅ : Finset ι) : Set ι)) ≤
        (IsScalarTower.toAlgHom k K L).fieldRange := by
      apply adjoin_le_iff.mpr
      rintro _ (⟨θ, rfl⟩ | ⟨_, h, _⟩)
      · exact ⟨θ, rfl⟩
      · simp at h
    obtain ⟨θ, rfl⟩ := AlgHom.mem_fieldRange.mp (hle hy)
    rw [hE] at hsep ⊢
    have h1 : IsSeparable k (algebraMap K L θ) := isSeparable_of_isSeparable_bot hsep
    have h2 : IsSeparable k θ := IsSeparable.tower_bot h1
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp (hsc θ h2)
    change algebraMap K L θ ∈ (⊥ : IntermediateField k L)
    rw [← ha, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | insert i s hi IH =>
    have ht : Transcendental (adjoin k (Set.range (algebraMap K L) ∪ x '' ↑s)) (x i) := by
      have h1 : Transcendental (Algebra.adjoin K (x '' ↑s)) (x i) :=
        hx.transcendental_adjoin (s := ↑s) (by exact_mod_cast hi)
      have h2 : Transcendental (IntermediateField.adjoin K (x '' ↑s)) (x i) :=
        IntermediateField.transcendental_adjoin_iff.mpr h1
      have h3 : Transcendental ((IntermediateField.adjoin K (x '' ↑s)).restrictScalars k) (x i) := h2
      rwa [restrictScalars_adjoin_eq] at h3
    have := IH.adjoin_transcendental' (Set.subset_union_right) ht
    rw [Finset.coe_insert, Set.image_insert_eq, ← Set.union_singleton, ← Set.union_assoc]
    exact this

theorem sepClosedIn_adjoin_range
    (hsc : ∀ θ : K, IsSeparable k θ → θ ∈ (⊥ : IntermediateField k K))
    {ι : Type*} [Fintype ι] (x : ι → L) (hx : AlgebraicIndependent K x) :
    SepClosedIn (adjoin k (Set.range x)) (adjoin k (Set.range (algebraMap K L) ∪ Set.range x)) := by
  have := sepClosedIn_adjoin_image K hsc x hx Finset.univ
  simpa [Set.image_univ] using this

end Permanence

section FinSep

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

open scoped IntermediateField.algebraAdjoinAdjoin in

theorem linearIndependent_powerBasis_over_adjoin {ι : Type*} {x : ι → E}
    (hx : AlgebraicIndependent F x) {α : E} (hα : IsIntegral F α) :
    LinearIndependent (adjoin F (Set.range x))
      (fun i => ((adjoin.powerBasis hα).basis i : E)) := by
  classical
  set A : IntermediateField F E := F⟮α⟯
  set pb := adjoin.powerBasis hα
  haveI : FiniteDimensional F A := adjoin.finiteDimensional hα
  haveI : Algebra.IsAlgebraic F A := Algebra.IsAlgebraic.of_finite F A
  have hxA : AlgebraicIndependent A x := hx.extendScalars A

  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin F (Set.range x))
    (adjoin F (Set.range x))]
  rw [linearIndependent_iff']
  intro u g hsum i hi

  let P : _ → MvPolynomial ι F := fun j => hx.aevalEquiv.symm (g j)
  have hgP : ∀ j, (g j : E) = MvPolynomial.aeval x (P j) := by
    intro j
    have : g j = hx.aevalEquiv (P j) := by simp [P]
    conv_lhs => rw [this]
    rfl

  set Q : MvPolynomial ι A :=
    ∑ j ∈ u, MvPolynomial.C (pb.basis j) * MvPolynomial.map (algebraMap F A) (P j) with hQ
  have hQ0 : MvPolynomial.aeval x Q = 0 := by
    rw [hQ, map_sum]
    have : ∀ j ∈ u, MvPolynomial.aeval x (MvPolynomial.C (pb.basis j) *
        MvPolynomial.map (algebraMap F A) (P j)) = (g j : E) * (pb.basis j : E) := by
      intro j _
      rw [map_mul, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_C, hgP, mul_comm]
      rfl
    rw [Finset.sum_congr rfl this]
    simpa [Algebra.smul_def] using hsum
  have hQzero : Q = 0 := hxA.eq_zero_of_aeval_eq_zero Q hQ0

  have hcoeff : ∀ m : ι →₀ ℕ, ∑ j ∈ u, (P j).coeff m • pb.basis j = 0 := by
    intro m
    have := congrArg (MvPolynomial.coeff m) hQzero
    rw [hQ, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_zero] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro j _
    rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_map, Algebra.smul_def, mul_comm]
  have hPzero : ∀ j ∈ u, P j = 0 := by
    intro j hj
    ext m
    have := linearIndependent_iff'.mp pb.basis.linearIndependent u (fun j => (P j).coeff m)
      (hcoeff m) j hj
    simpa using this
  have : g i = hx.aevalEquiv (P i) := by simp [P]
  rw [this, hPzero i hi, map_zero]

theorem exists_bound_finrank_adjoin_of_fg (hfg : (⊤ : IntermediateField F E).FG) :
    ∃ N : ℕ, ∀ α : E, IsIntegral F α → Module.finrank F F⟮α⟯ ≤ N := by
  classical
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis F E
  set FT : IntermediateField F E := adjoin F (Set.range (Subtype.val : T → E)) with hFT
  haveI halg : Algebra.IsAlgebraic FT E := hT.isAlgebraic_field

  obtain ⟨G, hG⟩ := hfg
  haveI hfin : FiniteDimensional FT E := by
    have h1 : adjoin FT (G : Set E) = ⊤ := by
      apply restrictScalars_injective F
      rw [restrictScalars_top, eq_top_iff, ← hG, restrictScalars_adjoin]
      exact adjoin.mono F _ _ Set.subset_union_right
    haveI : FiniteDimensional FT (adjoin FT (G : Set E)) :=
      finiteDimensional_adjoin fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := FT) z).isIntegral
    rw [h1] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  refine ⟨Module.finrank FT E, fun α hα => ?_⟩
  have hli := linearIndependent_powerBasis_over_adjoin hT.1 hα
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  rw [(adjoin.powerBasis hα).finrank]
  exact this

theorem exists_isSeparable_forall_mem_adjoin_of_fg (hfg : (⊤ : IntermediateField F E).FG) :
    ∃ γ : E, IsSeparable F γ ∧ ∀ θ : E, IsSeparable F θ → θ ∈ F⟮γ⟯ := by
  classical
  obtain ⟨N, hN⟩ := exists_bound_finrank_adjoin_of_fg hfg
  let P : ℕ → Prop := fun n => ∃ γ : E, IsSeparable F γ ∧ n ≤ Module.finrank F F⟮γ⟯
  set m := Nat.findGreatest P N with hm
  have hP0 : P 0 := ⟨0, by
    have : (0 : E) = algebraMap F E 0 := (map_zero _).symm
    rw [this]; exact isSeparable_algebraMap (0 : F), Nat.zero_le _⟩
  have hPm : P m := Nat.findGreatest_spec (Nat.zero_le N) hP0
  obtain ⟨γ, hγsep, hγdeg⟩ := hPm
  refine ⟨γ, hγsep, fun θ hθ => ?_⟩

  haveI : Algebra.IsSeparable F F⟮γ, θ⟯ := isSeparable_adjoin_pair_of_isSeparable F E hγsep hθ
  haveI : FiniteDimensional F F⟮γ, θ⟯ := by
    apply finiteDimensional_adjoin
    rintro z (rfl | rfl)
    exacts [hγsep.isIntegral, hθ.isIntegral]
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element F F⟮γ, θ⟯
  have hβE : F⟮(β : E)⟯ = F⟮γ, θ⟯ := by
    rw [← lift_adjoin_simple, hβ, lift_top]
  have hβsep : IsSeparable F (β : E) := by
    have := Algebra.IsSeparable.isSeparable F β
    exact (isSeparable_map_iff (F⟮γ, θ⟯).val Subtype.val_injective).mpr this

  have hβdeg : Module.finrank F F⟮(β : E)⟯ ≤ m := by
    have hle : Module.finrank F F⟮(β : E)⟯ ≤ N := hN _ hβsep.isIntegral
    exact Nat.le_findGreatest hle ⟨β, hβsep, le_rfl⟩
  have hγle : F⟮γ⟯ ≤ F⟮(β : E)⟯ := by
    rw [hβE]; apply adjoin.mono; simp
  haveI : FiniteDimensional F F⟮(β : E)⟯ := adjoin.finiteDimensional hβsep.isIntegral
  have heq : F⟮γ⟯ = F⟮(β : E)⟯ :=
    eq_of_le_of_finrank_le hγle (hβdeg.trans hγdeg)
  rw [heq, hβE]
  exact subset_adjoin F _ (by simp)

theorem exists_ne_adjoin_simple_eq {α : Type*} [Infinite α]
    (hfg : (⊤ : IntermediateField F E).FG) (θ : α → E) (hθ : ∀ a, IsSeparable F (θ a)) :
    ∃ a₁ a₂, a₁ ≠ a₂ ∧ F⟮θ a₁⟯ = F⟮θ a₂⟯ := by
  classical
  obtain ⟨γ, hγsep, hγall⟩ := exists_isSeparable_forall_mem_adjoin_of_fg hfg
  set S₀ : IntermediateField F E := F⟮γ⟯ with hS₀
  have hθmem : ∀ a, θ a ∈ S₀ := fun a => hγall _ (hθ a)
  haveI : FiniteDimensional F S₀ := adjoin.finiteDimensional hγsep.isIntegral
  haveI : Algebra.IsAlgebraic F S₀ := Algebra.IsAlgebraic.of_finite _ _
  haveI : Finite (IntermediateField F S₀) := by
    apply Field.finite_intermediateField_of_exists_primitive_element
    refine ⟨⟨γ, mem_adjoin_simple_self F γ⟩, ?_⟩
    apply lift_injective
    rw [lift_adjoin_simple, lift_top]
  let Φ : α → IntermediateField F S₀ := fun a => F⟮(⟨θ a, hθmem a⟩ : S₀)⟯
  obtain ⟨a₁, a₂, hne, hΦ⟩ := Finite.exists_ne_map_eq_of_infinite Φ
  refine ⟨a₁, a₂, hne, ?_⟩
  have := congrArg lift hΦ
  simpa only [Φ, lift_adjoin_simple] using this

end FinSep

section Bookkeeping

variable {K : Type*} [Field K] [Algebra k K] [Algebra K L] [IsScalarTower k K L]

theorem map_adjoin_range_union_singleton {ι : Type*} (σ : L ≃ₐ[k] L) (x : ι → L) (b : ι → k)
    (hσx : ∀ i, σ (x i) = x i + algebraMap k L (b i)) (ξ ξ' : L) (hσξ : σ ξ = ξ') :
    (adjoin k (Set.range x ∪ {ξ})).map (σ : L →ₐ[k] L) = adjoin k (Set.range x ∪ {ξ'}) := by
  rw [adjoin_map]
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨z, hz | hz, rfl⟩
    · obtain ⟨i, rfl⟩ := hz
      change σ (x i) ∈ adjoin k (Set.range x ∪ {ξ'})
      rw [hσx]
      exact add_mem (subset_adjoin k _ (Or.inl ⟨i, rfl⟩)) (IntermediateField.algebraMap_mem _ _)
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      change σ z ∈ adjoin k (Set.range x ∪ {ξ'})
      rw [hσξ]
      exact subset_adjoin k _ (Or.inr rfl)
  · apply adjoin_le_iff.mpr
    rintro z (⟨i, rfl⟩ | hz)
    · have : x i = σ (x i) - algebraMap k L (b i) := by rw [hσx]; ring
      rw [this]
      exact sub_mem (subset_adjoin k _ ⟨x i, Or.inl ⟨i, rfl⟩, rfl⟩)
        (IntermediateField.algebraMap_mem _ _)
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      rw [← hσξ]
      exact subset_adjoin k _ ⟨ξ, Or.inr rfl, rfl⟩

theorem fg_top_of_adjoin_eq_top (hfg : (⊤ : IntermediateField k K).FG) {S : Set L}
    (htop : adjoin k (Set.range (algebraMap K L) ∪ S) = ⊤) (E : IntermediateField k L)
    (hS : S ⊆ E) : (⊤ : IntermediateField E L).FG := by
  classical
  obtain ⟨G, hG⟩ := hfg
  refine ⟨G.image (algebraMap K L), ?_⟩
  apply restrictScalars_injective k
  rw [restrictScalars_top, restrictScalars_adjoin, eq_top_iff, ← htop]
  apply adjoin_le_iff.mpr
  rintro z (⟨y, rfl⟩ | hz)
  · have hy : y ∈ adjoin k (G : Set K) := by rw [hG]; exact mem_top
    have : algebraMap K L y ∈ (adjoin k (G : Set K)).map (IsScalarTower.toAlgHom k K L) :=
      ⟨y, hy, rfl⟩
    rw [adjoin_map] at this
    refine adjoin.mono k _ _ ?_ this
    intro w hw
    refine Or.inr ?_
    rw [Finset.coe_image]
    exact hw
  · exact subset_adjoin k _ (Or.inl (hS hz))

theorem mem_of_two_shifts (N : IntermediateField k L) {ξ δ : L} {a₁ a₂ : k} (hne : a₁ ≠ a₂)
    (h₁ : ξ + algebraMap k L a₁ * δ ∈ N) (h₂ : ξ + algebraMap k L a₂ * δ ∈ N) :
    ξ ∈ N ∧ δ ∈ N := by
  have hα : algebraMap k L a₂ - algebraMap k L a₁ ≠ 0 := by
    rw [← map_sub]; exact (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hδeq : δ = (algebraMap k L a₂ - algebraMap k L a₁)⁻¹ *
      ((ξ + algebraMap k L a₂ * δ) - (ξ + algebraMap k L a₁ * δ)) := by
    rw [eq_inv_mul_iff_mul_eq₀ hα]; ring
  have hδN : δ ∈ N := by
    rw [hδeq]
    exact mul_mem (inv_mem (sub_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.algebraMap_mem _ _))) (sub_mem h₂ h₁)
  refine ⟨?_, hδN⟩
  have hξeq : ξ = (ξ + algebraMap k L a₁ * δ) - algebraMap k L a₁ * δ := by ring
  rw [hξeq]
  exact sub_mem h₁ (mul_mem (IntermediateField.algebraMap_mem _ _) hδN)

end Bookkeeping

section Omega

variable (k K : Type*) [Field k] [Field K] [Algebra k K] (n : ℕ)

noncomputable def tau (b : Fin (n + 1) → K) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (b i))
    (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (b i))
    (by ext i : 1; simp)
    (by ext i : 1; simp)

@[scoped simp] theorem tau_X (b : Fin (n + 1) → K) (i : Fin (n + 1)) :
    tau K n b (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (b i) := by
  simp [tau]

noncomputable def sigma (b : Fin (n + 1) → K) :
    FractionRing (MvPolynomial (Fin (n + 1)) K) ≃ₐ[k] FractionRing (MvPolynomial (Fin (n + 1)) K) :=
  (IsFractionRing.algEquivOfAlgEquiv (K := FractionRing (MvPolynomial (Fin (n + 1)) K))
    (L := FractionRing (MvPolynomial (Fin (n + 1)) K)) (tau K n b)).restrictScalars k

theorem sigma_algebraMap (b : Fin (n + 1) → K) (p : MvPolynomial (Fin (n + 1)) K) :
    sigma k K n b (algebraMap _ _ p) = algebraMap _ _ (tau K n b p) := by
  simp [sigma]

theorem sigma_X (b : Fin (n + 1) → K) (i : Fin (n + 1)) :
    sigma k K n b (algebraMap _ _ (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)) =
      algebraMap _ _ (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K) + algebraMap K _ (b i) := by
  rw [sigma_algebraMap, tau_X, map_add]
  congr 1

theorem sigma_algebraMap_K (b : Fin (n + 1) → K) (g : K) :
    sigma k K n b (algebraMap K _ g) = algebraMap K _ g := by
  change (IsFractionRing.algEquivOfAlgEquiv _ : _ ≃ₐ[K] _) _ = _
  exact AlgEquiv.commutes _ g

theorem adjoin_range_union_range_X_eq_top :
    adjoin k (Set.range (algebraMap K (FractionRing (MvPolynomial (Fin (n + 1)) K))) ∪
      Set.range (fun i => algebraMap (MvPolynomial (Fin (n + 1)) K)
        (FractionRing (MvPolynomial (Fin (n + 1)) K)) (MvPolynomial.X i))) = ⊤ := by
  set Ω := FractionRing (MvPolynomial (Fin (n + 1)) K)
  set N := adjoin k (Set.range (algebraMap K Ω) ∪
      Set.range (fun i => algebraMap (MvPolynomial (Fin (n + 1)) K) Ω (MvPolynomial.X i)))
  have hpoly : ∀ p : MvPolynomial (Fin (n + 1)) K, algebraMap _ Ω p ∈ N := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact subset_adjoin k _ (Or.inl ⟨a, rfl⟩)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact mul_mem hp (subset_adjoin k _ (Or.inr ⟨i, rfl⟩))
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (n + 1)) K) z
  exact div_mem (hpoly p) (hpoly q)

end Omega

section ChangeVar

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ}

theorem transcendental_shift (x : Fin (n + 1) → Ω) (ξ δ : Ω)
    (hind : AlgebraicIndependent k (Fin.snoc (Fin.snoc x ξ) δ)) {a₁ a₂ : k} (hne : a₁ ≠ a₂) :
    Transcendental (adjoin k (Set.range x ∪ {ξ + algebraMap k Ω a₁ * δ}))
      (ξ + algebraMap k Ω a₂ * δ) := by
  classical
  set v : Fin (n + 3) → Ω := Fin.snoc (Fin.snoc x ξ) δ with hv
  set iξ : Fin (n + 3) := (Fin.last (n + 1)).castSucc with hiξ
  set iδ : Fin (n + 3) := Fin.last (n + 2) with hiδ
  have hvξ : v iξ = ξ := by simp [hv, hiξ]
  have hvδ : v iδ = δ := by simp [hv, hiδ]
  have hvx : ∀ i : Fin (n + 1), v i.castSucc.castSucc = x i := by intro i; simp [hv]
  set e : k := (a₂ - a₁)⁻¹ with he
  have hsub : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hee : (a₂ - a₁) * e = 1 := mul_inv_cancel₀ hsub

  let X : Fin (n + 3) → MvPolynomial (Fin (n + 3)) k := MvPolynomial.X
  let C : k →+* MvPolynomial (Fin (n + 3)) k := MvPolynomial.C
  set f : Fin (n + 3) → MvPolynomial (Fin (n + 3)) k :=
    Fin.snoc (Fin.snoc (fun i : Fin (n + 1) => X i.castSucc.castSucc)
      (X iξ + C a₁ * X iδ)) (X iξ + C a₂ * X iδ) with hf
  set g : Fin (n + 3) → MvPolynomial (Fin (n + 3)) k :=
    Fin.snoc (Fin.snoc (fun i : Fin (n + 1) => X i.castSucc.castSucc)
      (C (a₂ * e) * X iξ - C (a₁ * e) * X iδ)) (C e * (X iδ - X iξ)) with hg
  have hfx : ∀ i : Fin (n + 1), f i.castSucc.castSucc = X i.castSucc.castSucc := by
    intro i; simp [hf]
  have hfξ : f iξ = X iξ + C a₁ * X iδ := by simp [hf, hiξ]
  have hfδ : f iδ = X iξ + C a₂ * X iδ := by simp [hf, hiδ]
  have hgx : ∀ i : Fin (n + 1), g i.castSucc.castSucc = X i.castSucc.castSucc := by
    intro i; simp [hg]
  have hgξ : g iξ = C (a₂ * e) * X iξ - C (a₁ * e) * X iδ := by simp [hg, hiξ]
  have hgδ : g iδ = C e * (X iδ - X iξ) := by simp [hg, hiδ]
  have heC : C a₂ * C e - C a₁ * C e = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, ← sub_mul, hee, map_one]
  have hcomp : (MvPolynomial.aeval g).comp (MvPolynomial.aeval f) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
    induction i using Fin.lastCases with
    | last =>
      change MvPolynomial.aeval g (f iδ) = X iδ
      rw [hfδ, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hgξ, hgδ, map_mul, map_mul]
      linear_combination (X iδ) * heC
    | cast j =>
      induction j using Fin.lastCases with
      | last =>
        change MvPolynomial.aeval g (f iξ) = X iξ
        rw [hfξ, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hgξ, hgδ, map_mul, map_mul]
        linear_combination (X iξ) * heC
      | cast j =>
        rw [hfx, MvPolynomial.aeval_X, hgx]
  have hfind : AlgebraicIndependent k f := by
    change Function.Injective (MvPolynomial.aeval f)
    intro p q hpq
    have := congrArg (MvPolynomial.aeval g) hpq
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hcomp, AlgHom.id_apply,
      AlgHom.id_apply] at this
  have hnew := hind.aeval_of_algebraicIndependent hfind

  set v' : Fin (n + 3) → Ω := fun i => MvPolynomial.aeval v (f i) with hv'
  have hv'x : ∀ i : Fin (n + 1), v' i.castSucc.castSucc = x i := by
    intro i; rw [hv']; dsimp only; rw [hfx, MvPolynomial.aeval_X, hvx]
  have hv'ξ : v' iξ = ξ + algebraMap k Ω a₁ * δ := by
    rw [hv']; dsimp only
    rw [hfξ, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, hvξ, hvδ]
  have hv'δ : v' iδ = ξ + algebraMap k Ω a₂ * δ := by
    rw [hv']; dsimp only
    rw [hfδ, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, hvξ, hvδ]
  have hnew' : AlgebraicIndependent k v' := hnew
  have htr : Transcendental (Algebra.adjoin k (v' '' {iδ}ᶜ)) (v' iδ) :=
    hnew'.transcendental_adjoin (s := {iδ}ᶜ) (i := iδ) (by simp)
  rw [hv'δ] at htr
  have htr' : Transcendental (IntermediateField.adjoin k (v' '' {iδ}ᶜ))
      (ξ + algebraMap k Ω a₂ * δ) :=
    IntermediateField.transcendental_adjoin_iff.mpr htr
  apply transcendental_of_le' _ htr'
  apply adjoin.mono
  rintro z (⟨i, rfl⟩ | rfl)
  · refine ⟨i.castSucc.castSucc, ?_, hv'x i⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, hiδ]
    exact ne_of_lt (Fin.castSucc_lt_last _)
  · refine ⟨iξ, ?_, hv'ξ⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, hiδ, hiξ]
    exact ne_of_lt (Fin.castSucc_lt_last _)

end ChangeVar

section Final

universe u v

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

local notation3 "Ωf[" K' ", " m "]" => FractionRing (MvPolynomial (Fin (m + 1)) K')

theorem transcendental_restrictScalars_adjoin {L : Type*} [Field L] [Algebra k L]
    {E : IntermediateField k L} {θ t : L} (hθ : IsIntegral E θ)
    (ht : Transcendental E t) : Transcendental ((adjoin E {θ}).restrictScalars k) t := by
  change Transcendental (adjoin E {θ}) t
  intro halg
  haveI : FiniteDimensional E (adjoin E {θ}) := adjoin.finiteDimensional hθ
  haveI : Algebra.IsIntegral E (adjoin E {θ}) := Algebra.IsIntegral.of_finite _ _
  have hint : IsIntegral E t := isIntegral_trans (R := E) _ halg.isIntegral
  exact ht hint.isAlgebraic

variable [Infinite k]

theorem fieldBertini
    (hfg : (⊤ : IntermediateField k K).FG)
    (hsc : ∀ θ : K, IsSeparable k θ → θ ∈ (⊥ : IntermediateField k K))
    {n : ℕ} (g : Fin (n + 1) → K) (c : Fin (n + 1) → k)
    (x : Fin (n + 1) → FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hx : ∀ i, x i = algebraMap (MvPolynomial (Fin (n + 1)) K) _ (MvPolynomial.X i))
    (hind : AlgebraicIndependent k
      (Fin.snoc (Fin.snoc x (∑ i, algebraMap K _ (g i) * x i)) (algebraMap K _ (∑ i, c i • g i))))
    (θ : FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hθ : IsSeparable
      (IntermediateField.adjoin k (Set.range x ∪ {∑ i, algebraMap K _ (g i) * x i})) θ) :
    θ ∈ IntermediateField.adjoin k (Set.range x ∪ {∑ i, algebraMap K _ (g i) * x i}) := by
  classical

  set φK : K →+* Ωf[K, n] := algebraMap K Ωf[K, n] with hφK
  set ξ : Ωf[K, n] := ∑ i, φK (g i) * x i with hξ
  set δ : Ωf[K, n] := φK (∑ i, c i • g i) with hδ
  have hδ' : δ = ∑ i, algebraMap k Ωf[K, n] (c i) * φK (g i) := by
    rw [hδ, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def, map_mul, hφK, ← IsScalarTower.algebraMap_apply]
  set K₀ : IntermediateField k Ωf[K, n] := adjoin k (Set.range x) with hK₀
  set K₁ : IntermediateField k Ωf[K, n] := adjoin k (Set.range x ∪ {ξ}) with hK₁
  set K₂ : IntermediateField k Ωf[K, n] := adjoin k (Set.range x ∪ {ξ} ∪ {δ}) with hK₂

  have hxK₀ : ∀ i, x i ∈ K₀ := fun i => subset_adjoin k _ ⟨i, rfl⟩
  have hK₀K₂ : K₀ ≤ K₂ := adjoin.mono k _ _ (fun z hz => Or.inl (Or.inl hz))
  have hξK₂ : ξ ∈ K₂ := subset_adjoin k _ (Or.inl (Or.inr rfl))
  have hδK₂ : δ ∈ K₂ := subset_adjoin k _ (Or.inr rfl)

  have hxK : AlgebraicIndependent K x := by
    have h0 := (MvPolynomial.algebraicIndependent_X (Fin (n + 1)) K).map
      (f := IsScalarTower.toAlgHom K (MvPolynomial (Fin (n + 1)) K) Ωf[K, n])
      (IsFractionRing.injective (MvPolynomial (Fin (n + 1)) K) Ωf[K, n]).injOn
    convert h0 using 1
    funext i; exact hx i

  have hxfun : (fun i => algebraMap (MvPolynomial (Fin (n + 1)) K) Ωf[K, n] (MvPolynomial.X i)) = x :=
    (funext hx).symm
  have htop : adjoin k (Set.range φK ∪ Set.range x) = ⊤ := by
    have := adjoin_range_union_range_X_eq_top k K n
    rwa [hxfun] at this

  have hK₀sc : SepClosedIn K₀ ⊤ := by
    have := sepClosedIn_adjoin_range (k := k) (L := Ωf[K, n]) K hsc x hxK
    rwa [htop] at this

  let σ : k → (Ωf[K, n] ≃ₐ[k] Ωf[K, n]) := fun a => sigma k K n (fun i => algebraMap k K (a * c i))
  have hσx : ∀ a i, σ a (x i) = x i + algebraMap k Ωf[K, n] (a * c i) := by
    intro a i
    rw [hx i]
    change sigma k K n _ _ = _
    rw [sigma_X, ← IsScalarTower.algebraMap_apply]
  have hσK : ∀ a (z : K), σ a (φK z) = φK z := fun a z => sigma_algebraMap_K k K n _ z
  set ξ_ : k → Ωf[K, n] := fun a => ξ + algebraMap k Ωf[K, n] a * δ with hξ_
  have hσξ : ∀ a, σ a ξ = ξ_ a := by
    intro a
    rw [hξ_]; dsimp only
    rw [hξ, map_sum, hδ', Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, hσK, hσx, map_mul]
    ring
  set θ_ : k → Ωf[K, n] := fun a => σ a θ with hθ_
  set K₁' : k → IntermediateField k Ωf[K, n] := fun a => adjoin k (Set.range x ∪ {ξ_ a}) with hK₁'
  have hK₁map : ∀ a, K₁.map (σ a : Ωf[K, n] →ₐ[k] Ωf[K, n]) = K₁' a := fun a =>
    map_adjoin_range_union_singleton (σ a) x (fun i => a * c i) (hσx a) ξ (ξ_ a) (hσξ a)
  have hθsep : ∀ a, IsSeparable (K₁' a) (θ_ a) := by
    intro a
    have h1 : IsSeparable (K₁.map (σ a : Ωf[K, n] →ₐ[k] Ωf[K, n])) (σ a θ) :=
      isSeparable_transport (intermediateFieldMap (σ a) K₁).toRingEquiv
        (σ a : Ωf[K, n] →+* Ωf[K, n]) (fun r => rfl) hθ
    rw [hK₁map] at h1
    exact h1
  have hξ_K₂ : ∀ a, ξ_ a ∈ K₂ := fun a =>
    add_mem hξK₂ (mul_mem (IntermediateField.algebraMap_mem _ _) hδK₂)
  have hK₁'le : ∀ a, K₁' a ≤ K₂ := by
    intro a
    apply adjoin_le_iff.mpr
    rintro z (⟨i, rfl⟩ | rfl)
    · exact hK₀K₂ (hxK₀ i)
    · exact hξ_K₂ a
  have hθsepK₂ : ∀ a, IsSeparable K₂ (θ_ a) := fun a => isSeparable_of_le (hK₁'le a) (hθsep a)

  have hfgK₂ : (⊤ : IntermediateField K₂ Ωf[K, n]).FG :=
    fg_top_of_adjoin_eq_top hfg htop K₂ (by rintro _ ⟨i, rfl⟩; exact hK₀K₂ (hxK₀ i))
  obtain ⟨a₁, a₂, hne, hadj⟩ := exists_ne_adjoin_simple_eq hfgK₂ θ_ hθsepK₂

  have htrans : Transcendental (K₁' a₁) (ξ_ a₂) := transcendental_shift x ξ δ hind hne
  set E₁ : IntermediateField k Ωf[K, n] := K₁' a₁ with hE₁
  set M : IntermediateField k Ωf[K, n] := (adjoin E₁ {θ_ a₁}).restrictScalars k with hM
  have hMtrans : Transcendental M (ξ_ a₂) :=
    transcendental_restrictScalars_adjoin (hθsep a₁).isIntegral htrans
  have hE₁M : E₁ ≤ M := fun z hz =>
    IntermediateField.algebraMap_mem (adjoin E₁ {θ_ a₁}) ⟨z, hz⟩
  have hK₀E₁ : K₀ ≤ E₁ := adjoin.mono k _ _ Set.subset_union_left
  have hK₀M : K₀ ≤ M := hK₀E₁.trans hE₁M
  have hscM : SepClosedIn K₀ M := hK₀sc.mono_right le_top
  have hres := hscM.adjoin_transcendental hK₀M hMtrans

  have hleft : (adjoin K₀ {ξ_ a₂}).restrictScalars k = K₁' a₂ := by
    rw [hK₀, adjoin_adjoin_left]
  have hθ₁M : θ_ a₁ ∈ M := mem_adjoin_simple_self E₁ (θ_ a₁)
  have hright : θ_ a₂ ∈ (adjoin M {ξ_ a₂}).restrictScalars k := by
    rw [restrictScalars_adjoin]

    have h1 : θ_ a₂ ∈ (adjoin K₂ {θ_ a₁}).restrictScalars k := by
      rw [mem_restrictScalars, hadj]; exact mem_adjoin_simple_self K₂ _
    rw [restrictScalars_adjoin, hK₂, adjoin_coe_adjoin_union] at h1
    refine (adjoin_le_iff.mpr ?_) h1

    set N : IntermediateField k Ωf[K, n] := adjoin k ((M : Set Ωf[K, n]) ∪ {ξ_ a₂}) with hN
    have hMN : M ≤ N := fun z hz => subset_adjoin k _ (Or.inl hz)
    have hξ₁N : ξ_ a₁ ∈ N := hMN (hE₁M (subset_adjoin k _ (Or.inr rfl)))
    have hξ₂N : ξ_ a₂ ∈ N := subset_adjoin k _ (Or.inr rfl)
    obtain ⟨hξN, hδN⟩ := mem_of_two_shifts N hne hξ₁N hξ₂N
    rintro z (((⟨i, rfl⟩ | rfl) | rfl) | rfl)
    · exact hMN (hK₀M (hxK₀ i))
    · exact hξN
    · exact hδN
    · exact hMN hθ₁M
  have hsep₂ : IsSeparable ((adjoin K₀ {ξ_ a₂}).restrictScalars k) (θ_ a₂) := by
    rw [hleft]; exact hθsep a₂
  have hfinal := hres (θ_ a₂) hright hsep₂
  rw [hleft, ← hK₁map] at hfinal
  obtain ⟨z, hz, hzθ⟩ := (IntermediateField.mem_map K₁).mp hfinal
  have : z = θ := (σ a₂).injective hzθ
  rw [← this]
  exact hz

end Final

end BertiniForFieldExtensions
p2m_reactivate "FermatProofs.S_IntermediateField_mem_adjoin_sum_mul_of_isSeparable_of_algebraicIndependent.BertiniForFieldExtensions"

universe u v

theorem solution
    {k : Type u} {K : Type v} [Field k] [Infinite k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG)
    (hsc : ∀ θ : K, IsSeparable k θ → θ ∈ (⊥ : IntermediateField k K))
    {n : ℕ} (g : Fin (n + 1) → K) (c : Fin (n + 1) → k)
    (x : Fin (n + 1) → FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hx : ∀ i, x i = algebraMap (MvPolynomial (Fin (n + 1)) K) _ (MvPolynomial.X i))
    (hind : AlgebraicIndependent k
      (Fin.snoc (Fin.snoc x (∑ i, algebraMap K _ (g i) * x i)) (algebraMap K _ (∑ i, c i • g i))))
    (θ : FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hθ : IsSeparable
      (IntermediateField.adjoin k (Set.range x ∪ {∑ i, algebraMap K _ (g i) * x i})) θ) :
    θ ∈ IntermediateField.adjoin k (Set.range x ∪ {∑ i, algebraMap K _ (g i) * x i}) :=
  BertiniForFieldExtensions.fieldBertini hfg hsc g c x hx hind θ hθ
end S_IntermediateField_mem_adjoin_sum_mul_of_isSeparable_of_algebraicIndependent
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem IntermediateField.mem_adjoin_sum_mul_of_isSeparable_of_algebraicIndependent
    {k : Type u} {K : Type v} [Field k] [Infinite k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG)
    (hsc : ∀ θ : K, IsSeparable k θ → θ ∈ (⊥ : IntermediateField k K))
    {n : ℕ} (g : Fin (n + 1) → K) (c : Fin (n + 1) → k)
    (x : Fin (n + 1) → FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hx : ∀ i, x i = algebraMap (MvPolynomial (Fin (n + 1)) K) _ (MvPolynomial.X i))
    (hind : AlgebraicIndependent k
      (Fin.snoc (Fin.snoc x (∑ i, algebraMap K _ (g i) * x i)) (algebraMap K _ (∑ i, c i • g i))))
    (θ : FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hθ : IsSeparable
      (IntermediateField.adjoin k (Set.range x ∪ {∑ i, algebraMap K _ (g i) * x i})) θ) :
    θ ∈ IntermediateField.adjoin k (Set.range x ∪ {∑ i, algebraMap K _ (g i) * x i}) := by p2m_exact_reverting @_root_.FermatProofs.S_IntermediateField_mem_adjoin_sum_mul_of_isSeparable_of_algebraicIndependent.solution
end
section
namespace FermatProofs.S_Ideal_exists_mem_and_mem_and_radical_span_singleton_isPrime

set_option autoImplicit false

universe u v

open MvPolynomial

namespace IrreducibleHypersurfaceSection

theorem sub_mem_span_of_algHom {R : Type*} [CommRing R] {σ : Type*}
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (p : MvPolynomial σ R) :
    p - φ p ∈ Ideal.span (Set.range fun i : σ => (X i - φ (X i) : MvPolynomial σ R)) := by
  set I := Ideal.span (Set.range fun i : σ => (X i - φ (X i) : MvPolynomial σ R))
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : φ (C a) = C a := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [this, sub_self]; exact I.zero_mem
  | add p q hp hq =>
    have : p + q - φ (p + q) = (p - φ p) + (q - φ q) := by rw [map_add]; ring
    rw [this]; exact I.add_mem hp hq
  | mul_X p i hp =>
    have : p * X i - φ (p * X i) = (p - φ p) * X i + φ p * (X i - φ (X i)) := by
      rw [map_mul]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩))

theorem mem_span_X_sub_C_of_aeval_eq_zero {R : Type*} [CommRing R] {σ : Type*} (a : σ → R)
    {p : MvPolynomial σ R} (hp : MvPolynomial.aeval a p = 0) :
    p ∈ Ideal.span (Set.range fun i : σ => (X i - C (a i) : MvPolynomial σ R)) := by
  let φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R := MvPolynomial.aeval fun i => C (a i)
  have hφX : ∀ i, φ (X i) = C (a i) := fun i => by simp [φ]
  have hφ : ∀ q : MvPolynomial σ R, φ q = C (MvPolynomial.aeval a q) := by
    intro q
    have h1 : φ = (IsScalarTower.toAlgHom R R (MvPolynomial σ R)).comp (MvPolynomial.aeval a) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [φ]
    rw [h1]; rfl
  have hmem := sub_mem_span_of_algHom φ p
  simp only [hφX] at hmem
  rwa [hφ p, hp, map_zero, sub_zero] at hmem

theorem exists_sub_algebraMap_mem (k : Type u) [Field k] [IsAlgClosed k] {A : Type v} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [hm : m.IsMaximal] (t : A) :
    ∃ c : k, t - algebraMap k A c ∈ m := by
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType k (A ⧸ m) := inferInstance
  haveI : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  haveI : Algebra.IsIntegral k (A ⧸ m) := Algebra.IsIntegral.of_finite k (A ⧸ m)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ m)).2
    (Ideal.Quotient.mk m t)
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq, ← hc, ← Ideal.Quotient.mkₐ_eq_mk k, AlgHom.commutes]

theorem mem_bot_of_isSeparable (k : Type u) [Field k] [IsAlgClosed k] {K : Type*} [Field K]
    [Algebra k K] (θ : K) (hθ : IsSeparable k θ) : θ ∈ (⊥ : IntermediateField k K) := by
  have hint : IsIntegral k θ := hθ.isIntegral
  have h1 : (minpoly k θ).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
  have h2 : θ ∈ (algebraMap k K).range := minpoly.mem_range_of_degree_eq_one k θ h1
  exact IntermediateField.mem_bot.mpr h2

theorem isSeparable_transport {R₁ R₂ L L' : Type*} [Field R₁] [Field R₂] [Field L] [Field L']
    [Algebra R₁ L] [Algebra R₂ L'] (e : R₁ ≃+* R₂) (σ : L →+* L')
    (he : ∀ r, algebraMap R₂ L' (e r) = σ (algebraMap R₁ L r)) {y : L}
    (h : IsSeparable R₁ y) : IsSeparable R₂ (σ y) := by
  have hp : (minpoly R₁ y).Separable := h
  have hmap : ((minpoly R₁ y).map e.toRingHom).Separable := hp.map
  have hroot : Polynomial.aeval (σ y) ((minpoly R₁ y).map e.toRingHom) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap R₂ L').comp e.toRingHom = σ.comp (algebraMap R₁ L) := by
      ext r; simp [he]
    rw [hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  exact hmap.of_dvd (minpoly.dvd R₂ (σ y) hroot)

theorem fg_top_fractionRing (k : Type u) [Field k] (B : Type*) [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] :
    (⊤ : IntermediateField k (FractionRing B)).FG := by
  classical
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := B)
  let ι : B →ₐ[k] FractionRing B := IsScalarTower.toAlgHom k B (FractionRing B)
  refine ⟨S.image ι, ?_⟩
  rw [eq_top_iff]
  intro z _
  have hB : ∀ b : B, ι b ∈ IntermediateField.adjoin k (↑(S.image ι) : Set (FractionRing B)) := by
    intro b
    have hb : b ∈ Algebra.adjoin k (S : Set B) := hS ▸ Algebra.mem_top
    have h1 : ι b ∈ (Algebra.adjoin k (S : Set B)).map ι := ⟨b, hb, rfl⟩
    rw [AlgHom.map_adjoin] at h1
    have h2 : (ι '' (S : Set B)) = ↑(S.image ι) := by simp
    rw [h2] at h1
    exact IntermediateField.algebra_adjoin_le_adjoin k _ h1
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := B) z
  exact div_mem (hB p) (hB q)

theorem adjoin_algebra_adjoin (k : Type u) [Field k] {L : Type*} [Field L] [Algebra k L]
    (S : Set L) :
    IntermediateField.adjoin k (↑(Algebra.adjoin k S) : Set L) = IntermediateField.adjoin k S := by
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_le_iff]
    exact IntermediateField.algebra_adjoin_le_adjoin k S
  · exact IntermediateField.adjoin.mono k _ _ Algebra.subset_adjoin

theorem transcendental_add_mul {S L : Type*} [CommRing S] [IsDomain S] [Field L] [Algebra S L]
    {v : L} (hv : Transcendental S v) (c d : S) (hd : algebraMap S L d ≠ 0) :
    Transcendental S (algebraMap S L c + v * algebraMap S L d) := by
  intro halg
  apply hv
  have h1 : IsAlgebraic S (v * algebraMap S L d) := by
    have := halg.sub (isAlgebraic_algebraMap c)
    simpa using this
  have h2 : IsAlgebraic S (algebraMap S L d * v) := by rwa [mul_comm] at h1
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hd) (isAlgebraic_algebraMap d) h2

theorem two_le_height_of_mem_of_mem (k : Type u) [Field k] {σ : Type*} [DecidableEq σ]
    {i j : σ} (hij : i ≠ j) (a b : k) (q : Ideal (MvPolynomial σ k)) [q.IsPrime]
    (hi : (X i - C a : MvPolynomial σ k) ∈ q) (hj : (X j - C b : MvPolynomial σ k) ∈ q) :
    (2 : ℕ∞) ≤ q.height := by

  let v₁ : σ → MvPolynomial σ k := fun l => if l = i then C a else X l
  let v₂ : σ → MvPolynomial σ k := fun l => if l = i then C a else if l = j then C b else X l
  let φ₁ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := MvPolynomial.aeval v₁
  let φ₂ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := MvPolynomial.aeval v₂
  have hφ₁X : ∀ l, φ₁ (X l) = v₁ l := fun l => by simp [φ₁]
  have hφ₂X : ∀ l, φ₂ (X l) = v₂ l := fun l => by simp [φ₂]
  let P₁ : Ideal (MvPolynomial σ k) := RingHom.ker φ₁.toRingHom
  let P₂ : Ideal (MvPolynomial σ k) := RingHom.ker φ₂.toRingHom
  haveI hP₁ : P₁.IsPrime := RingHom.ker_isPrime _
  haveI hP₂ : P₂.IsPrime := RingHom.ker_isPrime _

  have hcomp : φ₂.comp φ₁ = φ₂ := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [AlgHom.comp_apply, hφ₁X, v₁]
    split_ifs with h
    · subst h
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, hφ₂X]
      simp [v₂]
    · rfl
  have h12 : P₁ ≤ P₂ := by
    intro p hp
    change φ₂ p = 0
    have hp' : φ₁ p = 0 := hp
    rw [← hcomp, AlgHom.comp_apply, hp', map_zero]

  have hne1 : (X i - C a : MvPolynomial σ k) ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval fun _ => a + 1) h
    simp at this
  have hmem1 : (X i - C a : MvPolynomial σ k) ∈ P₁ := by
    change φ₁ (X i - C a) = 0
    rw [map_sub, hφ₁X]
    simp [v₁, φ₁]
  have hbot : (⊥ : Ideal (MvPolynomial σ k)) < P₁ :=
    bot_lt_iff_ne_bot.mpr fun h => hne1 (by simpa [h] using hmem1)

  have hmem2 : (X j - C b : MvPolynomial σ k) ∈ P₂ := by
    change φ₂ (X j - C b) = 0
    rw [map_sub, hφ₂X]
    simp [v₂, φ₂, hij.symm]
  have hnmem2 : (X j - C b : MvPolynomial σ k) ∉ P₁ := by
    intro h
    change φ₁ (X j - C b) = 0 at h
    rw [map_sub, hφ₁X] at h
    simp only [v₁, if_neg hij.symm] at h
    have hne : (X j - C b : MvPolynomial σ k) ≠ 0 := by
      intro h'
      have := congrArg (MvPolynomial.eval fun _ => b + 1) h'
      simp at this
    apply hne
    simpa [φ₁] using h
  have hlt : P₁ < P₂ := lt_of_le_of_ne h12 fun h => hnmem2 (h ▸ hmem2)

  have hP₂q : P₂ ≤ q := by
    intro p hp
    have hp' : φ₂ p = 0 := hp
    have hmem := sub_mem_span_of_algHom φ₂ p
    rw [hp', sub_zero] at hmem
    refine (Ideal.span_le.mpr ?_) hmem
    rintro _ ⟨l, rfl⟩
    simp only [hφ₂X, v₂]
    split_ifs with h1 h2
    · subst h1; exact hi
    · subst h2; exact hj
    · simp

  haveI : (⊥ : Ideal (MvPolynomial σ k)).IsPrime := Ideal.isPrime_bot
  have h1 : (⊥ : Ideal (MvPolynomial σ k)).height + 1 ≤ P₁.height :=
    Ideal.height_add_one_le_of_lt_of_isPrime hbot
  have h2 : P₁.height + 1 ≤ P₂.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h3 : P₂.height ≤ q.height := Ideal.height_mono hP₂q
  rw [Ideal.height_bot, zero_add] at h1
  calc (2 : ℕ∞) = 1 + 1 := by norm_num
    _ ≤ P₁.height + 1 := by gcongr
    _ ≤ P₂.height := h2
    _ ≤ q.height := h3

theorem ringKrullDim_le_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] : ringKrullDim S ≤ ringKrullDim R := by
  change Order.krullDim (PrimeSpectrum S) ≤ Order.krullDim (PrimeSpectrum R)
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
  intro q1 q2 hlt
  rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
  obtain ⟨y, hy2, hy1⟩ := SetLike.exists_of_lt ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt)
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff
    ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hlt.le) ⟨hy2, hy1⟩
    (Algebra.IsIntegral.isIntegral y)

theorem ringKrullDim_mvPolynomial_fin (k : Type u) [Field k] (s : ℕ) :
    ringKrullDim (MvPolynomial (Fin s) k) = s := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem exists_noether_two_le (k : Type u) [Field k] {A : Type v} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (hA : 2 ≤ ringKrullDim A) :
    ∃ s : ℕ, ∃ g : MvPolynomial (Fin s) k →ₐ[k] A, Function.Injective g ∧ g.Finite ∧ 2 ≤ s := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  refine ⟨s, g, hinj, hfin, ?_⟩
  letI : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨RingHom.Finite.to_isIntegral hfin⟩
  have h1 : ringKrullDim A ≤ s := by
    rw [← ringKrullDim_mvPolynomial_fin k s]
    exact ringKrullDim_le_of_isIntegral (R := MvPolynomial (Fin s) k) (S := A)
  have h2 : (2 : WithBot ℕ∞) ≤ s := hA.trans h1
  exact_mod_cast h2

section AvoidMinimalPrimes

variable (k : Type u) [Field k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

theorem not_mem_of_mem_minimalPrimes {s : ℕ} (g : MvPolynomial (Fin s) k →ₐ[k] A)
    (hg : Function.Injective g) (hfin : g.Finite) {i j : Fin s} (hij : i ≠ j) (a a' b b' : k)
    (Q : Ideal A)
    (hQ : Q ∈ (Ideal.span {(g (X i) - algebraMap k A a) * (g (X i) - algebraMap k A a')}).minimalPrimes) :
    (g (X j) - algebraMap k A b) * (g (X j) - algebraMap k A b') ∉ Q := by
  classical
  haveI hQp : Q.IsPrime := hQ.1.1
  intro hmem

  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hQh : Q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hQ

  letI : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨RingHom.Finite.to_isIntegral hfin⟩
  haveI : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  let q : Ideal (MvPolynomial (Fin s) k) := Q.under (MvPolynomial (Fin s) k)
  have hqh : q.height ≤ 1 := by
    have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q Q
    calc q.height ≤ q.height + _ := le_self_add
      _ = Q.height := h.symm
      _ ≤ 1 := hQh

  have hmemq : ∀ (l : Fin s) (c : k), g (X l) - algebraMap k A c ∈ Q →
      (X l - C c : MvPolynomial (Fin s) k) ∈ q := by
    intro l c h
    change g.toRingHom (X l - C c) ∈ Q
    simpa [map_sub, ← MvPolynomial.algebraMap_eq, AlgHom.commutes] using h

  have hf₀ : (g (X i) - algebraMap k A a) * (g (X i) - algebraMap k A a') ∈ Q :=
    hQ.1.2 (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨γ₁, hγ₁⟩ : ∃ γ : k, g (X i) - algebraMap k A γ ∈ Q := by
    rcases hQp.mem_or_mem hf₀ with h | h
    exacts [⟨a, h⟩, ⟨a', h⟩]
  obtain ⟨γ₂, hγ₂⟩ : ∃ γ : k, g (X j) - algebraMap k A γ ∈ Q := by
    rcases hQp.mem_or_mem hmem with h | h
    exacts [⟨b, h⟩, ⟨b', h⟩]
  have h2 : (2 : ℕ∞) ≤ q.height :=
    two_le_height_of_mem_of_mem k hij γ₁ γ₂ q (hmemq i γ₁ hγ₁) (hmemq j γ₂ hγ₂)
  have : (2 : ℕ∞) ≤ 1 := h2.trans hqh
  exact absurd this (by decide)

end AvoidMinimalPrimes

section Fields

variable (k : Type u) [Field k] [IsAlgClosed k] (A' : Type v) [CommRing A'] [IsDomain A']
  [Algebra k A'] [Algebra.FiniteType k A'] (u w : A')

local notation "Kf" => FractionRing A'
local notation "C2" => MvPolynomial (Fin 2) A'
local notation "KX" => MvPolynomial (Fin 2) (FractionRing A')
local notation "Ω" => FractionRing (MvPolynomial (Fin 2) (FractionRing A'))
local notation "R3" => MvPolynomial (Fin 3) k

noncomputable def rhoVec : Fin 3 → C2 := ![C u * X 0 + C w * X 1, X 0, X 1]

noncomputable def rho : R3 →ₐ[k] C2 := MvPolynomial.aeval (rhoVec A' u w)

theorem exists_ne_zero_forall_fibre
    (huw : AlgebraicIndependent k ![algebraMap A' Kf u, algebraMap A' Kf w]) :
    ∃ r : R3, r ≠ 0 ∧ ∀ n : Ideal R3, n.IsMaximal → r ∉ n →
      n.map (rho k A' u w).toRingHom = ⊤ ∨ (n.map (rho k A' u w).toRingHom).radical.IsPrime := by
  classical

  set U : Kf := algebraMap A' Kf u with hU
  set W : Kf := algebraMap A' Kf w with hW
  let uvK : Fin 2 → Kf := ![U, W]
  have huvK : AlgebraicIndependent k uvK := huw
  let xΩ : Fin 2 → Ω := fun i => algebraMap KX Ω (X i)
  have hxdef : ∀ i, xΩ i = algebraMap KX Ω (X i) := fun _ => rfl
  set UΩ : Ω := algebraMap Kf Ω U with hUΩ
  set WΩ : Ω := algebraMap Kf Ω W with hWΩ

  have hxΩ : AlgebraicIndependent (FractionRing A') xΩ :=
    (MvPolynomial.algebraicIndependent_X (Fin 2) (FractionRing A')).map'
      (f := IsScalarTower.toAlgHom (FractionRing A') KX Ω) (IsFractionRing.injective KX Ω)

  have hbase : AlgebraicIndependent k (Sum.elim xΩ (algebraMap Kf Ω ∘ uvK)) :=
    huvK.sumElim_comp hxΩ

  let b₃ : Fin 3 → Ω := Fin.snoc xΩ UΩ
  let ι₃ : Fin 3 → Fin 2 ⊕ Fin 2 := ![Sum.inl 0, Sum.inl 1, Sum.inr 0]
  have hι₃ : Function.Injective ι₃ := by decide
  have hb₃eq : Sum.elim xΩ (algebraMap Kf Ω ∘ uvK) ∘ ι₃ = b₃ := by
    funext i
    fin_cases i <;> simp [ι₃, b₃, uvK, Fin.snoc, hUΩ]
  have hb₃ : AlgebraicIndependent k b₃ := hb₃eq ▸ hbase.comp ι₃ hι₃

  have hrange : Sum.elim xΩ (algebraMap Kf Ω ∘ uvK) '' Set.range ι₃ = Set.range b₃ := by
    rw [← Set.range_comp, hb₃eq]
  have hW_tr : Transcendental (Algebra.adjoin k (Set.range b₃)) WΩ := by
    have h := hbase.transcendental_adjoin (s := Set.range ι₃) (i := Sum.inr 1)
      (by rintro ⟨j, hj⟩; fin_cases j <;> simp [ι₃] at hj)
    rw [hrange] at h
    simpa [uvK, hWΩ] using h

  set S := Algebra.adjoin k (Set.range b₃) with hS
  have hx0S : xΩ 0 ∈ S := Algebra.subset_adjoin ⟨0, by simp [b₃]⟩
  have hx1S : xΩ 1 ∈ S := Algebra.subset_adjoin ⟨1, by simp [b₃, Fin.snoc]⟩
  have h2last : (2 : Fin 3) = Fin.last 2 := rfl
  have hb₃2 : b₃ 2 = UΩ := by simp only [b₃, h2last, Fin.snoc_last]
  have hb₃0 : b₃ 0 = xΩ 0 := by simp [b₃]
  have hb₃1 : b₃ 1 = xΩ 1 := by simp [b₃, Fin.snoc]
  have hUS : UΩ ∈ S := Algebra.subset_adjoin ⟨2, hb₃2⟩
  have hyp520 : xΩ 1 ≠ 0 := hxΩ.ne_zero 1
  have hξ_tr : Transcendental S (UΩ * xΩ 0 + WΩ * xΩ 1) := by
    have h := transcendental_add_mul hW_tr ⟨UΩ * xΩ 0, S.mul_mem hUS hx0S⟩ ⟨xΩ 1, hx1S⟩
      (by simpa using hyp520)
    simpa using h

  have hopt : AlgebraicIndependent k (fun o : Option (Fin 3) => o.elim (UΩ * xΩ 0 + WΩ * xΩ 1) b₃) :=
    AlgebraicIndependent.option_iff.mpr ⟨hb₃, hξ_tr⟩

  let cK : Fin 2 → k := ![1, 0]
  have hξ_eq : (∑ i, algebraMap Kf Ω (uvK i) * xΩ i) = UΩ * xΩ 0 + WΩ * xΩ 1 := by
    simp [Fin.sum_univ_two, uvK, hUΩ, hWΩ]
  have hδ_eq : algebraMap Kf Ω (∑ i, cK i • uvK i) = UΩ := by
    simp [Fin.sum_univ_two, uvK, cK, hUΩ]

  have hind : AlgebraicIndependent k
      (Fin.snoc (Fin.snoc xΩ (∑ i, algebraMap Kf Ω (uvK i) * xΩ i))
        (algebraMap Kf Ω (∑ i, cK i • uvK i))) := by
    rw [hξ_eq, hδ_eq]
    refine (algebraicIndependent_equiv' (R := k) (finSuccEquiv' (2 : Fin 4))
      (f := fun o : Option (Fin 3) => o.elim (UΩ * xΩ 0 + WΩ * xΩ 1) b₃)
      (g := Fin.snoc (Fin.snoc xΩ (UΩ * xΩ 0 + WΩ * xΩ 1)) UΩ) ?_).mpr hopt
    funext i
    fin_cases i
    · have : finSuccEquiv' (2 : Fin 4) 0 = some 0 := by decide
      simp [this, b₃, Fin.snoc]
    · have : finSuccEquiv' (2 : Fin 4) 1 = some 1 := by decide
      simp [this, b₃, Fin.snoc]
    · have : finSuccEquiv' (2 : Fin 4) 2 = none := by decide
      simp [this, Fin.snoc]
    · show ((finSuccEquiv' (2 : Fin 4)) (Fin.last 3)).elim (UΩ * xΩ 0 + WΩ * xΩ 1) b₃ =
        (Fin.snoc (α := fun _ => Ω) (Fin.snoc (α := fun _ => Ω) xΩ (UΩ * xΩ 0 + WΩ * xΩ 1)) UΩ
          (Fin.last 3) : Ω)
      have : finSuccEquiv' (2 : Fin 4) (Fin.last 3) = some 2 := by decide
      rw [this, Fin.snoc_last]
      exact hb₃2

  set ξ' : Ω := UΩ * xΩ 0 + WΩ * xΩ 1 with hξ'
  let g_C : C2 →ₐ[k] Ω := (MvPolynomial.aeval (R := A') xΩ).restrictScalars k
  have hgCX : ∀ i, g_C (X i) = xΩ i := fun i => by simp [g_C]
  have hgCC : ∀ a : A', g_C (C a) = algebraMap Kf Ω (algebraMap A' Kf a) := by
    intro a
    simp only [g_C, AlgHom.coe_restrictScalars', MvPolynomial.algHom_C]
    exact IsScalarTower.algebraMap_apply A' Kf Ω a
  have hgC_eq : g_C.toRingHom = (algebraMap KX Ω).comp (MvPolynomial.map (algebraMap A' Kf)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
        MvPolynomial.map_C]
      rw [hgCC, IsScalarTower.algebraMap_apply Kf KX Ω, MvPolynomial.algebraMap_eq]
    · intro i
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
        MvPolynomial.map_X]
      exact hgCX i
  have hgC_inj : Function.Injective g_C := by
    have : (g_C : C2 → Ω) = (algebraMap KX Ω) ∘ (MvPolynomial.map (algebraMap A' Kf)) := by
      have h := congrArg (fun f : C2 →+* Ω => (f : C2 → Ω)) hgC_eq
      simpa using h
    rw [this]
    exact (IsFractionRing.injective KX Ω).comp
      (MvPolynomial.map_injective _ (IsFractionRing.injective A' Kf))
  have hgCρ : ∀ i, g_C (rhoVec A' u w i) = (![ξ', xΩ 0, xΩ 1] : Fin 3 → Ω) i := by
    intro i
    match i with
    | 0 =>
      simp only [rhoVec, Matrix.cons_val_zero, map_add, map_mul]
      rw [hgCC, hgCC, hgCX, hgCX]
    | 1 => simp [rhoVec, hgCX]
    | 2 => simp [rhoVec, hgCX]

  have hρv : AlgebraicIndependent k (rhoVec A' u w) := by
    refine AlgebraicIndependent.of_comp g_C ?_
    let ι' : Fin 3 → Option (Fin 3) := ![none, some 0, some 1]
    have hι' : Function.Injective ι' := by decide
    have h := hopt.comp ι' hι'
    convert h using 1
    funext i
    simp only [Function.comp_apply, hgCρ]
    fin_cases i <;> simp [ι', hb₃0, hb₃1, hξ']
  have hρ_inj : Function.Injective (rho k A' u w) := hρv

  letI : Algebra R3 C2 := (rho k A' u w).toRingHom.toAlgebra
  haveI : IsScalarTower k R3 C2 :=
    IsScalarTower.of_algebraMap_eq fun c => ((rho k A' u w).commutes c).symm
  haveI : FaithfulSMul R3 C2 := (faithfulSMul_iff_algebraMap_injective R3 C2).mpr hρ_inj
  haveI : Algebra.FiniteType R3 C2 := Algebra.FiniteType.of_restrictScalars_finiteType k R3 C2

  have hfg : (⊤ : IntermediateField k Kf).FG := fg_top_fractionRing k A'
  have hsc : ∀ θ : Kf, IsSeparable k θ → θ ∈ (⊥ : IntermediateField k Kf) :=
    fun θ hθ => mem_bot_of_isSeparable k θ hθ
  have hgi : ∀ θ : FractionRing C2,
      IsSeparable (IntermediateField.adjoin k (Set.range (algebraMap R3 (FractionRing C2)))) θ →
        θ ∈ IntermediateField.adjoin k (Set.range (algebraMap R3 (FractionRing C2))) := by
    intro θ hθ
    set F₁ := IntermediateField.adjoin k (Set.range (algebraMap R3 (FractionRing C2))) with hF₁
    let j : FractionRing C2 →ₐ[k] Ω := IsFractionRing.liftAlgHom hgC_inj
    have hj_alg : ∀ c : C2, j (algebraMap C2 (FractionRing C2) c) = g_C c := fun c =>
      IsFractionRing.lift_algebraMap hgC_inj c
    have hF₂ : F₁.map j = IntermediateField.adjoin k (Set.range xΩ ∪ {ξ'}) := by
      rw [hF₁, IntermediateField.adjoin_map, ← Set.range_comp]
      have hcomp : (j : FractionRing C2 → Ω) ∘ (algebraMap R3 (FractionRing C2)) =
          (g_C : C2 → Ω) ∘ (rho k A' u w) := by
        funext r
        simp only [Function.comp_apply]
        rw [IsScalarTower.algebraMap_apply R3 C2 (FractionRing C2) r, hj_alg]
        rfl
      rw [hcomp]
      refine le_antisymm ?_ ?_
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨r, rfl⟩
        simp only [Function.comp_apply]
        have hr : g_C (rho k A' u w r) ∈ (g_C.comp (rho k A' u w)).range := ⟨r, rfl⟩
        rw [rho, MvPolynomial.comp_aeval, MvPolynomial.aeval_range] at hr
        refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
        refine (Algebra.adjoin_mono ?_) hr
        rintro _ ⟨i, rfl⟩
        show g_C (rhoVec A' u w i) ∈ _
        rw [hgCρ]
        fin_cases i
        · exact Or.inr rfl
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inl ⟨1, rfl⟩
      · rw [IntermediateField.adjoin_le_iff]
        rintro y (⟨i, rfl⟩ | rfl)
        · refine IntermediateField.subset_adjoin k _ ⟨X i.succ, ?_⟩
          fin_cases i
          · show g_C (rho k A' u w (X 1)) = xΩ 0
            rw [rho, MvPolynomial.aeval_X, hgCρ]; rfl
          · show g_C (rho k A' u w (X 2)) = xΩ 1
            rw [rho, MvPolynomial.aeval_X, hgCρ]; rfl
        · refine IntermediateField.subset_adjoin k _ ⟨X 0, ?_⟩
          show g_C (rho k A' u w (X 0)) = ξ'
          rw [rho, MvPolynomial.aeval_X, hgCρ]; rfl
    have hθ' : IsSeparable (F₁.map j) (j θ) :=
      isSeparable_transport (IntermediateField.equivMap F₁ j).toRingEquiv j.toRingHom
        (fun r => rfl) hθ
    rw [hF₂] at hθ'
    have hθ'' : IsSeparable
        (IntermediateField.adjoin k (Set.range xΩ ∪ {∑ i, algebraMap Kf Ω (uvK i) * xΩ i})) (j θ) := by
      rw [hξ_eq]; exact hθ'
    have hmem := IntermediateField.mem_adjoin_sum_mul_of_isSeparable_of_algebraicIndependent
      (k := k) (K := Kf) hfg hsc (n := 1) uvK cK xΩ hxdef hind (j θ) hθ''
    have hmem' : j θ ∈ F₁.map j := by
      rw [hF₂]; rw [hξ_eq] at hmem; exact hmem
    rw [IntermediateField.mem_map] at hmem'
    obtain ⟨θ₀, hθ₀, hθ₀eq⟩ := hmem'
    have : θ₀ = θ := j.toRingHom.injective hθ₀eq
    exact this ▸ hθ₀

  obtain ⟨r, hr0, hr⟩ :=
    Ideal.exists_ne_zero_and_forall_isMaximal_radical_map_isPrime k (R := R3) (C := C2) hgi
  exact ⟨r, hr0, fun n hn hrn => hr n hn hrn⟩

end Fields

theorem algebraicIndependent_ratio (k : Type u) [Field k] {L : Type*} [Field L] [Algebra k L]
    (τ : Fin 2 → L) (hτ : AlgebraicIndependent k τ) (a₁ b₁ a₂ b₂ : k) (v : L)
    (hv : v * ((τ 0 - algebraMap k L a₁) * (τ 0 - algebraMap k L b₁)) =
      (τ 1 - algebraMap k L a₂) * (τ 1 - algebraMap k L b₂)) :
    AlgebraicIndependent k ![τ 1, v] := by
  classical
  set D : L := (τ 0 - algebraMap k L a₁) * (τ 0 - algebraMap k L b₁) with hD
  set N : L := (τ 1 - algebraMap k L a₂) * (τ 1 - algebraMap k L b₂) with hN
  have hne : ∀ (i : Fin 2) (c : k), τ i - algebraMap k L c ≠ 0 := by
    intro i c h
    have halg : IsAlgebraic k (τ i) := by
      rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap c
    exact hτ.transcendental i halg
  have hD0 : D ≠ 0 := mul_ne_zero (hne 0 a₁) (hne 0 b₁)
  have hN0 : N ≠ 0 := mul_ne_zero (hne 1 a₂) (hne 1 b₂)
  have hv0 : v ≠ 0 := by
    intro h; rw [h, zero_mul] at hv; exact hN0 hv.symm

  set S₁ := Algebra.adjoin k ({τ 1} : Set L) with hS₁
  have hτ0 : Transcendental S₁ (τ 0) := by
    have h := hτ.transcendental_adjoin (s := {1}) (i := 0) (by simp)
    rwa [Set.image_singleton] at h

  have hvS : Transcendental S₁ v := by
    intro halg
    apply hτ0
    have hNS : N ∈ S₁ := by
      refine S₁.mul_mem (S₁.sub_mem (Algebra.subset_adjoin rfl) (algebraMap_mem S₁ a₂))
        (S₁.sub_mem (Algebra.subset_adjoin rfl) (algebraMap_mem S₁ b₂))
    have hDalg : IsAlgebraic S₁ D := by
      have hDeq : D = N * v⁻¹ := by
        field_simp
        rw [mul_comm] at hv
        exact hv
      rw [hDeq]
      exact (isAlgebraic_algebraMap (⟨N, hNS⟩ : S₁)).mul (IsAlgebraic.inv_iff.mpr halg)

    let P : Polynomial S₁ :=
      (Polynomial.X - Polynomial.C (algebraMap k S₁ a₁)) *
        (Polynomial.X - Polynomial.C (algebraMap k S₁ b₁))
    have hPmonic : P.Monic := (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
    have hPdeg : P.natDegree = 2 := by
      rw [(Polynomial.monic_X_sub_C _).natDegree_mul (Polynomial.monic_X_sub_C _),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have hPeval : Polynomial.aeval (τ 0) P = D := by
      simp only [P, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hD]
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    rw [← hPeval] at hDalg
    exact hDalg.of_aeval P (by rw [hPdeg]; norm_num)
      (by rw [hPmonic.leadingCoeff]; exact Submonoid.one_mem _)

  have h1 : AlgebraicIndependent k (fun _ : Fin 1 => τ 1) :=
    algebraicIndependent_unique_type_iff.mpr (hτ.transcendental 1)
  have h2 : AlgebraicIndependent k (fun o : Option (Fin 1) => o.elim v fun _ : Fin 1 => τ 1) := by
    refine AlgebraicIndependent.option_iff.mpr ⟨h1, ?_⟩
    have : Set.range (fun _ : Fin 1 => τ 1) = {τ 1} := Set.range_const
    rw [this]
    exact hvS
  refine (algebraicIndependent_equiv' (R := k) (finSuccEquiv' (1 : Fin 2))
    (f := fun o : Option (Fin 1) => o.elim v fun _ : Fin 1 => τ 1) (g := ![τ 1, v]) ?_).mpr h2
  funext i
  fin_cases i
  · have : finSuccEquiv' (1 : Fin 2) 0 = some 0 := by decide
    simp [this]
  · have : finSuccEquiv' (1 : Fin 2) 1 = none := by decide
    simp [this]

theorem radical_span_isPrime_of_away {A : Type v} [CommRing A] (f₀ F : A)
    (A' : Type*) [CommRing A'] [Algebra A A'] [IsLocalization.Away f₀ A']
    (hex : ((Ideal.span {F}).minimalPrimes).Nonempty)
    (havoid : ∀ P ∈ (Ideal.span {F}).minimalPrimes, f₀ ∉ P)
    (h : (Ideal.span {F}).map (algebraMap A A') = ⊤ ∨
      (((Ideal.span {F}).map (algebraMap A A')).radical).IsPrime) :
    (Ideal.span {F}).radical.IsPrime := by
  set I := Ideal.span {F} with hI
  set φ := algebraMap A A' with hφ
  rcases h with htop | hprime
  · exfalso
    have hnd : ¬ Disjoint ((Submonoid.powers f₀ : Submonoid A) : Set A) (I : Set A) := by
      intro hd
      exact ((IsLocalization.map_algebraMap_ne_top_iff_disjoint (Submonoid.powers f₀) A' I).mpr
        hd) htop
    rw [Set.not_disjoint_iff] at hnd
    obtain ⟨x, ⟨n, rfl⟩, hxI⟩ := hnd
    obtain ⟨P, hP⟩ := hex
    haveI := hP.1.1
    exact havoid P hP (hP.1.1.mem_of_pow_mem n (hP.1.2 hxI))
  · set 𝔓 := (I.map φ).radical with h𝔓
    have heq : I.radical = 𝔓.comap φ := by
      refine le_antisymm ?_ ?_
      · rw [h𝔓, Ideal.comap_radical]
        exact Ideal.radical_mono Ideal.le_comap_map
      · rw [← Ideal.sInf_minimalPrimes]
        refine le_sInf fun P hP => ?_
        haveI hPp : P.IsPrime := hP.1.1
        have hdisj : Disjoint ((Submonoid.powers f₀ : Submonoid A) : Set A) (P : Set A) := by
          rw [Set.disjoint_left]
          rintro _ ⟨n, rfl⟩ hn
          exact havoid P hP (hPp.mem_of_pow_mem n hn)
        haveI : (P.map φ).IsPrime :=
          IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f₀) A' P hPp hdisj
        have hunder : (P.map φ).comap φ = P := by
          have := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f₀) A' hPp hdisj
          rwa [Ideal.under_def] at this
        calc 𝔓.comap φ ≤ ((P.map φ).radical).comap φ :=
              Ideal.comap_mono (Ideal.radical_mono (Ideal.map_mono hP.1.2))
          _ = (P.map φ).comap φ := by rw [Ideal.IsPrime.radical ‹_›]
          _ = P := hunder
    rw [heq]
    exact Ideal.comap_isPrime φ 𝔓

theorem irredHyp
    (k : Type u) [Field k] [IsAlgClosed k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hA : 2 ≤ ringKrullDim A)
    (m₀ m₁ : Ideal A) [m₀.IsMaximal] [m₁.IsMaximal] (_hne : m₀ ≠ m₁) :
    ∃ f : A, f ∈ m₀ ∧ f ∈ m₁ ∧ f ≠ 0 ∧ (Ideal.span {f}).radical.IsPrime := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A

  obtain ⟨s, g, hg, hfin, hs⟩ := exists_noether_two_le k hA
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let ι : Fin 2 → Fin s := ![i₀, i₁]
  have hι : Function.Injective ι := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [ι]
  let T : Fin 2 → A := fun j => g (X (ι j))
  have hT : AlgebraicIndependent k T :=
    ((MvPolynomial.algebraicIndependent_X (Fin s) k).comp ι hι).map' (f := g) hg
  set t₁ : A := g (X i₀) with ht₁
  set t₂ : A := g (X i₁) with ht₂
  have hT0 : T 0 = t₁ := by simp [T, ι, ht₁]
  have hT1 : T 1 = t₂ := by simp [T, ι, ht₂]

  obtain ⟨α₁, hα₁⟩ := exists_sub_algebraMap_mem k m₀ t₁
  obtain ⟨β₁, hβ₁⟩ := exists_sub_algebraMap_mem k m₁ t₁
  obtain ⟨α₂, hα₂⟩ := exists_sub_algebraMap_mem k m₀ t₂
  obtain ⟨β₂, hβ₂⟩ := exists_sub_algebraMap_mem k m₁ t₂

  set f₀ : A := (t₁ - algebraMap k A α₁) * (t₁ - algebraMap k A β₁) with hf₀
  set f₂ : A := (t₂ - algebraMap k A α₂) * (t₂ - algebraMap k A β₂) with hf₂
  have hf₀m₀ : f₀ ∈ m₀ := m₀.mul_mem_right _ hα₁
  have hf₀m₁ : f₀ ∈ m₁ := m₁.mul_mem_left _ hβ₁
  have hf₂m₀ : f₂ ∈ m₀ := m₀.mul_mem_right _ hα₂
  have hf₂m₁ : f₂ ∈ m₁ := m₁.mul_mem_left _ hβ₂
  have hsubne : ∀ (j : Fin 2) (c : k), T j - algebraMap k A c ≠ 0 := by
    intro j c h
    have halg : IsAlgebraic k (T j) := by
      rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap c
    exact hT.transcendental j halg
  have hf₀ne : f₀ ≠ 0 := by
    rw [hf₀, ← hT0]; exact mul_ne_zero (hsubne 0 α₁) (hsubne 0 β₁)

  have havoid₂ : ∀ Q ∈ (Ideal.span {f₀}).minimalPrimes, f₂ ∉ Q := fun Q hQ =>
    not_mem_of_mem_minimalPrimes k g hg hfin hi α₁ β₁ α₂ β₂ Q hQ

  let A' : Type v := Localization.Away f₀
  haveI : IsDomain A' :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf₀ne)
  have hinjA' : Function.Injective (algebraMap A A') :=
    IsLocalization.injective A' (powers_le_nonZeroDivisors_of_noZeroDivisors hf₀ne)
  set t₂' : A' := algebraMap A A' t₂ with ht₂'
  set g₂ : A' := algebraMap A A' f₂ * IsLocalization.Away.invSelf (S := A') f₀ with hg₂
  have hg₂f₀ : g₂ * algebraMap A A' f₀ = algebraMap A A' f₂ := by
    rw [hg₂, mul_assoc, mul_comm (IsLocalization.Away.invSelf (S := A') f₀),
      IsLocalization.Away.mul_invSelf, mul_one]

  have huw : AlgebraicIndependent k
      ![algebraMap A' (FractionRing A') t₂', algebraMap A' (FractionRing A') g₂] := by
    let τ : Fin 2 → FractionRing A' := fun j => algebraMap A (FractionRing A') (T j)
    have hτ : AlgebraicIndependent k τ :=
      hT.map' (f := IsScalarTower.toAlgHom k A (FractionRing A'))
        ((IsFractionRing.injective A' (FractionRing A')).comp hinjA')
    have hτ1 : τ 1 = algebraMap A' (FractionRing A') t₂' := by
      simp only [τ, hT1, ht₂']
      exact IsScalarTower.algebraMap_apply A A' (FractionRing A') t₂
    rw [← hτ1]
    refine algebraicIndependent_ratio k τ hτ α₁ β₁ α₂ β₂ _ ?_
    have h := congrArg (algebraMap A' (FractionRing A')) hg₂f₀
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h
    simp only [τ, hT0, hT1]
    simpa [hf₀, hf₂, ← IsScalarTower.algebraMap_apply] using h

  obtain ⟨r, hr0, hr⟩ := exists_ne_zero_forall_fibre k A' t₂' g₂ huw

  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → k, MvPolynomial.eval a (X 2 * r) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : (X 2 * r : MvPolynomial (Fin 3) k) = 0 :=
      MvPolynomial.funext fun x => by rw [hcon x, map_zero]
    exact (mul_ne_zero (MvPolynomial.X_ne_zero 2) hr0) this
  rw [map_mul, MvPolynomial.eval_X] at ha
  have ha2 : a 2 ≠ 0 := left_ne_zero_of_mul ha
  have har : MvPolynomial.eval a r ≠ 0 := right_ne_zero_of_mul ha

  let n : Ideal (MvPolynomial (Fin 3) k) := RingHom.ker (MvPolynomial.eval a)
  haveI hn : n.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c, MvPolynomial.eval_C c⟩
  have hrn : r ∉ n := har
  have exists_place_above₆ := hr n hn hrn

  set F : A := -(algebraMap k A (a 0)) * f₀ + algebraMap k A (a 1) * (t₂ * f₀) +
    algebraMap k A (a 2) * f₂ with hF
  have hFm₀ : F ∈ m₀ :=
    m₀.add_mem (m₀.add_mem (m₀.mul_mem_left _ hf₀m₀) (m₀.mul_mem_left _ (m₀.mul_mem_left _ hf₀m₀)))
      (m₀.mul_mem_left _ hf₂m₀)
  have hFm₁ : F ∈ m₁ :=
    m₁.add_mem (m₁.add_mem (m₁.mul_mem_left _ hf₀m₁) (m₁.mul_mem_left _ (m₁.mul_mem_left _ hf₀m₁)))
      (m₁.mul_mem_left _ hf₂m₁)

  have havoidF : ∀ Q ∈ (Ideal.span {f₀}).minimalPrimes, F ∉ Q := by
    intro Q hQ hFQ
    haveI hQp : Q.IsPrime := hQ.1.1
    have hf₀Q : f₀ ∈ Q := hQ.1.2 (Ideal.subset_span (Set.mem_singleton _))
    have h1 : algebraMap k A (a 2) * f₂ ∈ Q := by
      have : algebraMap k A (a 2) * f₂ =
          F - (-(algebraMap k A (a 0)) * f₀ + algebraMap k A (a 1) * (t₂ * f₀)) := by
        rw [hF]; ring
      rw [this]
      exact Q.sub_mem hFQ (Q.add_mem (Q.mul_mem_left _ hf₀Q)
        (Q.mul_mem_left _ (Q.mul_mem_left _ hf₀Q)))
    have hunit : IsUnit (algebraMap k A (a 2)) := (IsUnit.mk0 _ ha2).map _
    rcases hQp.mem_or_mem h1 with h | h
    · exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q h hunit)
    · exact havoid₂ Q hQ h
  obtain ⟨Q₀, hQ₀, -⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {f₀}) (J := m₀)
    ((Ideal.span_singleton_le_iff_mem _).mpr hf₀m₀)
  have hFne : F ≠ 0 := fun h => havoidF Q₀ hQ₀ (h ▸ Q₀.zero_mem)

  have havoid : ∀ P ∈ (Ideal.span {F}).minimalPrimes, f₀ ∉ P := by
    intro P hP hf₀P
    haveI hPp : P.IsPrime := hP.1.1
    have hPh : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {f₀}) (J := P)
      ((Ideal.span_singleton_le_iff_mem _).mpr hf₀P)
    haveI hQp : Q.IsPrime := hQ.1.1
    have hFP : F ∈ P := hP.1.2 (Ideal.subset_span (Set.mem_singleton _))
    have hQne : Q ≠ P := fun h => havoidF Q hQ (h ▸ hFP)
    have hlt : Q < P := lt_of_le_of_ne hQP hQne
    have hbot : (⊥ : Ideal A) < Q := by
      refine bot_lt_iff_ne_bot.mpr fun h => hf₀ne ?_
      have := hQ.1.2 (Ideal.subset_span (Set.mem_singleton f₀))
      simpa [h] using this
    haveI : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [Ideal.height_bot, zero_add] at h1
    have h3 : (2 : ℕ∞) ≤ P.height :=
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ Q.height + 1 := by gcongr
        _ ≤ P.height := h2
    exact absurd (h3.trans hPh) (by decide)
  obtain ⟨P₀, hP₀, -⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {F}) (J := m₀)
    ((Ideal.span_singleton_le_iff_mem _).mpr hFm₀)

  set h : A' := algebraMap k A' (a 1) * t₂' + algebraMap k A' (a 2) * g₂ - algebraMap k A' (a 0)
    with hh
  have hFh : algebraMap A A' F = h * algebraMap A A' f₀ := by
    rw [hF, hh]
    simp only [map_add, map_mul, map_neg, ← IsScalarTower.algebraMap_apply k A A']
    rw [← hg₂f₀, ← ht₂']
    ring
  have hspan : (Ideal.span {F}).map (algebraMap A A') = Ideal.span {h} := by
    rw [Ideal.map_span, Set.image_singleton, hFh]
    exact Ideal.span_singleton_mul_right_unit (IsLocalization.Away.algebraMap_isUnit f₀) h

  let ρ := rho k A' t₂' g₂
  let av : Fin 2 → A' := ![algebraMap k A' (a 1), algebraMap k A' (a 2)]
  let ψ : MvPolynomial (Fin 2) A' →ₐ[A'] A' := MvPolynomial.aeval av
  have hψ : Function.Surjective ψ := fun b => ⟨C b, by simp [ψ]⟩
  have hρC : ∀ c : k, ρ (C c) = C (algebraMap k A' c) := by
    intro c
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply]
  have hρX0 : ρ (X 0) = C t₂' * X 0 + C g₂ * X 1 := by
    simp [ρ, rho, rhoVec]
  have hρX1 : ρ (X 1) = X 0 := by simp [ρ, rho, rhoVec]
  have hρX2 : ρ (X 2) = X 1 := by simp [ρ, rho, rhoVec]
  have hψX0 : ψ (X 0) = algebraMap k A' (a 1) := by simp [ψ, av]
  have hψX1 : ψ (X 1) = algebraMap k A' (a 2) := by simp [ψ, av]
  set J : Ideal (MvPolynomial (Fin 2) A') := n.map ρ.toRingHom with hJ

  have hnle : n ≤ Ideal.span (Set.range fun i : Fin 3 => (X i - C (a i) : MvPolynomial (Fin 3) k)) :=
    fun p hp => mem_span_X_sub_C_of_aeval_eq_zero a (by simp [MvPolynomial.aeval_eq_eval] at hp ⊢; exact hp)
  have hJle : J ≤ (Ideal.span {h}).comap ψ.toRingHom := by
    rw [hJ]
    refine (Ideal.map_mono hnle).trans ?_
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      hρC, MvPolynomial.algHom_C, Algebra.algebraMap_self, RingHom.id_apply]
    fin_cases i
    · simp only [Fin.zero_eta, hρX0, map_add, map_mul, MvPolynomial.algHom_C,
        Algebra.algebraMap_self, RingHom.id_apply, hψX0, hψX1]
      refine Ideal.mem_span_singleton.mpr ⟨1, ?_⟩
      rw [hh]; ring
    · simp only [Fin.mk_one, hρX1, hψX0, sub_self]
      exact Ideal.zero_mem _
    · show ψ (ρ (X 2)) - algebraMap k A' (a 2) ∈ Ideal.span {h}
      rw [hρX2, hψX1, sub_self]
      exact Ideal.zero_mem _

  have hX0J : (X 0 - C (algebraMap k A' (a 1)) : MvPolynomial (Fin 2) A') ∈ J := by
    have : (X 0 - C (algebraMap k A' (a 1)) : MvPolynomial (Fin 2) A') = ρ (X 1 - C (a 1)) := by
      rw [map_sub, hρX1, hρC]
    rw [this]
    exact Ideal.mem_map_of_mem _ (by simp [n, RingHom.mem_ker])
  have hX1J : (X 1 - C (algebraMap k A' (a 2)) : MvPolynomial (Fin 2) A') ∈ J := by
    have : (X 1 - C (algebraMap k A' (a 2)) : MvPolynomial (Fin 2) A') = ρ (X 2 - C (a 2)) := by
      rw [map_sub, hρX2, hρC]
    rw [this]
    exact Ideal.mem_map_of_mem _ (by simp [n, RingHom.mem_ker])
  have hkerJ : RingHom.ker ψ.toRingHom ≤ J := by
    intro p hp
    have hp' : MvPolynomial.aeval av p = 0 := hp
    have hmem := mem_span_X_sub_C_of_aeval_eq_zero av hp'
    refine (Ideal.span_le.mpr ?_) hmem
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simpa [av] using hX0J
    · simpa [av] using hX1J
  have hChJ : (C h : MvPolynomial (Fin 2) A') ∈ J := by
    have : (C h : MvPolynomial (Fin 2) A') = ρ (X 0 - C (a 0)) -
        C t₂' * (X 0 - C (algebraMap k A' (a 1))) - C g₂ * (X 1 - C (algebraMap k A' (a 2))) := by
      rw [map_sub ρ (X 0) (C (a 0)), hρX0, hρC, hh]
      simp only [map_sub, map_add, map_mul]
      ring
    rw [this]
    refine J.sub_mem (J.sub_mem ?_ (J.mul_mem_left _ hX0J)) (J.mul_mem_left _ hX1J)
    exact Ideal.mem_map_of_mem _ (by simp [n, RingHom.mem_ker])
  have hmapJ : J.map ψ.toRingHom = Ideal.span {h} := by
    refine le_antisymm ?_ ?_
    · exact (Ideal.map_mono hJle).trans Ideal.map_comap_le
    · rw [Ideal.span_singleton_le_iff_mem]
      have : ψ.toRingHom (C h) = h := by simp [ψ]
      rw [← this]
      exact Ideal.mem_map_of_mem _ hChJ

  have hA' : (Ideal.span {F}).map (algebraMap A A') = ⊤ ∨
      (((Ideal.span {F}).map (algebraMap A A')).radical).IsPrime := by
    rw [hspan, ← hmapJ]
    rcases exists_place_above₆ with htop | hprime
    · left
      rw [show J = ⊤ from htop, Ideal.map_top]
    · right
      haveI : J.radical.IsPrime := hprime
      rw [← Ideal.map_radical_of_surjective hψ hkerJ]
      exact Ideal.map_isPrime_of_surjective hψ (I := J.radical) (hkerJ.trans Ideal.le_radical)
  exact ⟨F, hFm₀, hFm₁, hFne, radical_span_isPrime_of_away f₀ F A' ⟨P₀, hP₀⟩ havoid hA'⟩

end IrreducibleHypersurfaceSection

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hA : 2 ≤ ringKrullDim A)
    (m₀ m₁ : Ideal A) [m₀.IsMaximal] [m₁.IsMaximal] (hne : m₀ ≠ m₁) :
    ∃ f : A, f ∈ m₀ ∧ f ∈ m₁ ∧ f ≠ 0 ∧ (Ideal.span {f}).radical.IsPrime :=
  IrreducibleHypersurfaceSection.irredHyp k hA m₀ m₁ hne
end S_Ideal_exists_mem_and_mem_and_radical_span_singleton_isPrime
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem Ideal.exists_mem_and_mem_and_radical_span_singleton_isPrime
    (k : Type u) [Field k] [IsAlgClosed k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hA : 2 ≤ ringKrullDim A)
    (m₀ m₁ : Ideal A) [m₀.IsMaximal] [m₁.IsMaximal] (hne : m₀ ≠ m₁) :
    ∃ f : A, f ∈ m₀ ∧ f ∈ m₁ ∧ f ≠ 0 ∧ (Ideal.span {f}).radical.IsPrime := by p2m_exact_reverting @_root_.FermatProofs.S_Ideal_exists_mem_and_mem_and_radical_span_singleton_isPrime.solution
end
section
namespace FermatProofs.S_Ideal_exists_isPrime_le_and_le_and_ringKrullDim_quotient_eq_one

set_option autoImplicit false

universe u v

namespace BertiniPrimeDimensionOneThroughPoints

open Ideal Polynomial

private lemma exists_ltSeries_comap_eq_last {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S))
    (l : LTSeries (PrimeSpectrum R)) :
    ∃ L : LTSeries (PrimeSpectrum S), L.length = l.length ∧
      PrimeSpectrum.comap (algebraMap R S) L.last = l.last := by
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  induction l using RelSeries.inductionOn' with
  | singleton x =>
    obtain ⟨q, hq⟩ := Algebra.IsIntegral.comap_surjective R S x
    exact ⟨RelSeries.singleton _ q, rfl, hq⟩
  | snoc l x hx ih =>
    obtain ⟨L, hlen, hlast⟩ := ih
    have hle : L.last.asIdeal.comap (algebraMap R S) ≤ x.asIdeal := by
      have h1 : PrimeSpectrum.comap (algebraMap R S) L.last ≤ x := hlast ▸ le_of_lt hx
      exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr h1
    obtain ⟨Q, hQge, hQprime, hQcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal L.last.asIdeal hle
    have hlx : l.last < x := hx
    have hQlt : L.last < (⟨Q, hQprime⟩ : PrimeSpectrum S) := by
      refine lt_of_le_of_ne ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hQge) ?_
      intro h
      refine absurd ?_ (ne_of_lt hlx)
      calc l.last = PrimeSpectrum.comap (algebraMap R S) L.last := hlast.symm
        _ = PrimeSpectrum.comap (algebraMap R S) ⟨Q, hQprime⟩ := by rw [h]
        _ = x := PrimeSpectrum.ext hQcomap
    refine ⟨L.snoc ⟨Q, hQprime⟩ hQlt, by simp [hlen], ?_⟩
    simp only [RelSeries.last_snoc]
    exact PrimeSpectrum.ext hQcomap

theorem ringKrullDim_eq_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S := by
  refine le_antisymm ?_ ?_
  · change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
    refine iSup_le fun l => ?_
    obtain ⟨L, hlen, -⟩ := exists_ltSeries_comap_eq_last hinj l
    rw [← hlen]
    exact Order.LTSeries.length_le_krullDim L
  · change Order.krullDim (PrimeSpectrum S) ≤ Order.krullDim (PrimeSpectrum R)
    refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
    intro q1 q2 hlt
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    obtain ⟨y, hy2, hy1⟩ := SetLike.exists_of_lt ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt)
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hlt.le) ⟨hy2, hy1⟩
      (Algebra.IsIntegral.isIntegral y)

theorem ringKrullDim_mvPolynomial_fin (k : Type u) [Field k] (s : ℕ) :
    ringKrullDim (MvPolynomial (Fin s) k) = s := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem height_eq_of_isMaximal_mvPolynomial (k : Type u) [Field k] :
    ∀ (n : ℕ) (M : Ideal (MvPolynomial (Fin n) k)), M.IsMaximal → M.height = n := by
  intro n
  induction n with
  | zero =>
    intro M hM
    have hle : (M.height : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin 0) k) :=
      Ideal.height_le_ringKrullDim_of_ne_top hM.ne_top
    rw [ringKrullDim_mvPolynomial_fin] at hle
    have : M.height ≤ 0 := by exact_mod_cast hle
    simpa using this
  | succ n ih =>
    intro M hM
    haveI := hM
    let e : MvPolynomial (Fin (n + 1)) k ≃+* (MvPolynomial (Fin n) k)[X] :=
      (MvPolynomial.finSuccEquiv k n).toRingEquiv
    let M' : Ideal (MvPolynomial (Fin n) k)[X] := M.map e
    haveI hM' : M'.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p : Ideal (MvPolynomial (Fin n) k) := M'.under (MvPolynomial (Fin n) k)
    haveI : M'.LiesOver p := ⟨rfl⟩
    have hp : p.IsMaximal := by
      have : p = M'.comap (C : MvPolynomial (Fin n) k →+* (MvPolynomial (Fin n) k)[X]) := by
        simp only [p, Ideal.under_def, Polynomial.algebraMap_eq]
      rw [this]
      exact Polynomial.isMaximal_comap_C_of_isJacobsonRing M'
    have h1 : M'.height = p.height + 1 := Polynomial.height_eq_height_add_one p M'
    have h2 : p.height = n := ih p hp
    have h3 : M'.height = M.height := RingEquiv.height_map e M
    rw [← h3, h1, h2]
    norm_cast

theorem height_eq_ringKrullDim_of_isMaximal (k : Type u) {A : Type v} [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [hm : m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  letI : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have hint : g.toRingHom.IsIntegral := RingHom.Finite.to_isIntegral hfin
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  haveI : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hdim : ringKrullDim A = s := by
    rw [← ringKrullDim_mvPolynomial_fin k s]
    exact (ringKrullDim_eq_of_isIntegral_of_injective (R := MvPolynomial (Fin s) k) hinj).symm
  refine le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top) ?_
  let m' : Ideal (MvPolynomial (Fin s) k) := m.under (MvPolynomial (Fin s) k)
  have h1 : m'.height = s := height_eq_of_isMaximal_mvPolynomial k s m' inferInstance
  have h2 : m.height = m'.height + _ := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown m' m
  have h3 : (s : ℕ∞) ≤ m.height := by
    rw [h2, h1]; exact le_self_add
  rw [hdim]
  exact_mod_cast h3

theorem ringKrullDim_quotient_radical {A : Type v} [CommRing A] (I : Ideal A) :
    ringKrullDim (A ⧸ I.radical) = ringKrullDim (A ⧸ I) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]

theorem ringKrullDim_quotient_radical_span_add_one (k : Type u) {A : Type v} [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal]
    {f : A} (hf : f ≠ 0) (hfm : f ∈ m) :
    ringKrullDim (A ⧸ (Ideal.span {f}).radical) + 1 = ringKrullDim A := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  rw [ringKrullDim_quotient_radical]
  exact Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hf) (height_eq_ringKrullDim_of_isMaximal k m) hfm

theorem exists_ringKrullDim_eq_natCast (k : Type u) (A : Type v) [Field k] [CommRing A]
    [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] : ∃ n : ℕ, ringKrullDim A = n := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  letI : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨RingHom.Finite.to_isIntegral hfin⟩
  refine ⟨s, ?_⟩
  rw [← ringKrullDim_mvPolynomial_fin k s]
  exact (ringKrullDim_eq_of_isIntegral_of_injective (R := MvPolynomial (Fin s) k) hinj).symm

theorem exists_isMaximal_ne (k : Type u) {A : Type v} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hA : 1 ≤ ringKrullDim A) (m : Ideal A) [hm : m.IsMaximal] :
    ∃ m' : Ideal A, m'.IsMaximal ∧ m' ≠ m := by
  by_contra! h
  haveI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k) (B := A)
  have hjac : (⊥ : Ideal A).jacobson = ⊥ :=
    IsJacobsonRing.out ‹_› Ideal.isRadical_bot_of_noZeroDivisors
  have hle : m ≤ (⊥ : Ideal A).jacobson :=
    le_sInf fun J hJ => le_of_eq (h J hJ.2).symm
  rw [hjac, le_bot_iff] at hle
  subst hle
  have hF : IsField A := (Ring.isField_iff_maximal_bot).mpr hm
  have h0 := ringKrullDim_eq_zero_of_isField hF
  rw [h0] at hA
  exact absurd hA (by decide)

section Main

variable (k : Type u) [Field k] [IsAlgClosed k]

theorem step {A : Type v} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (hA : 2 ≤ ringKrullDim A) (m₀ m₁ : Ideal A) [m₀.IsMaximal] [m₁.IsMaximal] (hne : m₀ ≠ m₁) :
    ∃ P : Ideal A, P.IsPrime ∧ P ≤ m₀ ∧ P ≤ m₁ ∧ ringKrullDim (A ⧸ P) + 1 = ringKrullDim A := by
  obtain ⟨f, hf₀, hf₁, hf, hprime⟩ :=
    Ideal.exists_mem_and_mem_and_radical_span_singleton_isPrime k hA m₀ m₁ hne
  refine ⟨(Ideal.span {f}).radical, hprime, ?_, ?_,
    ringKrullDim_quotient_radical_span_add_one k m₀ hf hf₀⟩
  · exact (Ideal.IsPrime.radical_le_iff inferInstance).mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr hf₀)
  · exact (Ideal.IsPrime.radical_le_iff inferInstance).mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr hf₁)

theorem comap_mk_le {A : Type v} [CommRing A] {P' n : Ideal A} (h : P' ≤ n)
    {Q : Ideal (A ⧸ P')} (hQ : Q ≤ n.map (Ideal.Quotient.mk P')) :
    Q.comap (Ideal.Quotient.mk P') ≤ n := by
  calc Q.comap (Ideal.Quotient.mk P')
      ≤ (n.map (Ideal.Quotient.mk P')).comap (Ideal.Quotient.mk P') := Ideal.comap_mono hQ
    _ = n ⊔ Ideal.comap (Ideal.Quotient.mk P') ⊥ :=
        Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _
    _ = n := by
        refine sup_eq_left.mpr ?_
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
        exact h

theorem ringKrullDim_quotient_comap_mk {A : Type v} [CommRing A] (P' : Ideal A)
    (Q : Ideal (A ⧸ P')) :
    ringKrullDim (A ⧸ Q.comap (Ideal.Quotient.mk P')) = ringKrullDim ((A ⧸ P') ⧸ Q) := by
  let g : A →+* (A ⧸ P') ⧸ Q := (Ideal.Quotient.mk Q).comp (Ideal.Quotient.mk P')
  have hg : Function.Surjective g :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker g = Q.comap (Ideal.Quotient.mk P') := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
  rw [← hker]
  exact ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hg)

theorem main : ∀ (n : ℕ) {A : Type v} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
    ringKrullDim A = n → 1 ≤ n → ∀ (m₀ m₁ : Ideal A) [m₀.IsMaximal] [m₁.IsMaximal],
      ∃ P : Ideal A, P.IsPrime ∧ P ≤ m₀ ∧ P ≤ m₁ ∧ ringKrullDim (A ⧸ P) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ _ _ hdim hn m₀ m₁ _ _
  by_cases h1 : n = 1
  · subst h1
    refine ⟨⊥, Ideal.isPrime_bot, bot_le, bot_le, ?_⟩
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)]
    exact hdim
  have hn2 : 2 ≤ n := by omega
  have hA2 : (2 : WithBot ℕ∞) ≤ ringKrullDim A := by rw [hdim]; exact_mod_cast hn2
  have hA1 : (1 : WithBot ℕ∞) ≤ ringKrullDim A := le_trans (by decide) hA2

  have key : ∀ (n₀ n₁ : Ideal A) [n₀.IsMaximal] [n₁.IsMaximal], n₀ ≠ n₁ →
      ∃ P : Ideal A, P.IsPrime ∧ P ≤ n₀ ∧ P ≤ n₁ ∧ ringKrullDim (A ⧸ P) = 1 := by
    intro n₀ n₁ _ _ hne
    obtain ⟨P', hP', h0, h1', hdimP'⟩ := step k hA2 n₀ n₁ hne
    haveI := hP'

    have hq : ringKrullDim (A ⧸ P') = (n - 1 : ℕ) := by
      obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast k (A ⧸ P')
      rw [hdim, hd] at hdimP'
      have hdn : d + 1 = n := by exact_mod_cast hdimP'
      rw [hd]
      have : d = n - 1 := by omega
      rw [this]
    haveI hM0 : (n₀.map (Ideal.Quotient.mk P')).IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact h0)
    haveI hM1 : (n₁.map (Ideal.Quotient.mk P')).IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact h1')
    obtain ⟨Q, hQ, hQ0, hQ1, hQdim⟩ := ih (n - 1) (by omega) hq (by omega)
      (n₀.map (Ideal.Quotient.mk P')) (n₁.map (Ideal.Quotient.mk P'))
    haveI := hQ
    refine ⟨Q.comap (Ideal.Quotient.mk P'), Ideal.comap_isPrime _ Q, comap_mk_le h0 hQ0,
      comap_mk_le h1' hQ1, ?_⟩
    rw [ringKrullDim_quotient_comap_mk, hQdim]
  by_cases heq : m₀ = m₁
  · subst heq
    obtain ⟨m₂, hm₂, hne⟩ := exists_isMaximal_ne k hA1 m₀
    haveI := hm₂
    obtain ⟨P, hP, hP0, -, hd⟩ := key m₀ m₂ hne.symm
    exact ⟨P, hP, hP0, hP0, hd⟩
  · exact key m₀ m₁ heq

end Main

end BertiniPrimeDimensionOneThroughPoints

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hA : 1 ≤ ringKrullDim A)
    (m₀ m₁ : Ideal A) [m₀.IsMaximal] [m₁.IsMaximal] :
    ∃ P : Ideal A, P.IsPrime ∧ P ≤ m₀ ∧ P ≤ m₁ ∧ ringKrullDim (A ⧸ P) = 1 := by
  obtain ⟨n, hn⟩ := BertiniPrimeDimensionOneThroughPoints.exists_ringKrullDim_eq_natCast k A
  have h1 : 1 ≤ n := by
    rw [hn] at hA
    exact_mod_cast hA
  exact BertiniPrimeDimensionOneThroughPoints.main k n hn h1 m₀ m₁
end S_Ideal_exists_isPrime_le_and_le_and_ringKrullDim_quotient_eq_one
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem Ideal.exists_isPrime_le_and_le_and_ringKrullDim_quotient_eq_one
    (k : Type u) [Field k] [IsAlgClosed k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hA : 1 ≤ ringKrullDim A)
    (m₀ m₁ : Ideal A) [m₀.IsMaximal] [m₁.IsMaximal] :
    ∃ P : Ideal A, P.IsPrime ∧ P ≤ m₀ ∧ P ≤ m₁ ∧ ringKrullDim (A ⧸ P) = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_Ideal_exists_isPrime_le_and_le_and_ringKrullDim_quotient_eq_one.solution
end
