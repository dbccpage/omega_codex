import Gln.AnabelianGeometry.TeichmullerForms.Moduli.BaseChange
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Weierstrass

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.FieldOfModuli
open Rigidity IntermediateField Polynomial MulAction

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem isAlgebraic_of_forall_mem {a : K} (ha : a ∉ Set.range (algebraMap k K))
    (h : ∀ t ∉ Set.range (algebraMap k K), a ∈ k⟮t⟯) : Algebra.IsAlgebraic k K := by
  have algebraic : IsAlgebraic k a := by_contra fun tr => tr <|
    Field.isAlgebraic_of_adjoin_eq_adjoin k K (m := 1) (n := 2) (by decide) <| by
      rw [pow_one, le_antisymm_iff, adjoin_simple_le_iff, adjoin_simple_le_iff]
      exact ⟨h _ fun ⟨c, hc⟩ => tr (.of_pow two_pos (hc ▸ isAlgebraic_algebraMap c)), pow_mem (mem_adjoin_simple_self k a) 2⟩
  refine ⟨fun t => by_contra fun tr => ha ?_⟩
  obtain ⟨p, q, e⟩ := (mem_adjoin_simple_iff k a).1 (h t fun ⟨c, hc⟩ => tr (hc ▸ isAlgebraic_algebraMap c))
  by_cases h₀ : aeval t q = 0
  · exact ⟨0, by simp [e, h₀]⟩
  have := adjoin.finiteDimensional algebraic.isIntegral
  have key : C (AdjoinSimple.gen k a) * q.map (algebraMap k _) = p.map (algebraMap k _) :=
    transcendental_iff_injective.1 (Transcendental.extendScalars k⟮a⟯ tr) (by simpa using (eq_div_iff h₀).1 e)
  refine ⟨p.coeff q.natDegree / q.leadingCoeff, ?_⟩
  rw [map_div₀, div_eq_iff (by rintro h; simp_all)]
  simpa using congr((($key).coeff q.natDegree).1).symm

theorem isGalois_of_isAlgClosed [IsAlgClosed K] [CharZero K] (h : Algebra.IsAlgebraic k K) : IsGalois k K :=
  have : IsAlgClosure k K := ⟨‹_›, h⟩
  have := (algebraMap k K).charZero
  inferInstance

theorem mem_of_forall_algEquiv [IsAlgClosed K] [CharZero K] (L : IntermediateField k K) {a : K}
    (h : ∀ σ : K ≃ₐ[k] K, (∀ x ∈ L, σ x = x) → σ a = a) : a ∈ L := by
  by_contra ha
  obtain ⟨M, le, hM, maximal⟩ := zorn_le_nonempty₀ {M : IntermediateField k K | a ∉ M} (fun s hs chain M hM =>
    ⟨sSup s, fun mem => by
      have : Nonempty s := ⟨⟨M, hM⟩⟩
      rw [sSup_eq_iSup', ← SetLike.mem_coe, coe_iSup_of_directed chain.directed, Set.mem_iUnion] at mem
      exact mem.elim fun M => hs M.2, fun _ => le_sSup⟩) L ha
  replace hM : a ∉ Set.range (algebraMap M K) := fun ⟨c, hc⟩ => hM (hc ▸ c.2)
  have := isGalois_of_isAlgClosed <| isAlgebraic_of_forall_mem hM fun t ht => by_contra fun ha =>
    ht ⟨⟨t, maximal (y := M⟮t⟯.restrictScalars k) ha (fun x hx => M⟮t⟯.algebraMap_mem ⟨x, hx⟩) (mem_adjoin_simple_self M t)⟩, rfl⟩
  exact hM <| (InfiniteGalois.mem_range_algebraMap_iff_fixed a).2 fun σ =>
    h (σ.restrictScalars k) fun x hx => σ.commutes ⟨x, le hx⟩

private theorem smul_eq_iff {Γ R : Type} [Group Γ] [CommRing R] [MulSemiringAction Γ R] {σ : Γ} {q : R[X]} :
    σ • q = q ↔ ∀ a ∈ q.coeffs, σ • a = a := by
  simp only [Polynomial.ext_iff, coeff_smul]
  refine ⟨fun h a ha => (mem_coeffs_iff.1 ha).elim fun n hn => hn.2 ▸ h n, fun h n => ?_⟩
  by_cases h₀ : q.coeff n = 0
  exacts [by simp [h₀], h _ (coeff_mem_coeffs h₀)]

theorem exists_finset_mem_iff (H : Subgroup (K ≃+* K)) (T : Finset K) (hT : ∀ σ : K ≃+* K, (∀ a ∈ T, σ a = a) → σ ∈ H)
    (hH : ∀ a : K, (orbit H a).Finite) : ∃ S : Finset K, ∀ σ, σ ∈ H ↔ ∀ a ∈ S, σ a = a := by
  classical
  let t (i : Fin T.card) : K := T.equivFin.symm i
  have smul (σ : K ≃+* K) : σ • ofFn _ t = ofFn _ (σ ∘ t) := by
    simp [ofFn_eq_sum_monomial, Finset.smul_sum, smul_monomial]
  have : Fintype (orbit H (ofFn _ t)) := Set.Finite.fintype <|
    ((Set.Finite.pi fun i => hH (t i)).image (ofFn _)).subset <|
      Set.range_subset_iff.2 fun σ => ⟨_, fun i _ => mem_orbit _ σ, (smul σ).symm⟩
  let Q : K[X][X] := ∏ r : orbit H (ofFn _ t), (X - C r.1)
  refine ⟨Q.coeffs.biUnion coeffs, fun σ => .trans (b := σ • Q = Q) ⟨fun h => ?_, fun h => ?_⟩ ?_⟩
  · exact Finset.smul_prod'.trans <| Fintype.prod_equiv (toPerm (⟨σ, h⟩ : H)) _ _ fun r => by simp [smul_sub]
  · have root (r) : Q.eval r = 0 ↔ r ∈ orbit H (ofFn _ t) := by simp [Q, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
    obtain ⟨τ, hτ : τ.1 • ofFn _ t = _⟩ := (root (σ • ofFn _ t)).1 <| by
      rw [← h, smul_eval_smul, (root _).2 (mem_orbit_self _), smul_zero]
    rw [smul, smul] at hτ
    refine (mul_mem_cancel_left (inv_mem τ.2)).1 (hT _ fun a ha => τ.1.symm_apply_eq.2 ?_)
    simpa [t] using congrFun (injective_ofFn _ hτ).symm (T.equivFin ⟨a, ha⟩)
  · simp only [smul_eq_iff, Finset.mem_biUnion]
    exact ⟨fun h a ⟨q, hq, ha⟩ => h q hq a ha, fun h q hq a ha => h a ⟨q, hq, ha⟩⟩

theorem exists_natDegree_eq_pow [IsGalois k K] {p : ℕ} [hp : Fact p.Prime]
    (h : ∀ (σ : K ≃ₐ[k] K) a, ∃ n, σ^[p ^ n] a = a) (a : K) : ∃ n, (minpoly k a).natDegree = p ^ n := by
  obtain ⟨L, ha⟩ : ∃ L : FiniteGaloisIntermediateField k K, a ∈ L.toIntermediateField :=
    ⟨_, FiniteGaloisIntermediateField.subset_adjoin k {a} rfl⟩
  let b := Field.powerBasisOfFiniteOfSeparable k L
  obtain ⟨n, hn⟩ := IsPGroup.exists_card_eq (p := p) (G := L ≃ₐ[k] L) <|
    (AlgEquiv.restrictNormalHom_surjective K).forall.2 fun σ => (h σ b.gen).imp fun n hn => by
      rw [← map_pow]
      exact AlgEquiv.coe_toAlgHom_injective <| b.algHom_ext <| Subtype.ext <|
        (AlgEquiv.restrictNormalHom_apply _ _ _).trans (by rwa [AlgEquiv.coe_pow])
  have := minpoly.degree_dvd (IsIntegral.of_finite k (⟨a, ha⟩ : L))
  rw [← IsGalois.card_aut_eq_finrank, hn, minpoly_eq, Nat.dvd_prime_pow hp.out] at this
  exact this.imp fun _ => And.right

variable [IsAlgClosed K] [CharZero K] {g : ℕ} {G : Type} [Group G] (C : GaloisCurve K g G)

def symmetries : Subgroup (K ≃+* K) where
  carrier := {σ | C.MapsTo (σ : K →+* K) C}
  one_mem' := GaloisCurve.MapsTo.refl C
  mul_mem' h h' := GaloisCurve.MapsTo.trans h' h
  inv_mem' := GaloisCurve.MapsTo.symm

variable {C} [Fintype G]

theorem mapsTo_of_presentation {A : Type} [CommRing A] {n : ℕ} (hn : 0 < n) {W : Cover G n A} {η : A →+* K}
    (j : C.Presentation (W.map η)) {σ : K →+* K} (h : ∀ a, σ (η a) = η a) : C.MapsTo σ C := by
  rw [j.mapsTo_iff hn, W.map_map, show σ.comp η = η from RingHom.ext h]
  exact ⟨j⟩

variable [Algebra Qbar K] (hg : 2 ≤ g) (hC : IsGeneric Qbar K C.F g)
include hg hC

theorem isAlgebraic : Algebra.IsAlgebraic (FixedPoints.subfield (symmetries C) K) K := by
  have : Algebra.IsInvariant (FixedPoints.subfield (symmetries C) K) K (symmetries C) := ⟨fun a h => ⟨⟨a, h⟩, rfl⟩⟩
  refine ⟨fun a => by_contra fun tr => ?_⟩
  obtain ⟨δ, hδ⟩ := exists_derivation_eq_one tr
  obtain ⟨f, hf⟩ := Weierstrass.functions_nonempty (k := K) (F := C.F) (by nlinarith [C.genus_eq, Nat.card_pos (α := G)])
  obtain ⟨D, keeps, hD⟩ := Weierstrass.exists_keepsPlaces (Weierstrass.transcendental hf) δ fun c hc => by
    refine derivation_eq_zero_of_isAlgebraic δ (ProfiniteGalois.isIntegral_and_splits (Γ := symmetries C) _ ?_).1.isAlgebraic
    refine (Weierstrass.branchValues_finite K C.F).subset (Set.range_subset_iff.2 fun σ => ?_)
    obtain ⟨ε, hσ, -⟩ := (GaloisCurve.mapsTo_equiv_iff σ.1).1 σ.2
    exact Weierstrass.mapsTo_branchValues (σ := σ.1.toRingHom) (ε := ε.toRingHom) hσ ε.surjective (Set.mem_biUnion hf hc)
  have zero (c) : δ (algebraMap Qbar K c) = 0 := derivation_eq_zero_of_isAlgebraic δ <|
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic c).ringHom_of_comp_eq (Rat.castHom _) (algebraMap Qbar K)
      (RingHom.injective _) (Subsingleton.elim _ _)
  simpa [hD, hδ] using hC.derivation D (by simp [hD, zero]) keeps a

theorem exists_finset : ∃ S : Finset K, ∀ σ : K ≃+* K, C.MapsTo (σ : K →+* K) C ↔ ∀ a ∈ S, σ a = a := by
  have := isAlgebraic hg hC
  obtain ⟨n, W, hW, ⟨j⟩⟩ := C.exists_presentation hg
  obtain ⟨_, W, ⟨T, rfl⟩, rfl⟩ := W.exists_fg ℚ
  refine exists_finset_mem_iff (symmetries C) T (fun σ h => mapsTo_of_presentation hW.choose_spec.1.pos j fun a =>
    AlgHom.adjoin_le_equalizer σ.toRingHom.toRatAlgHom (.id ℚ K) h a.2) fun a => ?_
  obtain ⟨q, h₀, hq⟩ := this.isAlgebraic a
  exact (q.rootSet_finite K).subset <| Set.range_subset_iff.2 fun σ =>
    rootSet_mapsTo (MulSemiringAction.toAlgHom _ K σ) (mem_rootSet.2 ⟨h₀, hq⟩)

end MainClauses.AnabelianReciprocity.Forms.Moduli.FieldOfModuli
