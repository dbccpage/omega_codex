import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.DeterminantalIdealHeight
open ArtinAllFields

def detIdeal {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (M : Set (ι → R)) : Ideal R :=
  Ideal.span {d | ∃ u : ι → ι → R, (∀ i, u i ∈ M) ∧ (Matrix.of u).det = d}

theorem detIdeal_le_iff {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (M : Set (ι → R)) {Q : Ideal R} [Q.IsPrime] :
    detIdeal M ≤ Q ↔ ¬ ∀ L : ι → R, (∀ x ∈ M, dotProduct L x ∈ Q) → ∀ i, L i ∈ Q := by
  constructor
  · intro h hall
    let K := FractionRing (R ⧸ Q)
    let φ : R →+* K := (algebraMap (R ⧸ Q) K).comp (Ideal.Quotient.mk Q)
    have k0 : ∀ x, φ x = 0 ↔ x ∈ Q := fun x => by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ Q) K)
    let M' : Set (ι → K) := (fun x => φ ∘ x) '' M
    by_cases top : Submodule.span K M' = ⊤
    · let B := Module.Basis.ofSpan (le_of_eq top.symm)
      let B' := B.reindex (B.indexEquiv (Pi.basisFun K ι))
      have hm : ∀ i, B' i ∈ M' := fun i => by
        rw [show B' i = B ((B.indexEquiv (Pi.basisFun K ι)).symm i) from B.reindex_apply _ _]
        exact Module.Basis.ofSpan_subset (le_of_eq top.symm) ⟨_, rfl⟩
      choose u hu e using hm
      have z : φ (Matrix.of u).det = 0 := (k0 _).2 (h (Ideal.subset_span ⟨u, hu, rfl⟩))
      have e' : (Matrix.of u).map φ = Matrix.of fun i => B' i := by
        ext i j; exact congrFun (e i) j
      rw [RingHom.map_det, RingHom.mapMatrix_apply, e'] at z
      exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 B'.linearIndependent)).ne_zero z
    · obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 top)
      obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (R ⧸ Q)) Finset.univ fun i => f (Pi.single i 1)
      choose c hc using fun i => hb i (Finset.mem_univ i)
      choose L hL using fun i => Ideal.Quotient.mk_surjective (c i)
      have key : ∀ i, φ (L i) = algebraMap (R ⧸ Q) K b * f (Pi.single i 1) := fun i => by
        change algebraMap (R ⧸ Q) K (Ideal.Quotient.mk Q (L i)) = _
        rw [hL, hc, Algebra.smul_def]
      have b0 : algebraMap (R ⧸ Q) K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
      have all0 : ∀ i, L i ∈ Q := hall L fun x hx => by
        have z : f (φ ∘ x) = 0 := hf (Submodule.subset_span ⟨x, hx, rfl⟩)
        rw [← k0, dotProduct, map_sum]
        calc ∑ i, φ (L i * x i) = algebraMap (R ⧸ Q) K b * ∑ i, φ (x i) • f (Pi.single i 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_mul, key, smul_eq_mul]; ring
          _ = 0 := by
              rw [← show f (φ ∘ x) = ∑ i, φ (x i) • f (Pi.single i 1) by
                conv_lhs => rw [pi_eq_sum_univ' (φ ∘ x), map_sum]
                simp, z, mul_zero]
      refine f0 (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
      have := key i
      rw [(k0 _).2 (all0 i), eq_comm, mul_eq_zero] at this
      simpa using this.resolve_left b0
  · intro h
    refine Ideal.span_le.2 ?_
    rintro d ⟨u, hu, rfl⟩
    by_contra hd
    refine h fun L hL i => ((inferInstance : Q.IsPrime).mem_or_mem (x := (Matrix.of u).det) ?_).resolve_left hd
    have e := congrFun (congrArg (fun A : Matrix ι ι R => A.mulVec L) (Matrix.adjugate_mul (Matrix.of u))) i
    simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at e
    rw [← e]
    exact Q.sum_mem fun j _ => Q.mul_mem_left _ (by simpa [Matrix.mulVec, dotProduct_comm] using hL _ (hu j))

theorem exists_descent {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B] [IsCM A] [IsCM B]
    (f : A →+* B) (hf : Function.Surjective f) {ι : Type} [Fintype ι] (x : ι → A) (hx : ∀ i, f (x i) = 0)
    (hker : ∀ P : Ideal A, P.IsPrime → (∀ i, x i ∈ P) → RingHom.ker f ≤ P) (c : ℕ)
    (big : ∀ P : Ideal B, P.IsPrime → (c : B) ∈ P → (Fintype.card ι : ℕ∞) < (P.comap f).height)
    {q : Ideal A} [q.IsPrime] (hc : (c : A) ∈ q) {R : Ideal B} [R.IsPrime] (le : q ≤ R.comap f) :
    ∃ q' : Ideal B, q'.IsPrime ∧ q' ≤ R ∧ q ≤ q'.comap f ∧ q'.height ≤ q.height := by
  classical
  set r := Fintype.card ι
  have lJ : q ⊔ Ideal.span (Set.range x) ≤ R.comap f :=
    sup_le le (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simp [hx]))
  obtain ⟨Q, hQ, QR⟩ := Ideal.exists_minimalPrimes_le lJ
  have : Q.IsPrime := hQ.1.1
  have xQ : ∀ i, x i ∈ Q := fun i => hQ.1.2 (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
  have qQ : q ≤ Q := le_sup_left.trans hQ.1.2
  have kQ := hker Q inferInstance xQ
  have e : (Q.map f).comap f = Q := by
    rw [Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, sup_eq_left.2 kQ]
  have : (Q.map f).IsPrime := Ideal.map_isPrime_of_surjective hf kQ
  refine ⟨Q.map f, inferInstance, Ideal.map_le_iff_le_comap.2 QR, e.symm ▸ qQ, ?_⟩
  have cB : (c : B) ∈ Q.map f := by simpa using Ideal.mem_map_of_mem f (qQ hc)
  obtain ⟨P, hP, PQ⟩ := Ideal.exists_minimalPrimes_le (show Ideal.span {(c : B)} ≤ Q.map f from
    (Ideal.span_singleton_le_iff_mem _).2 cB)
  have : P.IsPrime := hP.1.1
  have h1 : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (I := Ideal.span {(c : B)}) P hP
  have hr := big P inferInstance (hP.1.2 (Ideal.mem_span_singleton_self _))
  have PQ' : P.comap f ≤ Q := (Ideal.comap_mono PQ).trans e.le
  have cA := IsCM.height_add_height PQ'
  have cB' := IsCM.height_add_height PQ
  have iso : (Q.map (Ideal.Quotient.mk (P.comap f))).height = ((Q.map f).map (Ideal.Quotient.mk P)).height := by
    let g := (Ideal.Quotient.mk P).comp f
    have gs : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hf
    let E := (Ideal.quotEquivOfEq (show P.comap f = RingHom.ker g by
      rw [← RingHom.comap_ker, Ideal.mk_ker])).trans (RingHom.quotientKerEquivOfSurjective gs)
    have comm : (E : _ →+* B ⧸ P).comp (Ideal.Quotient.mk (P.comap f)) = g := RingHom.ext fun a => by
      simp [E, g]
    rw [Ideal.map_map, show (Ideal.Quotient.mk P).comp f = g from rfl, ← comm, ← Ideal.map_map]
    exact (RingEquiv.height_map E _).symm
  have up : Q.height ≤ q.height + r := by
    rw [← IsCM.height_add_height qQ]
    gcongr
    have m : Q.map (Ideal.Quotient.mk q) ∈ (Ideal.span (Set.range (Ideal.Quotient.mk q ∘ x))).minimalPrimes := by
      have := Ideal.minimalPrimes_map_of_surjective (f := Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
        (q ⊔ Ideal.span (Set.range x))
      rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp, Ideal.mk_ker,
        sup_eq_left.2 (le_sup_left (a := q))] at this
      rw [this]
      exact ⟨Q, hQ, rfl⟩
    refine (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ _ m).trans ?_
    refine (Cardinal.toENat.monotone' ((Submodule.spanRank_span_le_card _).trans ?_)).trans (Cardinal.toENat_nat r).le
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Finset.coe_sort_coe, Cardinal.mk_coe_finset]
    exact_mod_cast Finset.card_image_le
  refine (ENat.add_le_add_iff_right (ENat.natCast_ne_top r)).1 (le_trans ?_ up)
  rw [← cA, ← cB', iso]
  calc P.height + ((Q.map f).map (Ideal.Quotient.mk P)).height + r
      ≤ 1 + ((Q.map f).map (Ideal.Quotient.mk P)).height + r := by gcongr
    _ = ((r : ℕ∞) + 1) + ((Q.map f).map (Ideal.Quotient.mk P)).height := by ring
    _ ≤ _ := by gcongr; exact Order.add_one_le_of_lt hr

end ArtinAllFieldsProofs.DeterminantalIdealHeight
