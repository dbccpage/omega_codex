import Gln.ArtinConjecture.AllFields.GaloisPoints.NormalityAndFlatness
import Gln.ForMathlib.Compatibility.MemLp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YThin2
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module ArtinAllFields ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
  {R R' : Type} [CommRing R] [CommRing R']

theorem map_eq_map_iff (f : R →+* R') (A B : Mat n R) : A.map f = B.map f ↔ ∀ i l, f ((A - B) i l) = 0 := by
  simp [← Matrix.ext_iff, sub_eq_zero]

theorem map_eq_one_iff (f : R →+* R') (A : Mat n R) : A.map f = 1 ↔ ∀ i l, f ((A - 1) i l) = 0 := by
  rw [← map_eq_map_iff, Matrix.map_one f (map_zero f) (map_one f)]

section flagged
variable {A : Type} [CommRing A] [Algebra A R] {P : GPt F n R}

def xHom (h : IsFlagged S A P) : F.G →* Ot P.t where
  toFun g := Ot.of P.t (P.x g).y
  map_one' := by simp [h.one]
  map_mul' g g' := by simp [h.mul]

theorem exists_conj (h : IsFlagged S A P) (v : F.Prime) :
    ∃ φ : F.G →* Ot P.t, (∀ g, φ g = Ot.of P.t (P.loc v g).y) ∧ ∀ g, φ g = 1 → (P.x g).y = 1 := by
  have a := congrArg (fun x => Ot.of P.t x.y) ((h.uni v).uinv P.t).2.1
  have c := congrArg (fun x => Ot.of P.t x.y) ((h.uni v).uinv P.t).2.2
  simp only [groupMul_y_eq_algebraMul, Ot.of_algebraMul, El.one_y, Ot.of_one] at a c
  refine ⟨{ toFun := fun g => Ot.of P.t (uinv P.t (P.k v)) * xHom h g * Ot.of P.t (P.k v), map_one' := ?_, map_mul' := fun g g' => ?_ },
    fun g => ?_, fun g e => ?_⟩
  · rw [map_one, mul_one, a]
  · simp only [map_mul, mul_assoc]
    rw [← mul_assoc (Ot.of P.t (P.k v)) (Ot.of P.t (uinv P.t (P.k v))), c, one_mul]
  · simp [GPt.loc, unipotentConj, xHom]
  · apply (Ot.of P.t).injective
    calc Ot.of P.t (P.x g).y = xHom h g := rfl
      _ = Ot.of P.t (P.k v) * (Ot.of P.t (uinv P.t (P.k v)) * xHom h g * Ot.of P.t (P.k v)) * Ot.of P.t (uinv P.t (P.k v)) := by
        simp only [mul_assoc, c, mul_one]
        rw [← mul_assoc (Ot.of P.t (P.k v)) (Ot.of P.t (uinv P.t (P.k v))), c, one_mul]
      _ = _ := by simp only [MonoidHom.coe_mk, OneHom.coe_mk] at e; rw [e, mul_one, c, Ot.of_one]

theorem x_eq_one (h : IsFlagged S A P) (v : F.Prime) {g : F.G} (e : (P.loc v g).y = 1) : (P.x g).y = 1 :=
  let ⟨φ, hφ, hx⟩ := exists_conj h v
  hx g (by rw [hφ, e, Ot.of_one])

theorem loc_eq_one (h : IsFlagged S A P) (v : F.Prime) {g : F.G} (e : (P.x g).y = 1) : (P.loc v g).y = 1 := by
  have a := congrArg El.y ((h.uni v).uinv P.t).2.1
  simp only [groupMul_y_eq_algebraMul, El.one_y] at a
  simp [GPt.loc, unipotentConj, e, a]

theorem x_div_eq_one (h : IsFlagged S A P) (v : F.Prime) {g g' : F.G} (e : (P.loc v g).y = (P.loc v g').y) :
    (P.x (g * g'⁻¹)).y = 1 := by
  obtain ⟨φ, hφ, hx⟩ := exists_conj h v
  apply hx
  rw [map_mul, hφ g, e, ← hφ g', ← map_mul, mul_inv_cancel, map_one]

theorem loc_list_prod (h : IsFlagged S A P) {v : F.Prime} (hv : Wild v) : ∀ l : List F.G, (∀ g ∈ l, g ∈ Dec v) →
    (P.loc v l.prod).y = (l.map fun g => (P.loc v g).y).prod := by
  intro l
  induction l with
  | nil =>
    intro _
    rw [List.prod_nil, List.map_nil, List.prod_nil]
    exact loc_eq_one h v (by rw [h.one]; rfl)
  | cons g l ih =>
    intro hl
    obtain ⟨φ, hφ, -⟩ := exists_conj h v
    have hl' : ∀ g ∈ l, g ∈ Dec v := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have e : (P.loc v (g * l.prod)).y = triangularAlgebraMul P.t (P.loc v g).y (P.loc v l.prod).y := by
      apply (Ot.of P.t).injective
      rw [Ot.of_algebraMul, ← hφ, ← hφ, ← hφ, map_mul]
    rw [List.prod_cons, List.map_cons, List.prod_cons, e,
      triangularAlgebraMul_eq_mul_of_triangular P.t (h.tri v hv g (hl g (List.mem_cons_self ..))) (h.tri v hv _ (list_prod_mem hl')), ih hl']

end flagged

theorem isFlagged_map_universalPoint {R : Type} [CommRing R] [Algebra (Y n b S) R] :
    IsFlagged S (Y n b S) ((upt n b S).map (algebraMap (Y n b S) R)) :=
  ((isLocPt_universalPoint n b S).toIsPt.map (.id _) le_rfl (algebraMap (Y n b S) R) fun _ => rfl).toIsFlagged

theorem loc_sub_one_mem (v : F.Prime) (g : F.G) (i l : Fin (n + 1)) :
    (((upt n b S).loc v g).y - 1) i l ∈ maximalIdeal (Y n b S) := by
  set φ := algebraMap (Y n b S) (Y n b S ⧸ maximalIdeal (Y n b S)) with hφ
  have hk (a : Y n b S) : φ a = 0 ↔ a ∈ maximalIdeal (Y n b S) := Ideal.Quotient.eq_zero_iff_mem
  have hx : (((upt n b S).map φ).x g).y = 1 := (map_eq_one_iff φ _).2 fun i l => (hk _).2 (by
    have := (isLocPt_universalPoint n b S).mem (.y g i l)
    simpa [GPt.coord, Frame.o, Matrix.sub_apply] using this)
  have := loc_eq_one (hφ ▸ isFlagged_map_universalPoint) v hx
  rw [GPt.loc_map, El.map_y, map_eq_one_iff] at this
  exact (hk _).1 (this i l)

theorem dies_mul_inv_le {K : Ideal (Y n b S)} {v : F.Prime} {g g' : F.G}
    (e : ∀ i l, (((upt n b S).loc v g).y - ((upt n b S).loc v g').y) i l ∈ K) : (upt n b S).trivialityIdeal (g * g'⁻¹) ≤ K := by
  set φ := algebraMap (Y n b S) (Y n b S ⧸ K) with hφ
  have hk (a : Y n b S) : φ a = 0 ↔ a ∈ K := Ideal.Quotient.eq_zero_iff_mem
  have hl : (((upt n b S).map φ).loc v g).y = (((upt n b S).map φ).loc v g').y := by
    rw [GPt.loc_map, GPt.loc_map, El.map_y, El.map_y, map_eq_map_iff]
    exact fun i l => (hk _).2 (e i l)
  have := x_div_eq_one (hφ ▸ isFlagged_map_universalPoint) v hl
  refine Ideal.span_le.2 ?_
  rintro _ ⟨i, l, rfl⟩
  exact (hk _).1 ((map_eq_one_iff φ _).1 this i l)

theorem pt_x_eq_one (z : Point (Y n b S)) {v : F.Prime} {g : F.G}
    (e : ∀ i l, (((upt n b S).loc v g).y - 1) i l ∈ z.ker) : (z.pt.x g).y = 1 := by
  refine x_eq_one (Point.isPt z).toIsFlagged v ?_
  rw [Point.pt, GPt.loc_map, El.map_y, map_eq_one_iff]
  exact e

omit [Fact p.Prime] in
theorem resFin_quotient [IsCNL R] [ResFin p R] (I : Ideal R) [Nontrivial (R ⧸ I)] : ResFin p (R ⧸ I) := by
  have := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hj : Ring.jacobson R ≤ (Ring.jacobson (R ⧸ I)).comap (Ideal.Quotient.mk I) := by
    rw [ringJacobson_eq_maximalIdeal, ringJacobson_eq_maximalIdeal]
    exact ((local_hom_TFAE (Ideal.Quotient.mk I)).out 1 4 rfl rfl).1 inferInstance
  refine ⟨?_, fun h => ResFin.p_mem p R (IsUnit.of_map (Ideal.Quotient.mk I) _ (by rwa [map_natCast]))⟩
  have := ResFin.finite p R
  refine Finite.of_surjective (Ideal.quotientMap (Ring.jacobson (R ⧸ I)) (Ideal.Quotient.mk I) hj) ?_
  exact Ideal.quotientMap_surjective Ideal.Quotient.mk_surjective

theorem count {A : Set (Place p)} (h : F.IsBase (n + 1) A) (hc : Clean n b S) (c : Finset (Option (Fin n)))
    (B : ∀ v : F.Prime, Wild v → LocBasis v) (hd : ∀ v : F.Prime, Wild v → (n + 1) * (n + 2) ≤ v.place.locDeg F.G)
    (z : Point (Y n b S)) (hI : face p (upt n b S).t c ≤ z.ker) (hp : (p : Y n b S) ∈ z.ker)
    (e : ∀ v (w : Wild v) (a : Fin ((n + 1) * (n + 2) + 1)) i l,
      (((upt n b S).loc v ((B v w).g (Fin.castLE (Nat.succ_le_succ (hd v w)) a))).y - 1) i l ∈ z.ker)
    (z0 : Point (Y n b S)) (hz0 : z0.ker = face p (upt n b S).t (insert none c)) :
    2 * z.dim + (wildLev F).primes.card * ((n + 1) * (n + 2) + 1) * ((n + 1) * (n + 2)) ≤ 2 * z0.dim := by
  classical
  have hd0 := hc.nice.dim_eq (insert none c) (z := z0) (by simpa using hz0)
  set J := Finset.univ.filter fun j : Fin n => some j ∉ c with hJ
  have hm : J.card + (insert none c).card = n + 1 := by
    have e1 : (insert none c)ᶜ = J.map Function.Embedding.some := by
      ext (_ | j) <;> simp [J]
    have e2 := Finset.card_add_card_compl (insert none c)
    rw [e1, Finset.card_map, Fintype.card_option, Fintype.card_fin] at e2
    omega
  obtain ⟨y, le, ht, ed⟩ := z.exists_cut (J.image (upt n b S).t) (by
    simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ j - rfl
    exact I0_le_max (Ideal.subset_span (.inr ⟨j, rfl⟩)))
  have hJc : (J.image (upt n b S).t).card ≤ J.card := Finset.card_image_le
  have h0 : I0 n b S ≤ y.ker := by
    refine Ideal.span_le.2 (Set.insert_subset (le hp) (Set.range_subset_iff.2 fun j => ?_))
    by_cases a : some j ∈ c
    · exact le (hI (Ideal.subset_span ⟨some j, a, rfl⟩))
    · exact ht _ (Finset.mem_image_of_mem _ (by simp [J, a]))
  rcases hc.free y (le hp) with f | f
  · have := f.thin hc.toOk h0 (r := (n + 1) * (n + 2) + 1) le_rfl fun v w => by
      refine ⟨B v w, Finset.univ.map (Fin.castLEEmb (Nat.succ_le_succ (hd v w))), by simp, ?_⟩
      simp only [Finset.mem_map, Finset.mem_univ, true_and, forall_exists_index]
      rintro _ a rfl
      exact pt_x_eq_one y fun i l => le (e v w a i l)
    omega
  · have hl := (NonSpan.d_large h).2
    have q : ((n + 1) * (n + 2) + 1) * ((n + 1) * (n + 2)) ≤ 6 * (n + 1) ^ 4 := by
      have a : (n + 1) * (n + 2) ≤ 2 * (n + 1) ^ 2 := by nlinarith
      have c : (n + 1) * (n + 2) + 1 ≤ 3 * (n + 1) ^ 2 := by nlinarith
      calc _ ≤ (3 * (n + 1) ^ 2) * (2 * (n + 1) ^ 2) := Nat.mul_le_mul c a
        _ = _ := by ring
    have q' := Nat.mul_le_mul_left (wildLev F).primes.card q
    rw [← mul_assoc] at q'
    have : (wildLev F).primes.card * (6 * (n + 1) ^ 4) = 6 * ((wildLev F).primes.card * (n + 1) ^ 4) := by ring
    omega

theorem chevalley_quot [IsCNL R] (I : Ideal R) (hI : I ≠ ⊤) {ι : Type} (J : ι → Ideal R) (hd : Directed (· ≥ ·) J)
    (h : ∀ f, (∀ i, f ∈ I ⊔ J i) → f ∈ I) (j : ℕ) : ∃ i, J i ≤ I ⊔ maximalIdeal R ^ j := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨i, hi⟩ := chevalley (fun i => (J i).map (Ideal.Quotient.mk I))
    (fun a b => (hd a b).imp fun _ h => ⟨Ideal.map_mono h.1, Ideal.map_mono h.2⟩) (eq_bot_iff.2 fun x hx => by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.2 (h f fun i => by
        rw [sup_comm]
        exact Ideal.mem_quotient_iff_mem_sup.1 (Ideal.mem_iInf.1 hx i))) j
  refine ⟨i, fun x hx => ?_⟩
  have hx' := hi (Ideal.mem_map_of_mem _ hx)
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, ← Ideal.map_pow,
    Ideal.mem_quotient_iff_mem_sup, sup_comm] at hx'
  exact hx'

theorem sigma_eq {g h : F.G} (e : F.ε g = F.ε h) : F.σ g = F.σ h := by
  simp only [Fld.σ, Fld.dε, e]

end ArtinAllFieldsProofs.YThin2
