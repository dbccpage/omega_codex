import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
namespace ArtinSoluble.G.Gauge
open Matrix Charts IsLocalRing Polynomial TensorProduct
variable {σ ι R R' K K' Ω : Type} [CommRing R] [CommRing R'] [Field K] [Field K'] [Field Ω]

theorem map_aeval (f : R →+* R') (x : σ → R) (P : MvPolynomial σ ℤ) :
    f (MvPolynomial.aeval x P) = MvPolynomial.aeval (fun s => f (x s)) P := MvPolynomial.comp_aeval_apply _ f.toIntAlgHom P

theorem spec_map (f : R →+* R') (x : σ → R) : Spec x fun s => f (x s) := Spec.of_hom (.id R) f (by simp) x

theorem spec_inj {f : R →+* R'} (hf : Function.Injective f) (x : σ → R) : Spec (fun s => f (x s)) x :=
  Spec.of_hom f (.id R) (fun _ => (map_eq_zero_iff f hf).1) x

theorem exists_place {x : σ → K} {x' : σ → K'} (h : Spec x x') :
    ∃ (V : ValuationSubring K) (Ω : Type) (_ : Field Ω) (j : K' →+* Ω) (f : V →+* Ω) (y : σ → V),
      IsLocalHom f ∧ (∀ s, algebraMap V K (y s) = x s) ∧ ∀ s, f (y s) = j (x' s) := by
  obtain ⟨A, _, i, f, y, -, hu, h1, h2⟩ := h.exists_hom
  have : IsLocalHom f := ⟨fun a ha => hu a ha.ne_zero⟩
  have := f.domain_isLocalRing
  obtain ⟨V, hV, hl⟩ := IsLocalRing.exists_factor_valuationRing i
  let g : A →+* V := i.codRestrict V hV
  have : IsLocalHom g := hl
  have amalg : ∀ (k L L' : Type) [Field k] [Field L] [Field L'] (a : k →+* L) (b : k →+* L'),
      ∃ (Ω : Type) (_ : Field Ω) (u : L →+* Ω) (v : L' →+* Ω), ∀ z, u (a z) = v (b z) := by
    intro k L L' _ _ _ a b
    algebraize [a, b]
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (L ⊗[k] L')
    exact ⟨_, Ideal.Quotient.field m, (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom,
      (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom, fun z =>
      congrArg (Ideal.Quotient.mk m) (Algebra.TensorProduct.includeRight.commutes z).symm⟩
  obtain ⟨Ω, _, u, j, e⟩ := amalg _ _ _ (ResidueField.map g) (ResidueField.lift f)
  exact ⟨V, Ω, _, j, u.comp (residue V), fun s => g (y s), inferInstance, h1, fun s => h2 s ▸ e (residue A (y s))⟩

theorem exists_comp (V : ValuationSubring K) (f : V →+* K') [IsLocalHom f] (V' : ValuationSubring K') :
    ∃ (W : ValuationSubring K) (i : W →+* V) (g : W →+* V'), IsLocalHom g ∧ (∀ w, (i w : K) = w) ∧
      ∀ (v : V) (v' : V'), f v = v' → ∃ w, i w = v ∧ g w = v' := by
  have key : ∀ v : V, f v ≠ 0 → (f v)⁻¹ ∈ V' → (v : K)⁻¹ ∈ (V'.toSubring.comap f).map V.subtype := fun v h0 h => by
    obtain ⟨u, rfl⟩ := isUnit_of_map_unit f v h0.isUnit
    exact ⟨↑u⁻¹, by simpa using h, map_units_inv V.subtype u⟩
  have tot : ∀ v : V, ↑v ∈ (V'.toSubring.comap f).map V.subtype ∨ (v : K)⁻¹ ∈ (V'.toSubring.comap f).map V.subtype := fun v =>
    (em (f v ∈ V')).imp (fun a => ⟨v, a, rfl⟩) fun a => key v (fun e => a (e ▸ zero_mem _)) ((V'.mem_or_inv_mem _).resolve_left a)
  let W : ValuationSubring K := .ofSubring ((V'.toSubring.comap f).map V.subtype) fun x =>
    (V.mem_or_inv_mem x).elim (fun a => tot ⟨x, a⟩) fun a => by simpa only [inv_inv] using (tot ⟨_, a⟩).symm
  let i : W →+* V := W.inclusion V (by rintro _ ⟨v, -, rfl⟩; exact v.2)
  let g : W →+* V' := (f.comp i).codRestrict V' (by rintro ⟨_, v, a, rfl⟩; exact a)
  refine ⟨W, i, g, ⟨fun w hw => ?_⟩, fun _ => rfl, fun v v' e => ⟨⟨v, v, show f v ∈ V' from e ▸ v'.2, rfl⟩, rfl, Subtype.ext e⟩⟩
  obtain ⟨z, hz⟩ := hw.exists_right_inv
  have e : f (i w) * z = 1 := congrArg Subtype.val hz
  have h0 : w ≠ 0 := by rintro rfl; simp at e
  exact isUnit_iff_exists_inv.2 ⟨⟨(w : K)⁻¹, key (i w) (left_ne_zero_of_mul_eq_one e) (inv_eq_of_mul_eq_one_right e ▸ z.2)⟩,
    Subtype.ext (mul_inv_cancel₀ (by simpa using h0))⟩

variable (K) in
theorem exists_big : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Uncountable L), Nonempty (K →+* L) := by
  have : ∀ (A : Type) [CommRing A] [IsDomain A] [Uncountable A], (K →+* A) →
      ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Uncountable L), Nonempty (K →+* L) := fun A _ _ _ f =>
    ⟨AlgebraicClosure (FractionRing A), inferInstance, inferInstance,
      ((algebraMap (FractionRing A) _).injective.comp (IsFractionRing.injective A _)).uncountable, ⟨(algebraMap A _).comp f⟩⟩
  have _ := (MvPolynomial.X_injective (σ := ℝ) (R := K)).uncountable
  exact this (MvPolynomial ℝ K) MvPolynomial.C

section
variable (K) [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
include K

theorem splits {P : R[X]} (hP : P.Monic) : P.Splits :=
  .of_splits_map_of_injective (IsFractionRing.injective R K) (IsAlgClosed.splits _) fun a ha =>
    IsIntegrallyClosed.isIntegral_iff.1 ⟨P, hP, by rw [← eval_map]; exact isRoot_of_mem_roots ha⟩

variable (R) in
theorem infinite_residue : Infinite (ResidueField R) := by
  have : IsAlgClosed (ResidueField R) := .of_exists_root _ fun P hP hi => by
    obtain ⟨Q, rfl, -, hQ⟩ := lifts_and_degree_eq_and_monic (map_surjective (residue R) residue_surjective P) hP
    exact ((splits K hQ).map _).exists_eval_eq_zero (degree_pos_of_irreducible hi).ne'
  infer_instance

theorem exists_root (f : R →+* Ω) {n : ℕ} (hn : n ≠ 0) (v : Rˣ) (hv : f v = 1) : ∃ u : Rˣ, u ^ n = v ∧ f u = 1 := by
  have hP := monic_X_pow_sub_C (v : R) hn
  have := congrArg f ((splits K hP).eval_eq_prod_roots_of_monic hP 1)
  rw [show f (eval 1 (X ^ n - C (v : R))) = 0 by simp [hv], map_multiset_prod, eq_comm, Multiset.prod_eq_zero_iff,
    Multiset.map_map] at this
  obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 this
  have hx : x ^ n = v := by simpa [sub_eq_zero] using isRoot_of_mem_roots hx
  exact ⟨v.ofPow x hn hx, Units.ext hx, (by simpa [sub_eq_zero] using e : 1 = f x).symm⟩

end

abbrev pmap (f : R →+* R') (G : Pair ι R) : Pair ι R' := fun e => (G e).map f

def pairOfEntries (y : Bool × ι × ι → R) : Pair ι R := fun e => of fun a b => y (e, a, b)

theorem pmap_pairOfEntries {f : R →+* R'} {y} {G : Pair ι R'} (h : ∀ s, f (y s) = ents G s) : pmap f (pairOfEntries y) = G := by
  ext e a b; exact h (e, a, b)

theorem diff_pmap (f : R →+* R') (G : Pair ι R) : diff (pmap f G) = (diff G).map f := by ext; simp [diff]

theorem exists_pmap {G : Pair ι R} {H : Pair ι R'} (s : Spec (ents G) (ents H)) :
    ∃ (A : Type) (_ : CommRing A) (i : A →+* R) (f : A →+* R') (P : Pair ι A),
      (∀ a, i a = 0 → f a = 0) ∧ (∀ e a b, i (P e a b) = G e a b) ∧ ∀ e a b, f (P e a b) = H e a b :=
  ⟨MvPolynomial (Bool × ι × ι) ℤ, inferInstance, (MvPolynomial.aeval (ents G)).toRingHom, (MvPolynomial.aeval (ents H)).toRingHom,
    pairOfEntries .X, s, by simp [pairOfEntries, ents], by simp [pairOfEntries, ents]⟩

variable [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem polys_pmap (f : R →+* R') (G : Pair ι R) : polys (pmap f G) = fun x => f (polys G x) :=
  funext fun _ => principalMinor_map₂ f _ _

theorem inC_map {a : Bool × Finset ι → R} (h : InC r a) (f : R →+* R') : InC r fun x => f (a x) :=
  fun P hP => spec_map f a P (h P hP)

theorem exists_pair_spec_polys_of_inC {a : Bool × Finset ι → K} (h : InC r a) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (G : Pair ι k), (diff G).rank ≤ r ∧ Spec (polys G) a := by
  obtain ⟨A, _, U, univ⟩ : ∃ (A : Type) (_ : CommRing A) (U : Pair ι A), ∀ (k : Type) [Field k] (G : Pair ι k), ∃ f : A →+* k, pmap f U = G :=
    ⟨MvPolynomial (Bool × ι × ι) ℤ, inferInstance, pairOfEntries .X, fun k _ G => ⟨(MvPolynomial.aeval (ents G)).toRingHom, pmap_pairOfEntries (by simp)⟩⟩
  let I := Ideal.span (Set.range fun t : (Fin (r + 1) → ι) × _ => ((diff U).submatrix t.1 t.2).det)
  have hI : ∀ (k : Type) [Field k] (f : A →+* k), (diff (pmap f U)).rank ≤ r ↔ I ≤ RingHom.ker f := fun k _ f => by
    rw [← not_lt, ← Nat.add_one_le_iff, le_rank_iff, diff_pmap]
    simp [I, Ideal.span_le, Set.range_subset_iff, RingHom.map_det, submatrix_map]
  have := RingHom.ker_isPrime (MvPolynomial.aeval (R := ℤ) a)
  obtain ⟨P, hP, hle, hd⟩ := I.exists_le_prime_disjoint
    ((RingHom.ker (MvPolynomial.aeval (R := ℤ) a)).primeCompl.map (MvPolynomial.aeval (R := ℤ) (polys U))) (by
      rw [Set.disjoint_right]
      rintro _ ⟨Q, hQ, rfl⟩ m
      refine hQ (h Q fun k _ G hr => ?_)
      obtain ⟨f, rfl⟩ := univ k G
      rw [polys_pmap, ← map_aeval]; exact (hI k f).1 hr m)
  obtain ⟨k, _, _, -, ⟨j⟩⟩ := exists_big P.ResidueField
  have hk : RingHom.ker (j.comp (algebraMap A _)) = P := by ext; simp
  refine ⟨k, _, ‹_›, _, (hI k _).2 (hle.trans hk.ge), fun Q hQ => by_contra fun n => ?_⟩
  rw [polys_pmap, ← map_aeval] at hQ
  exact Set.disjoint_left.1 hd (hk.le hQ) ⟨Q, n, rfl⟩

theorem exists_down [IsAlgClosed K] (j : K →+* Ω) {a : Bool × Finset ι → K} {G : Pair ι Ω} (h : ∀ x, polys G x = j (a x)) :
    ∃ G' : Pair ι K, polys G' = a ∧ (diff G').rank ≤ (diff G).rank := by
  let _ := j.toAlgebra
  have null : ∀ (A : Type) [CommRing A] [Nontrivial A] [Algebra K A] [Algebra.FiniteType K A], Nonempty (A →ₐ[K] K) := fun A _ _ _ _ => by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal A
    let _ := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
    exact ⟨(IsAlgClosed.lift (S := A ⧸ m)).comp (Ideal.Quotient.mkₐ K m)⟩
  let A := Algebra.adjoin K (Set.range (ents G))
  have : Algebra.FiniteType K A := .adjoin_of_finite (Set.finite_range _)
  obtain ⟨φ⟩ := null A
  let P : Pair ι A := pairOfEntries fun s => ⟨ents G s, Algebra.subset_adjoin ⟨s, rfl⟩⟩
  refine ⟨pmap φ.toRingHom P, funext fun x => ?_,
    Spec.rank_le ((spec_inj (f := A.val.toRingHom) Subtype.val_injective (ents P)).trans (spec_map φ.toRingHom _))⟩
  have : polys P x = algebraMap K A (a x) := Subtype.ext ((congrFun (polys_pmap A.val.toRingHom P) x).symm.trans (h x))
  simp [polys_pmap, this]

end ArtinSoluble.G.Gauge
