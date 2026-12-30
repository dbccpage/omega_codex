import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerDescent.KummerInvariance
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FrobeniusIterationDescent
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E]

theorem constant_mem_specialFibreRing (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) (ψ : SpecialFibreComponents E) {ζ : Fl p} (hζ : BreuilKisin.FreenessAndGeneration.kk 𝒦 ζ) : ζ ∈ X.S := by
  obtain ⟨w, hw, e⟩ := (BreuilKisin.FreenessAndGeneration.ex_iff (K := 𝒦) X.u1 (x := ζ)).2 (by simpa using BreuilKisin.FreenessAndGeneration.ex_mono (K := 𝒦) (v := X.u) hζ 0)
  have hm : (1 : OE E) ⊗ₜ[ℤ_[p]] w ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u := Submodule.subset_span ⟨w, hw, rfl⟩
  have := X.redS ψ _ hm
  have e2 : red ψ ((1 : OE E) ⊗ₜ[ℤ_[p]] w) = ζ := by
    unfold red
    rw [Algebra.TensorProduct.productMap_apply_tmul]
    change ψ 1 * c0 w = ζ
    rw [map_one, one_mul, e]
  rwa [e2] at this

def itC {J : Type} (prev : J → J) (A : J → Matrix (Fin n) (Fin n) (Fl p)) : ℕ → J → Matrix (Fin n) (Fin n) (Fl p)
  | 0 => fun _ => 1
  | k + 1 => fun j => A j * (itC prev A k (prev j)).map (frobenius (Fl p) p)

theorem iteratedFrobeniusProd_mem {J : Type} (prev : J → J) (A : J → Matrix (Fin n) (Fin n) (Fl p)) (T : Subring (Fl p))
    (hA : ∀ j a b, A j a b ∈ T) (k : ℕ) : ∀ j a b, itC prev A k j a b ∈ T := by
  induction k with
  | zero => intro j a b; simp only [itC, Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  | succ k ih =>
    intro j a b
    simp only [itC, Matrix.mul_apply, Matrix.map_apply, frobenius_def]
    exact T.sum_mem fun l _ => mul_mem (hA j a l) (pow_mem (ih _ l b) p)

theorem mul_iteratedFrobeniusProd {J : Type} (prev : J → J) (A z : J → Matrix (Fin n) (Fin n) (Fl p))
    (rel : ∀ j, (z (prev j)).map (frobenius (Fl p) p) = z j * A j) (k : ℕ) :
    ∀ j, z j * itC prev A k j = (z (prev^[k] j)).map (iterateFrobenius (Fl p) p k) := by
  induction k with
  | zero => intro j; ext a b; simp [itC]
  | succ k ih =>
    intro j
    simp only [itC]
    rw [← mul_assoc, ← rel j, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
      RingHom.mapMatrix_apply, ih (prev j), Function.iterate_succ_apply]
    ext a b
    simp [iterateFrobenius_def, frobenius_def, pow_succ, pow_mul]

theorem le_norm_det_iteratedFrobeniusProd {J : Type} (prev : J → J) (A : J → Matrix (Fin n) (Fin n) (Fl p)) (δ : ℝ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    (hA : ∀ j, δ ≤ nF (A j).det) (k : ℕ) : ∀ j, δ ^ p ^ k ≤ nF (itC prev A k j).det := by
  have hp := (Fact.out : p.Prime).one_lt
  have key : ∀ k, ∃ e : ℕ, e < p ^ k ∧ ∀ j, δ ^ e ≤ nF (itC prev A k j).det := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp, fun j => by simp [itC, tiltNorm_one₃]⟩
    | succ k ih =>
      obtain ⟨e, he, h⟩ := ih
      refine ⟨p * e + 1, ?_, fun j => ?_⟩
      · rw [pow_succ]
        nlinarith
      · simp only [itC]
        rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, frobenius_def, tiltNorm_mul₂, tiltNorm_pow₃]
        have h1 : (δ ^ e) ^ p ≤ nF (itC prev A k (prev j)).det ^ p := pow_le_pow_left₀ (pow_nonneg δ0 _) (h (prev j)) p
        calc δ ^ (p * e + 1) = δ * (δ ^ e) ^ p := by ring
          _ ≤ nF (A j).det * nF (itC prev A k (prev j)).det ^ p :=
            mul_le_mul (hA j) h1 (pow_nonneg (pow_nonneg δ0 _) p) (δ0.trans (hA j))
  intro j
  obtain ⟨e, he, h⟩ := key k
  exact (pow_le_pow_of_le_one δ0 δ1 he.le).trans (h j)

theorem approx_pow (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) (ψ0 : SpecialFibreComponents E) (hun : BreuilKisin.Un 𝒦 X.u) (y : Fl p)
    (hy : ∀ g ∈ 𝒦.fixingSubgroup, σF g X.u = X.u → σF g y = y) (c : ℕ) :
    ∃ m, ∀ k, m ≤ k → ∃ s ∈ X.S, X.u ^ p ^ (c + k) ∣ y ^ p ^ k - s := by
  obtain ⟨m, hm⟩ := BreuilKisin.FreenessAndGeneration.approx hun (y := rt c y) fun g hg gu => by rw [← rt_galois_comm, hy g hg gu]
  refine ⟨m, fun k hk => ?_⟩
  obtain ⟨r, hr, hd⟩ := hm (X.S.comap (iterateFrobenius (Fl p) p (c + k)))
    (fun ζ hζ => by
      rw [Subring.mem_comap, iterateFrobenius_def]
      exact pow_mem (constant_mem_specialFibreRing X ψ0 hζ) _)
    (by
      rw [Subring.mem_comap, iterateFrobenius_def]
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (hk.trans (Nat.le_add_left k c))
      rw [ht, pow_add, pow_mul, tiltRoot_pow₂]
      exact pow_mem X.uS _)
  rw [Subring.mem_comap, iterateFrobenius_def] at hr
  refine ⟨r ^ p ^ (c + k), hr, ?_⟩
  have := pow_dvd_pow_of_dvd hd (p ^ (c + k))
  rw [sub_pow_char_pow] at this
  have e1 : rt c y ^ p ^ (c + k) = y ^ p ^ k := by rw [pow_add, pow_mul, tiltRoot_pow₂]
  rwa [e1] at this

theorem div_step (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) (d s z : Fl p) (hd : d ∈ X.S) (hd0 : d ≠ 0) (hs : s ∈ X.S)
    (v e : ℕ) (hv : nF X.u ^ v ≤ nF d) (hve : v ≤ e) (h : X.u ^ e ∣ d * z - s) :
    ∃ s' ∈ X.S, X.u ^ (e - v) ∣ z - s' := by
  have := X.isDiscreteValuationRing₈
  have hu0 : 0 < nF X.u := tiltNorm_pos X.u0
  obtain ⟨t, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (x := (⟨d, hd⟩ : X.S)) (fun e0 => hd0 (congrArg Subtype.val e0)) X.unifS
  have hwd : d = (w : X.S) * X.u ^ t := congrArg Subtype.val hw
  have nw : nF ((w : X.S) : Fl p) = 1 := (integerTilt_isUnit_iff_tiltNorm_eq_one _).1 (w.isUnit.map X.S.subtype)
  have ht : t ≤ v := by
    rw [hwd, tiltNorm_mul₂, nw, one_mul, tiltNorm_pow₃] at hv
    exact (pow_le_pow_iff_right_of_lt_one₀ hu0 X.u1).1 hv
  set s1 : X.S := ((w⁻¹ : X.Sˣ) : X.S) * ⟨s, hs⟩ with hs1
  have wi : ((w⁻¹ : X.Sˣ) : X.S).val * (w : X.S).val = 1 := by
    rw [← Subring.coe_mul, Units.inv_mul]; rfl
  have h1 : X.u ^ e ∣ X.u ^ t * z - s1.val := by
    have := (h.mul_left (((w⁻¹ : X.Sˣ) : X.S) : Fl p))
    convert this using 1
    rw [hwd, hs1, Subring.coe_mul]
    linear_combination (-(X.u ^ t * z)) * wi
  have h2 : X.u ^ t ∣ s1.val := by
    have a1 : X.u ^ t ∣ X.u ^ e := pow_dvd_pow _ (ht.trans hve)
    have := dvd_sub (dvd_mul_right (X.u ^ t) z) (a1.trans h1)
    simpa using this
  obtain ⟨s', hs'⟩ : ∃ s' ∈ X.S, s1.val = X.u ^ t * s' := by
    by_cases z0 : s1 = 0
    · exact ⟨0, zero_mem _, by rw [z0]; simp⟩
    obtain ⟨b, w', hw'⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible z0 X.unifS
    have e1 : s1.val = (w' : X.S) * X.u ^ b := congrArg Subtype.val hw'
    have nw' : nF ((w' : X.S) : Fl p) = 1 := (integerTilt_isUnit_iff_tiltNorm_eq_one _).1 (w'.isUnit.map X.S.subtype)
    have hb : t ≤ b := by
      have := (tilt_dvd_iff_nF_le _ _).1 h2
      rw [e1, tiltNorm_mul₂, nw', one_mul, tiltNorm_pow₃, tiltNorm_pow₃] at this
      exact (pow_le_pow_iff_right_of_lt_one₀ hu0 X.u1).1 this
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hb
    refine ⟨(w' : X.S) * X.u ^ c, mul_mem (w' : X.S).2 (pow_mem X.uS c), ?_⟩
    rw [e1, hc, pow_add]; ring
  obtain ⟨hs'S, hs'e⟩ := hs'
  refine ⟨s', hs'S, ?_⟩
  have h3 : X.u ^ t * X.u ^ (e - t) ∣ X.u ^ t * (z - s') := by
    rw [← pow_add, Nat.add_sub_cancel' (ht.trans hve), mul_sub, ← hs'e]; exact h1
  have h4 := (mul_dvd_mul_iff_left (pow_ne_zero t X.u0)).1 h3
  exact (pow_dvd_pow _ (by omega)).trans h4

theorem descent (X : ArtinAllFieldsProofs.PotentialDiagonalisability.DistinguishedElementData 𝒦 E) (ψ0 : SpecialFibreComponents E) (hun : BreuilKisin.Un 𝒦 X.u) {J : Type} [Finite J]
    (prev : J → J) (Z A : J → Matrix (Fin n) (Fin n) (Fl p))
    (hZ : ∀ j a b, ∀ g ∈ 𝒦.fixingSubgroup, σF g X.u = X.u → σF g (Z j a b) = Z j a b)
    (hA : ∀ j a b, A j a b ∈ X.S) (hA0 : ∀ j, (A j).det ≠ 0)
    (rel : ∀ j, (Z (prev j)).map (frobenius (Fl p) p) = Z j * A j) (j : J) (a b : Fin n) (D : ℕ) :
    ∃ s ∈ X.S, X.u ^ D ∣ Z j a b - s := by
  have hp := (Fact.out : p.Prime)
  haveI : Nonempty J := ⟨j⟩
  obtain ⟨j0, hmin⟩ := Finite.exists_min (fun j => nF (A j).det)
  set δ := nF (A j0).det with hδ
  have δ0 : 0 < δ := tiltNorm_pos (hA0 j0)
  have δ1 : δ ≤ 1 := tiltNorm_le_one₃ _
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one δ0 X.u1
  set c := L + 1 with hc
  have hcp : L + 1 < p ^ c := Nat.lt_pow_self hp.one_lt
  choose mf hmf using fun (x : J × Fin n × Fin n) => approx_pow X ψ0 hun (Z x.1 x.2.1 x.2.2) (hZ x.1 x.2.1 x.2.2) c
  obtain ⟨M, hM⟩ := (Set.finite_range mf).bddAbove
  set k := M + D with hk
  have hkp : k < p ^ k := Nat.lt_pow_self hp.one_lt
  set C := itC prev A k j with hC
  have hCS : ∀ a b, C a b ∈ X.S := iteratedFrobeniusProd_mem prev A X.S hA k j
  let CS : Matrix (Fin n) (Fin n) X.S := fun a b => ⟨C a b, hCS a b⟩
  have hCS' : X.S.subtype.mapMatrix CS = C := by ext a b; rfl
  have adjS : ∀ a b, C.adjugate a b ∈ X.S := fun a b => by
    rw [← hCS', ← RingHom.map_adjugate]; exact (CS.adjugate a b).2
  have detS : C.det ∈ X.S := by rw [← hCS', ← RingHom.map_det]; exact (CS.det).2
  have hdet : δ ^ p ^ k ≤ nF C.det := le_norm_det_iteratedFrobeniusProd prev A δ δ0.le δ1 hmin k j
  have d0 : C.det ≠ 0 := fun e => by
    rw [e, tiltNorm_zero] at hdet
    exact (pow_pos δ0 _).not_ge hdet
  have happ : ∀ a' b', ∃ s ∈ X.S, X.u ^ p ^ (c + k) ∣ Z (prev^[k] j) a' b' ^ p ^ k - s := fun a' b' =>
    hmf (prev^[k] j, a', b') k ((hM ⟨(prev^[k] j, a', b'), rfl⟩).trans (Nat.le_add_right M D))
  choose Sm hSm hSmd using happ
  have hrel : Z j * C = (Z (prev^[k] j)).map (iterateFrobenius (Fl p) p k) := mul_iteratedFrobeniusProd prev A Z rel k j
  have key : C.det * Z j a b - ∑ l, Sm a l * C.adjugate l b = ∑ l, (Z (prev^[k] j) a l ^ p ^ k - Sm a l) * C.adjugate l b := by
    have e : (C.det • Z j) a b = ((Z (prev^[k] j)).map (iterateFrobenius (Fl p) p k) * C.adjugate) a b := by
      rw [← hrel, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.smul_apply, smul_eq_mul] at e
    rw [e, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.map_apply, iterateFrobenius_def]; ring
  have hdv : X.u ^ p ^ (c + k) ∣ C.det * Z j a b - ∑ l, Sm a l * C.adjugate l b := by
    rw [key]; exact Finset.dvd_sum fun l _ => (hSmd a l).mul_right _
  have hv : nF X.u ^ (L * p ^ k) ≤ nF C.det := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (tiltNorm_pos X.u0).le _) hL.le _).trans hdet
  have h1 : (L + 1) * p ^ k ≤ p ^ c * p ^ k := Nat.mul_le_mul_right _ hcp.le
  have hve : L * p ^ k ≤ p ^ (c + k) := by
    rw [show p ^ (c + k) = p ^ c * p ^ k from pow_add p c k]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ L)).trans h1
  obtain ⟨s', hs', hd'⟩ := div_step X C.det (∑ l, Sm a l * C.adjugate l b) (Z j a b) detS d0
    (X.S.sum_mem fun l _ => mul_mem (hSm a l) (adjS l b)) _ _ hv hve hdv
  refine ⟨s', hs', (pow_dvd_pow _ ?_).trans hd'⟩
  rw [show p ^ (c + k) = p ^ c * p ^ k from pow_add p c k]
  rw [Nat.add_mul, one_mul] at h1
  generalize p ^ c * p ^ k = Q at h1 ⊢
  generalize L * p ^ k = R at h1 ⊢
  generalize p ^ k = P at h1 hkp ⊢
  omega

end ArtinAllFieldsProofs.FrobeniusIterationDescent
