import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LinearSystems.DotProduct


namespace PadicSections.G.LocalCurveModels.Q

theorem exists_minor_cramer_rows {R : Type} [CommRing R] [IsDomain R] {J IC : Type} [Fintype J] (ℓ : IC → J → R) :
    ∃ (r : ℕ) (cs : Fin r → IC) (cols : Fin r → J) (β : IC → Fin r → R),
      (Matrix.of fun k i => ℓ (cs k) (cols i)).det ≠ 0 ∧
      ∀ c j, (Matrix.of fun k i => ℓ (cs k) (cols i)).det * ℓ c j = ∑ i, β c i * ℓ (cs i) j := by
  let K := FractionRing R
  let ι := algebraMap R K
  have hι : Function.Injective ι := IsFractionRing.injective R K
  let ℓK : IC → J → K := fun c j => ι (ℓ c j)
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent K (Set.range ℓK)
  have : Module.Finite K (Submodule.span K b) := inferInstance
  have hfin : b.Finite := hbli.setFinite
  let _ : Fintype b := hfin.fintype
  let eb : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  choose cs hcs using fun k : Fin (Fintype.card b) => hbS (eb k).2
  have hli : LinearIndependent K (fun k => ℓK (cs k)) := by
    have h1 := hbli.comp eb eb.injective
    have h2 : (fun k => ℓK (cs k)) = Subtype.val ∘ eb := funext hcs
    rw [h2]
    exact h1
  let r := Fintype.card b
  let colv : J → Fin r → K := fun j k => ℓK (cs k) j
  have hcol : Submodule.span K (Set.range colv) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    set lam : Fin r → K := fun k => f (fun k' => if k = k' then 1 else 0) with hlam
    have hf : ∀ w, f w = ∑ k, w k * lam k := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      simp only [smul_eq_mul, hlam]
    have hsum : ∑ k, lam k • ℓK (cs k) = 0 := by
      funext j
      have h2 := hle (Submodule.subset_span ⟨j, rfl⟩)
      rw [LinearMap.mem_ker, hf] at h2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← h2]
      exact Finset.sum_congr rfl (fun k _ => by simp only [colv]; ring)
    have hlam0 := Fintype.linearIndependent_iff.mp hli lam hsum
    apply hf0
    ext w
    simp [hf, hlam0]
  let R2 : Subring K := ι.range
  let E : Set (Fin r → R2) := Set.range fun j => fun k => (⟨ℓK (cs k) j, ⟨ℓ (cs k) j, rfl⟩⟩ : R2)
  have hspanE : Submodule.span K ((fun e : Fin r → R2 => fun i => (e i : K)) '' E) = ⊤ := by
    rw [← hcol]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩
  obtain ⟨rr, hrrE, hdet⟩ := exists_det_ne_zero_of_span_eq_top₂ R2 E hspanE
  choose cols hcols using hrrE
  set M : Matrix (Fin r) (Fin r) R := Matrix.of fun k i => ℓ (cs k) (cols i) with hM
  have hMK : ι.mapMatrix M = (R2.subtype.mapMatrix (Matrix.of rr)).transpose := by
    ext k i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply, hM,
      Subring.coe_subtype, ← hcols i]
    rfl
  have hdet' : (Matrix.of rr).det ≠ 0 := by convert hdet
  have hdetM : M.det ≠ 0 := by
    intro h0
    have h1 : (R2.subtype.mapMatrix (Matrix.of rr)).det = 0 := by
      rw [← Matrix.det_transpose, ← hMK, ← RingHom.map_det, h0, map_zero]
    apply hdet'
    apply R2.subtype_injective
    rw [RingHom.map_det, h1, map_zero]
  refine ⟨r, cs, cols, fun c => Matrix.vecMul (fun i => ℓ c (cols i)) M.adjugate, hdetM, ?_⟩
  intro c j
  have hc : ℓK c ∈ Submodule.span K (Set.range fun k => ℓK (cs k)) := by
    have h1 : Set.range (fun k => ℓK (cs k)) = b := by
      ext x; constructor
      · rintro ⟨k, rfl⟩; show ℓK (cs k) ∈ b; rw [hcs k]; exact (eb k).2
      · intro hx; obtain ⟨k, hk⟩ := eb.surjective ⟨x, hx⟩; exact ⟨k, by show ℓK (cs k) = x; rw [hcs k, hk]⟩
    rw [h1, hbspan]
    exact Submodule.subset_span ⟨c, rfl⟩
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hc
  have hrow : (fun i => ι (ℓ c (cols i))) = Matrix.vecMul α (ι.mapMatrix M) := by
    funext i
    have h2 := congrFun hα (cols i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    simp only [Matrix.vecMul, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, hM, Matrix.of_apply]
    exact h2.symm
  have hβK : (fun i => ι (Matrix.vecMul (fun i => ℓ c (cols i)) M.adjugate i)) = ι M.det • α := by
    have h3 : (fun i => ι (Matrix.vecMul (fun i => ℓ c (cols i)) M.adjugate i)) =
        Matrix.vecMul (fun i => ι (ℓ c (cols i))) (ι.mapMatrix M.adjugate) := by
      funext i
      rw [RingHom.map_vecMul]
      rfl
    rw [h3, hrow, RingHom.map_adjugate, Matrix.vecMul_vecMul, Matrix.mul_adjugate, ← RingHom.map_det,
      Matrix.vecMul_smul, Matrix.vecMul_one]
  apply hι
  rw [map_mul, map_sum]
  have h4 := congrFun hα j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h4
  simp only [map_mul]
  have h5 : ∀ i, ι (Matrix.vecMul (fun i => ℓ c (cols i)) M.adjugate i) = ι M.det * α i := fun i => by
    have := congrFun hβK i
    simpa using this
  simp only [h5]
  change ι M.det * ℓK c j = _
  rw [← h4, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by simp only [ℓK]; ring)


def SystemKernel {Rg L : Type} [CommRing Rg] [Field L] (φ : Rg →+* L) {I : Type} [Fintype I] (E : Set (I → Rg)) :
    Submodule L (I → L) where
  carrier := SystemKernel₂ φ E
  zero_mem' := fun e _ => by simp
  add_mem' := by
    intro x y hx hy e he
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx e he, hy e he, add_zero]
  smul_mem' := by
    intro a x hx e he
    calc ∑ i, φ (e i) * (a • x) i = a * ∑ i, φ (e i) * x i := by
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = 0 := by rw [hx e he, mul_zero]

theorem exists_span_eq_systemKernel {R : Type} [CommRing R] [IsDomain R] {I : Type} [Fintype I] (E : Set (I → R)) :
    ∃ (m : ℕ) (k : Fin m → I → R) (D0 : R), D0 ≠ 0 ∧ (∀ j, ∀ e ∈ E, ∑ i, e i * k j i = 0) ∧
      ∀ (K : Type) [Field K] (φ : R →+* K), φ D0 ≠ 0 →
        (Submodule.span K (Set.range fun j i => φ (k j i)) : Set (I → K)) = SystemKernel₂ φ E := by
  classical
  obtain ⟨r, cs, cols, β, hdet, hrel⟩ := exists_minor_cramer_rows (fun e : E => (e : I → R))
  set M : Matrix (Fin r) (Fin r) R := Matrix.of fun k i => (cs k : I → R) (cols i) with hM
  let w : I → Fin r → R := fun f => M.adjugate.mulVec (fun k => (cs k : I → R) f)
  let kv : I → I → R := fun f i => M.det * (if i = f then 1 else 0) - ∑ k, w f k * (if i = cols k then 1 else 0)
  have hMw : ∀ f k0, ∑ k, M k0 k * w f k = M.det * (cs k0 : I → R) f := by
    intro f k0
    have h1 : M.mulVec (w f) = M.det • (fun k => (cs k : I → R) f) := by
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h1 k0
    simpa [Matrix.mulVec, dotProduct] using h2
  have hrow0 : ∀ k0 f, ∑ i, (cs k0 : I → R) i * kv f i = 0 := by
    intro k0 f
    have e1 : ∑ i, (cs k0 : I → R) i * kv f i =
        M.det * (cs k0 : I → R) f - ∑ k, M k0 k * w f k := by
      simp only [kv, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · simp [Finset.sum_ite_eq', mul_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [hM, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e1, hMw, sub_self]
  have hkE : ∀ f, ∀ e ∈ E, ∑ i, e i * kv f i = 0 := by
    intro f e he
    have h1 : M.det * ∑ i, e i * kv f i = 0 := by
      calc M.det * ∑ i, e i * kv f i = ∑ i, (M.det * e i) * kv f i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = ∑ i, (∑ k, β ⟨e, he⟩ k * (cs k : I → R) i) * kv f i := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hrel ⟨e, he⟩ i]
        _ = ∑ k, β ⟨e, he⟩ k * ∑ i, (cs k : I → R) i * kv f i := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => by ring))
        _ = 0 := by simp [hrow0]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hdet
    · exact h
  let eI := Fintype.equivFin I
  refine ⟨Fintype.card I, fun j => kv (eI.symm j), M.det, hdet, fun j e he => hkE _ e he, ?_⟩
  intro K _ φ hφ
  have hrange : Set.range (fun j i => φ (kv (eI.symm j) i)) = Set.range (fun f i => φ (kv f i)) := by
    ext x; constructor
    · rintro ⟨j, rfl⟩; exact ⟨eI.symm j, rfl⟩
    · rintro ⟨f, rfl⟩; exact ⟨eI f, by simp⟩
  rw [hrange]
  apply Set.Subset.antisymm
  · have h1 : Submodule.span K (Set.range fun f i => φ (kv f i)) ≤ SystemKernel φ E := by
      rw [Submodule.span_le]
      rintro _ ⟨f, rfl⟩ e he
      show ∑ i, φ (e i) * φ (kv f i) = 0
      rw [← map_zero φ, ← hkE f e he, map_sum]
      simp only [map_mul]
    exact h1
  · intro x hx
    have hcsx : ∀ k, ∑ f, φ ((cs k : I → R) f) * x f = 0 := fun k => hx _ (cs k).2
    have hx' : x = (φ M.det)⁻¹ • ∑ f, x f • (fun i => φ (kv f i)) := by
      funext i
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, kv, map_sub, map_mul, map_sum]
      have hw : ∀ k, ∑ f, x f * φ (w f k) = 0 := by
        intro k
        simp only [w, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        have : ∀ k', ∑ f, x f * (φ (M.adjugate k k') * φ ((cs k' : I → R) f)) =
            φ (M.adjugate k k') * ∑ f, φ ((cs k' : I → R) f) * x f := by
          intro k'; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun f _ => by ring)
        simp [this, hcsx]
      have h2 : ∑ f, x f * (φ M.det * φ (if i = f then 1 else 0) -
          ∑ k, φ (w f k) * φ (if i = cols k then 1 else 0)) =
          φ M.det * x i - ∑ k, φ (if i = cols k then 1 else 0) * ∑ f, x f * φ (w f k) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        congr 1
        · simp [apply_ite φ, Finset.sum_ite_eq, mul_comm]
        · simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun f _ => by ring))
      rw [h2]
      simp only [hw, mul_zero, Finset.sum_const_zero, sub_zero]
      field_simp
    rw [hx']
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro f _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨f, rfl⟩

theorem solvable_iff_finite_relations {R : Type} [CommRing R] [IsDomain R] {J IC : Type} [Fintype J] (ℓ : IC → J → R) :
    ∃ (r : ℕ) (cs : Fin r → IC) (β : IC → Fin r → R) (D0 : R), D0 ≠ 0 ∧
      ∀ (K : Type) [Field K] (φ : R →+* K), φ D0 ≠ 0 → ∀ z : IC → K,
        (∃ x : J → K, ∀ c, ∑ j, φ (ℓ c j) * x j = z c) ↔ ∀ c, φ D0 * z c = ∑ i, φ (β c i) * z (cs i) := by
  classical
  obtain ⟨r, cs, cols, β, hdet, hrel⟩ := exists_minor_cramer_rows ℓ
  set M : Matrix (Fin r) (Fin r) R := Matrix.of fun k i => ℓ (cs k) (cols i) with hM
  refine ⟨r, cs, β, M.det, hdet, ?_⟩
  intro K _ φ hφ z
  have hcomb : ∀ (x : J → K) c, φ M.det * ∑ j, φ (ℓ c j) * x j = ∑ i, φ (β c i) * ∑ j, φ (ℓ (cs i) j) * x j := by
    intro x c
    calc φ M.det * ∑ j, φ (ℓ c j) * x j = ∑ j, φ (M.det * ℓ c j) * x j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [map_mul]; ring)
      _ = ∑ j, φ (∑ i, β c i * ℓ (cs i) j) * x j := by
          exact Finset.sum_congr rfl (fun j _ => by rw [hrel c j])
      _ = ∑ i, φ (β c i) * ∑ j, φ (ℓ (cs i) j) * x j := by
          simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  constructor
  · rintro ⟨x, hx⟩ c
    rw [← hx c, hcomb x c]
    exact Finset.sum_congr rfl (fun i _ => by rw [hx (cs i)])
  · intro hz
    set MK : Matrix (Fin r) (Fin r) K := φ.mapMatrix M with hMK
    set wv : Fin r → K := (φ M.det)⁻¹ • MK.adjugate.mulVec (fun k => z (cs k)) with hwv
    set x : J → K := fun j => ∑ i, wv i * (if j = cols i then 1 else 0) with hxdef
    have hx1 : ∀ k, ∑ j, φ (ℓ (cs k) j) * x j = z (cs k) := by
      intro k
      have e1 : ∑ j, φ (ℓ (cs k) j) * x j = ∑ i, MK k i * wv i := by
        simp only [hxdef, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hMK,
          RingHom.mapMatrix_apply, Matrix.map_apply, hM, Matrix.of_apply]
      have e2 : MK.mulVec wv = fun k => z (cs k) := by
        rw [hwv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
          Matrix.one_mulVec, hMK, ← RingHom.map_det, smul_smul, inv_mul_cancel₀ hφ, one_smul]
      rw [e1]
      have := congrFun e2 k
      simpa [Matrix.mulVec, dotProduct] using this
    refine ⟨x, fun c => ?_⟩
    have h1 := hcomb x c
    simp only [hx1] at h1
    rw [← hz c] at h1
    exact mul_left_cancel₀ hφ h1

end PadicSections.G.LocalCurveModels.Q
