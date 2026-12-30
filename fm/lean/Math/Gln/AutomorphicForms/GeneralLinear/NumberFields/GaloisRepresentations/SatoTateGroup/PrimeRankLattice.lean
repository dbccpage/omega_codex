import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Steps

open Matrix MeasureTheory
open ModelCorollaries.Statement (Rep)
open Subgroup (connectedComponentOfOne)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open GeneralLinearForms.Link.ST (Irr Scalar traceNormSq)
open GeneralLinearForms.Link.SatoTateComponents (LieIrr)

namespace Prime
open Module Submodule in
theorem span_eigen {Γ W : Type} [Group Γ] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (r : Γ →* Module.End ℂ W) (N : Subgroup Γ) [n : N.Normal]
    (p : (finrank ℂ W).Prime) (irr : ∀ V : Submodule ℂ W, (∀ g, ∀ x ∈ V, r g x ∈ V) → V = ⊥ ∨ V = ⊤)
    (V : Submodule ℂ W) (st : ∀ g : N, ∀ x ∈ V, r g x ∈ V) (b : V ≠ ⊥) (t : V ≠ ⊤) : span ℂ {v | ∀ y : N, ∃ c : ℂ, r y v = c • v} = ⊤ := by
  have cm (g : Γ) (y : N) (x : W) : r y (r g x) = r g (r (⟨_, n.conj_mem' _ y.2 g⟩ : N) x) := by
    simp only [← Module.End.mul_apply, ← map_mul]; congr 2; group
  have inj (g : Γ) : Function.Injective (r g) := Function.LeftInverse.injective (g := r g⁻¹) fun x => by simp [← Module.End.mul_apply, ← map_mul]
  let St (S : Submodule ℂ W) := ∀ g : N, ∀ x ∈ S, r g x ∈ S
  obtain ⟨U, ⟨sU, bU⟩, mn⟩ := (measure fun S : Submodule ℂ W => finrank ℂ S).wf.has_min {S | St S ∧ S ≠ ⊥} ⟨V, st, b⟩
  replace mn S (s : St S) (b : S ≠ ⊥) : finrank ℂ U ≤ finrank ℂ S := not_lt.1 (mn S ⟨s, b⟩)
  obtain ⟨S, ⟨sS, dS⟩, mx⟩ := wellFounded_gt.has_min {S | St S ∧ finrank ℂ U ∣ finrank ℂ S} ⟨⊥, by simp [St]⟩
  have le (g : Γ) : U.map (r g) ≤ S := by
    have rk : finrank ℂ U = finrank ℂ (U.map (r g)) := (equivMapOfInjective _ (inj g) U).finrank_eq
    have s : St (U.map (r g)) := fun y _ ⟨x, h, e⟩ => ⟨_, sU _ x h, e ▸ (cm g y x).symm⟩
    by_cases z : U.map (r g) ⊓ S = ⊥
    · refine sup_eq_right.1 (eq_of_le_of_not_lt le_sup_right (mx _ ⟨fun y x h => ?_, ?_⟩)).symm
      · obtain ⟨a, ha, c, hc, rfl⟩ := mem_sup.1 h
        exact map_add (r y) a c ▸ add_mem_sup (s y a ha) (sS y c hc)
      · have := finrank_sup_add_finrank_inf_eq (U.map (r g)) S
        rw [z, finrank_bot, add_zero, ← rk] at this
        exact this ▸ dvd_add dvd_rfl dS
    · exact inf_eq_left.1 (eq_of_le_of_finrank_le inf_le_left (rk ▸ mn _ (fun y x h => ⟨s y x h.1, sS y x h.2⟩) z))
  obtain rfl : S = ⊤ := by
    rcases irr (⨅ g, S.comap (r g)) fun g x h => (mem_iInf _).2 fun k => by simpa using (mem_iInf _).1 h (k * g) with e | e
    · exact (bU (eq_bot_iff.2 (e ▸ le_iInf fun g => map_le_iff_le_comap.1 (le g)))).elim
    · exact eq_top_iff.2 fun x _ => by simpa using (mem_iInf _).1 (e.ge (mem_top (x := x))) 1
  rw [finrank_top] at dS
  obtain ⟨v, v0, hv⟩ := finrank_eq_one_iff'.1 (((Nat.dvd_prime p).1 dS).resolve_right ((mn V st b).trans_lt (finrank_lt t)).ne)
  refine (irr _ fun g => ?_).resolve_left fun e => v0 (Subtype.ext (span_eq_bot.1 e v.1 fun y => (hv ⟨_, sU y _ v.2⟩).imp fun c e => congr($(e).1).symm))
  refine fun x h => (span_le (p := (span ℂ _).comap (r g))).2 (fun w k => subset_span fun y => ?_) h
  exact (k _).imp fun c e => by rw [cm, e, map_smul]

theorem exists_diag {ι : Type} {d : ℕ} (f : ι → UnitaryMatrixGroup₂ d) (h : Submodule.span ℂ {v | ∀ i, ∃ c : ℂ, (f i).1 *ᵥ v = c • v} = ⊤) : ∃ V : UnitaryMatrixGroup₂ d, ∀ i, (V⁻¹ * f i * V).1.IsDiag := by
  let E (χ : ι → ℂ) : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := ⨅ i, Module.End.eigenspace (toEuclideanLin (f i).1) (χ i)
  have mem χ x : x ∈ E χ ↔ ∀ i, toEuclideanLin (f i).1 x = χ i • x := by simp [E]
  have inn i x y : inner ℂ (toEuclideanLin (f i).1 x) (toEuclideanLin (f i).1 y) = inner ℂ x y := by
    have : (f i).1ᴴ * (f i).1 = 1 := (f i).2.1
    simp [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin, toLpLin_apply, star_mulVec, dotProduct_comm (_ *ᵥ _), dotProduct_mulVec, this, dotProduct_comm y.ofLp]
  have o : OrthogonalFamily ℂ (fun χ => E χ) fun χ => (E χ).subtypeₗᵢ := fun χ ψ ne x y => by_contra fun z => ne (funext fun i => by
    have a := inn i x y
    have b := inn i x x
    have x0 : inner ℂ x.1 x.1 ≠ 0 := fun e => z (by simp [inner_self_eq_zero.1 e])
    simp only [(mem _ _).1 x.2 i, (mem _ _).1 y.2 i, inner_smul_left, inner_smul_right, ← mul_assoc] at a b
    have a := (mul_eq_right₀ z).1 a
    have b := (mul_eq_right₀ x0).1 b
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one b) (b.trans a.symm))
  have top : iSup E = ⊤ := eq_top_iff.2 fun x _ =>
    (Submodule.span_le (p := (iSup E).comap (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)).2 (fun v k => by
      choose c e using k
      exact le_iSup E c ((mem _ _).2 fun i => congrArg (WithLp.toLp 2) (e i))) (h.ge (Submodule.mem_top (x := x.ofLp)))
  have : Fintype {χ // E χ ≠ ⊥} := (Submodule.finite_ne_bot_of_iSupIndep o.independent).fintype
  have int := DirectSum.isInternal_ne_bot_iff.2 (o.isInternal_iff.2 (by simp [top]))
  obtain ⟨b, c, sub⟩ : ∃ (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (c : Fin d → ι → ℂ), ∀ j i, toEuclideanLin (f i).1 (b j) = c j i • b j :=
    ⟨_, _, fun j => (mem _ _).1 (int.subordinateOrthonormalBasis_subordinate finrank_euclideanSpace_fin j (o.comp Subtype.val_injective))⟩
  let V : UnitaryMatrixGroup₂ d := ⟨_, (EuclideanSpace.basisFun (Fin d) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨V, fun i => ?_⟩
  have e : (f i).1 * V.1 = V.1 * diagonal (c · i) := ext fun j k => congr($(sub k i).ofLp j).trans (by rw [mul_diagonal, mul_comm]; rfl)
  have : (V⁻¹ * f i * V).1 = star V.1 * ((f i).1 * V.1) := Matrix.mul_assoc ..
  rw [this, e, ← Matrix.mul_assoc, V.2.1, Matrix.one_mul]
  exact isDiag_diagonal _

open Polynomial in
theorem lattice {Y : Type} [Fintype Y] [DecidableEq Y] {p : ℕ} [hp : Fact p.Prime] (c : Equiv.Perm Y) (cp : c ^ p = 1) (tr : ∀ i j, ∃ n : ℕ, (c ^ n) i = j)
    (R : Submodule ℤ (Y → ℤ)) (st : ∀ k ∈ R, k ∘ c ∈ R) {k : Y → ℤ} (hk : k ∈ R) (ne : k ∘ c ≠ k) (i : Y) :
    ∃ m : ℤ, m ≠ 0 ∧ m • (Pi.single i 1 - Pi.single (c i) 1 : Y → ℤ) ∈ R := by
  let T : Module.End ℤ (Y → ℤ) := LinearMap.funLeft ℤ ℤ c
  have pw (n : ℕ) (k : Y → ℤ) : (T ^ n) k = k ∘ ⇑(c ^ n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ]; rfl
  have sg (s : Equiv.Perm Y) (j : Y) : (Pi.single (s j) 1 : Y → ℤ) ∘ s = Pi.single j 1 := funext fun l => by simp [Pi.single_apply]
  have z : aeval T (cyclotomic p ℤ * (X - 1)) = 0 := LinearMap.ext fun k => by simp [cyclotomic_prime_mul_X_sub_one, pw, cp]
  choose n hn using fun j => tr j (c i)
  obtain ⟨q, rfl⟩ : ∃ q : ℤ[X], aeval T q (Pi.single (c i) 1) = k := ⟨∑ j, k j • X ^ n j, by
    have (j : Y) : (T ^ n j) (Pi.single (c i) 1) = Pi.single j 1 := by rw [pw, ← hn j, sg]
    simp only [map_sum, map_zsmul, map_pow, aeval_X, LinearMap.sum_apply, LinearMap.smul_apply, this]
    ext l; simp [Pi.single_apply]⟩
  have nd : ¬cyclotomic p ℤ ∣ q := fun ⟨w, e⟩ => ne (sub_eq_zero.1 (by
    have : aeval T ((X - 1) * q) = 0 := by rw [e, ← mul_assoc, mul_comm (X - 1), map_mul, z, zero_mul]
    simpa using! congr($this (Pi.single (c i) 1))))
  have inj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  rw [← map_dvd_map _ inj (cyclotomic.monic p ℤ), ← Irreducible.coprime_iff_not_dvd (by simpa using cyclotomic.irreducible_rat hp.1.pos)] at nd
  have r := resultant_ne_zero _ _ nd
  rw [natDegree_map_eq_of_injective inj, natDegree_map_eq_of_injective inj, resultant_map_map] at r
  obtain ⟨u, w, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant (cyclotomic p ℤ) q le_rfl le_rfl (.inl (by simpa [natDegree_cyclotomic] using hp.1.ne_zero))
  refine ⟨_, mt (congrArg (Int.castRingHom ℚ)) r, ?_⟩
  have k := aeval_apply_smul_mem_of_le_comap hk ((X - 1) * w) T st
  have e' : (X - 1) * w * q = C ((cyclotomic p ℤ).resultant q) * (X - 1) - cyclotomic p ℤ * (X - 1) * u := by rw [← e]; ring
  rw [← Module.End.mul_apply, ← map_mul, e', map_sub, map_mul _ _ u, z, zero_mul, sub_zero, ← smul_eq_C_mul, map_smul] at k
  rw [← sg c i]
  simpa using! k

theorem exists_perm {d : ℕ} (U : UnitaryMatrixGroup₂ d) : ∃ σ : Equiv.Perm (Fin d), ∀ j, U.1 (σ j) j ≠ 0 := by
  obtain ⟨σ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (det_apply' U.1 ▸ (UnitaryGroup.det_isUnit U).ne_zero)
  exact ⟨σ, fun j => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) j (Finset.mem_univ j)⟩

theorem norm_diag {d : ℕ} (U : UnitaryMatrixGroup₂ d) (h : U.1.IsDiag) (j : Fin d) : U.1 j j ∈ Metric.sphere (0 : ℂ) 1 := by
  have := congr($(U.2.2) j j)
  rw [← h.diagonal_diag, diagonal_mul, star_apply, diagonal_apply_eq, one_apply_eq, Complex.star_def, Complex.mul_conj'] at this
  exact mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast this))

end Prime
end GeneralLinearForms.Link.SatoTateGroupIdentification
