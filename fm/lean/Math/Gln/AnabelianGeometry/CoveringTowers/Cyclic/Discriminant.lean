import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Arc
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Span

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {T T₀ C : Type} [CommGroup T] [TopologicalSpace T]
  [CommGroup T₀] [TopologicalSpace T₀] [Group C]

private theorem dvd_det_of_basis {R M ι κ : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis κ R M) (f : ι → M →ₗ[R] R) {h : R}
    (H : ∀ z : ι → κ, h ∣ (Matrix.of fun i k => f k (b (z i))).det) (z : ι → M) :
    h ∣ (Matrix.of fun i k => f k (z i)).det := by
  have : (Ideal.span {h}).mkQ.compMultilinearMap
      (Matrix.detRowAlternating.compLinearMap (LinearMap.pi f)).toMultilinearMap = 0 :=
    Module.Basis.ext_multilinear (fun _ => b) fun z => (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (H z)
  exact (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (DFunLike.congr_fun this z)

namespace Data

variable (D : Data p r T T₀ C) {q : Ideal (Iwasawa p T)}

private theorem dvd_det_linearTrace {ι : Type} [Fintype ι] [DecidableEq ι] {h : Iwasawa p T}
    (H : ∀ z z' : ι → C, h ∣ (Matrix.of fun a b => D.τ (z a * z' b)).det)
    (z z' : ι → MonoidAlgebra (Iwasawa p T) C) :
    h ∣ (Matrix.of fun a b => D.linearTrace (z a * z' b)).det := by
  let B := MonoidAlgebra.basis C (Iwasawa p T)
  refine dvd_det_of_basis B (fun b => D.linearTrace ∘ₗ .mulRight _ (z' b)) (fun x => ?_) z
  rw [← Matrix.det_transpose]
  refine dvd_det_of_basis B (fun a => D.linearTrace ∘ₗ .mulLeft _ (B (x a))) (fun y => ?_) z'
  rw [← Matrix.det_transpose]
  convert H x y using 2
  exact Matrix.ext fun a b => by simp [B]

private theorem exists_dual_families (hq : IsGoodPrime D.j q) :
    ∃ s ∉ q, Iwasawa.map p D.σ s = s ∧ ∃ F F' : Fin p × Fin (D.base.rank - 2) × Fin (D.base.rank - 2) →
      Module.End (Iwasawa p T₀) D.base.module, ∀ a b,
        D.cover.constantTerm (D.base.trace (F a * F' b)) = Iwasawa.map p D.j (if a = b then s else 0) := by
  have hI := D.cover.not_augmentationIdeal_le D.two_le hq
  obtain ⟨q, hq, hp, -, rfl⟩ := hq
  obtain ⟨u, hu, ⟨F⟩⟩ := D.base.exists_frame q fun h => hI fun a ha => h <| by
    simpa [Iwasawa.mem_augmentationIdeal] using ha
  obtain ⟨s, hs, hsq, v, hv⟩ := D.cover.exists_dvd_map hp (hq.mul_notMem hu hu)
  choose y hy using D.cover.exists_constantTerm_root_pow_mul
  let E (k l) : Module.End (Iwasawa p T₀) D.base.module :=
    (LinearMap.proj l ∘ₗ F.toFree).smulRight (F.ofFree (Pi.single k 1))
  have hE (k l k' l') : D.base.trace (E k l * E l' k') = if k = k' ∧ l = l' then u * u else 0 := by
    rw [show E k l * E l' k' = (LinearMap.proj k' ∘ₗ F.toFree).smulRight
      (E k l (F.ofFree (Pi.single l' 1))) from LinearMap.ext fun _ => (E k l).map_smul _ _,
      D.base.trace_smulRight]
    by_cases hk : k = k' <;> by_cases hl : l = l' <;> simp [E, F.toFree_ofFree, hk, hl]
  refine ⟨s, hsq, hs, fun a => D.cover.root ^ (a.1 : ℕ) • E a.2.1 a.2.2,
    fun b => (v * y b.1) • E b.2.2 b.2.1, fun ⟨i, k, l⟩ ⟨i', k', l'⟩ => ?_⟩
  simp only [smul_mul_smul_comm, map_smul, hE, Prod.mk.injEq, smul_eq_mul]
  by_cases h : k = k' ∧ l = l'
  · rw [ite_eq_left h, show D.cover.root ^ (i : ℕ) * (v * y i') * (u * u) =
      Iwasawa.map p D.j s * (D.cover.root ^ (i : ℕ) * y i') by rw [hv]; ring,
      D.cover.constantTerm_map_mul, hy]
    by_cases hi : i = i' <;> simp [h, hi]
  · simp [h]

variable {V : Type} [CommRing V] [CharP V p] (A : Arc D.cover q V)

private theorem pow_dvd_linearTrace_sub {z : MonoidAlgebra (Iwasawa p T) C} (hz : z ∈ D.invariantSubring)
    {f f' : Module.End (Iwasawa p T₀) D.base.module} (hf : D.linearRep z = f + (p : Iwasawa p T₀) • f')
    {a : Iwasawa p T} (ha : D.cover.constantTerm (D.base.trace f) = Iwasawa.map p D.j a) :
    A.step A.index ^ (p - 1 + 1) ∣ A.hom (D.linearTrace z) - A.orbitSum a := by
  obtain ⟨b, hb, hb'⟩ : ∃ b, Iwasawa.map p D.j b = D.cover.constantTerm (D.base.trace (D.linearRep z)) ∧
      A.hom (D.linearTrace z) = A.orbitSum b := by
    have hz (n) : Iwasawa.map p D.σ (z.coeff n) = z.coeff n := by
      simpa using congrArg (·.coeff n) (RingHom.mem_eqLocus.1 hz)
    choose b hb hb' using D.exists_τ_eq_sum
    rw [← z.sum_coeff_single, Finsupp.sum]
    refine ⟨∑ n ∈ z.coeff.support, z.coeff n * b n, ?_, ?_⟩
    · simp only [map_sum, linearRep_single, map_smul, smul_eq_mul, D.cover.constantTerm_map_mul,
        map_mul, hb]
    · simp only [map_sum, linearTrace_single, map_mul, A.orbitSum_mul (hz _), hb']
      rfl
  obtain ⟨d, hd⟩ := D.cover.exists_map_eq_constantTerm (D.base.trace f')
  have := A.pow_dvd_orbitSum_of_map_eq_zero (a := b - (a + p • d)) (by
    simp only [map_sub, hb, hf, Nat.cast_smul_eq_nsmul, map_add, map_nsmul, ha, hd, sub_self])
  rwa [map_sub, map_add, map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, add_zero, ← hb'] at this

private theorem exists_det_ne_zero [IsDomain V] (hq : IsGoodPrime D.j q) :
    ∃ z z' : Fin p × Fin p × Fin (D.base.rank - 2) × Fin (D.base.rank - 2) →
      MonoidAlgebra (Iwasawa p T) C, A.hom (Matrix.of fun a b => D.linearTrace (z a * z' b)).det ≠ 0 := by
  obtain ⟨s, hsq, hs, F, F', hF⟩ := D.exists_dual_families hq
  choose u huq hu z hz g hg using D.exists_mem_invariantSubring hq
  let t := A.step A.index
  let y := Iwasawa.of p (D.cover.up (.inr (A.index, 0)))
  have ht : t ^ (p - 1) ≠ 0 := pow_ne_zero _ A.ne_zero
  choose μ hμ using fun n : ℕ => A.pow_dvd_orbitSum (y ^ n)
  have hμ' {n} (hn : n ≤ p - 1) : μ n = if n = p - 1 then -1 else 0 :=
    mul_left_cancel₀ ht ((hμ n).symm.trans (A.orbitSum_pow _ hn))
  let L : Matrix (Fin p) (Fin p) V := .of fun e e' => μ (e + (p - 1 - e'))
  have hL : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L fun e e' (h : e < e') =>
      (hμ' (by omega)).trans (ite_eq_right (by omega))]
    refine IsUnit.prod_univ_iff.2 fun e => ?_
    rw [show L e e = -1 from (hμ' (by omega)).trans (ite_eq_left (by omega))]
    exact isUnit_one.neg
  let f (a : Fin p × _) := Iwasawa.map p D.j (y ^ (a.1 : ℕ)) • F a.2
  let f' (b : Fin p × _) := Iwasawa.map p D.j (y ^ (p - 1 - b.1)) • F' b.2
  let G := (Matrix.diagonal fun a => A.hom (u (f a))) * (Matrix.blockDiagonal fun _ => A.hom s • L) *
    Matrix.diagonal fun b => A.hom (u (f' b))
  have hG : IsUnit G.det := by
    simp only [G, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_blockDiagonal, Matrix.det_smul,
      IsUnit.mul_iff, IsUnit.prod_univ_iff]
    exact ⟨⟨fun _ => A.isUnit _ (huq _), fun _ => ⟨(A.isUnit _ hsq).pow _, hL⟩⟩,
      fun _ => A.isUnit _ (huq _)⟩
  have key (a b) : ∃ w, A.hom (D.linearTrace (z (f a) * z (f' b))) = t ^ (p - 1) * (G a b + t * w) := by
    obtain ⟨w, hw⟩ := D.pow_dvd_linearTrace_sub A (mul_mem (hz (f a)) (hz (f' b)))
      (f := (Iwasawa.map p D.j (u (f a)) • f a) * (Iwasawa.map p D.j (u (f' b)) • f' b))
      (f' := (Iwasawa.map p D.j (u (f a)) • f a) * g (f' b) + g (f a) * D.linearRep (z (f' b)))
      (by simp only [map_mul, hg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module)
      (a := u (f a) * (u (f' b) * ((if a.2 = b.2 then s else 0) * y ^ (a.1 + (p - 1 - b.1))))) (by
        generalize u (f a) = v, u (f' b) = v'
        simp only [f, f', smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul,
          D.cover.constantTerm_map_mul, hF, map_mul, pow_add]
        ring)
    refine ⟨w, ?_⟩
    rw [eq_add_of_sub_eq hw, A.orbitSum_mul (hu _), A.orbitSum_mul (hu _)]
    simp only [G, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.blockDiagonal_apply]
    split_ifs <;> simp only [A.orbitSum_mul hs, hμ, L, t, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, zero_mul, map_zero] <;> ring
  choose w hw using key
  refine ⟨fun a => z (f a), fun b => z (f' b), ?_⟩
  rw [RingHom.map_det, show A.hom.mapMatrix (.of fun a b => D.linearTrace (z (f a) * z (f' b))) =
    t ^ (p - 1) • (G + t • .of w) from Matrix.ext hw, Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ ht) fun h0 => A.not_isUnit (isUnit_of_dvd_unit ?_ hG)
  rw [← Ideal.Quotient.eq_zero_iff_dvd, ← map_zero (Ideal.Quotient.mk _), ← h0, RingHom.map_det,
    RingHom.map_det]
  exact congrArg _ (Matrix.ext fun a b => by simp [t])

theorem hasCoprimeDiscriminants : HasCoprimeDiscriminants (p * r) D.τ := by
  classical
  intro h H
  by_contra hh
  have := D.cover.isFree_up
  obtain ⟨q, hq, hle⟩ := D.cover.exists_isGoodPrime_ge
    (I := .span (({(p : Iwasawa p T), h} : Finset _) : Set (Iwasawa p T)))
    (Ideal.subset_span (by simp)) <| by
      refine (Ideal.height_span_le_card_of_span_ne_top (ne_top_of_le_ne_top
        (IsLocalRing.maximalIdeal.isMaximal _).ne_top ?_)).trans
        (mod_cast Finset.card_le_two.trans (by norm_num))
      rw [Ideal.span_le, Finset.coe_pair]
      exact Set.pair_subset (Iwasawa.p_mem_maximalIdeal p T) hh
  obtain ⟨V, _, _, _, A, hA⟩ := Arc.exists_hom_eq_zero D.cover D.two_le hq (h := h)
    (hle (Ideal.subset_span (by simp)))
  obtain ⟨z, z', hz⟩ := D.exists_det_ne_zero A hq
  let e : Fin (p * r) × Fin (p * r) ≃ Fin p × Fin p × Fin (D.base.rank - 2) × Fin (D.base.rank - 2) :=
    Fintype.equivOfCardEq (by simp [D.base_rank]; ring)
  rw [← Matrix.det_submatrix_equiv_self e] at hz
  exact hz (zero_dvd_iff.1 (hA ▸ map_dvd A.hom (D.dvd_det_linearTrace H (z ∘ e) (z' ∘ e))))

end Data

end MainClauses.AnabelianReciprocity.Tower.Cyclic
