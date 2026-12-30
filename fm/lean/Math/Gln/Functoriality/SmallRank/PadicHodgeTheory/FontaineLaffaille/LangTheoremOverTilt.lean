import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.Contractions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.InertiaOnTilt
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.WachModules
section

open PadicHodge PadicHodge.Z Ideal MvPolynomial
open scoped Matrix Classical

namespace TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
variable {p : ℕ} [Fact p.Prime] {N : ℕ}
theorem fin_ord (c : (AlgebraicClosure (ZMod p))ˣ) : IsOfFinOrder c := by
  let K := IntermediateField.adjoin (ZMod p) {c.val}
  have : FiniteDimensional (ZMod p) K := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : Finite K := Module.finite_of_finite (ZMod p)
  have := Fintype.ofFinite K
  have h := FiniteField.pow_card_sub_one_eq_one (⟨c.val, IntermediateField.mem_adjoin_simple_self _ _⟩ : K)
    fun e => c.ne_zero (congrArg Subtype.val e)
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨Fintype.card K - 1, by have := Fintype.one_lt_card (α := K); omega,
    Units.ext ?_⟩
  simpa using congrArg Subtype.val h
def LangEquations (p : ℕ) {R : Type} [CommRing R] (P : Matrix (Fin N) (Fin N) R) :
    Option (Fin N × Fin N) → MvPolynomial (Option (Fin N × Fin N)) R
  | none => X none * (Matrix.of fun i j => X (some (i, j))).det - 1
  | some (i, j) => X (some (i, j)) ^ p - ∑ k, X (some (i, k)) * C (P k j)
omit [Fact p.Prime] in
theorem ev_Eqs {R S : Type} [CommRing R] [CommRing S] (f : MvPolynomial (Option (Fin N × Fin N)) R →+* S)
    (P : Matrix (Fin N) (Fin N) R) :
    f (LangEquations p P none) = f (X none) * (Matrix.of fun i j => f (X (some (i, j)))).det - 1 ∧
    ∀ i j, f (LangEquations p P (some (i, j))) = f (X (some (i, j))) ^ p - ∑ k, f (X (some (i, k))) * f (C (P k j)) :=
  ⟨by rw [LangEquations, map_sub, map_mul, RingHom.map_det, map_one]; rfl, fun i j => by simp [LangEquations]⟩
omit [Fact p.Prime] in
theorem map_Eqs {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (P : Matrix (Fin N) (Fin N) R) (o) :
    map f (LangEquations p P o) = LangEquations p (P.map f) o := by
  rcases o with _ | ⟨i, j⟩
  · rw [(ev_Eqs _ P).1]; simp [LangEquations]
  · rw [(ev_Eqs _ P).2]; simp [LangEquations]
theorem ex_pt (F R : Type) [Field F] [CommRing R] [Nontrivial R] [Algebra F R] [Algebra.FiniteType F R] :
    Nonempty (R →+* AlgebraicClosure F) := by
  obtain ⟨m, hm⟩ := exists_maximal R
  let _ := Ideal.Quotient.field m
  have : Module.Finite F (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing _ _
  exact ⟨(IsAlgClosed.lift (R := F) (S := R ⧸ m)).toRingHom.comp (Ideal.Quotient.mk m)⟩
theorem lang {K : Type} [Field K] [IsAlgClosed K] [CharP K p] (P : Matrix (Fin N) (Fin N) K) (hP : P.det ≠ 0) :
    ∃ Y : Matrix (Fin N) (Fin N) K, Y.det ≠ 0 ∧ ∀ i j, Y i j ^ p = (Y * P) i j := by
  by_contra hn
  have h1 : zeroLocus K (span (Set.range (LangEquations p P))) = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hn (by
    have h := fun o => hx _ (subset_span ⟨o, rfl⟩)
    have e := ev_Eqs (p := p) (aeval (R := K) x).toRingHom P
    refine ⟨Matrix.of fun i j => x (some (i, j)), fun h0 => ?_, fun i j => ?_⟩
    · have := e.1.symm.trans (h none)
      simp [h0] at this
    · simpa [sub_eq_zero, Matrix.mul_apply] using (e.2 i j).symm.trans (h (some (i, j))))
  have h2 := vanishingIdeal_zeroLocus_eq_radical (K := K) (span (Set.range (LangEquations p P)))
  rw [h1, vanishingIdeal_empty, eq_comm, radical_eq_top, eq_top_iff_one, mem_span_range_iff_exists_fun] at h2
  obtain ⟨g, hg⟩ := h2
  let _ := ZMod.algebra K p
  let s : Set K := (Set.range fun x : Fin N × Fin N => P x.1 x.2) ∪ {P.det⁻¹} ∪ ⋃ o, ((g o).coeffs : Set K)
  have hs : s.Finite := ((Set.finite_range _).union (Set.finite_singleton _)).union
    (Set.finite_iUnion fun o => Finset.finite_toSet _)
  let R := Algebra.adjoin (ZMod p) s
  have : Algebra.FiniteType (ZMod p) R := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨s, hs, rfl⟩)
  obtain ⟨ψ⟩ := ex_pt (ZMod p) R
  let P0 : Matrix (Fin N) (Fin N) R := Matrix.of fun i j =>
    ⟨P i j, Algebra.subset_adjoin (.inl (.inl ⟨(i, j), rfl⟩))⟩
  have hP0 : P0.map R.val.toRingHom = P := rfl
  choose g0 hg0 using fun o => (mem_range_map_iff_coeffs_subset (f := R.val.toRingHom) (x := g o)).2
    fun x hx => ⟨⟨x, Algebra.subset_adjoin (.inr (Set.mem_iUnion.2 ⟨o, hx⟩))⟩, rfl⟩
  have h3 : ∑ o, g0 o * LangEquations p P0 o = 1 := map_injective R.val.toRingHom Subtype.val_injective (by
    simp only [map_sum, map_mul, hg0, map_Eqs, hP0, map_one, hg])
  have h4 : IsUnit P0.det := IsUnit.of_mul_eq_one ⟨P.det⁻¹, Algebra.subset_adjoin (.inl (.inr rfl))⟩
    (Subtype.ext (by
      have := R.val.toRingHom.map_det P0
      rw [RingHom.mapMatrix_apply, hP0] at this
      exact (congrArg (· * P.det⁻¹) this).trans (mul_inv_cancel₀ hP)))
  obtain ⟨u, hu⟩ : IsUnit (P0.map ψ)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact h4.map ψ
  obtain ⟨Y, hY⟩ := LarsenPink.lang_lin (Fact.out : p.Prime) fin_ord 1 one_pos u⁻¹
  have h5 : Y.val.map (· ^ p ^ 1) = (P0.map ψ)ᵀ * Y.val := by
    conv_rhs => rw [← hY, ← hu, Units.mul_inv_cancel_left]
  let x : Option (Fin N × Fin N) → AlgebraicClosure (ZMod p) := fun o => o.elim Y.val.det⁻¹ fun a => Y.val a.2 a.1
  have e := ev_Eqs (p := p) (eval₂Hom ψ x) P0
  have h6 : ∀ o, eval₂Hom ψ x (LangEquations p P0 o) = 0 := fun o => by
    rcases o with _ | ⟨i, j⟩
    · rw [e.1]
      simp only [coe_eval₂Hom, eval₂_X, x, Option.elim]
      rw [show (Matrix.of fun i j => Y.val j i) = Y.valᵀ from rfl, Matrix.det_transpose,
        inv_mul_cancel₀ Y.det_ne_zero, sub_self]
    · have := congrFun (congrFun h5 j) i
      rw [e.2]
      simpa [x, Matrix.mul_apply, sub_eq_zero, mul_comm] using this
  have := congrArg (eval₂Hom ψ x) h3
  simp only [map_sum, map_mul, h6, mul_zero, Finset.sum_const_zero, map_one] at this
  exact zero_ne_one this
theorem lang_exists_frobenius_solution (P : Matrix (Fin N) (Fin N) (Fl p)) (hP : P.det ≠ 0) :
    ∃ Y : Matrix (Fin N) (Fin N) (Fl p), Y.det ≠ 0 ∧ Y.map (frobenius _ p) = Y * P := by
  have := LarsenPink.TameInertiaTriangularForm.closed_C (fl1 (p := p))
  have inj := IsFractionRing.injective (Fl p) (Cfl p)
  obtain ⟨Y, h1, h2⟩ := lang (p := p) (P.map (algebraMap _ (Cfl p))) (by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; simpa using hP)
  obtain ⟨G, hG⟩ := sol_int fl1 (J := Unit) id Function.surjective_id (fun _ => Y) (fun _ => P) fun _ => h2
  refine ⟨G (), fun h => h1 ?_, Matrix.ext fun i j => inj ?_⟩
  · rw [← hG (), ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  · have := h2 i j
    rw [← hG (), ← Matrix.map_mul] at this
    simpa [frobenius_def] using this
end
end TameTaylorWilesSystems.AinfFrobeniusEquations
end
section

open PadicHodge PadicHodge.Z Ideal BreuilKisin.GaloisInvariantsOfPeriods
open scoped Matrix Classical

namespace TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
theorem vecMul_cancel_of_det_ne_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) (Fl p)} (h : M.det ≠ 0) {x y} (e : x ᵥ* M = y ᵥ* M) :
    x = y := by
  by_contra hn
  exact h (Matrix.exists_vecMul_eq_zero_iff.1 ⟨x - y, sub_ne_zero.2 hn, by rw [Matrix.sub_vecMul, e, sub_self]⟩)
theorem fix_row {N : ℕ} {M Y : Matrix (Fin N) (Fin N) (Fl p)} (h : M.det ≠ 0) (hY : Y.det ≠ 0)
    (e : Y.map (frobenius _ p) = Y * M) {x : Fin N → Fl p} (hx : frobenius _ p ∘ x = x ᵥ* M) :
    ∃ z : Fin N → ℤ, x = ∑ j, z j • Y j := by
  have h1 : (x ᵥ* Y.adjugate) ᵥ* Y = Y.det • x := by
    rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
  generalize x ᵥ* Y.adjugate = a at h1
  have h2 : (frobenius _ p ∘ a) ᵥ* Y.map (frobenius _ p) = Y.det ^ p • (frobenius _ p ∘ x) := funext fun j => by
    rw [← RingHom.map_vecMul, h1]; simp [frobenius_def, mul_pow]
  rw [e, hx, ← Matrix.vecMul_vecMul, ← Matrix.smul_vecMul] at h2
  have h3 := vecMul_cancel_of_det_ne_zero h h2
  rw [integerTilt_pow_p_eq_pow_pred_mul, mul_smul, ← h1, ← Matrix.smul_vecMul] at h3
  choose z hz using fun j => exists_eq_mul_int_of_pow_eq_pow_mul hY (congrFun (vecMul_cancel_of_det_ne_zero hY h3) j)
  refine ⟨z, funext fun i => mul_left_cancel₀ hY ?_⟩
  have := congrFun h1 i
  simp only [Matrix.vecMul, dotProduct, hz, Pi.smul_apply, smul_eq_mul] at this
  rw [← this]
  simp [Finset.mul_sum, mul_assoc]

theorem lang_k {S k I : Type} [CommRing S] [Field k] [Algebra k S] [Finite k] [Fintype I] {φ : S →+* S}
    {τ : Fl p →* S} {c : S →+ I → Fl p} (h : NullSequenceCoordinates φ τ c) (hk : ∀ a, φ (algebraMap k S a) = algebraMap k S a)
    (hc : Nat.card k = p ^ Fintype.card I) {y : Fl p} (hy : y ≠ 0)
    {P : Matrix (Fin n) (Fin n) S} (hP : HasScaledRightInverse (τ y) P) :
    ∃ (Y : Matrix (Fin n) (Fin n) S) (x : Fl p), x ≠ 0 ∧ Y.map φ = Y * P ∧ HasScaledRightInverse (τ x) Y := by
  obtain ⟨P', hP⟩ := hP
  let ε : Fin (n * Fintype.card I) ≃ Fin n × I := Fintype.equivOfCardEq (by simp)
  let C0 : (Fin n → S) →+ (Fin (n * Fintype.card I) → Fl p) :=
    AddMonoidHom.mk' (fun v j => c (v (ε j).1) (ε j).2) fun a b => by ext j; simp
  let C := AddEquiv.ofBijective C0 ⟨(injective_iff_map_eq_zero _).2 fun v hv => funext fun i =>
    h.inj _ (funext fun l => by simpa [C0] using congrFun hv (ε.symm (i, l))), fun x => by
      choose v hv using fun i => h.surj (fun l => x (ε.symm (i, l))) fun _ => Set.toFinite _
      exact ⟨v, funext fun j => by simp [C0, hv]⟩⟩
  have C1 : ∀ b v, C (τ b • v) = b • C v := fun b v => funext fun j => h.lin _ _ _
  have C2 : ∀ v, C (φ ∘ v) = frobenius _ p ∘ C v := fun v => funext fun j => h.phi _ _
  have C3 : ∀ b x, C.symm (b • x) = τ b • C.symm x := fun b x => C.injective (by simp [C1])
  let L : (Fin (n * Fintype.card I) → Fl p) →ₗ[Fl p] (Fin (n * Fintype.card I) → Fl p) :=
    { toFun := fun x => C (C.symm x ᵥ* P)
      map_add' := fun a b => by simp [Matrix.add_vecMul]
      map_smul' := fun b x => by simp [C3, Matrix.smul_vecMul, C1] }
  let M := LinearMap.toMatrixRight' L
  have hM : ∀ v, C v ᵥ* M = C (v ᵥ* P) := fun v => by
    have := LinearMap.congr_fun (LinearMap.toMatrixRight'.symm_apply_apply L) (C v)
    exact this.trans (congrArg (fun w => C (w ᵥ* P)) (C.symm_apply_apply v))
  have dM : M.det ≠ 0 := fun h0 => by
    obtain ⟨x, h1, h2⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    obtain ⟨v, rfl⟩ := C.surjective x
    rw [hM, EmbeddingLike.map_eq_zero_iff] at h2
    have := congrArg (fun w => C (w ᵥ* P')) h2
    simp only [Matrix.vecMul_vecMul, hP, Matrix.vecMul_smul, Matrix.vecMul_one, C1, Matrix.zero_vecMul, map_zero,
      smul_eq_zero] at this
    exact this.elim hy h1
  obtain ⟨Y, dY, hY⟩ := lang_exists_frobenius_solution M dM
  let V : Submodule k (Fin n → S) :=
    { carrier := {v | φ ∘ v = v ᵥ* P}
      add_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq] at *
        rw [Matrix.add_vecMul, ← ha, ← hb]; ext; simp
      zero_mem' := by ext; simp
      smul_mem' := fun a v hv => by
        rw [Set.mem_ofPred_eq] at *
        rw [← algebraMap_smul S, Matrix.smul_vecMul, ← hv]; ext; simp [Algebra.smul_def, hk] }
  have hV : ∀ j, C.symm (Y j) ∈ V := fun j => C.injective (by
    rw [C2, ← hM, C.apply_symm_apply]
    exact congrFun hY j)
  let f : (Fin (n * Fintype.card I) → ZMod p) → V := fun u => ∑ j, (u j).val • ⟨_, hV j⟩
  have hf : Function.Surjective f := fun v => by
    obtain ⟨z, hz⟩ := fix_row dM dY hY (x := C v) (by rw [← C2, hM]; exact congrArg C v.2)
    refine ⟨fun j => z j, Subtype.ext (C.injective ?_)⟩
    rw [hz]
    simp only [f, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul_of_tower, map_sum, map_nsmul, C.apply_symm_apply]
    refine Finset.sum_congr rfl fun j _ => funext fun i => ?_
    simp only [Pi.smul_apply, nsmul_eq_mul, zsmul_eq_mul]
    congr 1
    rw [← map_natCast (ZMod.castHom (dvd_refl p) (Fl p)), ZMod.natCast_zmod_val, map_intCast]
  have : Finite V := .of_surjective f hf
  have : Module.Finite k V := .of_finite
  have hd : Module.finrank k V ≤ n := by
    have h1 := Nat.card_le_card_of_surjective f hf
    rw [Module.natCard_eq_pow_finrank (K := k), Nat.card_fun, Nat.card_zmod, Nat.card_fin, mul_comm, pow_mul,
      ← hc] at h1
    exact (Nat.pow_le_pow_iff_right Finite.one_lt_card).1 h1
  let b := Module.finBasis k V
  let Yk : Matrix (Fin n) (Fin n) S := Matrix.of fun i =>
    if h : i.val < Module.finrank k V then (b ⟨i, h⟩).val else 0
  have h1 : ∀ v : V, v.val ∈ Submodule.span S (Set.range Yk) := fun v => by
    rw [← b.sum_repr v, AddSubmonoidClass.coe_finsetSum]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span
      ⟨⟨i, i.2.trans_le hd⟩, dif_pos i.2⟩)
  have h2 : ∀ v, τ Y.det • v ∈ Submodule.span S (Set.range Yk) := fun v => by
    have e : Y.det • C v = ∑ j, (C v ᵥ* Y.adjugate) j • Y j := by
      rw [← Matrix.vecMul_eq_sum, Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
    rw [← C.symm_apply_apply (_ • v), C1, e, map_sum]
    exact Submodule.sum_mem _ fun j _ => by rw [C3]; exact Submodule.smul_mem _ _ (h1 ⟨_, hV j⟩)
  choose Z hZ using fun i => (Submodule.mem_span_range_iff_exists_fun S).1
    (h2 ((1 : Matrix (Fin n) (Fin n) S) i))
  refine ⟨Yk, Y.det, dY, funext fun i => ?_, Matrix.of Z, swap (h.nzd dY) (funext fun i => ?_)⟩
  · change φ ∘ Yk i = Yk i ᵥ* P
    by_cases h : i.val < Module.finrank k V
    · rw [show Yk i = _ from dif_pos h]; exact (b _).2
    · rw [show Yk i = _ from dif_neg h]; exact V.zero_mem
  · exact (Matrix.vecMul_eq_sum _ _).trans (hZ i)

variable {k : Type} [Field k] [Algebra ℤ_[p] k] [Module.Finite ℤ_[p] k]
def τR (k : Type) [CommRing k] [Algebra ℤ_[p] k] : Fl p →* AinfWithCoefficients p k :=
  (iR p k).toMonoidHom.comp (WittVector.teichmuller p)
theorem iR_eq_tauR_c0_of_char {k : Type} [CommRing k] [Algebra ℤ_[p] k] (hp : (p : k) = 0) (a : Ainf p) :
    iR p k a = τR k (c0 a) := by
  obtain ⟨b, hb⟩ := split_p a
  conv_lhs => rw [hb, map_add, map_mul, map_natCast, ← map_natCast (aR p k), hp, map_zero, zero_mul, add_zero]
  rfl
theorem finite_and_exists_coordinates (hp : (p : k) = 0) : Finite k ∧ ∃ (d : ℕ) (c : AinfWithCoefficients p k →+ Fin d → Fl p),
    NullSequenceCoordinates (fR p k) (τR k) c ∧ Nat.card k = p ^ d := by
  have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  let _ := ZMod.algebra k p
  let _ : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra
  have : IsScalarTower ℤ_[p] (ZMod p) k := .of_algebraMap_eq' (LarsenPink.TameInertiaTriangularForm.padicInt_ringHom_ext_of_charP _ _)
  have : Module.Finite (ZMod p) k := .of_restrictScalars_finite ℤ_[p] _ _
  refine ⟨Module.finite_of_finite (ZMod p), Module.finrank (ZMod p) k, ?_⟩
  let b := Module.finBasis (ZMod p) k
  have hs : ∀ (z : ℤ_[p]) (a : k), z • a = PadicInt.toZMod z • a := fun z a => (algebraMap_smul (ZMod p) z a).symm
  have h : IsCyclicDecomposition b fun _ => (p : ℤ_[p]) := ⟨fun a => ⟨fun i => (b.repr a i).val, by simp [hs]⟩, fun z => by
    simp only [hs]
    have hd : ∀ w : ℤ_[p], (p : ℤ_[p]) ∣ w ↔ PadicInt.toZMod w = 0 := fun w => by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, mem_span_singleton]
    simp only [hd]
    exact ⟨Fintype.linearIndependent_iff.1 b.linearIndependent _, fun h => by simp [h]⟩⟩
  have he : ∀ b1 b2 : _ → Ainf p, ss b b1 = ss b b2 ↔ ∀ i, c0 (b1 i) = c0 (b2 i) := fun b1 b2 => by
    rw [h.tensorSum_eq_iff]
    simp only [map_natCast, p_dvd_iff, map_sub, sub_eq_zero]
  choose s hs using h.tensorSum_surjective
  have hc : ∀ b1 i, c0 (s (ss b b1) i) = c0 (b1 i) := fun b1 => (he _ _).1 (hs _).symm
  let c : AinfWithCoefficients p k →+ Fin _ → Fl p := AddMonoidHom.mk' (fun r i => c0 (s r i)) fun x y => funext fun i => by
    have := hc (s x + s y) i
    rw [map_add, ← hs, ← hs] at this
    exact this.trans (map_add c0 _ _)
  refine ⟨c, ⟨fun r hr => ?_, fun x r i => ?_, fun r i => ?_, fun x => ?_, fun _ _ => Set.toFinite _,
    fun x _ => ⟨ss b fun i => tm (x i), funext fun i => (hc _ i).trans (coeffZero_teichmuller _)⟩⟩, ?_⟩
  · rw [hs r, ← map_zero (ss b), he]
    exact fun i => (congrFun hr i).trans (map_zero c0).symm
  · conv_lhs => rw [hs r]
    exact (congrArg (c · i) (mul_tensorSum _ _ _)).trans ((hc _ i).trans (by rw [map_mul, coeffZero_teichmuller]; rfl))
  · conv_lhs => rw [hs r, frobenius_R_ss]
    exact hc _ i
  · exact (fR_i _).trans (by rw [frobenius_teichmuller_ainf₂, tiltTeichmuller_pow, map_pow]; rfl)
  · rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
end
end TameTaylorWilesSystems.AinfFrobeniusEquations
end
section

open PadicHodge PadicHodge.Z PadicHodge.O TameTaylorWilesSystems.AinfFrobeniusEquations Ideal
open scoped Matrix Classical

namespace TameTaylorWilesSystems.Fr
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

def morOfPiA : Mor p A A := ⟨AlgHom.id _ _, piA p, pi_J⟩
abbrev PiR (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A] : AinfWithCoefficients p A →+* AinfWithCoefficients p A :=
  (morOfPiA (p := p) (A := A)).R
theorem pi_apply_ainf_inclusion (b : Ainf p) : PiR p A (iR p A b) = iR p A (piA p b) := Mor.morphism_map_ainf _ _
theorem pi_apply_coeff_inclusion (a : A) : PiR p A (aR p A a) = aR p A a := Mor.morphism_map_coeff _ _
theorem c0_piA (b : Ainf p) : c0 (piA p b) = pi0 p (c0 b) := WittVector.map_coeff _ _ _
theorem c0_σA (g : Γ p) (b : Ainf p) : c0 (σA g b) = σF g (c0 b) := WittVector.map_coeff (σF g) b 0
theorem τR_zero : τR A (0 : Fl p) = 0 := by simp [τR]
theorem tiltNorm_pow_sub_one_lt_one : nF (ep p ^ p - 1) < 1 := by
  rw [tiltNorm_sub_lt_one_iff_untilt, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, map_one, sub_self, norm_zero]; exact one_pos

section
variable (hp : (p : A) = 0)
include hp
theorem Pi_mu : PiR p A (μR p A) = 0 := by
  rw [pi_apply_ainf_inclusion, iR_eq_tauR_c0_of_char hp, c0_piA, mu, coeffZero_teichmuller_sub_one, pi0_small.2 tiltNorm_pow_sub_one_lt_one, τR_zero]

theorem Pi_g [Module.Finite ℤ_[p] A] {g : Γ p} (hg : Deg g 0 0) (r : AinfWithCoefficients p A) :
    PiR p A (gR A g r) = PiR p A r := by
  obtain ⟨N, e, d, hc⟩ := ex_co (p := p) (A := A)
  obtain ⟨b, rfl⟩ := hc.tensorSum_surjective r
  simp only [ss_apply, map_sum, map_mul, galois_coeffInclusion, galois_ainfInclusion, pi_apply_coeff_inclusion, pi_apply_ainf_inclusion]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [iR_eq_tauR_c0_of_char hp, iR_eq_tauR_c0_of_char hp, c0_piA, c0_piA, c0_σA, fl1.pi0_σ, inertia_fixes_residue_section hg]
end

section
variable {A : Type} [Field A] [Algebra ℤ_[p] A] [Finite A]
theorem module_finite_padicInt₂ : Module.Finite ℤ_[p] A := Module.Finite.of_finite

theorem lang_unit (u : (AinfWithCoefficients p A)ˣ) : ∃ s : (AinfWithCoefficients p A)ˣ, fR p A s = s * u := by
  have hp : (p : A) = 0 := FB.p_zero
  have := module_finite_padicInt₂ (p := p) (A := A)
  obtain ⟨_, d, c, hc, hd⟩ := finite_and_exists_coordinates (p := p) (k := A) hp
  let _ := (aR p A).toAlgebra
  have key : ∀ v : (AinfWithCoefficients p A)ˣ, ∃ (y : AinfWithCoefficients p A) (x : Fl p) (q : AinfWithCoefficients p A), x ≠ 0 ∧
      fR p A y = y * v ∧ y * q = τR A x := by
    intro v
    obtain ⟨Y, x, hx, h1, Q, h2⟩ := lang_k (n := 1) hc fR_a (by simpa using hd) (y := 1) one_ne_zero
      (P := Matrix.of fun _ _ => (v : AinfWithCoefficients p A))
      ⟨Matrix.of fun _ _ => ((v⁻¹ : (AinfWithCoefficients p A)ˣ) : AinfWithCoefficients p A), by
        ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, τR]⟩
    refine ⟨Y 0 0, x, Q 0 0, hx, ?_, ?_⟩
    · have := congrFun (congrFun h1 0) 0; simpa [Matrix.mul_apply] using this
    · have := congrFun (congrFun h2 0) 0; simpa [Matrix.mul_apply] using this
  obtain ⟨y, x, q, hx, h1, h2⟩ := key u
  obtain ⟨y', x', q', hx', h1', h2'⟩ := key u⁻¹
  obtain ⟨b, hb⟩ := R_inv 0 (y * y') (by
    rw [map_mul, h1, h1', pow_zero, one_mul, mul_mul_mul_comm, Units.mul_inv, mul_one])
  rw [pow_zero, one_mul] at hb
  have : Nontrivial (AinfWithCoefficients p A) := coeffInclusion_injective.nontrivial
  have hb0 : b ≠ 0 := by
    rintro rfl
    have e : τR A (x * x') = 0 := by
      rw [map_mul, ← h2, ← h2', mul_mul_mul_comm, hb, map_zero, zero_mul]
    have nz := mem_nonZeroDivisors_of_coeff_ne_zero (A := A) (β := tm (x * x')) (by rw [coeffZero_teichmuller]; exact mul_ne_zero hx hx')
    exact nonZeroDivisors.ne_zero nz e
  have hu : IsUnit (y * y') := hb ▸ (isUnit_iff_ne_zero.2 hb0).map (aR p A)
  exact ⟨(isUnit_of_mul_isUnit_left hu).unit, by simpa using h1⟩
end

theorem pi0_e (g : Γ p) {e : Ainf p} (he : mu p * e = σA g (mu p)) :
    pi0 p (c0 e) = c0 (zA (chi g)) := by
  set v := ep p ^ p - 1 with hv
  have v0 : v ≠ 0 := eps_ne (p := p)
  have nv : 0 < nF v := lt_of_le_of_ne (tiltNorm_nonneg₄ v) (Ne.symm fun h => v0 ((fl1.zero v).1 h))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one nv (tiltNorm_pFlat_lt_one₂ (p := p) fl1)
  set a := (PadicInt.toZModPow (k + 1) (cyclotomicCharacter (Qp p) p g.toRingEquiv).val).val
  obtain ⟨z, hz⟩ := fl1.epsilonGaloisAction g (k + 1)
  have e1 : c0 (mu p) = v := by rw [mu, coeffZero_teichmuller_sub_one]
  have e2 := congrArg c0 he
  rw [map_mul, e1, c0_σA, mu, coeffZero_teichmuller_sub_one, map_sub, map_one] at e2
  set G := ∑ i ∈ Finset.range a, (ep p ^ p) ^ i
  have e3 : v * (c0 e - G) = pb p ^ (k + 1) * z := by
    rw [mul_sub, e2, ← hz, hv, mul_comm (ep p ^ p - 1), geom_sum_mul]; ring
  have e4 : nF (c0 e - G) < 1 := by
    have np : ∀ (x : Fl p) (m : ℕ), nF (x ^ m) = nF x ^ m := fun x m => by simp [nF]
    have := congrArg nF e3
    rw [fl1.mul, fl1.mul, np] at this
    have h1 : nF (pb p) ^ (k + 1) * nF z ≤ nF (pb p) ^ k := by
      rw [pow_succ, mul_assoc]
      exact mul_le_of_le_one_right (pow_nonneg (tiltNorm_nonneg₄ _) _)
        (mul_le_one₀ (tiltNorm_le_one₃ _) (tiltNorm_nonneg₄ _) (tiltNorm_le_one₃ _))
    by_contra hc
    replace hc := not_lt.1 hc
    nlinarith [tiltNorm_nonneg₄ (c0 e - G)]
  have e5 : pi0 p (ep p ^ p) = 1 := by
    have := pi0_small.2 (tiltNorm_pow_sub_one_lt_one (p := p))
    rwa [map_sub, map_one, sub_eq_zero] at this
  have e6 : pi0 p (c0 e) = a := by
    have := pi0_small.2 e4
    rw [map_sub, sub_eq_zero] at this
    rw [this, map_sum]
    simp [map_pow, e5]
  rw [e6]
  have hz : (c0.comp zA : ℤ_[p] →+* Fl p) = (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k))
      (Fl p)).comp (PadicInt.toZModPow (k + 1)) := LarsenPink.TameInertiaTriangularForm.padicInt_ringHom_ext_of_charP _ _
  have := congrArg (fun f => f (chi g)) hz
  simp only [RingHom.comp_apply, ZMod.castHom_apply] at this
  rw [this, ← ZMod.natCast_val]
  rfl

theorem iR_zA_eq_aR_algebraMap (z : ℤ_[p]) : iR p A (zA z) = aR p A (algebraMap ℤ_[p] A z) := by
  have := ss_zA_eq_aR_sum (p := p) (e := fun _ : Unit => (1 : A)) (fun _ => z)
  simpa [ss_apply, Algebra.smul_def] using this

theorem Pi_e (hp : (p : A) = 0) (g : Γ p) {e : Ainf p} (he : mu p * e = σA g (mu p)) :
    PiR p A (iR p A e) = aR p A (algebraMap ℤ_[p] A (chi g)) := by
  rw [pi_apply_ainf_inclusion, iR_eq_tauR_c0_of_char hp, c0_piA, pi0_e g he, ← iR_eq_tauR_c0_of_char hp, iR_zA_eq_aR_algebraMap]

section
variable {A : Type} [Field A] [Algebra ℤ_[p] A] [Finite A]
theorem rk1 {x : A} (hx : x ≠ 0) {m H : ℕ} {χ : A} {y y' w : AinfWithCoefficients p A}
    (phi : fR p A y = y * (aR p A x * iR p A (qt p) ^ m)) (inv : y * y' = μR p A ^ H)
    {g : Γ p} (hg : Deg g 0 0) (gal : aR p A χ * gR A g y = y * (1 + μR p A ^ (p - 1) * w)) :
    χ * algebraMap ℤ_[p] A (chi g) ^ m = 1 := by
  have hp : (p : A) = 0 := FB.p_zero
  have := module_finite_padicInt₂ (p := p) (A := A)
  have : Nontrivial (AinfWithCoefficients p A) := coeffInclusion_injective.nontrivial
  have hu : IsUnit (aR p A x⁻¹ * iR p A (ww p) ^ m) :=
    ((isUnit_iff_ne_zero.2 (inv_ne_zero hx)).map _).mul ((isUnit_ww.map _).pow _)
  obtain ⟨s0, hs⟩ := lang_unit hu.unit
  set s : AinfWithCoefficients p A := (s0 : AinfWithCoefficients p A) with hs0
  have hr : fR p A (y * s) = qR p A ^ m * (y * s) := by
    rw [map_mul, phi, hs, IsUnit.unit_spec, qR, qq_eq_ww_mul_qt, map_mul, mul_pow]
    have : aR p A x * aR p A x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    linear_combination (y * s * iR p A (qt p) ^ m * iR p A (ww p) ^ m) * this
  obtain ⟨a, ha⟩ := R_inv m (y * s) hr
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_zero] at ha
    have y0 : y = 0 := by simpa [s] using congrArg (· * ((s0⁻¹ : (AinfWithCoefficients p A)ˣ) : AinfWithCoefficients p A)) ha
    exact nonZeroDivisors.ne_zero (mu_pow_mem_nonZeroDivisors (p := p) (A := A) H) (by rw [← inv, y0, zero_mul])
  obtain ⟨u', hu'⟩ := σ_mu (p := p) g
  have E1 : gR A g y * gR A g s = (μR p A * iR p A u') ^ m * aR p A a := by
    rw [← map_mul, ha, map_mul, map_pow, galois_coeffInclusion, galois_ainfInclusion, ← hu', map_mul]
  have B : μR p A ^ m * (aR p A χ * iR p A u' ^ m * aR p A a * s -
      aR p A a * (1 + μR p A ^ (p - 1) * w) * gR A g s) = 0 := by
    linear_combination (-(aR p A χ * s)) * E1 + (s * gR A g s) * gal +
      ((1 + μR p A ^ (p - 1) * w) * gR A g s) * ha
  have B' := (mul_right_mem_nonZeroDivisors_eq_zero_iff (mu_pow_mem_nonZeroDivisors m)).1 (by rwa [mul_comm] at B)
  have C := congrArg (PiR p A) B'
  simp only [map_sub, map_mul, map_pow, map_add, map_one, map_zero, pi_apply_coeff_inclusion, Pi_e hp g hu', Pi_mu hp,
    Pi_g hp hg, zero_pow (show p - 1 ≠ 0 by have := (Fact.out : p.Prime).two_le; omega), zero_mul,
    add_zero, mul_one] at C
  rw [← map_pow, ← map_mul, ← map_mul, ← sub_mul] at C
  have C' := (((s0.isUnit).map (PiR p A)).mul_left_eq_zero).1 C
  rw [← map_sub] at C'
  have := coeffInclusion_injective (p := p) (A := A) (C'.trans (map_zero _).symm)
  have : a * (χ * algebraMap ℤ_[p] A (chi g) ^ m - 1) = 0 := by linear_combination this
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left a0)
end

end
end TameTaylorWilesSystems.Fr
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems.AinfFrobeniusEquations Ideal
open scoped Matrix Classical

namespace TameTaylorWilesSystems.Fr
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem det_one_add {S : Type} [CommRing S] {n : ℕ} (t : S) (W : Matrix (Fin n) (Fin n) S) :
    ∃ w, (1 + t • W).det = 1 + t * w := by
  have e : (Ideal.Quotient.mk (span {t})).mapMatrix (1 + t • W) = 1 := by
    ext i j
    simp [Matrix.one_apply, Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self t)]
  have h : Ideal.Quotient.mk (span {t}) (1 + t • W).det = Ideal.Quotient.mk (span {t}) 1 := by
    rw [RingHom.map_det, e, Matrix.det_one, map_one]
  obtain ⟨w, hw⟩ := mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
  exact ⟨w, by linear_combination -hw⟩

variable {A : Type} [Field A] [Algebra ℤ_[p] A] [Finite A] {n h : ℕ}

theorem det_of_isFontaineLaffaille {X : GL (Fin n) A} {μ : Fin n → ℕ} {ρ : Γ p → GL (Fin n) A}
    {Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (H : IsFontaineLaffaille (p := p) h X μ ρ Y) {g : Γ p} (hg : Deg g 0 0) :
    (ρ g).val.det * algebraMap ℤ_[p] A (chi g) ^ (∑ i, μ i) = 1 := by
  obtain ⟨Y', hY'⟩ := H.inv
  obtain ⟨W, hW⟩ := H.gal g
  obtain ⟨w, hw⟩ := det_one_add (μR p A ^ (p - 1)) W
  have hx : X.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit |>.ne_zero
  refine rk1 (y := Y.det) (y' := Y'.det) (H := h * n) (w := w) hx ?_ ?_ hg ?_
  · rw [RingHom.map_det, RingHom.mapMatrix_apply]
    have := congrArg Matrix.det H.phi
    erw [this]
    rw [WachFrobeniusMatrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  · have := congrArg Matrix.det hY'
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul] at this
    exact this
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, RingHom.map_det, RingHom.mapMatrix_apply,
      ← Matrix.det_mul]
    erw [hW]
    rw [Matrix.det_mul, hw]

end
end TameTaylorWilesSystems.Fr
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems.AinfFrobeniusEquations Ideal Matrix
open scoped Classical

namespace TameTaylorWilesSystems.Fr
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n n' h : ℕ}

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem isFontaineLaffaille_conj {X : GL (Fin n) A} {μ : Fin n → ℕ} {ρ : Γ p → GL (Fin n) A}
    {Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (F : IsFontaineLaffaille (p := p) h X μ ρ Y) (T : GL (Fin n) A) :
    IsFontaineLaffaille h X μ (fun g => T * ρ g * T⁻¹) (T.val.map (aR p A) * Y) where
  le := F.le
  phi := by
    rw [Matrix.map_mul]
    erw [f_aM, F.phi]
    rw [Matrix.mul_assoc]
  inv := by
    obtain ⟨Y', hY'⟩ := F.inv
    refine ⟨Y' * T⁻¹.val.map (aR p A), ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y, hY', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      ← Matrix.map_mul, Units.mul_inv, matrix_one_map_ringHom]
  gal g := by
    obtain ⟨W, hW⟩ := F.gal g
    refine ⟨W, ?_⟩
    have e : (T⁻¹.val.map (aR p A)) * T.val.map (aR p A) = 1 := by
      rw [← Matrix.map_mul, Units.inv_mul, matrix_one_map_ringHom]
    simp only [Units.val_mul, Matrix.map_mul]
    erw [g_aM]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (T⁻¹.val.map _), e, Matrix.one_mul]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (Y.map _), hW, Matrix.mul_assoc]
end

section
variable {A : Type} [Field A] [Algebra ℤ_[p] A] [Finite A]
theorem equiv_of (hmor : T.FontaineLaffailleFunctorial p) (hp : 4 * h + 7 ≤ p) {X : GL (Fin n) A} {X' : GL (Fin n') A}
    {μ : Fin n → ℕ} {μ' : Fin n' → ℕ} {ρ : Γ p → GL (Fin n) A} {ρ' : Γ p → GL (Fin n') A}
    {Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} {Y' : Matrix (Fin n') (Fin n') (AinfWithCoefficients p A)}
    {U c : Matrix (Fin n) (Fin n') A} {W : Matrix (Fin n) (Fin n') (AinfWithCoefficients p A)}
    (F : IsFontaineLaffaille (p := p) h X μ ρ Y) (F' : IsFontaineLaffaille (p := p) h X' μ' ρ' Y') (fil : Fil μ μ' U)
    (hX : U * X'.val = X.val * weightScaledMatrix p μ μ' U)
    (hc : c.map (aR p A) * Y' = Y * (U.map (aR p A) + iR p A (mu p) ^ (p - 1) • W)) :
    ∀ g, (ρ g).val * c = c * (ρ' g).val := by
  have := module_finite_padicInt₂ (p := p) (A := A)
  have hA : IsFiniteLocalPadicAlgebra p A := ⟨this, inferInstance⟩
  obtain ⟨c₂, W₂, hc₂, heq⟩ := hmor n n' h A X X' μ μ' ρ ρ' Y Y' U hA (by omega) F F' fil hX
  obtain ⟨Q', hQ'⟩ := F'.inv
  suffices e : c = c₂ by rw [e]; exact heq
  have D : (c - c₂).map (aR p A) * Y' = μR p A ^ (p - 1) • (Y * (W - W₂)) := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.sub_mul, hc, hc₂, ← Matrix.mul_sub, add_sub_add_left_eq_sub, ← smul_sub,
      Matrix.mul_smul]
  ext i j
  have nz : μR p A ∈ nonZeroDivisors (AinfWithCoefficients p A) := by simpa using mu_pow_mem_nonZeroDivisors (p := p) (A := A) 1
  have t := FB.trick (a := aR p A) nz (fun x ⟨y, hy⟩ => eq_zero_of_aR_eq_mu_mul x y hy) hQ'
    (x := fun k => (c - c₂) i k) fun k => by
      have e := congrFun (congrFun D i) k
      rw [Matrix.smul_apply, smul_eq_mul] at e
      change μR p A ^ (h + 1) ∣ ((c - c₂).map (aR p A) * Y') i k
      rw [e]
      exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  simpa [sub_eq_zero] using congrFun t j
end

end
end TameTaylorWilesSystems.Fr
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems.AinfFrobeniusEquations Matrix

namespace TameTaylorWilesSystems.Fr
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] {n h : ℕ}

theorem tri_pres {M : Matrix (Fin n) (Fin n) F} (hM : M.BlockTriangular id) {i : ℕ} {w : Fin n → F}
    (hw : w ∈ Zsp (F := F) (fun a : Fin n => i ≤ a.val)) : M *ᵥ w ∈ Zsp (F := F) (fun a : Fin n => i ≤ a.val) :=
  fun a ha => by
    show (M *ᵥ w) a = 0
    rw [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b < a
    · rw [hM hb, zero_mul]
    · rw [hw b (by have : a.val ≤ b.val := not_lt.1 hb; omega), mul_zero]

theorem Zsp_mono {i : ℕ} : Zsp (F := F) (fun a : Fin n => i ≤ a.val) ≤ Zsp (F := F) (fun a : Fin n => i + 1 ≤ a.val) :=
  fun _ hw a ha => hw a (by omega)

theorem range_mul {m m' : ℕ} (c : Matrix (Fin n) (Fin m) F) (c' : Matrix (Fin m) (Fin m') F) :
    LinearMap.range (c * c').mulVecLin = (LinearMap.range c'.mulVecLin).map c.mulVecLin := by
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]

theorem filter_succ {i : ℕ} (hi : i < n) (t : Fin n → ℕ) :
    (Finset.univ.filter fun a : Fin n => i ≤ a.val).val.map t =
      t ⟨i, hi⟩ ::ₘ (Finset.univ.filter fun a : Fin n => i + 1 ≤ a.val).val.map t := by
  have : (Finset.univ.filter fun a : Fin n => i ≤ a.val) =
      insert ⟨i, hi⟩ (Finset.univ.filter fun a : Fin n => i + 1 ≤ a.val) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [this, Finset.insert_val_of_notMem (by simp), Multiset.map_cons]

variable [Algebra ℤ_[p] F] [Finite F]
def Lev (ρ : Γ p → GL (Fin n) F) (μ : Fin n → ℕ) (i : ℕ) : Prop :=
  ∃ (m : ℕ) (X' : GL (Fin m) F) (μ' : Fin m → ℕ) (ρ' : Γ p → GL (Fin m) F)
    (Y' : Matrix (Fin m) (Fin m) (AinfWithCoefficients p F)) (c : Matrix (Fin n) (Fin m) F),
    IsFontaineLaffaille (p := p) h X' μ' ρ' Y' ∧ Function.Injective c.mulVecLin ∧
    LinearMap.range c.mulVecLin = Zsp (F := F) (fun a : Fin n => i ≤ a.val) ∧
    (∀ g, (ρ g).val * c = c * (ρ' g).val) ∧ ∃ t : Fin n → ℕ,
      Finset.univ.val.map μ' + (Finset.univ.filter fun a : Fin n => i ≤ a.val).val.map t =
        Finset.univ.val.map μ ∧
      ∀ g, Deg g 0 0 → ∀ a : Fin n, i ≤ a.val → (ρ g).val a a * algebraMap ℤ_[p] F (chi g) ^ t a = 1

theorem lev_step (hsub : T.FontaineLaffailleSubobjects p) (hmor : T.FontaineLaffailleFunctorial p) (hp : 4 * h + 7 ≤ p)
    {ρ : Γ p → GL (Fin n) F} {μ : Fin n → ℕ} (hρ : ∀ g, (ρ g).val.BlockTriangular id) {i : ℕ}
    (hi : i < n) (L : Lev (p := p) (h := h) ρ μ (i + 1)) : Lev (p := p) (h := h) ρ μ i := by
  obtain ⟨m, X', μ', ρ', Y', c, F', hci, hcr, hce, t, ht1, ht2⟩ := L
  have bd := fun g => block_det (Nat.succ_le_of_lt hi) (hρ g) hci hcr (hce g)
  obtain ⟨hm, -⟩ := bd 1
  subst hm
  set V := Submodule.comap c.mulVecLin (Zsp (F := F) (fun a : Fin n => i ≤ a.val))
  have hV : ∀ g, ∀ v ∈ V, (ρ' g).val *ᵥ v ∈ V := fun g v hv => by
    show c.mulVecLin ((ρ' g).val *ᵥ v) ∈ Zsp (F := F) (fun a : Fin n => i ≤ a.val)
    rw [mulVecLin_apply, mulVec_mulVec, ← hce g, ← mulVec_mulVec]
    exact tri_pres (hρ g) hv
  obtain ⟨m₂, X₂, μ₂, U, c₂, ρ₂, Y₂, W, F₂, fil, hX, hc, hr₂, hi₂, st⟩ :=
    hsub (i + 1) h F X' μ' ρ' Y' V inferInstance hp F' hV
  have he₂ := equiv_of hmor hp F' F₂ fil hX hc
  have hce' : ∀ g, (ρ g).val * (c * c₂) = (c * c₂) * (ρ₂ g).val := fun g => by
    rw [← Matrix.mul_assoc, hce g, Matrix.mul_assoc, he₂ g, Matrix.mul_assoc]
  have hci' : Function.Injective (c * c₂).mulVecLin := by
    rw [Matrix.mulVecLin_mul]; exact hci.comp hi₂
  have hcr' : LinearMap.range (c * c₂).mulVecLin = Zsp (F := F) (fun a : Fin n => i ≤ a.val) := by
    rw [range_mul, hr₂, Submodule.map_comap_eq, hcr]
    exact inf_eq_right.2 Zsp_mono
  have bd2 := fun g => block_det hi.le (hρ g) hci' hcr' (hce' g)
  obtain ⟨hm₂, -⟩ := bd2 1
  have hm₂' := hm₂.symm
  subst hm₂'
  have le := weight_multiset_le_of_strict_injective fil st
  obtain ⟨a, ha⟩ : ∃ a, Finset.univ.val.map μ' = a ::ₘ Finset.univ.val.map μ₂ := by
    have e1 := add_tsub_cancel_of_le le
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 (show (Finset.univ.val.map μ' -
        Finset.univ.val.map μ₂).card = 1 by rw [Multiset.card_sub le]; simp)
    exact ⟨a, by rw [← e1, ha, Multiset.add_comm, Multiset.singleton_add]⟩
  have sm : ∑ j, μ' j = ∑ j, μ₂ j + a := by
    rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum, ha, Multiset.sum_cons]; ring
  refine ⟨i, X₂, μ₂, ρ₂, Y₂, c * c₂, F₂, hci', hcr', hce', Function.update t ⟨i, hi⟩ a, ?_, ?_⟩
  · have e2 : (Finset.univ.filter fun b : Fin n => i + 1 ≤ b.val).val.map (Function.update t ⟨i, hi⟩ a) =
        (Finset.univ.filter fun b : Fin n => i + 1 ≤ b.val).val.map t :=
      Multiset.map_congr rfl fun b hb => Function.update_of_ne (by
        intro e; rw [e] at hb; simp at hb) _ _
    rw [filter_succ hi, Function.update_self, e2, Multiset.add_cons, ← Multiset.cons_add, ← ha, ht1]
  · intro g hg b hb
    rcases (show i = b.val ∨ i + 1 ≤ b.val by omega) with e | e
    · have hb' : b = ⟨i, hi⟩ := Fin.ext e.symm
      subst hb'
      rw [Function.update_self]
      obtain ⟨_, d1⟩ := bd g
      obtain ⟨_, d2⟩ := bd2 g
      have f1 := det_of_isFontaineLaffaille F' hg
      have f2 := det_of_isFontaineLaffaille F₂ hg
      rw [d1, Fin.prod_univ_castSucc, sm] at f1
      rw [d2] at f2
      have hP : (∏ b : Fin i, (ρ g).val (Fin.castLE (Nat.succ_le_of_lt hi) b.castSucc)
          (Fin.castLE (Nat.succ_le_of_lt hi) b.castSucc)) =
          ∏ b : Fin i, (ρ g).val (Fin.castLE hi.le b) (Fin.castLE hi.le b) := rfl
      have hL : (ρ g).val (Fin.castLE (Nat.succ_le_of_lt hi) (Fin.last i))
          (Fin.castLE (Nat.succ_le_of_lt hi) (Fin.last i)) = (ρ g).val ⟨i, hi⟩ ⟨i, hi⟩ := rfl
      rw [hP, hL] at f1
      linear_combination f1 - (ρ g).val ⟨i, hi⟩ ⟨i, hi⟩ * algebraMap ℤ_[p] F (chi g) ^ a * f2
    · rw [Function.update_of_ne (by intro h; rw [h] at e; simp at e)]
      exact ht2 g hg b e

theorem flag (hsub : T.FontaineLaffailleSubobjects p) (hmor : T.FontaineLaffailleFunctorial p) (hp : 4 * h + 7 ≤ p) {X : GL (Fin n) F}
    {μ : Fin n → ℕ} {ρ : Γ p → GL (Fin n) F} {Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p F)}
    (H : IsFontaineLaffaille (p := p) h X μ ρ Y) (hρ : ∀ g, (ρ g).val.BlockTriangular id) :
    ∃ t : Fin n → ℕ, Finset.univ.val.map t = Finset.univ.val.map μ ∧
      ∀ g, Deg g 0 0 → ∀ a, (ρ g).val a a * algebraMap ℤ_[p] F (chi g) ^ t a = 1 := by
  have base : Lev (p := p) (h := h) ρ μ n := by
    refine ⟨n, X, μ, ρ, Y, 1, H, ?_, ?_, fun g => by rw [Matrix.mul_one, Matrix.one_mul], 0, ?_, ?_⟩
    · rw [Matrix.mulVecLin_one]; exact Function.injective_id
    · rw [Matrix.mulVecLin_one, LinearMap.range_id]
      exact (eq_top_iff.2 fun v _ b hb => absurd hb (not_le.2 b.2)).symm
    · have : (Finset.univ.filter fun a : Fin n => n ≤ a.val) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun b _ => not_le.2 b.2
      rw [this]; simp
    · intro g _ a ha; exact absurd ha (not_le.2 a.2)
  have down : ∀ d, d ≤ n → Lev (p := p) (h := h) ρ μ (n - d) := by
    intro d
    induction d with
    | zero => intro; simpa using base
    | succ d ih =>
      intro hd
      have := ih (by omega)
      rw [show n - d = n - (d + 1) + 1 by omega] at this
      exact lev_step hsub hmor hp hρ (by omega) this
  obtain ⟨m, X', μ', ρ', Y', c, F', hci, hcr, hce, t, ht1, ht2⟩ := (Nat.sub_self n ▸ down n le_rfl :
    Lev (p := p) (h := h) ρ μ 0)
  obtain ⟨hm, -⟩ := block_det (Nat.zero_le n) (hρ 1) hci hcr (hce 1)
  subst hm
  refine ⟨t, ?_, fun g hg a => ht2 g hg a (Nat.zero_le _)⟩
  have e : (Finset.univ.filter fun a : Fin n => 0 ≤ a.val) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ => Nat.zero_le _
  rw [e] at ht1
  simpa using ht1

end
end TameTaylorWilesSystems.Fr
end
section

open PadicHodge PadicHodge.Z Ideal BreuilKisin.GaloisInvariantsOfPeriods IsLocalRing
open scoped Matrix Classical

namespace TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n h : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem surj_p (P : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A))
    (H : ∀ b : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A), ∃ W b' : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A),
      b = W.map (fR p A) - W * P + (p : AinfWithCoefficients p A) • b') (b : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) :
    ∃ W : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A), b = W.map (fR p A) - W * P := by
  have := isAdicComplete_coeffAinf (p := p) (A := A)
  have := complete_span (CompletedAinfIdeal p A) p_mem_completedAinfIdeal
  have h1 := z_pi (ι := Fin n) (p : AinfWithCoefficients p A)
  have h2 := z_pi (ι := Fin n) fun _ : Fin n => (p : AinfWithCoefficients p A)
  let T : (Fin n → Fin n → AinfWithCoefficients p A) →+ (Fin n → Fin n → AinfWithCoefficients p A) := AddMonoidHom.mk'
    (fun W i j => fR p A (W i j) - ∑ k, W i k * P k j) fun a b => by
      ext i j
      simp [add_mul, Finset.sum_add_distrib]; ring
  obtain ⟨W, hW⟩ := z_surj (fun _ _ => (p : AinfWithCoefficients p A)) (fun _ _ => (p : AinfWithCoefficients p A)) T (fun x => by
      ext i j
      simp [T, Finset.mul_sum, mul_sub, mul_assoc]) (fun _ => True)
    (fun s _ => by
      obtain ⟨W, b, e⟩ := H s
      exact ⟨W, b, trivial, e⟩) b trivial
  exact ⟨W, hW⟩
variable [Module.Finite ℤ_[p] A] [IsLocalRing A]
theorem p_max : (p : A) ∈ maximalIdeal A := by
  have := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ_[p]) (maximalIdeal A)
  have h : (p : ℤ_[p]) ∈ (maximalIdeal A).comap (algebraMap ℤ_[p] A) := by
    rw [eq_maximalIdeal this, PadicInt.maximalIdeal_eq_span_p]; exact mem_span_singleton_self _
  simpa using h
theorem max_pow : ∃ k, maximalIdeal A ^ k ≤ span {(p : A)} := by
  have := IsNoetherianRing.of_finite ℤ_[p] A
  refine exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian _)
  rw [radical_eq_sInf]
  refine le_sInf fun Q ⟨h1, h2⟩ => (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ_[p]) Q ?_)).ge
  have : maximalIdeal ℤ_[p] ≤ Q.comap (algebraMap _ _) := by
    rw [PadicInt.maximalIdeal_eq_span_p, span_singleton_le_iff_mem]
    simpa using h1 (mem_span_singleton_self _)
  rw [← (maximalIdeal.isMaximal ℤ_[p]).eq_of_le (comap_ne_top _ h2.ne_top) this]
  infer_instance
variable (p A) in
def res : A →ₐ[ℤ_[p]] ResidueField A := IsScalarTower.toAlgHom ℤ_[p] A _
omit [Module.Finite ℤ_[p] A] in
theorem res_surj : Function.Surjective (res p A) := residue_surjective
omit [Module.Finite ℤ_[p] A] in
theorem res_ker : RingHom.ker (res p A) = maximalIdeal A := ker_residue
theorem res_p : (p : ResidueField A) = 0 := by
  have : (p : A) ∈ RingHom.ker (res p A) := res_ker (p := p) (A := A) ▸ p_max
  simpa using this
omit [Module.Finite ℤ_[p] A] [IsLocalRing A] in
theorem x_f {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (f : A →ₐ[ℤ_[p]] A') {a b : Type}
    (c : Matrix a b (AinfWithCoefficients p A)) : (c.map (fR p A)).map (mx f).R = (c.map (mx f).R).map (fR p A') :=
  Matrix.ext fun _ _ => mx_R_comm_frobenius f _
theorem lift_Y (P : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A))
    (H : ∀ b, ∃ W : Matrix (Fin n) (Fin n) _, W.map (fR p _) = W * P.map (mx (res p A)).R + b)
    (Y0 : Matrix (Fin n) (Fin n) _) (h0 : Y0.map (fR p _) = Y0 * P.map (mx (res p A)).R) :
    ∃ Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A), Y.map (fR p A) = Y * P ∧ Y.map (mx (res p A)).R = Y0 := by
  let _ := (aR p A).toAlgebra
  let T : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A) →ₗ[A] Matrix (Fin n) (Fin n) (AinfWithCoefficients p A) :=
    { toFun := fun W => W.map (fR p A) - W * P
      map_add' := fun a b => by rw [Matrix.map_add _ (map_add _), Matrix.add_mul]; abel
      map_smul' := fun a W => by
        rw [← algebraMap_smul (AinfWithCoefficients p A), smul_matrix_map, show fR p A (algebraMap _ _ a) = algebraMap _ _ a from fR_a a,
          Matrix.smul_mul, ← smul_sub, algebraMap_smul]; rfl }
  have k1 : ∀ W : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A), W.map (mx (res p A)).R = 0 ↔
      W ∈ maximalIdeal A • (⊤ : Submodule A _) := fun W => by
    refine ⟨fun hW => ?_, fun hW => Submodule.smul_induction_on hW (fun a ha W _ => ?_) fun x y a b => ?_⟩
    · rw [Matrix.matrix_eq_sum_single W]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
      have := mem_map_ker_of_mx_R_eq_zero _ res_surj _ (congrFun (congrFun hW i) j)
      rw [res_ker] at this
      have h2 : W i j ∈ maximalIdeal A • (⊤ : Submodule A (AinfWithCoefficients p A)) := by rw [smul_top_eq_map]; exact this
      have := Submodule.mem_map_of_mem (f := Matrix.singleLinearMap A i j) h2
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
    · rw [← algebraMap_smul (AinfWithCoefficients p A), smul_matrix_map, show (mx (res p A)).R (algebraMap _ _ a) = _ from Mor.morphism_map_coeff _ a,
        show (mx (res p A)).x a = 0 from (res_ker (p := p) (A := A) ▸ ha : a ∈ RingHom.ker _), map_zero, zero_smul]
    · rw [Matrix.map_add _ (map_add _), a, b, add_zero]
  have k2 : ∀ W, ∃ V : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A), V.map (mx (res p A)).R = W := fun W => by
    choose V hV using fun i j => mx_R_surjective _ res_surj (W i j)
    exact ⟨Matrix.of V, Matrix.ext hV⟩
  have k3 : ∀ W, (T W).map (mx (res p A)).R = (W.map (mx (res p A)).R).map (fR p _) -
      W.map (mx (res p A)).R * P.map (mx (res p A)).R := fun W => by
    rw [← x_f, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub _)]; rfl
  have k4 : ⊤ ≤ LinearMap.range T ⊔ maximalIdeal A • ⊤ := fun b _ => by
    obtain ⟨W, hW⟩ := H (b.map (mx (res p A)).R)
    obtain ⟨V, rfl⟩ := k2 W
    exact Submodule.mem_sup.2 ⟨T V, ⟨V, rfl⟩, b - T V, (k1 _).1 (by
      rw [Matrix.map_sub _ (map_sub _), k3, hW]; abel), by abel⟩
  have k5 : ∀ k, ⊤ ≤ LinearMap.range T ⊔ maximalIdeal A ^ k • ⊤ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (sup_le le_sup_left ((Submodule.smul_mono le_rfl k4).trans ?_))
      rw [Submodule.smul_sup, ← Submodule.mul_smul, ← pow_succ]
      exact sup_le_sup_right Submodule.smul_le_right _
  have k6 : LinearMap.range T = ⊤ := LinearMap.range_eq_top.2 fun b => (surj_p P (fun b => by
    obtain ⟨k, hk⟩ := max_pow (p := p) (A := A)
    obtain ⟨_, ⟨W, rfl⟩, y, hy, e⟩ := Submodule.mem_sup.1 (k5 k (Submodule.mem_top (x := b)))
    have := Submodule.smul_mono hk le_rfl hy
    rw [Submodule.ideal_span_singleton_smul] at this
    obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 this
    exact ⟨W, z, by rw [← e, ← algebraMap_smul (AinfWithCoefficients p A), map_natCast]; rfl⟩) b).imp fun W e => e.symm
  obtain ⟨V, rfl⟩ := k2 Y0
  have k7 := (k1 (T V)).1 (by rw [k3, h0, sub_self])
  rw [← k6, ← Submodule.map_top, ← Submodule.map_smul''] at k7
  obtain ⟨W, hW, e⟩ := k7
  refine ⟨V - W, sub_eq_zero.1 ?_, by rw [Matrix.map_sub _ (map_sub _), (k1 W).2 hW, sub_zero]⟩
  change T (V - W) = 0
  rw [map_sub, e, sub_self]
theorem exists_frobenius_solution_hasScaledRightInverse {P : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (H : HasScaledRightInverse (qR p A ^ h) P) :
    ∃ (Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) (x : Fl p), x ≠ 0 ∧ Y.map (fR p A) = Y * P ∧
      HasScaledRightInverse (τR _ x) (Y.map (mx (res p A)).R) := by
  have := fin_of (res p A) res_surj
  obtain ⟨_, d, c, hc, hd⟩ := finite_and_exists_coordinates (p := p) (k := ResidueField A) res_p
  let _ := (aR p (ResidueField A)).toAlgebra
  have H' := H.map (mx (res p A)).R
  rw [map_pow, Mor.morphism_map_ainf, iR_eq_tauR_c0_of_char res_p, ← map_pow] at H'
  have hy : c0 (qq p) ^ h ≠ 0 := pow_ne_zero _ reduction_q_ne_zero
  obtain ⟨Y0, x, hx, h1, Z, h2⟩ := lang_k hc fR_a (by simpa using hd) hy H'
  obtain ⟨Q, hQ⟩ := H'
  obtain ⟨Y, h3, rfl⟩ := lift_Y P (hc.solve hx hy h1 h2 hQ) Y0 h1
  exact ⟨Y, x, hx, h3, Z, h2⟩
theorem ex_Y {P : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (H : HasScaledRightInverse (qR p A ^ h) P) :
    ∃ Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A), Y.map (fR p A) = Y * P ∧ HasScaledRightInverse (μR p A ^ h) Y := by
  obtain ⟨Y, x, hx, h1, Z, h2⟩ := exists_frobenius_solution_hasScaledRightInverse H
  obtain ⟨Q, hQ⟩ := H
  obtain ⟨V, x', hx', h1', Z', h2'⟩ := exists_frobenius_solution_hasScaledRightInverse (h := h) (P := Qᵀ) ⟨Pᵀ, by
    rw [← Matrix.transpose_mul, hQ]; simp⟩
  obtain ⟨a, ha⟩ := M_inv h (Y * Vᵀ) (by
    rw [Matrix.map_mul, h1, Matrix.transpose_map, h1', Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc P, hQ]; simp)
  have hu : IsUnit a.det := by
    by_contra hn
    have := fin_of (res p A) res_surj
    have h3 : res p A a.det = 0 := (res_ker (p := p) (A := A) ▸ (mem_maximalIdeal _).2 hn : _ ∈ RingHom.ker _)
    have h4 := congrArg (fun M => (mx (res p A)).R M.det) ha
    simp only [Matrix.det_mul, Matrix.det_smul, Matrix.det_transpose, map_mul] at h4
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Mor.morphism_map_coeff, show (mx (res p A)).x a.det = 0 from h3, map_zero,
      mul_zero, RingHom.map_det, RingHom.map_det] at h4
    have h5 := congrArg Matrix.det h2
    have h6 := congrArg Matrix.det h2'
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h5 h6
    have n1 : ∀ x : Fl p, x ≠ 0 → τR (IsLocalRing.ResidueField A) x ∈ nonZeroDivisors (AinfWithCoefficients p (IsLocalRing.ResidueField A)) := fun x hx =>
      mem_nonZeroDivisors_of_coeff_ne_zero (β := tm x) (by rwa [coeffZero_teichmuller])
    have h7 := mul_mem (pow_mem (n1 x hx) (Fintype.card (Fin n))) (pow_mem (n1 x' hx') (Fintype.card (Fin n)))
    rw [← h5, ← h6, mul_mul_mul_comm] at h7
    erw [h4] at h7
    have : Nontrivial (AinfWithCoefficients p (IsLocalRing.ResidueField A)) := coeffInclusion_injective.nontrivial
    exact nonZeroDivisors.ne_zero h7 (zero_mul _)
  exact ⟨Y, h1, Vᵀ * a⁻¹.map (aR p A), by
    rw [← Matrix.mul_assoc, ha, Matrix.smul_mul, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hu, matrix_one_map_ringHom]⟩
end
end TameTaylorWilesSystems.AinfFrobeniusEquations
end
section

open PadicHodge PadicHodge.Z Ideal BreuilKisin.GaloisInvariantsOfPeriods IsLocalRing
open scoped Matrix Classical

namespace TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n h : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
  {X : GL (Fin n) A} {μ : Fin n → ℕ} {ρ ρ' : Γ p → GL (Fin n) A} {Y Y' : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)}
theorem wachFrobeniusMatrix_sub_galois (X : GL (Fin n) A) (μ : Fin n → ℕ) (g : Γ p) : ∃ E : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A),
    WachFrobeniusMatrix X μ - (WachFrobeniusMatrix X μ).map (gR A g) = μR p A ^ (p - 1) • (E * (WachFrobeniusMatrix X μ).map (gR A g)) := by
  obtain ⟨y, -, e⟩ := qTilde_eq_unit_mul_galois g
  have e' := congrArg (iR p A) e
  rw [map_mul, ← galois_ainfInclusion] at e'
  choose s hs using fun j => pow_sub_dvd (a := iR p A (1 + mu p ^ (p - 1) * y)) (b := 1)
    (c := μR p A ^ (p - 1)) ⟨iR p A y, by simp⟩ (μ j)
  refine ⟨X.val.map (aR p A) * Matrix.diagonal s * X⁻¹.val.map (aR p A), ?_⟩
  rw [WachFrobeniusMatrix, Matrix.map_mul, g_aM, ← Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (X⁻¹.val.map _), ← Matrix.map_mul, Units.inv_mul, matrix_one_map_ringHom, Matrix.one_mul, ← Matrix.mul_smul,
    Matrix.diagonal_map (map_zero _), Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 2
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, map_pow]
  nth_rewrite 1 [e']
  rw [mul_pow]
  linear_combination gR A g (iR p A (qt p)) ^ μ j * hs j
theorem IsFontaineLaffaille.map {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (f : A →ₐ[ℤ_[p]] A') (H : IsFontaineLaffaille h X μ ρ Y) :
    IsFontaineLaffaille h (Matrix.GeneralLinearGroup.map f.toRingHom X) μ (BreuilKisin.psh f.toRingHom ρ) (Y.map (mx f).R) := by
  have a1 : ∀ c : Matrix (Fin n) (Fin n) A, (c.map (aR p A)).map (mx f).R = (c.map f.toRingHom).map (aR p A') :=
    fun c => Matrix.ext fun _ _ => Mor.morphism_map_coeff _ _
  have a2 : ∀ b, (mx f).R (iR p A b) = iR p A' b := fun b => Mor.morphism_map_ainf _ _
  refine ⟨H.le, ?_, ?_, fun g => ?_⟩
  · rw [← x_f, H.phi, Matrix.map_mul, WachFrobeniusMatrix, WachFrobeniusMatrix, Matrix.map_mul, a1, Matrix.diagonal_map (map_zero _)]
    simp only [map_pow, a2]; rfl
  · have := HasScaledRightInverse.map (mx f).R H.inv
    rwa [map_pow, a2] at this
  · obtain ⟨W, hW⟩ := H.gal g
    have := congrArg (·.map (mx f).R) hW
    simp only [Matrix.map_mul, a1, Matrix.map_add _ (map_add _), smul_matrix_map, matrix_one_map_ringHom, map_pow, a2] at this
    refine ⟨_, Eq.trans ?_ this⟩
    congr 1
    exact Matrix.ext fun _ _ => (mx_R_comm_galois f g _).symm
theorem IsFontaineLaffaille.conj (H : IsFontaineLaffaille h X μ ρ Y) (c : GL (Fin n) A) :
    IsFontaineLaffaille h X μ (fun g => c * ρ g * c⁻¹) (c.val.map (aR p A) * Y) := by
  refine ⟨H.le, ?_, HasScaledRightInverse.unit_mul H.inv (a_unit c), fun g => (H.gal g).imp fun W hW => ?_⟩
  · rw [Matrix.map_mul, f_aM, H.phi, Matrix.mul_assoc]
  · rw [Matrix.map_mul, g_aM, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel_right,
      Units.val_mul, Matrix.map_mul, Matrix.mul_assoc, hW, Matrix.mul_assoc]
variable [Module.Finite ℤ_[p] A]
theorem exists_gl_mul_eq_of_frobenius_solutions {P : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (H : HasScaledRightInverse (μR p A ^ h) Y) (e : Y.map (fR p A) = Y * P)
    (H' : HasScaledRightInverse (μR p A ^ h) Y') (e' : Y'.map (fR p A) = Y' * P) : ∃ c : GL (Fin n) A, c.val.map (aR p A) * Y = Y' := by
  obtain ⟨c, hc⟩ := quot H e e'
  obtain ⟨c', hc'⟩ := quot H' e' e
  have : c' * c = 1 := a_cancel H (by rw [Matrix.map_mul, Matrix.mul_assoc, hc, hc', matrix_one_map_ringHom, Matrix.one_mul])
  exact ⟨⟨c, c', mul_eq_one_comm.1 this, this⟩, hc⟩
theorem exists_isFontaineLaffaille₂ [IsLocalRing A] (hh : h + 2 ≤ p) (hμ : ∀ j, μ j ≤ h) : ∃ ρ Y, IsFontaineLaffaille (p := p) h X μ ρ Y := by
  obtain ⟨Y, h1, h2⟩ := ex_Y (p := p) (dv_qR_pow_Pm X hμ)
  have : ∀ g : Γ p, ∃ (c : GL (Fin n) A) (W : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)),
      c.val.map (aR p A) * Y.map (gR A g) = Y * (1 + μR p A ^ (p - 1) • W) := fun g => by
    obtain ⟨E, hE⟩ := wachFrobeniusMatrix_sub_galois X μ g
    obtain ⟨W, hW⟩ := (sol hh (WachFrobeniusMatrix X μ) ((dv_qR_pow_Pm X hμ).gq g)).ex fR_mu 1 E (by
      rw [matrix_one_map_ringHom, Matrix.mul_one, Matrix.one_mul, hE])
    obtain ⟨c, hc⟩ := exists_gl_mul_eq_of_frobenius_solutions (h2.gm g) (g_phi h1 g) (h2.mul_unit (G_unit W)) (by
      rw [Matrix.map_mul, h1, Matrix.mul_assoc, ← hW, Matrix.mul_assoc])
    exact ⟨c, W, hc⟩
  choose ρ hρ using this
  exact ⟨ρ, Y, hμ, h1, h2, hρ⟩
theorem IsFontaineLaffaille.uq (hh : h + 2 ≤ p) (H : IsFontaineLaffaille h X μ ρ Y) (H' : IsFontaineLaffaille h X μ ρ' Y') :
    ∃ c : GL (Fin n) A, Y' = c.val.map (aR p A) * Y ∧ ∀ g, ρ' g = c * ρ g * c⁻¹ := by
  obtain ⟨c, hc⟩ := exists_gl_mul_eq_of_frobenius_solutions H.inv H.phi H'.inv H'.phi
  obtain ⟨c', h1, h2⟩ := mor hh H' H 1 0 (Z := 1) (by rw [matrix_one_map_ringHom]; simp) (by rw [matrix_one_map_ringHom]; simp)
  obtain rfl : c' = c.val := a_cancel H.inv (by rw [h1, hc, Matrix.mul_one])
  exact ⟨c, hc.symm, fun g => eq_mul_inv_of_mul_eq (Units.ext (h2 g))⟩
theorem IsFontaineLaffaille.hom (hh : h + 2 ≤ p) (H : IsFontaineLaffaille h X μ ρ Y) (a b : Γ p) : ρ (a * b) = ρ a * ρ b := by
  obtain ⟨U, hU⟩ := H.gal (a * b)
  obtain ⟨V, hV⟩ := H.gal a
  obtain ⟨W, hW⟩ := H.gal b
  have e0 : Y.map (gR A (a * b)) = (Y.map (gR A b)).map (gR A a) := Matrix.ext fun _ _ => σR_mul a b _
  have e1 : (ρ a * ρ b).val.map (aR p A) * Y.map (gR A (a * b)) =
      Y * ((1 + μR p A ^ (p - 1) • V) * (1 + μR p A ^ (p - 1) • W).map (gR A a)) := by
    rw [Units.val_mul, Matrix.map_mul, e0, Matrix.mul_assoc, ← g_aM a (ρ b).val, ← Matrix.map_mul, hW,
      Matrix.map_mul, ← Matrix.mul_assoc, hV, Matrix.mul_assoc]
  refine Units.ext (a_cancel (HasScaledRightInverse.gm H.inv (a * b)) ?_)
  rw [e1, hU]
  congr 1
  obtain ⟨W', hW'⟩ := g_smul a (p - 1) W
  refine (sol hh (WachFrobeniusMatrix X μ) ((dv_qR_pow_Pm X H.le).gq (a * b))).uq fR_mu (mu_pow_mem_nonZeroDivisors _)
    (W := U - V - W' - μR p A ^ (p - 1) • (V * W')) (G_eq H hU) (G_eq H e1) ?_
  rw [Matrix.map_add _ (map_add _), matrix_one_map_ringHom, hW']
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, smul_add]
  abel
theorem small (h k : ℕ) : ∃ K, ∀ (a : A) (y : AinfWithCoefficients p A),
    μR p A ^ h * aR p A a - μR p A ^ (h + 1) * y ∈ CompletedAinfIdeal p A ^ K → (p : A) ^ k ∣ a := by
  obtain ⟨K, hK⟩ := JR_pow_le_p_pow_add_mu_pow (p := p) (A := A) k (h + 1)
  refine ⟨K, fun a y e => ?_⟩
  obtain ⟨x, z, e⟩ := hK _ e
  let f := Ideal.Quotient.mkₐ ℤ_[p] (span {(p : A) ^ k})
  have := fin_of f Ideal.Quotient.mk_surjective
  have h1 : (p : AinfWithCoefficients p (A ⧸ span {(p : A) ^ k})) ^ k = 0 := by
    rw [← map_natCast (aR p _), ← map_pow, ← map_natCast f, ← map_pow,
      show f _ = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _), map_zero]
  have h2 := congrArg (mx f).R e
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast, Mor.morphism_map_coeff, Mor.morphism_map_ainf, h1, zero_mul, zero_add] at h2
  refine mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (eq_zero_of_aR_eq_mu_mul (p := p) (f a) ((mx f).R (y + z)) ?_))
  refine (mul_cancel_left_mem_nonZeroDivisors (mu_pow_mem_nonZeroDivisors h)).1 ?_
  rw [map_add]
  exact (sub_eq_iff_eq_add.1 h2).trans (by
    change μR p _ ^ (h + 1) * _ + μR p _ ^ (h + 1) * _ = _
    ring)
theorem IsFontaineLaffaille.cts (hh : h + 2 ≤ p) (H : IsFontaineLaffaille h X μ ρ Y) : BreuilKisin.IsPadicContinuousAtOne ⊤ ρ := fun k => by
  obtain ⟨K, hK⟩ := small (p := p) (A := A) h k
  obtain ⟨U, h1, h2⟩ := open_fin fun x : Fin n × Fin n => R_cont (Y x.1 x.2) K
  refine ⟨U, h1, fun g hg _ i j => ?_⟩
  obtain ⟨W, hW⟩ := H.gal g
  obtain ⟨V, hV⟩ := HasScaledRightInverse.gm H.inv g
  have e : μR p A ^ h • ((ρ g).val - 1).map (aR p A) - μR p A ^ (h + 1) • (μR p A ^ (p - 2 - h) • (Y * W * V)) =
      - ((Y.map (gR A g) - Y) * V) := by
    have := congrArg (· * V) hW
    simp only [Matrix.mul_assoc] at this
    rw [hV, Matrix.mul_smul, Matrix.mul_one] at this
    rw [Matrix.map_sub _ (map_sub _), matrix_one_map_ringHom, smul_sub, this, ← hV, smul_smul, ← pow_add,
      show h + 1 + (p - 2 - h) = p - 1 by omega]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel
  refine hK _ ((μR p A ^ (p - 2 - h) • (Y * W * V)) i j) ?_
  have := congrFun (congrFun e i) j
  rw [Matrix.neg_apply, Matrix.mul_apply] at this
  refine (congrArg (· ∈ CompletedAinfIdeal p A ^ K) this).mpr ?_
  exact neg_mem (sum_mem fun l _ => mul_mem_right _ _ (h2 g hg (i, l)))
omit [Module.Finite ℤ_[p] A] in
theorem lift_GL [IsLocalRing A] {A' : Type} [CommRing A'] [Nontrivial A'] (f : A →+* A') (hf : Function.Surjective f)
    (c : GL (Fin n) A') : ∃ c0 : GL (Fin n) A, Matrix.GeneralLinearGroup.map f c0 = c := by
  choose d hd using fun i j => hf (c.val i j)
  have e : (Matrix.of d).map f = c.val := Matrix.ext hd
  have := IsLocalRing.of_surjective' f hf
  have := IsLocalHom.of_surjective f hf
  have : IsUnit (Matrix.of d) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff f, RingHom.map_det, RingHom.mapMatrix_apply, e,
      ← Matrix.isUnit_iff_isUnit_det]
    exact c.isUnit
  exact ⟨this.unit, Units.ext e⟩
end
end TameTaylorWilesSystems.AinfFrobeniusEquations

open TameTaylorWilesSystems.AinfFrobeniusEquations in
theorem TameTaylorWilesSystems.fLex (p : ℕ) [Fact p.Prime] : TameTaylorWilesSystems.T.FontaineLaffailleExistence p := by
  intro n h A _ _ X μ hA hh hμ
  have := hA.1
  have := hA.2
  refine ⟨exists_isFontaineLaffaille₂ hh hμ, fun ρ Y H => ⟨fun a _ b _ => IsFontaineLaffaille.hom hh H a b, IsFontaineLaffaille.cts hh H, fun _ _ H' => IsFontaineLaffaille.uq hh H H'⟩,
    fun A' _ _ f => ⟨fun _ _ H => IsFontaineLaffaille.map f H, fun hf _ ρ' Y' H' => ?_⟩⟩
  have := fin_of f hf
  obtain ⟨ρ, Y, H⟩ := exists_isFontaineLaffaille₂ (X := X) hh hμ
  obtain ⟨c', h1, h2⟩ := IsFontaineLaffaille.uq hh (IsFontaineLaffaille.map f H) H'
  obtain ⟨c, rfl⟩ := lift_GL f.toRingHom hf c'
  refine ⟨_, _, IsFontaineLaffaille.conj H c, funext fun g => by simp only [h2, map_mul, map_inv], ?_⟩
  rw [h1, Matrix.map_mul]
  exact congrArg (· * _) (Matrix.ext fun _ _ => Mor.morphism_map_coeff _ _)
end
section

open PadicHodge PadicHodge.Z Ideal BreuilKisin.GaloisInvariantsOfPeriods
open scoped Matrix Classical

namespace TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n n' h : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem HasScaledRightInverse.unit {S : Type} [CommRing S] {t : S} {P : Matrix (Fin n) (Fin n) S} (H : HasScaledRightInverse t P) (ht : IsUnit t) :
    IsUnit P := by
  obtain ⟨u, rfl⟩ := ht
  obtain ⟨Q, hQ⟩ := H.of_dvd (t' := 1) u.isUnit.dvd
  exact IsUnit.of_mul_eq_one Q (by rw [hQ, one_smul])
theorem qq_eq_frobenius_xt : qq p = φA (xt (ep p)) := by simp [qq, xt, mu, frobenius_teichmuller_ainf₂]
theorem q_M (hA : Coef p A) : Associated (aM p A (qR p A)) p := by
  obtain ⟨u, hu⟩ := (PadicHodge.max A hA).frobenius_xi_eq_p_mul_unit
  have := (((associated_xt_xi (fl1 (p := p)).ep.1 fl1.ep.2).map φA).map (iR p A)).map (aM p A)
  rw [← qq_eq_frobenius_xt, hu] at this
  exact this.trans (associated_mul_unit_left _ _ u.isUnit)
theorem associated_qTilde_xi : Associated (Ψ 1 (qt p)) (xi p) := by
  have := associated_xt_xi (fl1 (p := p)).ep.1 fl1.ep.2
  rwa [← Ψφ (xt _), ← qq_eq_frobenius_xt, qq_eq_ww_mul_qt, map_mul, associated_isUnit_mul_left_iff (isUnit_ww.map _)] at this
theorem clearB {a b : Type} [Finite a] [Finite b] (E : Matrix a b (BmaxPlusWithCoefficients p A)) :
    ∃ (k : ℕ) (E' : Matrix a b (AmaxWithCoefficients p A)), (p : BmaxPlusWithCoefficients p A) ^ k • E = E'.map (mB p A) := by
  choose k z hz using fun x : a × b => exists_p_pow_mul_eq_mB (E x.1 x.2)
  obtain ⟨K, hK⟩ := (Set.finite_range k).bddAbove
  refine ⟨K, Matrix.of fun i j => p ^ (K - k (i, j)) * z (i, j), Matrix.ext fun i j => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_natCast, ← hz]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hK ⟨(i, j), rfl⟩)]
theorem frobeniusEquationUniquelySolvable_map (hA : Coef p A) (hh : h + 2 ≤ p) (P : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A))
    {P' : Matrix (Fin n') (Fin n') (AinfWithCoefficients p A)} (H : HasScaledRightInverse ((p : AmaxWithCoefficients p A) ^ h) (P'.map (aM p A))) :
    Sv (BreuilKisin.fB A) (rB p A (qR p A)) (p - 1) (P.map (rB p A)) (P'.map (rB p A)) := by
  obtain ⟨Q, hQ⟩ := H
  obtain ⟨u, hu⟩ := (q_M hA).symm
  have := isAdicComplete_MA_span_p (p := p) (A := A)
  have S : Sv (mφ p A).M (aM p A (qR p A)) (p - 1) (P.map (aM p A)) (P'.map (aM p A)) :=
    frobeniusEquationUniquelySolvable_of (span {(p : AmaxWithCoefficients p A)}) (fun x hx => by
      rw [mem_span_singleton] at *; simpa using map_dvd (mφ p A).M hx)
    (τ := u.val ^ (p - 1) * p ^ (p - 1 - h))
    (mul_mem_left _ _ (pow_mem_of_mem _ (mem_span_singleton_self _) _ (by omega)))
    (pow_mem (mem_nonZeroDivisors_iff_left.2 amax_eq_zero_of_p_mul_eq_zero₃) h)
    (by rw [← hu, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]; ring) hQ
  have f1 : ∀ W : Matrix (Fin n) (Fin n') (AmaxWithCoefficients p A), (W.map (mφ p A).M).map (mB p A) = (W.map (mB p A)).map (BreuilKisin.fB A) :=
    fun W => Matrix.ext fun _ _ => (Mor.B_alg _ _).symm
  have f2 : ∀ {a b : Type} (W : Matrix a b (AinfWithCoefficients p A)), (W.map (aM p A)).map (mB p A) = W.map (rB p A) := fun _ => rfl
  have f3 : mB p A (aM p A (qR p A)) = rB p A (qR p A) := rfl
  have pn : ∀ k, (p : BmaxPlusWithCoefficients p A) ^ k ∈ nonZeroDivisors _ := fun k => (isUnit_p_bmaxPlusWithCoefficients.pow k).mem_nonZeroDivisors
  refine ⟨fun E => ?_, fun W hW => ?_⟩
  · obtain ⟨k, E', e⟩ := clearB E
    obtain ⟨W, hW⟩ := S.1 E'
    have := congrArg (·.map (mB p A)) hW
    simp only [Matrix.map_mul, Matrix.map_add _ (map_add _), smul_matrix_map, f1, f2, map_pow, f3, ← e] at this
    obtain ⟨v, hv⟩ := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := A)).exists_left_inv
    have hv' : BreuilKisin.fB A v = v := isUnit_p_bmaxPlusWithCoefficients.mul_right_cancel (by
      rw [hv, ← map_natCast (BreuilKisin.fB A), ← map_mul, hv, map_one])
    refine ⟨v ^ k • W.map (mB p A), ?_⟩
    rw [Matrix.smul_mul, this, smul_matrix_map, map_pow, hv', smul_add, Matrix.smul_mul, smul_smul, ← mul_pow, hv, one_pow,
      one_smul, Matrix.mul_smul, smul_comm]
  · obtain ⟨k, W', e⟩ := clearB W
    have : W' = 0 := S.2 W' (Matrix.map_injective amax_to_bmaxPlus_injective (by
      simp only [Matrix.map_mul, smul_matrix_map, f1, f2, map_pow, f3, ← e, map_natCast]
      rw [Matrix.smul_mul, hW, Matrix.mul_smul, smul_comm]))
    rw [this, Matrix.map_zero _ (map_zero _)] at e
    exact smul_cancel (pn k) (by rw [e, smul_zero])
theorem diag_comm {S : Type} [CommRing S] (ξ c : S) {r : ℕ} {μ : Fin n → ℕ} (hμ : ∀ j, μ j + 1 ≤ r)
    (W : Matrix (Fin n) (Fin n) S) : ∃ N : Matrix (Fin n) (Fin n) S,
    (Matrix.diagonal fun j => ξ ^ μ j) * (1 + (ξ * c) ^ r • W) = (1 + ξ • N) * Matrix.diagonal fun j => ξ ^ μ j := by
  refine ⟨Matrix.of fun i j => ξ ^ μ i * ξ ^ (r - (μ j + 1)) * c ^ r * W i j, ?_⟩
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mul_pow]
  have : ξ ^ r = ξ ^ (r - (μ j + 1)) * ξ ^ (μ j + 1) := by rw [← pow_add, Nat.sub_add_cancel (hμ j)]
  rw [this]; ring
variable [Module.Finite ℤ_[p] A] {X : GL (Fin n) A} {μ : Fin n → ℕ} {ρ : Γ p → GL (Fin n) A}
  {Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)}
theorem ex_Z (hA : Coef p A) (hh : h + 2 ≤ p) (H : IsFontaineLaffaille h X μ ρ Y) :
    ∃ W Z : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A), Z = 1 + rB p A (μR p A) ^ (p - 1) • W ∧ IsUnit Z ∧
      BreuilKisin.Inv ⊤ ρ (Y.map (rB p A) * Z) ∧
      Z * (X.val * Matrix.diagonal fun j => (p : A) ^ μ j).map (BreuilKisin.aB A) = (WachFrobeniusMatrix X μ).map (rB p A) * Z.map (BreuilKisin.fB A) := by
  set A0 := (X.val * Matrix.diagonal fun j => (p : A) ^ μ j).map (aR p A) with hA0
  have d0 : HasScaledRightInverse ((p : AmaxWithCoefficients p A) ^ h) (A0.map (aM p A)) := by
    have := (((hasScaledRightInverse_diagonal_pow (p : A) H.le).unit_mul X.isUnit).map (aR p A)).map (aM p A)
    simpa only [map_pow, map_natCast] using this
  have d1 : HasScaledRightInverse ((p : AmaxWithCoefficients p A) ^ h) ((WachFrobeniusMatrix X μ).map (aM p A)) := ((dv_qR_pow_Pm X H.le).map _).of_dvd (by
    rw [map_pow]; exact pow_dvd_pow_of_dvd (q_M hA).dvd h)
  have un : ∀ P : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A), HasScaledRightInverse ((p : AmaxWithCoefficients p A) ^ h) (P.map (aM p A)) →
      IsUnit (P.map (rB p A)) := fun P d => (d.map (mB p A)).unit (by simpa using isUnit_p_bmaxPlusWithCoefficients.pow h)
  have hμ : BreuilKisin.fB A (rB p A (μR p A)) = rB p A (μR p A) * rB p A (qR p A) := by
    rw [Mor.morphism_map_toBmax, fR_mu, map_mul]
  have hn : rB p A (μR p A) ^ (p - 1) ∈ nonZeroDivisors _ := by
    obtain ⟨u, hu⟩ := (PadicHodge.max A hA).t_mu
    exact pow_mem (hu ▸ mul_mem (PadicHodge.max A hA).t_nzd u.isUnit.mem_nonZeroDivisors) _
  obtain ⟨S, hS⟩ : ∃ S, (WachFrobeniusMatrix X μ).map (rB p A) - A0.map (rB p A) = rB p A (μR p A) ^ (p - 1) • S := by
    choose s hs using fun j => pow_sub_dvd (mu_pow_dvd_iR_qt_sub_p (p := p) (A := A)) (μ j)
    refine ⟨(X.val.map (aR p A) * Matrix.diagonal s).map (rB p A), ?_⟩
    rw [← map_pow, ← smul_matrix_map, ← Matrix.map_sub _ (map_sub _), hA0, Matrix.map_mul, WachFrobeniusMatrix, ← Matrix.mul_sub,
      ← Matrix.mul_smul, Matrix.diagonal_map (map_zero _), Matrix.diagonal_sub, ← Matrix.diagonal_smul]
    congr 3
    funext j
    simpa using hs j
  obtain ⟨u0, h0⟩ := un _ d0
  obtain ⟨u1, h1⟩ := un _ d1
  obtain ⟨W, hW⟩ := (frobeniusEquationUniquelySolvable_map hA hh (WachFrobeniusMatrix X μ) d0).ex hμ 1 (S * u0⁻¹.val) (by
    rw [matrix_one_map_ringHom, Matrix.mul_one, Matrix.one_mul, hS, ← h0, Units.inv_mul_cancel_right])
  obtain ⟨W', hW'⟩ := (frobeniusEquationUniquelySolvable_map hA hh A0 d1).ex hμ 1 (-S * u1⁻¹.val) (by
    rw [matrix_one_map_ringHom, Matrix.mul_one, Matrix.one_mul, ← h1, Units.inv_mul_cancel_right, smul_neg, ← hS, h1, neg_sub])
  refine ⟨W, _, rfl, IsUnit.of_mul_eq_one (1 + rB p A (μR p A) ^ (p - 1) • W') ?_, fun g _ => ?_, hW⟩
  · refine (frobeniusEquationUniquelySolvable_map hA hh (WachFrobeniusMatrix X μ) d1).uq hμ hn (W := W + W' + rB p A (μR p A) ^ (p - 1) • (W * W')) ?_
      (by rw [matrix_one_map_ringHom]; simp) ?_
    · rw [Matrix.mul_assoc, hW', ← Matrix.mul_assoc, hW, Matrix.map_mul, Matrix.mul_assoc]
    · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_add]
      abel
  · obtain ⟨V, hV⟩ := H.gal g
    have g1 : ∀ M : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A), (M.map (gR A g)).map (rB p A) = (M.map (rB p A)).map (BreuilKisin.gB A g) :=
      fun M => Matrix.ext fun _ _ => (Mor.morphism_map_toBmax _ _).symm
    have g2 : ∀ M : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A), (M.map (fR p A)).map (rB p A) = (M.map (rB p A)).map (BreuilKisin.fB A) :=
      fun M => Matrix.ext fun _ _ => (Mor.morphism_map_toBmax _ _).symm
    have g3 : ∀ M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A), (M.map (BreuilKisin.fB A)).map (BreuilKisin.gB A g) =
        (M.map (BreuilKisin.gB A g)).map (BreuilKisin.fB A) := fun M => Matrix.ext fun _ _ => σB_φB g _
    have e1 := congrArg (·.map (rB p A)) (G_eq H hV)
    have e2 := congrArg (·.map (rB p A)) hV
    have e3 := congrArg (·.map (BreuilKisin.gB A g)) hW
    simp only [Matrix.map_mul, g1, g2, g3] at e1 e2 e3
    rw [← g1 A0, hA0, g_aM, ← hA0] at e3
    rw [Matrix.map_mul, ← Matrix.mul_assoc]
    refine (congrArg (· * _) e2).trans ?_
    rw [Matrix.mul_assoc]
    congr 1
    obtain ⟨u, hu⟩ := g_mu (A := A) g
    refine (frobeniusEquationUniquelySolvable_map hA hh (WachFrobeniusMatrix X μ) d0).uq hμ hn (W := V.map (rB p A) * (1 + rB p A (μR p A) ^ (p - 1) • W).map (BreuilKisin.gB A g)
      + rB p A u.val ^ (p - 1) • W.map (BreuilKisin.gB A g) - W) ?_ hW ?_
    · rw [Matrix.mul_assoc, e3, ← Matrix.mul_assoc, e1, Matrix.map_mul, Matrix.mul_assoc]
    · rw [Matrix.map_add (rB p A) (map_add _), matrix_one_map_ringHom, smul_matrix_map, map_pow, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
      nth_rewrite 1 [Matrix.map_add _ (map_add _)]
      rw [matrix_one_map_ringHom, smul_matrix_map, map_pow, Mor.morphism_map_toBmax, ← hu, map_mul, mul_pow, mul_smul]
      simp only [smul_sub, smul_add]; abel
theorem per (hA : Coef p A) (hh : h + 2 ≤ p) (H : IsFontaineLaffaille h X μ ρ Y) :
    ∃ (P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (M : GL (Fin n) (BdRPlusWithCoefficients p A)),
    BreuilKisin.Inv ⊤ ρ P ∧ P * Q = tB p A ^ h • (1 : Matrix (Fin n) (Fin n) _) ∧
    P.map (BreuilKisin.fB A) = P * (X.val * Matrix.diagonal fun j => (p : A) ^ μ j).map (BreuilKisin.aB A) ∧
    P.map (iota p A) = M.val * Matrix.diagonal fun j => xiD p A ^ μ j := by
  obtain ⟨W, Z, hZ, uZ, h1, h2⟩ := ex_Z hA hh H
  obtain ⟨Q, hQ⟩ := ((HasScaledRightInverse.map (rB p A) H.inv).mul_unit uZ).of_dvd (t' := tB p A ^ h) (by
    rw [map_pow]; exact pow_dvd_pow_of_dvd (PadicHodge.max A hA).t_mu.symm.dvd h)
  have sj : ∀ M : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A), ∃ M1 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A), M1.map (fR p A) = M :=
    fun M => by
      choose V hV using fun i j => fR_bij.2 (M i j)
      exact ⟨Matrix.of V, Matrix.ext hV⟩
  obtain ⟨Y1, hY⟩ := sj Y
  have e1 : Y = Y1 * (X.val.map (aR p A) * Matrix.diagonal fun j => iR p A (Ψ 1 (qt p)) ^ μ j) :=
    Matrix.map_injective fR_bij.1 (by
      simp only [Matrix.map_mul, hY, f_aM, Matrix.diagonal_map (map_zero _), map_pow, fR_i, φΨ]
      exact H.phi)
  have e2 : HasScaledRightInverse (iR p A (mu1 p) ^ h) Y1 := by
    obtain ⟨V, hV⟩ := H.inv
    obtain ⟨V1, rfl⟩ := sj V
    exact ⟨V1, Matrix.map_injective fR_bij.1 (by
      simp only [Matrix.map_mul, hY, smul_matrix_map, matrix_one_map_ringHom, map_pow, fR_i, frobenius_muRoot, hV])⟩
  have u1 := (e2.map (coeffAinfToBdRPlus p A)).unit (by rw [map_pow]; exact (drs A hA).mu1.pow h)
  obtain ⟨u, hu⟩ := ((associated_qTilde_xi.map (iR p A)).map (coeffAinfToBdRPlus p A)).symm
  obtain ⟨c, hc⟩ : xiD p A ∣ coeffAinfToBdRPlus p A (μR p A) := map_dvd _ (map_dvd _ ((xi_dvd _).2 θ_mu))
  obtain ⟨N, hN⟩ := diag_comm (xiD p A) c (r := p - 1) (μ := μ) (fun j => by have := H.le j; omega) (W.map (io hA))
  have := bdRPlus_isAdicComplete_span_xi (p := p) (A := A)
  have u2 := unit_one_add_smul _ (mem_span_singleton_self (xiD p A)) N
  have u3 : IsUnit (Matrix.diagonal fun j => u.val ^ μ j) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact IsUnit.prod_iff.2 fun l _ => u.isUnit.pow _
  refine ⟨_, Q, (u1.mul (((a_unit X).map (coeffAinfToBdRPlus p A).mapMatrix).mul (u3.mul u2))).unit, h1, hQ, ?_, ?_⟩
  · rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, ← Matrix.map_mul, ← H.phi, Matrix.map_mul]
    exact congrArg (· * _) (Matrix.ext fun _ _ => Mor.morphism_map_toBmax _ _)
  · rw [IsUnit.unit_spec, ← coe_bmaxToDeRham_eq_iota hA, Matrix.map_mul, hZ, Matrix.map_add _ (map_add _), matrix_one_map_ringHom, smul_matrix_map, map_pow, io_rB_eq_rD, hc,
      show (Y.map (rB p A)).map (io hA) = Y.map (coeffAinfToBdRPlus p A) from Matrix.ext fun _ _ => io_rB_eq_rD hA _]
    simp only [Matrix.mul_assoc, ← hN]
    rw [e1, Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero _), ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc, map_pow, ← hu, mul_pow, mul_comm (u.val ^ _)]
    rfl
end
end TameTaylorWilesSystems.AinfFrobeniusEquations

open TameTaylorWilesSystems.AinfFrobeniusEquations in
theorem TameTaylorWilesSystems.fLper (p : ℕ) [Fact p.Prime] : TameTaylorWilesSystems.T.FontaineLaffaillePeriodMatrix p := by
  intro n h E X μ ρ Y hE hh H
  obtain ⟨P, Q, M, h⟩ := per (integers_isCoefficientRing E) hh H
  exact ⟨P, Q, M, h⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
open TameTaylorWilesSystems.AinfFrobeniusEquations in
theorem TameTaylorWilesSystems.fontaineLaffailleCrystalline_holds (p : ℕ) [Fact p.Prime] : TameTaylorWilesSystems.T.FontaineLaffailleCrystalline p := by
  intro n h E X μ ρ Y hE hh H
  have hA := integers_isCoefficientRing E
  obtain ⟨P, Q, M, h1, h2, h3, h4⟩ := per hA hh H
  have hc := IsFontaineLaffaille.cts hh H
  have hm := IsFontaineLaffaille.hom hh H
  have c1 : Crys ⊤ (toL ρ) := (W.crysMax n E ⊤ ρ hE (G.isRepL_of isOpen_univ (fun a _ b _ => hm a b) hc)).2
    ⟨E, le_rfl, P, Q, h, 0, hE, h2, fun g hg => by rw [pow_zero, one_smul]; exact h1 g hg⟩
  have c2 := (local_admissibility_laws p).cris_dR _ _ _ c1
  refine ⟨c1, c2, ?_⟩
  obtain ⟨U, hU, hU'⟩ := hc 1
  have u0 : IsUnit ((X.val * Matrix.diagonal fun j => (p : OE E) ^ μ j).map (BreuilKisin.aB (p := p) (OE E))) :=
    (((hasScaledRightInverse_diagonal_pow (p : OE E) H.le).unit_mul X.isUnit).map _).unit (by simpa using isUnit_p_bmaxPlusWithCoefficients.pow h)
  let δ : Dat (E := ⊥) (fun _ => μ) (inc (bot_le : ⊥ ≤ E)) :=
    { P := P, Q := Q, c := h, PQ := h2, A0 := u0.unit, phi := h3
      sm := fun i j => ⟨⊤, isOpen_univ, fun g _ => (Mor.morphism_map_toBmax _ _).trans (congrArg _ (galois_coeffInclusion g _))⟩
      γ := 1, M := M
      lat := by
        rw [Units.val_one, Matrix.mul_one, h4, Del]
        simp only [← Finset.sum_mul, ← map_sum, (deRham_component_decomposition.idem ⊥).1.complete, map_one, one_mul] }
  have hg : GalOn δ U ρ := ⟨hU, fun a _ b _ => hm a b, fun g hg i j => by simpa using hU' g hg trivial i j,
    fun k => (hc k).imp fun V hV => ⟨hV.1, fun g hg _ => hV.2 g hg trivial⟩, fun g _ => h1 g trivial,
    fun g _ => matrix_one_map_ringHom _, fun g _ σ a => by
      obtain ⟨a, ha⟩ := a
      obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.1 ha
      have : σ ⟨_, ha⟩ = algebraMap _ _ z := σ.commutes z
      rw [this, AlgEquiv.commutes]⟩
  have c3 := G.real_HT (bdRPlusProperties_holds p) ⊥ E bot_le _ δ U ρ hg 1 (IntermediateField.val _) fun _ => rfl
  have := (((local_admissibility_laws p).res n ⊤ U (toL ρ) (toL ρ) 1 1 hU (fun _ _ => trivial) (fun g _ => by simp)).2.2.2.1
    ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ c2)).2 1
  rw [mul_one] at this
  exact (this _).2 c3
end
section

open Matrix PadicHodge
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]

def pX (π : Equiv.Perm (Fin n)) (X : GL (Fin n) A) : GL (Fin n) A :=
  Units.map (Matrix.reindexAlgEquiv A A π.symm).toMonoidHom X

theorem val_pX_eq_submatrix (π : Equiv.Perm (Fin n)) (X : GL (Fin n) A) : (pX π X).val = X.val.submatrix π π := by
  simp [pX, reindex_apply]

theorem mul_sub_id {R : Type} [CommRing R] (M N : Matrix (Fin n) (Fin n) R) (π : Equiv.Perm (Fin n)) :
    M * N.submatrix id π = (M * N).submatrix id π := by
  ext i j; simp [mul_apply]

theorem IsFontaineLaffaille.perm {h : ℕ} {X : GL (Fin n) A} {μ : Fin n → ℕ} {ρ : Γ p → GL (Fin n) A}
    {Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (H : IsFontaineLaffaille (p := p) h X μ ρ Y) (π : Equiv.Perm (Fin n)) :
    IsFontaineLaffaille (p := p) h (pX π X) (μ ∘ π) ρ (Y.submatrix id π) := by
  obtain ⟨Y', hY'⟩ := H.inv
  refine ⟨fun j => H.le _, ?_, ⟨Y'.submatrix π id, ?_⟩, fun g => ?_⟩
  · have e : WachFrobeniusMatrix (p := p) (pX π X) (μ ∘ π) = (WachFrobeniusMatrix (p := p) X μ).submatrix π π := by
      rw [WachFrobeniusMatrix, WachFrobeniusMatrix, val_pX_eq_submatrix, ← submatrix_map, ← submatrix_mul_equiv (e₂ := π), submatrix_diagonal_equiv]
      rfl
    rw [e, submatrix_mul_equiv, ← H.phi, submatrix_map]
  · rw [submatrix_mul_equiv, submatrix_id_id, hY']
  · obtain ⟨W, hW⟩ := H.gal g
    refine ⟨W.submatrix π π, ?_⟩
    rw [← submatrix_map, mul_sub_id, hW, show (1 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) +
      iR p A (mu p) ^ (p - 1) • W.submatrix π π = (1 + iR p A (mu p) ^ (p - 1) • W).submatrix π π by
        ext i j; simp [one_apply], submatrix_mul_equiv]

theorem ex_perm {μ μ' : Fin n → ℕ} (e : Finset.univ.val.map μ = Finset.univ.val.map μ') :
    ∃ π : Equiv.Perm (Fin n), μ' = μ ∘ π := by
  classical
  have hc : ∀ c, Fintype.card {a // μ' a = c} = Fintype.card {b // μ b = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have := congrArg (Multiset.count c) e
    rw [Multiset.count_map, Multiset.count_map] at this
    have h1 : ∀ ν : Fin n → ℕ, (Finset.univ.val.filter fun a => c = ν a).card =
        (Finset.univ.filter fun a => ν a = c).card := fun ν => by
      rw [← Finset.filter_val, Finset.card_val]; congr 1; ext; simp [eq_comm]
    rw [h1, h1] at this
    exact this.symm
  exact ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hc c)),
    funext fun a => (Equiv.ofFiberEquiv_map _ a).symm⟩

theorem card_le {K : Type} [Field K] {μ μ' : Fin n → ℕ} {U U' : Matrix (Fin n) (Fin n) K}
    (hU : Fil μ μ' U) (h1 : U' * U = 1) (t : ℕ) :
    (Finset.univ.filter fun j => t ≤ μ' j).card ≤ (Finset.univ.filter fun i => t ≤ μ i).card := by
  classical
  set I := Finset.univ.filter fun i => t ≤ μ i
  set J := Finset.univ.filter fun j => t ≤ μ' j
  let B : Matrix I J K := U.submatrix (↑) (↑)
  let C : Matrix J I K := U'.submatrix (↑) (↑)
  have hCB : C * B = 1 := by
    ext a b
    have := congrFun (congrFun h1 a) b
    rw [mul_apply, one_apply] at this
    simp only [one_apply, Subtype.ext_iff]
    rw [← this, mul_apply]
    change ∑ i : I, U' a i * U i b = _
    rw [Finset.sum_coe_sort I (fun i => U' a i * U i b)]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have : μ i < μ' b := by
      have := b.2; simp only [J, I, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this hi
      omega
    rw [hU i b this, mul_zero]
  have := Matrix.rank_mul_le_right C B
  rw [hCB, Matrix.rank_one] at this
  have h2 := Matrix.rank_le_card_height B
  simp only [Fintype.card_coe] at this h2
  omega

theorem card_filter_eq (ν : Fin n → ℕ) (c : ℕ) : (Finset.univ.val.filter fun a => c = ν a).card =
    (Finset.univ.filter fun i => c ≤ ν i).card - (Finset.univ.filter fun i => c + 1 ≤ ν i).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i => c ≤ ν i)
    (fun i => c = ν i)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have e1 : (Finset.univ.filter fun i => c ≤ ν i ∧ c = ν i) = Finset.univ.filter fun i => c = ν i :=
    Finset.filter_congr fun i _ => by omega
  have e2 : (Finset.univ.filter fun i => c ≤ ν i ∧ ¬ c = ν i) = Finset.univ.filter fun i => c + 1 ≤ ν i :=
    Finset.filter_congr fun i _ => by omega
  rw [e1, e2] at h
  rw [← Finset.filter_val, Finset.card_val]
  omega

theorem weights_multiset_eq_of_filtered_iso {K : Type} [Field K] {μ μ' : Fin n → ℕ} {U U' : Matrix (Fin n) (Fin n) K}
    (hU : Fil μ μ' U) (hU' : Fil μ' μ U') (h1 : U' * U = 1) (h2 : U * U' = 1) :
    Finset.univ.val.map μ = Finset.univ.val.map μ' := by
  have e : ∀ t, (Finset.univ.filter fun i => t ≤ μ i).card = (Finset.univ.filter fun j => t ≤ μ' j).card :=
    fun t => le_antisymm (card_le hU' h2 t) (card_le hU h1 t)
  ext c
  rw [Multiset.count_map, Multiset.count_map, card_filter_eq, card_filter_eq, e, e]

section
variable {R : Type} [CommRing R] {a : A →+* R} {m : R} {h : ℕ}
theorem zero_of_dvd (nz : m ∈ nonZeroDivisors R) (am : ∀ x, m ∣ a x → x = 0)
    {Y Y' : Matrix (Fin n) (Fin n) R} (hY : Y * Y' = m ^ h • 1) {M : Matrix (Fin n) (Fin n) A}
    {V : Matrix (Fin n) (Fin n) R} (e : Y * M.map a = m ^ (h + 1) • V) : M = 0 := by
  have s := BreuilKisin.GaloisInvariantsOfPeriods.swap (pow_mem nz h) hY
  have e2 := congrArg (Y' * ·) e
  simp only [← Matrix.mul_assoc, s, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, pow_succ,
    mul_smul] at e2
  have e3 := BreuilKisin.GaloisInvariantsOfPeriods.smul_cancel (pow_mem nz h) e2
  ext i j
  exact am _ ⟨(Y' * V) i j, by simpa using congrFun (congrFun e3 i) j⟩
theorem zero_of_dvd' (nz : m ∈ nonZeroDivisors R) (am : ∀ x, m ∣ a x → x = 0)
    {Y Y' : Matrix (Fin n) (Fin n) R} (hY : Y * Y' = m ^ h • 1) {M : Matrix (Fin n) (Fin n) A}
    {V : Matrix (Fin n) (Fin n) R} (e : M.map a * Y = m ^ (h + 1) • V) : M = 0 := by
  have e2 := congrArg (· * Y') e
  simp only [Matrix.mul_assoc, hY, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, pow_succ,
    mul_smul] at e2
  have e3 := BreuilKisin.GaloisInvariantsOfPeriods.smul_cancel (pow_mem nz h) e2
  ext i j
  exact am _ ⟨(V * Y') i j, by simpa using congrFun (congrFun e3 i) j⟩
end
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open Matrix PadicHodge
namespace TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A : Type} [Field A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A]
  (h0 : (p : A) = 0)
include h0

theorem pkF : FB.TiltTensorProperties p (aR p A) (mφ p A).R (fun g => (mσ A g).R) (iR p A (mu p)) (iR p A (qt p)) :=
  FB.pk inferInstance h0

omit h0 in
theorem finL : IsFiniteLocalPadicAlgebra p A := ⟨inferInstance, inferInstance⟩

theorem one_of {h : ℕ} (hp : h + 2 ≤ p) {Y1 Y2 Q : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)}
    (hQ : Y1 * Q = iR p A (mu p) ^ h • 1) {U U' : Matrix (Fin n) (Fin n) A}
    {W W' : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)}
    (e1 : Y2 = Y1 * (U.map (aR p A) + iR p A (mu p) ^ (p - 1) • W))
    (e2 : Y1 = Y2 * (U'.map (aR p A) + iR p A (mu p) ^ (p - 1) • W')) : U * U' = 1 := by
  set m := iR p A (mu p)
  have K := pkF h0
  set V := W * U'.map (aR p A) + U.map (aR p A) * W' + m ^ (p - 1) • (W * W')
  have key : Y1 * (U * U' - 1).map (aR p A) = m ^ (h + 1) • -(m ^ (p - 1 - (h + 1)) • (Y1 * V)) := by
    have e3 : Y1 = Y1 * (U.map (aR p A) + m ^ (p - 1) • W) * (U'.map (aR p A) + m ^ (p - 1) • W') := by
      rw [← e1]; exact e2
    rw [smul_neg, smul_smul, ← pow_add, show h + 1 + (p - 1 - (h + 1)) = p - 1 by omega,
      Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_sub,
      Matrix.mul_one]
    have e4 : Y1 * (U.map (aR p A) + m ^ (p - 1) • W) * (U'.map (aR p A) + m ^ (p - 1) • W') =
        Y1 * (U.map (aR p A) * U'.map (aR p A)) + m ^ (p - 1) • (Y1 * V) := by
      simp only [V, Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_smul]
      abel
    rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, sub_eq_zero, ← e4, ← e3]
  exact sub_eq_zero.1 (zero_of_dvd K.nzd K.am hQ key)

theorem isFontaineLaffaille_iso {h : ℕ} (hp : 4 * h + 7 ≤ p) {X1 X2 : GL (Fin n) A} {μ1 μ2 : Fin n → ℕ}
    {ρ : Γ p → GL (Fin n) A} {Y1 Y2 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)}
    (F1 : IsFontaineLaffaille (p := p) h X1 μ1 ρ Y1) (F2 : IsFontaineLaffaille (p := p) h X2 μ2 ρ Y2) :
    ∃ U U' : Matrix (Fin n) (Fin n) A, Fil μ1 μ2 U ∧ Fil μ2 μ1 U' ∧ U * U' = 1 ∧ U' * U = 1 ∧
      U * X2.val = X1.val * weightScaledMatrix p μ1 μ2 U ∧
      ∃ W, Y2 = Y1 * (U.map (aR p A) + iR p A (mu p) ^ (p - 1) • W) := by
  obtain ⟨U, W, f1, r1, e1⟩ := fontaineLaffailleFullyFaithful_holds p n n h A X1 X2 μ1 μ2 ρ ρ Y1 Y2 1 finL h0 hp F1 F2
    (fun g => by simp)
  obtain ⟨U', W', f2, -, e2⟩ := fontaineLaffailleFullyFaithful_holds p n n h A X2 X1 μ2 μ1 ρ ρ Y2 Y1 1 finL h0 hp F2 F1
    (fun g => by simp)
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul] at e1 e2
  obtain ⟨Q1, hQ1⟩ := F1.inv
  obtain ⟨Q2, hQ2⟩ := F2.inv
  exact ⟨U, U', f1, f2, one_of h0 (by omega) hQ1 e1 e2, one_of h0 (by omega) hQ2 e2 e1, r1, W, e1⟩

theorem wt_eq {h : ℕ} (hp : 4 * h + 7 ≤ p) {X1 X2 : GL (Fin n) A} {μ1 μ2 : Fin n → ℕ}
    {ρ : Γ p → GL (Fin n) A} {Y1 Y2 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)}
    (F1 : IsFontaineLaffaille (p := p) h X1 μ1 ρ Y1) (F2 : IsFontaineLaffaille (p := p) h X2 μ2 ρ Y2) :
    Finset.univ.val.map μ1 = Finset.univ.val.map μ2 := by
  obtain ⟨U, U', f1, f2, h1, h2, -⟩ := isFontaineLaffaille_iso h0 hp F1 F2
  exact weights_multiset_eq_of_filtered_iso f1 f2 h2 h1

theorem eq_one_of {h : ℕ} {Y Q : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (hQ : Y * Q = iR p A (mu p) ^ h • 1)
    {c : Matrix (Fin n) (Fin n) A} (e : c.map (aR p A) * Y = Y) : c = 1 := by
  have K := pkF h0
  refine sub_eq_zero.1 (zero_of_dvd' K.nzd K.am hQ (V := 0) ?_)
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.sub_mul, e, Matrix.one_mul,
    sub_self, smul_zero]
end
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
