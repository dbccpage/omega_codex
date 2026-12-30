import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath.PGroupStableFlag
open Matrix

variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] {N : ℕ}

theorem exists_fixed (P : Subgroup (GL (Fin N) k)) (hP : IsPGroup p P) (W : Submodule k (Fin N → k))
    (hW : ∀ A ∈ P, ∀ w ∈ W, (A : Matrix (Fin N) (Fin N) k).mulVec w ∈ W) (hne : W ≠ ⊤) :
    ∃ v ∉ W, ∀ A ∈ P, (A : Matrix (Fin N) (Fin N) k).mulVec v - v ∈ W := by
  classical
  let Qt := (Fin N → k) ⧸ W
  let φ : P →* Module.End k Qt :=
    { toFun := fun A => W.mapQ W (Matrix.mulVecLin A.1.val) (fun w hw => hW A.1 A.2 w hw)
      map_one' := by
        apply Submodule.linearMap_qext
        ext x
        simp
      map_mul' := fun A B => by
        apply Submodule.linearMap_qext
        ext x
        simp only [LinearMap.coe_comp, Function.comp_apply, Module.End.mul_apply]
        erw [Submodule.mapQ_apply, Submodule.mapQ_apply]
        simp [Units.val_mul] }
  letI : MulAction P Qt := MulAction.compHom Qt φ
  haveI : Finite k := inferInstance
  haveI : Finite Qt := Finite.of_surjective _ (Submodule.Quotient.mk_surjective W)
  have hmod := IsPGroup.card_modEq_card_fixedPoints hP Qt
  have hcard : p ∣ Nat.card Qt := by
    haveI : Fintype k := Fintype.ofFinite k
    obtain ⟨n, hpn, hk⟩ := FiniteField.card k p
    haveI : Fintype Qt := Fintype.ofFinite Qt
    have hpos : 0 < Module.finrank k Qt := by
      have h1 := Submodule.finrank_quotient_add_finrank W
      have h2 := Submodule.finrank_lt hne
      simp only [Module.finrank_fin_fun] at h1 h2
      show 0 < Module.finrank k ((Fin N → k) ⧸ W)
      omega
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k), hk, ← pow_mul]
    exact dvd_pow_self p (by positivity)
  have h0 : (0 : Qt) ∈ MulAction.fixedPoints P Qt := fun A => by
    show φ A 0 = 0
    exact map_zero _
  by_contra hno
  push Not at hno
  have hall : ∀ q ∈ MulAction.fixedPoints P Qt, q = 0 := by
    intro q hq
    by_contra hq0
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
    have hv : v ∉ W := fun h => hq0 ((Submodule.Quotient.mk_eq_zero W).2 h)
    obtain ⟨A, hA, hAv⟩ := hno v hv
    apply hAv
    have := hq ⟨A, hA⟩
    change φ ⟨A, hA⟩ (Submodule.Quotient.mk v) = Submodule.Quotient.mk v at this
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk] at this
    exact (Submodule.Quotient.eq W).1 this
  have h1 : Nat.card (MulAction.fixedPoints P Qt) = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨0, h0⟩, fun q => Subtype.ext (hall q.1 q.2)⟩
  rw [h1] at hmod
  have : p ∣ 1 := (Nat.modEq_zero_iff_dvd.1 ((Nat.modEq_zero_iff_dvd.2 hcard).symm.trans hmod).symm)
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)


omit [Finite k] [CharP k p] in
theorem flag_aux [Finite k] [CharP k p] (P : Subgroup (GL (Fin N) k)) (hP : IsPGroup p P) :
    ∀ m ≤ N, ∃ v : Fin m → (Fin N → k), LinearIndependent k v ∧
      ∀ A ∈ P, ∀ j : Fin m, (A : Matrix (Fin N) (Fin N) k).mulVec (v j) - v j ∈ Submodule.span k (v '' {i | i < j}) := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨Fin.elim0, linearIndependent_empty_type, fun _ _ j => j.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨v, hli, hv⟩ := ih (by omega)
    let W := Submodule.span k (Set.range v)
    have hWst : ∀ A ∈ P, ∀ w ∈ W, (A : Matrix (Fin N) (Fin N) k).mulVec w ∈ W := by
      intro A hA w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        have h' : (A : Matrix (Fin N) (Fin N) k).mulVec (v j) = v j + ((A : Matrix (Fin N) (Fin N) k).mulVec (v j) - v j) := by abel
        rw [h']
        exact add_mem (Submodule.subset_span ⟨j, rfl⟩) (Submodule.span_mono (Set.image_subset_range _ _) (hv A hA j))
      | zero => simp
      | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
      | smul a x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ a hx
    have hne : W ≠ ⊤ := by
      intro h
      have h1 := finrank_range_le_card (R := k) v
      change Submodule.span k (Set.range v) = ⊤ at h
      rw [Set.finrank, h, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
      omega
    obtain ⟨u, hu, hAu⟩ := exists_fixed P hP W hWst hne
    refine ⟨Fin.snoc v u, linearIndependent_finSnoc.2 ⟨hli, hu⟩, fun A hA j => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]
      refine Submodule.span_mono ?_ (hAu A hA)
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, Fin.castSucc_lt_last i, by simp⟩
    · rw [Fin.snoc_castSucc]
      refine Submodule.span_mono ?_ (hv A hA j)
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨i.castSucc, by simpa using hi, by simp⟩

theorem exists_unitri (P : Subgroup (GL (Fin N) k)) (hP : IsPGroup p P) :
    ∃ Y : GL (Fin N) k, ∀ A ∈ P, ∀ i j, j ≤ i →
      (((Y⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) * (A : Matrix (Fin N) (Fin N) k) * (Y : Matrix (Fin N) (Fin N) k)) i j =
        if i = j then 1 else 0 := by
  classical
  obtain ⟨v, hli, hv⟩ := flag_aux P hP N le_rfl
  let Ym : Matrix (Fin N) (Fin N) k := Matrix.of fun i j => v j i
  have hYu : IsUnit Ym := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    convert hli using 1
    funext j i
    rfl
  refine ⟨hYu.unit, fun A hA i j hji => ?_⟩
  set M := ((hYu.unit⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) * A * (hYu.unit : Matrix (Fin N) (Fin N) k) with hMdef
  have hYM : Ym * M = (A : Matrix (Fin N) (Fin N) k) * Ym := by
    have e : (hYu.unit : Matrix (Fin N) (Fin N) k) = Ym := rfl
    have h2 : (hYu.unit : Matrix (Fin N) (Fin N) k) * M = (A : Matrix (Fin N) (Fin N) k) * hYu.unit := by
      rw [hMdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    rwa [e] at h2
  obtain ⟨l, hl, hlv⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1 (hv A hA j)
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hlv
  have hcol : ∑ i', M i' j • v i' = (A : Matrix (Fin N) (Fin N) k).mulVec (v j) := by
    ext i''
    have := congrFun (congrFun hYM i'') j
    simp only [Matrix.mul_apply, Ym, Matrix.of_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hzero := Fintype.linearIndependent_iff.1 hli (fun i' => M i' j - ((if i' = j then 1 else 0) + l i')) (by
    simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hcol, hlv, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    abel) i
  have hli0 : l i = 0 := by
    by_contra h
    have := hl (Finsupp.mem_support_iff.2 h)
    exact absurd (show i < j from this) (not_lt.2 hji)
  rw [hli0, add_zero] at hzero
  exact sub_eq_zero.1 hzero

end ArtinAllFieldsProofs.CrystallinePath.PGroupStableFlag
