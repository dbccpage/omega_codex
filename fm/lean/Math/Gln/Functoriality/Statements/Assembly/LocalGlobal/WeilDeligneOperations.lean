import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.OperationDefs
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
section
open scoped Classical Matrix
open Module Finset LocalCorrespondence LocalCorrespondence.LF
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneOperationsUnique
open WeilDeligneDirectSum₂
variable {x : LocalCorrespondence.LF} {ι : Type} [Fintype ι] {d : ι → ℕ} {n : ℕ}

theorem gl_of {E : Type} [AddCommGroup E] [Module ℂ E] (e e' : E ≃ₗ[ℂ] Fin n → ℂ) :
    ∃ X : GL (Fin n) ℂ, ∀ v, X.val *ᵥ e v = e' v := by
  let T : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := e.symm.trans e'
  refine ⟨⟨LinearMap.toMatrix' T.toLinearMap, LinearMap.toMatrix' T.symm.toLinearMap, ?_, ?_⟩, fun v => ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    simp
  · rw [← LinearMap.toMatrix'_comp]
    simp
  · simp [T, LinearMap.toMatrix'_mulVec]

theorem mulVec_Ph_of_intertwining {j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ} {C : Mat n} {B : ∀ i, Mat (d i)}
    (h : ∀ i, C * j i = j i * B i) (v) : C *ᵥ SumMulVec₂ j v = SumMulVec₂ j fun i => B i *ᵥ v i := by
  rw [sumMulVec_apply, sumMulVec_apply, ← Matrix.mulVecLin_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]

theorem comm_of {j j' : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ} {A A' X : Mat n} {B : ∀ i, Mat (d i)}
    (hX : ∀ v, X *ᵥ SumMulVec₂ j v = SumMulVec₂ j' v) (hs : Function.Surjective (SumMulVec₂ j))
    (h : ∀ i, A * j i = j i * B i) (h' : ∀ i, A' * j' i = j' i * B i) : A' * X = X * A := by
  refine mat_ext fun a => ?_
  obtain ⟨v, rfl⟩ := hs a
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hX, mulVec_Ph_of_intertwining h', mulVec_Ph_of_intertwining h, hX]

theorem iso_sum {V : ∀ i, LocalCorrespondence.WD x (d i)} {s : ι → ℂ} {U U' : LocalCorrespondence.WD x (∑ i, d i)}
    (hU : LocalCorrespondence.WD.IsSum V s U) (hU' : LocalCorrespondence.WD.IsSum V s U') : U.Iso U' := by
  obtain ⟨-, j, hj, h⟩ := hU
  obtain ⟨-, j', hj', h'⟩ := hU'
  have b := sumMulVec_bijective rfl hj
  have b' := sumMulVec_bijective rfl hj'
  obtain ⟨X, hX⟩ := gl_of (LinearEquiv.ofBijective (SumMulVec₂ j) b) (LinearEquiv.ofBijective (SumMulVec₂ j') b')
  have hX' : ∀ v, X.val *ᵥ SumMulVec₂ j v = SumMulVec₂ j' v := hX
  refine ⟨X, comm_of hX' b.2 (fun i => (h i).1) fun i => (h' i).1, fun w => ?_⟩
  refine comm_of (B := fun i => nrm (s i) w • (V i).ρ w) hX' b.2 (fun i => ?_) fun i => ?_
  · rw [(h i).2 w, Matrix.mul_smul]
  · rw [(h' i).2 w, Matrix.mul_smul]
theorem gen_mul' {j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ} (X : GL (Fin n) ℂ)
    (h : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤) :
    ⨆ i, LinearMap.range (X.val * j i).mulVecLin = ⊤ := by
  have hs : Function.Surjective X.val.mulVecLin := fun y =>
    ⟨(X⁻¹).val *ᵥ y, by simp [Matrix.mulVec_mulVec]⟩
  simp only [Matrix.mulVecLin_mul, LinearMap.range_comp]
  rw [← Submodule.map_iSup, h, Submodule.map_top, LinearMap.range_eq_top.2 hs]
theorem sum_of_iso {V : ∀ i, LocalCorrespondence.WD x (d i)} {s : ι → ℂ} {U U' : LocalCorrespondence.WD x (∑ i, d i)}
    (h : LocalCorrespondence.WD.IsSum V s U) (hX : U.Iso U') : LocalCorrespondence.WD.IsSum V s U' := by
  obtain ⟨X, x1, x2⟩ := hX
  obtain ⟨hn, j, hj, hh⟩ := h
  refine ⟨hn, fun i => X.val * j i, gen_mul' X hj, fun i => ⟨?_, fun w => ?_⟩⟩
  · have := (hh i).1
    rw [← Matrix.mul_assoc, x1, Matrix.mul_assoc, this, Matrix.mul_assoc]
  · have := (hh i).2 w
    rw [← Matrix.mul_assoc, x2 w, Matrix.mul_assoc, this, Matrix.mul_smul, Matrix.mul_assoc]
end WeilDeligneDictionary.WeilDeligneOperationsUnique
end
end
section
open Polynomial Finset Matrix LocalCorrespondence LocalCorrespondence.LF TotallyRealAndCMFunctoriality
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneOperationsUnique
open WeilDeligneSymmetricPower
variable {x : LocalCorrespondence.LF} {k : ℕ}

theorem mat_span {n : ℕ} {A B : Mat n} {S : Set (Fin n → ℂ)} (hS : Submodule.span ℂ S = ⊤)
    (h : ∀ c ∈ S, A *ᵥ c = B *ᵥ c) : A = B :=
  WeilDeligneDirectSum₂.mat_ext fun a => DFunLike.congr_fun (LinearMap.ext_on (f := A.mulVecLin) (g := B.mulVecLin) hS h) a

theorem sq_zero {N : Mat 2} (h : IsNilpotent N) : N ^ 2 = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  have h2 : N.charpoly - X ^ Fintype.card (Fin 2) = 0 := h1.eq_zero
  have h3 : N.charpoly = X ^ 2 := by simpa [sub_eq_zero] using h2
  have h4 := Matrix.aeval_self_charpoly N
  rwa [h3, map_pow, aeval_X] at h4

def fil (k : ℕ) (N : Mat 2) (r : ℕ) : Submodule ℂ (Fin (k + 1) → ℂ) :=
  Submodule.span ℂ {c | ∃ a : Fin k → Fin 2 → ℂ, c = tM k a ∧ r ≤ (univ.filter fun i => N *ᵥ a i = 0).card}

theorem fil_step {N : Mat 2} (h2 : N ^ 2 = 0) (r : ℕ) {c} (hc : c ∈ fil k N r) : symPowerDerivation k N *ᵥ c ∈ fil k N (r + 1) := by
  have hm : fil k N r ≤ (fil k N (r + 1)).comap (symPowerDerivation k N).mulVecLin := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl, hr⟩
    change symPowerDerivation k N *ᵥ tM k a ∈ fil k N (r + 1)
    rw [symPowerLie_mulVec_symTensor]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases c0 : N *ᵥ a i = 0
    · rw [(tM k).map_coord_zero i (by simp [c0])]
      exact Submodule.zero_mem _
    · refine Submodule.subset_span ⟨_, rfl, ?_⟩
      have hs : insert i (univ.filter fun l => N *ᵥ a l = 0) ⊆
          univ.filter fun l => N *ᵥ Function.update a i (N *ᵥ a i) l = 0 := by
        intro l hl
        rcases mem_insert.1 hl with rfl | hl
        · refine mem_filter.2 ⟨mem_univ _, ?_⟩
          rw [Function.update_self, Matrix.mulVec_mulVec, ← pow_two, h2, Matrix.zero_mulVec]
        · have hne : l ≠ i := fun e => c0 (e ▸ (mem_filter.1 hl).2)
          simpa [Function.update_of_ne hne] using (mem_filter.1 hl).2
      have := card_le_card hs
      have hn : i ∉ univ.filter fun l => N *ᵥ a l = 0 := fun hm => c0 (mem_filter.1 hm).2
      rw [card_insert_of_notMem hn] at this
      omega
  exact hm hc

theorem isNilpotent_symN {N : Mat 2} (h : IsNilpotent N) : IsNilpotent (symPowerDerivation k N) := by
  have h2 := sq_zero h
  have hp : ∀ m c, (symPowerDerivation k N ^ m) *ᵥ c ∈ fil k N m := by
    intro m
    induction m with
    | zero =>
      intro c
      have ht : (⊤ : Submodule ℂ (Fin (k + 1) → ℂ)) ≤ fil k N 0 := by
        rw [← span_range_tM_eq_top k]
        refine Submodule.span_mono ?_
        rintro _ ⟨a, rfl⟩
        exact ⟨a, rfl, Nat.zero_le _⟩
      simpa using ht (Submodule.mem_top (x := c))
    | succ m ih =>
      intro c
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact fil_step h2 m (ih c)
  have h0 : fil k N (k + 1) = ⊥ := by
    refine (Submodule.span_eq_bot).2 ?_
    rintro _ ⟨a, -, hr⟩
    have := card_le_univ (univ.filter fun i => N *ᵥ a i = 0)
    simp only [Fintype.card_fin] at this
    omega
  refine ⟨k + 1, WeilDeligneDirectSum₂.mat_ext fun c => ?_⟩
  have := hp (k + 1) c
  rw [h0, Submodule.mem_bot] at this
  simpa using this

theorem rel_sym {g N : Mat 2} {c : ℂ} (h : g * N = c • (N * g)) : symPowerMatrix k g * symPowerDerivation k N = c • (symPowerDerivation k N * symPowerMatrix k g) := by
  refine mat_span (span_range_tM_eq_top k) ?_
  rintro _ ⟨a, rfl⟩
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, symPowerLie_mulVec_symTensor, symPowerMatrix_mulVec_symTensor, symPowerLie_mulVec_symTensor,
    ← Matrix.mulVecLin_apply, map_sum, Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVecLin_apply, symPowerMatrix_mulVec_symTensor, ← (tM k).map_update_smul]
  congr 1
  funext l
  by_cases e : l = i
  · subst e
    simp only [Function.update_self, Matrix.mulVec_mulVec, h, Matrix.smul_mulVec]
  · simp only [Function.update_of_ne e]

def symPowerWeilDeligne₂ (k : ℕ) (V : WD x 2) : WD x (k + 1) where
  ρ := { toFun := fun w => symPowerMatrix k (V.ρ w)
         map_one' := by simp [symPowerMatrix_one]
         map_mul' := fun a b => by simp [symPowerMatrix_mul] }
  N := symPowerDerivation k V.N
  smooth := WeilDeligneDirectSum₂.open_of V.smooth (map_one V.ρ) fun w hw => by
    have : V.ρ w = 1 := hw
    simp [this, symPowerMatrix_one]
  nil := isNilpotent_symN V.nil
  rel := fun w => rel_sym (V.rel w)
  ss := fun w => isSemisimple_symPowerMatrix k _ (V.ss w)

theorem symPowerWeilDeligne_rho (V : WD x 2) (w) : (symPowerWeilDeligne₂ k V).ρ w = symPowerMatrix k (V.ρ w) := rfl
theorem symPowerWeilDeligne_monodromy (V : WD x 2) : (symPowerWeilDeligne₂ k V).N = symPowerDerivation k V.N := rfl

theorem exists_sort (k : ℕ) (v : Fin k → Fin 2) : ∃ (σ : Equiv.Perm (Fin k)) (j : Fin (k + 1)),
    ∀ l, (Pi.single (v (σ l)) 1 : Fin 2 → ℂ) = if l.val < j.val then ![0, 1] else ![1, 0] := by
  let f : Fin k → ℕ := fun l => 1 - (v l).val
  have hm := Tuple.monotone_sort f
  set σ := Tuple.sort f
  let P : ℕ → Prop := fun j => ∀ h : j < k, v (σ ⟨j, h⟩) ≠ 1
  have hP : ∃ j, P j := ⟨k, fun h => absurd h (lt_irrefl k)⟩
  classical
  have hj := Nat.find_spec hP
  have le : Nat.find hP ≤ k := Nat.find_min' hP fun h => absurd h (lt_irrefl k)
  have a1 : ∀ l : Fin k, l.val < Nat.find hP → v (σ l) = 1 := fun l hl => by
    have := Nat.find_min hP hl
    simp only [P, not_forall, not_not] at this
    obtain ⟨_, h'⟩ := this
    exact h'
  have a2 : ∀ l : Fin k, Nat.find hP ≤ l.val → v (σ l) = 0 := fun l hl => by
    have hlt : Nat.find hP < k := lt_of_le_of_lt hl l.2
    have h0 : v (σ ⟨_, hlt⟩) = 0 := by
      have := hj hlt
      omega
    have := hm (show (⟨_, hlt⟩ : Fin k) ≤ l from hl)
    simp only [Function.comp, f, h0] at this
    simp at this
    omega
  refine ⟨σ, ⟨Nat.find hP, by omega⟩, fun l => ?_⟩
  by_cases c : l.val < Nat.find hP
  · simp only [c, if_true, a1 l c]
    funext i
    fin_cases i <;> simp
  · simp only [c, if_false, a2 l (not_lt.1 c)]
    funext i
    fin_cases i <;> simp

theorem factor (t : MultilinearMap ℂ (fun _ : Fin k => Fin 2 → ℂ) (Fin (k + 1) → ℂ))
    (hs : ∀ (a : Fin k → Fin 2 → ℂ) (σ : Equiv.Perm (Fin k)), t (a ∘ σ) = t a) :
    ∃ X : Mat (k + 1), ∀ a, X *ᵥ tM k a = t a := by
  let mono : Fin (k + 1) → Fin k → Fin 2 → ℂ := fun j l => if l.val < j.val then ![0, 1] else ![1, 0]
  let X : Mat (k + 1) := Matrix.of fun i j => t (mono j) i
  have hX : ∀ j, X *ᵥ tM k (mono j) = t (mono j) := fun j => by
    have e : tM k (mono j) = Pi.single j 1 := by
      rw [tM_eq_cf_prod_lin, prod_mono k j.val (by omega), cf_X_pow_eq_single]
    rw [e, Matrix.mulVec_single_one]
    rfl
  refine ⟨X, fun a => ?_⟩
  have key : X.mulVecLin.compMultilinearMap (tM k) = t := by
    refine Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ (Fin 2)) fun v => ?_
    obtain ⟨σ, j, h⟩ := exists_sort k v
    have e : ((fun i => Pi.basisFun ℂ (Fin 2) (v i)) ∘ σ) = mono j := by
      funext l
      simpa [mono] using h l
    change X *ᵥ tM k _ = _
    rw [← hs _ σ, ← tM_comp_perm k _ σ, e, hX]
  exact DFunLike.congr_fun key a

theorem iso_sym {V : WD x 2} {U : WD x (k + 1)} (h : V.IsSym k U) : (symPowerWeilDeligne₂ k V).Iso U := by
  obtain ⟨-, -, t, ht, h⟩ := h
  obtain ⟨X, hX⟩ := factor t fun a σ => (h a).1 σ
  have hu : IsUnit X := by
    refine Matrix.mulVec_surjective_iff_isUnit.1 ?_
    have hr : (⊤ : Submodule ℂ (Fin (k + 1) → ℂ)) ≤ LinearMap.range X.mulVecLin := by
      rw [← ht]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨_, hX a⟩
    exact fun c => hr (Submodule.mem_top (x := c))
  refine ⟨hu.unit, mat_span (span_range_tM_eq_top k) ?_, fun w => mat_span (span_range_tM_eq_top k) ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [IsUnit.unit_spec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hX, (h a).2.1, symPowerWeilDeligne_monodromy, symPowerLie_mulVec_symTensor,
      ← Matrix.mulVecLin_apply X, map_sum]
    exact sum_congr rfl fun i _ => (hX _).symm
  · rintro _ ⟨a, rfl⟩
    rw [IsUnit.unit_spec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hX, (h a).2.2 w, symPowerWeilDeligne_rho, symPowerMatrix_mulVec_symTensor, hX]
end WeilDeligneDictionary.WeilDeligneOperationsUnique
end
end
section
open LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace WeilDeligneDictionary
theorem opSum : OpSum := by
  intro x ι _ d V s
  obtain ⟨U, hU⟩ := WeilDeligneDirectSum₂.exSum' V s
  exact ⟨U, fun U' => ⟨fun h => WeilDeligneOperationsUnique.iso_sum hU h, fun h => WeilDeligneOperationsUnique.sum_of_iso hU h⟩⟩
theorem opSym : OpSym := by
  intro x k V
  refine ⟨WeilDeligneOperationsUnique.symPowerWeilDeligne₂ k V, fun U => ⟨WeilDeligneOperationsUnique.iso_sym, fun h => ?_⟩⟩
  exact WeilDeligneSymmetricPower.isSym_of ⟨1, by simp, by simp⟩ h (fun _ => rfl) rfl
end WeilDeligneDictionary
end
end
section
open LocalCorrespondence LocalCorrespondence.LF SymmetricPowerDeduction.Loc
noncomputable section
namespace WeilDeligneDictionary.ParameterOperationsDimension
variable {x : LF}

theorem parameterDim_sum₂ {l : SymmetricPowerDeduction.Loc} {ι : Type} (S : Finset ι) (f : ι → l.Par) :
    parameterDim (∑ i ∈ S, f i) = ∑ i ∈ S, parameterDim (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, parameterDim_add, ih]

theorem dim_tensor_parameter (pt : WeilDeligneTheory.Pt) (φ ψ : WeilDeligneTheory.Par pt) : parameterDim (tenP φ ψ) = parameterDim φ * parameterDim ψ :=
  Nat.cast_injective (R := ℂ) (by
    rw [Nat.cast_mul, WeilDeligneTheory.Z_dim WeilDeligneTheory.weil, WeilDeligneTheory.Z_dim WeilDeligneTheory.weil, WeilDeligneTheory.Z_dim WeilDeligneTheory.weil, WeilDeligneTheory.z_tenP WeilDeligneTheory.weil])

theorem dim_dual (pt : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par pt) : parameterDim (dualP φ) = parameterDim φ :=
  Nat.cast_injective (R := ℂ) (by
    rw [WeilDeligneTheory.Z_dim WeilDeligneTheory.weil, WeilDeligneTheory.Z_dim WeilDeligneTheory.weil, WeilDeligneTheory.Z_dual WeilDeligneTheory.weil, inv_one])

theorem dim_one (pt : WeilDeligneTheory.Pt) (b : (WeilDeligneTheory.locOf pt).Irr × ℝ) :
    parameterDim ({b} : WeilDeligneTheory.Par pt) = (WeilDeligneTheory.locOf pt).dim b.1 := by
  show (Multiset.map (fun a : (WeilDeligneTheory.locOf pt).Irr × ℝ => (WeilDeligneTheory.locOf pt).dim a.1) ({b} : Multiset _)).sum = _
  rw [Multiset.map_singleton, Multiset.sum_singleton]

theorem dim_sing (pt : WeilDeligneTheory.Pt) (a k) (t : ℝ) :
    parameterDim ({((a, k), t)} : WeilDeligneTheory.Par pt) = (k + 1) * parameterDim ({((a, 0), t)} : WeilDeligneTheory.Par pt) := by
  refine (dim_one pt ((a, k), t)).trans (Eq.trans ?_ (congrArg (fun c => (k + 1) * c) (dim_one pt ((a, 0), t)).symm))
  show ⌊(a.1 1).re⌋₊ * (k + 1) = (k + 1) * (⌊(a.1 1).re⌋₊ * (0 + 1))
  ring

theorem oneClass (hI : WeilDeligneParameterBijection) (M : LocalFieldModel x) {n : ℕ} (Q : WD x n → Prop) (φ : WeilDeligneTheory.Par M.pt) (hd : parameterDim φ = n)
    (hQ : ∀ U : WD x n, Q U ↔ M.par U = φ) : OneClass Q := by
  obtain ⟨U, hU⟩ := (hI x M n).2 φ hd
  exact ⟨U, fun U' => by rw [hQ, (hI x M n).1 U U', hU, eq_comm]⟩

end WeilDeligneDictionary.ParameterOperationsDimension
namespace WeilDeligneDictionary
open ParameterOperationsDimension

theorem modelExtendsAlong_holds (H3 : LocalCorrespondence.WeilGroupIso) (H4 : LocalCorrespondence.PremodelExistence) (HM : LocalCorrespondence.PremodelTransport) (HZ : LocalCorrespondence.EXz) : ModelExtendsAlong := by
  intro x y e M
  obtain ⟨pt0, c0, tp⟩ := H4.2 y
  obtain ⟨i0, h0⟩ := H4.1 y pt0 c0 tp
  obtain ⟨pt', s, σ, F, -, -, h1⟩ := HM y pt0 c0 i0 (e.up M.ι) h0
  obtain ⟨z, c'', hle, -, -, hp, -⟩ := HZ x y e M.pt M.c M.ι pt' (F.symm.trans c0) M.pre h1
  exact ⟨hp.toModel₂ H3, hle.1, one_mem _, fun _ => rfl⟩

theorem operations (hA : LocalCorrespondence.ModelNonempty) (hE : ModelExtendsAlong) (hF : WeilDeligneDictionary.Flat) (hI : LocalCorrespondence.WeilDeligneParameterBijection) (hT : LocalCorrespondence.ParameterTensorCompat) (hD : LocalCorrespondence.WeilDeligneParameterDual)
    (hIr : WeilDeligneDictionary.ParameterIrreducibleCompat) (hSp : WeilDeligneDictionary.ParameterSpecialCompat) (hO : WeilDeligneDictionary.ModelExtensionCompat) (hR : LocalCorrespondence.ParameterRestrictionCompat) (hN : LocalCorrespondence.ParameterInductionCompat) (hS : OpSum) (hY : OpSym) :
    Operations := by
  intro x
  obtain ⟨M⟩ := hA x
  have dimV : ∀ {x : LF} (M : LocalFieldModel x) {n : ℕ} (V : WD x n), parameterDim (M.par V) = n :=
    fun {x} M {n} V => (((hF x M).2 n).1 V).2.1
  refine ⟨hS x, ?_, hY x, ?_, ?_, ?_, ?_⟩
  · intro n m V V'
    exact oneClass hI M _ (tenP (M.par V) (M.par V')) (by rw [dim_tensor_parameter, dimV, dimV])
      fun U => hT x M n m _ V V' U
  · intro n V
    exact oneClass hI M _ (dualP (M.par V)) (by rw [dim_dual, dimV]) fun U => hD x M n V U
  · intro m k V hV
    obtain ⟨a, t, h⟩ := (hIr x M m V).1 hV
    refine oneClass hI M _ {((a, k), t)} ?_ fun U => hSp x M m _ k V U a t h
    rw [dim_sing M.pt a k t, ← h, dimV]
  · intro y e n V
    obtain ⟨M', hM⟩ := hE x y e M
    exact oneClass hI M' _ (AutomorphicRepresentationsGL.resP M.pt M'.pt 1 (M.par V))
      ((WeilDeligneTheory.dim_restrictParameter WeilDeligneTheory.weil (hO x y e M M' 1 hM).1 _).trans (dimV M V))
      fun U => hR x y e M M' 1 hM n V U
  · intro ι _ y e m V
    choose M' hM using fun i => hE x (y i) (e i) M
    refine oneClass hI M _ (∑ i, AutomorphicRepresentationsGL.indP M.pt (M' i).pt 1 ((M' i).par (V i))) ?_
      fun U => hN x M ι y e M' (fun _ => 1) hM m _ V U
    rw [parameterDim_sum₂]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hO x (y i) (e i) M (M' i) 1 (hM i)
    exact (WeilDeligneTheory.dim_induceParameter WeilDeligneTheory.weil h.1 _).trans (by rw [dimV, h.2.1])

end WeilDeligneDictionary
end
end
section
namespace WeilDeligneDictionary
theorem exists_model_extension : ModelExtendsAlong := modelExtendsAlong_holds LocalCorrespondence.Fin0.dw3 LocalCorrespondence.dw4 LocalCorrespondence.Fin0.mv (LocalCorrespondence.Fin0.finite_extension_statement_holds Fin1.ovFact)
theorem ops : Operations :=
  operations LocalCorrespondence.Fin0.modelNonempty_holds exists_model_extension flat pIso Fin1.parameterTensorCompat_holds Fin1.pDual Fin1.pIrr Fin1.parameterSpecialCompat_holds Fin1.ovFact Fin1.pRes Fin1.pInd opSum opSym
end WeilDeligneDictionary
end
