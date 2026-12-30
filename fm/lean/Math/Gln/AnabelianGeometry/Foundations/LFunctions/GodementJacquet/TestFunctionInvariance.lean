import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.EulerProduct
import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.FunctionalEquation
import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.LatticeFourierTransform
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ}
section
variable {O : ValuationSubring K} {π : Kˣ}
variable (O π) in
def MatrixEntriesDivisibleByPow (m : Matrix (Fin k) (Fin k) K) (n : ℤ) : Prop := ∀ a b, Lo.IsDivisibleByUniformizerPow O π (m a b) n
theorem MatrixEntriesDivisibleByPow.mul {x y : Matrix (Fin k) (Fin k) K} {n m : ℤ} (h : MatrixEntriesDivisibleByPow O π x n) (h' : MatrixEntriesDivisibleByPow O π y m) : MatrixEntriesDivisibleByPow O π (x * y) (n + m) := fun a b =>
  uniformizerPowDvd_sum Finset.univ fun c _ => dv_mul_add (h a c) (h' c b)
theorem MatrixEntriesDivisibleByPow.add {x y : Matrix (Fin k) (Fin k) K} {n : ℤ} (h : MatrixEntriesDivisibleByPow O π x n) (h' : MatrixEntriesDivisibleByPow O π y n) : MatrixEntriesDivisibleByPow O π (x + y) n := fun a b => uniformizerPowDvd_add (h a b) (h' a b)
theorem MatrixEntriesDivisibleByPow.mono (hu : WhittakerUnfolding.IsUniformizerOfValuationSubring O π) {x : Matrix (Fin k) (Fin k) K} {n m : ℤ} (h : MatrixEntriesDivisibleByPow O π x n) (e : m ≤ n) : MatrixEntriesDivisibleByPow O π x m := fun a b => uniformizerPowDvd_mono hu (h a b) e
theorem MatrixEntriesDivisibleByPow.tr {x : Matrix (Fin k) (Fin k) K} {n : ℤ} (h : MatrixEntriesDivisibleByPow O π x n) : Lo.IsDivisibleByUniformizerPow O π x.trace n := uniformizerPowDvd_sum Finset.univ fun a _ => h a a
theorem md0 {c : GL (Fin k) K} : MatrixEntriesDivisibleByPow O π c.val 0 ↔ Lo.Int O c := forall₂_congr fun _ _ => dv0
theorem mdK {c : GL (Fin k) K} (h : c ∈ Lo.IntegralGeneralLinearSubgroup O k) : MatrixEntriesDivisibleByPow O π c.val 0 := md0.2 (mem_Kg_iff_integral_and_inv_integral.1 h).1
theorem md_mul_Kg_iff {x : Matrix (Fin k) (Fin k) K} {n : ℤ} {h h' : GL (Fin k) K} (a : h ∈ Lo.IntegralGeneralLinearSubgroup O k) (b : h' ∈ Lo.IntegralGeneralLinearSubgroup O k) : MatrixEntriesDivisibleByPow O π (h.val * x * h'.val) n ↔ MatrixEntriesDivisibleByPow O π x n := by
  refine ⟨fun c => ?_, fun c => by simpa using ((mdK a).mul c).mul (mdK b)⟩
  have := ((mdK (inv_mem a)).mul c).mul (mdK (inv_mem b))
  rwa [zero_add, add_zero, mul_assoc h.val, Units.inv_mul_cancel_left, Units.mul_inv_cancel_right] at this
theorem md_neg_iff_int_scalar_mul {c : GL (Fin k) K} {n : ℤ} : MatrixEntriesDivisibleByPow O π c.val (-n) ↔ Lo.Int O (Lo.pw π (fun _ => n) * c) := forall₂_congr fun a b => by
  rw [Units.val_mul, uniformizerDiagonal_val₃, diagonal_mul, Lo.IsDivisibleByUniformizerPow, _root_.zpow_neg, div_inv_eq_mul, mul_comm]
theorem pw_const_mul_zpow_units (s : ℤˣ) (n : ℤ) (c : GL (Fin k) K) : (Lo.pw π (fun _ => s * n) * c) ^ (s : ℤ) = Lo.pw π (fun _ => n) * c ^ (s : ℤ) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · simp only [Units.val_neg, Units.val_one, _root_.zpow_neg, zpow_one, _root_.mul_inv_rev]
    rw [pw_inv_eq_pw_neg, pw_const_mul_eq_mul_pw_const n]
    congr 2; funext; simp
end
variable (om ψ pi) in
def LatticeCosetTestFunction (T : Finset (P ka K)) (y₀ : AdelicMatrixFamily ka K k) (D : Fin k → Fin k → B.HDiv ka K) (U y : AdelicMatrixFamily ka K k) : Om :=
  if ∀ V ∈ T, ∀ a b, Lo.IsDivisibleByUniformizerPow V.1 (pi V) ((y V - y₀ V) a b) (-D a b V) then bi om ψ y U else 0
theorem bi_congr {T : Finset (P ka K)} {U y y' : AdelicMatrixFamily ka K k} (hU : ∀ V ∉ T, U V = 0) (h : ∀ V ∈ T, y V = y' V) : bi om ψ y U = bi om ψ y' U := by
  rw [bi, bi]; congr 2; funext V
  by_cases a : V ∈ T
  · rw [h V a]
  · simp [hU V a]
theorem pt_congr {T : Finset (P ka K)} {y₀ D} {U y y' : AdelicMatrixFamily ka K k} (hU : ∀ V ∉ T, U V = 0) (h : ∀ V ∈ T, y V = y' V) : LatticeCosetTestFunction om ψ pi T y₀ D U y = LatticeCosetTestFunction om ψ pi T y₀ D U y' :=
  if_congr (forall₂_congr fun V a => by rw [h V a]) (bi_congr hU h) rfl
theorem fD_apply (T : Finset (P ka K)) (V : P ka K) : FunctionFieldLFunctionRoots.fD T V = if V ∈ T then 1 else 0 := by
  simp [FunctionFieldLFunctionRoots.fD, Finsupp.finsetSum_apply, Finsupp.single_apply]
def vl (s : ℤˣ) (y : Fam ka K k) : AdelicMatrixFamily ka K k := fun V => (y V ^ (s : ℤ)).val
def pD (pi : P ka K → Kˣ) (k : ℕ) (D : B.HDiv ka K) : Fam ka K k := fun V => Lo.pw (pi V) fun _ => D V
theorem isAdelicFamily_pD (D : B.HDiv ka K) : IsAdelicFamily (pD pi k D) := ad_of D.support fun V hV => by
  rw [pD, Finsupp.notMem_support_iff.1 hV]; exact (uniformizerDiagonal_zero₂ (π := pi V) (k := k)) ▸ one_mem _
namespace HeckeEigenvalueFrame
variable (E : HeckeEigenvalueFrame gen K0 om ψ pi)
include E
theorem cong_iff {V : P ka K} {n : ℤ} {h : GL (Fin k) K} : Cong V n h ↔ h ∈ Kx k V ∧ MatrixEntriesDivisibleByPow V.1 (pi V) (h.val - 1) n :=
  and_congr_right fun _ => ⟨fun a i j => dv_iff_valuation_le_zpow₃.2 (a _ (E.hp V) i j), fun a t ht i j => by rw [unif_eq ht (E.hp V)]; exact dv_iff_valuation_le_zpow₃.1 (a i j)⟩
theorem bound (T : Finset (P ka K)) (y : AdelicMatrixFamily ka K k) : ∃ M : ℕ, ∀ V ∈ T, MatrixEntriesDivisibleByPow V.1 (pi V) (y V) (-M) := by
  have : ∀ p : T × Fin k × Fin k, ∃ n : ℕ, Lo.IsDivisibleByUniformizerPow p.1.1.1 (pi p.1) (y p.1 p.2.1 p.2.2) (-n) := fun p => by
    by_cases a : y p.1 p.2.1 p.2.2 = 0
    · exact ⟨0, a ▸ uniformizerPowDvd_zero _⟩
    obtain ⟨-, _, b, -⟩ := E.loc p.1
    obtain ⟨m, hm⟩ := b.2.2.1 _ a
    exact ⟨m.natAbs, uniformizerPowDvd_mono (E.un _) (dv_iff_valuation_le_zpow₃.2 hm.le) (by omega)⟩
  choose n hn using this
  obtain ⟨M, hM⟩ := Finite.exists_le n
  exact ⟨M, fun V hV a b => uniformizerPowDvd_mono (E.un _) (hn (⟨V, hV⟩, a, b)) (by have := hM (⟨V, hV⟩, a, b); omega)⟩
theorem exists_inAdelicMatrixLattice_of_finite_support {T : Finset (P ka K)} {y : AdelicMatrixFamily ka K k} (h : ∀ V ∉ T, y V = 0) : ∃ A, InAdelicMatrixLattice A y := by
  obtain ⟨M, hM⟩ := E.bound T y
  refine ⟨(M : ℤ) • FunctionFieldLFunctionRoots.fD T, (E.mem_lat (D := fun _ _ => _)).2 fun V a b => ?_⟩
  by_cases c : V ∈ T
  · simpa [fD_apply, c] using hM V c a b
  · simpa [h V c] using uniformizerPowDvd_zero _
theorem Ph_eq_ite_latticeCosetTestFunction {T : Finset (P ka K)} {y₀ U : AdelicMatrixFamily ka K k} {D : Fin k → Fin k → B.HDiv ka K} {D₀ : B.HDiv ka K} (h0 : ∀ V ∉ T, y₀ V = 0) (hD : ∀ V ∉ T, ∀ a b, D a b V = D₀ V) (y) :
    LatticeCosetCharacter om ψ y₀ D U y = if ∀ V ∉ T, MatrixEntriesDivisibleByPow V.1 (pi V) (y V) (-D₀ V) then LatticeCosetTestFunction om ψ pi T y₀ D U y else 0 := by
  rw [LatticeCosetTestFunction, ← ite_and, LatticeCosetCharacter]
  refine if_congr (E.mem_lat.trans ⟨fun h => ⟨fun V c a b => by simpa [h0 V c, hD V c] using h V a b, fun V _ => h V⟩, fun h V a b => ?_⟩) rfl rfl
  by_cases c : V ∈ T
  · exact h.2 V c a b
  · simpa [h0 V c, hD V c] using h.1 V c a b
theorem pt_inv (T : Finset (P ka K)) (y₀ : AdelicMatrixFamily ka K k) (D : Fin k → Fin k → B.HDiv ka K) {U : AdelicMatrixFamily ka K k} (hU : ∀ V ∉ T, U V = 0) : ∃ M : ℕ,
    (∀ y, LatticeCosetTestFunction om ψ pi T y₀ D U y ≠ 0 → ∀ V ∈ T, MatrixEntriesDivisibleByPow V.1 (pi V) (y V) (-M)) ∧ ∀ N : B.HDiv ka K, 0 ≤ N → (∀ V ∈ T, (M : ℤ) ≤ N V) → ∀ y (h h' : Fam ka K k), IsInPrincipalCongruenceLevel N h → IsInPrincipalCongruenceLevel N h' →
      LatticeCosetTestFunction om ψ pi T y₀ D U (fun V => (h V).val * y V * (h' V).val) = LatticeCosetTestFunction om ψ pi T y₀ D U y := by
  obtain ⟨M1, h1⟩ := E.bound T y₀
  obtain ⟨M2, h2⟩ := E.bound T U
  obtain ⟨M3, h3⟩ := Finite.exists_le fun p : T × Fin k × Fin k => (D p.2.1 p.2.2 p.1).natAbs
  obtain ⟨M4, h4⟩ := Finite.exists_le fun p : T => (K0 p).natAbs
  have bd : ∀ y, LatticeCosetTestFunction om ψ pi T y₀ D U y ≠ 0 → ∀ V ∈ T, MatrixEntriesDivisibleByPow V.1 (pi V) (y V) (-(M1 + M3)) := fun y hy V hV a b => by
    have c := h3 (⟨V, hV⟩, a, b)
    have := uniformizerPowDvd_add (uniformizerPowDvd_mono (m := -(M1 + M3)) (E.un V) ((by_contra fun a => hy (if_neg a) : ∀ V ∈ T, _) V hV a b) (by dsimp only at c; omega)) (uniformizerPowDvd_mono (E.un V) (h1 V hV a b) (by omega))
    simpa using this
  refine ⟨M1 + M2 + 2 * M3 + M4, fun y hy V hV => (bd y hy V hV).mono (E.un V) (by omega), fun N hN hM => ?_⟩
  have key : ∀ y (h h' : Fam ka K k), IsInPrincipalCongruenceLevel N h → IsInPrincipalCongruenceLevel N h' → LatticeCosetTestFunction om ψ pi T y₀ D U y ≠ 0 →
      LatticeCosetTestFunction om ψ pi T y₀ D U (fun V => (h V).val * y V * (h' V).val) = LatticeCosetTestFunction om ψ pi T y₀ D U y := fun y h h' a b hy => by
    let u : AdelicMatrixFamily ka K k := fun V => ((h V).val - 1) * y V * (h' V).val + y V * ((h' V).val - 1)
    have e : (fun V => (h V).val * y V * (h' V).val) = y + u := funext fun V => by simp only [u, Pi.add_apply]; noncomm_ring
    have hu : ∀ V ∈ T, MatrixEntriesDivisibleByPow V.1 (pi V) (u V) (M2 + M3 + M4) := fun V hV => by
      have := hM V hV
      exact ((((E.cong_iff.1 (a V)).2.mul (bd y hy V hV)).mul (mdK (b V).1)).mono (E.un V) (by omega)).add
        (((bd y hy V hV).mul (E.cong_iff.1 (b V)).2).mono (E.un V) (by omega))
    have c : ∀ V ∈ T, _ := by_contra fun a => hy (if_neg a)
    rw [e, LatticeCosetTestFunction, LatticeCosetTestFunction, if_pos c, if_pos, bi_add, bi.eq_1 _ _ u, E.om_eq_zero_of_forall_dv, ψ.map_zero_eq_one, mul_one]
    · intro V
      by_cases hV : V ∈ T
      · have := h4 ⟨V, hV⟩
        exact (((hu V hV).mul (h2 V hV)).mono (E.un V) (by dsimp only at this; omega)).tr
      · simpa [hU V hV] using uniformizerPowDvd_zero _
    · intro V hV i j
      have := h3 (⟨V, hV⟩, i, j)
      rw [Pi.add_apply, add_sub_right_comm]
      exact uniformizerPowDvd_add (c V hV i j) (uniformizerPowDvd_mono (E.un V) (hu V hV i j) (by dsimp only at this; omega))
  intro y h h' a b
  by_cases hy : LatticeCosetTestFunction om ψ pi T y₀ D U y = 0
  · rw [hy]
    by_contra n
    have := key _ _ _ ((E.jn hN).1 (inv_mem ((E.jn hN).2 a))) ((E.jn hN).1 (inv_mem ((E.jn hN).2 b))) n
    simp only [Pi.inv_apply, mul_assoc (h _).val, Units.inv_mul_cancel_left, Units.mul_inv_cancel_right] at this
    simp only [← mul_assoc] at this
    exact n (this.symm.trans hy)
  · exact key y h h' a b hy
theorem jn0 : AdelicCongruenceSubgroup k (0 : B.HDiv ka K) = Subgroup.pi Set.univ (Kx k) := by
  ext h; rw [E.jn le_rfl]; exact ⟨fun a V _ => (a V).1, fun a V => cong_zero_of_mem_Kx (a V trivial)⟩
theorem JN_le_pi_Kx {N : B.HDiv ka K} (hN : 0 ≤ N) : AdelicCongruenceSubgroup k N ≤ Subgroup.pi Set.univ (Kx k) := fun _ a V _ => ((E.jn hN).1 a V).1
theorem fin_bd {J : Subgroup (Fam ka K k)} (hJ : J ≤ Subgroup.pi Set.univ (Kx k)) (hi : J.relIndex (Subgroup.pi Set.univ (Kx k)) ≠ 0) (s : ℤˣ) (e : ℤ) (A : B.HDiv ka K)
    {F : Fam ka K k → Om} (hF : IsRightInvariantUnder₆ J F) (h : ∀ y, F y ≠ 0 → IsAdelicFamily y ∧ dg y = e ∧ ∀ V, MatrixEntriesDivisibleByPow V.1 (pi V) (vl s y V) (-A V)) : IsRightInvariantFiniteSupport J F := by
  have := E.fr.2.2.1
  let b : Fam ka K k := pD pi k ((s : ℤ) • A)
  let G : Fam ka K k → Om := fun y => if IsAdelicFamily y ∧ dg y = dg b + e ∧ ∀ V ∉ (∅ : Finset (P ka K)), Lo.Int V.1 (y V ^ (s : ℤ)) then 1 else 0
  have r : IsRightInvariantUnder₆ (Subgroup.pi Set.univ (Kx k)) G := fun y h hh => if_congr (E.IO_mul_iff_of_mem_Kx fun V => hh V trivial) rfl rfl
  have f : IsRightInvariantFiniteSupport _ G := (Sm_pi_eq_finsum r).2.2 ((E.inner ∅ (J := Kx k) (fun _ _ => rfl) (fun _ => le_rfl) s 0 (H := 0) (fun _ _ _ => rfl) (by simp) (dg b + e)).1.subset
    fun x hx => ⟨by simp, by_contra fun a => hx (if_neg a)⟩)
  have f2 := (Sm_eq_ix_mul_Sm E.kf.1 E.kf.2.2.1 hJ hi r).2 f
  refine ((Sm_comp_mul_left J f2.1 b).2 f2).mono hF fun y hy => ?_
  obtain ⟨a1, a2, a3⟩ := h y hy
  simp only [G]
  rw [if_pos ⟨adelic_mul (isAdelicFamily_pD _) a1, by rw [E.dg_mul_of_isAdelicFamily (isAdelicFamily_pD _) a1, a2], fun V _ => (pw_const_mul_zpow_units s (A V) (y V)).symm ▸ md_neg_iff_int_scalar_mul.1 (a3 V)⟩]
  exact one_ne_zero
theorem relIndex_JN_pi_Kx_ne_zero {N : B.HDiv ka K} (hN : 0 ≤ N) : (AdelicCongruenceSubgroup k N).relIndex (Subgroup.pi Set.univ (Kx k)) ≠ 0 := E.jn0 ▸ ((E.g0 k).2.2 N hN).2.1
theorem Ph_biinvariant_and_ker {T : Finset (P ka K)} {y₀ U : AdelicMatrixFamily ka K k} {D : Fin k → Fin k → B.HDiv ka K} {D₀ : B.HDiv ka K} (h0 : ∀ V ∉ T, y₀ V = 0) (hU : ∀ V ∉ T, U V = 0)
    (hD : ∀ V ∉ T, ∀ a b, D a b V = D₀ V) : ∃ M : ℕ, ∀ N : B.HDiv ka K, 0 ≤ N → (∀ V ∈ T, (M : ℤ) ≤ N V) →
      (∀ y (h h' : Fam ka K k), IsInPrincipalCongruenceLevel N h → IsInPrincipalCongruenceLevel N h' → LatticeCosetCharacter om ψ y₀ D U (fun V => (h V).val * y V * (h' V).val) = LatticeCosetCharacter om ψ y₀ D U y) ∧
      ∀ c s e, Ker N e fun y => c * LatticeCosetCharacter om ψ y₀ D U (vl s y) := by
  obtain ⟨M, h1, h2⟩ := E.pt_inv T y₀ D hU
  refine ⟨M, fun N hN hM => ?_⟩
  have i1 : ∀ y (h h' : Fam ka K k), IsInPrincipalCongruenceLevel N h → IsInPrincipalCongruenceLevel N h' → LatticeCosetCharacter om ψ y₀ D U (fun V => (h V).val * y V * (h' V).val) = LatticeCosetCharacter om ψ y₀ D U y := fun y h h' a b => by
    rw [E.Ph_eq_ite_latticeCosetTestFunction h0 hD, E.Ph_eq_ite_latticeCosetTestFunction h0 hD, h2 N hN hM y h h' a b]
    exact if_congr (forall₂_congr fun V _ => md_mul_Kg_iff (a V).1 (b V).1) rfl rfl
  refine ⟨i1, fun c s e => ?_⟩
  have i2 : ∀ y h h' : Fam ka K k, IsInPrincipalCongruenceLevel N h → IsInPrincipalCongruenceLevel N h' → c * LatticeCosetCharacter om ψ y₀ D U (vl s (h * y * h')) = c * LatticeCosetCharacter om ψ y₀ D U (vl s y) := fun y h h' a b => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [← i1 (vl 1 y) h h' a b]; congr 2; funext V; simp [vl]
    · rw [← i1 (vl (-1) y) _ _ ((E.jn hN).1 (inv_mem ((E.jn hN).2 b))) ((E.jn hN).1 (inv_mem ((E.jn hN).2 a)))]; congr 2; funext V; simp [vl, mul_assoc]
  refine ⟨i2, E.fin_bd (E.JN_le_pi_Kx hN) (E.relIndex_JN_pi_Kx_ne_zero hN) s e (((M : ℤ) • FunctionFieldLFunctionRoots.fD T) ⊔ D₀) (fun y h hh => ?_) fun y hy => ?_⟩
  · have a := (E.jn hN).1 hh
    have := i2 y 1 h (one_mem_level_congruence N) a
    rw [one_mul] at this
    simp only [E.cut_eq, this, ad_mul_iff (ad_of_forall_mem_Kx fun V => (a V).1), degree_mul_of_mem_Kx y fun V => (a V).1]
  · rw [E.cut_eq, E.Ph_eq_ite_latticeCosetTestFunction h0 hD] at hy
    split_ifs at hy with a b
    · refine ⟨a.1, a.2, fun V => ?_⟩
      by_cases c : V ∈ T
      · exact (h1 _ (right_ne_zero_of_mul hy) V c).mono (E.un V) (by simp [fD_apply, c])
      · exact (b V c).mono (E.un V) (by simp)
    · simp at hy
    · simp at hy
end HeckeEigenvalueFrame
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
