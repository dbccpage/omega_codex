import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.ConnectionEigenvectors.VanishingIdeal
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Injectivity.Main

namespace AbsoluteGrothendieck.SenOperatorRankOne.ConnectionEigenvectors

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.LeafBundles.ClassDecomposition

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def phiTrivialChar : S.Ainf →+* PowerSeries Cp :=
  twistedRestriction S 1 (fun _ _ => MonoidHom.one_apply _)

def phiTrivialCharConstCoeff : S.Ainf →+* Cp :=
  (PowerSeries.constantCoeff : PowerSeries Cp →+* Cp).comp (phiTrivialChar S)

variable {S}

theorem phiTrivialChar_eq_zero_of_mem_transverseIdeal {n : ℕ} {z : S.Ainf} (hz : z ∈ transverseVariableIdeal S n) : phiTrivialChar S z = 0 := by
  obtain ⟨m, -, rfl⟩ := hz
  simp only [map_sum, map_mul, phiTrivialChar, twistedRestriction_u, zero_mul, Finset.sum_const_zero]

theorem phiTrivialCharConstCoeff_eq_zero_of_mem_transverseIdeal {n : ℕ} {z : S.Ainf} (hz : z ∈ transverseVariableIdeal S n) : phiTrivialCharConstCoeff S z = 0 := by
  simp [phiTrivialCharConstCoeff, phiTrivialChar_eq_zero_of_mem_transverseIdeal hz]

theorem phiTrivialCharConstCoeff_C (c : Cp) : phiTrivialCharConstCoeff S (S.mono 0 (MvPowerSeries.C c)) = c := by
  simp [phiTrivialCharConstCoeff, phiTrivialChar, twistedRestriction_C]

theorem mono_C_mem (n : ℕ) (c : Cp) : S.mono 0 (MvPowerSeries.C c) ∈ S.A n ⊤ :=
  mono_mem_A_of_mem_lat_of_mem_OP (zero_mem _) (const_mem_OP c)

theorem mono_C_sub (a b : Cp) :
    S.mono 0 (MvPowerSeries.C (a - b)) = S.mono 0 (MvPowerSeries.C a) - S.mono 0 (MvPowerSeries.C b) := by
  rw [map_sub, sub_eq_add_neg, mono_add₂, mono_neg₂, ← sub_eq_add_neg]

theorem powerSeries_eq_zero_of_constantCoeff_iterate_deriv {c : Cp} (hc : c ≠ 0) (F : PowerSeries Cp)
    (h : ∀ k, PowerSeries.constantCoeff
      ((fun H => PowerSeries.C c * CompatibilityTheory.PowerSeries.derivative Cp H)^[k] F) = 0) : F = 0 := by
  refine PowerSeries.ext fun k => ?_
  rw [map_zero]
  induction k generalizing F with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h 0
  | succ k ih =>
    have h1 := ih (PowerSeries.C c * CompatibilityTheory.PowerSeries.derivative Cp F) (fun j => by
      rw [← Function.iterate_succ_apply]; exact h (j + 1))
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative] at h1
    have hk : ((k : Cp) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hc
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact h3
      · exact absurd h3 hk

variable {L : LeafData S} {Y : leafFunctionData S L}

theorem phiTrivialChar_iterate_dA (n k : ℕ) (z : S.Ainf) :
    phiTrivialChar S ((⇑(Y.dA n))^[k] z) =
      (fun H => PowerSeries.C ((p : Cp) ^ n) * CompatibilityTheory.PowerSeries.derivative Cp H)^[k] (phiTrivialChar S z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact twistedRestriction_dA Y _ _ n _

theorem iterate_dA_mem_A (n m k : ℕ) {z : S.Ainf} (hz : z ∈ S.A m ⊤) : (⇑(Y.dA n))^[k] z ∈ S.A m ⊤ := by
  induction k with
  | zero => exact hz
  | succ k ih => rw [Function.iterate_succ_apply']; exact dA_mem_A n m ih

theorem mem_transverseVariableIdeal_of_iterate_deriv_via_taylor (hW : W4Norm S) (hD : S.sDom) {n : ℕ} {g : S.Ainf} (hg : g ∈ S.A n ⊤)
    (h : ∀ k, phiTrivialCharConstCoeff S ((⇑(Y.dA n))^[k] g) = 0) : g ∈ transverseVariableIdeal S n := by
  have hp : ((p : Cp) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hΦ : phiTrivialChar S g = 0 := powerSeries_eq_zero_of_constantCoeff_iterate_deriv hp _ fun k => by
    rw [← phiTrivialChar_iterate_dA (Y := Y)]; exact h k
  obtain ⟨w, hw, he⟩ := exists_eq_sum_X_mul_of_twistedRestriction_eq_zero hW hD (ExpInd_thm Cp p) 1 (fun _ _ => MonoidHom.one_apply _) hg hΦ
  exact ⟨w, hw, he⟩

theorem dA_mono_C (n : ℕ) (c : Cp) : Y.dA n (S.mono 0 (MvPowerSeries.C c)) = 0 := by
  rw [Y.levelDeriv_monomial, be_map_zero₂, MvPowerSeries.pderiv_C, map_zero, zero_mul, zero_add, mul_zero,
    mono_zero₂]

theorem dA_mono_X_succ (n : ℕ) (l : Fin S.e) : Y.dA n (S.mono 0 (MvPowerSeries.X l.succ)) = 0 := by
  rw [Y.levelDeriv_monomial, be_map_zero₂, MvPowerSeries.pderiv_X_of_ne (Fin.succ_ne_zero l), map_zero, zero_mul,
    zero_add, mul_zero, mono_zero₂]

def entriesMemLevelIdeal (S : W4Base p Cp G) (n : ℕ) {k : ℕ} (v : Fin k → S.Ainf) : Prop := ∀ i, v i ∈ transverseVariableIdeal S n

theorem entriesMemLevelIdeal_zero (n : ℕ) {k : ℕ} : entriesMemLevelIdeal S n (0 : Fin k → S.Ainf) := fun _ => transverseVariableIdeal_zero_mem n

theorem entriesMemLevelIdeal_add {n k : ℕ} {v w : Fin k → S.Ainf} (hv : entriesMemLevelIdeal S n v) (hw : entriesMemLevelIdeal S n w) :
    entriesMemLevelIdeal S n (v + w) := fun i => transverseVariableIdeal_add_mem (hv i) (hw i)

theorem entriesMemLevelIdeal_sub {n k : ℕ} {v w : Fin k → S.Ainf} (hv : entriesMemLevelIdeal S n v) (hw : entriesMemLevelIdeal S n w) :
    entriesMemLevelIdeal S n (v - w) := fun i => transverseVariableIdeal_sub_mem (hv i) (hw i)

theorem entriesMemLevelIdeal_smul {n k : ℕ} {c : S.Ainf} (hc : c ∈ S.A n ⊤) {v : Fin k → S.Ainf}
    (hv : entriesMemLevelIdeal S n v) : entriesMemLevelIdeal S n (c • v) := fun i => transverseVariableIdeal_mul_mem_left hc (hv i)

theorem entriesMemLevelIdeal_smul' {n k : ℕ} {c : S.Ainf} (hc : c ∈ transverseVariableIdeal S n) {v : Fin k → S.Ainf}
    (hv : ∀ i, v i ∈ S.A n ⊤) : entriesMemLevelIdeal S n (c • v) := fun i => by
  show c * v i ∈ _
  rw [mul_comm]; exact transverseVariableIdeal_mul_mem_left (hv i) hc

theorem entriesMemLevelIdeal_sum {n k : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin k → S.Ainf)
    (hv : ∀ j ∈ s, entriesMemLevelIdeal S n (v j)) : entriesMemLevelIdeal S n (∑ j ∈ s, v j) := fun i => by
  rw [Finset.sum_apply]; exact transverseVariableIdeal_sum_mem _ _ fun j hj => hv j hj i

theorem mono_X_succ_mul_mem_transverseVariableIdeal {n : ℕ} (l : Fin S.e) {c : S.Ainf} (hc : c ∈ S.A n ⊤) :
    S.mono 0 (MvPowerSeries.X l.succ) * c ∈ transverseVariableIdeal S n := by
  refine ⟨fun l' => if l' = l then c else 0, fun l' => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact hc
    · exact zero_mem _
  · rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ l) h)]
    simp only [if_true]

theorem entriesMemLevelIdeal_of_mem_uIdealMulModule {n k : ℕ} {M : Set (Fin k → S.Ainf)} (hM : ∀ v ∈ M, ∀ i, v i ∈ S.A n ⊤)
    {v : Fin k → S.Ainf} (h : v ∈ uIdealMulModule S M) : entriesMemLevelIdeal S n v := by
  obtain ⟨m, hm, rfl⟩ := h
  intro i
  refine ⟨fun l => m l i, fun l => hM _ (hm l) i, ?_⟩
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

variable (N : leafBundle S L Y) {n : ℕ} (hn : L.n0 ≤ n)
include hn

theorem mem_uIdealMulModule_of_entriesMemLevelIdeal (E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    (hE : ∀ i j, E i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) (hEE : E * E = E)
    {v : Fin N.B.n → S.Ainf} (hv : v ∈ subbundleTowerSections N n E) (hZ : entriesMemLevelIdeal S n v) :
    v ∈ uIdealMulModule S (subbundleTowerSections N n E) := by
  choose m hm he using hZ
  set P := E.map (Y.jt n) with hP
  have hPP : P * P = P := by rw [hP, map_jt_mul_map_jt N n hn _ _ hE hE, hEE]
  have hPmem : ∀ w : Fin N.B.n → S.Ainf, (∀ i, w i ∈ S.A n ⊤) → ∀ i, (P.mulVec w) i ∈ S.A n ⊤ := by
    intro w hw i
    simp only [Matrix.mulVec, dotProduct, hP, Matrix.map_apply]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (Y.levelRestriction_mem₂ n hn _ (hE i j)) (hw j)
  refine ⟨fun l => P.mulVec (fun i => m i l), fun l => ⟨hPmem _ (fun i => hm i l), ?_⟩, ?_⟩
  · show P.mulVec (P.mulVec _) = _
    rw [Matrix.mulVec_mulVec, hPP]
  · have hvsum : v = ∑ l, S.mono 0 (MvPowerSeries.X l.succ) • (fun i => m i l) := by
      funext i
      rw [he i]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : P.mulVec v = v := hv.2
    conv_lhs => rw [← h2, hvsum]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mulVec_smul]

theorem sum_smul_mem_subbundleTowerSections (E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    {ι : Type*} (s : Finset ι) (h : ι → S.Ainf) (W : ι → Fin N.B.n → S.Ainf)
    (hh : ∀ j, h j ∈ S.A n ⊤) (hW : ∀ j, W j ∈ subbundleTowerSections N n E) :
    ∑ j ∈ s, h j • W j ∈ subbundleTowerSections N n E := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [Finset.sum_apply]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hh j) ((hW j).1 i)
  · rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, (hW j).2]

omit hn in
theorem zero_mem_uIdealMulModule (E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) :
    (0 : Fin N.B.n → S.Ainf) ∈ uIdealMulModule S (subbundleTowerSections N n E) :=
  ⟨fun _ => 0, fun _ => ⟨fun _ => zero_mem _, by simp⟩, by simp⟩

section Conn

variable (naA : (Fin N.B.n → S.Ainf) →+ (Fin N.B.n → S.Ainf))
    (hnaM : ∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)), naA v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)))
    (hleib : ∀ c ∈ S.A n ⊤, ∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)), naA (c • v) = Y.dA n c • v + c • naA v)

include hnaM hleib in
theorem naA_Z {v : Fin N.B.n → S.Ainf} (hv : v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)))
    (hZ : entriesMemLevelIdeal S n v) : entriesMemLevelIdeal S n (naA v) := by
  obtain ⟨m, hm, rfl⟩ := mem_uIdealMulModule_of_entriesMemLevelIdeal N hn (N.B.e (Y.rho n)) (N.B.e_mem _ (Y.rho_mem n))
    (N.B.e_idem _ (Y.rho_mem n)) hv hZ
  rw [map_sum]
  refine entriesMemLevelIdeal_sum _ _ fun l _ => ?_
  rw [hleib _ (transverseVariable_mem_levelAlgebra Y hn l) _ (hm l), dA_mono_X_succ, zero_smul, zero_add]
  intro i
  exact mono_X_succ_mul_mem_transverseVariableIdeal l ((hnaM _ (hm l)).1 i)

include hleib in
theorem connection_sub_smul_sum_eigenvectors {ι : Type*} (s : Finset ι) (x z : Cp) (h : ι → S.Ainf) (W : ι → Fin N.B.n → S.Ainf)
    (hh : ∀ j, h j ∈ S.A n ⊤) (hWe : ∀ j, W j ∈ subbundleTowerSections N n (N.B.e (Y.rho n)))
    (hWna : ∀ j, naA (W j) = S.mono 0 (MvPowerSeries.C x) • W j) :
    naA (∑ j ∈ s, h j • W j) - S.mono 0 (MvPowerSeries.C z) • ∑ j ∈ s, h j • W j =
      ∑ j ∈ s, (Y.dA n (h j) - S.mono 0 (MvPowerSeries.C (z - x)) * h j) • W j := by
  rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hleib _ (hh j) _ (hWe j), hWna j, mono_C_sub]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

include hnaM hleib in
theorem coeff_mem_transverseVariableIdeal_of_independent (hW : W4Norm S) (hD : S.sDom) {ι : Type*} (x : Cp) (W : ι → Fin N.B.n → S.Ainf)
    (hWe : ∀ j, W j ∈ subbundleTowerSections N n (N.B.e (Y.rho n)))
    (hWna : ∀ j, naA (W j) = S.mono 0 (MvPowerSeries.C x) • W j) (s : Finset ι)
    (hind : ∀ c : ι → Cp, (∑ j ∈ s, c j • (fun i => phiTrivialCharConstCoeff S (W j i))) = 0 → ∀ j ∈ s, c j = 0)
    (g : ι → S.Ainf) (hg : ∀ j, g j ∈ S.A n ⊤) (hZ : entriesMemLevelIdeal S n (∑ j ∈ s, g j • W j)) :
    ∀ j ∈ s, g j ∈ transverseVariableIdeal S n := by
  have hk : ∀ k, entriesMemLevelIdeal S n (∑ j ∈ s, ((⇑(Y.dA n))^[k] (g j)) • W j) := by
    intro k
    induction k with
    | zero => simpa using hZ
    | succ k ih =>
      have hmem : ∀ j, (⇑(Y.dA n))^[k] (g j) ∈ S.A n ⊤ := fun j => iterate_dA_mem_A n n k (hg j)
      have hc := connection_sub_smul_sum_eigenvectors N hn naA hleib s x x _ W hmem hWe hWna
      simp only [sub_self, map_zero, mono_zero₂, zero_mul, sub_zero] at hc
      have he : ∑ j ∈ s, ((⇑(Y.dA n))^[k + 1] (g j)) • W j =
          naA (∑ j ∈ s, ((⇑(Y.dA n))^[k] (g j)) • W j) -
            S.mono 0 (MvPowerSeries.C x) • ∑ j ∈ s, ((⇑(Y.dA n))^[k] (g j)) • W j := by
        rw [hc]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Function.iterate_succ_apply']
      rw [he]
      exact entriesMemLevelIdeal_sub (naA_Z N hn naA hnaM hleib (sum_smul_mem_subbundleTowerSections N hn _ s _ W hmem hWe) ih)
        (entriesMemLevelIdeal_smul (mono_C_mem n x) ih)
  intro j hj
  refine mem_transverseVariableIdeal_of_iterate_deriv_via_taylor (Y := Y) hW hD (hg j) fun k => ?_
  refine hind (fun j => phiTrivialCharConstCoeff S ((⇑(Y.dA n))^[k] (g j))) ?_ j hj
  funext i
  have h0 := phiTrivialCharConstCoeff_eq_zero_of_mem_transverseIdeal (hk k i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Pi.zero_apply] at h0 ⊢
  exact h0

include hnaM hleib in
theorem level_ind (hW : W4Norm S) (hD : S.sDom) {ι : Type*} (x y : Cp)
    (E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
    (W : ι → Fin N.B.n → S.Ainf) (hWx : ∀ j, W j ∈ subbundleTowerSections N n E)
    (hWe : ∀ j, W j ∈ subbundleTowerSections N n (N.B.e (Y.rho n)))
    (hWna : ∀ j, naA (W j) = S.mono 0 (MvPowerSeries.C x) • W j)
    (h2 : ∀ D ∈ subbundleTowerSections N n E,
      naA D - S.mono 0 (MvPowerSeries.C x) • D ∈ uIdealMulModule S (subbundleTowerSections N n E) →
      (∀ i, phiTrivialCharConstCoeff S (D i) = 0) → D ∈ uIdealMulModule S (subbundleTowerSections N n E))
    (s : Finset ι) (f : ι → S.Ainf) (hf : ∀ j, f j ∈ S.A n ⊤)
    (hZ : entriesMemLevelIdeal S n (naA (∑ j ∈ s, f j • W j) - S.mono 0 (MvPowerSeries.C y) • ∑ j ∈ s, f j • W j)) :
    entriesMemLevelIdeal S n (∑ j ∈ s, f j • W j) ∨
      ∃ F ∈ S.A n ⊤, F ∉ transverseVariableIdeal S n ∧
        Y.dA n F - S.mono 0 (MvPowerSeries.C (y - x)) * F ∈ transverseVariableIdeal S n := by
  classical
  induction s using Finset.strongInduction generalizing f with
  | H s ih =>
  by_cases hind : ∀ c : ι → Cp, (∑ j ∈ s, c j • (fun i => phiTrivialCharConstCoeff S (W j i))) = 0 → ∀ j ∈ s, c j = 0
  · rw [connection_sub_smul_sum_eigenvectors N hn naA hleib s x y f W hf hWe hWna] at hZ
    have hg := coeff_mem_transverseVariableIdeal_of_independent N hn naA hnaM hleib hW hD x W hWe hWna s hind _
      (fun j => sub_mem (dA_mem_A n n (hf j)) (mul_mem (mono_C_mem n _) (hf j))) hZ
    by_cases hall : ∀ j ∈ s, f j ∈ transverseVariableIdeal S n
    · left
      exact entriesMemLevelIdeal_sum _ _ fun j hj => entriesMemLevelIdeal_smul' (hall j hj) (hWe j).1
    · right
      push_neg at hall
      obtain ⟨j, hj, hfj⟩ := hall
      exact ⟨f j, hf j, hfj, hg j hj⟩
  · push_neg at hind
    obtain ⟨c, hc, j0, hj0, hc0⟩ := hind
    set d : ι → S.Ainf := fun j => S.mono 0 (MvPowerSeries.C (c j / c j0)) with hd
    have hdm : ∀ j, d j ∈ S.A n ⊤ := fun j => mono_C_mem n _
    have hd0 : d j0 = 1 := by simp [hd, div_self hc0, mono_zero_one_eq_one]
    set D := ∑ j ∈ s, d j • W j with hD'
    have hDx : D ∈ subbundleTowerSections N n E := sum_smul_mem_subbundleTowerSections N hn E s d W hdm hWx
    have hDe : D ∈ subbundleTowerSections N n (N.B.e (Y.rho n)) := sum_smul_mem_subbundleTowerSections N hn _ s d W hdm hWe
    have hDna : naA D = S.mono 0 (MvPowerSeries.C x) • D := by
      have := connection_sub_smul_sum_eigenvectors N hn naA hleib s x x d W hdm hWe hWna
      simp only [hd, dA_mono_C, sub_self, map_zero, mono_zero₂, zero_mul, zero_smul,
        Finset.sum_const_zero] at this
      exact sub_eq_zero.1 this
    have hDu : D ∈ uIdealMulModule S (subbundleTowerSections N n E) := by
      refine h2 D hDx (by rw [hDna, sub_self]; exact zero_mem_uIdealMulModule N E) fun i => ?_
      have hci := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
      simp only [hD', hd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, phiTrivialCharConstCoeff_C]
      simp only [div_eq_mul_inv]
      rw [show ∑ j ∈ s, c j * (c j0)⁻¹ * phiTrivialCharConstCoeff S (W j i) =
        (c j0)⁻¹ * ∑ j ∈ s, c j * phiTrivialCharConstCoeff S (W j i) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hci, mul_zero]
    have hDZ : entriesMemLevelIdeal S n D := entriesMemLevelIdeal_of_mem_uIdealMulModule (fun v hv => hv.1) hDu
    set f' : ι → S.Ainf := fun j => f j - f j0 * d j with hf'
    have hf'm : ∀ j, f' j ∈ S.A n ⊤ := fun j => sub_mem (hf j) (mul_mem (hf j0) (hdm j))
    have hV : ∑ j ∈ s, f j • W j = ∑ j ∈ s.erase j0, f' j • W j + f j0 • D := by
      rw [Finset.sum_erase _ (by simp [hf', hd0]), hD', Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← add_smul, hf', sub_add_cancel]
    have hZ' : entriesMemLevelIdeal S n (naA (∑ j ∈ s.erase j0, f' j • W j) -
        S.mono 0 (MvPowerSeries.C y) • ∑ j ∈ s.erase j0, f' j • W j) := by
      have hsplit : ∑ j ∈ s.erase j0, f' j • W j = ∑ j ∈ s, f j • W j - f j0 • D := by
        rw [hV, add_sub_cancel_right]
      rw [hsplit, map_sub, smul_sub, sub_sub_sub_comm, hleib _ (hf j0) _ hDe, hDna]
      refine entriesMemLevelIdeal_sub hZ (entriesMemLevelIdeal_sub (entriesMemLevelIdeal_add (entriesMemLevelIdeal_smul (dA_mem_A n n (hf j0)) hDZ)
        (entriesMemLevelIdeal_smul (hf j0) (entriesMemLevelIdeal_smul (mono_C_mem n x) hDZ)))
        (entriesMemLevelIdeal_smul (mono_C_mem n y) (entriesMemLevelIdeal_smul (hf j0) hDZ)))
    rcases ih (s.erase j0) (Finset.erase_ssubset hj0) f' hf'm hZ' with h | h
    · left
      rw [hV]
      exact entriesMemLevelIdeal_add h (entriesMemLevelIdeal_smul (hf j0) hDZ)
    · right
      exact h

end Conn

end

end AbsoluteGrothendieck.SenOperatorRankOne.ConnectionEigenvectors
