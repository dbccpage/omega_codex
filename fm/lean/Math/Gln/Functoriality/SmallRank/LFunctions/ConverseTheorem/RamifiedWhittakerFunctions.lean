import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Statement
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaComparison
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerCompleteness
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.ConductorOfProduct
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.StabilityStatements
section
open NumberField Filter MeasureTheory Complex Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.RamifiedWhittakerFunctions
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open WhittakerFunctionals (UpperUnipotentGroup)
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {r : ℕ}
theorem fs_of {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {f : G → X} {U : Subgroup G} (hU : IsOpen (U : Set G))
    (h : ∀ u ∈ U, ∀ g, f (g * u) = f g) : FSmooth f := by
  let S : Subgroup G :=
    { carrier := {h | rt h f = f}
      mul_mem' := fun {a b} ha hb => funext fun g => by
        have p := congrFun ha g
        have q := congrFun hb (g * a)
        simp only [rt] at p q ⊢
        rw [← mul_assoc, q, p]
      one_mem' := funext fun g => by simp [rt]
      inv_mem' := fun {a} ha => funext fun g => by
        have p := congrFun ha (g * a⁻¹)
        simp only [rt, inv_mul_cancel_right] at p ⊢
        exact p.symm }
  exact Subgroup.isOpen_mono (H₁ := U) (H₂ := S) (fun u hu => funext fun g => h u hu g) hU
variable (v) in
def ps (u : GLv (Fin n) v) : ℂ := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v (supA u.val) : ℂ)
variable (t) in
def InverseTypeCharacter (k : GLv (Fin (n + 1)) v) : ℂ := (t.χ (ul k))⁻¹
variable (t) in
def hw (r : ℕ) (y : GLv (Fin (n + 1)) v) : GLv (Fin (n + 1)) v → ℂ := dc (UpperUnipotentGroup (n + 1) v) (TypeCongruenceLevel t r) (ps v) (InverseTypeCharacter t) y
theorem ps_mul {u u' : GLv (Fin n) v} (h : UniT u) (h' : UniT u') : ps v (u * u') = ps v u * ps v u' := by
  simp only [ps]
  rw [superdiagonalSum_mul h h', AddChar.map_add_eq_mul, Circle.coe_mul]
theorem ps_norm (u : GLv (Fin n) v) : ‖ps v u‖ = 1 := Circle.norm_coe _
theorem chi_norm {a} (ha : a ∈ t.J) : ‖t.χ a‖ = 1 := SimpleTraceFormula.SimpleSupercuspidal.NormalisedCharacterType.chi_norm (t := t.ty) ha
theorem norm_Xc_eq_one (hs : IsSmallLevelForType t r) (hr : 0 < r) {k} (hk : k ∈ TypeCongruenceLevel t r) : ‖InverseTypeCharacter t k‖ = 1 := by
  rw [InverseTypeCharacter, norm_inv, chi_norm (hs.upperLeftBlock_mem_of_typeCongruenceLevel hr hk).1, inv_one]
def Cpt (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (r : ℕ) (y : GLv (Fin (n + 1)) v) : Prop :=
  ∀ u, UniT u → ∀ k ∈ TypeCongruenceLevel t r, y⁻¹ * u * y = k → ps v u = InverseTypeCharacter t k
theorem doubleCosetCharacterData_of_compatible (hs : IsSmallLevelForType t r) (hr : 0 < r) {y} (h : Cpt t r y) : DoubleCosetCharacterData (UpperUnipotentGroup (n + 1) v) (TypeCongruenceLevel t r) (ps v) (InverseTypeCharacter t) y where
  am := fun u hu u' hu' => ps_mul hu hu'
  bm := fun k hk k' hk' => by rw [InverseTypeCharacter, InverseTypeCharacter, InverseTypeCharacter, hs.mulχ hr hk hk', mul_inv]
  cp := fun u hu k hk e => h u hu k hk e
theorem hw_unipotent_mul (hs : IsSmallLevelForType t r) (hr : 0 < r) {y} (h : Cpt t r y) {u} (hu : UniT u) (g) :
    hw t r y (u * g) = ps v u * hw t r y g := (doubleCosetCharacterData_of_compatible hs hr h).left hu g
theorem hw_mul_of_mem_KS (hs : IsSmallLevelForType t r) (hr : 0 < r) {y} (h : Cpt t r y) {k} (hk : k ∈ TypeCongruenceLevel t r) (g) :
    hw t r y (g * k) = (t.χ (ul k))⁻¹ * hw t r y g := ((doubleCosetCharacterData_of_compatible hs hr h).right hk g).trans (mul_comm _ _)
theorem Xc_one_eq_one : InverseTypeCharacter t (1 : GLv (Fin (n + 1)) v) = 1 := by
  have : ul (1 : GLv (Fin (n + 1)) v) = 1 := by simpa using upperLeftBlock_embedding_eq_self (1 : GLv (Fin n) v)
  rw [InverseTypeCharacter, this, t.one.self_of_nhds, inv_one]
theorem hw_self_eq_one (hs : IsSmallLevelForType t r) (hr : 0 < r) {y} (h : Cpt t r y) : hw t r y y = 1 := by
  have := (doubleCosetCharacterData_of_compatible hs hr h).val (u := 1) (k := 1) (one_mem _) (one_mem _)
  simp only [one_mul, mul_one] at this
  rw [hw, this, Xc_one_eq_one]; simp [ps]
theorem exists_decomposition_of_hw_ne_zero {y g} (h : hw t r y g ≠ 0) : ∃ u, ∃ k ∈ TypeCongruenceLevel t r, UniT u ∧ g = u * y * k := by
  obtain ⟨u, hu, k, hk, e⟩ := exists_doubleCoset_decomposition_of_ne_zero h
  exact ⟨u, k, hk, hu, e⟩
theorem hw_bd (hs : IsSmallLevelForType t r) (hr : 0 < r) {y} (h : Cpt t r y) (g) : ‖hw t r y g‖ ≤ 1 := by
  by_cases e : hw t r y g = 0
  · simp [e]
  obtain ⟨u, k, hk, hu, rfl⟩ := exists_decomposition_of_hw_ne_zero e
  rw [hw, (doubleCosetCharacterData_of_compatible hs hr h).val hu hk, norm_mul, ps_norm, norm_Xc_eq_one hs hr hk, one_mul]
theorem fSmooth_hw (hs : IsSmallLevelForType t r) (hr : 0 < r) {y} (h : Cpt t r y) : FSmooth (hw t r y) :=
  fs_of (U := PrincipalCongruenceSubgroupGL v (Fin (n + 1)) r) (principalCongruenceSubgroupGL_open r) fun γ hγ g => by
    have hk := principalCongruence_le_KS (t := t) hγ
    have e := hs.upperLeftBlock_mul_mem_and_char_eq hr (a := 1) (one_mem _) hγ
    rw [map_one, one_mul] at e
    rw [hw_mul_of_mem_KS hs hr h hk, e.2.2, t.one.self_of_nhds, inv_one, one_mul]
end UnitaryConverseTheorem.Cp.RamifiedWhittakerFunctions
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.RamifiedWhittakerFunctions
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
section sup
variable {A : Type} [CommRing A] {m : ℕ}
theorem superdiagonalSum_eq_sum_castSucc_succ (U : Matrix (Fin (m + 1)) (Fin (m + 1)) A) : supA U = ∑ i : Fin m, U i.castSucc i.succ := by
  rw [superdiagonalSum_eq_sum, Fin.sum_univ_castSucc]
  rw [dif_neg (by simp), add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos (by simp)]; rfl
theorem superdiagonalSum_eq_upperLeft_add_last (U : Matrix (Fin (m + 2)) (Fin (m + 2)) A) :
    supA U = supA (sub U) + U (Fin.last m).castSucc (Fin.last (m + 1)) := by
  rw [superdiagonalSum_eq_sum_castSucc_succ, superdiagonalSum_eq_sum_castSucc_succ, Fin.sum_univ_castSucc, Fin.succ_last]
  congr 1
theorem superdiagonalSum_eq_first_add_submatrix (U : Matrix (Fin (m + 2)) (Fin (m + 2)) A) :
    supA U = U 0 1 + supA (U.submatrix Fin.succ Fin.succ) := by
  rw [superdiagonalSum_eq_sum_castSucc_succ, superdiagonalSum_eq_sum_castSucc_succ, Fin.sum_univ_succ]
  congr 1
end sup
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {r : ℕ}
theorem conj_blk (hs : IsSmallLevelForType t r) (hr : 0 < r) {U : GLv (Fin (n + 1)) v} {x : GLv (Fin n) v} {k} (hk : k ∈ TypeCongruenceLevel t r)
    (e : U * emb n.le_succ x = emb n.le_succ x * k) :
    ∃ u' : GLv (Fin n) v, u'.val = sub U.val ∧ x⁻¹ * u' * x = ul k := by
  obtain ⟨h1, h2⟩ := hs.upperLeftBlock_mem_of_typeCongruenceLevel hr hk
  have m : sub U.val * x.val = x.val * (ul k).val := Matrix.ext fun i j => by
    have p := congrArg (fun M : GLv (Fin (n + 1)) v => M.val i.castSucc j.castSucc) e
    simp only [Units.val_mul] at p
    rw [mul_emb_blk, emb_mul_blk] at p
    rw [h2, mul_apply, mul_apply]; exact p
  refine ⟨x * ul k * x⁻¹, ?_, by group⟩
  rw [Units.val_mul, Units.val_mul, ← m, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
theorem uni_sub {U : GLv (Fin n) v} {M : Matrix (Fin n) (Fin n) (Fv K v)} (h : U.val = M) (c : ∀ i j, j ≤ i → M i j = (1 : Matrix _ _ _) i j) : UniT U :=
  fun i j l => by rw [h]; exact c i j l
theorem nrm_dot {ι : Type} [Fintype ι] {a b : ι → Fv K v} (h : ∀ l, ‖a l‖ * ‖b l‖ ≤ 1) : ‖∑ l, a l * b l‖ ≤ 1 :=
  norm_sum_le_of_le_local _ _ zero_le_one fun l _ => by rw [norm_mul]; exact h l
theorem cpt_emb_of_norm_le (hs : IsSmallLevelForType t r) (hr : 0 < r) {m : ℕ} (hn : n = m + 1) {x : GLv (Fin n) v}
    (hx : ∀ u, UniT u → x⁻¹ * u * x ∈ t.J → ps v u = (t.χ (x⁻¹ * u * x))⁻¹)
    (hb : ∀ i j, ‖x.val i j‖ * (qv v)⁻¹ ^ r ≤ 1) : Cpt t r (emb n.le_succ x) := by
  subst hn
  intro u hu k hk e
  have e' : u * emb (m + 1).le_succ x = emb (m + 1).le_succ x * k := by rw [← e]; group
  obtain ⟨u', h1, h2⟩ := conj_blk hs hr hk e'
  have hU : UniT u' := uni_sub h1 fun i j l => by
    have := hu i.castSucc j.castSucc (by exact l)
    simpa [one_apply] using this
  have c := hx u' hU (h2 ▸ (hs.upperLeftBlock_mem_of_typeCongruenceLevel hr hk).1)
  rw [h2] at c
  have d : ‖u.val (Fin.last m).castSucc (Fin.last (m + 1))‖ ≤ 1 := by
    have p := congrArg (fun M : GLv (Fin (m + 2)) v => M.val (Fin.last m).castSucc (Fin.last (m + 1))) e'
    simp only [Units.val_mul] at p
    rw [mul_emb_last, emb_mul_blk] at p
    rw [p]
    obtain ⟨-, c1, -⟩ := (hs.mem hr).1 hk
    exact nrm_dot fun l => (mul_le_mul_of_nonneg_left (c1 l).1 (norm_nonneg _)).trans (hb _ _)
  rw [InverseTypeCharacter, ← c, ps, ps, superdiagonalSum_eq_upperLeft_add_last, h1, AddChar.map_add_eq_mul, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv _ _ d, mul_one]
theorem ps_eq_Xc_of_mul_emb_eq (hs : IsSmallLevelForType t r) (hr : 0 < r) {m : ℕ} (hn : n = m + 1) {z : GLv (Fin n) v}
    (hz : ∀ u, UniT u → z⁻¹ * u * z ∈ t.J → ps v u = (t.χ (z⁻¹ * u * z))⁻¹)
    (hb : ∀ i j, ‖(z⁻¹).val i j‖ * (qv v)⁻¹ ^ r ≤ 1) {u U : GLv (Fin (n + 1)) v} {k} (hk : k ∈ TypeCongruenceLevel t r)
    (hu : ∀ i j : Fin n, U.val i.castSucc j.castSucc = u.val i.succ j.succ) (hl : ∀ j : Fin n, U.val (Fin.last n) j.castSucc = u.val 0 j.succ)
    (h : UniT u) (e : U * emb n.le_succ z = emb n.le_succ z * k) : ps v u = InverseTypeCharacter t k := by
  subst hn
  obtain ⟨u', h1, h2⟩ := conj_blk hs hr hk e
  have hU : UniT u' := uni_sub h1 fun i j l => by
    have := h i.succ j.succ (by simpa using l)
    simpa [one_apply, hu] using this
  have c := hz u' hU (h2 ▸ (hs.upperLeftBlock_mem_of_typeCongruenceLevel hr hk).1)
  rw [h2] at c
  have b : (fun l => U.val (Fin.last (m + 1)) l.castSucc) ᵥ* z.val = fun j => k.val (Fin.last (m + 1)) j.castSucc := funext fun j => by
    have p := congrArg (fun M : GLv (Fin (m + 2)) v => M.val (Fin.last (m + 1)) j.castSucc) e
    simp only [Units.val_mul] at p
    rw [mul_emb_blk, emb_mul_last] at p
    exact p
  have b' := congrArg (· ᵥ* (z⁻¹).val) b
  simp only [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one] at b'
  have d : ‖u.val 0 1‖ ≤ 1 := by
    have p := congrFun b' 0
    rw [hl 0] at p
    rw [show (1 : Fin (m + 2)) = Fin.succ 0 from rfl, p]
    obtain ⟨-, c1, -⟩ := (hs.mem hr).1 hk
    simp only [vecMul, dotProduct]
    exact nrm_dot fun l => by
      rw [mul_comm]; exact (mul_le_mul_of_nonneg_left (c1 l).2 (norm_nonneg _)).trans (hb _ _)
  have f : u.val.submatrix Fin.succ Fin.succ = u'.val := by
    rw [h1]; exact Matrix.ext fun i j => (hu i j).symm
  rw [InverseTypeCharacter, ← c, ps, ps, superdiagonalSum_eq_first_add_submatrix, f, AddChar.map_add_eq_mul, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv _ _ d, one_mul]
end UnitaryConverseTheorem.Cp.RamifiedWhittakerFunctions
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.RamifiedWhittakerFunctions
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {r : ℕ}
structure Ph (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (z : GLv (Fin n) v) (f : GLv (Fin n) v → ℂ) : Prop where
  l : ∀ u, UniT u → ∀ h, f (u * h) = ps v u * f h
  r : ∀ a ∈ t.J, ∀ h, f (h * a) = (t.χ a)⁻¹ * f h
  s : ∀ h, f h ≠ 0 → ∃ u a, UniT u ∧ a ∈ t.J ∧ h = u * z * a
  o : f z = 1
  c : Continuous f
theorem Ph.eq {z f f'} (h : Ph t z f) (h' : Ph t z f') : f = f' := funext fun g => by
  have key : ∀ u a, UniT u → a ∈ t.J → f (u * z * a) = f' (u * z * a) := fun u a hu ha => by
    rw [h.r a ha, h'.r a ha, h.l u hu, h'.l u hu, h.o, h'.o]
  by_cases e : f g = 0
  · by_cases e' : f' g = 0
    · rw [e, e']
    · obtain ⟨u, a, hu, ha, rfl⟩ := h'.s g e'
      exact key u a hu ha
  · obtain ⟨u, a, hu, ha, rfl⟩ := h.s g e
    exact key u a hu ha
theorem Ph.shift {x f} (k : ℤ) (h : Ph t (x * t.g ^ k) f) : Ph t x fun y => f (y * t.g ^ k) where
  l u hu y := by rw [mul_assoc, h.l u hu]
  r a ha y := by
    have h1 := (t.ty.zpow_normalizes_subgroup_and_character k a).1.2 ha
    have h2 := (t.ty.zpow_normalizes_subgroup_and_character k a).2 ha
    have h1' : (t.g ^ k)⁻¹ * a * t.g ^ k ∈ t.J := h1
    have h2' : t.χ ((t.g ^ k)⁻¹ * a * t.g ^ k) = t.χ a := h2
    rw [show y * a * t.g ^ k = y * t.g ^ k * ((t.g ^ k)⁻¹ * a * t.g ^ k) by group, h.r _ h1', h2']
  s y e := by
    obtain ⟨u, a, hu, ha, p⟩ := h.s _ e
    have h1 : (t.g ^ (-k))⁻¹ * a * t.g ^ (-k) ∈ t.J := (t.ty.zpow_normalizes_subgroup_and_character (-k) a).1.2 ha
    exact ⟨u, _, hu, h1, by
      calc y = y * t.g ^ k * (t.g ^ k)⁻¹ := by group
        _ = _ := by rw [p]; group⟩
  o := h.o
  c := h.c.comp (continuous_mul_const _)
theorem supp_core (hs : IsSmallLevelForType t r) (hr : 0 < r) {B : GLv (Fin (n + 1)) v} {x h : GLv (Fin n) v} {k} (hk : k ∈ TypeCongruenceLevel t r)
    (e : emb n.le_succ h = B * emb n.le_succ x * k)
    (hz : ∀ i j : Fin n, B.val i.castSucc (Fin.last n) * k.val (Fin.last n) j.castSucc = 0)
    (hU : ∀ i j : Fin n, j ≤ i → B.val i.castSucc j.castSucc = (1 : Matrix (Fin n) (Fin n) (Fv K v)) i j) :
    ∃ u a, UniT u ∧ a ∈ t.J ∧ h = u * x * a := by
  obtain ⟨h1, h2⟩ := hs.upperLeftBlock_mem_of_typeCongruenceLevel hr hk
  have m : h.val = sub B.val * x.val * (ul k).val := Matrix.ext fun i j => by
    have p := congrArg (fun M : GLv (Fin (n + 1)) v => M.val i.castSucc j.castSucc) e
    simp only [Units.val_mul] at p
    rw [emb_cc, mul_blk, mul_emb_last, hz, add_zero] at p
    rw [h2, p, mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_emb_blk, mul_apply]; rfl
  refine ⟨h * (ul k)⁻¹ * x⁻¹, ul k, uni_sub (M := sub B.val) ?_ fun i j l => hU i j l, h1, by group⟩
  rw [Units.val_mul, Units.val_mul, m, Matrix.mul_assoc (sub B.val * x.val), ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.mul_one, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
theorem ps_emb (u : GLv (Fin n) v) : ps v (emb n.le_succ u) = ps v u := by rw [ps, ps, emb_sup]
theorem continuous_hw (hs : IsSmallLevelForType t r) (hr : 0 < r) {y} (h : Cpt t r y) : Continuous (hw t r y) :=
  (fSmooth_hw hs hr h).isLocallyConstant.continuous
theorem ph_hw_emb (hs : IsSmallLevelForType t r) (hr : 0 < r) {x : GLv (Fin n) v} (h : Cpt t r (emb n.le_succ x)) :
    Ph t x fun y => hw t r (emb n.le_succ x) (emb n.le_succ y) where
  l u hu y := by rw [map_mul, hw_unipotent_mul hs hr h (emb_uni _ hu), ps_emb]
  r a ha y := by rw [map_mul, hw_mul_of_mem_KS hs hr h (embedding_mem_typeCongruenceLevel ha), upperLeftBlock_embedding_eq_self]
  s y e := by
    obtain ⟨u, k, hk, hu, p⟩ := exists_decomposition_of_hw_ne_zero e
    refine supp_core hs hr hk p (fun i j => ?_) fun i j l => ?_
    · have q : u⁻¹ * emb n.le_succ y = emb n.le_succ x * k := by rw [p]; group
      have q' := congrArg (fun M : GLv (Fin (n + 1)) v => M.val (Fin.last n) j.castSucc) q
      simp only [Units.val_mul] at q'
      rw [emb_mul_last, mul_emb_blk, Finset.sum_eq_zero fun l _ => by
        rw [hu.inv (Fin.last n) l.castSucc (by exact Fin.le_last _), one_apply_ne (by simp [Fin.ext_iff]; omega), zero_mul]] at q'
      rw [← q', mul_zero]
    · have := hu i.castSucc j.castSucc (by exact l)
      simpa [one_apply] using this
  o := hw_self_eq_one hs hr h
  c := (continuous_hw hs hr h).comp (emb_cont _)
def RotationPermutationGL (v : Pl K) (n : ℕ) : GLv (Fin (n + 1)) v := permGL (Fv K v) (finRotate (n + 1))
theorem rot_c (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ := by simp
theorem rot_l : finRotate (n + 1) (Fin.last n) = 0 := finRotate_last
theorem rot_val (u : GLv (Fin (n + 1)) v) (i j) :
    ((RotationPermutationGL v n)⁻¹ * u * RotationPermutationGL v n).val i j = u.val (finRotate _ i) (finRotate _ j) := by
  rw [RotationPermutationGL, mul_permGL, permGL_inv_mul]
theorem rot_val' (M : GLv (Fin (n + 1)) v) (i j) :
    (RotationPermutationGL v n * M * (RotationPermutationGL v n)⁻¹).val (finRotate _ i) (finRotate _ j) = M.val i j := by
  rw [← rot_val]; group
theorem Jn_mul_emb_Jn_eq_Pr : Jn (n + 1) (Fv K v) * emb n.le_succ (Jn n (Fv K v)) = RotationPermutationGL v n := Units.ext (Matrix.ext fun i j => by
  have e : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Fv K v), ((Jn (n + 1) (Fv K v)).val * M) i j = M i.rev j := fun M => by
    rw [mul_apply, Finset.sum_eq_single i.rev (fun b _ c => by rw [Jn_val, if_neg c, zero_mul]) (by simp), Jn_val, if_pos rfl, one_mul]
  rw [Units.val_mul, e]
  show _ = (1 : Matrix _ _ (Fv K v)) i (finRotate _ j)
  induction j using Fin.lastCases with
  | last =>
    rw [rot_l]
    induction i using Fin.cases with
    | zero => rw [Fin.rev_zero, embedding_last_last, one_apply_eq]
    | succ i => rw [Fin.rev_succ, emb_cl, one_apply_ne (Fin.succ_ne_zero i)]
  | cast j =>
    rw [rot_c]
    induction i using Fin.cases with
    | zero => rw [Fin.rev_zero, emb_lc, one_apply_ne (Fin.succ_ne_zero j).symm]
    | succ i => rw [Fin.rev_succ, emb_cc, Jn_val, Fin.rev_rev]; simp [one_apply, Fin.ext_iff, eq_comm])
theorem cpt_Pr_mul_emb_of_norm_inv_le (hs : IsSmallLevelForType t r) (hr : 0 < r) {m : ℕ} (hn : n = m + 1) {z : GLv (Fin n) v}
    (hz : ∀ u, UniT u → z⁻¹ * u * z ∈ t.J → ps v u = (t.χ (z⁻¹ * u * z))⁻¹)
    (hb : ∀ i j, ‖(z⁻¹).val i j‖ * (qv v)⁻¹ ^ r ≤ 1) : Cpt t r (RotationPermutationGL v n * emb n.le_succ z) := by
  intro u hu k hk e
  refine ps_eq_Xc_of_mul_emb_eq hs hr hn hz hb (U := (RotationPermutationGL v n)⁻¹ * u * RotationPermutationGL v n) hk (fun i j => ?_) (fun j => ?_) hu ?_
  · rw [rot_val, rot_c, rot_c]
  · rw [rot_val, rot_l, rot_c]
  · rw [← e]; group
theorem ph_hw_Pr_mul_emb (hs : IsSmallLevelForType t r) (hr : 0 < r) {m : ℕ} (hn : n = m + 1) {z : GLv (Fin n) v} (h : Cpt t r (RotationPermutationGL v n * emb n.le_succ z)) :
    Ph t z fun y => hw t r (RotationPermutationGL v n * emb n.le_succ z) (RotationPermutationGL v n * emb n.le_succ y) where
  l u hu y := by
    subst hn
    set U := RotationPermutationGL v (m + 1) * emb (m + 1).le_succ u * (RotationPermutationGL v (m + 1))⁻¹ with hUd
    have e : ∀ i j, U.val (finRotate _ i) (finRotate _ j) = (emb (m + 1).le_succ u).val i j := rot_val' _
    have hU : UniT U := fun i j l => by
      induction i using Fin.cases with
      | zero =>
        obtain rfl : j = 0 := Fin.le_zero_iff.1 l
        have := e (Fin.last _) (Fin.last _)
        rw [rot_l, embedding_last_last] at this
        rw [this, one_apply_eq]
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          have := e i.castSucc (Fin.last _)
          rw [rot_l, rot_c, emb_cl] at this
          rw [this, one_apply_ne (Fin.succ_ne_zero i)]
        | succ j =>
          have := e i.castSucc j.castSucc
          rw [rot_c, rot_c, emb_cc] at this
          rw [this, hu i j (Fin.succ_le_succ_iff.1 l)]
          simp [one_apply]
    have hp : ps v U = ps v u := by
      have e0 := e (Fin.last _) (0 : Fin (m + 1)).castSucc
      rw [rot_l, rot_c, emb_lc] at e0
      have e1 : U.val.submatrix Fin.succ Fin.succ = u.val := Matrix.ext fun i j => by
        have := e i.castSucc j.castSucc
        rwa [rot_c, rot_c, emb_cc] at this
      rw [ps, ps, superdiagonalSum_eq_first_add_submatrix, e1, show (1 : Fin (m + 1 + 1)) = Fin.succ 0 from rfl, e0, zero_add]
    rw [map_mul, show RotationPermutationGL v (m + 1) * (emb (m + 1).le_succ u * emb (m + 1).le_succ y) = U * (RotationPermutationGL v (m + 1) * emb (m + 1).le_succ y) by
      rw [hUd]; group, hw_unipotent_mul hs hr h hU, hp]
  r a ha y := by
    rw [map_mul, ← mul_assoc, hw_mul_of_mem_KS hs hr h (embedding_mem_typeCongruenceLevel ha), upperLeftBlock_embedding_eq_self]
  s y e := by
    obtain ⟨u, k, hk, hu, p⟩ := exists_decomposition_of_hw_ne_zero e
    refine supp_core hs hr hk (B := (RotationPermutationGL v n)⁻¹ * u * RotationPermutationGL v n) ?_ (fun i j => ?_) fun i j l => ?_
    · calc emb n.le_succ y = (RotationPermutationGL v n)⁻¹ * (RotationPermutationGL v n * emb n.le_succ y) := by group
        _ = _ := by rw [p]; group
    · rw [rot_val, rot_c, rot_l, hu _ _ (Fin.zero_le _), one_apply_ne (Fin.succ_ne_zero i), zero_mul]
    · rw [rot_val, rot_c, rot_c, hu _ _ (Fin.succ_le_succ_iff.2 l)]
      simp [one_apply]
  o := hw_self_eq_one hs hr h
  c := (continuous_hw hs hr h).comp (continuous_const.mul (emb_cont _))
theorem tilde_emb_eq_rotationPermutationGL (w : GLv (Fin (n + 1)) v → ℂ) (h : GLv (Fin n) v) :
    tilde w (emb n.le_succ h) = w (RotationPermutationGL v n * emb n.le_succ (Jn n _ * invTranspose h)) := by
  rw [LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.tilde_eq_antidiagonal_mul_inverseTranspose, inverseTranspose_embed, ← Jn_mul_emb_Jn_eq_Pr, mul_assoc, ← map_mul, ← mul_assoc (Jn n _), Jn_mul_self_eq_one, one_mul]
end UnitaryConverseTheorem.Cp.RamifiedWhittakerFunctions
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.RamifiedWhittakerFunctions
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer.E2 (nd normDetPow_mul normDetPow_of_mem_integralGL)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {t : SimpleTraceFormula.SimpleSupercuspidalType v n}
theorem cs_int {H : GLv (Fin n) v → ℂ} (h : LocalHarmonicAnalysis.Ja.HasCompactSupportModN H) : Integrable H (mN n v) := by
  refine ⟨h.1.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lm (fun g => ‖H g‖ₑ) h.1.measurable.enorm, tsum_eq_sum (s := h.2.toFinset) fun μ e => ?_]
  · exact ENNReal.sum_lt_top.2 fun μ _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (LocalHarmonicAnalysis.Ja.int_K h.1 μ).2
  · have : ∀ k : IntegralGLSubgroup v (Fin n), H (tμ n v μ * k.1) = 0 := fun k => by_contra fun c =>
      e (h.2.mem_toFinset.2 ⟨k.1, k.2, c⟩)
    simp only [this, enorm_zero, lintegral_zero, mul_zero]
structure IsIntegrableModUnipotent (H : GLv (Fin n) v → ℂ) : Prop where
  c : Continuous H
  l : ∀ u, UniT u → ∀ g, H (u * g) = H g
  i : Integrable H (mN n v)
theorem IsIntegrableModUnipotent.sh {H : GLv (Fin n) v → ℂ} (h : IsIntegrableModUnipotent H) (g) : IsIntegrableModUnipotent fun y => H (y * g) where
  c := h.c.comp (continuous_mul_const g)
  l u hu y := by rw [mul_assoc, h.l u hu]
  i := ⟨(h.c.comp (continuous_mul_const g)).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_enorm, lintegral_mN_mul_right (f := fun y => ‖H y‖ₑ) h.c.measurable.enorm (fun u hu y => by rw [h.l u hu]) g]
    exact h.i.2⟩
theorem IsIntegrableModUnipotent.rt {H : GLv (Fin n) v → ℂ} (h : IsIntegrableModUnipotent H) (g) : intN (fun y => H (y * g)) = intN H := by
  rw [quotientIntegral_eq_integral₂ (h.sh g).i (h.sh g).c, quotientIntegral_eq_integral₂ h.i h.c, int_inv h.c h.l]
theorem IsIntegrableModUnipotent.star {H : GLv (Fin n) v → ℂ} (h : IsIntegrableModUnipotent H) : intN (fun y => H (Jn n _ * invTranspose y)) = intN H := by
  have h' := h.sh (Jn n _)
  have e : (fun y => H (Jn n _ * invTranspose y)) = fun y => H (starGL y * Jn n _) := funext fun y => by rw [LocalHarmonicAnalysis.Ja.antidiagonal_mul_inverseTranspose]
  have m := continuous_starGL (n := n) (v := v)
  have hc : Continuous fun y => H (starGL y * Jn n _) := h'.c.comp m
  have hi : Integrable (fun y => H (starGL y * Jn n _)) (mN n v) := by
    have : Integrable (fun y => H (y * Jn n _)) ((mN n v).map starGL) := by rw [LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.map_starGL_mN]; exact h'.i
    exact (integrable_map_measure h'.c.aestronglyMeasurable m.measurable.aemeasurable).1 this
  rw [e, quotientIntegral_eq_integral₂ hi hc, ← h.rt (Jn n _), quotientIntegral_eq_integral₂ h'.i h'.c,
    ← integral_map (f := fun y => H (y * Jn n _)) m.measurable.aemeasurable h'.c.aestronglyMeasurable, LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.map_starGL_mN]
variable {ρ : Rp (GLv (Fin n) v)} {Λ : ρ.Y →ₗ[ℂ] ℂ}
structure IsSmoothWhittakerFunctional (ρ : Rp (GLv (Fin n) v)) (Λ : ρ.Y →ₗ[ℂ] ℂ) : Prop where
  s : Smooth ρ.π
  w : ∀ u, UniT u → ∀ y, Λ (ρ.π u y) = (((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)⁻¹ (supA u.val) : Circle) : ℂ) * Λ y
def WhittakerZetaIntegrand (f : GLv (Fin n) v → ℂ) (Λ : ρ.Y →ₗ[ℂ] ℂ) (c : ℂ) (y : ρ.Y) (h : GLv (Fin n) v) : ℂ := f h * Λ (ρ.π h y) * nd c h
theorem exists_exponent_eq_of_ph {z f} (hf : Ph t z f) : ∃ μ₀, ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin n), f (tμ n v μ * k) ≠ 0 → μ = μ₀ := by
  obtain ⟨u₀, μ₀, k₀, hk₀, hu₀, e⟩ := iwasawa_GL z
  refine ⟨μ₀, fun μ k hk h => ?_⟩
  obtain ⟨u, a, hu, ha, p⟩ := hf.s _ h
  refine iwasawa_unique UniT.one (hu.mul hu₀) hk (mul_mem hk₀ (t.le ha)) ?_
  rw [one_mul, p, e]; group
theorem IsSmoothWhittakerFunctional.cont (W : IsSmoothWhittakerFunctional ρ Λ) (y : ρ.Y) : Continuous fun h => Λ (ρ.π h y) :=
  ((SymplecticTransfer.LB.orb_lc W.s y).comp Λ).continuous
theorem GI_Fy_of_ph {z f} (hf : Ph t z f) (W : IsSmoothWhittakerFunctional ρ Λ) (c y) : IsIntegrableModUnipotent (WhittakerZetaIntegrand f Λ c y) := by
  have hc : Continuous (WhittakerZetaIntegrand f Λ c y) := (hf.c.mul (W.cont y)).mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.continuous_normDetPow c)
  refine ⟨hc, fun u hu g => ?_, cs_int ⟨hc, ?_⟩⟩
  · have e1 : nd c u = 1 := by simp [nd, hu.det]
    have e2 : ps v u * (((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)⁻¹ (supA u.val) : Circle) : ℂ) = 1 := by
      rw [ps, AddChar.inv_apply', ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    simp only [WhittakerZetaIntegrand]
    rw [hf.l u hu, map_mul, Module.End.mul_apply, W.w u hu, normDetPow_mul, e1]
    linear_combination (f g * Λ (ρ.π g y) * nd c g) * e2
  · obtain ⟨μ₀, h⟩ := exists_exponent_eq_of_ph hf
    refine (Set.finite_singleton μ₀).subset fun μ ⟨k, hk, e⟩ => h μ k hk fun z0 => e ?_
    simp [WhittakerZetaIntegrand, z0]
def LL {z f} (hf : Ph t z f) (W : IsSmoothWhittakerFunctional ρ Λ) (c : ℂ) : ρ.Y →ₗ[ℂ] ℂ where
  toFun y := ∫ h, WhittakerZetaIntegrand f Λ c y h ∂mN n v
  map_add' y y' := by
    rw [← integral_add (GI_Fy_of_ph hf W c y).i (GI_Fy_of_ph hf W c y').i]
    congr 1; funext h; simp only [WhittakerZetaIntegrand, map_add]; ring
  map_smul' a y := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1; funext h; simp only [WhittakerZetaIntegrand, map_smul, smul_eq_mul]; ring
theorem functional_eq_integral_whittakerZetaIntegrand {z f} (hf : Ph t z f) (W : IsSmoothWhittakerFunctional ρ Λ) (c y) : LL hf W c y = intN (WhittakerZetaIntegrand f Λ c y) :=
  (quotientIntegral_eq_integral₂ (GI_Fy_of_ph hf W c y).i (GI_Fy_of_ph hf W c y).c).symm
theorem LL_equivariant_of_mem_J {z f} (hf : Ph t z f) (W : IsSmoothWhittakerFunctional ρ Λ) (c) {a} (ha : a ∈ t.J) (y) : LL hf W c (ρ.π a y) = t.χ a * LL hf W c y := by
  have e : ∀ h, WhittakerZetaIntegrand f Λ c y (h * a) = (t.χ a)⁻¹ * WhittakerZetaIntegrand f Λ c (ρ.π a y) h := fun h => by
    simp only [WhittakerZetaIntegrand]
    rw [hf.r a ha, map_mul, Module.End.mul_apply, normDetPow_mul, normDetPow_of_mem_integralGL c (t.le ha)]; ring
  have c0 : t.χ a ≠ 0 := fun e0 => by simpa [e0] using chi_norm ha
  have : LL hf W c y = (t.χ a)⁻¹ * LL hf W c (ρ.π a y) := by
    rw [functional_eq_integral_whittakerZetaIntegrand, ← (GI_Fy_of_ph hf W c y).rt a, quotientIntegral_eq_integral₂ ((GI_Fy_of_ph hf W c y).sh a).i ((GI_Fy_of_ph hf W c y).sh a).c]
    simp only [e]
    rw [integral_const_mul]; rfl
  rw [this, mul_inv_cancel_left₀ c0]
open scoped SimpleTraceFormula.SpectralComparison in
theorem op_fun (hc : ∀ k, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (t.f k)) (hs : Smooth ρ.π) (l : ρ.Y →ₗ[ℂ] ℂ) (hl : ∀ a ∈ t.J, ∀ y, l (ρ.π a y) = t.χ a * l y) (k : ℤ) (y) :
    l (SimpleTraceFormula.opR (SimpleTraceFormula.SpectralComparison.mv n v) ρ (t.f k) y) = (SimpleTraceFormula.SpectralComparison.mv n v).real t.J * l (ρ.π (t.g ^ k) y) := by
  rw [(((SimpleTraceFormula.operatorDatum _ (SimpleTraceFormula.SpectralComparison.mv n v) SimpleTraceFormula.lGrp_GLv).2 ρ hs).1 _ (hc k)) l y, ← integral_mul_left_eq_self _ (t.g ^ k),
    ← Complex.real_smul, ← integral_indicator_const _ t.op.measurableSet]
  congr 1; ext a
  by_cases h : a ∈ t.J
  · have h1 : (t.g ^ (-k))⁻¹ * a * t.g ^ (-k) ∈ t.J := (t.ty.zpow_normalizes_subgroup_and_character (-k) a).1.2 h
    have h2 : t.χ ((t.g ^ (-k))⁻¹ * a * t.g ^ (-k)) = t.χ a := (t.ty.zpow_normalizes_subgroup_and_character (-k) a).2 h
    rw [Set.indicator_of_mem h, show t.g ^ k * a = ((t.g ^ (-k))⁻¹ * a * t.g ^ (-k)) * t.g ^ k by group, map_mul,
      Module.End.mul_apply, hl _ h1, h2]
    have cm : (starRingEnd ℂ) (t.χ a) * t.χ a = 1 := SimpleTraceFormula.SimpleSupercuspidal.NormalisedCharacterType.conj_mul (t := t.ty) h
    simp only [SimpleTraceFormula.SimpleSupercuspidalType.f]
    rw [show (t.g ^ k)⁻¹ * ((t.g ^ (-k))⁻¹ * a * t.g ^ (-k) * t.g ^ k) = a by group, if_pos h, ← mul_assoc, cm, one_mul]
  · rw [Set.indicator_of_notMem h]
    simp [SimpleTraceFormula.SimpleSupercuspidalType.f, h]
end UnitaryConverseTheorem.Cp.RamifiedWhittakerFunctions
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.RamifiedWhittakerFunctions
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer.E2 (nd normDetPow_mul normDetPow_of_mem_integralGL)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open scoped SimpleTraceFormula.SpectralComparison
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {t : SimpleTraceFormula.SimpleSupercuspidalType v n}
variable {ρ : Rp (GLv (Fin n) v)} {Λ : ρ.Y →ₗ[ℂ] ℂ}
theorem psi_t (w : GLv (Fin (n + 1)) v → ℂ) (W' : GLv (Fin n) v → ℂ) (s : ℂ) :
    PsiJ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) 0 w W' s = intN fun h => w (emb n.le_succ h) * W' h * nd (s - 1 / 2) h := by
  have e : ((((n + 1 : ℕ) : ℂ) + n) / 2 - n) = 1 / 2 := by push_cast; ring
  rw [LocalHarmonicAnalysis.WhittakerTypeLFactors.rankinSelbergIntegral_zero_eq_zetaIntegral _ n.le_succ, e]; rfl
theorem dual_zeta_eq_integral_whittakerZetaIntegrand {z f} (hf : Ph t z f) {w : GLv (Fin (n + 1)) v → ℂ} (hw : ∀ h, f h = w (RotationPermutationGL v n * emb n.le_succ h)) (W : IsSmoothWhittakerFunctional ρ Λ) (s y) :
    PsiJ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) 0 (tilde w) (tilde fun h => Λ (ρ.π h y)) (1 - s) = intN (WhittakerZetaIntegrand f Λ (s - 1 / 2) y) := by
  rw [psi_t, ← (GI_Fy_of_ph hf W (s - 1 / 2) y).star]
  congr 1; funext h
  rw [tilde_emb_eq_rotationPermutationGL, LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.tilde_eq_antidiagonal_mul_inverseTranspose, ← hw, WhittakerZetaIntegrand, LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.nd_Jn_mul_invT, show 1 - s - 1 / 2 = -(s - 1 / 2) by ring]
theorem vol_ne : ((SimpleTraceFormula.SpectralComparison.mv n v).real t.J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
  (ENNReal.toReal_ne_zero.2 ⟨(t.op.measure_pos _ ⟨1, one_mem _⟩).ne', t.cpt.measure_lt_top.ne⟩)
theorem intN_Fy_eq_zero {z f} (hf : Ph t z f) (W : IsSmoothWhittakerFunctional ρ Λ) (hc : ∀ k, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (t.f k)) (h0 : SimpleTraceFormula.opR (SimpleTraceFormula.SpectralComparison.mv n v) ρ (t.f 0) = 0) (c y) :
    intN (WhittakerZetaIntegrand f Λ c y) = 0 := by
  have := op_fun hc W.s (LL hf W c) (fun a ha y => LL_equivariant_of_mem_J hf W c ha y) 0 y
  rw [h0, LinearMap.zero_apply, map_zero, zpow_zero, map_one, Module.End.one_apply] at this
  rw [← functional_eq_integral_whittakerZetaIntegrand hf W]
  exact (mul_eq_zero.1 this.symm).resolve_left vol_ne
theorem nd_g_zpow (c : ℂ) (k : ℤ) : nd c (t.g ^ k) = ((qv v : ℂ) ^ (-c)) ^ k := by
  have e : nd c t.g = (qv v : ℂ) ^ (-c) := by
    rw [SymplecticTransfer.E2.nd, t.det, Complex.ofReal_inv, Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg (residueCard_pos₃ v).le]; exact Real.pi_pos.ne), Complex.cpow_neg]
  rw [← e]
  exact map_zpow' (⟨⟨nd c, by simp [SymplecticTransfer.E2.nd]⟩, normDetPow_mul c⟩ : GLv (Fin n) v →* ℂ) (fun x => by
    show nd c x⁻¹ = (nd c x)⁻¹
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← normDetPow_mul, inv_mul_cancel]; simp [SymplecticTransfer.E2.nd]) t.g k
theorem whittakerZetaIntegrand_functional_equation {x f₁ f₂} (h₁ : Ph t x f₁) (k : ℤ) (h₂ : Ph t (x * t.g ^ k) f₂) (W : IsSmoothWhittakerFunctional ρ Λ) (hc : ∀ k, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (t.f k)) {l : ℂ}
    (hop : ∀ k, SimpleTraceFormula.opR (SimpleTraceFormula.SpectralComparison.mv n v) ρ (t.f k) = l ^ k • SimpleTraceFormula.opR (SimpleTraceFormula.SpectralComparison.mv n v) ρ (t.f 0)) (s y) :
    intN (WhittakerZetaIntegrand f₂ Λ (s - 1 / 2) y) = (l * (qv v : ℂ) ^ (1 / 2 - s)) ^ k * intN (WhittakerZetaIntegrand f₁ Λ (s - 1 / 2) y) := by
  set c := s - 1 / 2 with hcd
  have e : ∀ h, WhittakerZetaIntegrand f₂ Λ c y (h * t.g ^ k) = nd c (t.g ^ k) * WhittakerZetaIntegrand f₁ Λ c (ρ.π (t.g ^ k) y) h := fun h => by
    have : f₂ (h * t.g ^ k) = f₁ h := congrFun ((h₂.shift k).eq h₁) h
    simp only [WhittakerZetaIntegrand]
    rw [this, map_mul, Module.End.mul_apply, normDetPow_mul]; ring
  have a : intN (WhittakerZetaIntegrand f₂ Λ c y) = nd c (t.g ^ k) * LL h₁ W c (ρ.π (t.g ^ k) y) := by
    have g := GI_Fy_of_ph h₂ W c y
    rw [← g.rt (t.g ^ k), quotientIntegral_eq_integral₂ (g.sh _).i (g.sh _).c]
    simp only [e]
    rw [integral_const_mul]; rfl
  have b : LL h₁ W c (ρ.π (t.g ^ k) y) = l ^ k * LL h₁ W c y := by
    have p := op_fun hc W.s (LL h₁ W c) (fun a ha y => LL_equivariant_of_mem_J h₁ W c ha y)
    have q := p k y
    rw [hop k, LinearMap.smul_apply, map_smul, p 0 y, zpow_zero, map_one, Module.End.one_apply, smul_eq_mul] at q
    refine mul_left_cancel₀ (vol_ne (t := t)) ?_
    rw [← q]; ring
  rw [a, b, nd_g_zpow, functional_eq_integral_whittakerZetaIntegrand h₁ W, mul_zpow, show -c = 1 / 2 - s by rw [hcd]; ring]; ring
end UnitaryConverseTheorem.Cp.RamifiedWhittakerFunctions
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg RamifiedWhittakerFunctions
open SymplecticTransfer.E2 (nd normDetPow_mul normDetPow_of_mem_integralGL)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open scoped SimpleTraceFormula.SpectralComparison
namespace RamifiedWhittakerFunctions
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {t : SimpleTraceFormula.SimpleSupercuspidalType v n}
theorem eventually_isSmallLevel : ∀ᶠ r in atTop, IsSmallLevelForType t r := by
  obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL (v := v) (ι := Fin n) (U := {a | a ∈ t.J ∧ t.χ a = 1})
    (inter_mem (t.op.mem_nhds t.J.one_mem) t.one)
  filter_upwards [eventually_ge_atTop (m + 1)] with r hr a ha
  exact hm a (principalCongruenceSubgroupGL_anti (by omega) ((mem_principalCongruenceSubgroupGL_pos (by omega)).2 ha))
theorem bd_ev (M : Matrix (Fin n) (Fin n) (Fv K v)) : ∀ᶠ r : ℕ in atTop, ∀ i j, ‖M i j‖ * (qv v)⁻¹ ^ r ≤ 1 := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  have h : Tendsto (fun r : ℕ => ‖M i j‖ * (qv v)⁻¹ ^ r) atTop (nhds (‖M i j‖ * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (residueCard_pos₃ v).le) (inv_residueCard_lt_one₂ v)).const_mul _
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds one_pos)).mono fun _ e => e.le
theorem cen_ev {ω : (Fv K v)ˣ →* ℂˣ} (h : Continuous ω) : ∀ᶠ r in atTop, ∀ e : (Fv K v)ˣ, ‖e.val - 1‖ ≤ (qv v)⁻¹ ^ r → ω e = 1 := by
  obtain ⟨m, hm⟩ := RankinSelbergTheory.LevelSatakeConductor.exists_trivialOnHigherUnits h
  filter_upwards [eventually_ge_atTop (m + 1)] with r hr e he
  refine (hm.mono (show m ≤ r by omega)) e (_root_.RankinSelbergTheory.LocalMatrixFourier.ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one (he.trans_lt
    (pow_lt_one₀ (inv_nonneg.2 (residueCard_pos₃ v).le) (inv_residueCard_lt_one₂ v) (by omega)))).2 he
theorem ex_x {ρ : Rp (GLv (Fin n) v)} (hc : SimpleTraceFormula.SimpleSupercuspidalType.In t ρ 1) (hg : ρ.Good) (sc : AutomorphicRepresentationsGL.SC ρ) : ∃ x : GLv (Fin n) v,
    ∀ u, UniT u → x⁻¹ * u * x ∈ t.J → ps v u = (t.χ (x⁻¹ * u * x))⁻¹ := by
  obtain ⟨y, y0, hyJ, -⟩ := hc
  have cont : Continuous ⇑(LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)⁻¹ := by
    rw [show ⇑(LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)⁻¹ = fun x => LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v (-x) from funext (AddChar.inv_apply _)]
    exact (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v).comp continuous_neg
  obtain ⟨W, ⟨Λ, hΛ, y', rfl⟩, hne⟩ := LocalHarmonicAnalysis.Ja.sc_gen cont (inv_ne_one.2 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v)) sc
  have ex : ∃ x, Λ (ρ.π x y) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have hz : Λ = 0 := LinearMap.ext fun w =>
      (Submodule.span_le (p := LinearMap.ker Λ)).2 (by rintro _ ⟨x, rfl⟩; exact hall x)
        ((SimpleTraceFormula.SimpleSupercuspidal.NormalisedCharacterType.span_top hg.2 y0).ge (Submodule.mem_top (x := w)))
    exact hne (funext fun g => by simp [hz])
  obtain ⟨x, hx⟩ := ex
  refine ⟨x, fun u hu ha => ?_⟩
  have e : ρ.π u (ρ.π x y) = ρ.π x (ρ.π (x⁻¹ * u * x) y) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]
  have w1 := hΛ u hu (ρ.π x y)
  rw [e, hyJ _ ha, map_smul, map_smul, smul_eq_mul] at w1
  have w2 := mul_right_cancel₀ hx w1
  rw [w2]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [ps, AddChar.inv_apply', ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
end RamifiedWhittakerFunctions
theorem locS : ExistsRamifiedLocalData := by
  intro hS K _ _ n hn1 hn v t ω f hω
  obtain ⟨-, ht⟩ := hS K v n (SimpleTraceFormula.SpectralComparison.mv n v) (by omega)
  obtain ⟨h1, h2, h3⟩ := ht t
  have hc : ∀ k, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (t.f k) := fun k => (h2 k).1
  obtain ⟨ρ₀, g₀, in₀, -⟩ := h1 1 one_ne_zero
  obtain ⟨-, sc₀, -⟩ := (h3 ρ₀ g₀).2 1 in₀
  obtain ⟨x, hx⟩ := ex_x in₀ g₀ sc₀
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨z, hzd⟩ : ∃ z, z = x * t.g ^ f := ⟨_, rfl⟩
  have hz : ∀ u, UniT u → z⁻¹ * u * z ∈ t.J → ps v u = (t.χ (z⁻¹ * u * z))⁻¹ := fun u hu ha => by
    have e : z⁻¹ * u * z = (t.g ^ f)⁻¹ * (x⁻¹ * u * x) * t.g ^ f := by rw [hzd]; group
    rw [e] at ha ⊢
    have p := t.ty.zpow_normalizes_subgroup_and_character f (x⁻¹ * u * x)
    have ha' : x⁻¹ * u * x ∈ t.J := p.1.1 ha
    have p2 : t.χ ((t.g ^ f)⁻¹ * (x⁻¹ * u * x) * t.g ^ f) = t.χ (x⁻¹ * u * x) := p.2 ha'
    rw [hx u hu ha', p2]
  obtain ⟨r, hs, hr, hcn, hbx, hbz⟩ := ((eventually_isSmallLevel (t := t)).and ((eventually_gt_atTop 0).and ((cen_ev hω).and
    ((bd_ev x.val).and (bd_ev (z⁻¹).val))))).exists
  have c1 := cpt_emb_of_norm_le hs hr hm hx hbx
  have c2 := cpt_Pr_mul_emb_of_norm_inv_le hs hr hm hz hbz
  let Y : Bool → GLv (Fin (n + 1)) v := fun b => Bool.rec (RotationPermutationGL v n * emb n.le_succ z) (emb n.le_succ x) b
  have cY : ∀ b, Cpt t r (Y b) := by rintro (_ | _); exacts [c2, c1]
  have p1 := ph_hw_emb hs hr c1
  have p2 := ph_hw_Pr_mul_emb hs hr hm c2
  have p2' : Ph t (x * t.g ^ f) fun y => hw t r (RotationPermutationGL v n * emb n.le_succ z) (RotationPermutationGL v n * emb n.le_succ y) := hzd ▸ p2
  refine ⟨{ r := r, r_pos := hr, K' := TypeCongruenceLevel t r, hK := Set.ext fun g => hs.mem hr
            op := Subgroup.isOpen_mono principalCongruence_le_KS (principalCongruenceSubgroupGL_open r), small := hs, cen := hcn
            w := fun b => hw t r (Y b), wh := fun b u hu g => hw_unipotent_mul hs hr (cY b) hu g
            rk := fun b k hk g => hw_mul_of_mem_KS hs hr (cY b) hk g, sm := fun b => fSmooth_hw hs hr (cY b)
            sup := fun b => ⟨Y b, fun g => ⟨hw_bd hs hr (cY b) g, exists_decomposition_of_hw_ne_zero⟩⟩
            sup1 := ⟨x, ?_, fun g e => exists_decomposition_of_hw_ne_zero e⟩, fe := ?_, van := ?_ }⟩
  · show hw t r (emb n.le_succ x) (emb n.le_succ x) ≠ 0
    rw [hw_self_eq_one hs hr c1]; exact one_ne_zero
  · intro ρ l hg hin W' hW' s
    obtain ⟨Λ, hΛ, y, rfl⟩ := hW'
    have W : IsSmoothWhittakerFunctional ρ Λ := ⟨hg.1, hΛ⟩
    obtain ⟨-, -, -, -, hop, -⟩ := (h3 ρ hg).2 l hin
    rw [dual_zeta_eq_integral_whittakerZetaIntegrand p2 (w := hw t r (Y false)) (fun h => rfl) W s y, psi_t]
    exact whittakerZetaIntegrand_functional_equation p1 f p2' W hc hop s y
  · intro ρ hg hno W' hW' s
    obtain ⟨Λ, hΛ, y, rfl⟩ := hW'
    have W : IsSmoothWhittakerFunctional ρ Λ := ⟨hg.1, hΛ⟩
    have h0 := ((h3 ρ hg).1.resolve_left hno) 0
    refine ⟨?_, ?_⟩
    · rw [psi_t]; exact intN_Fy_eq_zero p1 W hc h0 _ y
    · have := dual_zeta_eq_integral_whittakerZetaIntegrand p2 (w := hw t r (Y false)) (fun h => rfl) W (1 - s) y
      rw [sub_sub_cancel] at this
      rw [this]; exact intN_Fy_eq_zero p2 W hc h0 _ y
end UnitaryConverseTheorem.Cp
end
end
