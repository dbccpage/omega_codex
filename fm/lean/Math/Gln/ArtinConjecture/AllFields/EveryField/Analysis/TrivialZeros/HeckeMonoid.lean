import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TrivialZeros.Dominance
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TrivialZeros.Coset
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Monomials
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.TrivialZeros
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [HasQuad K]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B} {x y g k : GL (Fin N) K} (z : Kˣ)

theorem val_stepDiagonal (j) : (dg N j z).val = .diagonal fun i => if i.1 < j then 1 else z.val := congrArg Matrix.diagonal (funext fun _ => apply_ite Units.val ..)
theorem stepDiagonal_zero_commute (x) : Commute (dg N 0 z) x := Units.ext (Algebra.commutes z.1 x.1)
theorem stepDiagonal_zero_eq_scalar : dg N 0 z = Matrix.GeneralLinearGroup.scalar (Fin N) z := Units.ext rfl
theorem det_stepDiagonal_zero : (dg N 0 z).det = z ^ N := by rw [stepDiagonal_zero_eq_scalar, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
theorem det_cor (r : Fin N) : (cor r z).det = z := Units.ext <| (congrArg Matrix.det (val_cor z)).trans <| by
  rw [Matrix.det_diagonal, Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
theorem dg_last_eq_cor : dg N (N - 1) z = cor (Fin.rev 0) z := Units.ext <| (val_stepDiagonal z _).trans <| Eq.trans (congrArg _ <| funext fun i => by
  rw [← ite_not]; exact if_congr (by simp [Fin.ext_iff]; omega) rfl rfl) (val_cor z).symm
theorem dg_zero_eq_cor_mul_dg_one : dg N 0 z = cor 0 z * dg N 1 z := Units.ext <| by
  rw [Units.val_mul, val_stepDiagonal, val_stepDiagonal, val_cor, Matrix.diagonal_mul_diagonal]
  refine congrArg _ (funext fun i => ?_)
  by_cases h : i = 0 <;> simp [h]
theorem ori_false_eq_inv_of_diagonal {d} (h : x.val = .diagonal d) : idOrInverseTranspose false x = x⁻¹ := inv_eq_iff_eq_inv.1 <| Units.ext <| show x.val.transpose = _ by rw [h, Matrix.diagonal_transpose]

theorem top_J (P : Par N) : IsOpen (P.J K : Set (GL (Fin N) K)) ∧ IsCompact (P.J K : Set (GL (Fin N) K)) := by
  have c : Continuous (idOrInverseTranspose (N := N) (R := K) P.o) := by
    cases P.o
    exacts [Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩, continuous_id]
  have := isCompact_iwahori₅.image c
  rw [Set.image_eq_preimage_of_inverse (Circ.orient_orient₂ P.o) (Circ.orient_orient₂ P.o)] at this
  exact ⟨isOpen_iwahori₇.preimage c, this⟩

theorem plus_J (P : Par N) {r : Fin N} (hr : r.1 = cond P.o (N - 1) 0) {ϖ : Kˣ} {q} (h : IsUnif ϖ q) : IsPlus (P.J K) (plus N K P.o) (cor r ϖ) := by
  have := Vec.CoefficientExtension₂.ultra K
  rw [Par.J]; generalize P.o = o at hr
  have e : plus N K o = {x | Tr o {r}ᶜ x.val} := Set.ext fun x => by
    have A : (∀ i j, j < i → ‖cond o (x i j) (x j i)‖ < 1) ↔ ∀ i j, OrientedLt o i j → ‖x i j‖ < 1 := by cases o; exacts [forall_comm, .rfl]
    exact ⟨fun h => ⟨h.1, A.1 h.2.1, fun i n => h.2.2 i fun e => n (Fin.ext (e.trans hr.symm))⟩,
      fun h => ⟨h.1, A.2 h.2, fun i n => h.3 i fun e => n ((congrArg Fin.val e).trans hr)⟩⟩
  have up (a) : Tr true .univ a ↔ ∃ x ∈ iwahoriSubgroup₈ K N, x.val = a :=
    ⟨fun h => CofactorAnalyticity.exists_mem_iwahori_val_eq h.le h.lt (h.eq · trivial), fun ⟨x, m, e⟩ => e ▸ ⟨(mem_iwahori_iff₆.1 m).1.1, (mem_iwahori_iff₆.1 m).2, fun i _ => norm_diag m i⟩⟩
  rw [e]
  refine isPlus (fun a => ?_) (fun j n => by cases o <;> simp only [OrientedLt, cond, Bool.false_eq_true, if_true, if_false] at hr ⊢ <;> omega) h.lt
  cases o
  · constructor
    · intro h
      obtain ⟨x, m, e⟩ := (up a.transpose).1 ⟨fun i j => h.le j i, fun i j => h.lt j i, h.eq⟩
      exact ⟨idOrInverseTranspose false x⁻¹, (inv_mem m : x⁻¹ ∈ iwahoriSubgroup₈ K N), congrArg Matrix.transpose e⟩
    · rintro ⟨x, m, rfl⟩
      have h := (up x.val.transpose).2 ⟨(idOrInverseTranspose false x)⁻¹, inv_mem (Subgroup.mem_comap.1 m), rfl⟩
      exact ⟨fun i j => h.le j i, fun i j => h.lt j i, h.eq⟩
  · exact up a

variable (P ρ x) in
def sg : B := integersToAlgebraHom K B (cycPow P.k x.det.val) * ρ (idOrInverseTranspose P.o x)

theorem monoidOperator_mul_rev (hρ : P.IsSub ρ) (a : idOrInverseTranspose P.o x ∈ mon K N) (b : idOrInverseTranspose P.o y ∈ mon K N) : sg P ρ (x * y) = sg P ρ y * sg P ρ x := by
  rw [sg, map_mul, map_mul, hρ.mul _ a _ b, mul_comm x.det, Units.val_mul, cycPow_mul, map_mul]
  exact Commute.mul_mul_mul_comm (by exact Algebra.commutes (R := (NormalClosureIntegers K)[X]) (A := B) _ _) _ _

theorem hk_eq_sg_of_mem_doubleCoset (a : g ∈ P.J K) (b : k ∈ P.J K) : P.hk ρ y (g * idOrInverseTranspose P.o y * k) = sg P ρ (g * idOrInverseTranspose P.o y * k) :=
  if_pos ⟨idOrInverseTranspose P.o g, a, idOrInverseTranspose P.o k, b, by rw [map_mul, map_mul, Circ.orient_orient₂]⟩

theorem heckeFunction_eq_zero_of_not_mem_doubleCoset (x) (n : ¬ ∃ g ∈ P.J K, ∃ k ∈ P.J K, x = g * idOrInverseTranspose P.o y * k) : P.hk ρ y x = 0 := if_neg fun ⟨g, a, k, b, e⟩ =>
  n ⟨idOrInverseTranspose P.o g, Subgroup.mem_comap.2 (by rwa [Circ.orient_orient₂]), idOrInverseTranspose P.o k, Subgroup.mem_comap.2 (by rwa [Circ.orient_orient₂]), by rw [← map_mul, ← map_mul, ← e, Circ.orient_orient₂]⟩

theorem one_in (a : g ∈ P.J K) : P.hk ρ 1 g = sg P ρ g := by simpa only [map_one, mul_one] using hk_eq_sg_of_mem_doubleCoset (ρ := ρ) (y := 1) a (one_mem _)
theorem one_out (x) (n : x ∉ P.J K) : P.hk ρ 1 x = 0 := heckeFunction_eq_zero_of_not_mem_doubleCoset x fun ⟨g, a, k, b, e⟩ => n (by rw [e, map_one, mul_one]; exact mul_mem a b)
theorem one_one (hρ : P.IsSub ρ) : P.hk ρ 1 1 = 1 := by rw [one_in (one_mem _), sg, map_one, map_one, hρ.one, Units.val_one, cycPow_one, map_one, one_mul]

theorem heckeFunction_doubleCoset (hρ : P.IsSub ρ) (m : y ∈ mon K N) (g) (a : g ∈ P.J K) (k) (b : k ∈ P.J K) :
    P.hk ρ y (g * idOrInverseTranspose P.o y * k) = P.hk ρ 1 k * sg P ρ (idOrInverseTranspose P.o y) * P.hk ρ 1 g := by
  rw [← Circ.orient_orient₂ P.o y] at m
  have a' : idOrInverseTranspose P.o g ∈ mon K N := iwahori_le_monoid a
  rw [hk_eq_sg_of_mem_doubleCoset a b, one_in a, one_in b, monoidOperator_mul_rev (y := k) hρ (by rw [map_mul]; exact mul_mem a' m) (iwahori_le_monoid b), monoidOperator_mul_rev hρ a' m, mul_assoc]

theorem norm_det (a : g ∈ P.J K) : ‖g.det.val‖ = 1 := (CofactorAnalyticity.ori_mem_iw_iff.1 a).1.2

theorem algHom_shift (m : Emb p K → ℤ) (n : ℤ) : (algHom (m · + n) z).val = algHom m z * algHom (fun _ => n) z := congrArg Units.val (BoundaryVector.algHom_add m (fun _ => n) z)
theorem inc_cyc (a : g ∈ P.J K) (n) : Vec.inc (cycPow n g.det.val) = algHom (fun _ => n) g.det := by rw [ClassicalWeights.inc_cycPow (norm_det a), ClassicalWeights.algHom_const_eq_norm_zpow]

theorem tt_dilate {𝔈 : Curve p} (F : Model 𝔈 K) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [CompleteSpace V] [IsUltrametricDist V] {f : GL (Fin N) K → V} {s h c}
    (u : Under (doms N K s h) c f) (hz : z.val = p) (n : ℕ) (α) : dilate n (tt F s f) α = tt F s (fun x => f (dg N 0 z ^ n * x * 1)) α := by
  let _ : Module (Z2 p) V := .compHom V Vec.inc
  have e : ((p : K) ^ (n : ℤ) • 1 : Matrix (Fin N) (Fin N) K) = (dg N 0 z ^ n).val := by
    rw [stepDiagonal_zero_eq_scalar, ← map_pow, zpow_natCast, ← hz, Matrix.smul_one_eq_diagonal]; rfl
  rw [← (tt_translate F u _ _ α).tsum_eq, ← 𝔈.op_zpow, ← F.mulMat_zpow, e]
  exact tsum_congr fun β => congrArg (· • tt F s f β) (𝔈.coe_mat (F.isUnit_mulMat (dg N 0 z ^ n) 1) β α)
end ArtinAllFields.EF.An.TrivialZeros
