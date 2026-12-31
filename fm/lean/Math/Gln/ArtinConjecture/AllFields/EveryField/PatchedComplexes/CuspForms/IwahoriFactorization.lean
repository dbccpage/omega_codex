import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Defs
import Gln.ArtinConjecture.AllFields.Lifts.TameLevel.Control.Hecke
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localToAdelicGL)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open Top.InductionDescent₂ (hs hs_left hs_comm)
open GaloisLifts.Classicality₂.ClassicalControl (upU mem_upperUnipotent_iff₂ val_diag it it_diag_eq_inv)
open GaloisLifts.TameLevel.TameControl (Pos Reps)
open ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups (lowerUnitriangular)
open MulAction MonoidAlgebra
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {N : ℕ} {v : Pl K}

def Dom.mul (s t : Dom N v) : Dom N v := ⟨s.1 * t.1, fun _ _ h => by
  simpa only [Pi.mul_apply, Units.val_mul, norm_mul] using mul_le_mul (s.2 h) (t.2 h) (norm_nonneg _) (norm_nonneg _)⟩

namespace IwahoriCellEigenvector
section
variable {E M : Type} [Field E] [NumberField E] [AddCommGroup M] {v : Pl E} {r : ℕ} {x : GL (Fin N) (Fv E v)} {s t : Fin N → (Fv E v)ˣ} {F : GL (Fin N) (Fv E v) → M}

theorem le_max : PrincipalCongruenceSubgroup₆ v N r ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := (UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL r).trans_le (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ r)
theorem zero : PrincipalCongruenceSubgroup₆ v N 0 = SymplecticTransfer.IntegralGLSubgroup v (Fin N) := (UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL 0).trans SymplecticTransfer.principalCongruenceSubgroupGL_zero
theorem anti : Antitone (PrincipalCongruenceSubgroup₆ v N) := fun _ _ h => by simpa only [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] using SymplecticTransfer.principalCongruenceSubgroupGL_anti h
theorem isOpen : IsOpen (PrincipalCongruenceSubgroup₆ v N r : Set (GL (Fin N) (Fv E v))) := by rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.principalCongruenceSubgroupGL_open r
theorem isCompact : IsCompact (PrincipalCongruenceSubgroup₆ v N r : Set (GL (Fin N) (Fv E v))) := by rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.principalCongruenceSubgroupGL_compact r
theorem finite (x : _ ⧸ PrincipalCongruenceSubgroup₆ v N r) : (orbit (PrincipalCongruenceSubgroup₆ v N r) x).Finite := GaloisLifts.TameLevel.TameControl.finite_of_open isOpen le_max x
theorem sum_eq (x : _ ⧸ PrincipalCongruenceSubgroup₆ v N r) (f : _ → M) : ∑ᶠ y ∈ orbit (PrincipalCongruenceSubgroup₆ v N r) x, f y = ∑ y ∈ (finite x).toFinset, f y := finsum_mem_eq_finite_toFinset_sum ..

theorem small {U : Set (GL (Fin N) (Fv E v))} (h : U ∈ nhds 1) : ∀ᶠ r in Filter.atTop, ∀ k ∈ PrincipalCongruenceSubgroup₆ v N r, k ∈ U :=
  let ⟨m, e⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL h; Filter.eventually_atTop.2 ⟨m, fun _ le k hk => e k ((UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL m).le (anti le hk))⟩

theorem small_diag {Q : (Fv E v)ˣ → Prop} (h : ∀ᶠ u in nhds 1, Q u) (i : Fin N) : ∀ᶠ r in Filter.atTop, ∀ t, Loc.diag t ∈ PrincipalCongruenceSubgroup₆ v N r → Q (t i) := by
  have c : Filter.Tendsto (fun x : GL (Fin N) (Fv E v) => x.1 i i) (nhds 1) (nhds 1) := (Units.continuous_val.matrix_elem i i).tendsto' _ _ (by simp)
  refine (small (c (Units.isOpenMap_val.image_mem_nhds h))).mono fun r k t m => ?_
  obtain ⟨u, q, e⟩ := k _ m
  obtain rfl : u = t i := Units.ext (by simpa [val_diag] using e)
  exact q

theorem dbl_apply [Module ℂ M] (π : Representation ℂ (GL (Fin N) (Fv E v)) M) (g y) : π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (.id _) (PrincipalCongruenceSubgroup₆ v N r) g) y = hs (PrincipalCongruenceSubgroup₆ v N r) g (π · y) := by
  simp only [ArithmeticGroupCohomology.dbl, hs, sum_eq, map_sum, LinearMap.sum_apply, Representation.asAlgebraHom_single_one, MonoidHom.id_apply]

theorem hs_max (m : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (hF : ∀ x, ∀ k ∈ PrincipalCongruenceSubgroup₆ v N r, F (x * k) = F x) : hs (PrincipalCongruenceSubgroup₆ v N r) x F = F x := by
  have : orbit (PrincipalCongruenceSubgroup₆ v N r) (x : _ ⧸ PrincipalCongruenceSubgroup₆ v N r) = {(x : _ ⧸ PrincipalCongruenceSubgroup₆ v N r)} := Set.eq_singleton_iff_unique_mem.2 ⟨mem_orbit_self _, by
    rintro _ ⟨j, rfl⟩
    have : x⁻¹ * (j * x) ∈ PrincipalCongruenceSubgroup₆ v N r := by simpa only [inv_inv, mul_assoc] using (UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL r).ge (SymplecticTransfer.principalCongruenceSubgroupGL_conj (inv_mem m) ((UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL r).le j.2))
    exact (QuotientGroup.eq.2 this).symm⟩
  rw [hs, this, finsum_mem_singleton, Top.InductionDescent₂.out_inv hF]

variable (hr : 0 < r)
include hr

theorem mem : x ∈ PrincipalCongruenceSubgroup₆ v N r ↔ ∀ i j, ‖(x.1 - 1) i j‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ r := by rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hr

theorem diag_mem : Loc.diag t ∈ PrincipalCongruenceSubgroup₆ v N r ↔ ∀ i, ‖(t i).1 - 1‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ r := by
  rw [mem hr, val_diag]
  refine forall_congr' fun i => ⟨fun h => by simpa using h i, fun h j => ?_⟩
  obtain rfl | ne := eq_or_ne i j
  exacts [by simpa using h, by simpa [ne] using pow_nonneg (SymplecticTransfer.residueCard_pos₃ v).le r]

theorem conj_mem (m : x ∈ PrincipalCongruenceSubgroup₆ v N r) (h : ∀ i j, x.1 i j ≠ 0 → ‖(t i).1‖ ≤ ‖(t j).1‖) : Loc.diag t * x * (Loc.diag t)⁻¹ ∈ PrincipalCongruenceSubgroup₆ v N r := by
  simp only [mem hr, ← map_inv, Units.val_mul, val_diag, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at m ⊢
  refine fun i j => le_trans ?_ (m i j)
  rw [mul_right_comm]
  obtain rfl | ne := eq_or_ne i j
  · simp
  by_cases z : x.1 i j = 0
  · simp [z]
  rw [Matrix.one_apply_ne ne, sub_zero, sub_zero, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by simpa [mul_inv_le_iff₀] using h i j z)

theorem iwahori_factorization (m : x ∈ PrincipalCongruenceSubgroup₆ v N r) : ∃ L ∈ PrincipalCongruenceSubgroup₆ v N r ⊓ lowerUnitriangular _ N, ∃ d, Loc.diag d ∈ PrincipalCongruenceSubgroup₆ v N r ∧ ∃ U ∈ PrincipalCongruenceSubgroup₆ v N r ⊓ upU, x = L * Loc.diag d * U := by
  obtain ⟨u, lo, j, up⟩ := LocalHarmonicAnalysis.Jac.iwahori hr (fun i : Fin N => (i : ℤ)) ((UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL r).le m)
  rw [← UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at j
  have l : u ∈ lowerUnitriangular _ N := ⟨fun a b h => (SymplecticTransfer.mem_unipotentRadicalGL.1 lo a b (by simpa using h.le)).trans (Matrix.one_apply_ne h.ne),
    fun a => (SymplecticTransfer.mem_unipotentRadicalGL.1 lo a a le_rfl).trans (Matrix.one_apply_eq a)⟩
  obtain ⟨b, rfl⟩ := mul_left_surjective u⁻¹ x
  rw [mul_inv_cancel_left] at up
  have mb : b ∈ PrincipalCongruenceSubgroup₆ v N r := (mul_mem_cancel_left (inv_mem j)).1 m
  have tri : b.1.BlockTriangular id := fun a c h => up a c (by simpa using h)
  have ne (i) : b.1 i i ≠ 0 := fun z => b.det_ne_zero ((Matrix.det_of_upperTriangular tri).trans (Finset.prod_eq_zero (Finset.mem_univ i) z))
  have md : Loc.diag (fun i => Units.mk0 _ (ne i)) ∈ PrincipalCongruenceSubgroup₆ v N r := (diag_mem hr).2 fun i => by simpa using (mem hr).1 mb i i
  refine ⟨u⁻¹, inv_mem ⟨j, l⟩, _, md, _, Subgroup.mem_inf.2 ⟨mul_mem (inv_mem md) mb, ?_⟩, by group⟩
  rw [mem_upperUnipotent_iff₂, ← map_inv, Units.val_mul, val_diag]
  exact ⟨fun a c h => by simp [tri h], fun i => by simp [ne]⟩

theorem exists_upper_diag_lower_decomposition (m : x ∈ PrincipalCongruenceSubgroup₆ v N r) : ∃ U ∈ PrincipalCongruenceSubgroup₆ v N r ⊓ upU, ∃ d, Loc.diag d ∈ PrincipalCongruenceSubgroup₆ v N r ∧ ∃ L ∈ PrincipalCongruenceSubgroup₆ v N r ⊓ lowerUnitriangular _ N, x = U * Loc.diag d * L := by
  obtain ⟨L, l, d, hd, U, u, e⟩ := iwahori_factorization hr (inv_mem m)
  exact ⟨_, inv_mem u, d⁻¹, by simpa using hd, _, inv_mem l, by rw [inv_eq_iff_eq_inv.1 e, map_inv]; group⟩

variable (ht : Antitone fun i => ‖(t i).1‖)
include ht

theorem conj_up (m : x ∈ PrincipalCongruenceSubgroup₆ v N r) (u : x.1.BlockTriangular id) : (Loc.diag t)⁻¹ * x * Loc.diag t ∈ PrincipalCongruenceSubgroup₆ v N r := by
  simpa using conj_mem hr (t := t⁻¹) m fun i j ne => by simpa [inv_le_inv₀] using ht (a := i) (b := j) (not_lt.1 fun l => ne (u l))

theorem pos : Pos (PrincipalCongruenceSubgroup₆ v N r) (lowerUnitriangular _ N) (Loc.diag t) := by
  refine ⟨⟨(GaloisLifts.TameLevel.TameControl.pos_low (b := 0) ht).norm, fun n m l => conj_mem hr m fun i j ne => ht (not_lt.1 (mt (l.1 i j) ne))⟩, fun j m => ?_, finite _⟩
  obtain ⟨L, l, d, hd, U, u, rfl⟩ := iwahori_factorization hr m
  exact ⟨L, l, by simpa [mul_assoc] using conj_up hr ht (mul_mem hd u.1) ((Matrix.blockTriangular_diagonal _).mul (mem_upperUnipotent_iff₂.1 u.2).1)⟩

theorem hs_mul (as : Antitone fun i => ‖(s i).1‖) (hF : ∀ x, ∀ k ∈ PrincipalCongruenceSubgroup₆ v N r, F (x * k) = F x) :
    hs (PrincipalCongruenceSubgroup₆ v N r) (Loc.diag t) (fun x => hs (PrincipalCongruenceSubgroup₆ v N r) (Loc.diag s) fun y => F (x * y)) = hs (PrincipalCongruenceSubgroup₆ v N r) (Loc.diag (t * s)) F := by
  have h := pos hr ht
  have k := pos hr as
  have l := pos hr (t := t * s) fun _ _ h => by simpa only [Pi.mul_apply, Units.val_mul, norm_mul] using mul_le_mul (ht h) (as h) (norm_nonneg _) (norm_nonneg _)
  rw [map_mul] at l ⊢
  have i₁ (z x k) (m : k ∈ PrincipalCongruenceSubgroup₆ v N r) : F (z * (x * k)) = F (z * x) := by rw [← mul_assoc, hF _ k m]
  obtain ⟨I, _, a, R, e⟩ := h.exists_reps
  obtain ⟨I', _, a', R', e'⟩ := k.exists_reps
  obtain ⟨I'', _, a'', R'', e''⟩ := l.exists_reps
  rw [e _ fun x k m => by simpa only [mul_assoc] using hs_left (F := fun y => F (x * y)) (i₁ x) (Loc.diag s) m, e'' F hF, ← (R.mul R' inf_le_right h.1 k.1 h.1.inf).sum_eq R'' hF]
  simp only [fun z => e' (fun y => F (z * y)) (i₁ z)]
  simp only [Fintype.sum_prod_type, mul_assoc, inv_mul_cancel_left]
end

variable {r : Pl K → ℕ}

theorem cos (x k) (h : k ∈ PrincipalCongruenceSubgroup₆ v N (r v)) : (AutomorphicCohomology.principalLevel₂ N r).ideal.mkQ (single (localToAdelicGL v (x * k)) 1) = (AutomorphicCohomology.principalLevel₂ N r).ideal.mkQ (single (localToAdelicGL v x) 1) := by
  rw [(localToAdelicGL v).map_mul]; exact GaloisLifts.Classicality₂.ClassicalControl.cos _ (GaloisLifts.Classicality₂.ClassicalControl.loc_mem (J := fun w => PrincipalCongruenceSubgroup₆ w N (r w)) h)

theorem dbl_mem (g) : ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (PrincipalCongruenceSubgroup₆ v N (r v)) g ∈ (AutomorphicCohomology.principalLevel₂ N r).hecke := by
  rw [ArithmeticGroupCohomology.dbl, sum_eq]; exact GaloisLifts.TameLevel.TameControl.sum_mem_hecke (J := fun w => PrincipalCongruenceSubgroup₆ w N (r w)) rfl fun _ _ => sum_eq ..

theorem dbl_mul (hr : 0 < r v) (s t : Dom N v) : ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (PrincipalCongruenceSubgroup₆ v N (r v)) (Loc.diag s.1) * ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (PrincipalCongruenceSubgroup₆ v N (r v)) (Loc.diag t.1) -
    ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (PrincipalCongruenceSubgroup₆ v N (r v)) (Loc.diag (s.1 * t.1)) ∈ (AutomorphicCohomology.principalLevel₂ N r).ideal := by
  simp only [ArithmeticGroupCohomology.dbl, sum_eq, Finset.sum_mul_sum, single_mul_single, mul_one]
  rw [← Submodule.Quotient.eq]
  simpa only [← Submodule.mkQ_apply, map_sum, hs, sum_eq, (localToAdelicGL v).map_mul] using hs_mul (F := fun x => (AutomorphicCohomology.principalLevel₂ N r).ideal.mkQ (single (localToAdelicGL v x) 1)) hr s.2 t.2 cos

theorem dbl_sph (hr : r v = 0) (g h) : ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (PrincipalCongruenceSubgroup₆ v N (r v)) g * ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (PrincipalCongruenceSubgroup₆ v N (r v)) h -
    ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (PrincipalCongruenceSubgroup₆ v N (r v)) h * ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (PrincipalCongruenceSubgroup₆ v N (r v)) g ∈ (AutomorphicCohomology.principalLevel₂ N r).ideal := by
  have c := fun k => hs_comm (F := fun x => (AutomorphicCohomology.principalLevel₂ N r).ideal.mkQ (single (localToAdelicGL v x) 1)) k g h
  rw [show Loc.maxCompact _ _ = PrincipalCongruenceSubgroup₆ v N (r v) by rw [hr, zero, GaloisLifts.Classicality₂.ClassicalControl.integralGL_eq_maxCompact]] at c
  simp only [ArithmeticGroupCohomology.dbl, sum_eq, Finset.sum_mul_sum, single_mul_single, mul_one]
  rw [← Submodule.Quotient.eq]
  simpa only [← Submodule.mkQ_apply, map_sum, hs, sum_eq, (localToAdelicGL v).map_mul] using c cos

open Top Top.InductionDescent₂ in
theorem dbl_far {w : Pl K} (ne : w ≠ v) (a b g h) : ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (PrincipalCongruenceSubgroup₆ v N a) g * ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL w) (PrincipalCongruenceSubgroup₆ w N b) h =
    ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL w) (PrincipalCongruenceSubgroup₆ w N b) h * ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (PrincipalCongruenceSubgroup₆ v N a) g := by
  simp only [ArithmeticGroupCohomology.dbl, IwahoriCellEigenvector.sum_eq, Finset.sum_mul_sum, single_mul_single, mul_one]
  rw [Finset.sum_comm]; simp only [comm_loc (cmp_loc_ne ne _)]
end IwahoriCellEigenvector

theorem exists_act {S V : Finset (Pl K)} {r : Pl K → ℕ} (le : S ⊆ V) (lev : ∀ v, 0 < r v ↔ v ∈ S) : ∃ a : (AutomorphicCohomology.principalLevel₂ N r).Act (MvPolynomial (HeckeLetter N S V) ℂ), IsAct a := by
  have z (v : {v // v ∉ V}) : r v = 0 := Nat.eq_zero_of_not_pos fun h => v.2 (le ((lev _).1 h))
  have ne (v : {v // v ∉ V}) (w : S) : v.1 ≠ w := fun e => v.2 (le (e ▸ w.2))
  have far {x y : MonoidAlgebra ℂ (GLa K N)} (e : x = y) : x - y ∈ (AutomorphicCohomology.principalLevel₂ N r).ideal := by rw [e, sub_self]; exact zero_mem _
  refine ((ArithmeticGroupCohomology.actMk ℂ (GLa K N) (HeckeLetter N S V) (AutomorphicCohomology.principalLevel₂ N r)).1 (Sum.elim (fun x => ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL x.1.1) (PrincipalCongruenceSubgroup₆ x.1.1 N (r x.1)) (UnitaryTraceFormula.tk x.1.1 N (x.2 + 1)))
    fun x => ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL x.1.1) (PrincipalCongruenceSubgroup₆ x.1.1 N (r x.1)) (Loc.diag x.2.1)) ?_ ?_).imp fun a h => ⟨le, lev, fun x => far ?_, fun v t => far (h.2 _)⟩
  · rintro (x | x) <;> exact IwahoriCellEigenvector.dbl_mem _
  · rintro (⟨v, s⟩ | ⟨v, s⟩) (⟨w, t⟩ | ⟨w, t⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · obtain rfl | ne := eq_or_ne w v
      exacts [IwahoriCellEigenvector.dbl_sph (z w) _ _, far (IwahoriCellEigenvector.dbl_far (Subtype.val_injective.ne ne) ..)]
    · exact far (IwahoriCellEigenvector.dbl_far (ne v w).symm ..)
    · exact far (IwahoriCellEigenvector.dbl_far (ne w v) ..)
    · obtain rfl | ne := eq_or_ne w v
      · simpa only [mul_comm t.1, sub_sub_sub_cancel_right] using sub_mem (IwahoriCellEigenvector.dbl_mul ((lev w).2 w.2) s t) (IwahoriCellEigenvector.dbl_mul ((lev w).2 w.2) t s)
      · exact far (IwahoriCellEigenvector.dbl_far (Subtype.val_injective.ne ne) ..)
  · rw [h.2, Sum.elim_inl, z, IwahoriCellEigenvector.zero]

end ArtinAllFields.EF.Sh.PatchedCuspForms
