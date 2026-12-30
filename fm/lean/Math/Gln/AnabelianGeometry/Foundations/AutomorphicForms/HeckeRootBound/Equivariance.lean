import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.InverseSeriesCommute
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.BiinvariantSets
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
open Cv
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {x : P ka K}
def Tr (x : P ka K) (C : Submodule Om (Fam ka K k → Om)) : Prop := ∀ φ ∈ C, ∀ h, (fun g => φ (g * Pi.mulSingle x h)) ∈ C
def RowEquivariantSubmodule (x : P ka K) (C : Submodule Om (Fam ka K (k + 1) → Om)) : Submodule Om (ResidueVectorForm Om x k) where
  carrier := {f | LYp x f ∧ ∀ y, (fun g => f g y) ∈ C}
  zero_mem' := ⟨⟨fun _ => rfl, fun _ _ _ => rfl⟩, fun _ => C.zero_mem⟩
  add_mem' := fun {a b} ha hb => ⟨⟨fun g => by simp [ha.1.1, hb.1.1], fun g h y => by simp [ha.1.2, hb.1.2]⟩, fun y => C.add_mem (ha.2 y) (hb.2 y)⟩
  smul_mem' := fun c a ha => ⟨⟨fun g => by simp [ha.1.1], fun g h y => by simp [ha.1.2]⟩, fun y => C.smul_mem c (ha.2 y)⟩
def ResidueVectorFormsWithValuesIn (x : P ka K) (C : Submodule Om (Fam ka K (k + 1) → Om)) : Submodule Om (ResidueVectorForm Om x k) where
  carrier := {f | LYm x f ∧ ∀ y, (fun g => f g y) ∈ C}
  zero_mem' := ⟨⟨fun _ => rfl, fun _ _ _ => rfl⟩, fun _ => C.zero_mem⟩
  add_mem' := fun {a b} ha hb => ⟨⟨fun g => by simp [ha.1.1, hb.1.1], fun g h y => by simp [ha.1.2, hb.1.2]⟩, fun y => C.add_mem (ha.2 y) (hb.2 y)⟩
  smul_mem' := fun c a ha => ⟨⟨fun g => by simp [ha.1.1], fun g h y => by simp [ha.1.2]⟩, fun y => C.smul_mem c (ha.2 y)⟩
def HasFinitelyManyIntegralCosets (x : P ka K) (Q : GL (Fin k) K → Prop) : Prop := {c : GL (Fin k) K ⧸ Kx _ x | Q (Quotient.out c)}.Finite

theorem HQ_apply_eq_sum_cosets {Q : GL (Fin (k + 1)) K → Prop} (hF : HasFinitelyManyIntegralCosets x Q) (f : ResidueVectorForm Om x k) (g y) : HeckeSumOnFamilies x Q f g y = ∑ c ∈ hF.toFinset,
    f (g * Pi.mulSingle x (Quotient.out c)) (vecMul y ((Quotient.out c).val.map (red x))) :=
  finsum_mem_eq_finite_toFinset_sum _ hF
theorem HQ_eq_sum_translates {Q : GL (Fin (k + 1)) K → Prop} (hF : HasFinitelyManyIntegralCosets x Q) (f : ResidueVectorForm Om x k) (y) : (fun g => HeckeSumOnFamilies x Q f g y) = ∑ c ∈ hF.toFinset,
    fun g => f (g * Pi.mulSingle x (Quotient.out c)) (vecMul y ((Quotient.out c).val.map (red x))) := by
  ext g; rw [HQ_apply_eq_sum_cosets hF, Finset.sum_apply]
theorem HQ_mem_YP {Q : GL (Fin (k + 1)) K → Prop} (hQ : BiK x Q) (hF : HasFinitelyManyIntegralCosets x Q) {C : Submodule Om (Fam ka K (k + 1) → Om)} (hC : Tr x C)
    {f : ResidueVectorForm Om x k} (hf : f ∈ RowEquivariantSubmodule x C) : HeckeSumOnFamilies x Q f ∈ RowEquivariantSubmodule x C :=
  ⟨lYp_HQ_of_lYp hQ hf.1, fun y => by rw [HQ_eq_sum_translates hF]; exact C.sum_mem fun c _ => hC _ (hf.2 _) _⟩
def HeckeEndomorphismRowEquivariant {Q : GL (Fin (k + 1)) K → Prop} (hQ : BiK x Q) (hF : HasFinitelyManyIntegralCosets x Q) {C : Submodule Om (Fam ka K (k + 1) → Om)} (hC : Tr x C) : Module.End Om (RowEquivariantSubmodule x C) where
  toFun f := ⟨HeckeSumOnFamilies x Q f.1, HQ_mem_YP hQ hF hC f.2⟩
  map_add' f f' := by ext g y; simp [HQ_apply_eq_sum_cosets hF, Finset.sum_add_distrib]
  map_smul' c f := by ext g y; simp [HQ_apply_eq_sum_cosets hF, Finset.mul_sum]

theorem fin_len (zm : Lo.ZMu) {π : Kˣ} {ψ : AddChar K Om} (hF : Lo.Fr x.1 π ψ) (n : ℕ) : HasFinitelyManyIntegralCosets x fun c : GL (Fin k) K => Lo.Len x.1 π c n :=
  (zm K x.1 π Om ψ k hF 0 n 1 (fun _ _ _ => rfl)).1
theorem finite_cosets_hasLengthAndIntegralScaledInverse (zm : Lo.ZMu) {π : Kˣ} {ψ : AddChar K Om} (hF : Lo.Fr x.1 π ψ) (n : ℕ) : HasFinitelyManyIntegralCosets x (HasLengthAndIntegralScaledInverse (k := k) x π n) :=
  (fin_len zm hF n).subset fun _ h => h.1

theorem loc [IsAlgClosed Om] (zm : Lo.ZMu) {π : Kˣ} {ψ : AddChar K Om} (hF : Lo.Fr x.1 π ψ) {C : Submodule Om (Fam ka K (k + 1) → Om)} (hC : Tr x C)
    [Module.Finite Om (RowEquivariantSubmodule x C)] :
    (∀ f ∈ RowEquivariantSubmodule x C, ∀ n n', HeckeSumOnFamilies x (Lo.Len x.1 π · n) (HeckeSumOnFamilies x (Lo.Len x.1 π · n') f) = HeckeSumOnFamilies x (Lo.Len x.1 π · n') (HeckeSumOnFamilies x (Lo.Len x.1 π · n) f)) ∧
    ∃ (B : Multiset Om) (n₀ : ℕ), (∀ b ∈ B, b ≠ 0 ∧ ∃ f ∈ RowEquivariantSubmodule x C, f ≠ 0 ∧
      ∑ j ∈ Finset.range (k + 1 + 1), (b⁻¹ ^ j * ((-1) ^ j * (Nat.card (Lo.κ x.1) : Om) ^ j.choose 2)) • HeckeSumOnFamilies x (HasLengthAndIntegralScaledInverse x π j) f = 0) ∧
      ∀ n, n₀ ≤ n → ∀ f ∈ RowEquivariantSubmodule x C, ∑ i ∈ Finset.range (n + 1), EulerPolynomialCoeff B i • HeckeSumOnFamilies x (Lo.Len x.1 π · (n - i)) f = 0 := by
  let T : ℕ → Module.End Om (RowEquivariantSubmodule x C) := fun j => HeckeEndomorphismRowEquivariant (QT_biinvariant π j) (finite_cosets_hasLengthAndIntegralScaledInverse zm hF j) hC
  let U : ℕ → Module.End Om (RowEquivariantSubmodule x C) := fun j => ((-1) ^ j * (Nat.card (Lo.κ x.1) : Om) ^ j.choose 2) • T j
  let R : ℕ → Module.End Om (RowEquivariantSubmodule x C) := fun j => HeckeEndomorphismRowEquivariant (biinvariant_length π j) (fin_len zm hF j) hC
  have h1 : ∀ n, ∑ j ∈ Finset.range (n + 1), U j * R (n - j) = if n = 0 then 1 else 0 := by
    intro n
    ext f g y
    obtain ⟨z, hz, rfl⟩ := red_lift y
    have := (zm K x.1 π Om ψ (k + 1) hF _ n 1 (GG_right_invariant_of_lYp f.2.1 g z)).2.1
    rw [residue_vector_extension_one _ _ _ hz] at this
    simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (this.trans ?_)
    · exact congrArg (_ * ·) (HQ_HQ_eq_ZQ_ZQ_GG_one (QT_biinvariant π j) (biinvariant_length π (n - j)) f.1 g z hz)
    · split_ifs <;> rfl
  have h2 : ∀ i j, Commute (T i) (T j) := by
    intro i j
    ext f g y
    obtain ⟨z, hz, rfl⟩ := red_lift y
    exact (HQ_HQ_eq_ZQ_ZQ_GG_one (QT_biinvariant π i) (QT_biinvariant π j) f.1 g z hz).trans (((zm K x.1 π Om ψ (k + 1) hF _ 0 1 (GG_right_invariant_of_lYp f.2.1 g z)).2.2 i j).trans
      (HQ_HQ_eq_ZQ_ZQ_GG_one (QT_biinvariant π j) (QT_biinvariant π i) f.1 g z hz).symm)
  have h3 : ∀ j, k + 1 < j → U j = 0 := by
    intro j hj
    have : T j = 0 := by
      ext f g y
      refine (HQ_apply_eq_sum_cosets (finite_cosets_hasLengthAndIntegralScaledInverse zm hF j) f.1 g y).trans (Finset.sum_eq_zero fun c hc => ?_)
      have := le_rank_of_QT π hF.2.1 (c := Quotient.out c) (n := j) ((Set.Finite.mem_toFinset (finite_cosets_hasLengthAndIntegralScaledInverse zm hF j)).1 hc)
      omega
    simp [U, this]
  refine ⟨fun f hf n n' => ?_, ?_⟩
  · have := comm_R U R h1 (mul_eq_one_comm.1 (by simpa using h1 0)) (fun i j => ((h2 i j).smul_left _).smul_right _) n n'
    exact congrArg Subtype.val (LinearMap.congr_fun this ⟨f, hf⟩)
  · obtain ⟨B, n₀, h4, h5⟩ := den_end U R (k + 1) h3 h1
    refine ⟨B, n₀, fun b hb => ⟨(h4 b hb).1, ?_⟩, fun n hn f hf => ?_⟩
    · obtain ⟨f, hf, e⟩ := (h4 b hb).2
      refine ⟨f, f.2, by simpa using hf, ?_⟩
      have := congrArg Subtype.val e
      simp only [Submodule.coe_sum, U, LinearMap.smul_apply, smul_smul] at this
      exact this
    · have := congrArg Subtype.val (LinearMap.congr_fun (h5 n hn) ⟨f, hf⟩)
      simp only [LinearMap.sum_apply, Submodule.coe_sum] at this
      simp only [EulerPolynomialCoeff, Int.natCast_nonneg, if_true, Int.toNat_natCast]
      exact this

theorem lift_mat (M : Matrix (Fin k) (Fin k) (Lo.κ x.1)) (hM : M.det ≠ 0) : ∃ h : GL (Fin k) x.1, rK x h = M := by
  choose z hz using fun i j => IsLocalRing.residue_surjective (M i j)
  have e : (IsLocalRing.residue x.1).mapMatrix (Matrix.of z) = M := by ext i j; exact hz i j
  have : IsUnit (Matrix.of z) := by
    rw [isUnit_iff_isUnit_det, ← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, e]; exact hM
  exact ⟨this.unit, e⟩
theorem row_mat {F : Type} [Field F] (y : Fin k → F) (hy : y ≠ 0) (l : Fin k) : ∃ M : Matrix (Fin k) (Fin k) F, M.det ≠ 0 ∧ vecMul (Pi.single l 1) M = y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  refine ⟨((1 : Matrix _ _ F).updateRow i y).submatrix (Equiv.swap l i) id, ?_, ?_⟩
  · rw [det_permute]
    have : y = ∑ j, y j • (1 : Matrix (Fin k) (Fin k) F) j := by ext a; simp [one_apply]
    refine mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap l i)) with h | h <;> simp [h]) ?_
    rw [this, det_updateRow_sum]; simpa using hi
  · ext a; simp
theorem row_tr (y : Fin k → Lo.κ x.1) (hy : y ≠ 0) (l : Fin k) : ∃ h : GL (Fin k) x.1, vecMul (Pi.single l 1) (rK x h) = y := by
  obtain ⟨M, h1, h2⟩ := row_mat y hy l
  obtain ⟨h, rfl⟩ := lift_mat M h1
  exact ⟨h, h2⟩
theorem col_tr (y : Fin k → Lo.κ x.1) (hy : y ≠ 0) (l : Fin k) : ∃ h : GL (Fin k) x.1, mulVec (rK x h) (Pi.single l 1) = y := by
  obtain ⟨M, h1, h2⟩ := row_mat y hy l
  obtain ⟨h, e⟩ := lift_mat Mᵀ (by simpa using h1)
  exact ⟨h, by rw [e, mulVec_transpose, h2]⟩
theorem vecMul_reduction_eq_translate_of_lYp {f : ResidueVectorForm Om x k} (hf : LYp x f) (h : GL (Fin (k + 1)) x.1) (g y) : f g (vecMul y (rK x h)) = f (g * Pi.mulSingle x (iK x h)⁻¹) y := by
  rw [← hf.2 _ h y, mul_assoc, ← Pi.mulSingle_mul]; simp
end PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
