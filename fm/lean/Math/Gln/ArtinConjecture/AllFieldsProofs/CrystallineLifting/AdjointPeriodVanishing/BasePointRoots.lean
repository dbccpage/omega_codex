import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.DegreesDigitsReciprocityWeil
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.AdjointPeriodVanishing.NoPeriod

open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L

namespace ArtinAllFieldsProofs.AdjointTwistPeriodVanishing₂
noncomputable section
open ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem odd_p (C : Const p) : p ≠ 2 := by have := C.B.seven_le; omega

theorem k0_le (C : Const p) : K0 p ≤ UnramifiedQuadraticBase C := IntermediateField.adjoin_le_iff.2 fun x (hx : x ^ (p ^ 2 - 1) = 1) => by
  refine (InfiniteGalois.fixedField_fixingSubgroup (UnramifiedQuadraticBase C)).le fun s => ?_
  have hr : s.1 (C.B.j C.B.root) = C.B.j C.B.root := s.2 ⟨_, IntermediateField.subset_adjoin _ _ rfl⟩
  refine (BaseAux.quad (c := -C.B.d₀) (odd_p C) (by simp [← map_pow, C.B.root_sq]) (by simpa using C.B.inert) s.1).1 hr x ?_
  have h : p ^ 2 = p ^ 2 - 1 + 1 := (Nat.succ_pred_eq_of_pos (pow_pos (Fact.out : p.Prime).pos 2)).symm
  rw [h, pow_succ, hx, one_mul]

theorem fix_le {C : Const p} {𝒦 : PField p} (h : UnramifiedQuadraticBase C ≤ 𝒦) : 𝒦.fixingSubgroup ≤ H0 p :=
  IntermediateField.fixingSubgroup_antitone ((k0_le C).trans h)

theorem rd (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] : EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup (resDeg 𝒦) := by
  obtain ⟨w, hw⟩ := Blk.WeilDegreesDigits.exists_deg 𝒦
  have ne : {f : ℕ | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f}.Nonempty :=
    ⟨Module.finrank ℚ_[p] 𝒦, Module.finrank_pos, _, w.2, (Blk.WeilDegreesDigits.hasDeg_iff _ _).2 ((Blk.WeilDegreesDigits.weil_iff _ _).1 ⟨w.1, rfl, hw⟩)⟩
  obtain ⟨h0, s, hs, hd⟩ : 0 < resDeg 𝒦 ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s (resDeg 𝒦) := Nat.sInf_mem ne
  refine ⟨h0, fun x hx hn => ?_⟩
  have := hd x hn
  rwa [show s x = x from hx s hs] at this

theorem norm_p_lt : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem norm_basePointMarks (C : Const p) (𝒦 : PField p) (i) : ‖basePointMarks C 𝒦 i‖ = 1 := by
  have h : ‖(1 + (p : PadicAlgCl p))‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact norm_p_lt.ne'), norm_one, max_eq_left norm_p_lt.le]
  simp only [basePointMarks, zs, norm_pow, h, one_pow]

theorem ne_mul {f : ℕ} (hf : 0 < f) {e e' : ℤ} (he : 2 ∣ e) (he' : 2 ∣ e') {z z' : PadicAlgCl p} (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1) :
    (p : PadicAlgCl p) ^ (-((f : ℤ) * e)) * z ≠ (p : PadicAlgCl p) ^ f * ((p : PadicAlgCl p) ^ (-((f : ℤ) * e')) * z') := fun h => by
  have p0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ p0] at h
  have := congrArg norm h
  rw [norm_mul, norm_mul, hz, hz', mul_one, mul_one, norm_zpow, norm_zpow] at this
  have k := zpow_right_injective₀ (norm_pos_iff.2 p0) norm_p_lt.ne this
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  have : (f : ℤ) * (1 + 2 * a - 2 * b) = 0 := by linear_combination -k
  rcases mul_eq_zero.1 this with h | h <;> omega

theorem roots_ne {C : Const p} {𝒦 : PField p} {w : ℕ} (hw : p ^ 2 - 1 ∣ w) (hf : 0 < resDeg 𝒦) (a b : Fin C.N) :
    psiRoots C 𝒦 w (basePointMarks C 𝒦) a ≠ (p : PadicAlgCl p) ^ resDeg 𝒦 * psiRoots C 𝒦 w (basePointMarks C 𝒦) b := by
  have hk : ∀ i, (2 : ℤ) ∣ C.h i := fun i =>
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (dvd_trans (dvd_mul_right 2 _) C.dvd_κ)) _
  have hw2 : (2 : ℤ) ∣ ((w / 2 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (odd_p C)
    obtain ⟨l, hl⟩ := Nat.even_mul_succ_self k
    have h4 : 4 ∣ w := dvd_trans ⟨k * (k + 1), by
      rw [hk, show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]; omega⟩ hw
    exact_mod_cast (show 2 ∣ w / 2 by omega)
  have key : ∀ i : Fin C.N, ∃ e z, (2 : ℤ) ∣ e ∧ ‖z‖ = 1 ∧
      psiRoots C 𝒦 w (basePointMarks C 𝒦) i = (p : PadicAlgCl p) ^ (-((resDeg 𝒦 : ℤ) * e)) * z := fun i => by
    unfold psiRoots
    split_ifs
    · exact ⟨_, _, dvd_add (hk _) hw2, norm_basePointMarks _ _ _, rfl⟩
    · exact ⟨_, _, hk _, norm_basePointMarks _ _ _, rfl⟩
  obtain ⟨e, z, he, hz, ea⟩ := key a
  obtain ⟨e', z', he', hz', eb⟩ := key b
  rw [ea, eb]
  exact ne_mul hf he he' hz hz'

theorem exists_integral_matrix_eq_on_fixingSubgroup {C : Const p} {𝒦 E : PField p} {V : PadicHodge.LRep p C.N}
    (hrep : PadicHodge.IsRepL 𝒦.fixingSubgroup V) (hE : UnramifiedQuadraticBase C ≤ E) (h𝒦 : UnramifiedQuadraticBase C ≤ 𝒦)
    (coef : ∀ g ∈ H0 p, ∀ i j, (V g).val i j ∈ K0 p)
    (one : ∀ s ∈ 𝒦.fixingSubgroup, ∀ i j, ‖((V s).val - 1) i j‖ ≤ ‖(p : PadicAlgCl p)‖)
    (g : PadicHodge.Γ p) (hg : g ∈ 𝒦.fixingSubgroup) :
    ∃ Y : GL (Fin C.N) (PadicHodge.OE E), Y.val.map Subtype.val = (V g).val := by
  have mem : ∀ s ∈ 𝒦.fixingSubgroup, ∀ i j, (V s).val i j ∈ E ∧ ‖(V s).val i j‖ ≤ 1 := fun s hs i j => by
    refine ⟨hE (k0_le C (coef s (fix_le h𝒦 hs) i j)), ?_⟩
    have e : (V s).val i j = ((V s).val - 1) i j + (1 : Matrix (Fin C.N) (Fin C.N) (PadicAlgCl p)) i j := by simp
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((one s hs i j).trans norm_p_lt.le) ?_)
    rw [Matrix.one_apply]; split_ifs <;> simp
  have h1 : V 1 = 1 := mul_eq_left.1 (by rw [← hrep.2.1 1 (one_mem _) 1 (one_mem _), one_mul] : V 1 * V 1 = V 1)
  have hinv := inv_mem hg
  let M : Matrix (Fin C.N) (Fin C.N) (PadicHodge.OE E) := fun i j => ⟨_, mem g hg i j⟩
  let M' : Matrix (Fin C.N) (Fin C.N) (PadicHodge.OE E) := fun i j => ⟨_, mem _ hinv i j⟩
  have e : M * M' = 1 := by
    apply Matrix.map_injective Subtype.val_injective
    change (PadicHodge.OE E).val.toRingHom.mapMatrix (M * M') = (PadicHodge.OE E).val.toRingHom.mapMatrix 1
    rw [map_mul, map_one]
    change (V g).val * (V g⁻¹).val = 1
    rw [← Units.val_mul, ← hrep.2.1 g hg _ hinv, mul_inv_cancel, h1, Units.val_one]
  exact ⟨⟨M, M', e, mul_eq_one_comm.1 e⟩, rfl⟩

end
end ArtinAllFieldsProofs.AdjointTwistPeriodVanishing₂
