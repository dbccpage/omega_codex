import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.SatakeProduct
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.CharacterOfGL1Form
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
set_option autoImplicit false
open scoped NumberField Polynomial Matrix
open NumberField DworkFamily.St ArtinGalois.Data Polynomial
noncomputable section
namespace ArtinGaloisProofs.StepWeightsRepresentation
variable {p : ℕ} [Fact p.Prime]

theorem charpoly_eq_charpoly_inv_of_transpose_mul_mul {n : ℕ} (A B X : GL (Fin n) (Ql p)) (h : A.valᵀ * X.val * B.val = X.val) :
    B.val.charpoly = (A⁻¹).val.charpoly := by
  have h1 : X.val * B.val = (A⁻¹).valᵀ * X.val := by
    have e : (A⁻¹).valᵀ * A.valᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
    calc X.val * B.val = (A⁻¹).valᵀ * (A.valᵀ * X.val * B.val) := by
          rw [← mul_assoc, ← mul_assoc, e, one_mul]
      _ = _ := by rw [h]
  have h2 : B.val = (X⁻¹).val * (A⁻¹).valᵀ * X.val := by
    rw [mul_assoc, ← h1, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [h2, Matrix.charpoly_mul_comm, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
    Matrix.charpoly_transpose]

theorem q_gt_one {K : Type} [Field K] [NumberField K] (v : RamanujanSelberg.Pl K) : 1 < RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have : 1 < Ideal.absNorm v.asIdeal := by omega
  exact_mod_cast this

theorem bound_of {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ)
    (c : ℂ) (d : RamanujanSelberg.G K n) (hd : ∀ g, φ (d * g) = c * φ g) : ‖c‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := hφ.bdd
  obtain ⟨g0, hg0⟩ : ∃ g, φ g ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hφ.ne (funext hne)
  have hp : ∀ m : ℕ, ∀ g, φ (d ^ m * g) = c ^ m * φ g := by
    intro m
    induction m with
    | zero => intro g; simp
    | succ m ih => intro g; rw [pow_succ, mul_assoc, ih, hd, pow_succ]; ring
  refine ArtinGaloisProofs.HeckeCharacterOfForm.bound_one (C := C / ‖φ g0‖) fun m => ?_
  have := hC (d ^ m * g0)
  rw [hp, norm_mul, norm_pow] at this
  rwa [le_div_iff₀ (norm_pos_iff.2 hg0)]

theorem norm_prod_sat {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ)
    {v : RamanujanSelberg.Pl K} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v φ a) : ‖a.prod‖ = 1 := by
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.g1true.unifEx v
  obtain ⟨z, hz⟩ : ∃ z : (RamanujanSelberg.Ad K)ˣ, RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ) = (RamanujanSelberg.blockScalarDiagonal n z : RamanujanSelberg.G K n) :=
    ArtinGaloisProofs.g1true.emb_scalar _ ϖ
  have key := ArtinGaloisProofs.g1true.sat_prod_eq h ϖ hϖ z hz
  have up := bound_of hφ _ _ key
  obtain ⟨c', hc'⟩ := hφ.cen z⁻¹
  have up' := bound_of hφ _ _ hc'
  obtain ⟨g0, hg0⟩ : ∃ g, φ g ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hφ.ne (funext hne)
  have e1 : a.prod * c' = 1 := by
    have := key (RamanujanSelberg.blockScalarDiagonal n z⁻¹ * g0)
    rw [hc', ← mul_assoc, ← ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_mul₄, mul_inv_cancel, ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_one₃, one_mul] at this
    have h2 : (a.prod * c' - 1) * φ g0 = 0 := by linear_combination -this
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linear_combination h3
    · exact absurd h3 hg0
  have e2 : ‖a.prod‖ * ‖c'‖ = 1 := by rw [← norm_mul, e1, norm_one]
  nlinarith [norm_nonneg a.prod, norm_nonneg c']

theorem key_mat (ι : Ql p ≃+* ℂ) {n : ℕ} (M M' : GL (Fin n) (Ql p)) (s s' : Multiset ℂ) (hs : (0 : ℂ) ∉ s)
    (hs' : (0 : ℂ) ∉ s')
    (hM : M.val.charpoly = ((s.map fun z => X - C z).prod).map ι.symm.toRingHom)
    (hM' : M'.val.charpoly = ((s'.map fun z => X - C z).prod).map ι.symm.toRingHom)
    (hcp : M'.val.charpoly = (M⁻¹).val.charpoly) : s' = s.map (·⁻¹) := by
  have ms := RegularReciprocity.basic.ms
  have ht : (0 : ℂ) ∉ s.map (·⁻¹) := by
    intro h
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h
    exact hs (by rwa [inv_eq_zero.1 hz0] at hz)
  refine ms.1 s' _ hs' ht fun N hN => ?_
  have e1 := (ms.2.2 p n ι (M⁻¹) s' hs').1.mp (hcp ▸ hM') N hN
  have e2 := ((ms.2.2 p n ι M s hs).2 hM).2 (-(N : ℤ))
  rw [← e1, Multiset.map_map]
  have e3 : M⁻¹ ^ N = M ^ (-(N : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
  rw [e3, e2]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [zpow_neg, zpow_natCast, inv_pow]

theorem prod_smul_map (a : Multiset ℂ) (w : ℂ) : (a.map fun z => w * z).prod = w ^ a.card * a.prod := by
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']

theorem key_num {n : ℕ} (a a' : Multiset ℂ) (ha : a.card = n) (ha' : a'.card = n) (hn : 0 < n)
    (h1 : ‖a.prod‖ = 1) (h1' : ‖a'.prod‖ = 1) (q q' : ℝ) (hq : 1 < q) (hq' : 1 < q') (k : ℤ)
    (h : a'.map (fun z => (Real.sqrt q' : ℂ) ^ k * z) = (a.map fun z => (Real.sqrt q : ℂ) ^ k * z).map (·⁻¹)) :
    k = 0 := by
  have hp := congrArg Multiset.prod h
  rw [Multiset.prod_map_inv', prod_smul_map, prod_smul_map, ha, ha'] at hp
  have hn2 := congrArg norm hp
  rw [norm_inv, norm_mul, norm_mul, h1, h1', mul_one, mul_one, norm_pow, norm_pow, norm_zpow, norm_zpow,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.2 (by linarith)), abs_of_pos (Real.sqrt_pos.2 (by linarith))] at hn2
  have hpos : 0 < (Real.sqrt q ^ k) ^ n := by positivity
  have e : ((Real.sqrt q' * Real.sqrt q) ^ k) ^ n = 1 := by
    rw [mul_zpow, mul_pow, hn2, inv_mul_cancel₀ hpos.ne']
  rw [pow_eq_one_iff_of_nonneg (by positivity) hn.ne', zpow_eq_one_iff_right₀ (by positivity)] at e
  · exact e
  · have : 1 < Real.sqrt q' * Real.sqrt q := by
      have a1 : 1 < Real.sqrt q' := by rw [Real.lt_sqrt (by norm_num)]; linarith
      have a2 : 1 < Real.sqrt q := by rw [Real.lt_sqrt (by norm_num)]; linarith
      nlinarith
    exact this.ne'

end ArtinGaloisProofs.StepWeightsRepresentation
