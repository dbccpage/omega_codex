import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeIsomorphisms
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] (w : Pl E) {N : ℕ}
abbrev CompletionIntegers : Type := w.adicCompletionIntegers E
abbrev kk : Type := IsLocalRing.ResidueField (CompletionIntegers w)

theorem mem_O {x : Ew E w} : x ∈ w.adicCompletionIntegers E ↔ Valued.v x ≤ 1 :=
  HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 E) E w

variable {w}
def rd (x : Ew E w) : kk w := if h : Valued.v x ≤ 1 then IsLocalRing.residue (CompletionIntegers w) ⟨x, (mem_O w).2 h⟩ else 0

theorem reduction_eq_residue {x : Ew E w} (h : Valued.v x ≤ 1) : rd x = IsLocalRing.residue (CompletionIntegers w) ⟨x, (mem_O w).2 h⟩ := dif_pos h
theorem reduction_coe (x : CompletionIntegers w) : rd (x : Ew E w) = IsLocalRing.residue (CompletionIntegers w) x := by
  rw [reduction_eq_residue ((mem_O w).1 x.2)]
theorem reduction_zero₃ : rd (0 : Ew E w) = 0 := by
  have := reduction_coe (0 : CompletionIntegers w); simpa using this
theorem reduction_one₂ : rd (1 : Ew E w) = 1 := by
  have := reduction_coe (1 : CompletionIntegers w); simpa using this
theorem reduction_add {x y : Ew E w} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) : rd (x + y) = rd x + rd y := by
  have := reduction_coe (⟨x, (mem_O w).2 hx⟩ + ⟨y, (mem_O w).2 hy⟩ : CompletionIntegers w)
  rw [map_add] at this; rw [reduction_eq_residue hx, reduction_eq_residue hy, ← this]; rfl
theorem reduction_mul₃ {x y : Ew E w} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) : rd (x * y) = rd x * rd y := by
  have := reduction_coe (⟨x, (mem_O w).2 hx⟩ * ⟨y, (mem_O w).2 hy⟩ : CompletionIntegers w)
  rw [map_mul] at this; rw [reduction_eq_residue hx, reduction_eq_residue hy, ← this]; rfl
theorem reduction_neg {x : Ew E w} (hx : Valued.v x ≤ 1) : rd (-x) = - rd x := by
  have := reduction_coe (-⟨x, (mem_O w).2 hx⟩ : CompletionIntegers w)
  rw [map_neg] at this; rw [reduction_eq_residue hx, ← this]; rfl
theorem reduction_sum {ι : Type} (s : Finset ι) (f : ι → Ew E w) (h : ∀ i ∈ s, Valued.v (f i) ≤ 1) :
    rd (∑ i ∈ s, f i) = ∑ i ∈ s, rd (f i) := by
  have := reduction_coe (∑ i ∈ s.attach, (⟨f i.1, (mem_O w).2 (h i.1 i.2)⟩ : CompletionIntegers w))
  rw [map_sum] at this
  have e : ((∑ i ∈ s.attach, (⟨f i.1, (mem_O w).2 (h i.1 i.2)⟩ : CompletionIntegers w) : CompletionIntegers w) : Ew E w) = ∑ i ∈ s, f i := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_attach s f
  rw [e] at this
  rw [this, ← Finset.sum_attach s]
  exact Finset.sum_congr rfl fun i _ => (reduction_eq_residue (h i.1 i.2)).symm
theorem reduction_eq_zero_iff₂ {x : Ew E w} (h : Valued.v x ≤ 1) : rd x = 0 ↔ Valued.v x < 1 := by
  rw [reduction_eq_residue h, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hn
    refine lt_of_le_of_ne h fun e => hn ?_
    have h0 : x ≠ 0 := fun h0 => by simp [h0] at e
    refine IsUnit.of_mul_eq_one ⟨x⁻¹, (mem_O w).2 (by simp [e])⟩ (Subtype.ext (mul_inv_cancel₀ h0))
  · rintro hl ⟨u, hu⟩
    have h1 := congrArg (fun y : CompletionIntegers w => Valued.v (y : Ew E w)) u.mul_inv
    simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at h1
    rw [hu] at h1
    have h2 : Valued.v ((u⁻¹ : (CompletionIntegers w)ˣ).val : Ew E w) ≤ 1 := (mem_O w).1 (u⁻¹).val.2
    exact (lt_of_le_of_lt (mul_le_of_le_one_right' h2) hl).ne h1
theorem exists_integral_reduction_eq (c : kk w) : ∃ x : Ew E w, Valued.v x ≤ 1 ∧ rd x = c := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective c
  exact ⟨x.1, (mem_O w).1 x.2, reduction_coe x⟩
theorem reduction_eq_iff_valuation_sub_lt_one {x y : Ew E w} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) : rd x = rd y ↔ Valued.v (x - y) < 1 := by
  have hny : Valued.v (-y) ≤ 1 := by simpa using hy
  have hs : Valued.v (x - y) ≤ 1 := by
    rw [sub_eq_add_neg]; exact (Valued.v.map_add _ _).trans (max_le hx hny)
  rw [← reduction_eq_zero_iff₂ hs, sub_eq_add_neg, reduction_add hx hny, reduction_neg hy, ← sub_eq_add_neg, sub_eq_zero]

variable (w)
theorem nlt (x : Ew E w) : ‖x‖ < 1 ↔ Valued.v x < 1 := Valued.toNormedField.norm_lt_one_iff
theorem card_k : Nat.card (kk w) = qw w := by
  obtain ⟨R, h0, h1, h3, h2⟩ := SymplecticTransfer.exists_reps w
  have hr : ∀ r : R, Valued.v (r.1 : Ew E w) ≤ 1 := fun r => (LocalHeckeLift.nv' _).1 (h1 r.1 r.2)
  have hb : Function.Bijective (fun r : R => rd (r.1 : Ew E w)) := by
    constructor
    · intro r r' e
      exact Subtype.ext (h3 _ r.2 _ r'.2 ((nlt w _).2 ((reduction_eq_iff_valuation_sub_lt_one (hr r) (hr r')).1 e)))
    · intro y
      obtain ⟨x, hx, rfl⟩ := exists_integral_reduction_eq y
      obtain ⟨r, hr', e⟩ := h2 x ((LocalHeckeLift.nv' _).2 hx)
      exact ⟨⟨r, hr'⟩, ((reduction_eq_iff_valuation_sub_lt_one (hr ⟨r, hr'⟩) hx).2 (by
        rw [← Valuation.map_neg, neg_sub]; exact (nlt w _).1 e))⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_eq_fintype_card, Fintype.card_coe]
  have := SymplecticTransfer.residueCard_eq_card_quotient₂ w
  rw [← h0] at this
  unfold qw
  exact_mod_cast this
theorem one_lt_residueCard₁₀ : 1 < qw w := by
  have := SymplecticTransfer.one_lt_residueCard₇ w
  rw [SymplecticTransfer.residueCard_eq_card_quotient₂] at this
  unfold qw; exact_mod_cast this
instance : Finite (kk w) := Nat.finite_of_card_ne_zero (by rw [card_k]; have := one_lt_residueCard₁₀ w; omega)
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
abbrev LocalMatrix₅ (w : Pl E) (N : ℕ) : Type := Matrix (Fin N) (Fin N) (Ew E w)
abbrev ResidueVector₃ (w : Pl E) (N : ℕ) : Type := Fin N → kk w

def lfO (A : LocalMatrix₅ w N) (h : IsIntegralLocalMatrix₂ A) : Matrix (Fin N) (Fin N) (CompletionIntegers w) := fun i j => ⟨A i j, (mem_O w).2 (h i j)⟩
def cO : CompletionIntegers w →+* Ew E w := (w.adicCompletionIntegers E).subtype
theorem integralLift_map (A : LocalMatrix₅ w N) (h : IsIntegralLocalMatrix₂ A) : (lfO A h).map cO = A := by
  ext i j; rfl
theorem det_int {A : LocalMatrix₅ w N} (h : IsIntegralLocalMatrix₂ A) : Valued.v A.det ≤ 1 := by
  rw [← integralLift_map A h, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (mem_O w).1 (lfO A h).det.2
theorem adj_int {A : LocalMatrix₅ w N} (h : IsIntegralLocalMatrix₂ A) : IsIntegralLocalMatrix₂ A.adjugate := by
  intro i j
  rw [← integralLift_map A h, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
  exact (mem_O w).1 ((lfO A h).adjugate i j).2
theorem int_mul {A B : LocalMatrix₅ w N} (hA : IsIntegralLocalMatrix₂ A) (hB : IsIntegralLocalMatrix₂ B) : IsIntegralLocalMatrix₂ (A * B) := by
  intro i j
  rw [← integralLift_map A hA, ← integralLift_map B hB, ← Matrix.map_mul]
  exact (mem_O w).1 ((lfO A hA * lfO B hB) i j).2
theorem int_one : IsIntegralLocalMatrix₂ (1 : LocalMatrix₅ w N) := fun i j => by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
theorem mem_K_of {g : GLw w N} (h : IsIntegralLocalMatrix₂ g.val) (hd : Valued.v g.val.det = 1) : g ∈ KOs w N := by
  refine CC.mem_integralGL_iff.2 ⟨h, ?_⟩
  intro i j
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul]
  have h0 : g.val.det ≠ 0 := fun e => by simp [e] at hd
  rw [Ring.inverse_eq_inv', map_inv₀, hd, inv_one, one_mul]
  exact adj_int h i j
theorem K_int {g : GLw w N} (h : g ∈ KOs w N) : IsIntegralLocalMatrix₂ g.val := (CC.mem_integralGL_iff.1 h).1
theorem K_int' {g : GLw w N} (h : g ∈ KOs w N) : IsIntegralLocalMatrix₂ (g⁻¹).val := (CC.mem_integralGL_iff.1 h).2

def bar (A : LocalMatrix₅ w N) : Matrix (Fin N) (Fin N) (kk w) := A.map rd
theorem bar_mul {A B : LocalMatrix₅ w N} (hA : IsIntegralLocalMatrix₂ A) (hB : IsIntegralLocalMatrix₂ B) : bar (A * B) = bar A * bar B := by
  ext i j
  simp only [bar, Matrix.map_apply, Matrix.mul_apply]
  rw [reduction_sum _ _ fun l _ => by
    rw [map_mul]; exact mul_le_one' (hA i l) (hB l j)]
  exact Finset.sum_congr rfl fun l _ => reduction_mul₃ (hA i l) (hB l j)
theorem bar_one : bar (1 : LocalMatrix₅ w N) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [bar, Matrix.one_apply, h, reduction_one₂, reduction_zero₃]
theorem bar_det {A : LocalMatrix₅ w N} (h : IsIntegralLocalMatrix₂ A) : (bar A).det = rd A.det := by
  have e : bar A = (lfO A h).map (IsLocalRing.residue (CompletionIntegers w)) := by
    ext i j; exact reduction_eq_residue (h i j)
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  conv_rhs => rw [← integralLift_map A h, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (reduction_coe _).symm
theorem lift (A : Matrix (Fin N) (Fin N) (kk w)) (hA : A.det ≠ 0) : ∃ g ∈ KOs w N, bar g.val = A := by
  choose B hB hB' using fun i j => exists_integral_reduction_eq (A i j)
  let M : LocalMatrix₅ w N := fun i j => B i j
  have hM : IsIntegralLocalMatrix₂ M := hB
  have hb : bar M = A := by ext i j; exact hB' i j
  have hd : Valued.v M.det = 1 := by
    refine le_antisymm (det_int hM) (not_lt.1 fun h => hA ?_)
    rw [← hb, bar_det hM]; exact (reduction_eq_zero_iff₂ (det_int hM)).2 h
  have h0 : M.det ≠ 0 := fun e => by simp [e] at hd
  let g : GLw w N := Matrix.GeneralLinearGroup.mkOfDetNeZero M h0
  exact ⟨g, mem_K_of hM hd, hb⟩

def sa (g : GLw w N) (S : Submodule (kk w) (ResidueVector₃ w N)) : Submodule (kk w) (ResidueVector₃ w N) :=
  S.map (Matrix.toLin' (bar g.val))
theorem sa_mul {g h : GLw w N} (hg : g ∈ KOs w N) (hh : h ∈ KOs w N) (S : Submodule (kk w) (ResidueVector₃ w N)) :
    sa (g * h) S = sa g (sa h S) := by
  simp only [sa, Units.val_mul, bar_mul (K_int hg) (K_int hh), Matrix.toLin'_mul, Submodule.map_comp]
theorem sa_one (S : Submodule (kk w) (ResidueVector₃ w N)) : sa (1 : GLw w N) S = S := by
  simp [sa, Units.val_one, bar_one]
theorem sa_inv {g : GLw w N} (hg : g ∈ KOs w N) (S : Submodule (kk w) (ResidueVector₃ w N)) : sa g⁻¹ (sa g S) = S := by
  rw [← sa_mul (inv_mem hg) hg, inv_mul_cancel, sa_one]
theorem sa_inv' {g : GLw w N} (hg : g ∈ KOs w N) (S : Submodule (kk w) (ResidueVector₃ w N)) : sa g (sa g⁻¹ S) = S := by
  rw [← sa_mul hg (inv_mem hg), mul_inv_cancel, sa_one]
theorem rk_sa {g : GLw w N} (hg : g ∈ KOs w N) (S : Submodule (kk w) (ResidueVector₃ w N)) :
    Module.finrank (kk w) (sa g S) = Module.finrank (kk w) S := by
  refine le_antisymm (Submodule.finrank_map_le _ _) ?_
  conv_lhs => rw [← sa_inv hg S]
  exact Submodule.finrank_map_le _ _
theorem sa_mono {g : GLw w N} {S T : Submodule (kk w) (ResidueVector₃ w N)} (h : S ≤ T) : sa g S ≤ sa g T :=
  Submodule.map_mono h
def va (g : GLw w N) (v : ResidueVector₃ w N) : ResidueVector₃ w N := bar g.val *ᵥ v
theorem mem_sa_of {g : GLw w N} {S : Submodule (kk w) (ResidueVector₃ w N)} {v : ResidueVector₃ w N} (h : v ∈ S) : va g v ∈ sa g S :=
  Submodule.mem_map_of_mem h
theorem va_mul_apply {g h : GLw w N} (hg : g ∈ KOs w N) (hh : h ∈ KOs w N) (v : ResidueVector₃ w N) : va (g * h) v = va g (va h v) := by
  simp [va, Units.val_mul, bar_mul (K_int hg) (K_int hh), Matrix.mulVec_mulVec]
theorem va_inv_va {g : GLw w N} (hg : g ∈ KOs w N) (v : ResidueVector₃ w N) : va g⁻¹ (va g v) = v := by
  rw [← va_mul_apply (inv_mem hg) hg, inv_mul_cancel]; simp [va, Units.val_one, bar_one]
theorem va_va_inv {g : GLw w N} (hg : g ∈ KOs w N) (v : ResidueVector₃ w N) : va g (va g⁻¹ v) = v := by
  rw [← va_mul_apply hg (inv_mem hg), mul_inv_cancel]; simp [va, Units.val_one, bar_one]
theorem mem_sa {g : GLw w N} (hg : g ∈ KOs w N) {S : Submodule (kk w) (ResidueVector₃ w N)} {v : ResidueVector₃ w N} :
    v ∈ sa g S ↔ va g⁻¹ v ∈ S := by
  constructor
  · intro h
    have := mem_sa_of (g := g⁻¹) h
    rwa [sa_inv hg] at this
  · intro h
    have := mem_sa_of (g := g) h
    rwa [va_va_inv hg] at this

def StandardFlagSubspace₃ (i : ℕ) : Submodule (kk w) (ResidueVector₃ w N) where
  carrier := {s | ∀ j : Fin N, i ≤ j.val → s j = 0}
  add_mem' := fun ha hb j h => by simp [ha j h, hb j h]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c s hs j h => by simp [hs j h]
theorem mem_standardFlagSubspace {i : ℕ} {s : ResidueVector₃ w N} : s ∈ StandardFlagSubspace₃ (w := w) i ↔ ∀ j : Fin N, i ≤ j.val → s j = 0 := Iff.rfl
theorem finrank_standardFlagSubspace {i : ℕ} (hi : i ≤ N) : Module.finrank (kk w) (StandardFlagSubspace₃ (w := w) (N := N) i) = i := by
  let π : ResidueVector₃ w N →ₗ[kk w] ({j : Fin N // i ≤ j.val} → kk w) :=
    LinearMap.pi fun j => LinearMap.proj j.1
  have hk : LinearMap.ker π = StandardFlagSubspace₃ i := by
    ext s
    simp only [LinearMap.mem_ker, mem_standardFlagSubspace, funext_iff, π, LinearMap.pi_apply, LinearMap.proj_apply,
      Pi.zero_apply, Subtype.forall]
  have hs : Function.Surjective π := fun f => by
    refine ⟨fun j => if h : i ≤ j.val then f ⟨j, h⟩ else 0, funext fun j => ?_⟩
    simp [π, j.2]
  have := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.2 hs, finrank_top, hk, Module.finrank_fin_fun, Module.finrank_pi] at this
  have hc : Fintype.card {j : Fin N // i ≤ j.val} = N - i := by
    rw [← Fintype.card_fin (N - i)]
    refine (Fintype.card_of_bijective (f := fun x : Fin (N - i) =>
      (⟨⟨i + x.val, by have := x.2; omega⟩, Nat.le_add_right _ _⟩ : {j : Fin N // i ≤ j.val})) ⟨?_, ?_⟩).symm
    · intro x y e
      have := congrArg (fun z : {j : Fin N // i ≤ j.val} => z.1.val) e
      simp only at this
      exact Fin.ext (by omega)
    · rintro ⟨j, hj⟩
      exact ⟨⟨j.val - i, by have := j.2; omega⟩, Subtype.ext (Fin.ext (by simp; omega))⟩
  omega
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
theorem lt1 {x : Ew E w} : Valued.v x < 1 ↔ Valued.v x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h : x = 0
  · simp [h]
  have h' : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 h
  have e := WithZero.exp_log h'
  rw [← e, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]
  omega
theorem valuation_uniformizer_zpow_neg (a : ℤ) : Valued.v (((CC.pw w) ^ (-a) : (Ew E w)ˣ) : Ew E w) = WithZero.exp a := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, CC.valuation_uniformizer₃, ← WithZero.exp_zsmul]
  simp
def UniformizerDiagonal₂ (a : Fin N → ℤ) : GLw w N := SymplecticTransfer.dg fun j => (CC.pw w) ^ (-(a j))
theorem uniformizerDiagonal_val (a : Fin N → ℤ) : (UniformizerDiagonal₂ a : GLw w N).val = diagonal fun j => (((CC.pw w) ^ (-(a j)) : (Ew E w)ˣ) : Ew E w) := rfl
theorem Dl_add_eq_mul (a b : Fin N → ℤ) : (UniformizerDiagonal₂ (a + b) : GLw w N) = UniformizerDiagonal₂ a * UniformizerDiagonal₂ b := by
  refine Units.ext ?_
  rw [Units.val_mul, uniformizerDiagonal_val, uniformizerDiagonal_val, uniformizerDiagonal_val, diagonal_mul_diagonal]
  congr 1; funext i
  rw [← Units.val_mul, ← _root_.zpow_add, Pi.add_apply, neg_add]
theorem Dl_zero_eq_one : (UniformizerDiagonal₂ 0 : GLw w N) = 1 := Units.ext (by rw [uniformizerDiagonal_val]; simp)
theorem Dl_neg_eq_inv (a : Fin N → ℤ) : (UniformizerDiagonal₂ (-a) : GLw w N) = (UniformizerDiagonal₂ a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← Dl_add_eq_mul]; simp [Dl_zero_eq_one])
theorem conj_val (a b : Fin N → ℤ) (p : GLw w N) (i j : Fin N) :
    ((UniformizerDiagonal₂ a)⁻¹ * p * UniformizerDiagonal₂ b : GLw w N).val i j =
      (((CC.pw w) ^ (a i) : (Ew E w)ˣ) : Ew E w) * p.val i j * (((CC.pw w) ^ (-(b j)) : (Ew E w)ˣ) : Ew E w) := by
  rw [← Dl_neg_eq_inv, Units.val_mul, Units.val_mul, uniformizerDiagonal_val, uniformizerDiagonal_val, mul_diagonal, diagonal_mul]
  simp
theorem v_conj (a b : Fin N → ℤ) (p : GLw w N) (i j : Fin N) :
    Valued.v (((UniformizerDiagonal₂ a)⁻¹ * p * UniformizerDiagonal₂ b : GLw w N).val i j) = WithZero.exp (b j - a i) * Valued.v (p.val i j) := by
  rw [conj_val, map_mul, map_mul, valuation_uniformizer_zpow_neg]
  have := valuation_uniformizer_zpow_neg (w := w) (-(a i))
  rw [neg_neg] at this
  rw [this, mul_right_comm, ← WithZero.exp_add]
  congr 2; ring
theorem det_conj (a : Fin N → ℤ) (p : GLw w N) :
    ((UniformizerDiagonal₂ a)⁻¹ * p * UniformizerDiagonal₂ a : GLw w N).val.det = p.val.det := by
  have h : ((UniformizerDiagonal₂ a)⁻¹ : GLw w N).val.det * (UniformizerDiagonal₂ a : GLw w N).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul]; simp
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm, h, one_mul]
theorem conj_K {a : Fin N → ℤ} {p : GLw w N} (hp : p ∈ KOs w N)
    (h : ∀ i j, a i < a j → Valued.v (p.val i j) ≤ WithZero.exp (a i - a j)) :
    (UniformizerDiagonal₂ a)⁻¹ * p * UniformizerDiagonal₂ a ∈ KOs w N := by
  refine mem_K_of (fun i j => ?_) (by rw [det_conj]; exact CC.v_det_K hp)
  rw [v_conj]
  by_cases e : a i < a j
  · calc _ ≤ WithZero.exp (a j - a i) * WithZero.exp (a i - a j) := mul_le_mul_right (h i j e) _
      _ = 1 := by rw [← WithZero.exp_add]; simp
  · calc _ ≤ (1 : WithZero (Multiplicative ℤ)) * 1 := mul_le_mul' (by
          rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega) (K_int hp i j)
      _ = 1 := one_mul _
def PermutationMatrix₂ (σ : Equiv.Perm (Fin N)) : GLw w N :=
  ⟨(1 : LocalMatrix₅ w N).submatrix σ id, (1 : LocalMatrix₅ w N).submatrix id σ, by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, σ.injective.eq_iff], by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id]
    rw [Equiv.sum_comp σ (fun y => (if i = y then (1 : Ew E w) else 0) * (if y = j then 1 else 0))]
    simp⟩
theorem permutationMatrix_val (σ : Equiv.Perm (Fin N)) (i j : Fin N) : (PermutationMatrix₂ σ : GLw w N).val i j = if σ i = j then 1 else 0 := by
  simp [PermutationMatrix₂, Matrix.one_apply]
theorem permMatrix_inv_apply₂ (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    ((PermutationMatrix₂ σ)⁻¹ : GLw w N).val i j = if i = σ j then 1 else 0 := by
  show (1 : LocalMatrix₅ w N).submatrix id σ i j = _
  simp [Matrix.one_apply]
theorem permMatrix_mem_KOs (σ : Equiv.Perm (Fin N)) : (PermutationMatrix₂ σ : GLw w N) ∈ KOs w N := by
  refine CC.mem_integralGL_iff.2 ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [permutationMatrix_val]; split_ifs <;> simp
  · rw [permMatrix_inv_apply₂]; split_ifs <;> simp
theorem permutationMatrix_conj_uniformizerDiagonal (σ : Equiv.Perm (Fin N)) (a : Fin N → ℤ) :
    (PermutationMatrix₂ σ * UniformizerDiagonal₂ a * (PermutationMatrix₂ σ)⁻¹ : GLw w N) = UniformizerDiagonal₂ (a ∘ σ) := by
  refine Units.ext ?_
  ext i j
  rw [Units.val_mul, Units.val_mul, uniformizerDiagonal_val, uniformizerDiagonal_val, Matrix.mul_apply]
  simp only [permMatrix_inv_apply₂, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Matrix.mul_apply]
  simp only [permutationMatrix_val, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Matrix.diagonal_apply, Function.comp, σ.injective.eq_iff]

def om (i : ℕ) : Fin N → ℤ := fun j => if j.val < i then 1 else 0
theorem cond_iff {p : GLw w N} (hp : p ∈ KOs w N) {i : ℕ} :
    sa p (StandardFlagSubspace₃ i) ≤ StandardFlagSubspace₃ i ↔ ∀ a b : Fin N, b.val < i → i ≤ a.val → Valued.v (p.val a b) < 1 := by
  constructor
  · intro h a b hb ha
    have h1 : (Pi.single b 1 : ResidueVector₃ w N) ∈ StandardFlagSubspace₃ i := fun j hj => by
      have : j ≠ b := fun e => by subst e; omega
      simp [this]
    have := h (mem_sa_of (g := p) h1) a ha
    simp only [va, Matrix.mulVec_single_one] at this
    exact (reduction_eq_zero_iff₂ (K_int hp a b)).1 this
  · rintro h _ ⟨s, hs, rfl⟩ a ha
    show (bar p.val *ᵥ s) a = 0
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b.val < i
    · rw [show bar p.val a b = 0 from (reduction_eq_zero_iff₂ (K_int hp a b)).2 (h a b hb ha), zero_mul]
    · rw [hs b (not_lt.1 hb), mul_zero]
theorem eq_of_le {S T : Submodule (kk w) (ResidueVector₃ w N)} (h : S ≤ T)
    (e : Module.finrank (kk w) S = Module.finrank (kk w) T) : S = T :=
  Submodule.eq_of_le_of_finrank_eq h e
theorem exists_equiv (S T : Submodule (kk w) (ResidueVector₃ w N))
    (h : Module.finrank (kk w) S = Module.finrank (kk w) T) :
    ∃ e : ResidueVector₃ w N ≃ₗ[kk w] ResidueVector₃ w N, S.map (e : ResidueVector₃ w N →ₗ[kk w] ResidueVector₃ w N) = T := by
  obtain ⟨S', hS⟩ := S.exists_isCompl
  obtain ⟨T', hT⟩ := T.exists_isCompl
  have h' : Module.finrank (kk w) S' = Module.finrank (kk w) T' := by
    have a := Submodule.finrank_add_eq_of_isCompl hS
    have b := Submodule.finrank_add_eq_of_isCompl hT
    omega
  let e1 := LinearEquiv.ofFinrankEq _ _ h
  let e2 := LinearEquiv.ofFinrankEq _ _ h'
  let e := (Submodule.prodEquivOfIsCompl S S' hS).symm ≪≫ₗ (e1.prodCongr e2) ≪≫ₗ Submodule.prodEquivOfIsCompl T T' hT
  have he : ∀ x : S, e x = e1 x := fun x => by
    simp [e, Submodule.prodEquivOfIsCompl_symm_apply_left]
  refine ⟨e, eq_of_le ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have := he ⟨x, hx⟩
    simp only at this
    show e x ∈ T
    rw [this]; exact (e1 _).2
  · rw [LinearEquiv.finrank_map_eq, h]
theorem exists_kap (S : Submodule (kk w) (ResidueVector₃ w N)) {i : ℕ} (hi : Module.finrank (kk w) S = i) :
    ∃ κ ∈ KOs w N, sa κ (StandardFlagSubspace₃ i) = S := by
  have hN : i ≤ N := by
    rw [← hi]; simpa using S.finrank_le
  obtain ⟨e, he⟩ := exists_equiv (StandardFlagSubspace₃ i) S (by rw [finrank_standardFlagSubspace hN, hi])
  have hd : (LinearMap.toMatrix' (e : ResidueVector₃ w N →ₗ[kk w] ResidueVector₃ w N)).det ≠ 0 := by
    have h1 : LinearMap.toMatrix' (e : ResidueVector₃ w N →ₗ[kk w] ResidueVector₃ w N) * LinearMap.toMatrix' (e.symm : ResidueVector₃ w N →ₗ[kk w] ResidueVector₃ w N) = 1 := by
      rw [← LinearMap.toMatrix'_comp]; simp
    intro h0
    have := congrArg Matrix.det h1
    simp [Matrix.det_mul, h0] at this
  obtain ⟨κ, hκ, hb⟩ := lift _ hd
  refine ⟨κ, hκ, ?_⟩
  rw [sa, hb, Matrix.toLin'_toMatrix']; exact he
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
section gen
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {R V : Type} [Field R] [AddCommGroup V] [Module R V]
theorem hk_eq_sum_representatives (ρ : Γ →* Module.End R V) {φ : Γ → ℤ} (hφ : HFn K φ) {x : V} (hx : x ∈ subgroupFixedVectors K ρ) {ι : Type}
    (I : Finset ι) (f : ι → Γ) (inj : ∀ a ∈ I, ∀ b ∈ I, (f a)⁻¹ * f b ∈ K → a = b)
    (cov : ∀ g, φ g ≠ 0 → ∃ a ∈ I, (f a)⁻¹ * g ∈ K) :
    hk K ρ φ x = ∑ a ∈ I, φ (f a) • ρ (f a) x := by
  have hS : ∀ δ ∉ I.image (fun a => (f a : Γ ⧸ K)), φ δ.out = 0 := fun δ h => by
    by_contra h'
    obtain ⟨a, ha, e⟩ := cov _ h'
    refine h (Finset.mem_image.2 ⟨a, ha, ?_⟩)
    rw [← QuotientGroup.out_eq' δ]
    exact QuotientGroup.eq.2 e
  rw [Hk.hk_apply_eq_sum_of_support_subset φ _ hS x, Finset.sum_image fun a ha b hb e => inj a ha b hb (QuotientGroup.eq.1 e)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := Hk.term hφ hx 1 (f a)
  rwa [one_mul, one_mul] at this
end gen
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
abbrev ResidueSubspace (w : Pl E) (N : ℕ) : Type := Submodule (kk w) (ResidueVector₃ w N)
instance : Finite (ResidueSubspace w N) := Finite.of_injective (fun S : ResidueSubspace w N => (S : Set (ResidueVector₃ w N))) SetLike.coe_injective
instance : Fintype (ResidueSubspace w N) := Fintype.ofFinite _
abbrev rk (S : ResidueSubspace w N) : ℕ := Module.finrank (kk w) S
theorem rk_le (S : ResidueSubspace w N) : rk S ≤ N := by simpa using S.finrank_le
def kp (S : ResidueSubspace w N) : GLw w N := (exists_kap S rfl).choose
theorem kp_mem_KOs (S : ResidueSubspace w N) : kp S ∈ KOs w N := (exists_kap S rfl).choose_spec.1
theorem sa_kp_Ei_rk (S : ResidueSubspace w N) : sa (kp S) (StandardFlagSubspace₃ (rk S)) = S := (exists_kap S rfl).choose_spec.2
def gS (S : ResidueSubspace w N) : GLw w N := kp S * UniformizerDiagonal₂ (om (rk S))
theorem uniformizerDiagonal_conj_mem_integral_of_stabilizes {r : ℕ} {p : GLw w N} (hp : p ∈ KOs w N) (h : sa p (StandardFlagSubspace₃ r) ≤ StandardFlagSubspace₃ r) :
    (UniformizerDiagonal₂ (om r))⁻¹ * p * UniformizerDiagonal₂ (om r) ∈ KOs w N := by
  refine conj_K hp fun i j e => ?_
  have h1 : r ≤ i.val ∧ j.val < r := by
    simp only [om] at e
    split_ifs at e <;> omega
  have h2 : om r i - om r j = (-1 : ℤ) := by
    simp only [om]; rw [if_neg (by omega), if_pos h1.2]; norm_num
  rw [h2]
  exact lt1.1 ((cond_iff hp).1 h i j h1.2 h1.1)
theorem sa_Ei_le_of_conj_mem {r : ℕ} {p : GLw w N} (hp : p ∈ KOs w N) (h : (UniformizerDiagonal₂ (om r))⁻¹ * p * UniformizerDiagonal₂ (om r) ∈ KOs w N) :
    sa p (StandardFlagSubspace₃ r) ≤ StandardFlagSubspace₃ r := by
  refine (cond_iff hp).2 fun a b hb ha => ?_
  have h1 := K_int h a b
  rw [v_conj] at h1
  have h2 : om r b - om r a = (1 : ℤ) := by
    simp only [om]; rw [if_pos hb, if_neg (by omega)]; norm_num
  rw [h2] at h1
  refine lt1.2 ?_
  have h3 := mul_le_mul_right h1 (WithZero.exp (-1 : ℤ))
  rwa [← mul_assoc, ← WithZero.exp_add, show (-1 + 1 : ℤ) = 0 by norm_num, WithZero.exp_zero, one_mul, mul_one] at h3
theorem rk_sa' {g : GLw w N} (hg : g ∈ KOs w N) (S : ResidueSubspace w N) : rk (sa g S) = rk S := rk_sa hg S
theorem sa_self {p : GLw w N} (hp : p ∈ KOs w N) {S : ResidueSubspace w N} (h : sa p S ≤ S) : sa p S = S :=
  eq_of_le h (rk_sa hp S)
theorem gS_coset_equivariant {κ : GLw w N} (hκ : κ ∈ KOs w N) (S : ResidueSubspace w N) : (κ * gS S)⁻¹ * gS (sa κ S) ∈ KOs w N := by
  have hp : (kp S)⁻¹ * κ⁻¹ * kp (sa κ S) ∈ KOs w N :=
    mul_mem (mul_mem (inv_mem (kp_mem_KOs S)) (inv_mem hκ)) (kp_mem_KOs _)
  have h1 : sa ((kp S)⁻¹ * κ⁻¹ * kp (sa κ S)) (StandardFlagSubspace₃ (rk S)) ≤ StandardFlagSubspace₃ (rk S) := by
    rw [sa_mul (mul_mem (inv_mem (kp_mem_KOs S)) (inv_mem hκ)) (kp_mem_KOs _), sa_mul (inv_mem (kp_mem_KOs S)) (inv_mem hκ)]
    have := sa_kp_Ei_rk (sa κ S)
    rw [rk_sa' hκ] at this
    have e2 := sa_inv (kp_mem_KOs S) (StandardFlagSubspace₃ (rk S))
    rw [sa_kp_Ei_rk] at e2
    rw [this, sa_inv hκ]; exact e2.le
  have := uniformizerDiagonal_conj_mem_integral_of_stabilizes hp h1
  have e : (κ * gS S)⁻¹ * gS (sa κ S) = (UniformizerDiagonal₂ (om (rk S)))⁻¹ * ((kp S)⁻¹ * κ⁻¹ * kp (sa κ S)) * UniformizerDiagonal₂ (om (rk S)) := by
    simp only [gS, rk_sa' hκ]; group
  rwa [e]
theorem eq_of_rk_eq_of_gS_inv_mul_gS_mem_KOs {S S' : ResidueSubspace w N} (h : rk S = rk S') (hg : (gS S)⁻¹ * gS S' ∈ KOs w N) : S = S' := by
  have hp : (kp S)⁻¹ * kp S' ∈ KOs w N := mul_mem (inv_mem (kp_mem_KOs S)) (kp_mem_KOs _)
  have e : (gS S)⁻¹ * gS S' = (UniformizerDiagonal₂ (om (rk S)))⁻¹ * ((kp S)⁻¹ * kp S') * UniformizerDiagonal₂ (om (rk S)) := by
    simp only [gS, h]; group
  rw [e] at hg
  have h1 := sa_self hp (sa_Ei_le_of_conj_mem hp hg)
  rw [sa_mul (inv_mem (kp_mem_KOs S)) (kp_mem_KOs _)] at h1
  have h2 := congrArg (sa (kp S)) h1
  rw [sa_inv' (kp_mem_KOs S), sa_kp_Ei_rk, h, sa_kp_Ei_rk] at h2
  exact h2.symm
theorem rank_standardFlagSubspace {r : ℕ} (hr : r ≤ N) : rk (StandardFlagSubspace₃ (w := w) (N := N) r) = r := finrank_standardFlagSubspace hr
theorem dS {κ : GLw w N} (hκ : κ ∈ KOs w N) {r : ℕ} (hr : r ≤ N) :
    (gS (sa κ (StandardFlagSubspace₃ r)))⁻¹ * (κ * UniformizerDiagonal₂ (om r)) ∈ KOs w N := by
  have h0 := sa_kp_Ei_rk (StandardFlagSubspace₃ (w := w) (N := N) r)
  rw [rank_standardFlagSubspace hr] at h0
  have h1 := uniformizerDiagonal_conj_mem_integral_of_stabilizes (kp_mem_KOs (StandardFlagSubspace₃ (w := w) (N := N) r)) h0.le
  have h2 := gS_coset_equivariant hκ (StandardFlagSubspace₃ r)
  have e : (gS (sa κ (StandardFlagSubspace₃ r)))⁻¹ * (κ * UniformizerDiagonal₂ (om r)) =
      ((κ * gS (StandardFlagSubspace₃ r))⁻¹ * gS (sa κ (StandardFlagSubspace₃ r)))⁻¹ * ((UniformizerDiagonal₂ (om r))⁻¹ * kp (StandardFlagSubspace₃ r) * UniformizerDiagonal₂ (om r))⁻¹ := by
    simp only [gS, rank_standardFlagSubspace hr]; group
  rw [e]
  exact mul_mem (inv_mem h2) (inv_mem h1)
section KP
variable [NeZero N]
theorem stabilizes_line_iff_valuation_lt_one {g : GLw w N} (hg : g ∈ KOs w N) :
    sa g (StandardFlagSubspace₃ 1) ≤ StandardFlagSubspace₃ 1 ↔ ∀ i : Fin N, i ≠ 0 → Valued.v (g.val i 0) < 1 := by
  rw [cond_iff hg]
  constructor
  · intro h i hi
    exact h i 0 (by rw [Fin.val_eq_zero_iff.2 rfl]; norm_num) (Nat.one_le_iff_ne_zero.2 fun e => hi (Fin.val_eq_zero_iff.1 e))
  · intro h a b hb ha
    have : b = 0 := Fin.val_eq_zero_iff.1 (by omega)
    subst this
    exact h a fun e => by subst e; rw [Fin.val_eq_zero_iff.2 rfl] at ha; omega
theorem one_le : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
theorem mem_parahoric_iff_stabilizes_line {g : GLw w N} : g ∈ ParahoricTrace₂.KPw w N ↔ g ∈ KOs w N ∧ sa g (StandardFlagSubspace₃ 1) ≤ StandardFlagSubspace₃ 1 := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact ⟨(LocalHeckeLift.mem_kos x).2 hx.1, (stabilizes_line_iff_valuation_lt_one ((LocalHeckeLift.mem_kos x).2 hx.1)).2 hx.2⟩
    | one => exact ⟨one_mem _, by rw [sa_one]⟩
    | mul x y _ _ hx hy =>
      refine ⟨mul_mem hx.1 hy.1, ?_⟩
      rw [sa_mul hx.1 hy.1]
      exact (sa_mono hy.2).trans hx.2
    | inv x _ hx =>
      refine ⟨inv_mem hx.1, ?_⟩
      conv_lhs => rw [← sa_self hx.1 hx.2]
      rw [sa_inv hx.1]
  · rintro ⟨h1, h2⟩
    exact Subgroup.subset_closure ⟨(LocalHeckeLift.mem_kos g).1 h1, (stabilizes_line_iff_valuation_lt_one h1).1 h2⟩
theorem parahoric_le_integral₂ : ParahoricTrace₂.KPw w N ≤ KOs w N := fun _ h => (mem_parahoric_iff_stabilizes_line.1 h).1
theorem parahoric_smul_line_eq {p : GLw w N} (hp : p ∈ ParahoricTrace₂.KPw w N) : sa p (StandardFlagSubspace₃ 1) = StandardFlagSubspace₃ 1 :=
  sa_self (mem_parahoric_iff_stabilizes_line.1 hp).1 (mem_parahoric_iff_stabilizes_line.1 hp).2
end KP
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
abbrev LocalColumnVectors (w : Pl E) (N : ℕ) : Type := Fin N → Ew E w
def TranslatedStandardLattice (g : GLw w N) : AddSubgroup (LocalColumnVectors w N) where
  carrier := {v | ∀ j, Valued.v (((g⁻¹).val *ᵥ v) j) ≤ 1}
  add_mem' := fun {a b} ha hb j => by
    rw [Matrix.mulVec_add]
    exact (Valued.v.map_add _ _).trans (max_le (ha j) (hb j))
  zero_mem' := fun j => by simp
  neg_mem' := fun {a} ha j => by
    rw [Matrix.mulVec_neg, Pi.neg_apply, Valuation.map_neg]; exact ha j
theorem mem_Lt {g : GLw w N} {v : LocalColumnVectors w N} : v ∈ TranslatedStandardLattice g ↔ ∀ j, Valued.v (((g⁻¹).val *ᵥ v) j) ≤ 1 := Iff.rfl
theorem mem_Lt_mul {g h : GLw w N} {v : LocalColumnVectors w N} : v ∈ TranslatedStandardLattice (g * h) ↔ (g⁻¹).val *ᵥ v ∈ TranslatedStandardLattice h := by
  simp only [mem_Lt, _root_.mul_inv_rev, Units.val_mul, Matrix.mulVec_mulVec]
theorem int_mulVec {A : LocalMatrix₅ w N} (hA : IsIntegralLocalMatrix₂ A) {v : LocalColumnVectors w N} (hv : ∀ j, Valued.v (v j) ≤ 1) (j : Fin N) :
    Valued.v ((A *ᵥ v) j) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]; exact mul_le_one' (hA j l) (hv l)
theorem mem_Lt_one {v : LocalColumnVectors w N} : v ∈ TranslatedStandardLattice (1 : GLw w N) ↔ ∀ j, Valued.v (v j) ≤ 1 := by
  simp [mem_Lt]
theorem Lt_K {k : GLw w N} (hk : k ∈ KOs w N) : TranslatedStandardLattice k = TranslatedStandardLattice (1 : GLw w N) := by
  ext v
  rw [mem_Lt_one, mem_Lt]
  constructor
  · intro h j
    have := int_mulVec (K_int hk) h j
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at this
  · exact fun h j => int_mulVec (K_int' hk) h j
theorem lattice_mul_integral₂ (g : GLw w N) {k : GLw w N} (hk : k ∈ KOs w N) : TranslatedStandardLattice (g * k) = TranslatedStandardLattice g := by
  ext v
  rw [mem_Lt_mul, Lt_K hk, mem_Lt_one, mem_Lt]
theorem Lt_inj {g h : GLw w N} (e : TranslatedStandardLattice g = TranslatedStandardLattice h) : g⁻¹ * h ∈ KOs w N := by
  have key : ∀ {g h : GLw w N}, TranslatedStandardLattice g = TranslatedStandardLattice h → IsIntegralLocalMatrix₂ (g⁻¹ * h).val := fun {g h} e i j => by
    have h1 : h.val *ᵥ Pi.single j 1 ∈ TranslatedStandardLattice h := by
      refine mem_Lt.2 fun l => ?_
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      by_cases hl : l = j
      · subst hl; simp
      · simp [hl]
    rw [← e] at h1
    have := mem_Lt.1 h1 i
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, Matrix.mulVec_single_one] at this
  refine CC.mem_integralGL_iff.2 ⟨key e, ?_⟩
  have := key e.symm
  simpa using this
def sc (v : LocalColumnVectors w N) : LocalColumnVectors w N := fun j => (CC.pw w).val * v j
def SubspaceLattice (S : ResidueSubspace w N) : Set (LocalColumnVectors w N) := {v | (∀ j, Valued.v (sc v j) ≤ 1) ∧ (fun j => rd (sc v j)) ∈ S}
theorem mulVec_sc (A : LocalMatrix₅ w N) (v : LocalColumnVectors w N) : A *ᵥ sc v = sc (A *ᵥ v) := by
  have : sc v = (CC.pw w).val • v := rfl
  have h2 : sc (A *ᵥ v) = (CC.pw w).val • (A *ᵥ v) := rfl
  rw [this, h2, Matrix.mulVec_smul]
theorem reduction_mulVec {A : LocalMatrix₅ w N} (hA : IsIntegralLocalMatrix₂ A) {v : LocalColumnVectors w N} (hv : ∀ j, Valued.v (v j) ≤ 1) :
    (fun j => rd ((A *ᵥ v) j)) = bar A *ᵥ (fun j => rd (v j)) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, bar, Matrix.map_apply]
  rw [reduction_sum _ _ fun l _ => by rw [map_mul]; exact mul_le_one' (hA j l) (hv l)]
  exact Finset.sum_congr rfl fun l _ => reduction_mul₃ (hA j l) (hv l)
theorem mem_Box {r : ℕ} {v : LocalColumnVectors w N} : v ∈ TranslatedStandardLattice (UniformizerDiagonal₂ (om r) : GLw w N) ↔
    (∀ j, Valued.v (sc v j) ≤ 1) ∧ (fun j => rd (sc v j)) ∈ StandardFlagSubspace₃ (w := w) (N := N) r := by
  rw [mem_Lt, ← Dl_neg_eq_inv, uniformizerDiagonal_val]
  simp_rw [Matrix.mulVec_diagonal]
  have hv : ∀ j : Fin N, Valued.v (sc v j) = WithZero.exp (-1 : ℤ) * Valued.v (v j) := fun j => by
    simp [sc, CC.valuation_uniformizer₃]
  constructor
  · intro h
    have h1 : ∀ j : Fin N, j.val < r → Valued.v (sc v j) ≤ 1 := fun j hj => by
      have := h j
      simpa [om, hj, sc] using this
    have h2 : ∀ j : Fin N, ¬ j.val < r → Valued.v (v j) ≤ 1 := fun j hj => by
      have := h j
      simpa [om, hj] using this
    have h3 : ∀ j : Fin N, ¬ j.val < r → Valued.v (sc v j) < 1 := fun j hj => by
      refine lt1.2 ?_
      rw [hv]
      exact (mul_le_mul_right (h2 j hj) _).trans (by simp)
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · by_cases e : j.val < r
      · exact h1 j e
      · exact (h3 j e).le
    · exact (reduction_eq_zero_iff₂ (h3 j (by omega)).le).2 (h3 j (by omega))
  · rintro ⟨h1, h2⟩ j
    by_cases e : j.val < r
    · have := h1 j
      simpa [om, e, sc] using this
    · have h3 : Valued.v (sc v j) ≤ WithZero.exp (-1 : ℤ) := lt1.1 ((reduction_eq_zero_iff₂ (h1 j)).1 (h2 j (by omega)))
      rw [hv] at h3
      have h4 := mul_le_mul_right h3 (WithZero.exp (1 : ℤ))
      rw [← mul_assoc, ← WithZero.exp_add] at h4
      simpa [om, e] using h4
theorem mem_subspaceLattice_iff {S : ResidueSubspace w N} {v : LocalColumnVectors w N} : v ∈ TranslatedStandardLattice (gS S) ↔ v ∈ SubspaceLattice S := by
  have hk := kp_mem_KOs S
  rw [gS, mem_Lt_mul, mem_Box, ← mulVec_sc]
  have e : ∀ u : LocalColumnVectors w N, u = (kp S).val *ᵥ ((kp S)⁻¹.val *ᵥ u) := fun u => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, Valued.v (sc v j) ≤ 1 := by
      have := int_mulVec (K_int hk) h1
      rwa [← e] at this
    refine ⟨h3, ?_⟩
    have h4 := mem_sa_of (g := kp S) h2
    rw [sa_kp_Ei_rk, va, ← reduction_mulVec (K_int hk) h1, ← e] at h4
    exact h4
  · rintro ⟨h1, h2⟩
    refine ⟨int_mulVec (K_int' hk) h1, ?_⟩
    rw [reduction_mulVec (K_int' hk) h1]
    rw [← sa_kp_Ei_rk S, mem_sa hk] at h2
    exact h2
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
def SubspacesOfDim (w : Pl E) (N i : ℕ) : Finset (ResidueSubspace w N) := Finset.univ.filter fun S => rk S = i
theorem mem_Sq {i : ℕ} {S : ResidueSubspace w N} : S ∈ SubspacesOfDim w N i ↔ rk S = i := by simp [SubspacesOfDim]
instance : Fintype (kk w) := Fintype.ofFinite _
theorem card_sub (S : ResidueSubspace w N) : Nat.card S = qw w ^ rk S := by
  rw [Module.natCard_eq_pow_finrank (K := kk w), card_k]
theorem card_lines (S : ResidueSubspace w N) :
    ((SubspacesOfDim w N 1).filter (· ≤ S)).card = ∑ i ∈ Finset.range (rk S), qw w ^ i := by
  have h := Projectivization.card_of_finrank (kk w) S (n := rk S) rfl
  rw [Nat.card_congr (Projectivization.equivSubmodule (kk w) S), card_k] at h
  rw [← h, ← Nat.card_eq_finsetCard]
  have hf : ∀ H : {H : Submodule (kk w) S // Module.finrank (kk w) H = 1},
      H.1.map S.subtype ∈ (SubspacesOfDim w N 1).filter (· ≤ S) := fun H => by
    refine Finset.mem_filter.2 ⟨mem_Sq.2 ?_, Submodule.map_subtype_le _ _⟩
    rw [rk, Submodule.finrank_map_subtype_eq]; exact H.2
  refine (Nat.card_eq_of_bijective (fun H => ⟨H.1.map S.subtype, hf H⟩) ⟨?_, ?_⟩).symm
  · intro H H' e
    exact Subtype.ext (Submodule.map_injective_of_injective S.injective_subtype (congrArg (·.1) e))
  · rintro ⟨l, hl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
    have e : (l.comap S.subtype).map S.subtype = l := by
      rw [Submodule.map_comap_subtype]; exact inf_eq_right.2 h2
    refine ⟨⟨l.comap S.subtype, ?_⟩, Subtype.ext e⟩
    rw [← Submodule.finrank_map_subtype_eq, e]; exact mem_Sq.1 h1
variable [NeZero N]
def Hh : ResidueSubspace w N := LinearMap.ker (LinearMap.proj 0)
theorem mem_coordinateHyperplane {s : ResidueVector₃ w N} : s ∈ Hh (w := w) (N := N) ↔ s 0 = 0 := by simp [Hh]
def e0 : ResidueVector₃ w N := Pi.single 0 1
theorem e0_zero : (e0 : ResidueVector₃ w N) 0 = 1 := by simp [e0]
theorem val_ne {j : Fin N} : 1 ≤ j.val ↔ j ≠ 0 := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, ne_eq, Fin.val_eq_zero_iff]
theorem mem_E1 {s : ResidueVector₃ w N} : s ∈ StandardFlagSubspace₃ (w := w) (N := N) 1 ↔ ∀ j, j ≠ 0 → s j = 0 :=
  forall_congr' fun j => by rw [val_ne]
theorem e0_mem : (e0 : ResidueVector₃ w N) ∈ StandardFlagSubspace₃ 1 := mem_E1.2 fun j hj => by simp [e0, hj]
theorem E1_eq {s : ResidueVector₃ w N} (h : s ∈ StandardFlagSubspace₃ (w := w) (N := N) 1) : s = s 0 • e0 := by
  funext j
  by_cases e : j = 0
  · subst e; simp [e0]
  · simp [e0, e, mem_E1.1 h j e]
theorem standardFlagSubspace_inf_coordinateHyperplane : StandardFlagSubspace₃ (w := w) (N := N) 1 ⊓ Hh = ⊥ := by
  rw [eq_bot_iff]
  rintro s ⟨h1, h2⟩
  have := E1_eq h1
  rw [mem_coordinateHyperplane.1 h2, zero_smul] at this
  exact this
theorem coordinateHyperplane_sup_standardFlagSubspace : Hh ⊔ StandardFlagSubspace₃ (w := w) (N := N) 1 = ⊤ := by
  rw [eq_top_iff]
  intro s _
  have h1 : s - s 0 • e0 ∈ Hh (w := w) (N := N) := mem_coordinateHyperplane.2 (by simp [e0])
  have := Submodule.add_mem_sup h1 (Submodule.smul_mem _ (s 0) e0_mem)
  simpa using this
theorem rk_E1 : rk (StandardFlagSubspace₃ (w := w) (N := N) 1) = 1 := finrank_standardFlagSubspace (Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
theorem rk_sup {S : ResidueSubspace w N} (h : S ≤ Hh) : rk (S ⊔ StandardFlagSubspace₃ 1) = rk S + 1 := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq S (StandardFlagSubspace₃ (w := w) (N := N) 1)
  have : S ⊓ StandardFlagSubspace₃ 1 = ⊥ := by
    rw [eq_bot_iff, ← standardFlagSubspace_inf_coordinateHyperplane, inf_comm]
    exact inf_le_inf_left _ h
  rw [this, finrank_bot, add_zero] at e
  have h1 := rk_E1 (w := w) (N := N)
  simp only [rk] at *
  omega
theorem inf_of_sup {S : ResidueSubspace w N} (h : S ≤ Hh) : (S ⊔ StandardFlagSubspace₃ 1) ⊓ Hh = S := by
  rw [sup_inf_assoc_of_le _ h, standardFlagSubspace_inf_coordinateHyperplane, sup_bot_eq]
theorem sup_of_inf {S : ResidueSubspace w N} (h : StandardFlagSubspace₃ 1 ≤ S) : (S ⊓ Hh) ⊔ StandardFlagSubspace₃ 1 = S := by
  rw [inf_sup_assoc_of_le _ h, coordinateHyperplane_sup_standardFlagSubspace, inf_top_eq]
theorem rank_coordinateHyperplane : rk (Hh (w := w) (N := N)) + 1 = N := by
  rw [← rk_sup le_rfl, coordinateHyperplane_sup_standardFlagSubspace, rk, finrank_top, Module.finrank_fin_fun]
def AffineHyperplaneVectors (w : Pl E) (N : ℕ) [NeZero N] : Finset (ResidueVector₃ w N) := Finset.univ.filter fun v => v 0 = 1
theorem cnt_zero {S : ResidueSubspace w N} (h : S ≤ Hh) : ((AffineHyperplaneVectors w N).filter (· ∈ S)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv hS
  have := mem_coordinateHyperplane.1 (h hS)
  rw [(Finset.mem_filter.1 hv).2] at this
  exact one_ne_zero this
theorem cnt_pos {S : ResidueSubspace w N} (h : ¬ S ≤ Hh) : ((AffineHyperplaneVectors w N).filter (· ∈ S)).card = qw w ^ (rk S - 1) := by
  obtain ⟨s, hs, hs0⟩ := SetLike.not_le_iff_exists.1 h
  have hs0' : s 0 ≠ 0 := fun e => hs0 (mem_coordinateHyperplane.2 e)
  set s1 := (s 0)⁻¹ • s with hs1
  have m1 : s1 ∈ S := S.smul_mem _ hs
  have z1 : s1 0 = 1 := by simp [hs1, hs0']
  have hr : rk (S ⊓ Hh) = rk S - 1 := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq S (Hh (w := w) (N := N))
    have : S ⊔ Hh = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have h1 : x - x 0 • s1 ∈ Hh (w := w) (N := N) := mem_coordinateHyperplane.2 (by simp [z1])
      have := Submodule.add_mem_sup (S.smul_mem (x 0) m1) h1
      simpa using this
    rw [this, finrank_top, Module.finrank_fin_fun] at e
    have h1 := rank_coordinateHyperplane (w := w) (N := N)
    simp only [rk] at *
    omega
  rw [← hr, ← card_sub, ← Nat.card_eq_finsetCard]
  have hf : ∀ y : ↥(S ⊓ Hh), y.1 + s1 ∈ (AffineHyperplaneVectors w N).filter (· ∈ S) := fun y => by
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, S.add_mem y.2.1 m1⟩
    simp [mem_coordinateHyperplane.1 y.2.2, z1]
  refine (Nat.card_eq_of_bijective (fun y => ⟨y.1 + s1, hf y⟩) ⟨?_, ?_⟩).symm
  · intro y y' e
    exact Subtype.ext (add_right_cancel (congrArg (·.1) e))
  · rintro ⟨v, hv⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    have h3 := (Finset.mem_filter.1 h1).2
    exact ⟨⟨v - s1, S.sub_mem h2 m1, mem_coordinateHyperplane.2 (by simp [h3, z1])⟩, Subtype.ext (by simp)⟩
def tt : GLw w N := UniformizerDiagonal₂ (om 1)
theorem tt_inv_mulVec (v : LocalColumnVectors w N) (j : Fin N) :
    (((tt : GLw w N)⁻¹).val *ᵥ v) j = if j = 0 then (CC.pw w).val * v j else v j := by
  rw [tt, ← Dl_neg_eq_inv, uniformizerDiagonal_val, Matrix.mulVec_diagonal]
  by_cases e : j = 0
  · subst e; simp [om]
  · have : ¬ j.val < 1 := by have := val_ne.2 e; omega
    simp [om, e, this]
theorem lattice_mul_eq_subspaceLattice_sup_line {S : ResidueSubspace w N} (h : S ≤ Hh) : TranslatedStandardLattice (tt * gS S) = TranslatedStandardLattice (gS (S ⊔ StandardFlagSubspace₃ 1)) := by
  ext v
  rw [mem_Lt_mul, mem_subspaceLattice_iff, mem_subspaceLattice_iff]
  set u := ((tt : GLw w N)⁻¹).val *ᵥ v with hu
  have hu0 : sc u 0 = (CC.pw w).val * sc v 0 := by
    show (CC.pw w).val * u 0 = (CC.pw w).val * ((CC.pw w).val * v 0)
    rw [hu, tt_inv_mulVec, if_pos rfl]
  have huj : ∀ j, j ≠ 0 → sc u j = sc v j := fun j e => by
    show (CC.pw w).val * u j = (CC.pw w).val * v j
    rw [hu, tt_inv_mulVec, if_neg e]
  have key : Valued.v (sc u 0) < 1 ↔ Valued.v (sc v 0) ≤ 1 := by
    rw [hu0, lt1, map_mul, CC.valuation_uniformizer₃]
    constructor
    · intro h1
      have h2 := mul_le_mul_right h1 (WithZero.exp (1 : ℤ))
      rwa [← mul_assoc, ← WithZero.exp_add, show (1 + -1 : ℤ) = 0 by norm_num, WithZero.exp_zero, one_mul] at h2
    · exact fun h1 => mul_le_of_le_one_right' h1
  constructor
  · rintro ⟨h1, h2⟩
    have z : Valued.v (sc u 0) < 1 := (reduction_eq_zero_iff₂ (h1 0)).1 (mem_coordinateHyperplane.1 (h h2))
    have hv : ∀ j, Valued.v (sc v j) ≤ 1 := fun j => by
      by_cases e : j = 0
      · subst e; exact key.1 z
      · rw [← huj j e]; exact h1 j
    refine ⟨hv, ?_⟩
    have e : (fun j => rd (sc v j)) = (fun j => rd (sc u j)) + rd (sc v 0) • (e0 : ResidueVector₃ w N) := by
      funext j
      by_cases e : j = 0
      · subst e; simp [(reduction_eq_zero_iff₂ (h1 0)).2 z, e0]
      · simp [huj j e, e0, e]
    rw [e]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h2) (Submodule.mem_sup_right (Submodule.smul_mem _ _ e0_mem))
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 h2
    have z := key.2 (h1 0)
    have hu' : ∀ j, Valued.v (sc u j) ≤ 1 := fun j => by
      by_cases e : j = 0
      · subst e; exact z.le
      · rw [huj j e]; exact h1 j
    refine ⟨hu', ?_⟩
    have e' : (fun j => rd (sc u j)) = a := by
      funext j
      by_cases e2 : j = 0
      · subst e2
        show rd (sc u 0) = a 0
        rw [(reduction_eq_zero_iff₂ (hu' 0)).2 z, mem_coordinateHyperplane.1 (h ha)]
      · have := congrFun e j
        simp only [Pi.add_apply, mem_E1.1 hb j e2, add_zero] at this
        show rd (sc u j) = a j
        rw [huj j e2, this]
    rw [e']; exact ha
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
def FirstColumnNilpotent (c : LocalColumnVectors w N) : LocalMatrix₅ w N := fun i j => if j = 0 ∧ i ≠ 0 then c i else 0
theorem firstColumnNilpotent_mul_apply (c : LocalColumnVectors w N) (M : LocalMatrix₅ w N) (i j : Fin N) : (FirstColumnNilpotent c * M) i j = if i ≠ 0 then c i * M 0 j else 0 := by
  rw [Matrix.mul_apply]
  by_cases e : i = 0
  · simp [FirstColumnNilpotent, e]
  · simp [FirstColumnNilpotent, e]
theorem Bm_mul_Bm_eq_zero (c c' : LocalColumnVectors w N) : FirstColumnNilpotent c * FirstColumnNilpotent c' = 0 := by
  ext i j
  rw [firstColumnNilpotent_mul_apply]
  simp [FirstColumnNilpotent]
theorem firstColumnNilpotent_add (c c' : LocalColumnVectors w N) : FirstColumnNilpotent (c + c') = FirstColumnNilpotent c + FirstColumnNilpotent c' := by
  ext i j
  simp only [FirstColumnNilpotent, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> simp
theorem Bm_zero_eq_zero : FirstColumnNilpotent (0 : LocalColumnVectors w N) = 0 := by
  ext i j; simp [FirstColumnNilpotent]
theorem Lm_mul (c c' : LocalColumnVectors w N) : (1 + FirstColumnNilpotent c) * (1 + FirstColumnNilpotent c') = 1 + FirstColumnNilpotent (c + c') := by
  rw [add_mul, mul_add, mul_add, Bm_mul_Bm_eq_zero, firstColumnNilpotent_add, one_mul, one_mul, mul_one, add_zero]; abel
def FirstColumnUnipotent (c : LocalColumnVectors w N) : GLw w N :=
  ⟨1 + FirstColumnNilpotent c, 1 + FirstColumnNilpotent (-c), by rw [Lm_mul]; simp [Bm_zero_eq_zero], by rw [Lm_mul]; simp [Bm_zero_eq_zero]⟩
theorem Ln_val_apply (c : LocalColumnVectors w N) (i j : Fin N) :
    (FirstColumnUnipotent c : GLw w N).val i j = (if i = j then 1 else 0) + if j = 0 ∧ i ≠ 0 then c i else 0 := by
  show (1 + FirstColumnNilpotent c) i j = _
  rw [Matrix.add_apply, Matrix.one_apply]; rfl
theorem Ln_mul_Ln_eq_Ln_add (c c' : LocalColumnVectors w N) : (FirstColumnUnipotent c * FirstColumnUnipotent c' : GLw w N) = FirstColumnUnipotent (c + c') := Units.ext (Lm_mul c c')
theorem Ln_inv_eq_Ln_neg (c : LocalColumnVectors w N) : (FirstColumnUnipotent c : GLw w N)⁻¹ = FirstColumnUnipotent (-c) :=
  inv_eq_of_mul_eq_one_right (by rw [Ln_mul_Ln_eq_Ln_add]; exact Units.ext (by show 1 + FirstColumnNilpotent _ = 1; simp [Bm_zero_eq_zero]))
theorem Ln_mem_KOs_of_valuation_le_one {c : LocalColumnVectors w N} (h : ∀ i, Valued.v (c i) ≤ 1) : FirstColumnUnipotent c ∈ KOs w N := by
  have key : ∀ {c : LocalColumnVectors w N}, (∀ i, Valued.v (c i) ≤ 1) → IsIntegralLocalMatrix₂ (FirstColumnUnipotent c : GLw w N).val := fun {c} h i j => by
    rw [Ln_val_apply]
    refine (Valued.v.map_add _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · split_ifs
      · exact h i
      · simp
  exact CC.mem_integralGL_iff.2 ⟨key h, by rw [Ln_inv_eq_Ln_neg]; exact key fun i => by simpa using h i⟩
theorem om1 (i : Fin N) : (om 1 i : ℤ) = if i = 0 then 1 else 0 := by
  by_cases e : i = 0
  · subst e; simp [om]
  · have : ¬ i.val < 1 := by have := val_ne.2 e; omega
    simp [om, e, this]
theorem tt_inv_mul_Ln_sc_mul_tt (c : LocalColumnVectors w N) : (tt⁻¹ * FirstColumnUnipotent (sc c) * tt : GLw w N) = FirstColumnUnipotent c := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [tt, conj_val, om1, om1, Ln_val_apply, Ln_val_apply]
  have h0 : (CC.pw w).val ≠ 0 := (CC.pw w).ne_zero
  by_cases ei : i = 0 <;> by_cases ej : j = 0
  · subst ei; subst ej; simp [h0]
  · subst ei; simp [Ne.symm ej]
  · subst ej
    have a1 : (if i = 0 then (1 : ℤ) else 0) = 0 := if_neg ei
    have a2 : (if (0 : Fin N) = 0 then (1 : ℤ) else 0) = 1 := if_pos rfl
    have a3 : (if i = 0 then (1 : Ew E w) else 0) = 0 := if_neg ei
    have a4 : (if (0 : Fin N) = 0 ∧ i ≠ 0 then sc c i else 0) = sc c i := if_pos ⟨rfl, ei⟩
    have a5 : (if (0 : Fin N) = 0 ∧ i ≠ 0 then c i else 0) = c i := if_pos ⟨rfl, ei⟩
    rw [a1, a2, a3, a4, a5, zpow_zero, Units.val_one, one_mul, zero_add, zero_add]
    show (CC.pw w).val * c i * _ = c i
    rw [_root_.zpow_neg, zpow_one, mul_comm (CC.pw w).val, mul_assoc, Units.mul_inv, mul_one]
  · by_cases e : i = j <;> simp [ei, ej, e]
def lv (v : ResidueVector₃ w N) : LocalColumnVectors w N := fun j => (exists_integral_reduction_eq (v j)).choose
theorem valuation_liftVector_le_one (v : ResidueVector₃ w N) (j : Fin N) : Valued.v (lv v j) ≤ 1 := (exists_integral_reduction_eq (v j)).choose_spec.1
theorem rd_lv_apply (v : ResidueVector₃ w N) (j : Fin N) : rd (lv v j) = v j := (exists_integral_reduction_eq (v j)).choose_spec.2
def nu (v : ResidueVector₃ w N) : GLw w N := FirstColumnUnipotent (lv v)
def nb (v : ResidueVector₃ w N) : GLw w N := FirstColumnUnipotent (sc (lv v))
theorem nu_K (v : ResidueVector₃ w N) : nu v ∈ KOs w N := Ln_mem_KOs_of_valuation_le_one (valuation_liftVector_le_one v)
theorem nb_mul_tt_eq_tt_mul_nu (v : ResidueVector₃ w N) : nb v * tt = tt * nu v := by
  rw [nu, ← tt_inv_mul_Ln_sc_mul_tt (lv v), nb]; group
theorem v_sc {x : Ew E w} (h : Valued.v x ≤ 1) : Valued.v ((CC.pw w).val * x) < 1 := by
  rw [map_mul, CC.valuation_uniformizer₃]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' h) (by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
theorem nb_mem_KPw (v : ResidueVector₃ w N) : nb v ∈ ParahoricTrace₂.KPw w N := by
  have hK : nb v ∈ KOs w N := Ln_mem_KOs_of_valuation_le_one fun i => (v_sc (valuation_liftVector_le_one v i)).le
  refine mem_parahoric_iff_stabilizes_line.2 ⟨hK, (stabilizes_line_iff_valuation_lt_one hK).2 fun i hi => ?_⟩
  rw [nb, Ln_val_apply]
  simp only [hi, Ne.symm hi, if_false, zero_add, ne_eq, not_false_eq_true, and_self, if_true]
  exact v_sc (valuation_liftVector_le_one v i)
theorem va_nu_e0_of_apply_zero_eq_one {v : ResidueVector₃ w N} (h : v 0 = 1) : va (nu v) e0 = v := by
  funext i
  simp only [va, e0, Matrix.mulVec_single_one]
  show rd ((FirstColumnUnipotent (lv v) : GLw w N).val i 0) = v i
  rw [Ln_val_apply]
  by_cases e : i = 0
  · subst e; simp [reduction_one₂, h]
  · simp [e, rd_lv_apply]
theorem first_row_col_eq_zero_of_mem_Mw {g : GLw w N} (h : g ∈ ParahoricTrace₂.Mw w N) : ∀ i : Fin N, i ≠ 0 → g.val i 0 = 0 ∧ g.val 0 i = 0 := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact fun i hi => by simp [Matrix.one_apply, hi, Ne.symm hi]
  | mul x y _ _ hx hy =>
    intro i hi
    simp only [Units.val_mul, Matrix.mul_apply]
    refine ⟨Finset.sum_eq_zero fun l _ => ?_, Finset.sum_eq_zero fun l _ => ?_⟩
    · by_cases e : l = 0
      · subst e; rw [(hx i hi).1, zero_mul]
      · rw [(hy l e).1, mul_zero]
    · by_cases e : l = 0
      · subst e; rw [(hy i hi).2, mul_zero]
      · rw [(hx l e).2, zero_mul]
  | inv x _ hx =>
    intro i hi
    have s1 : ∀ M : LocalMatrix₅ w N, ∀ j, (x.val * M) 0 j = x.val 0 0 * M 0 j := fun M j => by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_single 0 (fun l _ e => by rw [(hx l e).2, zero_mul]) (by simp)
    have s2 : ∀ M : LocalMatrix₅ w N, ∀ j, (M * x.val) j 0 = M j 0 * x.val 0 0 := fun M j => by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_single 0 (fun l _ e => by rw [(hx l e).1, mul_zero]) (by simp)
    have a1 : x.val * (x⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have a2 : (x⁻¹).val * x.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h0 : x.val 0 0 ≠ 0 := fun e => by
      have := s1 (x⁻¹).val 0
      rw [a1, e] at this
      simp at this
    constructor
    · have := s2 (x⁻¹).val i
      rw [a2, Matrix.one_apply_ne hi] at this
      exact (mul_eq_zero.1 this.symm).resolve_right h0
    · have := s1 (x⁻¹).val i
      rw [a1, Matrix.one_apply_ne (Ne.symm hi)] at this
      exact (mul_eq_zero.1 this.symm).resolve_left h0
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
theorem tt_val (i j : Fin N) : (tt : GLw w N).val i j =
    if i = j then (((CC.pw w) ^ (-(om 1 i)) : (Ew E w)ˣ) : Ew E w) else 0 := by
  rw [tt, uniformizerDiagonal_val, Matrix.diagonal_apply]
theorem tt_U : ParahoricTrace₂.IsDiagFirstEntryValuation w N 1 tt := by
  refine ⟨Subgroup.subset_closure fun i hi => ?_, ?_, fun i j hi hj => ?_⟩
  · simp [tt_val, hi, Ne.symm hi]
  · rw [tt_val, if_pos rfl, valuation_uniformizer_zpow_neg, om1, if_pos rfl]; rfl
  · rw [tt_val, om1, if_neg hi]
    by_cases e : i = j <;> simp [e]
def ParahoricDoubleCoset (w : Pl E) (N : ℕ) [NeZero N] : Set (GLw w N) :=
  {g | ∃ a ∈ ParahoricTrace₂.KPw w N, ∃ b ∈ ParahoricTrace₂.KPw w N, ∃ t, ParahoricTrace₂.IsDiagFirstEntryValuation w N 1 t ∧ g = a * t * b}
theorem Uf_eq_one_of_mem_US {g : GLw w N} (h : g ∈ ParahoricDoubleCoset w N) : ParahoricTrace₂.ParahoricDoubleCosetIndicator w N g = 1 := Set.indicator_of_mem h _
theorem Uf_eq_zero_of_notMem_US {g : GLw w N} (h : g ∉ ParahoricDoubleCoset w N) : ParahoricTrace₂.ParahoricDoubleCosetIndicator w N g = 0 := Set.indicator_of_notMem h _
theorem U_y {t : GLw w N} (ht : ParahoricTrace₂.IsDiagFirstEntryValuation w N 1 t) : tt⁻¹ * t ∈ ParahoricTrace₂.KPw w N := by
  obtain ⟨h1, h2, h3⟩ := ht
  have hb := first_row_col_eq_zero_of_mem_Mw h1
  set d : Fin N → Ew E w := fun j => if j = 0 then (CC.pw w).val * t.val 0 0 else 1 with hd
  have hv : ∀ j, Valued.v (d j) = 1 := fun j => by
    by_cases e : j = 0
    · simp only [hd, e, if_true, map_mul, CC.valuation_uniformizer₃, h2]
      rw [← WithZero.exp_add]; simp
    · simp [hd, e]
  have hval : (tt⁻¹ * t : GLw w N).val = diagonal d := by
    have e0 : (tt⁻¹ * t : GLw w N) = (UniformizerDiagonal₂ (om 1))⁻¹ * t * UniformizerDiagonal₂ 0 := by rw [Dl_zero_eq_one, mul_one]; rfl
    refine Matrix.ext fun i j => ?_
    rw [e0, conj_val, Matrix.diagonal_apply, om1]
    by_cases ei : i = 0 <;> by_cases ej : j = 0
    · subst ei; subst ej; simp [hd]
    · subst ei; simp [(hb j ej).2, Ne.symm ej]
    · subst ej; simp [(hb i ei).1, ei]
    · rw [h3 i j ei ej]
      by_cases e : i = j <;> simp [ei, hd, e, ej]
  have hK : tt⁻¹ * t ∈ KOs w N := by
    refine mem_K_of (fun i j => ?_) ?_
    · rw [hval, Matrix.diagonal_apply]
      split_ifs
      · exact (hv i).le
      · simp
    · rw [hval, Matrix.det_diagonal, map_prod]
      exact Finset.prod_eq_one fun j _ => hv j
  refine mem_parahoric_iff_stabilizes_line.2 ⟨hK, (stabilizes_line_iff_valuation_lt_one hK).2 fun i hi => ?_⟩
  rw [hval, Matrix.diagonal_apply_ne _ hi]
  simp
theorem U_a {a : GLw w N} (ha : a ∈ ParahoricTrace₂.KPw w N) : Valued.v (a.val 0 0) = 1 := by
  have hK := (mem_parahoric_iff_stabilizes_line.1 ha).1
  have hc := (stabilizes_line_iff_valuation_lt_one hK).1 (mem_parahoric_iff_stabilizes_line.1 ha).2
  refine le_antisymm (K_int hK 0 0) (not_lt.1 fun h => ?_)
  have e : ((a⁻¹).val * a.val) 0 0 = 1 := by rw [← Units.val_mul, inv_mul_cancel]; simp
  rw [Matrix.mul_apply] at e
  have : Valued.v (∑ l, (a⁻¹).val 0 l * a.val l 0) < 1 := Valuation.map_sum_lt _ one_ne_zero fun l _ => by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' (K_int' hK 0 l)) ?_
    by_cases el : l = 0
    · subst el; exact h
    · exact hc l el
  rw [e] at this
  simp at this
theorem Ln_mul_val_apply_of_ne_zero (c : LocalColumnVectors w N) (M : GLw w N) (i j : Fin N) (hi : i ≠ 0) :
    (FirstColumnUnipotent c * M : GLw w N).val i j = M.val i j + c i * M.val 0 j := by
  show ((1 + FirstColumnNilpotent c) * M.val) i j = _
  rw [add_mul, one_mul, Matrix.add_apply, firstColumnNilpotent_mul_apply, if_pos hi]
theorem exp_m2 : (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) * WithZero.exp (-1 : ℤ) = WithZero.exp (-2 : ℤ) := by
  rw [← WithZero.exp_add]; norm_num
theorem U_cov {g : GLw w N} (hg : g ∈ ParahoricDoubleCoset w N) : ∃ v ∈ AffineHyperplaneVectors w N, (nb v * tt)⁻¹ * g ∈ ParahoricTrace₂.KPw w N := by
  obtain ⟨a, ha, b, hb, t, ht, rfl⟩ := hg
  have hy := U_y ht
  have hK := (mem_parahoric_iff_stabilizes_line.1 ha).1
  have hc := (stabilizes_line_iff_valuation_lt_one hK).1 (mem_parahoric_iff_stabilizes_line.1 ha).2
  have h00 := U_a ha
  have hu0 : a.val 0 0 ≠ 0 := fun e => by simp [e] at h00
  have hw0 : (CC.pw w).val ≠ 0 := (CC.pw w).ne_zero
  set c : LocalColumnVectors w N := fun i => a.val i 0 * ((CC.pw w).val * a.val 0 0)⁻¹ with hcdef
  have hcv : ∀ i, i ≠ 0 → Valued.v (c i) ≤ 1 := fun i hi => by
    have h1 := lt1.1 (hc i hi)
    simp only [hcdef, map_mul, map_inv₀, CC.valuation_uniformizer₃, h00, mul_one]
    calc _ ≤ WithZero.exp (-1 : ℤ) * (WithZero.exp (-1 : ℤ))⁻¹ := mul_le_mul_left h1 _
      _ = 1 := mul_inv_cancel₀ WithZero.exp_ne_zero
  set v : ResidueVector₃ w N := fun j => if j = 0 then 1 else rd (c j) with hvdef
  have hvA : v ∈ AffineHyperplaneVectors w N := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hvdef]⟩
  have hl : ∀ i, i ≠ 0 → Valued.v (c i - lv v i) < 1 := fun i hi =>
    (reduction_eq_iff_valuation_sub_lt_one (hcv i hi) (valuation_liftVector_le_one v i)).1 (by rw [rd_lv_apply]; simp [hvdef, hi])
  have hA : (nb v)⁻¹ * a ∈ KOs w N := mul_mem (inv_mem (parahoric_le_integral₂ (nb_mem_KPw v))) hK
  have hA0 : ∀ i, i ≠ 0 → Valued.v (((nb v)⁻¹ * a : GLw w N).val i 0) ≤ WithZero.exp (-2 : ℤ) := fun i hi => by
    rw [nb, Ln_inv_eq_Ln_neg, Ln_mul_val_apply_of_ne_zero _ _ _ _ hi]
    have e : a.val i 0 + (-sc (lv v)) i * a.val 0 0 = (CC.pw w).val * a.val 0 0 * (c i - lv v i) := by
      simp only [hcdef, sc, Pi.neg_apply]
      field_simp
      ring
    rw [e, map_mul, map_mul, CC.valuation_uniformizer₃, h00, mul_one, ← exp_m2]
    exact mul_le_mul_right (lt1.1 (hl i hi)) _
  have hm : (WithZero.exp (-2 : ℤ) : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1 : ℤ) := by
    rw [WithZero.exp_le_exp]; omega
  have hY : (UniformizerDiagonal₂ (om 1))⁻¹ * ((nb v)⁻¹ * a) * UniformizerDiagonal₂ (om 1) ∈ KOs w N := by
    refine conj_K hA fun i j e => ?_
    rw [om1, om1] at e ⊢
    by_cases ei : i = 0 <;> by_cases ej : j = 0
    · simp [ei, ej] at e
    · simp [ei, ej] at e
    · subst ej
      rw [if_neg ei, if_pos rfl]
      exact (hA0 i ei).trans hm
    · simp [ei, ej] at e
  have hYP : (UniformizerDiagonal₂ (om 1))⁻¹ * ((nb v)⁻¹ * a) * UniformizerDiagonal₂ (om 1) ∈ ParahoricTrace₂.KPw w N := by
    refine mem_parahoric_iff_stabilizes_line.2 ⟨hY, (stabilizes_line_iff_valuation_lt_one hY).2 fun i hi => ?_⟩
    rw [v_conj, om1, om1, if_pos rfl, if_neg hi]
    refine lt_of_le_of_lt (mul_le_mul_right (hA0 i hi) _) ?_
    rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  refine ⟨v, hvA, ?_⟩
  have e : (nb v * tt)⁻¹ * (a * t * b) =
      ((UniformizerDiagonal₂ (om 1))⁻¹ * ((nb v)⁻¹ * a) * UniformizerDiagonal₂ (om 1)) * (tt⁻¹ * t) * b := by
    simp only [tt]; group
  rw [e]
  exact mul_mem (mul_mem hYP hy) hb
theorem U_inj {v v' : ResidueVector₃ w N} (hv : v ∈ AffineHyperplaneVectors w N) (hv' : v' ∈ AffineHyperplaneVectors w N)
    (h : (nb v * tt)⁻¹ * (nb v' * tt) ∈ ParahoricTrace₂.KPw w N) : v = v' := by
  have e : (nb v * tt)⁻¹ * (nb v' * tt) = FirstColumnUnipotent (-lv v + lv v') := by
    rw [nb_mul_tt_eq_tt_mul_nu, nb_mul_tt_eq_tt_mul_nu, ← Ln_mul_Ln_eq_Ln_add, ← Ln_inv_eq_Ln_neg, nu, nu]; group
  rw [e] at h
  have hK := (mem_parahoric_iff_stabilizes_line.1 h).1
  have hc := (stabilizes_line_iff_valuation_lt_one hK).1 (mem_parahoric_iff_stabilizes_line.1 h).2
  funext i
  by_cases ei : i = 0
  · subst ei
    rw [(Finset.mem_filter.1 hv).2, (Finset.mem_filter.1 hv').2]
  · have := hc i ei
    rw [Ln_val_apply] at this
    simp only [Ne.symm ei, ei, if_false, zero_add, ne_eq, not_false_eq_true, and_self, if_true, Pi.add_apply,
      Pi.neg_apply] at this
    rw [← rd_lv_apply v i, ← rd_lv_apply v' i, eq_comm, reduction_eq_iff_valuation_sub_lt_one (valuation_liftVector_le_one v' i) (valuation_liftVector_le_one v i)]
    rwa [neg_add_eq_sub] at this
theorem lowerUnipotent_mul_mem_U (v : ResidueVector₃ w N) : nb v * tt ∈ ParahoricDoubleCoset w N :=
  ⟨nb v, nb_mem_KPw v, 1, one_mem _, tt, tt_U, by simp⟩
theorem U_heckeFunction : HFn (ParahoricTrace₂.KPw w N) (ParahoricTrace₂.ParahoricDoubleCosetIndicator w N) := by
  have hs : ∀ a ∈ ParahoricTrace₂.KPw w N, ∀ g, (a * g ∈ ParahoricDoubleCoset w N ↔ g ∈ ParahoricDoubleCoset w N) ∧ (g * a ∈ ParahoricDoubleCoset w N ↔ g ∈ ParahoricDoubleCoset w N) := by
    have h1 : ∀ a ∈ ParahoricTrace₂.KPw w N, ∀ g, g ∈ ParahoricDoubleCoset w N → a * g ∈ ParahoricDoubleCoset w N := by
      rintro a ha _ ⟨x, hx, y, hy, t, ht, rfl⟩
      exact ⟨a * x, mul_mem ha hx, y, hy, t, ht, by group⟩
    have h2 : ∀ a ∈ ParahoricTrace₂.KPw w N, ∀ g, g ∈ ParahoricDoubleCoset w N → g * a ∈ ParahoricDoubleCoset w N := by
      rintro a ha _ ⟨x, hx, y, hy, t, ht, rfl⟩
      exact ⟨x, hx, y * a, mul_mem hy ha, t, ht, by group⟩
    refine fun a ha g => ⟨⟨fun h => ?_, h1 a ha g⟩, ⟨fun h => ?_, h2 a ha g⟩⟩
    · simpa using h1 _ (inv_mem ha) _ h
    · simpa using h2 _ (inv_mem ha) _ h
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · by_cases h : g ∈ ParahoricDoubleCoset w N
    · rw [Uf_eq_one_of_mem_US h, Uf_eq_one_of_mem_US ((hs a ha g).1.2 h)]
    · rw [Uf_eq_zero_of_notMem_US h, Uf_eq_zero_of_notMem_US fun h' => h ((hs a ha g).1.1 h')]
  · by_cases h : g ∈ ParahoricDoubleCoset w N
    · rw [Uf_eq_one_of_mem_US h, Uf_eq_one_of_mem_US ((hs a ha g).2.2 h)]
    · rw [Uf_eq_zero_of_notMem_US h, Uf_eq_zero_of_notMem_US fun h' => h ((hs a ha g).2.1 h')]
  · refine ((AffineHyperplaneVectors w N).image fun v => ((nb v * tt : GLw w N) : GLw w N ⧸ ParahoricTrace₂.KPw w N)).finite_toSet.subset fun δ h => ?_
    have h1 : δ.out ∈ ParahoricDoubleCoset w N := by
      by_contra h2
      exact h (Uf_eq_zero_of_notMem_US h2)
    obtain ⟨v, hv, e⟩ := U_cov h1
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨v, hv, ?_⟩)
    rw [← QuotientGroup.out_eq' δ]
    exact QuotientGroup.eq.2 e
variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : GLw w N →* Module.End ℂ V)
theorem U_sum {z : V} (hz : z ∈ subgroupFixedVectors (ParahoricTrace₂.KPw w N) ρ) :
    hk (ParahoricTrace₂.KPw w N) ρ (ParahoricTrace₂.ParahoricDoubleCosetIndicator w N) z = ∑ v ∈ AffineHyperplaneVectors w N, ρ (nb v * tt) z := by
  rw [hk_eq_sum_representatives ρ U_heckeFunction hz (AffineHyperplaneVectors w N) (fun v => nb v * tt) (fun a ha b hb e => U_inj ha hb e)
    (fun g hg => U_cov (by by_contra h; exact hg (Uf_eq_zero_of_notMem_US h)))]
  exact Finset.sum_congr rfl fun v _ => by rw [Uf_eq_one_of_mem_US (lowerUnipotent_mul_mem_U v), one_smul]
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : GLw w N →* Module.End ℂ V)
theorem rho_eq {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) {g g' : GLw w N} (h : g⁻¹ * g' ∈ KOs w N) : ρ g x = ρ g' x := by
  have := Hk.fix_mul hx g h
  rw [mul_inv_cancel_left] at this
  exact this.symm
theorem rho_act {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) {κ : GLw w N} (hκ : κ ∈ KOs w N) (S : ResidueSubspace w N) :
    ρ κ (ρ (gS S) x) = ρ (gS (sa κ S)) x := by
  rw [← Module.End.mul_apply, ← map_mul]
  exact rho_eq ρ hx (gS_coset_equivariant hκ S)
variable [NeZero N]
def SubspacesContainingLine (w : Pl E) (N : ℕ) [NeZero N] (i : ℕ) : Finset (ResidueSubspace w N) := (SubspacesOfDim w N i).filter (StandardFlagSubspace₃ 1 ≤ ·)
theorem mem_subspacesContainingLine {i : ℕ} {S : ResidueSubspace w N} : S ∈ SubspacesContainingLine w N i ↔ rk S = i ∧ StandardFlagSubspace₃ 1 ≤ S := by
  simp [SubspacesContainingLine, mem_Sq]
def fF (i : ℕ) : Module.End ℂ V := ∑ S ∈ SubspacesContainingLine w N i, ρ (gS S)
def tT (i : ℕ) : Module.End ℂ V := ∑ S ∈ SubspacesOfDim w N i, ρ (gS S)
theorem fF_apply_eq_sum_gS (i : ℕ) (x : V) : fF ρ i x = ∑ S ∈ SubspacesContainingLine w N i, ρ (gS S) x := by
  simp [fF, LinearMap.sum_apply]
theorem tT_apply (i : ℕ) (x : V) : tT ρ i x = ∑ S ∈ SubspacesOfDim w N i, ρ (gS S) x := by
  simp [tT, LinearMap.sum_apply]
theorem sum_act {M : Type} [AddCommMonoid M] {κ : GLw w N} (hκ : κ ∈ KOs w N) (i : ℕ) (F : ResidueSubspace w N → M) :
    ∑ S ∈ SubspacesContainingLine w N i, F (sa κ S) = ∑ S ∈ (SubspacesOfDim w N i).filter (sa κ (StandardFlagSubspace₃ 1) ≤ ·), F S := by
  refine Finset.sum_nbij' (sa κ) (sa κ⁻¹) (fun S h => ?_) (fun S h => ?_) (fun S _ => sa_inv hκ S)
    (fun S _ => sa_inv' hκ S) (fun _ _ => rfl)
  · obtain ⟨h1, h2⟩ := mem_subspacesContainingLine.1 h
    exact Finset.mem_filter.2 ⟨mem_Sq.2 ((rk_sa' hκ S).trans h1), sa_mono h2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    refine mem_subspacesContainingLine.2 ⟨(rk_sa' (inv_mem hκ) S).trans (mem_Sq.1 h1), ?_⟩
    have := sa_mono (g := κ⁻¹) h2
    rwa [sa_inv hκ] at this
theorem fF_mem_fixK_KPw (i : ℕ) {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) : fF ρ i x ∈ subgroupFixedVectors (ParahoricTrace₂.KPw w N) ρ := by
  refine Hk.mem_subgroupFixedVectors₂.2 fun p hp => ?_
  have hK := parahoric_le_integral₂ hp
  rw [fF_apply_eq_sum_gS, map_sum]
  simp_rw [rho_act ρ hx hK]
  rw [sum_act hK i fun S => ρ (gS S) x, parahoric_smul_line_eq hp]
  rfl
theorem rho_tt_sum {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) (i : ℕ) :
    ∑ S ∈ (SubspacesOfDim w N i).filter (· ≤ Hh), ρ tt (ρ (gS S) x) = fF ρ (i + 1) x := by
  rw [fF_apply_eq_sum_gS]
  refine Finset.sum_nbij' (· ⊔ StandardFlagSubspace₃ 1) (· ⊓ Hh) (fun S h => ?_) (fun S h => ?_) (fun S h => ?_) (fun S h => ?_) (fun S h => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    exact mem_subspacesContainingLine.2 ⟨(rk_sup h2).trans (congrArg (· + 1) (mem_Sq.1 h1)), le_sup_right⟩
  · obtain ⟨h1, h2⟩ := mem_subspacesContainingLine.1 h
    have a := rk_sup (S := S ⊓ Hh) inf_le_right
    rw [sup_of_inf h2] at a
    exact Finset.mem_filter.2 ⟨mem_Sq.2 (by omega), inf_le_right⟩
  · exact inf_of_sup (Finset.mem_filter.1 h).2
  · exact sup_of_inf (mem_subspacesContainingLine.1 h).2
  · rw [← Module.End.mul_apply, ← map_mul]
    exact rho_eq ρ hx (Lt_inj (lattice_mul_eq_subspaceLattice_sup_line (Finset.mem_filter.1 h).2))
theorem sa_nu {v : ResidueVector₃ w N} (hv : v 0 = 1) (S : ResidueSubspace w N) : sa (nu v) (StandardFlagSubspace₃ 1) ≤ S ↔ v ∈ S := by
  constructor
  · intro h
    have := h (mem_sa_of (g := nu v) e0_mem)
    rwa [va_nu_e0_of_apply_zero_eq_one hv] at this
  · rintro h _ ⟨s, hs, rfl⟩
    rw [E1_eq hs, map_smul]
    refine S.smul_mem _ ?_
    have := va_nu_e0_of_apply_zero_eq_one hv
    rw [va] at this
    rw [Matrix.toLin'_apply, this]; exact h
theorem U_f {i : ℕ} {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) :
    hk (ParahoricTrace₂.KPw w N) ρ (ParahoricTrace₂.ParahoricDoubleCosetIndicator w N) (fF ρ i x) =
      ((qw w : ℂ) ^ (i - 1)) • (ρ tt (tT ρ i x) - fF ρ (i + 1) x) := by
  set G : ResidueSubspace w N → V := fun S => ρ tt (ρ (gS S) x) with hG
  rw [U_sum ρ (fF_mem_fixK_KPw ρ i hx)]
  have h1 : ∀ v ∈ AffineHyperplaneVectors w N, ρ (nb v * tt) (fF ρ i x) = ∑ S ∈ (SubspacesOfDim w N i).filter (v ∈ ·), G S := fun v hv => by
    have hv1 := (Finset.mem_filter.1 hv).2
    rw [nb_mul_tt_eq_tt_mul_nu, map_mul, Module.End.mul_apply, fF_apply_eq_sum_gS, map_sum, map_sum]
    simp_rw [rho_act ρ hx (nu_K v)]
    rw [sum_act (nu_K v) i fun S => ρ tt (ρ (gS S) x)]
    exact Finset.sum_congr (Finset.filter_congr fun S _ => sa_nu hv1 S) fun _ _ => rfl
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  have h2 : ∀ S ∈ SubspacesOfDim w N i, (∑ v ∈ AffineHyperplaneVectors w N, if v ∈ S then G S else 0) =
      if S ≤ Hh then 0 else ((qw w : ℂ) ^ (i - 1)) • G S := fun S hS => by
    rw [← Finset.sum_filter, Finset.sum_const]
    by_cases e : S ≤ Hh
    · rw [cnt_zero e, if_pos e, zero_smul]
    · rw [cnt_pos e, if_neg e, mem_Sq.1 hS, ← Nat.cast_smul_eq_nsmul ℂ]
      push_cast; rfl
  rw [Finset.sum_congr rfl h2, ← rho_tt_sum ρ hx i, tT_apply, map_sum, ← Finset.sum_filter_add_sum_filter_not (SubspacesOfDim w N i) (· ≤ Hh) (fun S => ρ tt (ρ (gS S) x)),
    add_sub_cancel_left, Finset.smul_sum, ← Finset.sum_filter_add_sum_filter_not (SubspacesOfDim w N i) (· ≤ Hh)]
  rw [Finset.sum_eq_zero (fun S h => if_pos (Finset.mem_filter.1 h).2), zero_add]
  exact Finset.sum_congr rfl fun S h => if_neg (Finset.mem_filter.1 h).2
def sS : Module.End ℂ V := ∑ l ∈ SubspacesOfDim w N 1, ρ (kp l)
theorem s_f {i : ℕ} {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) :
    sS ρ (fF ρ i x) = ((∑ j ∈ Finset.range i, qw w ^ j : ℕ) : ℂ) • tT ρ i x := by
  set G : ResidueSubspace w N → V := fun S => ρ (gS S) x with hG
  have h1 : ∀ l ∈ SubspacesOfDim w N 1, ρ (kp l) (fF ρ i x) = ∑ S ∈ (SubspacesOfDim w N i).filter (l ≤ ·), G S := fun l hl => by
    have hl1 := mem_Sq.1 hl
    rw [fF_apply_eq_sum_gS, map_sum]
    simp_rw [rho_act ρ hx (kp_mem_KOs l)]
    rw [sum_act (kp_mem_KOs l) i fun S => ρ (gS S) x]
    have := sa_kp_Ei_rk l
    rw [hl1] at this
    rw [this]
  simp only [sS, LinearMap.sum_apply]
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, tT_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [← Finset.sum_filter, Finset.sum_const, card_lines, mem_Sq.1 hS, Nat.cast_smul_eq_nsmul]
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
def UniformizerScalar : GLw w N := UniformizerDiagonal₂ fun _ => (-1 : ℤ)
theorem Dl_const_mul_comm (c : ℤ) (g : GLw w N) : (UniformizerDiagonal₂ (fun _ => c) * g : GLw w N) = g * UniformizerDiagonal₂ fun _ => c := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Units.val_mul, Units.val_mul, uniformizerDiagonal_val, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
theorem Zp_mul_comm (g : GLw w N) : (UniformizerScalar * g : GLw w N) = g * UniformizerScalar := Dl_const_mul_comm _ g
theorem heckeDiagonal_eq_uniformizerDiagonal (j : ℕ) : CC.dj w N j = UniformizerDiagonal₂ (-om j) := by
  refine Units.ext ?_
  rw [CC.diagUniformizer_val, uniformizerDiagonal_val]
  congr 1; funext i
  by_cases e : i.val < j <;> simp [om, e]
theorem Pm_revPerm_conj_dj_eq_Dl_om_mul_Zp {j : ℕ} (hj : j ≤ N) : (PermutationMatrix₂ Fin.revPerm * CC.dj w N j * (PermutationMatrix₂ Fin.revPerm)⁻¹ : GLw w N) =
    UniformizerDiagonal₂ (om (N - j)) * UniformizerScalar := by
  rw [heckeDiagonal_eq_uniformizerDiagonal, permutationMatrix_conj_uniformizerDiagonal, UniformizerScalar, ← Dl_add_eq_mul]
  congr 1; funext i
  have := i.2
  simp only [Function.comp, Pi.neg_apply, Pi.add_apply, om, Fin.revPerm_apply, Fin.val_rev]
  by_cases e : i.val < N - j
  · rw [if_neg (by omega), if_pos e]; norm_num
  · rw [if_pos (by omega), if_neg e]; norm_num
variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : GLw w N →* Module.End ℂ V)
def tT' (i : ℕ) : Module.End ℂ V := ∑ S ∈ SubspacesOfDim w N i, ρ (gS S)
theorem fS_T {r : ℕ} {j : ℕ} (hj : j ≤ N) (hr : r = N - j) (S : ResidueSubspace w N) (hS : rk S = r) :
    (UniformizerScalar * gS S : GLw w N) ∈ HeckeDoubleCoset₂ w N j := by
  subst hr
  refine CC.mem_Tset_iff_doubleCoset_dj.2 ⟨kp S * PermutationMatrix₂ Fin.revPerm, mul_mem (kp_mem_KOs S) (permMatrix_mem_KOs _), (PermutationMatrix₂ Fin.revPerm)⁻¹, inv_mem (permMatrix_mem_KOs _), ?_⟩
  have := Pm_revPerm_conj_dj_eq_Dl_om_mul_Zp (w := w) hj
  simp only [mul_assoc] at this ⊢
  rw [this, gS, hS, Zp_mul_comm, mul_assoc]
theorem hk_Tj_eq_Zp_action_tT {j : ℕ} (hj : j ≤ N) {x : V} (hx : x ∈ subgroupFixedVectors (KOs w N) ρ) :
    hk (KOs w N) ρ (HeckeIndicator₂ w N j) x = ρ UniformizerScalar (tT' ρ (N - j) x) := by
  have hT : ∀ S ∈ SubspacesOfDim w N (N - j), HeckeIndicator₂ w N j (UniformizerScalar * gS S) = 1 := fun S hS => by
    exact Set.indicator_of_mem (fS_T hj rfl S (mem_Sq.1 hS)) _
  rw [hk_eq_sum_representatives ρ (LocalHeckeLift.heckeFunction_heckeIndicator j) hx (SubspacesOfDim w N (N - j)) (fun S => UniformizerScalar * gS S) ?_ ?_, tT', LinearMap.sum_apply, map_sum]
  · exact Finset.sum_congr rfl fun S hS => by
      rw [hT S hS, one_smul, map_mul, Module.End.mul_apply]
  · intro S hS S' hS' e
    refine eq_of_rk_eq_of_gS_inv_mul_gS_mem_KOs ((mem_Sq.1 hS).trans (mem_Sq.1 hS').symm) ?_
    have e2 : (UniformizerScalar * gS S)⁻¹ * (UniformizerScalar * gS S') = (gS S)⁻¹ * gS S' := by group
    rwa [e2] at e
  · intro g hg
    have hm : g ∈ HeckeDoubleCoset₂ w N j := by
      by_contra h
      exact hg (Set.indicator_of_notMem h _)
    obtain ⟨a, ha, b, hb, rfl⟩ := CC.mem_Tset_iff_doubleCoset_dj.1 hm
    have hκ : a * (PermutationMatrix₂ Fin.revPerm)⁻¹ ∈ KOs w N := mul_mem ha (inv_mem (permMatrix_mem_KOs _))
    have hr : N - j ≤ N := Nat.sub_le _ _
    refine ⟨sa (a * (PermutationMatrix₂ Fin.revPerm)⁻¹) (StandardFlagSubspace₃ (N - j)), mem_Sq.2 ((rk_sa' hκ _).trans (rank_standardFlagSubspace hr)), ?_⟩
    have e1 := dS hκ hr
    have e2 := Pm_revPerm_conj_dj_eq_Dl_om_mul_Zp (w := w) hj
    have e3 : CC.dj w N j = (PermutationMatrix₂ Fin.revPerm)⁻¹ * (UniformizerDiagonal₂ (om (N - j)) * UniformizerScalar) * PermutationMatrix₂ Fin.revPerm := by
      rw [← e2]; group
    have e4 : (UniformizerScalar * gS (sa (a * (PermutationMatrix₂ Fin.revPerm)⁻¹) (StandardFlagSubspace₃ (N - j))))⁻¹ * (a * CC.dj w N j * b) =
        ((gS (sa (a * (PermutationMatrix₂ Fin.revPerm)⁻¹) (StandardFlagSubspace₃ (N - j))))⁻¹ * ((a * (PermutationMatrix₂ Fin.revPerm)⁻¹) * UniformizerDiagonal₂ (om (N - j)))) *
          (PermutationMatrix₂ Fin.revPerm * b) := by
      rw [e3]
      have : (UniformizerDiagonal₂ (om (N - j)) * UniformizerScalar : GLw w N) = UniformizerScalar * UniformizerDiagonal₂ (om (N - j)) := (Zp_mul_comm _).symm
      rw [this]
      have e5 : (a * (PermutationMatrix₂ Fin.revPerm)⁻¹ * UniformizerScalar : GLw w N) = UniformizerScalar * (a * (PermutationMatrix₂ Fin.revPerm)⁻¹) := (Zp_mul_comm _).symm
      calc _ = (gS (sa (a * (PermutationMatrix₂ Fin.revPerm)⁻¹) (StandardFlagSubspace₃ (N - j))))⁻¹ * UniformizerScalar⁻¹ * (a * (PermutationMatrix₂ Fin.revPerm)⁻¹ * UniformizerScalar) * UniformizerDiagonal₂ (om (N - j)) * (PermutationMatrix₂ Fin.revPerm * b) := by group
        _ = _ := by rw [e5]; group
    rw [e4]
    exact mul_mem e1 (mul_mem (permMatrix_mem_KOs _) hb)
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
def mv (g : GLw w N) : LocalColumnVectors w N →+ LocalColumnVectors w N where
  toFun v := g.val *ᵥ v
  map_zero' := by simp
  map_add' := fun a b => Matrix.mulVec_add _ _ _
theorem mv_apply (g : GLw w N) (v : LocalColumnVectors w N) : mv g v = g.val *ᵥ v := rfl
theorem mv_inv (g : GLw w N) (v : LocalColumnVectors w N) : mv g⁻¹ (mv g v) = v := by
  simp only [mv_apply, Matrix.mulVec_mulVec]
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
theorem mv_inv' (g : GLw w N) (v : LocalColumnVectors w N) : mv g (mv g⁻¹ v) = v := by
  simp only [mv_apply, Matrix.mulVec_mulVec]
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
theorem mv_inj (g : GLw w N) : Function.Injective (mv g) := fun a b e => by
  have := congrArg (mv g⁻¹) e
  rwa [mv_inv, mv_inv] at this
theorem Lt_map (g h : GLw w N) : TranslatedStandardLattice (g * h) = (TranslatedStandardLattice h).map (mv g) := by
  ext v
  rw [mem_Lt_mul, AddSubgroup.mem_map]
  constructor
  · exact fun hv => ⟨_, hv, mv_inv' g v⟩
  · rintro ⟨u, hu, rfl⟩
    convert hu using 1
    exact mv_inv g u
abbrev Box (a : Fin N → ℤ) : AddSubgroup (LocalColumnVectors w N) := TranslatedStandardLattice (UniformizerDiagonal₂ a)
theorem mem_box_iff₂ {a : Fin N → ℤ} {v : LocalColumnVectors w N} : v ∈ Box (w := w) a ↔ ∀ j, Valued.v (v j) ≤ WithZero.exp (a j) := by
  rw [mem_Lt, ← Dl_neg_eq_inv, uniformizerDiagonal_val]
  simp_rw [Matrix.mulVec_diagonal, map_mul]
  refine forall_congr' fun j => ?_
  have e := valuation_uniformizer_zpow_neg (w := w) (-(a j))
  rw [Pi.neg_apply, e]
  constructor
  · intro h
    have := mul_le_mul_right h (WithZero.exp (a j))
    rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul, mul_one] at this
  · intro h
    have := mul_le_mul_right h (WithZero.exp (-(a j)))
    rwa [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero] at this
theorem Box_mono {a b : Fin N → ℤ} (h : a ≤ b) : Box (w := w) a ≤ Box b := fun v hv =>
  mem_box_iff₂.2 fun j => (mem_box_iff₂.1 hv j).trans (by rw [WithZero.exp_le_exp]; exact h j)
theorem Box_sup (a b : Fin N → ℤ) : Box (w := w) a ⊔ Box b = Box (a ⊔ b) := by
  refine le_antisymm (sup_le (Box_mono le_sup_left) (Box_mono le_sup_right)) fun v hv => ?_
  have h := mem_box_iff₂.1 hv
  set x : LocalColumnVectors w N := fun j => if b j ≤ a j then v j else 0 with hx
  set y : LocalColumnVectors w N := fun j => if b j ≤ a j then 0 else v j with hy
  have e : x + y = v := by
    funext j; simp only [hx, hy, Pi.add_apply]; split_ifs <;> simp
  rw [← e]
  refine AddSubgroup.add_mem_sup (mem_box_iff₂.2 fun j => ?_) (mem_box_iff₂.2 fun j => ?_)
  · simp only [hx]
    split_ifs with c
    · have := h j
      rwa [Pi.sup_apply, sup_eq_left.2 c] at this
    · simp
  · simp only [hy]
    split_ifs with c
    · simp
    · have := h j
      rwa [Pi.sup_apply, sup_eq_right.2 (not_le.1 c).le] at this
theorem step (a : Fin N → ℤ) (j : Fin N) : (Box (w := w) a).relIndex (Box (a + Pi.single j 1)) = qw w := by
  set b : Fin N → ℤ := a + Pi.single j 1 with hb
  have hbj : b j = a j + 1 := by simp [hb]
  set p : Ew E w := (((CC.pw w) ^ (b j) : (Ew E w)ˣ) : Ew E w) with hp
  have hvp : Valued.v p = WithZero.exp (-(b j)) := by
    have := valuation_uniformizer_zpow_neg (w := w) (-(b j)); rwa [neg_neg] at this
  have hint : ∀ v : Box (w := w) b, Valued.v (p * v.1 j) ≤ 1 := fun v => by
    rw [map_mul, hvp]
    calc _ ≤ WithZero.exp (-(b j)) * WithZero.exp (b j) := mul_le_mul_right (mem_box_iff₂.1 v.2 j) _
      _ = 1 := by rw [← WithZero.exp_add]; simp
  let φ : Box (w := w) b →+ kk w :=
    { toFun := fun v => rd (p * v.1 j)
      map_zero' := by simp [reduction_zero₃]
      map_add' := fun x y => by
        simp only [AddSubgroup.coe_add, Pi.add_apply, mul_add]
        exact reduction_add (hint x) (hint y) }
  have hker : φ.ker = (Box (w := w) a).addSubgroupOf (Box b) := by
    ext v
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, mem_box_iff₂]
    show rd (p * v.1 j) = 0 ↔ _
    rw [reduction_eq_zero_iff₂ (hint v), lt1, map_mul, hvp]
    constructor
    · intro h l
      by_cases e : l = j
      · subst e
        have := mul_le_mul_right h (WithZero.exp (b l))
        rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul, ← WithZero.exp_add, hbj,
          show (a l + 1 + -1 : ℤ) = a l by ring] at this
      · have := mem_box_iff₂.1 v.2 l
        simpa [hb, e] using this
    · intro h
      rw [hbj]
      have := mul_le_mul_right (h j) (WithZero.exp (-(a j + 1)))
      rwa [← WithZero.exp_add, show (-(a j + 1) + a j : ℤ) = -1 by ring] at this
  have hsurj : Function.Surjective φ := fun c => by
    obtain ⟨x, hx, rfl⟩ := exists_integral_reduction_eq c
    have hm : (Pi.single j (((CC.pw w) ^ (-(b j)) : (Ew E w)ˣ).val * x) : LocalColumnVectors w N) ∈ Box (w := w) b := by
      refine mem_box_iff₂.2 fun l => ?_
      by_cases e : l = j
      · subst e
        simp only [Pi.single_eq_same, map_mul, valuation_uniformizer_zpow_neg]
        exact mul_le_of_le_one_right' hx
      · simp [e]
    refine ⟨⟨_, hm⟩, ?_⟩
    show rd (p * (Pi.single j (((CC.pw w) ^ (-(b j)) : (Ew E w)ˣ).val * x) : LocalColumnVectors w N) j) = rd x
    rw [Pi.single_eq_same, ← mul_assoc, hp, ← Units.val_mul, ← _root_.zpow_add]
    simp
  rw [AddSubgroup.relIndex, ← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj, ← card_k w]
  exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
theorem relBox (n : ℕ) {a b : Fin N → ℤ} (h : a ≤ b) (hn : ∑ j, (b j - a j).toNat = n) :
    (Box (w := w) a).relIndex (Box b) = qw w ^ n := by
  induction n generalizing a with
  | zero =>
    have : a = b := by
      funext j
      have h1 := (Finset.sum_eq_zero_iff.1 hn) j (Finset.mem_univ _)
      have h2 : a j ≤ b j := h j
      omega
    subst this
    simp [AddSubgroup.relIndex_self]
  | succ n ih =>
    obtain ⟨j, hj⟩ : ∃ j, a j < b j := by
      by_contra hc
      push Not at hc
      have : ∑ j, (b j - a j).toNat = 0 := Finset.sum_eq_zero fun j _ => by have := hc j; omega
      omega
    set a' : Fin N → ℤ := a + Pi.single j 1 with ha'
    have hl : ∀ l, a' l = a l + if l = j then 1 else 0 := fun l => by
      by_cases e : l = j
      · subst e; simp [ha']
      · simp [ha', e]
    have h1 : a ≤ a' := fun l => by
      show a l ≤ a' l
      rw [hl]; split_ifs <;> omega
    have h2 : a' ≤ b := fun l => by
      have h0 : a l ≤ b l := h l
      show a' l ≤ b l
      rw [hl]
      split_ifs with e
      · subst e; omega
      · omega
    have h3 : ∑ l, (b l - a' l).toNat = n := by
      have e : ∀ l, (b l - a l).toNat = (b l - a' l).toNat + if l = j then 1 else 0 := fun l => by
        have h0 : a l ≤ b l := h l
        rw [hl]
        split_ifs with e
        · subst e; omega
        · omega
      simp_rw [e] at hn
      rw [Finset.sum_add_distrib] at hn
      simp at hn
      exact hn
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ (Box_mono h1) (Box_mono h2), step, ih h2 h3, pow_succ, mul_comm]
def el (c : ℤ) (l : Fin N → ℤ) : ℕ := ∑ j, (l j - c).toNat
abbrev ConstantBox (w : Pl E) (N : ℕ) (c : ℤ) : AddSubgroup (LocalColumnVectors w N) := Box fun _ => c
def LatticeSumIndex (c : ℤ) (g : GLw w N) : ℕ := (ConstantBox w N c).relIndex (TranslatedStandardLattice g ⊔ ConstantBox w N c)
theorem Ec_Dl_eq_qw_pow_el (c : ℤ) (l : Fin N → ℤ) : LatticeSumIndex c (UniformizerDiagonal₂ l : GLw w N) = qw w ^ el c l := by
  rw [LatticeSumIndex, Box_sup]
  refine relBox (el c l) le_sup_right ?_
  unfold el
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sup_apply]
  omega
theorem constantBox_map_integral {κ : GLw w N} (hκ : κ ∈ KOs w N) (c : ℤ) : (ConstantBox w N c).map (mv κ) = ConstantBox w N c := by
  rw [← Lt_map, ← Dl_const_mul_comm, lattice_mul_integral₂ _ hκ]
theorem latticeRelIndex_integral_mul {κ : GLw w N} (hκ : κ ∈ KOs w N) (c : ℤ) (h : GLw w N) : LatticeSumIndex c (κ * h) = LatticeSumIndex c h := by
  have e1 : TranslatedStandardLattice (κ * h) ⊔ ConstantBox w N c = (TranslatedStandardLattice h ⊔ ConstantBox w N c).map (mv κ) := by
    rw [Lt_map, AddSubgroup.map_sup, constantBox_map_integral hκ]
  have e2 := AddSubgroup.relIndex_map_map_of_injective (ConstantBox w N c) (TranslatedStandardLattice h ⊔ ConstantBox w N c) (mv_inj κ)
  rw [constantBox_map_integral hκ, ← e1] at e2
  exact e2
def CartanDoubleCoset₂ (l : Fin N → ℤ) : Set (GLw w N) := {g | ∃ κ ∈ KOs w N, ∃ κ' ∈ KOs w N, g = κ * UniformizerDiagonal₂ l * κ'}
theorem Ec_eq_qw_pow_el_of_mem_Ty {l : Fin N → ℤ} {g : GLw w N} (h : g ∈ CartanDoubleCoset₂ l) (c : ℤ) : LatticeSumIndex c g = qw w ^ el c l := by
  obtain ⟨κ, hκ, κ', hκ', rfl⟩ := h
  rw [mul_assoc, latticeRelIndex_integral_mul hκ, LatticeSumIndex, lattice_mul_integral₂ _ hκ', ← LatticeSumIndex, Ec_Dl_eq_qw_pow_el]
end L2
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace L2
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
theorem el_zero_om_eq {i : ℕ} (hi : i ≤ N) : el 0 (om i : Fin N → ℤ) = i := by
  unfold el
  have e : ∀ j : Fin N, ((om i j : ℤ) - 0).toNat = if j.val < i then 1 else 0 := fun j => by
    simp only [om]; split_ifs <;> simp
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < i then 1 else 0) N, Finset.sum_boole]
  have : (Finset.range N).filter (· < i) = Finset.range i := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this]; simp
theorem gS_mem_Ty_om_rk (S : ResidueSubspace w N) : gS S ∈ CartanDoubleCoset₂ (om (rk S)) := ⟨kp S, kp_mem_KOs S, 1, one_mem _, by simp [gS]⟩
theorem valuation_uniformizer_lt_one₂ : Valued.v (CC.pw w).val < 1 := by
  rw [CC.valuation_uniformizer₃, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
theorem sc_int {v : LocalColumnVectors w N} (h : ∀ j, Valued.v (v j) ≤ 1) (j : Fin N) : Valued.v (sc v j) < 1 := by
  show Valued.v ((CC.pw w).val * v j) < 1
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (h j)) valuation_uniformizer_lt_one₂
theorem standardLattice_le_subspaceLattice (S : ResidueSubspace w N) : TranslatedStandardLattice (1 : GLw w N) ≤ TranslatedStandardLattice (gS S) := fun v hv => by
  have h := mem_Lt_one.1 hv
  refine mem_subspaceLattice_iff.2 ⟨fun j => (sc_int h j).le, ?_⟩
  have : (fun j => rd (sc v j)) = 0 := funext fun j => (reduction_eq_zero_iff₂ (sc_int h j).le).2 (sc_int h j)
  rw [this]; exact S.zero_mem
theorem subspaceLattice_le_constantBox (S : ResidueSubspace w N) : TranslatedStandardLattice (gS S) ≤ ConstantBox w N 1 := fun v hv => by
  obtain ⟨h, -⟩ := mem_subspaceLattice_iff.1 hv
  refine mem_box_iff₂.2 fun j => ?_
  have := h j
  rw [show sc v j = (CC.pw w).val * v j from rfl, map_mul, CC.valuation_uniformizer₃] at this
  have h2 := mul_le_mul_right this (WithZero.exp (1 : ℤ))
  rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul, mul_one] at h2
abbrev UniformizerPowScalar (c : ℤ) : GLw w N := UniformizerDiagonal₂ fun _ => c
theorem Lt_comm (c : ℤ) (g : GLw w N) : TranslatedStandardLattice (g * UniformizerPowScalar c) = (TranslatedStandardLattice g).map (mv (UniformizerPowScalar c)) := by
  rw [← Lt_map, Dl_const_mul_comm]
theorem constantBox_eq_map_standardLattice (c : ℤ) : ConstantBox w N c = (TranslatedStandardLattice 1).map (mv (UniformizerPowScalar c)) := by
  rw [← Lt_map, mul_one]
theorem Q_eq (c : ℤ) (g : GLw w N) : TranslatedStandardLattice (g * UniformizerPowScalar c) = (ConstantBox w N c).map (mv g) := Lt_map _ _
theorem Z_le_Q (c : ℤ) (S : ResidueSubspace w N) : ConstantBox w N c ≤ TranslatedStandardLattice (gS S * UniformizerPowScalar c) := by
  rw [Lt_comm, constantBox_eq_map_standardLattice]
  exact AddSubgroup.map_mono (standardLattice_le_subspaceLattice S)
theorem Q_le_Z (c : ℤ) (S : ResidueSubspace w N) : TranslatedStandardLattice (gS S * UniformizerPowScalar c) ≤ ConstantBox w N (c + 1) := by
  have e : ConstantBox w N (c + 1) = (ConstantBox w N 1).map (mv (UniformizerPowScalar c)) := by
    rw [← Lt_map]
    show TranslatedStandardLattice (UniformizerDiagonal₂ _) = TranslatedStandardLattice (UniformizerDiagonal₂ _ * UniformizerDiagonal₂ _)
    rw [← Dl_add_eq_mul]
    rfl
  rw [Lt_comm, e]
  exact AddSubgroup.map_mono (subspaceLattice_le_constantBox S)
theorem Lt_one_eq : ConstantBox w N 0 = TranslatedStandardLattice (1 : GLw w N) := by
  show TranslatedStandardLattice (UniformizerDiagonal₂ fun _ => 0) = _
  exact congrArg TranslatedStandardLattice Dl_zero_eq_one
theorem relIndex_lattice_eq_pow {i : ℕ} (hi : i ≤ N) (c : ℤ) (S : ResidueSubspace w N) (hS : rk S = i) :
    (ConstantBox w N c).relIndex (TranslatedStandardLattice (gS S * UniformizerPowScalar c)) = qw w ^ i := by
  rw [Lt_comm, constantBox_eq_map_standardLattice, AddSubgroup.relIndex_map_map_of_injective _ _ (mv_inj _)]
  have h := Ec_eq_qw_pow_el_of_mem_Ty (gS_mem_Ty_om_rk S) 0
  rw [hS, el_zero_om_eq hi, LatticeSumIndex, Lt_one_eq, sup_eq_left.2 (standardLattice_le_subspaceLattice S)] at h
  exact h
theorem relIndex_lattice_sup_eq (c : ℤ) (γ h : GLw w N) :
    (TranslatedStandardLattice (γ * UniformizerPowScalar c)).relIndex (TranslatedStandardLattice (γ * h) ⊔ TranslatedStandardLattice (γ * UniformizerPowScalar c)) = LatticeSumIndex c h := by
  rw [Q_eq, Lt_map γ h, ← AddSubgroup.map_sup]
  exact AddSubgroup.relIndex_map_map_of_injective _ _ (mv_inj _)
theorem chain1 {i : ℕ} (hi : i ≤ N) (c : ℤ) (S : ResidueSubspace w N) (hS : rk S = i) (h : GLw w N) (hne : LatticeSumIndex c h ≠ 0) (hq : qw w ≠ 0) :
    LatticeSumIndex c (gS S * h) ≤ qw w ^ i * LatticeSumIndex c h := by
  have e := AddSubgroup.relIndex_mul_relIndex (ConstantBox w N c) (TranslatedStandardLattice (gS S * UniformizerPowScalar c)) (TranslatedStandardLattice (gS S * h) ⊔ TranslatedStandardLattice (gS S * UniformizerPowScalar c))
    (Z_le_Q c S) le_sup_right
  rw [relIndex_lattice_eq_pow hi c S hS, relIndex_lattice_sup_eq] at e
  rw [e]
  exact AddSubgroup.relIndex_le_of_le_right (sup_le_sup_left (Z_le_Q c S) _) (by
    rw [← e]; exact mul_ne_zero (pow_ne_zero _ hq) hne)
theorem chain1_eq {i : ℕ} (hi : i ≤ N) (c : ℤ) (S : ResidueSubspace w N) (hS : rk S = i) (h : GLw w N) (hne : LatticeSumIndex c (gS S * h) ≠ 0)
    (he : LatticeSumIndex c (gS S * h) = qw w ^ i * LatticeSumIndex c h) : TranslatedStandardLattice (gS S * UniformizerPowScalar c) ≤ TranslatedStandardLattice (gS S * h) ⊔ ConstantBox w N c := by
  have e := AddSubgroup.relIndex_mul_relIndex (ConstantBox w N c) (TranslatedStandardLattice (gS S * UniformizerPowScalar c)) (TranslatedStandardLattice (gS S * h) ⊔ TranslatedStandardLattice (gS S * UniformizerPowScalar c))
    (Z_le_Q c S) le_sup_right
  rw [relIndex_lattice_eq_pow hi c S hS, relIndex_lattice_sup_eq, ← he] at e
  have e2 := AddSubgroup.relIndex_mul_relIndex (ConstantBox w N c) (TranslatedStandardLattice (gS S * h) ⊔ ConstantBox w N c)
    (TranslatedStandardLattice (gS S * h) ⊔ TranslatedStandardLattice (gS S * UniformizerPowScalar c)) le_sup_right (sup_le_sup_left (Z_le_Q c S) _)
  rw [← e] at e2
  have e3 : (TranslatedStandardLattice (gS S * h) ⊔ ConstantBox w N c).relIndex (TranslatedStandardLattice (gS S * h) ⊔ TranslatedStandardLattice (gS S * UniformizerPowScalar c)) = 1 :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) (by rw [mul_one]; exact e2)
  exact le_sup_right.trans (AddSubgroup.relIndex_eq_one.1 e3)
theorem chain2 (c : ℤ) (S : ResidueSubspace w N) (h : GLw w N) (hne : LatticeSumIndex c h ≠ 0) : LatticeSumIndex (c + 1) (gS S * h) ≤ LatticeSumIndex c h := by
  have e1 := relIndex_lattice_sup_eq c (gS S) h
  rw [AddSubgroup.relIndex_sup_right] at e1
  rw [LatticeSumIndex, AddSubgroup.relIndex_sup_right, ← e1]
  exact AddSubgroup.relIndex_le_of_le_left (Q_le_Z c S) (by rw [e1]; exact hne)
theorem el_add_om_of_forall_le {i : ℕ} (hi : i ≤ N) {c : ℤ} {μ : Fin N → ℤ} (h : ∀ j : Fin N, j.val < i → c ≤ μ j) :
    el c (μ + om i) = el c μ + i := by
  conv_rhs => rw [← el_zero_om_eq (N := N) hi]
  unfold el
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, om]
  by_cases e : j.val < i
  · have := h j e
    simp only [e, if_true]; omega
  · simp only [e, if_false]; omega
theorem el_add_om_of_forall_lt {i : ℕ} {c : ℤ} {μ : Fin N → ℤ} (h : ∀ j : Fin N, i ≤ j.val → μ j < c) :
    el c (μ + om i) = el (c - 1) μ := by
  unfold el
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, om]
  by_cases e : j.val < i
  · simp only [e, if_true]; omega
  · have := h j (not_lt.1 e)
    simp only [e, if_false]; omega
theorem chain_le {μ l' : Fin N → ℤ} (hμ : Antitone μ) {i : ℕ} (h1 : 1 ≤ i) (hN : i ≤ N) {S : ResidueSubspace w N} (hS : rk S = i)
    {h : GLw w N} (hh : h ∈ CartanDoubleCoset₂ μ) (hg : gS S * h ∈ CartanDoubleCoset₂ l') (c : ℤ) : el c l' ≤ el c (μ + om i) := by
  have hq := one_lt_residueCard₁₀ w
  have hq0 : qw w ≠ 0 := by omega
  have hp : ∀ c, LatticeSumIndex c h ≠ 0 := fun c => by rw [Ec_eq_qw_pow_el_of_mem_Ty hh]; exact pow_ne_zero _ hq0
  set i0 : Fin N := ⟨i - 1, by omega⟩ with hi0
  by_cases e : c ≤ μ i0
  · rw [el_add_om_of_forall_le hN fun j hj => e.trans (hμ (show j ≤ i0 from Fin.le_def.2 (by simp [hi0]; omega)))]
    have := chain1 hN c S hS h (hp c) hq0
    rw [Ec_eq_qw_pow_el_of_mem_Ty hg, Ec_eq_qw_pow_el_of_mem_Ty hh, ← pow_add] at this
    exact ((Nat.pow_le_pow_iff_right hq).1 this).trans_eq (add_comm _ _)
  · rw [el_add_om_of_forall_lt fun j hj => lt_of_le_of_lt (hμ (show i0 ≤ j from Fin.le_def.2 (by simp [hi0]; omega))) (not_le.1 e)]
    have := chain2 (c - 1) S h (hp _)
    rw [sub_add_cancel, Ec_eq_qw_pow_el_of_mem_Ty hg, Ec_eq_qw_pow_el_of_mem_Ty hh] at this
    exact (Nat.pow_le_pow_iff_right hq).1 this
end L2
end UnitarySimilitudeShimura
end
end
