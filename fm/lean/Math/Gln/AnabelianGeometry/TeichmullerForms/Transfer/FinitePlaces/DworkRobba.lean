import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Taylor
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Levels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch

variable {p d : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F]

namespace DworkRobba

omit [Algebra Qbar F] in
theorem exists_eigenvector {G : Type} [Group G] [MulSemiringAction G F] (χ : G →* Fˣ)
    (hχ : ∀ g h : G, g • (χ h : F) = χ h) (m : ℕ) [NeZero m] (hm : ∀ g, χ g ^ m = 1)
    (hker : ∀ g, (∀ f : F, (∀ h, χ h = 1 → h • f = f) → g • f = f) → χ g = 1) :
    ∃ u : F, u ≠ 0 ∧ ∀ g, g • u = χ g * u := by
  have hle : χ.range ≤ rootsOfUnity m F := by rintro _ ⟨g, rfl⟩; exact hm g
  have : Finite χ.range := .of_injective _ (Subgroup.inclusion_injective hle)
  have := Fintype.ofFinite χ.range
  choose s hs using fun ζ : χ.range => MonoidHom.mem_range.1 ζ.2
  let φ (ζ : χ.range) : FixedPoints.submonoid χ.ker F →* F :=
    (MulDistribMulAction.toMonoidHom F (s ζ)).comp (Submonoid.subtype _)
  have hφ : φ.Injective := fun ζ ζ' h => by
    have := hker ((s ζ')⁻¹ * s ζ) fun f hf => by
      rw [mul_smul, inv_smul_eq_iff]
      exact DFunLike.congr_fun h ⟨f, fun g => hf g.1 g.2⟩
    rw [map_mul, map_inv, hs, hs, inv_mul_eq_one] at this
    exact Subtype.ext this.symm
  obtain ⟨f, hf⟩ : ∃ f, ∑ ζ : χ.range, (χ (s ζ) : F)⁻¹ * φ ζ f ≠ 0 := by
    by_contra! h
    simpa using Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom _ F).comp φ hφ)
      (fun ζ => (χ (s ζ) : F)⁻¹) (funext fun f => by simpa using h f) 1
  refine ⟨_, hf, fun g => ?_⟩
  rw [Finset.smul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (.mulLeft (χ.rangeRestrict g)) _ _ fun ζ => ?_
  have e : ((s (χ.rangeRestrict g * ζ))⁻¹ * (g * s ζ)) • f.1 = f.1 :=
    f.2 ⟨(s (χ.rangeRestrict g * ζ))⁻¹ * (g * s ζ), by simp [hs, mul_assoc]⟩
  rw [mul_smul, inv_smul_eq_iff, mul_smul] at e
  change g • ((χ (s ζ) : F)⁻¹ * s ζ • f.1) =
    χ g * ((χ (s (χ.rangeRestrict g * ζ)) : F)⁻¹ * s (χ.rangeRestrict g * ζ) • f.1)
  rw [smul_mul', smul_inv'', hχ, e, hs, hs, Subgroup.coe_mul, Units.val_mul, MonoidHom.coe_rangeRestrict]
  field_simp

variable (A : PeriodMap p F) {n : ℕ} {u : F}

theorem exists_character : ∃ ψ : AddChar ℤ_[p] F, (∀ c, ψ c ∈ A.X) ∧ ∀ c, ψ c = 1 ↔ (p : ℤ_[p]) ^ 2 ∣ c := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (p ^ 2)
  have hζ := hζ.map_of_injective (algebraMap Qbar F).injective
  refine ⟨(AddChar.zmodChar _ hζ.pow_eq_one).compAddMonoidHom (PadicInt.toZModPow 2).toAddMonoidHom,
    fun c => pow_mem (A.X.algebraMap_mem ζ) _, fun c => ?_⟩
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
  exact (AddChar.zmodChar_primitive_of_primitive_root _ hζ).zmod_char_eq_one_iff _ _

theorem exists_matrix {σ : F ≃ₐ[A.X] F} (h : ∀ i j, (p : ℤ_[p]) ^ n ∣ (A.ρ σ - 1) i j) :
    ∃ M, A.ρ σ = 1 + (p : ℤ_[p]) ^ n • M := by
  choose M hM using h
  exact ⟨.of M, eq_add_of_sub_eq' (Matrix.ext hM)⟩

def IsEigenvector (ψ : ℤ_[p] → F) (n : ℕ) (i j : Fin A.genus ⊕ Fin A.genus) (u : F) : Prop :=
  u ≠ 0 ∧ ∀ σ M, A.ρ σ = 1 + (p : ℤ_[p]) ^ n • M → σ u = ψ (M i j) * u

theorem mem_level_of (h : ∀ σ M, A.ρ σ = 1 + (p : ℤ_[p]) ^ n • M → σ u = u) : u ∈ A.level n :=
  A.mem_level.2 fun σ hσ => (exists_matrix A hσ).elim (h σ)

variable {ψ : AddChar ℤ_[p] F} (hX : ∀ c, ψ c ∈ A.X) (hψ : ∀ c, ψ c = 1 ↔ (p : ℤ_[p]) ^ 2 ∣ c)

include hX hψ in
theorem exists_isEigenvector (hn : 2 ≤ n) (i j) : ∃ u, IsEigenvector A ψ n i j u := by
  let G := fixingSubgroup (F ≃ₐ[A.X] F) (A.level n : Set F)
  have hG (σ) : σ ∈ G ↔ ∀ i j, (p : ℤ_[p]) ^ n ∣ (A.ρ σ - 1) i j :=
    (mem_fixingSubgroup_iff _).trans (A.fixes_level_iff σ)
  clear_value G
  choose M hM using fun σ : G => exists_matrix A ((hG σ).1 σ.2)
  have hp : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have huniq (σ : G) (N) (h : A.ρ σ = 1 + (p : ℤ_[p]) ^ n • N) : M σ = N :=
    Matrix.ext fun a b =>
      mul_left_cancel₀ hp (Matrix.ext_iff.2 (add_left_cancel ((hM σ).symm.trans h)) a b)
  let χ : G →* F :=
    { toFun σ := ψ (M σ i j)
      map_one' := by simp [huniq 1 0 (by simp)]
      map_mul' σ τ := by
        rw [huniq (σ * τ) (M σ + M τ + (p : ℤ_[p]) ^ n • (M σ * M τ))]
        · simp [AddChar.map_add_eq_mul, (hψ _).2 ((pow_dvd_pow _ hn).mul_right _)]
        · rw [Subgroup.coe_mul, map_mul, hM σ, hM τ]
          simp only [mul_add, add_mul, mul_one, one_mul, smul_add, Matrix.smul_mul, Matrix.mul_smul,
            add_assoc] }
  have hχ (σ : G) : χ.toHomUnits σ = 1 ↔ (p : ℤ_[p]) ^ (n + 2) ∣ (A.ρ σ - 1) i j := by
    rw [hM, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, pow_add, mul_dvd_mul_iff_left hp, ← hψ]
    exact Units.ext_iff
  obtain ⟨u, hu, h⟩ := exists_eigenvector χ.toHomUnits (fun σ τ => σ.1.commutes ⟨_, hX _⟩) (p ^ 2)
    (fun σ => Units.ext ((ψ.map_nsmul_eq_pow _ _).symm.trans ((hψ _).2 (by simp)))) fun σ hσ => by
      let H := χ.toHomUnits.ker.map G.subtype
      have hH : IsOpen (H : Set (F ≃ₐ[A.X] F)) := by
        refine H.isOpen_of_mem_nhds (g := 1) ?_
        have : ∀ᶠ τ in nhds 1, ∀ a b, (p : ℤ_[p]) ^ (n + 2) ∣ (A.ρ τ - 1) a b := by
          refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
          simp only [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
          refine (((A.continuous.sub continuous_const).matrix_elem a b).norm.tendsto 1).eventually_le_const ?_
          have := (Fact.out : p.Prime).pos
          simp only [Pi.sub_apply, map_one, sub_self, Matrix.zero_apply, norm_zero]
          positivity
        filter_upwards [this] with τ hτ
        exact ⟨⟨τ, (hG τ).2 fun a b => (pow_dvd_pow _ (by omega)).trans (hτ a b)⟩, (hχ _).2 (hτ i j), rfl⟩
      obtain ⟨τ, hτ, e⟩ : σ.1 ∈ H :=
        (InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩).le
          fun f => hσ f.1 fun τ hτ => f.2 ⟨τ.1, τ, hτ, rfl⟩
      obtain rfl : τ = σ := Subtype.ext e
      exact hτ
  refine ⟨u, hu, fun σ N hN => ?_⟩
  have hσ : σ ∈ G := (hG σ).2 fun a b => by simp [hN]
  rw [← huniq ⟨σ, hσ⟩ N hN]
  exact h ⟨σ, hσ⟩

variable (C : Coordinates F d) {w : AbsoluteValue F ℝ} {r : ℝ}

theorem logDeriv_le (hw : IsNonarchimedean w) (hr : 0 < r) {K : IntermediateField Qbar F}
    (h : ∀ b ∈ K, HasRadius C w r b) (hu : u ∈ K) (k : Fin d) : w (C.D k u) ≤ w u * r⁻¹ := by
  rw [le_mul_inv_iff₀ hr]
  simpa [taylorCoeff_single] using HasRadius.le C hw hr (h _ hu) (h _ (inv_mem hu)) (.single k 1)

theorem logDeriv_root_le (hp : w p = (p : ℝ)⁻¹) (hu : u ≠ 0) (k : Fin d)
    (h : w (C.D k (u ^ p)) ≤ w (u ^ p) * r⁻¹) : w (C.D k u) ≤ w u * (r / p)⁻¹ := by
  have hp₀ := (Fact.out : p.Prime).pos
  have := w.pos hu
  rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, map_pow, map_pow,
    ← pow_sub_one_mul hp₀.ne' (w u), mul_left_comm, mul_assoc, mul_le_mul_iff_right₀ (by positivity),
    inv_mul_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by rw [inv_div]; ring)

theorem IsEigenvector.pow {i j} (h : IsEigenvector A ψ n i j u) :
    IsEigenvector A (fun c => ψ (p * c)) n i j (u ^ p) :=
  ⟨pow_ne_zero _ h.1, fun σ M hM => by
    rw [map_pow, h.2 σ M hM, mul_pow, ← ψ.map_nsmul_eq_pow, nsmul_eq_mul]⟩

include hψ in
theorem pow_mem_level {i j} (h : IsEigenvector A (fun c => ψ (p * c)) n i j u) : u ^ p ∈ A.level n :=
  mem_level_of A fun σ M hM => by
    rw [map_pow, h.2 σ M hM, mul_pow, ← ψ.map_nsmul_eq_pow, (hψ _).2 ⟨M i j, by ring⟩, one_mul]

variable (ψ w r n) in
def Splits : Prop := (∀ b ∈ A.level n, HasRadius C w r b) ∧
  ∀ i j, ∃ u, IsEigenvector A (fun c => ψ (p * c)) n i j u ∧ ∀ k, w (C.D k u) ≤ w u * r⁻¹

include hψ in
theorem hasRadius_succ (hx : ∀ i, C.x i ∈ A.X) (hw : IsNonarchimedean w) (hp : w p = (p : ℝ)⁻¹)
    (hr : 0 < r) (h : Splits A n ψ C w r) : ∀ b ∈ A.level (n + 1), HasRadius C w (r / p) b := by
  have hp₀ := (Fact.out : p.Prime).pos
  have := charZero_of_injective_algebraMap (algebraMap Qbar F).injective
  have hx' (i) := A.le_level n (hx i)
  have h₁ (b) (hb : b ∈ A.level n) : HasRadius C w (r / p) b :=
    GenericDisc.hasRadius_of_le (h.1 b hb) (by positivity) (div_le_self hr.le (by exact_mod_cast hp₀))
  obtain ⟨R, hR⟩ := GenericDisc.exists_field C hw (by positivity) hx' h₁
  have hle : A.level n ≤ R := fun b hb => (hR b).2 (h₁ b hb)
  intro b hb
  refine (hR b).1 ((InfiniteGalois.fixedField_fixingSubgroup
    (IntermediateField.extendScalars ((A.le_level n).trans hle))).le fun σ => ?_)
  have hσ (f) (hf : f ∈ R) : σ.1 f = f := σ.2 ⟨f, hf⟩
  obtain ⟨M, hM⟩ := exists_matrix A ((A.fixes_level_iff σ.1).1 fun f hf => hσ f (hle hf))
  refine A.mem_level.1 hb σ.1 fun i j => ?_
  obtain ⟨u, hu, hD⟩ := h.2 i j
  have hu₀ := hu.1
  have hmem (k) : C.D k u / u ∈ A.level n := by
    have hm := pow_mem_level A hψ hu
    convert div_mem (C.D_mem hx' k hm) (nsmul_mem hm p) using 1
    have := NeZero.ne (p : F)
    rw [Derivation.leibniz_pow, ← pow_sub_one_mul hp₀.ne' u, nsmul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    field_simp
  have hrad := GenericDisc.hasRadius_of_system C hw Fact.out hp hr hx'
    (fun b hb => logDeriv_le C hw hr h.1 hb) (fun _ : Unit => u) (fun k _ _ => C.D k u / u)
    (fun k _ _ => hmem k) (fun k _ _ => by rw [map_div₀, div_le_iff₀' (w.pos hu₀)]; exact hD k)
    (by simp [hu₀]) 1 fun _ => one_mem _
  have e := hσ u ((hR u).2 (by simpa using hrad))
  rw [hu.2 _ M hM, mul_eq_right₀ hu₀, hψ, sq, mul_dvd_mul_iff_left (NeZero.ne _)] at e
  rw [hM, add_sub_cancel_left, pow_succ]
  exact mul_dvd_mul_left _ e

include hX hψ in
theorem splits_succ (hx : ∀ i, C.x i ∈ A.X) (hw : IsNonarchimedean w) (hp : w p = (p : ℝ)⁻¹)
    (hr : 0 < r) (hn : 2 ≤ n) (h : Splits A n ψ C w r) : Splits A (n + 1) ψ C w (r / p) := by
  refine ⟨hasRadius_succ A hψ C hx hw hp hr h, fun i j => ?_⟩
  obtain ⟨u, hu, hD⟩ := h.2 i j
  obtain ⟨u', hu'⟩ := exists_isEigenvector A hX hψ hn i j
  refine ⟨u', ⟨hu'.1, fun σ M hM => hu'.2 σ ((p : ℤ_[p]) • M) (by rw [hM, pow_succ, mul_smul])⟩,
    fun k => logDeriv_root_le C hp hu'.1 k ?_⟩
  have hb := logDeriv_le C hw hr h.1 (u := u' ^ p / u) (mem_level_of A fun σ M hM => by
    rw [map_div₀, (hu'.pow A).2 σ M hM, hu.2 σ M hM, mul_div_mul_left _ _ (ψ.val_isUnit _).ne_zero]) k
  rw [← div_mul_cancel₀ (u' ^ p) hu.1]
  generalize u' ^ p / u = b at hb
  rw [Derivation.leibniz]
  refine (hw _ _).trans (max_le ?_ ?_) <;> simp only [smul_eq_mul, map_mul]
  · nlinarith [hD k, w.nonneg b]
  · nlinarith [w.nonneg u]

end DworkRobba

open DworkRobba in
theorem hasRadius_level (A : PeriodMap p F)
    (C : Coordinates F d) (hx : ∀ i, C.x i ∈ A.X) {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w)
    (hp : w p = (p : ℝ)⁻¹) {r : ℝ} (hr : 0 < r) (h : ∀ b ∈ A.level 4, HasRadius C w r b) (n : ℕ) :
    ∀ b ∈ A.level n, HasRadius C w (r / p ^ n) b := by
  obtain ⟨ψ, hX, hψ⟩ := exists_character A
  have hp₀ := (Fact.out : p.Prime).pos
  suffices Splits A (3 + n) ψ C w (r / p ^ n) from fun b hb => this.1 b (A.level_mono (by omega) hb)
  induction n with
  | zero =>
    rw [pow_zero, div_one]
    refine ⟨fun b hb => h b (A.level_mono (by omega) hb), fun i j => ?_⟩
    obtain ⟨u, hu⟩ := exists_isEigenvector A hX hψ (n := 3) (by omega) i j
    refine ⟨_, hu.pow A, logDeriv_le C hw hr h (mem_level_of A fun σ M hM => ?_)⟩
    rw [(hu.pow A).2 σ ((p : ℤ_[p]) • M) (by rw [hM, pow_succ, mul_smul])]
    simp [(hψ (p * (p * M i j))).2 ⟨M i j, by ring⟩]
  | succ n ih =>
    rw [pow_succ, ← div_div]
    exact splits_succ A hX hψ C hx hw hp (by positivity) (show 2 ≤ 3 + n by omega) ih

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
