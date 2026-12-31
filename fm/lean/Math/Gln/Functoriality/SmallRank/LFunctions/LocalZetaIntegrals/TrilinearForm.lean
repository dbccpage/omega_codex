import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.LaurentPolynomials
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.CompactIntegration
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem summable_iwasawa_torus_integral {f : Sp n (Fv F v) → ℂ} (h : iwasawaLOneNorm n v f < ⊤) : Summable fun μ : Fin n → ℤ =>
    (δinv n v μ : ℂ) * ∫ k : Kv n v, f (mS (tμ n v μ) * k.1) ∂normalizedHaar (Kv n v) Set.univ := by
  refine Summable.of_enorm (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun μ => ?_) h).ne
  rw [enorm_mul, ← ofReal_norm (δinv n v μ : ℂ), Complex.norm_real, Real.norm_of_nonneg (LC.δinv_pos μ).le]
  exact mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _
theorem cont_K {f : Sp n (Fv F v) → ℂ} (h : Continuous f) (g) : Continuous fun k : Kv n v => f (g * k.1) :=
  h.comp (by fun_prop)
theorem iwasawaIntegral_add {f g : Sp n (Fv F v) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : iwasawaLOneNorm n v f < ⊤) (h' : iwasawaLOneNorm n v g < ⊤) :
    iwasawaIntegral n v (fun x => f x + g x) = iwasawaIntegral n v f + iwasawaIntegral n v g := by
  unfold iwasawaIntegral
  rw [← (summable_iwasawa_torus_integral h).tsum_add (summable_iwasawa_torus_integral h')]
  refine tsum_congr fun μ => ?_
  rw [integral_add ((cont_K hf _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((cont_K hg _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), mul_add]
theorem iwasawaIntegral_mul (c : ℂ) (f : Sp n (Fv F v) → ℂ) : iwasawaIntegral n v (fun g => c * f g) = c * iwasawaIntegral n v f := by
  unfold iwasawaIntegral
  rw [← tsum_mul_left]
  exact tsum_congr fun μ => by rw [integral_const_mul]; ring
theorem nrm_add {f g : Sp n (Fv F v) → ℂ} (hf : Continuous f)
    (h : iwasawaLOneNorm n v f < ⊤) (h' : iwasawaLOneNorm n v g < ⊤) : iwasawaLOneNorm n v (fun x => f x + g x) < ⊤ := by
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.2 ⟨h, h'⟩)
  unfold iwasawaLOneNorm
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun μ => ?_
  rw [← mul_add, ← lintegral_add_left (cont_K hf _).enorm.measurable]
  exact mul_le_mul_right (lintegral_mono fun k => enorm_add_le _ _) _
theorem nrm_mul (c : ℂ) {f : Sp n (Fv F v) → ℂ} (h : iwasawaLOneNorm n v f < ⊤) :
    iwasawaLOneNorm n v (fun x => c * f x) < ⊤ := by
  refine lt_of_le_of_lt (le_of_eq ?_) (ENNReal.mul_lt_top (enorm_lt_top (x := c)) h)
  unfold iwasawaLOneNorm
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun μ => ?_
  simp only [enorm_mul]
  rw [lintegral_const_mul' _ _ enorm_ne_top, mul_left_comm]
variable {M : Mp n v ψ} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)}
theorem Zeta_smul (W Φ) (c : ℂ) (f : M.G → GL (Fin n) (Fv F v) → ℂ) :
    Zeta M W Φ (c • f) = c * Zeta M W Φ f := by
  rw [Zeta, Zeta, ← iwasawaIntegral_mul]
  congr 1; funext g; simp only [wPhi, Pi.smul_apply, smul_eq_mul]; ring
theorem isLocallyConstant_zeta_integrand (h : SectionIntegrandEquivariance M) (hW : IsWhittakerModel₂ ψ 𝒲) {W} (h1 : W ∈ 𝒲) (Φ) {f} (hf : IsSec M ⊤ 0 f) :
    IsLocallyConstant fun g => W g * wPhi M Φ f g :=
  (hW.1.2.2.1 W h1).isLocallyConstant.mul (h ⊤ 0 f Φ hf).2.1.isLocallyConstant
def ZetaConvergentSections (h : SectionIntegrandEquivariance M) (hW : IsWhittakerModel₂ ψ 𝒲) : Submodule ℂ (M.G → GL (Fin n) (Fv F v) → ℂ) where
  carrier := {f | IsSec M ⊤ 0 f ∧ (∀ x u a, UniT u → f x (u * a) = (ψ (supA u.val) : ℂ) * f x a) ∧
    ∀ W ∈ 𝒲, ∀ Φ, iwasawaLOneNorm n v (fun g => W g * wPhi M Φ f g) < ⊤}
  zero_mem' := ⟨IsSec.zero, by simp, fun W _ Φ => by simp [wPhi, iwasawaLOneNorm]⟩
  add_mem' := fun {f f'} a b => ⟨a.1.add b.1, fun x u c hu => by
      simp only [Pi.add_apply, a.2.1 x u c hu, b.2.1 x u c hu, mul_add], fun W h1 Φ => by
    convert nrm_add (isLocallyConstant_zeta_integrand h hW h1 Φ a.1).continuous (a.2.2 W h1 Φ) (b.2.2 W h1 Φ) using 3
    simp only [wPhi, Pi.add_apply]; ring⟩
  smul_mem' := fun c f a => ⟨a.1.smul c, fun x u b hu => by
      simp only [Pi.smul_apply, a.2.1 x u b hu, smul_eq_mul]; ring, fun W h1 Φ => by
    convert nrm_mul c (a.2.2 W h1 Φ) using 3
    simp only [wPhi, Pi.smul_apply, smul_eq_mul]; ring⟩
variable (h : SectionIntegrandEquivariance M) (hW : IsWhittakerModel₂ ψ 𝒲)
def ZetaTrilinearForm : 𝒲 →ₗ[ℂ] SchwartzBruhatSpace n v →ₗ[ℂ] ZetaConvergentSections h hW →ₗ[ℂ] ℂ where
  toFun W :=
    { toFun := fun Φ =>
        { toFun := fun f => Zeta M W.1 Φ f.1
          map_add' := fun f f' => by
            rw [Zeta, Zeta, Zeta, ← iwasawaIntegral_add (isLocallyConstant_zeta_integrand h hW W.2 Φ f.2.1).continuous
              (isLocallyConstant_zeta_integrand h hW W.2 Φ f'.2.1).continuous (f.2.2.2 _ W.2 Φ) (f'.2.2.2 _ W.2 Φ)]
            congr 1; funext g; simp only [wPhi, Submodule.coe_add, Pi.add_apply]; ring
          map_smul' := fun c f => Zeta_smul _ _ _ _ }
      map_add' := fun Φ Φ' => LinearMap.ext fun f => by
        change Zeta M _ _ _ = Zeta M _ _ _ + Zeta M _ _ _
        rw [Zeta, Zeta, Zeta, ← iwasawaIntegral_add (isLocallyConstant_zeta_integrand h hW W.2 Φ f.2.1).continuous
          (isLocallyConstant_zeta_integrand h hW W.2 Φ' f.2.1).continuous (f.2.2.2 _ W.2 Φ) (f.2.2.2 _ W.2 Φ')]
        congr 1; funext g; simp only [wPhi, map_add, Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c Φ => LinearMap.ext fun f => by
        change Zeta M _ _ _ = c * Zeta M _ _ _
        rw [Zeta, Zeta, ← iwasawaIntegral_mul]
        congr 1; funext g; simp only [wPhi, map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring }
  map_add' W W' := LinearMap.ext fun Φ => LinearMap.ext fun f => by
    change Zeta M _ _ _ = Zeta M _ _ _ + Zeta M _ _ _
    rw [Zeta, Zeta, Zeta, ← iwasawaIntegral_add (isLocallyConstant_zeta_integrand h hW W.2 Φ f.2.1).continuous
      (isLocallyConstant_zeta_integrand h hW W'.2 Φ f.2.1).continuous (f.2.2.2 _ W.2 Φ) (f.2.2.2 _ W'.2 Φ)]
    congr 1; funext g; simp only [Submodule.coe_add, Pi.add_apply]; ring
  map_smul' c W := LinearMap.ext fun Φ => LinearMap.ext fun f => by
    change Zeta M _ _ _ = c * Zeta M _ _ _
    rw [Zeta, Zeta, ← iwasawaIntegral_mul]
    congr 1; funext g; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
theorem zetaTrilinearForm_apply (W Φ f) : ZetaTrilinearForm h hW W Φ f = Zeta M W.1 Φ f.1 := rfl
theorem Zeta_sum {κ : Type} [Fintype κ] {W} (h1 : W ∈ 𝒲) (Φ) (c : κ → ℂ) {f : κ → _}
    (hf : ∀ l, f l ∈ ZetaConvergentSections h hW) : Zeta M W Φ (∑ l, c l • f l) = ∑ l, c l * Zeta M W Φ (f l) := by
  have := map_sum (ZetaTrilinearForm h hW ⟨W, h1⟩ Φ) (fun l => c l • ⟨f l, hf l⟩) Finset.univ
  simp only [map_smul, zetaTrilinearForm_apply, smul_eq_mul, Submodule.coe_sum, Submodule.coe_smul] at this
  exact this
theorem Zeta_inv (hI : IwasawaDecompositionMeasure n v) {W} (h1 : W ∈ 𝒲) (Φ) {f} (hf : f ∈ ZetaConvergentSections h hW) (x : M.G) :
    Zeta M (rt (M.pr x) W) (M.ω x Φ) (rt x f) = Zeta M W Φ f := by
  rw [Zeta, Zeta, ← (hI.1 _ (isLocallyConstant_zeta_integrand h hW h1 Φ hf.1) (fun y hy g => ?_) (M.pr x)).2 (hf.2.2 W h1 Φ)]
  · congr 1; funext g
    obtain ⟨y, rfl⟩ := M.surj g
    rw [rightTranslate_apply₂, rightTranslate_apply₂, ← map_mul, weilWhittakerProduct_proj M Φ hf.1.2.1, weilWhittakerProduct_proj M _ (f := rt x f) fun y => by
      rw [rightTranslate_apply₂, mul_assoc, hf.1.2.1]; rfl]
    simp
  · rw [hW.2 W h1 y hy, (h ⊤ 0 f Φ hf.1).2.2.2 hf.2.1 y hy]
    have : (ψ (genericCharacterArg 2⁻¹ y) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    field_simp
end SymplecticTransfer.LocalZetaIntegrals
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {Λ : 𝔣.Lam} {θ : ℝ}
def IsNormalizedIntertwinedWhittaker (M : Mp n v ψ) (Λ : 𝔣.Lam) (du : Bool) (f : 𝔣.Z → M.G → 𝔣.Fn) (D : 𝔣.Z → ℂ)
    (G : 𝔣.Z → M.G → GL (Fin n) (Fv F v) → ℂ) : Prop := (∀ x a, Laurent (qv v) fun z => G z x a) ∧
  ∃ X : ℝ, ∀ z ∈ half _ du X, ∀ x a,
    Integrable (fun b => Λ z (rt a (f z ((w0 M)⁻¹ * M.nt b * x)))) (volU n v) ∧
    D z * ∫ b, Λ z (rt a (f z ((w0 M)⁻¹ * M.nt b * x))) ∂volU n v = G z x a
theorem half_max {σ : Type} {du} {X X' : ℝ} {z : σ → ℂ} (h : z ∈ half σ du (max X X')) :
    z ∈ half σ du X ∧ z ∈ half σ du X' :=
  ⟨fun i => (le_max_left _ _).trans_lt (h i), fun i => (le_max_right _ _).trans_lt (h i)⟩
variable {du : Bool} {f f' : 𝔣.Z → M.G → 𝔣.Fn} {D D' : 𝔣.Z → ℂ} {G G' : 𝔣.Z → M.G → GL (Fin n) (Fv F v) → ℂ}
theorem IsNormalizedIntertwinedWhittaker.add (h : IsNormalizedIntertwinedWhittaker M Λ du f D G) (h' : IsNormalizedIntertwinedWhittaker M Λ du f' D G') : IsNormalizedIntertwinedWhittaker M Λ du (f + f') D (G + G') := by
  obtain ⟨l, X, h⟩ := h; obtain ⟨l', X', h'⟩ := h'
  refine ⟨fun x a => (l x a).add (l' x a), max X X', fun z hz x a => ?_⟩
  obtain ⟨i1, e1⟩ := h z (half_max hz).1 x a
  obtain ⟨i2, e2⟩ := h' z (half_max hz).2 x a
  simp only [Pi.add_apply, rightTranslate_add, map_add]
  exact ⟨i1.add i2, by rw [integral_add i1 i2, mul_add, e1, e2]⟩
theorem IsNormalizedIntertwinedWhittaker.smul (h : IsNormalizedIntertwinedWhittaker M Λ du f D G) {c : 𝔣.Z → ℂ} (hc : Laurent (qv v) c) :
    IsNormalizedIntertwinedWhittaker M Λ du (fun z => c z • f z) D fun z => c z • G z := by
  obtain ⟨l, X, h⟩ := h
  refine ⟨fun x a => hc.mul (l x a), X, fun z hz x a => ?_⟩
  obtain ⟨i1, e1⟩ := h z hz x a
  simp only [Pi.smul_apply, rightTranslate_smul, map_smul, smul_eq_mul]
  exact ⟨i1.const_mul _, by rw [integral_const_mul, mul_left_comm, e1]⟩
theorem IsNormalizedIntertwinedWhittaker.sum {κ : Type} (s : Finset κ) {f : κ → 𝔣.Z → M.G → 𝔣.Fn} {G : κ → _}
    (h : ∀ l, IsNormalizedIntertwinedWhittaker M Λ du (f l) D (G l)) : IsNormalizedIntertwinedWhittaker M Λ du (∑ l ∈ s, f l) D (∑ l ∈ s, G l) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => Laurent.const 0, 0, fun z _ x a => by simp⟩
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih
theorem IsNormalizedIntertwinedWhittaker.rt (h : IsNormalizedIntertwinedWhittaker M Λ du f D G) (y : M.G) :
    IsNormalizedIntertwinedWhittaker M Λ du (fun z => rt y (f z)) D fun z => rt y (G z) := by
  obtain ⟨l, X, h⟩ := h
  exact ⟨fun x a => l _ a, X, fun z hz x a => by simpa only [rightTranslate_apply₂, mul_assoc] using h z hz (x * y) a⟩
theorem IsNormalizedIntertwinedWhittaker.uniq (h : IsNormalizedIntertwinedWhittaker M Λ du f D G) (h' : IsNormalizedIntertwinedWhittaker M Λ du f D G') : G = G' := by
  obtain ⟨l, X, h⟩ := h; obtain ⟨l', X', h'⟩ := h'
  funext z x a
  exact laurent_eq_of_eqOn_open (one_lt_residueCard₇ v) (l x a) (l' x a) (half_open du (max X X')) (half_ne _ _) (fun z hz => by
    rw [← (h z (half_max hz).1 x a).2, ← (h' z (half_max hz).2 x a).2]) z
theorem IsNormalizedIntertwinedWhittaker.den (h : IsNormalizedIntertwinedWhittaker M Λ du f D G) (hc : Laurent (qv v) D') :
    IsNormalizedIntertwinedWhittaker M Λ du f (fun z => D' z * D z) fun z => D' z • G z := by
  obtain ⟨l, X, h⟩ := h
  exact ⟨fun x a => hc.mul (l x a), X, fun z hz x a => ⟨(h z hz x a).1, by
    rw [mul_assoc, (h z hz x a).2]; rfl⟩⟩
def WhittakerLinearCombination (Λ : 𝔣.Lam) {m : ℕ} (ρ : Fin m → 𝔣.Z → ℂ) (f' : Fin m → 𝔣.Z → M.G → 𝔣.Fn) (z : 𝔣.Z) (x : M.G)
    (a : GL (Fin n) (Fv F v)) : ℂ := ∑ l, ρ l z * Λ z (rt a (f' l z x))
theorem whittakerLinearCombination_eq_sum (du) {m : ℕ} (ρ : Fin m → 𝔣.Z → ℂ) (f' : Fin m → 𝔣.Z → M.G → 𝔣.Fn) (z : 𝔣.Z) :
    (fun x a => WhittakerLinearCombination Λ ρ f' z x (signedDualTwist du a)) = ∑ l, ρ l z • wh M 𝔣 Λ du z (f' l z) := by
  funext x a; simp [WhittakerLinearCombination, wh, Finset.sum_apply]
theorem flat_zero (du) : FlatSec M 𝔣 du 0 := ⟨fun _ => mem_sectionSpace.1 (zero_mem _),
  fun _ _ => ⟨fun _ => zero_mem _, fun _ _ _ _ => rfl⟩⟩
theorem flat_add (h : FlatSec M 𝔣 du f) (h' : FlatSec M 𝔣 du f') : FlatSec M 𝔣 du (f + f') :=
  ⟨fun z => mem_sectionSpace.1 (add_mem (mem_sectionSpace.2 (h.1 z)) (mem_sectionSpace.2 (h'.1 z))),
  fun x hx => ⟨fun z => add_mem ((h.2 x hx).1 z) ((h'.2 x hx).1 z), fun z z' k hk => by
    simp only [Pi.add_apply, (h.2 x hx).2 z z' k hk, (h'.2 x hx).2 z z' k hk]⟩⟩
theorem flat_smul (h : FlatSec M 𝔣 du f) (c : ℂ) : FlatSec M 𝔣 du (c • f) :=
  ⟨fun z => mem_sectionSpace.1 (Submodule.smul_mem _ c (mem_sectionSpace.2 (h.1 z))),
  fun x hx => ⟨fun z => Submodule.smul_mem _ c ((h.2 x hx).1 z), fun z z' k hk => by
    simp only [Pi.smul_apply, (h.2 x hx).2 z z' k hk]⟩⟩
theorem pad {m m' : ℕ} (hm : m ≤ m') {ρ : Fin m → 𝔣.Z → ℂ} {g} (h : IsIntertwiningExpansion M 𝔣 Λ du f D ρ g) :
    ∃ (ρ' : Fin m' → 𝔣.Z → ℂ) (g' : _), IsIntertwiningExpansion M 𝔣 Λ du f D ρ' g' := by
  obtain ⟨h1, h2, h3, X, h4⟩ := h
  have inj := Fin.castLE_injective hm
  refine ⟨Function.extend (Fin.castLE hm) ρ 0, Function.extend (Fin.castLE hm) g 0, h1, h2, fun l => ?_,
    X, fun z hz x a => ⟨(h4 z hz x a).1, (h4 z hz x a).2.trans ?_⟩⟩
  · by_cases e : ∃ k, Fin.castLE hm k = l
    · obtain ⟨k, rfl⟩ := e
      rw [inj.extend_apply, inj.extend_apply]; exact h3 k
    · rw [Function.extend_apply' _ _ _ e, Function.extend_apply' _ _ _ e]
      exact ⟨Laurent.const 0, flat_zero _⟩
  · exact Fintype.sum_of_injective _ inj _ _ (fun l e => by
      rw [Function.extend_apply' _ _ _ e]; simp) fun k => by rw [inj.extend_apply, inj.extend_apply]
structure Ctx (M : Mp n v ψ) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) (Λ : 𝔣.Lam) (θ : ℝ) : Prop where
  h21 : SectionIntegrandEquivariance M
  fl : StFlat M 𝔣
  wm : IsWhittakerModel₂ ψ 𝒲
  jac : 𝔣.Jac ψ Λ
  lt : θ < 1 / 2
  rat : InRat M 𝔣
  za : ∀ du, ∀ W ∈ 𝒲, ∀ Φ f, FlatSec M 𝔣 du f →
    (∀ z, sgn 𝔣 du z ∈ LocalFactorsTheory.shiftedOrthantTubeDomain _ θ →
      iwasawaLOneNorm n v (fun g => W g * wPhi M Φ (wh M 𝔣 Λ du z (f z)) g) < ⊤) ∧
    ContinuousOn (fun z => VectorSectionZeta M 𝔣 Λ du W Φ f (sgn 𝔣 du z)) (LocalFactorsTheory.shiftedOrthantTubeDomain _ θ) ∧
    ∃ P Q : 𝔣.Z → ℂ, LocalFactorsTheory.Laurent (qv v) P ∧ LocalFactorsTheory.Laurent (qv v) Q ∧ ∀ z ∈ LocalFactorsTheory.shiftedOrthantTubeDomain _ θ,
      Q z ≠ 0 ∧ VectorSectionZeta M 𝔣 Λ du W Φ f (sgn 𝔣 du z) * Q z = P z
theorem sgn_strip (du) {z : 𝔣.Z} (hz : z ∈ strip _ (1 / 2 - θ)) : sgn 𝔣 du z ∈ shiftedOrthantTubeDomain _ θ := by
  rw [strip_eq] at hz
  cases du
  · exact hz.1
  · exact hz.2
theorem sgn_line (du) (z₀ : 𝔣.Z) : ∃ s : ℂ, sgn 𝔣 du (fun i => z₀ i + s) ∈ shiftedOrthantTubeDomain _ θ := by
  cases du
  · exact tube_line θ z₀
  · obtain ⟨s, h⟩ := tube_line θ (-z₀)
    exact ⟨-s, fun i => by simpa [sgn, add_comm] using h i⟩
namespace Ctx
variable (C : Ctx M 𝒲 Λ θ)
include C
theorem laurent_whittaker_of_flatSection (h : FlatSec M 𝔣 du f) (x a) : Laurent (qv v) fun z => Λ z (rt a (f z x)) :=
  (C.fl.2.2.2.2.2.2 Λ C.jac).2 du f h x a
theorem isG {m} {ρ : Fin m → 𝔣.Z → ℂ} {g} (h : IsIntertwiningExpansion M 𝔣 Λ du f D ρ g) : IsNormalizedIntertwinedWhittaker M Λ du f D (WhittakerLinearCombination Λ ρ g) :=
  ⟨fun x a => LC.lsum _ fun l _ => (h.2.2.1 l).1.mul (C.laurent_whittaker_of_flatSection (h.2.2.1 l).2 x a), h.2.2.2⟩
theorem ns (h : FlatSec M 𝔣 du f) {z} (hz : z ∈ strip _ (1 / 2 - θ)) :
    wh M 𝔣 Λ du z (f z) ∈ ZetaConvergentSections C.h21 C.wm :=
  have := (C.fl.2.2.2.2.2.2 Λ C.jac).1 du z _ (h.1 z)
  ⟨this.1, this.2, fun W hW Φ => (C.za du W hW Φ f h).1 z (sgn_strip du hz)⟩
theorem rc0 (h : FlatSec M 𝔣 du f) {W} (hW : W ∈ 𝒲) (Φ) :
    RC (qv v) (shiftedOrthantTubeDomain _ θ) fun z => VectorSectionZeta M 𝔣 Λ du W Φ f (sgn 𝔣 du z) := by
  obtain ⟨-, c, P, Q, hP, hQ, e⟩ := C.za du W hW Φ f h
  obtain ⟨s, hs⟩ := tube_line θ (0 : 𝔣.Z)
  exact ⟨c, ratOn_of (one_lt_residueCard₇ v) hP hQ (fun h => (e _ hs).1 (congrFun h _)) fun z hz => (e z hz).2⟩
theorem rcP (h : FlatSec M 𝔣 false f) {W} (hW : W ∈ 𝒲) (Φ) :
    RC (qv v) (shiftedOrthantTubeDomain _ θ) (VectorSectionZeta M 𝔣 Λ false W Φ f) := C.rc0 h hW Φ
theorem rcM (h : FlatSec M 𝔣 true f) {W} (hW : W ∈ 𝒲) (Φ) :
    RC (qv v) (-shiftedOrthantTubeDomain _ θ) (VectorSectionZeta M 𝔣 Λ true W Φ f) := by
  simpa [sgn] using (C.rc0 h hW Φ).neg (one_lt_residueCard₇ v)
theorem rc (h : FlatSec M 𝔣 du f) {W} (hW : W ∈ 𝒲) (Φ) :
    RC (qv v) (strip _ (1 / 2 - θ)) (VectorSectionZeta M 𝔣 Λ du W Φ f) := by
  rw [strip_eq]
  cases du
  · exact (C.rcP h hW Φ).mono Set.inter_subset_left
  · exact (C.rcM h hW Φ).mono Set.inter_subset_right
theorem rcS {m} {ρ : Fin m → 𝔣.Z → ℂ} {g : Fin m → _} (h : ∀ l, Laurent (qv v) (ρ l) ∧ FlatSec M 𝔣 du (g l))
    {W} (hW : W ∈ 𝒲) (Φ) :
    RC (qv v) (strip _ (1 / 2 - θ)) fun z => ∑ l, ρ l z * VectorSectionZeta M 𝔣 Λ du W Φ (g l) z :=
  RC.sum (one_lt_residueCard₇ v) _ fun l => (C.rc (h l).2 hW Φ).mulL (one_lt_residueCard₇ v) (h l).1
theorem pq (h : FlatSec M 𝔣 du f) {W} (hW : W ∈ 𝒲) (Φ) : ∃ P Q, Laurent (qv v) P ∧ Laurent (qv v) Q ∧
    NonzeroOnDiagonalLines Q ∧ (∀ z ∈ strip _ (1 / 2 - θ), Q z ≠ 0 ∧ VectorSectionZeta M 𝔣 Λ du W Φ f z * Q z = P z) ∧
    ∀ z₀ c, c ≠ 0 → (∀ s : ℂ, VectorSectionZeta M 𝔣 Λ du W Φ f (fun i => z₀ i + s) = c) → NonzeroOnDiagonalLineThrough z₀ P := by
  obtain ⟨-, -, P, Q, hP, hQ, e⟩ := C.za du W hW Φ f h
  refine ⟨_, _, LC.laurent_comp_sign du hP, LC.laurent_comp_sign du hQ, fun z₀ => ?_, fun z hz => ?_, fun z₀ c hc h => ?_⟩
  · obtain ⟨s, hs⟩ := sgn_line (θ := θ) du z₀
    exact ⟨s, (e _ hs).1⟩
  · simpa only [LC.sgn_sgn] using e _ (sgn_strip du hz)
  · obtain ⟨s, hs⟩ := sgn_line (θ := θ) du z₀
    refine ⟨s, ?_⟩
    beta_reduce
    rw [← (e _ hs).2, LC.sgn_sgn, h]
    exact mul_ne_zero hc (e _ hs).1
theorem pqS {κ : Type} (s : Finset κ) {ρ : κ → 𝔣.Z → ℂ} {g : κ → _}
    (h : ∀ l, Laurent (qv v) (ρ l) ∧ FlatSec M 𝔣 du (g l)) {W} (hW : W ∈ 𝒲) (Φ) :
    ∃ P Q, Laurent (qv v) P ∧ Laurent (qv v) Q ∧ NonzeroOnDiagonalLines Q ∧ ∀ z ∈ strip _ (1 / 2 - θ), Q z ≠ 0 ∧
      (∑ l ∈ s, ρ l z * VectorSectionZeta M 𝔣 Λ du W Φ (g l) z) * Q z = P z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, _, Laurent.const 0, Laurent.const 1, fun _ => ⟨0, one_ne_zero⟩, fun _ _ => by simp⟩
  | insert i s hi ih =>
    obtain ⟨P, Q, hP, hQ, h0, e⟩ := ih
    obtain ⟨P', Q', hP', hQ', h0', e', -⟩ := C.pq (h i).2 hW Φ
    refine ⟨_, _, (((h i).1.mul hP').mul hQ).add (hP.mul hQ'), hQ.mul hQ',
      nonzeroOnDiagonalLines_mul (one_lt_residueCard₇ v) hQ hQ' h0 h0', fun z hz => ⟨mul_ne_zero (e z hz).1 (e' z hz).1, ?_⟩⟩
    rw [Finset.sum_insert hi, ← (e z hz).2, ← (e' z hz).2]; ring
theorem zeta_sum_smul_whittaker {κ : Type} [Fintype κ] {g : κ → _} (h : ∀ l, FlatSec M 𝔣 du (g l)) {W} (hW : W ∈ 𝒲) (Φ)
    {z} (hz : z ∈ strip _ (1 / 2 - θ)) (c : κ → ℂ) :
    Zeta M W Φ (∑ l, c l • wh M 𝔣 Λ du z (g l z)) = ∑ l, c l * VectorSectionZeta M 𝔣 Λ du W Φ (g l) z :=
  Zeta_sum C.h21 C.wm hW Φ c fun l => C.ns (h l) hz
end Ctx
def GammaFunctionalEquation (M : Mp n v ψ) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) (Λ : 𝔣.Lam) (a b : 𝔣.Z → ℂ) (η : ℝ) : Prop :=
  ∀ W ∈ 𝒲, ∀ Φ f D m (ρ : Fin m → 𝔣.Z → ℂ) f', FlatSec M 𝔣 false f →
    IsIntertwiningExpansion M 𝔣 Λ false f D ρ f' → ∀ z : 𝔣.Z, (∀ i, |(z i).re| < η) →
      b z * ∑ l, ρ l z * VectorSectionZeta M 𝔣 Λ true W Φ (f' l) z = a z * D z * VectorSectionZeta M 𝔣 Λ false W Φ f z
def Inv (M : Mp n v ψ) (Λ : 𝔣.Lam) (a b : 𝔣.Z → ℂ) : Prop := ∀ f D m (ρ : Fin m → 𝔣.Z → ℂ) f' D' m'
    (ρ' : Fin m → Fin m' → 𝔣.Z → ℂ) (f'' : Fin m → Fin m' → 𝔣.Z → M.G → 𝔣.Fn), FlatSec M 𝔣 true f →
    IsIntertwiningExpansion M 𝔣 Λ true f D ρ f' → (∀ l, IsIntertwiningExpansion M 𝔣 Λ false (f' l) D' (ρ' l) (f'' l)) → ∀ z x g,
    b z * ∑ l, ∑ l', ρ l z * ρ' l l' z * Λ z (rt g (f'' l l' z x)) = a z * D z * D' z * Λ z (rt g (f z x))
theorem dualFE (C : Ctx M 𝒲 Λ θ) {a b a₀ b₀ : 𝔣.Z → ℂ} {η : ℝ} (ha : Laurent (qv v) a)
    (hb : Laurent (qv v) b) (ha₀ : Laurent (qv v) a₀) (hb₀ : Laurent (qv v) b₀) (h : GammaFunctionalEquation M 𝒲 Λ a b η)
    (hI : Inv M Λ a₀ b₀) {W} (hW : W ∈ 𝒲) (Φ) {m} {ρ : Fin m → 𝔣.Z → ℂ} {g}
    (hf : FlatSec M 𝔣 true f) (hM : IsIntertwiningExpansion M 𝔣 Λ true f D ρ g) : ∀ z ∈ strip _ (min η (1 / 2 - θ)),
    a z * (b₀ z * ∑ l, ρ l z * VectorSectionZeta M 𝔣 Λ false W Φ (g l) z) =
      b z * (a₀ z * D z * VectorSectionZeta M 𝔣 Λ true W Φ f z) := by
  have hq := one_lt_residueCard₇ v
  obtain ⟨D', hD'⟩ := C.rat Λ C.jac false
  obtain ⟨_, _, _, hD, hD0, -⟩ := hD' _ (flat_zero _)
  choose k ρ₁ g₁ h₁ using fun l => hD' _ (hM.2.2.1 l).2
  choose ρ' g' h' using fun l => pad (Finset.le_sup (f := k) (Finset.mem_univ l)) (h₁ l)
  have sub := strip_mono (σ := Fin 𝔣.β.r) (min_le_right η (1 / 2 - θ))
  refine cancel hq hD (ne_zero_of_nonzeroOnDiagonalLines hD0) (strip_open _)
    ((((C.rcS hM.2.2.1 hW Φ).mulL hq hb₀).mulL hq ha).1.mono sub)
    ((((C.rc hf hW Φ).mulL hq (ha₀.mul hM.1)).mulL hq hb).1.mono sub) fun z hz => ?_
  have e : b₀ z • ∑ p : _ × _, (ρ p.1 z * ρ' p.1 p.2 z) • wh M 𝔣 Λ true z (g' p.1 p.2 z) =
      (a₀ z * D z * D' z) • wh M 𝔣 Λ true z (f z) := by
    funext x y
    simpa [wh, Finset.sum_apply, Fintype.sum_prod_type] using hI f D m ρ g D' _ ρ' g' hf hM h' z x (signedDualTwist true y)
  have e2 := congrArg (Zeta M W Φ) e
  rw [Zeta_smul, Zeta_smul, C.zeta_sum_smul_whittaker (du := true) (fun p : _ × _ => ((h' p.1).2.2.1 p.2).2) hW Φ (sub hz),
    Fintype.sum_prod_type] at e2
  have e3 : b z * ∑ l, ∑ l', ρ l z * ρ' l l' z * VectorSectionZeta M 𝔣 Λ true W Φ (g' l l') z =
      a z * D' z * ∑ l, ρ l z * VectorSectionZeta M 𝔣 Λ false W Φ (g l) z := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := h W hW Φ _ _ _ _ _ (hM.2.2.1 l).2 (h' l) z (strip_mono (min_le_left _ _) hz)
    simp only [mul_assoc, ← Finset.mul_sum] at this ⊢
    linear_combination ρ l z * this
  change _ = _ * VectorSectionZeta M 𝔣 Λ true W Φ f z at e2
  linear_combination b z * e2 - b₀ z * e3
end SymplecticTransfer.LocalZetaIntegrals
end
end
