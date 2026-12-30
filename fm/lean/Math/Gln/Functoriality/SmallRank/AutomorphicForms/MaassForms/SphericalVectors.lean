import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.AdelicLift
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperedForms.IntermediateStatements
section
open NumberField Matrix MeasureTheory
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G)
  {Y : Type} [AddCommGroup Y] [Module ℂ Y]
theorem lc_of_smooth {π : Representation ℂ G Y} (hs : Smooth π) (y : Y) :
    IsLocallyConstant fun g => π g y := by
  refine FSmooth.isLocallyConstant (smooth_of_eventually_rightTranslate_eq ?_)
  filter_upwards [(hs y).mem_nhds (show (1 : G) ∈ {h | π h y = y} by simp)] with j hj
  funext g
  simp only [rightTranslate_apply₂, map_mul, Module.End.mul_apply]
  exact congrArg _ hj
theorem exists_inv_form [CompactSpace K] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {π : Representation ℂ G Y} (hs : Smooth π) {y : Y}
    (hy : y ≠ 0) (hK : ∀ k ∈ K, π k y = y) :
    ∃ l : Y →ₗ[ℂ] ℂ, l y = 1 ∧ ∀ k ∈ K, ∀ x, l (π k x) = l x := by
  obtain ⟨l0, h0⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  have i (x : Y) : Integrable (fun k : K => l0 (π k x)) (normalizedHaar K Set.univ) :=
    ((((lc_of_smooth hs x).comp l0).continuous).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨⟨⟨fun x => ∫ k : K, l0 (π k x) ∂normalizedHaar K Set.univ, fun a b => ?_⟩, fun c a => ?_⟩, ?_, ?_⟩
  · simp only [map_add]; exact integral_add (i a) (i b)
  · simp only [map_smul, smul_eq_mul, RingHom.id_apply]; exact integral_const_mul _ _
  · have : ∀ k : K, l0 (π k y) = 1 := fun k => by rw [hK k k.2, h0]
    simp [this]
  · intro k hk x
    have := integral_mul_right_eq_self (μ := normalizedHaar K Set.univ) (fun j : K => l0 (π j x)) ⟨k, hk⟩
    simpa using this
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem exists_intertw {X : Type} [AddCommGroup X] [Module ℂ X] {π : Representation ℂ G Y}
    {σ : Representation ℂ G X} (hi : Irred π) {y : Y} {x : X} {l : Y →ₗ[ℂ] ℂ} {m : X →ₗ[ℂ] ℂ}
    (hl : l y = 1) (e : ∀ g, l (π g y) = m (σ g x))
    (gen : ∀ W : Submodule ℂ X, (∀ g, σ g x ∈ W) → W = ⊤) :
    ∃ T : X →ₗ[ℂ] Y, LinearMap.range T = ⊤ ∧ ∀ g a, T (σ g a) = π g (T a) := by
  let Φ : Y →ₗ[ℂ] G → ℂ := LinearMap.pi fun g => l ∘ₗ π g
  let Ψ : X →ₗ[ℂ] G → ℂ := LinearMap.pi fun g => m ∘ₗ σ g
  have Φe (g a) : Φ (π g a) = rt g (Φ a) := funext fun h => by simp [Φ, rt]
  have Ψe (g a) : Ψ (σ g a) = rt g (Ψ a) := funext fun h => by simp [Ψ, rt]
  have xy : Ψ x = Φ y := funext fun g => (e g).symm
  have inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot]
    refine (hi.2 _ fun g a ha => ?_).resolve_right fun h => ?_
    · rw [LinearMap.mem_ker] at ha ⊢; rw [Φe, ha]; rfl
    · have : Φ y = 0 := LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
      have := congrFun this 1
      simp [Φ, hl] at this
  have rg : ∀ a, Ψ a ∈ LinearMap.range Φ := fun a => by
    have := gen ((LinearMap.range Φ).comap Ψ) fun g => ⟨π g y, by rw [Φe, Ψe, xy]⟩
    exact Submodule.mem_comap.1 (this ▸ Submodule.mem_top)
  let T : X →ₗ[ℂ] Y := (LinearEquiv.ofInjective Φ inj).symm.toLinearMap ∘ₗ Ψ.codRestrict _ rg
  have hT (a) : Φ (T a) = Ψ a :=
    congrArg Subtype.val ((LinearEquiv.ofInjective Φ inj).apply_symm_apply ⟨Ψ a, rg a⟩)
  have eq (g a) : T (σ g a) = π g (T a) := inj (by rw [hT, Φe, Ψe, hT])
  refine ⟨T, (hi.2 _ ?_).resolve_left fun h => ?_, eq⟩
  · rintro g _ ⟨a, rfl⟩; exact ⟨_, eq g a⟩
  · have : T x = y := inj (by rw [hT, xy])
    have h2 : y ∈ LinearMap.range T := ⟨x, this⟩
    rw [h, Submodule.mem_bot] at h2
    simp [h2] at hl
end MaassForm
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {p : ℕ} {v : Pl F}
def d2 {A : Type} [Field A] (a b : A) (ha : a ≠ 0) (hb : b ≠ 0) : GL (Fin 2) A :=
  GeneralLinearGroup.mkOfDetNeZero !![a, 0; 0, b] (by simp [ha, hb])
theorem d2_val {A : Type} [Field A] (a b : A) (ha : a ≠ 0) (hb : b ≠ 0) :
    (d2 a b ha hb).val = !![a, 0; 0, b] := rfl
def ww (A : Type) [Field A] : GL (Fin 2) A := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
def nl {A : Type} [Field A] (x : A) : GL (Fin 2) A :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; x, 1] (by simp)
theorem ww_val_eq_swap_matrix (A : Type) [Field A] : (ww A).val = !![0, 1; 1, 0] := rfl
theorem nl_val_eq_lowerUnipotent {A : Type} [Field A] (x : A) : (nl x).val = !![1, 0; x, 1] := rfl
theorem nn_val {A : Type} [Field A] (x : A) : (nn x).val = !![1, x; 0, 1] := rfl
theorem scz {A : Type} [Field A] [CharZero A] (hp : p.Prime) (m : ℤ) :
    (sc A hp ^ m).val = !![(p : A) ^ m, 0; 0, (p : A) ^ m] := by
  rw [sc, ← map_zpow]
  show Matrix.scalar (Fin 2) ((Units.mk0 (p : A) _ ^ m).val) = _
  rw [Units.val_zpow_eq_zpow_val, Matrix.scalar_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem gauss {A : Type} [Field A] (g : GL (Fin 2) A) (hd : g.val 1 1 ≠ 0) :
    g = nn (g.val 0 1 / g.val 1 1) * (d2 _ _ (div_ne_zero g.det_ne_zero hd) hd *
      nl (g.val 1 0 / g.val 1 1)) := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, nn_val, nl_val_eq_lowerUnipotent, d2_val, det_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
  ring
theorem weylElement_mem_integralGL : ww (Fv F v) ∈ IntegralGLSubgroup v (Fin 2) := mem_integralGL_iff_norm_det.2 ⟨integralMatrix_two_by_two n0 n1 n1 n0, by simp [ww_val_eq_swap_matrix]⟩
theorem nl_mem_integralGL {x : Fv F v} (h : ‖x‖ ≤ 1) : nl x ∈ IntegralGLSubgroup v (Fin 2) :=
  mem_integralGL_iff_norm_det.2 ⟨integralMatrix_two_by_two n1 n0 h n1, by simp [nl_val_eq_lowerUnipotent]⟩
theorem nn_K {x : Fv F v} (h : ‖x‖ ≤ 1) : nn x ∈ IntegralGLSubgroup v (Fin 2) :=
  mem_integralGL_iff_norm_det.2 ⟨integralMatrix_two_by_two n1 h n0 n1, by simp [nn_val]⟩
theorem d2_K {a b : Fv F v} {ha hb} (h : ‖a‖ = 1) (h' : ‖b‖ = 1) : d2 a b ha hb ∈ IntegralGLSubgroup v (Fin 2) :=
  mem_integralGL_iff_norm_det.2 ⟨integralMatrix_two_by_two h.le n0 n0 h'.le, by simp [d2_val, h, h']⟩
theorem residueCard_eq_prime (h : IsRat F) (hp : p.Prime) (hv : ‖(p : Fv F v)‖ = (p : ℝ)⁻¹) : qv v = p := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have a := (norm_lt_one_iff (p : Fv F v)).1 (hv ▸ inv_lt hp)
  have q1 : (qv v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)
  have b := (norm_le_inv_prime_or_eq_one h hp hv (x := (unif v).val) (by rw [norm_unif]; exact q1.le)).resolve_right
    (by rw [norm_unif]; exact q1.ne)
  rw [norm_unif] at b
  rw [hv] at a
  exact inv_injective (le_antisymm b a)
theorem sph_unique (h : IsRat F) (hp : p.Prime) (hv : ‖(p : Fv F v)‖ = (p : ℝ)⁻¹)
    {φ : GL (Fin 2) (Fv F v) → ℂ} {c ω : ℂ} (hω : ω ≠ 0)
    (hl : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ∀ g, φ (k * g) = φ g) (hr : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ∀ g, φ (g * k) = φ g)
    (hz : ∀ g, φ (g * sc _ hp) = ω * φ g) (hT : ∀ g, ∑ i, φ (g * al _ p hp i) = c * φ g)
    (h1 : φ 1 = 0) (g) : φ g = 0 := by
  have p0 : (p : Fv F v) ≠ 0 := by simpa using hp.ne_zero
  have pc : (p : ℂ) ≠ 0 := by simpa using hp.ne_zero
  have pr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let t : ℕ → GL (Fin 2) (Fv F v) := fun n => d2 ((p : Fv F v) ^ n) 1 (pow_ne_zero _ p0) one_ne_zero
  have s1 (n) (b : Fin p) : φ (t n * al _ p hp (some b)) = φ (t (n + 1)) := by
    rw [← hl (nn ((p : Fv F v) ^ n * (b : ℕ))) (nn_K
      (mul_le' (by rw [← Nat.cast_pow]; exact nrm_nat _) (nrm_nat _)))]
    congr 1
    refine Units.ext ?_
    simp [t, d2_val, heckeCosetRepresentative_some, nn_val, pow_succ]
  have s2 (n) : φ (t (n + 1) * al _ p hp none) = ω * φ (t n) := by
    rw [← hz]; congr 1
    refine Units.ext ?_
    simp [t, d2_val, heckeCosetRepresentative_none, sc_val, pow_succ]
  have t0 : t 0 = 1 := Units.ext (by simp [t, d2_val, Matrix.one_fin_two])
  have s3 : φ (t 0 * al _ p hp none) = φ (t 1) := by
    rw [← hl _ weylElement_mem_integralGL, ← hr _ weylElement_mem_integralGL]; congr 1
    refine Units.ext ?_
    simp [t, d2_val, heckeCosetRepresentative_none, ww_val_eq_swap_matrix]
  have a : ∀ n, φ (t n) = 0 ∧ φ (t (n + 1)) = 0 := fun n => by
    induction n with
    | zero =>
      have := hT (t 0)
      rw [Fintype.sum_option, s3, Finset.sum_congr rfl fun b _ => s1 0 b, t0, h1] at this
      refine ⟨t0 ▸ h1, ?_⟩
      have e : ((p : ℂ) + 1) * φ (t 1) = 0 := by simp at this; linear_combination this
      exact (mul_eq_zero.1 e).resolve_left (by exact_mod_cast p.succ_ne_zero)
    | succ n ih =>
      have := hT (t (n + 1))
      rw [Fintype.sum_option, s2, Finset.sum_congr rfl fun b _ => s1 (n + 1) b, ih.1, ih.2] at this
      exact ⟨ih.2, by simpa [pc] using this⟩
  have zz : ∀ (m : ℤ) g, φ g = 0 → φ (g * sc _ hp ^ m) = 0 := fun m g hg => by
    induction m with
    | zero => simpa
    | succ m ih => rw [_root_.zpow_add_one, ← mul_assoc, hz, ih, mul_zero]
    | pred m ih =>
      have := hz (g * sc _ hp ^ (-(m : ℤ) - 1))
      rw [mul_assoc, ← _root_.zpow_add_one, sub_add_cancel, ih] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hω
  have ex {x : Fv F v} (hx : x ≠ 0) : ∃ m : ℤ, ‖x / (p : Fv F v) ^ m‖ = 1 := by
    obtain ⟨k, hk⟩ := exists_norm_zpow hx
    refine ⟨-k, ?_⟩
    rw [norm_div, norm_zpow, hv, hk, residueCard_eq_prime h hp hv, _root_.inv_zpow', neg_neg, div_self (by positivity)]
  have dia {e d : Fv F v} (he : e ≠ 0) (hd : d ≠ 0) (le : ‖e‖ ≤ ‖d‖) : φ (d2 e d he hd) = 0 := by
    obtain ⟨m, hm⟩ := ex hd
    obtain ⟨n, hn⟩ := ex (div_ne_zero he hd)
    have n0 : 0 ≤ n := by
      rw [norm_div, norm_zpow, hv, div_eq_one_iff_eq (by positivity), _root_.inv_zpow'] at hn
      have : (p : ℝ) ^ (-n) ≤ 1 := by
        rw [← hn, norm_div]; exact div_le_one_of_le₀ le (norm_nonneg _)
      have := (zpow_le_one_iff_right₀ (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)).1 this
      omega
    lift n to ℕ using n0
    have pm : (p : Fv F v) ^ m ≠ 0 := zpow_ne_zero _ p0
    refine Eq.trans ?_ ((hr (d2 (e / d / p ^ (n : ℤ) * (d / p ^ m)) (d / p ^ m)
      (by simp [he, hd, pm, p0]) (by simp [hd, pm])) (d2_K (by rw [norm_mul, hn, hm, mul_one]) hm)
      _).trans (zz m _ (a n).1))
    congr 1
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, scz]
    simp [t, d2_val]
    constructor <;> field_simp
  have core (g : GL (Fin 2) (Fv F v)) (m : ∀ i j, ‖g.val i j‖ ≤ ‖g.val 1 1‖) : φ g = 0 := by
    have dn := g.det_ne_zero
    have hd : g.val 1 1 ≠ 0 := fun e => dn (by
      have this (i j : Fin 2) : g.val i j = 0 := norm_le_zero_iff.1 (by simpa [e] using m i j)
      simp [det_fin_two, this])
    have q (i j) : ‖g.val i j / g.val 1 1‖ ≤ 1 := by
      rw [norm_div]; exact div_le_one_of_le₀ (m i j) (norm_nonneg _)
    rw [gauss g hd, hl _ (nn_K (q 0 1)), hr _ (nl_mem_integralGL (q 1 0))]
    exact dia (div_ne_zero dn hd) hd (by
      rw [show g.val.det / g.val 1 1 = g.val 0 0 - g.val 1 0 / g.val 1 1 * g.val 0 1 by
        rw [det_fin_two]; field_simp]
      exact norm_sub_le_of_le_local (m 0 0) (mul_le' (q 1 0) (m 0 1)))
  obtain ⟨⟨i, j⟩, -, hm⟩ := Finset.exists_max_image Finset.univ
    (fun x : Fin 2 × Fin 2 => ‖g.val x.1 x.2‖) Finset.univ_nonempty
  have hm' (a b) : ‖g.val a b‖ ≤ ‖g.val i j‖ := hm (a, b) (Finset.mem_univ _)
  have L (g : GL (Fin 2) (Fv F v)) (a b) : (ww _ * g).val a b = g.val a.rev b := by
    fin_cases a <;> simp [ww_val_eq_swap_matrix, Matrix.mul_apply]
  have R (g : GL (Fin 2) (Fv F v)) (a b) : (g * ww _).val a b = g.val a b.rev := by
    fin_cases b <;> simp [ww_val_eq_swap_matrix, Matrix.mul_apply]
  fin_cases i <;> fin_cases j
  · rw [← hr _ weylElement_mem_integralGL, ← hl _ weylElement_mem_integralGL]; exact core _ fun a b => by rw [L, L, R, R]; exact hm' _ _
  · rw [← hl _ weylElement_mem_integralGL]; exact core _ fun a b => by rw [L, L]; exact hm' _ _
  · rw [← hr _ weylElement_mem_integralGL]; exact core _ fun a b => by rw [R, R]; exact hm' _ _
  · exact core _ hm'
end MaassForm
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {p : ℕ} {v : Pl F} {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  (u : Y) (s r : ℂ)
def cp (x : ℝ) (z : ℂ) : ℂ := (x : ℂ) ^ z
theorem complexPow_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℂ) : cp (x * y) z = cp x z * cp y z := by
  rw [cp, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx hy]; rfl
theorem complexPow_add {x : ℝ} (hx : x ≠ 0) (z w : ℂ) : cp x (z + w) = cp x z * cp x w :=
  Complex.cpow_add _ _ (by simpa using hx)
theorem complexPow_one (z : ℂ) : cp 1 z = 1 := by simp [cp]
def Cov (f : GL (Fin 2) (Fv F v) → Y) : Prop := ∀ b : GL (Fin 2) (Fv F v), b.val 1 0 = 0 → ∀ g,
  f (b * g) = (cp ‖b.val 0 0‖ s * cp ‖b.val 1 1‖ (s + r)) • f g
def bottomRowNorm (g : GL (Fin 2) (Fv F v)) : ℝ := max ‖g.val 1 0‖ ‖g.val 1 1‖
def f0 (g : GL (Fin 2) (Fv F v)) : Y := (cp ‖g.val.det‖ s * cp (bottomRowNorm g) r) • u
variable (p) in
open Classical in
def en (n : ℕ) (g : GL (Fin 2) (Fv F v)) : Y :=
  if ‖g.val 1 0‖ ≤ (p : ℝ)⁻¹ ^ n * ‖g.val 1 1‖ then (cp ‖g.val.det‖ s * cp ‖g.val 1 1‖ r) • u else 0
section b
variable {b : GL (Fin 2) (Fv F v)} (hb : b.val 1 0 = 0) (g : GL (Fin 2) (Fv F v))
include hb
theorem b_row (j) : (b * g).val 1 j = b.val 1 1 * g.val 1 j := by simp [Matrix.mul_apply, hb]
theorem b_det : ‖(b * g).val.det‖ = ‖b.val 0 0‖ * ‖b.val 1 1‖ * ‖g.val.det‖ := by
  rw [Units.val_mul, det_mul, det_fin_two b.val, hb, mul_zero, sub_zero, norm_mul, norm_mul]
theorem b_ne : 0 < ‖b.val 1 1‖ := norm_pos_iff.2 fun h => b.det_ne_zero (by simp [det_fin_two, hb, h])
end b
theorem f0_cov : Cov s r (f0 (v := v) u s r) := fun b hb g => by
  have e : bottomRowNorm (b * g) = ‖b.val 1 1‖ * bottomRowNorm g := by
    rw [bottomRowNorm, b_row hb, b_row hb, norm_mul, norm_mul, bottomRowNorm, mul_max_of_nonneg _ _ (norm_nonneg _)]
  rw [f0, f0, e, b_det hb, smul_smul, complexPow_mul (by positivity) (norm_nonneg _),
    complexPow_mul (norm_nonneg _) (norm_nonneg _), complexPow_mul (y := bottomRowNorm g) (norm_nonneg _) (le_max_of_le_left (norm_nonneg _)),
    complexPow_add (b_ne hb).ne']
  congr 1; ring
theorem cov_en (n) : Cov s r (en (v := v) p u s r n) := fun b hb g => by
  rw [en, en, b_row hb, b_row hb, norm_mul, norm_mul, b_det hb, mul_left_comm]
  simp only [mul_le_mul_iff_right₀ (b_ne hb)]
  split_ifs
  · rw [smul_smul, complexPow_mul (by positivity) (norm_nonneg _), complexPow_mul (norm_nonneg _) (norm_nonneg _),
      complexPow_mul (norm_nonneg _) (norm_nonneg _), complexPow_add (b_ne hb).ne']
    congr 1; ring
  · simp
theorem bottomRowNorm_le {k : GL (Fin 2) (Fv F v)} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) (g) : bottomRowNorm (g * k) ≤ bottomRowNorm g := by
  have this (j) : ‖(g * k).val 1 j‖ ≤ bottomRowNorm g := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, mul_comm (g.val 1 1)]
    exact norm_add_le_of_le_local (mul_le' ((mem_integralGLSubgroup.1 hk).1 _ _) (le_max_left _ _))
      (mul_le' ((mem_integralGLSubgroup.1 hk).1 _ _) (le_max_right _ _))
  exact max_le (this 0) (this 1)
theorem bottomRowNorm_K {k : GL (Fin 2) (Fv F v)} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) (g) : bottomRowNorm (g * k) = bottomRowNorm g :=
  (bottomRowNorm_le hk g).antisymm (by simpa using bottomRowNorm_le (inv_mem hk) (g * k))
theorem bottomRowNorm_one : bottomRowNorm (1 : GL (Fin 2) (Fv F v)) = 1 := by simp [bottomRowNorm]
theorem f0_K {k : GL (Fin 2) (Fv F v)} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) : rt k (f0 u s r) = f0 u s r :=
  funext fun g => by
    rw [rightTranslate_apply₂, f0, f0, bottomRowNorm_K hk, Units.val_mul, det_mul, norm_mul, norm_det_integralGLSubgroup hk, mul_one]
theorem f0_one : f0 u s r (1 : GL (Fin 2) (Fv F v)) = u := by simp [f0, bottomRowNorm_one, complexPow_one]
section gen
variable (h : IsRat F) (hp : p.Prime) (hv : ‖(p : Fv F v)‖ = (p : ℝ)⁻¹)
def ta : GL (Fin 2) (Fv F v) := d2 (p : Fv F v)⁻¹ 1 (by simpa using hp.ne_zero) one_ne_zero
include hv
theorem ta0 (g : GL (Fin 2) (Fv F v)) : ‖(g * ta hp).val 1 0‖ = p * ‖g.val 1 0‖ := by
  have : (g * ta hp).val 1 0 = (p : Fv F v)⁻¹ * g.val 1 0 := by
    simp [ta, d2_val, Matrix.mul_apply, mul_comm]
  rw [this, norm_mul, norm_inv, hv, inv_inv]
omit hv in
theorem ta1 (g : GL (Fin 2) (Fv F v)) : (g * ta hp).val 1 1 = g.val 1 1 := by
  simp [ta, d2_val, Matrix.mul_apply]
theorem tad (g : GL (Fin 2) (Fv F v)) : ‖(g * ta hp).val.det‖ = p * ‖g.val.det‖ := by
  rw [Units.val_mul, det_mul, norm_mul, mul_comm]
  simp [ta, d2_val, hv]
theorem rt_ta_en (n) : rt (ta hp) (en (v := v) p u s r n) = cp p s • en p u s r (n + 1) := by
  have pr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  funext g
  rw [rightTranslate_apply₂, Pi.smul_apply, en, en, ta0 hp hv, ta1, tad hp hv, pow_succ', mul_assoc,
    complexPow_mul pr.le (norm_nonneg _)]
  simp only [le_inv_mul_iff₀ pr]
  split_ifs
  · rw [smul_smul, mul_assoc]
  · simp
include h
theorem rightTranslate_spherical_value : rt (ta hp) (f0 (v := v) u s r) - (cp p s * cp p r) • f0 u s r =
    (cp p s * (1 - cp p r)) • en p u s r 1 := by
  have pr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
  funext g
  have m : ‖g.val 1 0‖ ≤ p * ‖g.val 1 0‖ := le_mul_of_one_le_left (norm_nonneg _) p1
  rw [Pi.sub_apply, rightTranslate_apply₂, Pi.smul_apply, Pi.smul_apply, en, f0, f0, bottomRowNorm, bottomRowNorm, ta0 hp hv, ta1,
    tad hp hv, pow_one, complexPow_mul pr.le (norm_nonneg _)]
  simp only [le_inv_mul_iff₀ pr]
  split_ifs with c
  · rw [max_eq_right c, max_eq_right (m.trans c), smul_smul, smul_smul, ← sub_smul]
    congr 1; ring
  · have : ‖g.val 1 1‖ ≤ ‖g.val 1 0‖ := not_lt.1 fun l => c (by
      have d0 : 0 < ‖g.val 1 1‖ := (norm_nonneg _).trans_lt l
      have l' : ‖g.val 1 0 / g.val 1 1‖ < 1 := by rw [norm_div]; exact (div_lt_one d0).2 l
      have := (norm_le_inv_prime_or_eq_one h hp hv l'.le).resolve_right l'.ne
      rwa [norm_div, div_le_iff₀ d0, le_inv_mul_iff₀ pr] at this)
    rw [max_eq_left this, max_eq_left (this.trans m), complexPow_mul pr.le (norm_nonneg _), smul_smul,
      ← sub_smul, smul_zero]
    rw [show ∀ a b c d : ℂ, a * b * (c * d) - a * c * (b * d) = 0 from fun a b c d => by ring, zero_smul]
include hp in
theorem en_succ_mem_of_rightInvariant (hr : cp p r ≠ 1) {W : Submodule ℂ (GL (Fin 2) (Fv F v) → Y)} (hW : IsRightInvariantSpace W)
    (h0 : f0 u s r ∈ W) (n : ℕ) : en p u s r (n + 1) ∈ W := by
  have ne : cp p s ≠ 0 := by simp [cp, hp.ne_zero]
  induction n with
  | zero =>
    refine (W.smul_mem_iff (mul_ne_zero ne (sub_ne_zero.2 hr.symm))).1 ?_
    rw [zero_add, ← rightTranslate_spherical_value u s r h hp hv]
    exact sub_mem (hW _ _ h0) (W.smul_mem _ h0)
  | succ n ih => exact (W.smul_mem_iff ne).1 (rt_ta_en u s r hp hv _ ▸ hW _ _ ih)
end gen
end MaassForm
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {p : ℕ} {v : Pl F} {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  {u : Y} {s r : ℂ}
def K0 (v : Pl F) (e : ℝ) (he : 0 ≤ e) : Subgroup (GL (Fin 2) (Fv F v)) where
  carrier := {k | k ∈ IntegralGLSubgroup v (Fin 2) ∧ ‖k.val 1 0‖ ≤ e}
  one_mem' := ⟨one_mem _, by simpa using he⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    exact norm_add_le_of_le_local (mul_le' ((mem_integralGLSubgroup.1 hb.1).1 _ _) ha.2) (mul_le' ((mem_integralGLSubgroup.1 ha.1).1 _ _) hb.2)⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
    have : (a⁻¹).val 1 0 = a.val.det⁻¹ * -a.val 1 0 := by
      rw [coe_units_inv, Matrix.inv_def, adjugate_fin_two, Ring.inverse_eq_inv']; simp
    rw [this, norm_mul, norm_inv, norm_det_integralGLSubgroup ha.1, norm_neg, inv_one, one_mul]
    exact ha.2⟩
theorem borel_K (g : GL (Fin 2) (Fv F v)) :
    ∃ b : GL (Fin 2) (Fv F v), ∃ k ∈ IntegralGLSubgroup v (Fin 2), b.val 1 0 = 0 ∧ g = b * k := by
  obtain ⟨u, μ, k, hkK, hu, rfl⟩ := iwasawa_GL g
  refine ⟨_, k, hkK, ?_, rfl⟩
  have := hu 1 0 (by decide)
  simp [Units.val_mul, tμ, dg, this]
theorem gen_mem (h : IsRat F) (hp : p.Prime) (hv : ‖(p : Fv F v)‖ = (p : ℝ)⁻¹) (hr : cp p r ≠ 1)
    (hu : ∀ x : Y, ∃ a : ℂ, x = a • u) {W : Submodule ℂ (GL (Fin 2) (Fv F v) → Y)} (hW : IsRightInvariantSpace W)
    (h0 : f0 u s r ∈ W) {f : GL (Fin 2) (Fv F v) → Y} (hs : FSmooth f) (hc : Cov s r f) : f ∈ W := by
  obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL (IsOpen.mem_nhds hs (show (1 : GL (Fin 2) (Fv F v)) ∈ {h | rt h f = f}
    from rightTranslate_one₃ f))
  have e0 : 0 ≤ (p : ℝ)⁻¹ ^ (m + 1) := by positivity
  have e1 : (p : ℝ)⁻¹ ^ (m + 1) < 1 := pow_lt_one₀ (by positivity) (inv_lt hp) m.succ_ne_zero
  have q := residueCard_eq_prime h hp hv
  let J := (K0 v _ e0).subgroupOf (IntegralGLSubgroup v (Fin 2))
  have o : IsOpen (K0 v _ e0 : Set (GL (Fin 2) (Fv F v))) :=
    Subgroup.isOpen_mono (H₁ := PrincipalCongruenceSubgroupGL v (Fin 2) (m + 1)) (fun k hk =>
      ⟨principalCongruenceSubgroupGL_le₄ _ hk, by simpa [q] using hk.1 1 0⟩) (principalCongruenceSubgroupGL_open _)
  have : Finite (IntegralGLSubgroup v (Fin 2) ⧸ J) :=
    Subgroup.quotient_finite_of_isOpen J (o.preimage continuous_subtype_val)
  have := Fintype.ofFinite (IntegralGLSubgroup v (Fin 2) ⧸ J)
  have d1 {k} (hk : k ∈ K0 v _ e0) : ‖k.val 1 1‖ = 1 := by
    have := bottomRowNorm_K hk.1 1
    rw [one_mul, bottomRowNorm_one, bottomRowNorm] at this
    exact ((max_eq_iff.1 this).resolve_left fun a => (hk.2.trans_lt e1).ne a.1).1
  have inv {k0 k} (hk0 : k0 ∈ K0 v _ e0) (hk : k ∈ IntegralGLSubgroup v (Fin 2)) : f (k0 * k) = f k := by
    have d0 : k0.val 1 1 ≠ 0 := norm_ne_zero_iff.1 (by rw [d1 hk0]; exact one_ne_zero)
    have x : ‖k0.val 1 0 / k0.val 1 1‖ ≤ (p : ℝ)⁻¹ ^ (m + 1) := by
      rw [norm_div, d1 hk0, div_one]; exact hk0.2
    have j : nl (k0.val 1 0 / k0.val 1 1) ∈ PrincipalCongruenceSubgroupGL v (Fin 2) (m + 1) :=
      mem_principalCongruenceSubgroupGL_iff.2 ⟨nl_mem_integralGL (x.trans e1.le), fun a b => by
        rw [q, nl_val_eq_lowerUnipotent]
        fin_cases a <;> fin_cases b
        exacts [by simpa using e0, by simpa using e0, by simpa using x, by simpa using e0]⟩
    have e := gauss k0 d0
    set b := nn (k0.val 0 1 / k0.val 1 1) * d2 _ _ (div_ne_zero k0.det_ne_zero d0) d0 with hb
    have b0 : b.val 1 0 = 0 := by simp [hb, nn_val, d2_val]
    have b1 : ‖b.val 1 1‖ = 1 := by rw [← d1 hk0]; simp [hb, nn_val, d2_val]
    have b2 : ‖b.val 0 0‖ = 1 := by
      have : b.val 0 0 = k0.val.det / k0.val 1 1 := by simp [hb, nn_val, d2_val]
      rw [this, norm_div, d1 hk0, norm_det_integralGLSubgroup hk0.1, div_one]
    have c := congrFun (hm _ (principalCongruenceSubgroupGL_anti (Nat.le_succ m) (principalCongruenceSubgroupGL_conj (inv_mem hk) j))) k
    rw [rightTranslate_apply₂, inv_inv, ← mul_assoc, mul_inv_cancel_left] at c
    rw [e, ← mul_assoc (nn _), ← hb, mul_assoc, hc b b0, b1, b2, complexPow_one, complexPow_one, one_mul, one_smul, c]
  choose a ha using fun c : IntegralGLSubgroup v (Fin 2) ⧸ J => hu (f (c.out.1)⁻¹)
  have : f = ∑ c, a c • rt c.out.1 (en p u s r (m + 1)) := by
    funext g
    obtain ⟨b, k, hk, hb, rfl⟩ := borel_K g
    simp only [Finset.sum_apply, Pi.smul_apply, rightTranslate_apply₂, mul_assoc, cov_en u s r _ b hb, hc b hb]
    simp only [smul_comm (a _), ← Finset.smul_sum]
    congr 1
    let c0 : IntegralGLSubgroup v (Fin 2) ⧸ J := QuotientGroup.mk (⟨k, hk⟩⁻¹)
    have mem (c : IntegralGLSubgroup v (Fin 2) ⧸ J) : k * c.out.1 ∈ K0 v _ e0 ↔ c0 = c := by
      conv_rhs => rw [← c.out_eq', QuotientGroup.eq, inv_inv]
      rfl
    rw [Finset.sum_eq_single c0 (fun c _ ne => ?_) (by simp)]
    · have k0 := (mem c0).2 rfl
      rw [en, d1 k0, norm_det_integralGLSubgroup k0.1, mul_one, if_pos k0.2, complexPow_one, complexPow_one, one_mul, one_smul, ← ha,
        ← inv (inv_mem k0) hk, _root_.mul_inv_rev, inv_mul_cancel_right]
    · rw [en, if_neg, smul_zero]
      exact fun l => ne ((mem c).1 ⟨mul_mem hk c.out.2, l.trans (mul_le_of_le_one_right e0
        ((mem_integralGLSubgroup.1 (mul_mem hk c.out.2)).1 1 1))⟩).symm
  rw [this]
  exact W.sum_mem fun c _ => W.smul_mem _ (hW _ _ (en_succ_mem_of_rightInvariant u s r h hp hv hr hW h0 m))
theorem cov_hecke (h : IsRat F) (hp : p.Prime) (hv : ‖(p : Fv F v)‖ = (p : ℝ)⁻¹)
    {f : GL (Fin 2) (Fv F v) → Y} (hc : Cov s r f) (hk : ∀ k ∈ IntegralGLSubgroup v (Fin 2), rt k f = f) :
    ∑ i, rt (al _ p hp i) f = (cp (p : ℝ)⁻¹ (s + r) + p * cp (p : ℝ)⁻¹ s) • f ∧
    rt (sc _ hp) f = (cp (p : ℝ)⁻¹ s * cp (p : ℝ)⁻¹ (s + r)) • f := by
  have hk' : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin 2), f (g * k) = f g := fun g k h => congrFun (hk k h) g
  have h1 : ∑ i, f (al _ p hp i) = (cp (p : ℝ)⁻¹ (s + r) + p * cp (p : ℝ)⁻¹ s) • f 1 := by
    rw [Fintype.sum_option, add_smul]
    congr 1
    · have := hc (al _ p hp none) rfl 1
      rw [mul_one] at this
      rw [this, heckeCosetRepresentative_none]; simp [hv, complexPow_one]
    · have : ∀ b : Fin p, f (al _ p hp (some b)) = cp (p : ℝ)⁻¹ s • f 1 := fun b => by
        have := hc (al _ p hp (some b)) rfl 1
        rw [mul_one] at this
        rw [this, heckeCosetRepresentative_some]; simp [hv, complexPow_one]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  constructor
  · funext g
    obtain ⟨b, k, hkK, hb0, rfl⟩ := borel_K g
    obtain ⟨σ, hσ⟩ := coset_perm h hp hv hkK
    have h3 : ∀ i, f (k * al _ p hp i) = f (al _ p hp (σ i)) := fun i => by
      rw [← hk' (al _ p hp (σ i)) _ (hσ i), mul_inv_cancel_left]
    have h4 : f k = f 1 := by simpa using hk' 1 k hkK
    simp only [Finset.sum_apply, rightTranslate_apply₂, Pi.smul_apply]
    simp only [mul_assoc b, hc _ hb0, h3, h4]
    rw [← Finset.smul_sum, Equiv.sum_comp σ fun i => f (al _ p hp i), h1, smul_comm]
  · funext g
    rw [rightTranslate_apply₂, ← sc_comm, hc _ (by simp [sc_val]), sc_val]
    simp [hv]
end MaassForm
end
end
section
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory Topology CongruenceSubgroup
open scoped MatrixGroups TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.HeckeIntegralRelation
section
variable {F : Type} [Field F] [NumberField F] {p : ℕ} {v : Pl F}
abbrev β2 : Blocks 2 := ⟨2, id, monotone_id, Function.surjective_id⟩
instance β2u (i : Fin β2.r) : Unique (β2.B i) := ⟨⟨⟨i, rfl⟩⟩, fun a => Subtype.ext a.2⟩
def f2 (v : Pl F) : Fam 2 v := ⟨β2, fun i => TemperedForms.trivSq v (β2.B i)⟩
theorem mem_f2 {s t : ℂ} {f} : f ∈ (f2 v).InducedFamilySpace ![s - 1 / 2, t + 1 / 2] ↔ FSmooth f ∧ Cov s (t - s) f := by
  have key (l : ∀ i : Fin β2.r, GL (β2.B i) (Fv F v)) (b : GL (Fin 2) (Fv F v)) (hl : β2.HasLeviComponent l b) (x : (f2 v).Y) :
      (∏ i : Fin β2.r, (‖(l i).val.det‖ : ℂ) ^ ((![s - 1 / 2, t + 1 / 2] : Fin 2 → ℂ) i + β2.rho i)) •
        PiTensorProduct.map (fun i => ((f2 v).δ i).π (l i)) x =
      (cp ‖b.val 0 0‖ s * cp ‖b.val 1 1‖ (s + (t - s))) • x := by
    have hd : ∀ a : Fin β2.r, (l a).val.det = b.val a a := fun a => by
      rw [det_eq_elem_of_subsingleton _ ⟨a, rfl⟩, ← hl.2]
    have r0 : β2.rho (0 : Fin 2) = 1 / 2 := by
      simp only [Blocks.rho, β2, Finset.card_filter, Fin.sum_univ_two]; simp
    have r1 : β2.rho (1 : Fin 2) = -1 / 2 := by
      simp only [Blocks.rho, β2, Finset.card_filter, Fin.sum_univ_two]; simp
    have e1 : PiTensorProduct.map (fun i => ((f2 v).δ i).π (l i)) = 1 := PiTensorProduct.map_one
    simp only [hd]
    erw [Fin.prod_univ_two, r0, r1, e1]
    rw [cp, cp]
    congr 3
    · simp
    · simp; ring
  refine Fam.mem_Pi.trans (and_congr_right fun _ => ⟨fun H b hb g => ?_, fun H l b g hl => ?_⟩)
  · obtain ⟨l, hl⟩ := Blocks.exists_hasLeviComponent (β := β2) (p := b) fun a c h => by
      fin_cases a <;> fin_cases c
      · exact absurd h (lt_irrefl _)
      · exact absurd h (by decide)
      · exact hb
      · exact absurd h (lt_irrefl _)
    exact (H l b g hl).trans (key l b hl _)
  · exact (H b (hl.1 1 0 (show (0 : Fin 2) < 1 by decide)) g).trans (key l b hl _).symm
theorem exists_par (hp : p.Prime) (c : ℂ) {ω : ℂ} (hω : ω ≠ 0) : ∃ s t : ℂ, t.re + 1 ≤ s.re ∧
    cp (p : ℝ)⁻¹ t + p * cp (p : ℝ)⁻¹ s = c ∧ cp (p : ℝ)⁻¹ s * cp (p : ℝ)⁻¹ t = ω := by
  have pc : (p : ℂ) ≠ 0 := by simpa using hp.ne_zero
  have pr : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.pos)
  have ex {a : ℂ} (ha : a ≠ 0) : ∃ t, cp (p : ℝ)⁻¹ t = a := by
    have l : Complex.log (((p : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_log pr.le]
      exact_mod_cast (Real.log_neg pr (inv_lt hp)).ne
    refine ⟨Complex.log a / Complex.log (((p : ℝ)⁻¹ : ℝ) : ℂ), ?_⟩
    rw [cp, Complex.cpow_def_of_ne_zero (by exact_mod_cast pr.ne'), mul_div_cancel₀ _ l,
      Complex.exp_log ha]
  have rt : ∃ X Z : ℂ, ‖Z‖ ≤ ‖X‖ ∧ X + Z = c ∧ X * Z = p * ω := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 2 - 4 * (p * ω)) two_pos
    rcases le_total ‖(c - w) / 2‖ ‖(c + w) / 2‖ with h | h
    · exact ⟨_, _, h, by ring, by linear_combination (-1 / 4) * hw⟩
    · exact ⟨_, _, h, by ring, by linear_combination (-1 / 4) * hw⟩
  obtain ⟨X, Z, le, h1, h2⟩ := rt
  have ne := mul_ne_zero_iff.1 (h2 ▸ mul_ne_zero pc hω)
  obtain ⟨t, ht⟩ := ex ne.1
  obtain ⟨s, hs⟩ := ex (div_ne_zero ne.2 pc)
  refine ⟨s, t, ?_, by rw [ht, hs, ← h1]; field_simp, by rw [ht, hs]; field_simp; linear_combination h2⟩
  have n (z : ℂ) : ‖cp (p : ℝ)⁻¹ z‖ = (p : ℝ)⁻¹ ^ z.re := Complex.norm_cpow_eq_rpow_re_of_pos pr z
  refine (Real.rpow_le_rpow_left_iff_of_base_lt_one pr (inv_lt hp)).1 ?_
  rw [Real.rpow_add pr, Real.rpow_one, ← n, ← n, ht, hs, norm_div, Complex.norm_natCast, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right le pr.le
theorem sphQuo (h : IsRat F) (hp : p.Prime) (hv : ‖(p : Fv F v)‖ = (p : ℝ)⁻¹)
    (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v)) (hρ : ρ.Good) {y : ρ.Y} (hy : y ≠ 0)
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin 2), ρ.π k y = y) {c : ℂ} (hc : ∑ i, ρ.π (al _ p hp i) y = c • y) :
    ∃ (𝔣 : Fam 2 v) (z : Fin 𝔣.β.r → ℂ), Function.Injective 𝔣.β.blk ∧
    (∀ i g, (𝔣.δ i).π g = 1) ∧ (Antitone fun i => (z i).re) ∧ AutomorphicComparison.Quo (𝔣.InducedFamilySpace z) ρ := by
  obtain ⟨ω, hω⟩ := WhittakerFunctionals.schur_gen ρ.π hρ.1 hρ.2 (ρ.π (sc _ hp)) fun g => by
    rw [← map_mul, ← map_mul, sc_comm]
  have ω0 : ω ≠ 0 := by
    rintro rfl
    have : ρ.π ((sc _ hp)⁻¹ * sc _ hp) y = 0 := by rw [map_mul, hω]; simp
    exact hy (by simpa using this)
  obtain ⟨s, t, le, e1, e2⟩ := exists_par hp c ω0
  refine ⟨f2 v, ![s - 1 / 2, t + 1 / 2], Function.injective_id, fun _ _ => rfl, ?_, ?_⟩
  · refine Fin.antitone_iff_succ_le.2 fun i => ?_
    fin_cases i; simp; linarith
  let e : (f2 v).Y ≃ₗ[ℂ] ℂ := (PiTensorProduct.constantBaseRingEquiv (Fin 2) ℂ).toLinearEquiv
  let u := e.symm 1
  have hu (x : (f2 v).Y) : ∃ a : ℂ, x = a • u := ⟨e x, e.injective (by simp [u])⟩
  have u0 : u ≠ 0 := by simp [u]
  let σ := ((f2 v).isRightInvariantSpace_inducedFamilySpace ![s - 1 / 2, t + 1 / 2]).rep
  have m0 : f0 u s (t - s) ∈ (f2 v).InducedFamilySpace ![s - 1 / 2, t + 1 / 2] := mem_f2.2
    ⟨smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, fun k hk => f0_K u s _ hk⟩, f0_cov u s _⟩
  have sm : Smooth σ := fun ξ => by
    convert (show IsOpen _ from Fam.smooth_of_mem_inducedFamilySpace ξ.2) using 2
    exact funext fun g => propext Subtype.ext_iff
  have x0 : (⟨_, m0⟩ : (f2 v).InducedFamilySpace _) ≠ 0 := fun z => u0 (by
    rw [← f0_one (v := v) u s (t - s)]; exact congrFun (congrArg Subtype.val z) 1)
  have xK : ∀ k ∈ IntegralGLSubgroup v (Fin 2), σ k ⟨_, m0⟩ = ⟨_, m0⟩ := fun k hk => Subtype.ext (f0_K u s _ hk)
  obtain ⟨H1, H2⟩ := cov_hecke h hp hv (f0_cov (v := v) u s (t - s)) fun k hk => f0_K u s _ hk
  rw [add_sub_cancel] at H1 H2
  rw [e1] at H1
  rw [e2] at H2
  have xT : ∑ i, σ (al _ p hp i) ⟨_, m0⟩ = c • ⟨_, m0⟩ := Subtype.ext (by
    rw [Submodule.coe_sum]; exact H1)
  have xZ : σ (sc _ hp) ⟨_, m0⟩ = ω • ⟨_, m0⟩ := Subtype.ext H2
  obtain ⟨l, l1, lK⟩ := exists_inv_form (IntegralGLSubgroup v (Fin 2)) hρ.1 hy hK
  obtain ⟨m, m1, mK⟩ := exists_inv_form (IntegralGLSubgroup v (Fin 2)) sm x0 xK
  have eq := sph_unique h hp hv (φ := fun g => l (ρ.π g y) - m (σ g ⟨_, m0⟩)) (c := c) ω0
    (fun k hk g => by simp only [map_mul, Module.End.mul_apply, lK k hk, mK k hk])
    (fun k hk g => by simp only [map_mul, Module.End.mul_apply, hK k hk, xK k hk])
    (fun g => by
      simp only [map_mul, Module.End.mul_apply, hω, xZ, LinearMap.smul_apply, Module.End.one_apply,
        map_smul, smul_eq_mul, mul_sub])
    (fun g => by
      simp only [map_mul, Module.End.mul_apply, Finset.sum_sub_distrib, ← map_sum, hc, xT, map_smul,
        smul_eq_mul, mul_sub])
    (by simp only [map_one, Module.End.one_apply, l1, m1, sub_self])
  have hr : cp p (t - s) ≠ 1 := fun z => by
    have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have := congrArg norm z
    rw [cp, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), norm_one] at this
    exact (Real.rpow_lt_one_of_one_lt_of_neg p1 (by simp; linarith)).ne this
  obtain ⟨T, T1, T2⟩ := exists_intertw hρ.2 l1 (fun g => sub_eq_zero.1 (eq g)) fun W hW => by
    let S := Submodule.span ℂ (Set.range fun g => rt g (f0 (v := v) u s (t - s)))
    have hS : IsRightInvariantSpace S := fun g f hf => by
      refine Submodule.span_induction (p := fun f _ => rt g f ∈ S) ?_ S.zero_mem
        (fun _ _ _ _ a b => S.add_mem a b) (fun a _ _ b => S.smul_mem a b) hf
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨g * k, (rightTranslate_rightTranslate _ _ _).symm⟩
    have le : S ≤ W.map (Submodule.subtype _) := Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩; exact ⟨_, hW g, rfl⟩)
    refine eq_top_iff.2 fun f _ => ?_
    obtain ⟨f', h1, h2⟩ := le (gen_mem h hp hv hr hu hS (Submodule.subset_span ⟨1, rightTranslate_one₃ _⟩)
      (mem_f2.1 f.2).1 (mem_f2.1 f.2).2)
    exact Subtype.ext h2 ▸ h1
  obtain ⟨T', hT'⟩ := LinearMap.exists_extend T
  have ev (f) : T' f.1 = T f := LinearMap.congr_fun hT' f
  refine ⟨T', eq_top_iff.2 fun a _ => ?_, fun g f hf => ?_⟩
  · obtain ⟨f, rfl⟩ : a ∈ LinearMap.range T := T1 ▸ Submodule.mem_top
    exact ⟨f.1, f.2, ev f⟩
  · exact (ev (σ g ⟨f, hf⟩)).trans ((T2 g _).trans (congrArg _ (ev ⟨f, hf⟩).symm))
end
section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
theorem bound_gen' (hF : IsRat F) (spec : GL2CuspidalSpectrumDiscrete F S0) (flath : FlathGL2 F S0)
    (RC : ∀ (ρ : CuspFin F S0 (Fin 2)) (v : Pf F S0) (c : LocComp ρ v) (𝔣 : Fam 2 v.1)
      (z : Fin 𝔣.β.r → ℂ), (Antitone fun i => (z i).re) → AutomorphicComparison.Quo (𝔣.InducedFamilySpace z) (AutomorphicComparison.localComponentRep c) →
      ∀ i, (z i).re = 0) {p : ℕ} (hp : p.Prime)
    (v : Pf F S0) (hv : ‖(p : Fv F v.1)‖ = (p : ℝ)⁻¹) {φ : AdelicGL2NormOne F S0 → ℂ} (hφ : IsBoundedCuspFormGL2 φ)
    (ne : φ ≠ 0) (J : Subgroup (GL (Fin 2) (Af F S0)))
    (hJ : IsOpen (J : Set (GL (Fin 2) (Af F S0))))
    (sm : ∀ l ∈ J, ∀ y, IsNormOneLift l y → rt y φ = φ) (hK : ∀ k ∈ IntegralGLSubgroup v.1 (Fin 2), localToFiniteAdelicGL₂ v k ∈ J) (c : ℂ)
    (hT : ∀ y : Option (Fin p) → AdelicGL2NormOne F S0, (∀ i, IsNormOneLift (localToFiniteAdelicGL₂ v (al _ p hp i)) (y i)) →
      ∑ i, rt (y i) φ = c • φ) : ‖c‖ ≤ 2 * Real.sqrt p := by
  obtain ⟨ρ, R, hx⟩ := spec φ hφ ne
  have fx : ∀ l ∈ J, ∀ y, IsNormOneLift l y → R.B.ρ y (R.pr φ) = R.pr φ := fun l hl y hy => by
    rw [← R.eqv φ y hφ, sm l hl y hy]
  have ls := locallySmooth_of_fixed_by_open R.B _ J hJ fx
  obtain ⟨q, hq, e1⟩ := R.fin _ hx ls
  obtain ⟨cc, hc⟩ := flath ρ v
  obtain ⟨q', hq', e2⟩ := hc _ hq
  have act : ∀ g y, IsNormOneLift (localToFiniteAdelicGL₂ v g) y → cc.π g (q' (q (R.pr φ))) = q' (q (R.pr (rt y φ))) :=
    fun g y hy => ((congrArg (fun x => q' (q x)) (R.eqv φ y hφ)).trans
      ((congrArg q' (e1 _ _ y ls hy)).trans (e2 g _ _ (finitePlaceEmbeddingGL_spec v g)))).symm
  have hk : ∀ k ∈ IntegralGLSubgroup v.1 (Fin 2), cc.π k (q' (q (R.pr φ))) = q' (q (R.pr φ)) := fun k hk => by
    obtain ⟨y, hy⟩ := exists_lift (localToFiniteAdelicGL₂ v k)
    rw [act k y hy, sm _ (hK k hk) y hy]
  have hT' : ∑ i, cc.π (al _ p hp i) (q' (q (R.pr φ))) = c • q' (q (R.pr φ)) := by
    choose y hy using fun i => exists_lift (localToFiniteAdelicGL₂ v (al (Fv F v.1) p hp i))
    have := congrArg (fun f => q' (q (R.pr f))) (hT y hy)
    simp only [map_sum, map_smul] at this
    exact (Finset.sum_congr rfl fun i _ => act _ _ (hy i)).trans this
  obtain ⟨𝔣, z, hb, hδ, hz, hQ⟩ := sphQuo hF hp hv (AutomorphicComparison.localComponentRep cc) ⟨cc.smooth, cc.irr⟩ hq' hk hT'
  exact stBound F hF p hp v.1 hv (AutomorphicComparison.localComponentRep cc) 𝔣 z _ c hb hδ (RC ρ v cc 𝔣 z hz hQ) hQ hq' hk hT'
end
theorem ramOf' : (∀ v₀, GL2CuspidalSpectrumDiscrete RatAsTotallyRealField.K {v₀}) → (∀ v₀, FlathGL2 RatAsTotallyRealField.K {v₀}) → AutomorphicComparison.RamanujanBoundLowRank → Ramanujan := by
  intro G1 G2 RC N χ lam f p hp a h0 hpN hf ha
  obtain ⟨v, v₀, hne, hv, ho, hN⟩ := (stArith.2 _ stArith.1).2.2 p hp
  obtain ⟨w⟩ : Nonempty (InfinitePlace RatAsTotallyRealField.K) := inferInstance
  obtain ⟨δ, c, d⟩ := exists_delta hp hpN
  have hi := inv_of (S0 := {v₀}) (w := w) stArith stArith.1 (lev_one h0) hf.toIsMaass
  let v' : Pf RatAsTotallyRealField.K {v₀} := ⟨v, by simpa using hne⟩
  have b := bound_gen' stArith.1 (G1 v₀) (G2 v₀)
    (fun ρ v c 𝔣 z => RC RatAsTotallyRealField v₀ 2 ρ v c 𝔣 z (by norm_num)) hp v' hv
    (cb2 (w := w) stArith stCuspQ stArith.1 (lev_one h0) hf.toIsMaass)
    (ad_ne stArith stArith.1 (lev_one h0) hf.toIsMaass) (KlA {v₀} {1} N) (isOpen_adelicLevelSubgroup h0)
    (fun l hl y hy => funext fun g => (ad_lift hi hy g.1).trans
      (ad_right hi (one_prod_mem_positiveLevelSubgroup hl) (by rw [rR_one_prod_eq_one, one_smul]) _))
    (fun k hk => mem_adelicLevelSubgroup.2 fun u => by
      by_cases e : u = v'
      · subst e; rw [(finitePlaceEmbeddingGL_spec _ k).1]; exact Kl_unr (hN N hpN) hk
      · rw [(finitePlaceEmbeddingGL_spec v' k).2 u e]; exact one_mem _)
    (Real.sqrt p * a) fun y hy => funext fun g => by
      rw [Finset.sum_apply]
      exact (Finset.sum_congr rfl fun i _ => ad_lift hi (hy i) g.1).trans
        (ad_hecke hp (v := v') hv ho (hN N hpN) c d stArith.1 h0 hf ha g.1)
  have s : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp.pos)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg s.le, mul_comm] at b
  exact le_of_mul_le_mul_right b s
end MaassForm
end
end
