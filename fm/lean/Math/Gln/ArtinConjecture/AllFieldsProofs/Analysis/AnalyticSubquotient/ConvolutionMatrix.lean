import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.PadicSums
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Filter Topology
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc
open ArtinSoluble.C.Rec (Pole)

namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvMat
variable {p : ℕ} [Fact p.Prime]

theorem mem_Z2 {x : PadicAlgCl p} : x ∈ Z2 p ↔ x ∈ Q2 p ∧ ‖x‖ ≤ 1 := Iff.rfl

theorem dvd_of_norm_le {z : Z2 p} {e : ℕ} (h : ‖(z : PadicAlgCl p)‖ ≤ ((p : ℝ)⁻¹) ^ e) : (p : Z2 p) ^ e ∣ z := by
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := LocalModelProperties.norm_p (PadicAlgCl p)
  have hpos : (0 : ℝ) < ((p : ℝ)⁻¹) ^ e := pow_pos (inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)) e
  have hw : (z : PadicAlgCl p) / (p : PadicAlgCl p) ^ e ∈ Z2 p := by
    refine mem_Z2.2 ⟨div_mem (mem_Z2.1 z.2).1 (pow_mem (natCast_mem _ p) e), ?_⟩
    rw [norm_div, norm_pow, hpn]
    exact div_le_one_of_le₀ h hpos.le
  refine ⟨⟨_, hw⟩, Subtype.ext ?_⟩
  have : (((p : Z2 p) ^ e * ⟨_, hw⟩ : Z2 p) : PadicAlgCl p) = (p : PadicAlgCl p) ^ e * ((z : PadicAlgCl p) / (p : PadicAlgCl p) ^ e) := by
    push_cast; rfl
  rw [this, mul_div_cancel₀ _ (pow_ne_zero e hp0)]

theorem ppos : (0 : ℝ) < ((p : ℝ)⁻¹) := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem eventually_dvd_of_tendsto {κ : Type} {l : Filter κ} {f : κ → Z2 p} (hf : Tendsto f l (𝓝 0)) (e : ℕ) :
    ∀ᶠ k in l, (p : Z2 p) ^ e ∣ f k := by
  have h1 : Tendsto (fun k => (f k : PadicAlgCl p)) l (𝓝 0) := by
    have := (continuous_subtype_val.tendsto (0 : Z2 p)).comp hf
    simpa [Function.comp_def] using this
  exact (Metric.tendsto_nhds.1 h1 _ (pow_pos (ppos (p := p)) e)).mono fun k hk =>
    dvd_of_norm_le (by rw [dist_zero_right] at hk; exact hk.le)

theorem neg_dvd_iff' {z : Z2 p} {e : ℕ} : (p : Z2 p) ^ e ∣ -z ↔ (p : Z2 p) ^ e ∣ z := dvd_neg

variable (𝔈 : Curve p) {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
def evalHom (b : Pole p ι) : C.Rec.M p ι →+ ℂ_[p] where
  toFun f := f b
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_evalHom (b : Pole p ι) : Continuous (evalHom (p := p) b) :=
  AddMonoidHomClass.continuous_of_bound (evalHom b) 1 fun f => by
    rw [one_mul]; exact C.Rec.Symb.apply_le f b

theorem mat_mul_hasSum {X Y : Matrix ι ι (Q2 p)} (hX : IsUnit X) (hY : IsUnit Y) (a b : Pole p ι) :
    HasSum (fun c => (((𝔈.mat X a c * 𝔈.mat Y c b : Z2 p) : PadicAlgCl p) : ℂ_[p]))
      (((𝔈.mat (X * Y) a b : Z2 p) : PadicAlgCl p) : ℂ_[p]) := by
  have h1 := ((C.Rec.M.hasSum_single (𝔈.pull X (C.Rec.M.single a))).mapL (𝔈.pull Y)).map (evalHom b) (continuous_evalHom b)
  rw [𝔈.coe_mat (hX.mul hY), 𝔈.pull_mul hX hY]
  convert h1 using 1
  · funext c
    simp only [Function.comp_apply, map_smul, evalHom, AddMonoidHom.coe_mk]
    rw [Subring.coe_mul, UniformSpace.Completion.coe_mul, 𝔈.coe_mat hX, 𝔈.coe_mat hY]
    rfl
  · rfl

theorem mat_mul_spec {X Y : Matrix ι ι (Q2 p)} (hX : IsUnit X) (hY : IsUnit Y) (a b : Pole p ι) (e : ℕ) :
    ∀ᶠ s in atTop, (p : Z2 p) ^ e ∣ 𝔈.mat (X * Y) a b - ∑ c ∈ s, 𝔈.mat X a c * 𝔈.mat Y c b := by
  have h := Metric.tendsto_nhds.1 (mat_mul_hasSum 𝔈 hX hY a b) _ (pow_pos (ppos (p := p)) e)
  refine h.mono fun s hs => ?_
  rw [← dvd_neg, neg_sub]
  refine dvd_of_norm_le ?_
  rw [dist_eq_norm] at hs
  refine le_of_lt (lt_of_eq_of_lt ?_ hs)
  let φ : Z2 p →+* ℂ_[p] := UniformSpace.Completion.coeRingHom.comp (Z2 p).subtype
  have hφ (z : Z2 p) : φ z = ((z : PadicAlgCl p) : ℂ_[p]) := rfl
  have : ∑ c ∈ s, (((𝔈.mat X a c * 𝔈.mat Y c b : Z2 p) : PadicAlgCl p) : ℂ_[p]) - (((𝔈.mat (X * Y) a b : Z2 p) : PadicAlgCl p) : ℂ_[p])
      = φ (∑ c ∈ s, 𝔈.mat X a c * 𝔈.mat Y c b - 𝔈.mat (X * Y) a b) := by
    symm; exact (map_sub φ _ _).trans (congrArg (· - _) (map_sum φ _ _))
  rw [this, hφ, PadicComplex.norm_extends p]

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvMat

namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvMat
open ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvPsum
variable {p : ℕ} [Fact p.Prime] (𝔈 : Curve p) {ι : Type} [Fintype ι] [DecidableEq ι] {B : Type} [Ring B] (j : Z2 p →+* B)

omit [Fintype ι] [DecidableEq ι] in
theorem j_dvd {z : Z2 p} {e : ℕ} (h : (p : Z2 p) ^ e ∣ z) : (p : B) ^ e ∣ j z := by
  simpa only [map_pow, map_natCast] using map_dvd j h

theorem mat_null_B {X : Matrix ι ι (Q2 p)} (hX : IsUnit X) (a : Pole p ι) : IsPadicNull p (fun b => j (𝔈.mat X a b)) :=
  fun e => (eventually_dvd_of_tendsto (𝔈.null_mat hX a) e).mono fun _ h => j_dvd j h

theorem mat_mul_B {X Y : Matrix ι ι (Q2 p)} (hX : IsUnit X) (hY : IsUnit Y) (a b : Pole p ι) :
    HasPadicSum p (fun c => j (𝔈.mat X a c) * j (𝔈.mat Y c b)) (j (𝔈.mat (X * Y) a b)) :=
  fun e => (mat_mul_spec 𝔈 hX hY a b e).mono fun _ h => by
    simpa only [map_sub, map_sum, map_mul] using j_dvd j h

theorem isUnit_mulMat {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (F : Model 𝔈 K) (g h : GL (Fin N) K) :
    IsUnit (F.mulMat g.1 h.1) := by
  refine ⟨⟨F.mulMat g.1 h.1, F.mulMat g⁻¹.1 h⁻¹.1, ?_, ?_⟩, rfl⟩
  · rw [F.mulMat_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, inv_mul_cancel, Units.val_one, F.mulMat_one]
  · rw [F.mulMat_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, inv_mul_cancel, Units.val_one, F.mulMat_one]

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvMat
