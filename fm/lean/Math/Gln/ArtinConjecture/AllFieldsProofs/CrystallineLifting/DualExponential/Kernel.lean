import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Exponential
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DualExponential.EulerCharacteristic

open Filter Topology
open scoped TensorProduct

noncomputable section
namespace ArtinAllFieldsProofs.CharacterEulerCharacteristic

open ArtinSoluble ArtinSoluble.P ArtinSoluble.P.DeRhamPeriods₂ ArtinSoluble.P.PadicPeriodWeights
open PadicHodge (Γ Qp BdR epsL σD)

variable {p : ℕ} [Fact p.Prime]

def Coef (K : ArtinSoluble.L.PField p) (x : ArtinSoluble.P.BdRScalarExtension p) : Prop :=
  x ∈ Submodule.span ℤ_[p] {y : ArtinSoluble.P.BdRScalarExtension p | ∃ (a : Qp p) (b : BdR p), a ∈ K ∧ y = a ⊗ₜ b}

theorem coef_alg {K : ArtinSoluble.L.PField p} {a : Qp p} (ha : a ∈ K) : Coef K (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) a) :=
  Submodule.subset_span ⟨a, 1, ha, rfl⟩

theorem coef_smul {K : ArtinSoluble.L.PField p} {a : Qp p} (ha : a ∈ K) {x : ArtinSoluble.P.BdRScalarExtension p} (hx : Coef K x) : Coef K (a • x) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨c, b, hc, rfl⟩ := h
    exact Submodule.subset_span ⟨a * c, b, K.mul_mem ha hc, by rw [TensorProduct.smul_tmul', smul_eq_mul]⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [smul_add]; exact Submodule.add_mem _ hu hv
  | smul r u _ hu => rw [smul_comm]; exact Submodule.smul_mem _ r hu

theorem cp_mul_of_fixing_coefficients {K : ArtinSoluble.L.PField p} {g : Γ p} (hg : g ∈ K.fixingSubgroup) (s : Γ p) {x : ArtinSoluble.P.BdRScalarExtension p} (hx : Coef K x) :
    cp (g * s) x = σD g (cp s x) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, b, ha, rfl⟩ := h
    rw [component_tmul, component_tmul, map_mul, galois_al, (K.mem_fixingSubgroup_iff g).1 hg a ha, PadicHodge.W.sD_mul]
  | zero => simp only [map_zero]
  | add u v _ _ hu hv => simp only [map_add, hu, hv]
  | smul r u _ hu =>
    rw [← IsScalarTower.algebraMap_smul (Qp p) r u, component_smul, component_smul, map_mul, galois_al, hu,
      IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), g.commutes]

variable {H : Subgroup (Γ p)} {η : Γ p → (Qp p)ˣ} {k : ℕ} {s₁ : Γ p}

theorem no_period (ho : IsOpen (H : Set (Γ p))) (idx : H.index = 2) (hη : IsChar H η) (hs₁ : s₁ ∉ H)
    (w0 : ∀ t ∈ H, wt η t = ((k : ℤ) : Qp p)) (w1 : ∀ t ∉ H, wt η t = ((-3 * k : ℤ) : Qp p))
    {τ τ' : ArtinSoluble.P.BdRScalarExtension p} (hτ : τ ∈ ee p) (hττ : τ * τ' = 1) {μ : Γ p → (Qp p)ˣ}
    (hga : ∀ g ∈ H, ga g τ = (μ g : Qp p) • τ)
    (l0 : ∃ Ω : ℂ_[p], Ω ≠ 0 ∧ HasLeadingTerm₂ 1 (cp 1 τ) Ω) (l1 : ∃ Ω : ℂ_[p], Ω ≠ 0 ∧ HasLeadingTerm₂ (-1) (cp s₁ τ) Ω) :
    ¬ HasBePeriod H (ofChar (epsL / η)) := by
  intro B
  have hψ : IsChar H (epsL / η) := char_div isChar_eps hη
  obtain ⟨b, b0, e⟩ := hasBePeriod_iff_exists_isBeCoboundary.1 B
  obtain ⟨y, hy, i⟩ := exists_inv_mem_ee_of_cob_eq_zero ho hψ e.mem b0 fun g hg => by
    rw [← (ex_iff.1 e).2 g hg]; exact zero_smul ..
  have prop : ∀ (s g : Γ p) (n : ℤ), g ∈ H → (∃ Ω : ℂ_[p], Ω ≠ 0 ∧ HasLeadingTerm₂ n (cp s τ) Ω) →
      ∃ Ω : ℂ_[p], Ω ≠ 0 ∧ HasLeadingTerm₂ n (cp (s * g) τ) Ω := fun s g n hg ⟨Ω, o, l⟩ =>
    ⟨toPadicComplex₂ (μ g : Qp p) * Ω, mul_ne_zero ((map_ne_zero _).2 (μ g).ne_zero) o, by
      rw [← component_galoisAction, hga g hg, component_smul]; exact l.smul _⟩
  have pw : ∀ {n : ℤ} {x : BdR p} {Ω : ℂ_[p]}, HasLeadingTerm₂ n x Ω → ∀ m : ℕ, HasLeadingTerm₂ (n * m) (x ^ m) (Ω ^ m) := fun {n x Ω} l m => by
    induction m with
    | zero => simpa using leadingTerm_tt_one (p := p) 0
    | succ m ih => rw [pow_succ, pow_succ, Nat.cast_succ, mul_add, mul_one]; exact ih.mul l
  have all : ∀ s, cp s (y * τ ^ k) ∈ Fil p 1 := fun s => by
    obtain ⟨n, Ω, l, ne, w⟩ := e.order ho hψ b0 s
    obtain ⟨x, hx, li⟩ := l.inv ne
    obtain rfl : x = cp s y := left_inv_eq_right_inv hx (by rw [mul_comm, ← map_mul, i, map_one])
    rw [wt_epsL_div ho hη] at w
    rw [map_mul, map_pow]
    by_cases hs : s ∈ H
    · obtain ⟨Θ, _, lt⟩ := one_mul s ▸ prop 1 s 1 hs l0
      rw [w0 s hs] at w
      have : 1 - (k : ℤ) = -n := by exact_mod_cast w
      exact fil_le (li.mul (pw lt k)).mem (by omega)
    · have hm : s₁⁻¹ * s ∈ H := (Subgroup.mul_mem_iff_of_index_two idx).2
        ⟨fun q => absurd (by simpa using H.inv_mem q) hs₁, fun q => absurd q hs⟩
      obtain ⟨Θ, _, lt⟩ := mul_inv_cancel_left s₁ s ▸ prop s₁ _ (-1) hm l1
      rw [w1 s hs] at w
      have : 1 - (-3 * (k : ℤ)) = -n := by exact_mod_cast w
      exact fil_le (li.mul (pw lt k)).mem (by omega)
  obtain ⟨a, ha⟩ := exists_eq_smul_one_of_mem_ee (mul_mem hy (pow_mem hτ k)) fun s => fil_le (all s) (by omega)
  have a0 : a = 0 := by
    have := all 1
    rw [ha, component_smul, map_one, mul_one] at this
    exact (map_eq_zero _).1 ((leadingTerm_zero_al a).unique (fil_succ.1 this))
  have : (1 : ArtinSoluble.P.BdRScalarExtension p) = 0 := by
    calc (1 : ArtinSoluble.P.BdRScalarExtension p) = (y * b) * (τ * τ') ^ k := by rw [i, hττ, one_pow, one_mul]
    _ = (y * τ ^ k) * (b * τ' ^ k) := by rw [mul_pow]; ring
    _ = 0 := by rw [ha, a0, zero_smul, zero_mul]
  have := congrArg (cp (1 : Γ p)) this
  rw [map_one, map_zero] at this
  exact one_ne_zero this

theorem exp_line (odd : p ≠ 2) {K : ArtinSoluble.L.PField p} (hE : IsExt 2 K.fixingSubgroup) (idx : K.fixingSubgroup.index = 2)
    (ov : ∀ s, Over 2 s (1 : ZMod 2) ↔ s ∉ K.fixingSubgroup) (hη : IsChar K.fixingSubgroup η)
    (val : ∀ g ∈ K.fixingSubgroup, (η g : Qp p) ∈ K) (k0 : 0 < k)
    (w0 : ∀ t ∈ K.fixingSubgroup, wt η t = ((k : ℤ) : Qp p))
    (w1 : ∀ t ∉ K.fixingSubgroup, wt η t = ((-3 * k : ℤ) : Qp p)) (hs₁ : s₁ ∉ K.fixingSubgroup)
    {τ τ' : ArtinSoluble.P.BdRScalarExtension p} (hτ : τ ∈ ee p) (hττ : τ * τ' = 1) {μ : Γ p → (Qp p)ˣ}
    (hga : ∀ g ∈ K.fixingSubgroup, ga g τ = (μ g : Qp p) • τ)
    (l0 : ∃ Ω : ℂ_[p], Ω ≠ 0 ∧ HasLeadingTerm₂ 1 (cp 1 τ) Ω) (l1 : ∃ Ω : ℂ_[p], Ω ≠ 0 ∧ HasLeadingTerm₂ (-1) (cp s₁ τ) Ω)
    {b₀ : ArtinSoluble.P.BdRScalarExtension p} {c₀ : Γ p → Qp p} {Ω₀ : ℂ_[p]} {n : ℤ}
    (P : Pole K.fixingSubgroup η 1 n b₀ c₀ Ω₀) (kb : Coef K b₀) (hK₀ : ∀ g ∈ K.fixingSubgroup, c₀ g ∈ K)
    (nb₀ : c₀ ∉ B1 K.fixingSubgroup (ofChar η))
    {c : Γ p → Qp p} (hz : c ∈ Z1 K.fixingSubgroup (ofChar η)) (hK : ∀ g ∈ K.fixingSubgroup, c g ∈ K)
    (nb : c ∉ B1 K.fixingSubgroup (ofChar η))
    (hk : KerExpStar K.fixingSubgroup (ofChar η) (idem p 2 1) c) :
    ∃ (binf : ArtinSoluble.P.BdRScalarExtension p) (Ωinf : ℂ_[p]), Pole K.fixingSubgroup η 1 n binf c Ωinf ∧ Coef K binf := by
  obtain ⟨z⟩ := ArtinSoluble.P.Disc.nonempty_roots (p := p)
  have ho : IsOpen (K.fixingSubgroup : Set (Γ p)) := hE.1
  have hw : ∀ t ∉ K.fixingSubgroup, wt η t = -((3 * k : ℕ) : Qp p) := fun t m => by rw [w1 t m]; push_cast; ring
  obtain ⟨g₁, hg₁, η1⟩ : ∃ g ∈ K.fixingSubgroup, η g ≠ 1 := by
    by_contra! q
    have := (w0 1 (one_mem _)).symm.trans (wt_of_finOrder ho fun g hg => by rw [q g hg]; exact IsOfFinOrder.one)
    exact k0.ne' (by exact_mod_cast this)
  have ne : ∃ g ∈ K.fixingSubgroup, η g ≠ epsL g := by
    by_contra! q
    have := (w1 s₁ hs₁).symm.trans ((wt_congr ho q).trans wt_eps)
    have : (-3 * k : ℤ) = 1 := by exact_mod_cast this
    omega
  obtain ⟨h₁, hh₁, sep⟩ := ArtinSoluble.C.expStar_independent z odd ho hη (s := fun _ : Unit => s₁)
    (fun _ _ _ => rfl) (fun X => no_period ho idx hη hs₁ w0 w1 hτ hττ hga l0 l1 X.1) (fun _ => ⟨_, hw s₁ hs₁⟩) ()
  obtain ⟨L, Ω, o, LB, LZ⟩ := ArtinSoluble.C.expStar_linear z odd ho hη (hw s₁ hs₁)
  let δ : Γ p → Qp p := fun g => (η g : Qp p) - 1
  have δB : δ ∈ B1 K.fixingSubgroup (ofChar η) := ⟨1, fun g _ => by simp [δ, ofChar_apply]⟩
  have δZ : δ ∈ Z1 K.fixingSubgroup (ofChar η) := let ⟨_, e, _⟩ := ex_B1 δB; e.z1 ho hη
  have cZ := P.ex.z1 ho hη
  have L0 : ∀ {f}, f ∈ Z1 K.fixingSubgroup (ofChar η) → ArtinSoluble.C.expStar z η s₁ f = 0 → L f = 0 := fun hf q => by
    simpa using (div_eq_zero_iff.1 ((LZ _ hf).symm.trans q)).resolve_right o
  have Lc₀ : L c₀ = 0 := L0 cZ ((ArtinSoluble.P.DeRhamPeriods₂.star_eq_zero z ho hη (hw s₁ hs₁) cZ).2 ⟨_, P.ex.germ ho s₁⟩)
  have Lc : L c = 0 := L0 hz ((ArtinSoluble.C.kerExpStar_iff z odd ho hη two_pos hE
    (fun t ht => ⟨_, hw t ((ov t).1 ht)⟩) hz).1 hk s₁ ((ov s₁).2 hs₁))
  have Lh : L h₁ ≠ 0 := fun q => (sep ()).not.2 (not_not.2 rfl) (by simp [LZ _ hh₁, q])
  obtain ⟨a, a0, rel⟩ := euler_dep ho hη ne ![δ, c₀, c, h₁]
    (Fin.forall_fin_succ.2 ⟨δZ, Fin.forall_fin_succ.2 ⟨cZ, Fin.forall_fin_succ.2 ⟨hz, Fin.forall_fin_succ.2 ⟨hh₁, (·.elim0)⟩⟩⟩⟩)
    (by rw [idx, Fintype.card_fin]; norm_num)
  simp only [Fin.sum_univ_four, Matrix.cons_val] at rel
  have a3 : a 3 = 0 := by
    have := LB (a 0 • δ + a 1 • c₀ + a 2 • c + a 3 • h₁) ⟨0, fun g hg => by simp [rel g hg]⟩
    simpa [LB _ δB, Lc₀, Lc, Lh] using this
  have d1 : δ g₁ ≠ 0 := sub_ne_zero.2 fun q => η1 (Units.val_eq_one.1 q)
  have b1 : ∀ {f : Γ p → Qp p} (B : Qp p), (∀ g ∈ K.fixingSubgroup, f g = B * δ g) →
      f ∈ B1 K.fixingSubgroup (ofChar η) := fun B q => ⟨B, fun g hg => by rw [q g hg, ofChar_apply]; simp [δ]; ring⟩
  have a2 : a 2 ≠ 0 := by
    intro a2
    have a1 : a 1 = 0 := by
      by_contra a1
      refine nb₀ (b1 (-(a 0 / a 1)) fun g hg => ?_)
      have := rel g hg
      rw [a2, a3] at this
      field_simp
      linear_combination this
    have := rel g₁ hg₁
    simp [a1, a2, a3, d1] at this
    exact a0 (funext fun i => by fin_cases i <;> assumption)
  have cf : ∀ g ∈ K.fixingSubgroup, c g = -(a 1 / a 2) * c₀ g + -(a 0 / a 2) * δ g := fun g hg => by
    have := rel g hg
    rw [a3] at this
    field_simp
    linear_combination this
  generalize -(a 1 / a 2) = A at cf
  generalize -(a 0 / a 2) = B at cf
  have A0 : A ≠ 0 := fun q => nb (b1 B fun g hg => by rw [cf g hg, q, zero_mul, zero_add])
  obtain ⟨g₂, hg₂, det⟩ : ∃ g ∈ K.fixingSubgroup, c₀ g * δ g₁ - c₀ g₁ * δ g ≠ 0 := by
    by_contra! q
    refine nb₀ (b1 (c₀ g₁ / δ g₁) fun g hg => ?_)
    field_simp
    linear_combination q g hg
  have dK : ∀ g ∈ K.fixingSubgroup, δ g ∈ K := fun g hg => K.sub_mem (val g hg) K.one_mem
  have AK : A ∈ K := by
    have e : A = (c g₂ * δ g₁ - c g₁ * δ g₂) / (c₀ g₂ * δ g₁ - c₀ g₁ * δ g₂) := by
      rw [eq_div_iff det, cf g₂ hg₂, cf g₁ hg₁]; ring
    rw [e]
    exact K.div_mem (K.sub_mem (K.mul_mem (hK g₂ hg₂) (dK g₁ hg₁)) (K.mul_mem (hK g₁ hg₁) (dK g₂ hg₂)))
      (K.sub_mem (K.mul_mem (hK₀ g₂ hg₂) (dK g₁ hg₁)) (K.mul_mem (hK₀ g₁ hg₁) (dK g₂ hg₂)))
  have BK : B ∈ K := by
    have e : B = (c g₁ - A * c₀ g₁) / δ g₁ := by rw [eq_div_iff d1, cf g₁ hg₁]; ring
    rw [e]
    exact K.div_mem (K.sub_mem (hK g₁ hg₁) (K.mul_mem AK (hK₀ g₁ hg₁))) (dK g₁ hg₁)
  refine ⟨algebraMap _ _ B + A • b₀, toPadicComplex₂ A * Ω₀, ⟨⟨add_mem (algebraMap_mem _ B) (Subalgebra.smul_mem _ P.ex.mem A),
    fun g hg s => ?_⟩, P.neg, (P.ld.smul A).congr (m := 0) ?_ P.neg, mul_ne_zero ((map_ne_zero _).2 A0) P.ne,
    fun t h => ?_⟩, Submodule.add_mem _ (coef_alg BK) (coef_smul AK kb)⟩
  · simp only [map_add, component_algebraMap, component_smul, cf g hg, δ, map_mul, map_sub, map_one]
    linear_combination al A * P.ex.eq g hg s
  · rw [map_add, component_algebraMap, component_smul, add_sub_cancel_right]; exact (leadingTerm_zero_al B).mem
  · rw [map_add, component_algebraMap, component_smul]; exact add_mem (leadingTerm_zero_al B).mem (fil_smul A (P.only t h))

end ArtinAllFieldsProofs.CharacterEulerCharacteristic
