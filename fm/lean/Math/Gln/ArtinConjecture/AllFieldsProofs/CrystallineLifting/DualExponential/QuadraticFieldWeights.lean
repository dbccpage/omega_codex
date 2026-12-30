import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws

open Filter Topology

noncomputable section
namespace ArtinAllFieldsProofs.CharacterEulerCharacteristic

open ArtinSoluble.P ArtinSoluble.P.PadicPeriodWeights
open PadicHodge (Γ Qp epsL)

variable {p : ℕ} [Fact p.Prime]

theorem quad_facts {K : ArtinSoluble.L.PField p}
    (hK : K = IntermediateField.adjoin ℚ_[p] {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1}) :
    IsExt 2 K.fixingSubgroup ∧ K.fixingSubgroup.index = 2 ∧
      ∀ s, Over 2 s (1 : ZMod 2) ↔ s ∉ K.fixingSubgroup := by
  have p1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have n0 : 0 < p ^ 2 - 1 := by
    have := Nat.one_lt_pow (two_ne_zero) (Fact.out : p.Prime).one_lt; omega
  have iff0 : ∀ s : Γ p, s ∈ K.fixingSubgroup ↔ Over 2 s 0 := fun s => by
    constructor
    · intro hs x hx
      have hxK : x ∈ K := by
        rcases eq_or_ne x 0 with rfl | x0
        · exact K.zero_mem
        rw [hK]
        refine IntermediateField.subset_adjoin _ _ (mul_right_cancel₀ x0 (?_ : x ^ (p ^ 2 - 1) * x = 1 * x))
        rw [← pow_succ, Nat.sub_add_cancel p1, one_mul, hx]
      simpa using (K.mem_fixingSubgroup_iff s).1 hs x hxK
    · intro o
      refine (K.mem_fixingSubgroup_iff s).2 fun x hx => ?_
      rw [hK] at hx
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
        have e : x ^ p ^ 2 = x := by
          conv_lhs => rw [← Nat.sub_add_cancel p1, pow_succ, show x ^ (p ^ 2 - 1) = 1 from hx, one_mul]
        simpa using o x e
      | algebraMap q => exact s.commutes q
      | add a b _ _ ha hb => rw [map_add, ha, hb]
      | inv a _ ha => rw [map_inv₀, ha]
      | mul a b _ _ ha hb => rw [map_mul, ha, hb]
  have fdK : FiniteDimensional ℚ_[p] K := by
    rw [hK]
    have : Finite {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1} :=
      ((Polynomial.nthRootsFinset (p ^ 2 - 1) (1 : PadicAlgCl p)).finite_toSet.subset fun x hx => by
        simpa [Polynomial.mem_nthRootsFinset n0] using hx).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨d, sur, hd⟩ := exists_overHom p 2
  have ker : K.fixingSubgroup = d.ker := SetLike.ext fun s => by rw [iff0, hd, MonoidHom.mem_ker, ofAdd_zero]
  refine ⟨⟨K.fixingSubgroup_isOpen, fun g hg => (iff0 g).1 hg⟩, ?_, fun s => ?_⟩
  · rw [ker, Subgroup.index_ker, MonoidHom.range_eq_top.2 sur, Subgroup.card_top]
    exact Nat.card_zmod 2
  · rw [hd, ker, MonoidHom.mem_ker]
    have z : ∀ a : Multiplicative (ZMod 2), a = Multiplicative.ofAdd 1 ↔ a ≠ 1 := by decide
    exact z _

variable {H : Subgroup (Γ p)}

theorem isChar_one : IsChar H (1 : Γ p → (Qp p)ˣ) :=
  ⟨fun _ _ _ _ => (mul_one 1).symm, continuousOn_const⟩

theorem eta_facts (ho : IsOpen (H : Set (Γ p))) (idx : H.index = 2) {χ u₀ u₁ η : Γ p → (Qp p)ˣ} {s₁ : Γ p}
    (hs₁ : s₁ ∉ H) (cχ : PadicHodge.IsRepL H (PadicHodge.dgL fun _ : Fin 1 => χ))
    (ht1 : PadicHodge.HasHT H (PadicHodge.dgL fun _ : Fin 1 => χ) 1 {-1})
    (hts : ∀ t ∉ H, PadicHodge.HasHT H (PadicHodge.dgL fun _ : Fin 1 => χ) t {0})
    (c₀ : PadicHodge.IsRepL H (PadicHodge.dgL fun _ : Fin 1 => u₀)) (i₀ : ∀ g ∈ H, PadicHodge.Deg g 0 0 → u₀ g = 1)
    (c₁ : PadicHodge.IsRepL H (PadicHodge.dgL fun _ : Fin 1 => u₁)) (i₁ : ∀ g ∈ H, PadicHodge.Deg g 0 0 → u₁ g = 1)
    {a b : ℤ} (e : ∀ g, η g = (χ g * (χ (s₁⁻¹ * g * s₁))⁻¹) ^ (2 * (a - b)) * (epsL g ^ b * u₁ g) * (epsL g ^ a * u₀ g)⁻¹) :
    IsChar H η ∧ wt η 1 = ((a - b : ℤ) : Qp p) ∧ (∀ t ∉ H, wt η t = ((-3 * (a - b) : ℤ) : Qp p)) ∧
      (∀ t ∈ H, wt η t = ((a - b : ℤ) : Qp p)) := by
  have toChar : ∀ {μ : Γ p → (Qp p)ˣ}, PadicHodge.IsRepL H (PadicHodge.dgL fun _ : Fin 1 => μ) → IsChar H μ := fun c =>
    (PadicHodge.isLocalRep_diagonal_iff.1 c).2 0
  have hχ := toChar cχ
  have nrm := Subgroup.normal_of_index_eq_two idx
  have hcj : IsChar H fun g => χ (s₁⁻¹ * g * s₁) := by
    have m : ∀ g ∈ H, s₁⁻¹ * g * s₁ ∈ H := fun g hg => nrm.conj_mem' g hg s₁
    refine ⟨fun g hg k hk => ?_, hχ.2.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn m⟩
    rw [← hχ.1 _ (m g hg) _ (m k hk)]
    group
  have w0 : ∀ {μ : Γ p → (Qp p)ˣ}, IsChar H μ → (∀ g ∈ H, PadicHodge.Deg g 0 0 → μ g = 1) → ∀ s, wt μ s = 0 := fun hμ i s =>
    HasWt.wt_eq ((isHom_log hμ ho).hasWt_unram ho fun g hg d => by simp [logOf, i g hg d])
  have wχ1 : wt χ 1 = 1 := by simpa using weight_eq_neg_of_hodgeTateWeight ho hχ (fun g _ => by simp [PadicHodge.dgL]) ht1
  have wχn : ∀ t ∉ H, wt χ t = 0 := fun t m => by simpa using weight_eq_neg_of_hodgeTateWeight ho hχ (fun g _ => by simp [PadicHodge.dgL]) (hts t m)
  have wχm : ∀ t ∈ H, wt χ t = 1 := fun t m => by rw [← one_mul t, hχ.wt_mul_right ho m, wχ1]
  have wcj : ∀ s, wt (fun g => χ (s₁⁻¹ * g * s₁)) s = wt χ (s * s₁) := fun s => wtHom_conj (l := logOf χ) s₁
  have E : η = (χ * (fun g => χ (s₁⁻¹ * g * s₁))⁻¹) ^ (2 * (a - b)) * (epsL ^ b * u₁) * (epsL ^ a * u₀)⁻¹ :=
    funext fun g => by simpa using e g
  have hu₀ := toChar c₀
  have hu₁ := toChar c₁
  have hμ := DeRhamPeriods₂.char_mul hχ (DeRhamPeriods₂.char_inv hcj)
  have he : IsChar H (epsL : Γ p → (Qp p)ˣ) := isChar_eps
  have h1 := DeRhamPeriods₂.char_mul (DeRhamPeriods₂.char_zpow hμ (2 * (a - b))) (DeRhamPeriods₂.char_mul (DeRhamPeriods₂.char_zpow he b) hu₁)
  have h2 := DeRhamPeriods₂.char_inv (DeRhamPeriods₂.char_mul (DeRhamPeriods₂.char_zpow he a) hu₀)
  have W : ∀ s, wt η s = (2 * (a - b) : ℤ) * (wt χ s - wt χ (s * s₁)) + b - a := fun s => by
    rw [E, wt_mul ho h1 h2, wt_inv ho (DeRhamPeriods₂.char_mul (DeRhamPeriods₂.char_zpow he a) hu₀),
      wt_mul ho (DeRhamPeriods₂.char_zpow hμ _) (DeRhamPeriods₂.char_mul (DeRhamPeriods₂.char_zpow he b) hu₁), wt_mul ho (DeRhamPeriods₂.char_zpow he b) hu₁,
      wt_mul ho (DeRhamPeriods₂.char_zpow he a) hu₀, wt_zpow ho hμ, wt_mul ho hχ (DeRhamPeriods₂.char_inv hcj), wt_inv ho hcj, wt_zpow ho he,
      wt_zpow ho he, wt_eps, w0 hu₀ i₀, w0 hu₁ i₁, wcj]
    ring
  have Wm : ∀ t ∈ H, wt η t = ((a - b : ℤ) : Qp p) := fun t m => by
    rw [W, wχm t m, wχn (t * s₁) (by rwa [H.mul_mem_cancel_left m])]; push_cast; ring
  refine ⟨E ▸ DeRhamPeriods₂.char_mul h1 h2, Wm 1 H.one_mem, fun t m => ?_, Wm⟩
  rw [W, wχn t m, wχm (t * s₁) ((Subgroup.mul_mem_iff_of_index_two idx).2 ⟨fun q => absurd q m, fun q => absurd q hs₁⟩)]
  push_cast; ring

end ArtinAllFieldsProofs.CharacterEulerCharacteristic
