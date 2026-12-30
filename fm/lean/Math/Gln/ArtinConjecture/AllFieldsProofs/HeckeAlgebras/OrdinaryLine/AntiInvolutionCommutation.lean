import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.Lemmas
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_LineEig
open UnitarySimilitudeShimura

variable {Γ : Type} [Group Γ] {J : Subgroup Γ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {π : Representation ℂ Γ V}

def ind (J : Subgroup Γ) (t g : Γ) : ℤ := if (g : Γ ⧸ J) ∈ MulAction.orbit J (t : Γ ⧸ J) then 1 else 0

def hkG (π : Representation ℂ Γ V) (J : Subgroup Γ) (g : Γ) : Module.End ℂ V :=
  π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) J g)

def subgroupFixedVectors₂ (π : Representation ℂ Γ V) (J : Subgroup Γ) : Submodule ℂ V := ⨅ g : J, LinearMap.ker (π g.1 - 1)

theorem mem_orb {t g : Γ} : (g : Γ ⧸ J) ∈ MulAction.orbit J (t : Γ ⧸ J) ↔ ∃ a ∈ J, ∃ b ∈ J, g = a * t * b := by
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    exact ⟨a, ha, (a * t)⁻¹ * g, QuotientGroup.eq.1 h, by group⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨⟨a, ha⟩, (QuotientGroup.mk_mul_of_mem _ hb).symm⟩

theorem ind_ne {t g : Γ} : ind J t g ≠ 0 ↔ ∃ a ∈ J, ∃ b ∈ J, g = a * t * b := by
  unfold ind
  split_ifs with h
  · simpa using mem_orb.1 h
  · simpa using fun a ha b hb e => h (mem_orb.2 ⟨a, ha, b, hb, e⟩)

theorem smul_mem_orb {g : J} {x a : Γ ⧸ J} : g • x ∈ MulAction.orbit J a ↔ x ∈ MulAction.orbit J a := by
  rw [← MulAction.orbit_eq_iff, MulAction.orbit_smul, MulAction.orbit_eq_iff]

theorem indicator_isHeckeFunction_of_finite {t : Γ} (hf : (MulAction.orbit J (t : Γ ⧸ J)).Finite) : HFn J (ind J t) := by
  refine ⟨fun a ha g => ⟨?_, ?_⟩, hf.subset fun δ hδ => ?_⟩
  · have : ((a * g : Γ) : Γ ⧸ J) ∈ MulAction.orbit J (t : Γ ⧸ J) ↔
        (g : Γ ⧸ J) ∈ MulAction.orbit J (t : Γ ⧸ J) :=
      smul_mem_orb (g := (⟨a, ha⟩ : J)) (x := (g : Γ ⧸ J))
    simp only [ind, this]
  · simp only [ind, QuotientGroup.mk_mul_of_mem _ ha]
  · simpa [ind] using hδ

theorem mem_subgroupFixedVectors {m : V} : m ∈ subgroupFixedVectors₂ π J ↔ ∀ j ∈ J, π j m = m := by
  simp [subgroupFixedVectors₂, sub_eq_zero]

theorem doubleCosetOperator_eq_zero_of_infinite {t : Γ} (hf : ¬ (MulAction.orbit J (t : Γ ⧸ J)).Finite) : hkG π J t = 0 := by
  have : ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id Γ) J t = 0 := by
    refine finsum_mem_eq_zero_of_infinite fun h => hf (h.subset fun x hx => ⟨hx, ?_⟩)
    simp
  rw [hkG, this, map_zero]

theorem doubleCosetOperator_eq_sum_of_finite {t : Γ} (hf : (MulAction.orbit J (t : Γ ⧸ J)).Finite) (m : V) :
    hkG π J t m = ∑ δ ∈ hf.toFinset, π δ.out m := by
  rw [hkG, ArithmeticGroupCohomology.dbl, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun δ _ => ?_
  simp

theorem hecke_indicator_eq_doubleCosetOperator {t : Γ} (hf : (MulAction.orbit J (t : Γ ⧸ J)).Finite) (m : V) :
    UnitarySimilitudeShimura.hk J π (ind J t) m = hkG π J t m := by
  rw [CC.heckeOperator_apply_of_finite π (indicator_isHeckeFunction_of_finite hf).2, doubleCosetOperator_eq_sum_of_finite hf, finsum_eq_sum_of_support_subset (s := hf.toFinset)]
  · refine Finset.sum_congr rfl fun δ hδ => ?_
    rw [Set.Finite.mem_toFinset] at hδ
    simp [ind, hδ]
  · intro δ hδ
    simp only [Set.Finite.coe_toFinset]
    by_contra h
    exact hδ (by simp [ind, h])

theorem hk_mem {t : Γ} {m : V} (hm : m ∈ subgroupFixedVectors₂ π J) : hkG π J t m ∈ subgroupFixedVectors₂ π J := by
  by_cases hf : (MulAction.orbit J (t : Γ ⧸ J)).Finite
  swap; · simp [doubleCosetOperator_eq_zero_of_infinite hf]
  refine mem_subgroupFixedVectors.2 fun j hj => ?_
  rw [doubleCosetOperator_eq_sum_of_finite hf, map_sum]
  refine Finset.sum_equiv (MulAction.toPerm (⟨j, hj⟩ : J)) (fun δ => ?_) fun δ _ => ?_
  · simp only [Set.Finite.mem_toFinset]
    exact smul_mem_orb.symm
  · obtain ⟨k, hk, e⟩ := CC.out_smul (K := J) j δ
    show _ = π (j • δ).out m
    rw [e, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, mem_subgroupFixedVectors.1 hm k hk]

theorem Ev_mul {y : V} (hy : ∀ k ∈ J, π k y = y) {φ : Γ → ℤ} (hφ : HFn J φ) (X : Γ ⧸ J →₀ ℤ) :
    CC.CosetLinearCombination π y (CC.CosetHeckeOperator J φ X) = CC.CosetLinearCombination π (UnitarySimilitudeShimura.hk J π φ y) X := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | single x c =>
    rw [show Finsupp.single x c = c • Finsupp.single x (1 : ℤ) by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, map_zsmul, map_zsmul]
    congr 1
    have hs : (Function.support fun δ : Γ ⧸ J =>
        φ δ.out • Finsupp.single ((x.out * δ.out : Γ) : Γ ⧸ J) (1 : ℤ)).Finite := hφ.2.subset fun δ h => by
      simp only [Function.mem_support, Set.mem_ofPred_eq] at h ⊢
      exact fun h' => h (by rw [h', zero_smul])
    rw [CC.CosetLinearCombination, CC.CosetHeckeOperator, Finsupp.linearCombination_single, one_smul, map_finsum _ hs]
    have e : ∀ δ : Γ ⧸ J, (Finsupp.linearCombination ℤ fun δ : Γ ⧸ J => π δ.out y)
        (φ δ.out • Finsupp.single ((x.out * δ.out : Γ) : Γ ⧸ J) (1 : ℤ)) = π x.out (φ δ.out • π δ.out y) := by
      intro δ
      obtain ⟨k, hk, e⟩ := CC.out_mk (K := J) (x.out * δ.out)
      rw [map_zsmul, Finsupp.linearCombination_single, one_smul, e, map_mul, map_mul,
        Module.End.mul_apply, Module.End.mul_apply, hy k hk, map_zsmul]
    simp_rw [e]
    rw [← map_finsum _ ((hφ.2.subset fun δ h => by
      simp only [Function.mem_support, Set.mem_ofPred_eq] at h ⊢
      exact fun h' => h (by rw [h', zero_smul])) : (Function.support fun δ : Γ ⧸ J => φ δ.out • π δ.out y).Finite),
      ← CC.heckeOperator_apply_of_finite π hφ.2, CC.CosetLinearCombination, Finsupp.linearCombination_single, one_smul]

theorem Ev_one {y : V} (hy : y ∈ subgroupFixedVectors₂ π J) : CC.CosetLinearCombination π y (Finsupp.single ((1 : Γ) : Γ ⧸ J) 1) = y := by
  obtain ⟨k, hk, e⟩ := CC.out_mk (K := J) (1 : Γ)
  rw [CC.CosetLinearCombination, Finsupp.linearCombination_single, one_smul, e, one_mul, mem_subgroupFixedVectors.1 hy k hk]

section theta
variable (θ : Γ → Γ) (hm : ∀ a b, θ (a * b) = θ b * θ a) (hi : ∀ a, θ (θ a) = a) (hK : ∀ k ∈ J, θ k ∈ J)
include hm hi hK

theorem ind_theta {t : Γ} (ht : θ t = t) : ind J t ∘ θ = ind J t := by
  have h1 : ∀ g, ind J t g ≠ 0 → ind J t (θ g) ≠ 0 := fun g h => by
    obtain ⟨a, ha, b, hb, rfl⟩ := ind_ne.1 h
    exact ind_ne.2 ⟨θ b, hK b hb, θ a, hK a ha, by rw [hm, hm, ht, mul_assoc]⟩
  funext g
  have h2 : ind J t (θ g) ≠ 0 ↔ ind J t g ≠ 0 := ⟨fun h => by simpa [hi] using h1 _ h, h1 g⟩
  simp only [Function.comp_apply, ind, ne_eq] at h2 ⊢
  split_ifs at h2 ⊢ <;> simp_all

theorem conv_ind_comm {t s : Γ} (ht : θ t = t) (hs : θ s = s)
    (hft : (MulAction.orbit J (t : Γ ⧸ J)).Finite) (hfs : (MulAction.orbit J (s : Γ ⧸ J)).Finite)
    (H : ∀ j ∈ J, ∃ a ∈ J, ∃ b ∈ J, θ (t * j * s) = a * (t * j * s) * b) :
    conv J (ind J t) (ind J s) = conv J (ind J s) (ind J t) := by
  have hφ := indicator_isHeckeFunction_of_finite hft
  have hψ := indicator_isHeckeFunction_of_finite hfs
  have inv : ∀ g, conv J (ind J t) (ind J s) g ≠ 0 →
      conv J (ind J t) (ind J s) (θ g) = conv J (ind J t) (ind J s) g := fun g hg => by
    obtain ⟨δ, hδ⟩ : ∃ δ : Γ ⧸ J, ind J t δ.out * ind J s (δ.out⁻¹ * g) ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (by simp only [conv, h, finsum_zero])
    obtain ⟨a, ha, b, hb, e1⟩ := ind_ne.1 (left_ne_zero_of_mul hδ)
    obtain ⟨c, hc, d, hd, e2⟩ := ind_ne.1 (right_ne_zero_of_mul hδ)
    obtain ⟨p, hp, q, hq, e3⟩ := H (b * c) (mul_mem hb hc)
    have eg : g = a * (t * (b * c) * s) * d := by
      rw [show g = δ.out * (δ.out⁻¹ * g) by group, e2, e1]; group
    have eθ : θ g = (θ d * p * a⁻¹) * g * (d⁻¹ * q * θ a) := by
      rw [eg, hm, hm, e3]; group
    rw [eθ, CC.conv_right hψ (mul_mem (mul_mem (inv_mem hd) hq) (hK a ha)),
      CC.conv_left hφ hψ (mul_mem (mul_mem (hK d hd) hp) (inv_mem ha))]
  funext g
  have h := CC.conv_theta θ hm hi hK hφ hψ g
  rw [ind_theta θ hm hi hK ht, ind_theta θ hm hi hK hs] at h
  rw [← h]
  by_cases h0 : conv J (ind J t) (ind J s) g = 0
  · by_contra hne
    have h1 := inv (θ g) fun e => hne (h0.trans e.symm)
    rw [hi] at h1
    exact hne h1
  · exact (inv g h0).symm

theorem doubleCosetOperator_comm₂ {t s : Γ} (ht : θ t = t) (hs : θ s = s)
    (H : ∀ j ∈ J, ∃ a ∈ J, ∃ b ∈ J, θ (t * j * s) = a * (t * j * s) * b) {y : V} (hy : y ∈ subgroupFixedVectors₂ π J) :
    hkG π J t (hkG π J s y) = hkG π J s (hkG π J t y) := by
  by_cases hft : (MulAction.orbit J (t : Γ ⧸ J)).Finite
  swap; · simp [doubleCosetOperator_eq_zero_of_infinite hft]
  by_cases hfs : (MulAction.orbit J (s : Γ ⧸ J)).Finite
  swap; · simp [doubleCosetOperator_eq_zero_of_infinite hfs]
  have h := LinearMap.congr_fun (CC.Hk_comm_of_conv_comm (indicator_isHeckeFunction_of_finite hfs) (indicator_isHeckeFunction_of_finite hft) (conv_ind_comm θ hm hi hK ht hs hft hfs H))
    (Finsupp.single ((1 : Γ) : Γ ⧸ J) 1)
  have h2 := congrArg (CC.CosetLinearCombination π y) h
  simp only [LinearMap.comp_apply] at h2
  rw [Ev_mul (mem_subgroupFixedVectors.1 hy) (indicator_isHeckeFunction_of_finite hfs), hecke_indicator_eq_doubleCosetOperator hfs, Ev_mul (mem_subgroupFixedVectors.1 (hk_mem hy)) (indicator_isHeckeFunction_of_finite hft),
    Ev_one (by rw [hecke_indicator_eq_doubleCosetOperator hft]; exact hk_mem (hk_mem hy)), hecke_indicator_eq_doubleCosetOperator hft,
    Ev_mul (mem_subgroupFixedVectors.1 hy) (indicator_isHeckeFunction_of_finite hft), hecke_indicator_eq_doubleCosetOperator hft, Ev_mul (mem_subgroupFixedVectors.1 (hk_mem hy)) (indicator_isHeckeFunction_of_finite hfs),
    Ev_one (by rw [hecke_indicator_eq_doubleCosetOperator hfs]; exact hk_mem (hk_mem hy)), hecke_indicator_eq_doubleCosetOperator hfs] at h2
  exact h2

end theta

theorem doubleCosetOperator_of_normalises {d : Γ} (hd : ∀ j ∈ J, d⁻¹ * j * d ∈ J) {m : V} (hm : m ∈ subgroupFixedVectors₂ π J) :
    hkG π J d m = π d m := by
  have ho : MulAction.orbit J (d : Γ ⧸ J) = {(d : Γ ⧸ J)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    refine QuotientGroup.eq.2 ?_
    show (j * d)⁻¹ * d ∈ J
    have := hd j⁻¹ (inv_mem hj)
    rwa [mul_inv_rev]
  have hf : (MulAction.orbit J (d : Γ ⧸ J)).Finite := by rw [ho]; exact Set.finite_singleton _
  obtain ⟨k, hk, e⟩ := CC.out_mk (K := J) d
  rw [doubleCosetOperator_eq_sum_of_finite hf, show hf.toFinset = {(d : Γ ⧸ J)} by ext; simp [ho], Finset.sum_singleton, e, map_mul,
    Module.End.mul_apply, mem_subgroupFixedVectors.1 hm k hk]

end ArtinAllFieldsLemmas.JO3_d11_LineEig
