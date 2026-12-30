import Gln.ArtinConjecture.GaloisFields.Assembly.Reciprocity.Models
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Identities
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ReciprocityGaloisIdentification
open ArtinGalois.ReciprocityTheoremAssembly

section cont
variable {A B' T : Type} [CommRing A] [CommRing B'] [TopologicalSpace T]

theorem jac_pow (e : A ≃+* B') (n : ℕ) :
    (Ring.jacobson A ^ n).map (e : A →+* B') ≤ Ring.jacobson B' ^ n := by
  rw [Ideal.map_pow]
  refine Ideal.pow_right_mono ?_ n
  rw [Ideal.map_le_iff_le_comap]
  exact Ring.le_comap_jacobson (e : A →+* B')

theorem isCont_map (e : A ≃+* B') {h : T → A} (hc : IsCont A h) : IsCont B' fun t => e (h t) := by
  obtain ⟨N, hN, hm, hcont⟩ := hc
  refine ⟨Ideal.map (e : A →+* B') N, Ideal.FG.map hN _, fun t => Ideal.mem_map_of_mem _ (hm t), fun n t => ?_⟩
  filter_upwards [hcont n t] with s hs
  have h1 := Ideal.mem_map_of_mem (e : A →+* B') hs
  rw [smul_eq_mul, Ideal.map_mul] at h1
  rw [smul_eq_mul, ← map_sub]
  exact Ideal.mul_mono_left (jac_pow e n) h1
end cont

section setting
variable {p : ℕ} [Fact p.Prime]

structure Same (S S' : Setting p) : Prop where
  K : S.K = S'.K
  ω : S.ω = S'.ω
  R : S.R = S'.R
  c : S.c⁻¹ * S'.c ∈ S.K

theorem anti_of {K : Subgroup (𝔾 p)} {c c' : 𝔾 p} {S : Set (Place p)} (hc : c⁻¹ * c' ∈ K) {a : K → ℤ_[p]}
    (ha : IsAnticyclotomicChar K c S a) : IsAnticyclotomicChar K c' S a := by
  refine ⟨ha.continuous, ha.map_mul, ha.unram, fun g h hh => ?_⟩
  let k : K := ⟨_, hc⟩
  have h1 : (h : 𝔾 p) = c * ((k * g * k⁻¹ : K) : 𝔾 p) * c⁻¹ := by
    rw [hh]; simp only [Subgroup.coe_mul, Subgroup.coe_inv, k]; group
  have h0 : a 1 = 0 := by simpa using ha.map_mul 1 1
  have hk : a k + a k⁻¹ = 0 := by rw [← ha.map_mul, mul_inv_cancel, h0]
  rw [ha.conj _ _ h1, ha.map_mul, ha.map_mul]
  linear_combination (-1 : ℤ_[p]) * hk

theorem torKer_eq {K : Subgroup (𝔾 p)} {c c' : 𝔾 p} {S : Set (Place p)} (hc : c⁻¹ * c' ∈ K) :
    torKer K c S = torKer K c' S := by
  have hc' : c'⁻¹ * c ∈ K := by simpa [mul_inv_rev] using inv_mem hc
  ext g
  rw [mem_torKer, mem_torKer]
  exact ⟨fun h a ha => h a (anti_of hc' ha), fun h a ha => h a (anti_of hc ha)⟩

theorem tor_iff {K K' : Subgroup (𝔾 p)} (hK : K = K') {c c' : 𝔾 p} (hc : c⁻¹ * c' ∈ K) (S : Set (Place p))
    (g : 𝔾 p) (h : g ∈ K) (h' : g ∈ K') : toTor K c S ⟨g, h⟩ = 1 ↔ toTor K' c' S ⟨g, h'⟩ = 1 := by
  subst hK
  change (QuotientGroup.mk' (torKer K c S) ⟨g, h⟩) = 1 ↔ (QuotientGroup.mk' (torKer K c' S) ⟨g, h'⟩) = 1
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff,
    torKer_eq hc]

namespace Same
variable {S S' : Setting p} (hs : Same S S')
include hs

theorem symm : Same S' S := by
  refine ⟨hs.K.symm, hs.ω.symm, hs.R.symm, ?_⟩
  have := inv_mem hs.c
  rw [mul_inv_rev, inv_inv] at this
  rw [← hs.K]; exact this

theorem setting_subgroup_K_eq : (S.K : Subgroup (𝔾 p)) = S'.K := congrArg _ hs.K

theorem mem_K (g : 𝔾 p) : g ∈ S.K ↔ g ∈ S'.K := by rw [hs.K]

theorem Kω_eq : (S.Kω : Subgroup (𝔾 p)) = S'.Kω := by
  ext g
  show g ∈ S.Kω ↔ g ∈ S'.Kω
  rw [S.mem_Kω, S'.mem_Kω, hs.K, hs.ω]

theorem N_eq : S.N = S'.N := by
  show proPKer p (S.Kω : Subgroup (𝔾 p)) = proPKer p (S'.Kω : Subgroup (𝔾 p))
  rw [hs.Kω_eq]

theorem badPlaces_eq_of_same : S.pR = S'.pR := by
  unfold Setting.pR; rw [hs.R]

theorem levelKer_eq : S.levelKer S.pR = S'.levelKer S'.pR := by
  unfold Setting.levelKer
  rw [hs.N_eq, hs.badPlaces_eq_of_same, hs.K]

theorem good_imp (w : Place p) (h : S.Good w) : S'.Good w := by
  obtain ⟨hp, g, hg, hK, hne⟩ := h
  refine ⟨hp, g, hg, (hs.mem_K g).1 hK, fun e => hne ?_⟩
  exact (tor_iff hs.setting_subgroup_K_eq hs.c (pPlaces p) g hK ((hs.mem_K g).1 hK)).2 e

theorem good_iff (w : Place p) : S.Good w ↔ S'.Good w := ⟨hs.good_imp w, hs.symm.good_imp w⟩

def eG : S.GK ≃* S'.GK := MulEquiv.subgroupCongr hs.setting_subgroup_K_eq

@[simp] theorem coe_galoisGroupEquiv (g : S.GK) : ((hs.eG g : S'.GK) : 𝔾 p) = g := rfl

theorem continuous_galoisGroupEquiv : Continuous fun g : S.GK => hs.eG g :=
  Continuous.subtype_mk continuous_subtype_val _

end Same
end setting
end ArtinGaloisProofs.ReciprocityGaloisIdentification
