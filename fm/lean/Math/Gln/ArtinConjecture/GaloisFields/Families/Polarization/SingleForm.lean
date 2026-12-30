import Gln.ArtinConjecture.GaloisFields.Families.Polarization.EulerPolynomials
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.FamilyPolarisation
open Filter Polynomial NumberField
open scoped Pointwise
open ArtinSoluble (GQ QPlace Qb AlgebraicIntegers₃)
open DworkFamily.St (Fld Gal)

def Dual (π : ArtinSoluble.Z.Form) (c : GQ) : Prop :=
  (∀ᶠ v in ArtinSoluble.Z.almostAll, ∃ a, π.euler (π.pl v) = ArtinSoluble.Z.ofRoots a ∧
    π.euler (π.pl (c • v)) = ArtinSoluble.Z.ofRoots (a.map (·⁻¹))) ∧
  ∀ᶠ v in ArtinSoluble.Z.almostAll, π.pl (c • v) = π.pl v →
    ∃ a, π.euler (π.pl v) = ArtinSoluble.Z.ofRoots a ∧ a.card = π.N ∧ a.prod = 1

theorem tendsto_smul (a : GQ) : Tendsto (a • · : QPlace → QPlace) ArtinSoluble.Z.almostAll ArtinSoluble.Z.almostAll :=
  Filter.tendsto_comap_iff.2 (Filter.tendsto_comap.congr fun v => (QPlace.char_smul a v).symm)

theorem dual_form {J : ArtinGalois.Fam.Base} {k : Fld} [NumberField k] {n : ℕ} {φ : RamanujanSelberg.G k n → ℂ} {π : ArtinSoluble.Z.Form}
    (h : ArtinGalois.ZW.IsOf π φ) {g c : GQ} (hgk : ∀ x ∈ Gal k, g⁻¹ * x * g ∈ Gal k) (hgn : g ∉ Gal k)
    (hg2 : g * g ∈ Gal k) (hc : g⁻¹ * c ∈ Gal k) (polarization_condition : ArtinGalois.Fam.Polar J g φ)
    (hρ : ∃ ρ, ArtinGalois.Fam.IsCentralCharacterAvatar J φ ρ) : Dual π c := by
  obtain ⟨hG, hN, hsph, hcu, hpl, he⟩ := euler_sat h
  obtain ⟨ρ, hρ⟩ := hρ
  refine ⟨?_, central h hgk hgn hg2 hc hρ (polarization_condition.2 ρ hρ)⟩
  filter_upwards [(ArtinSoluble.Main.LayerFamilies.tendsto_place_cofinite (k := k)).eventually hsph,
    (ArtinSoluble.Main.LayerFamilies.tendsto_place_cofinite (k := k)).eventually polarization_condition.1] with v ⟨a, ha⟩ hd
  refine ⟨a, he v a ha, ?_⟩
  have hgc : c = (g * (g⁻¹ * c) * g⁻¹) * g := by simp [mul_assoc]
  have hm : g * (g⁻¹ * c) * g⁻¹ ∈ Gal k := by
    have := mul_mem (mul_mem hg2 (hgk _ hc)) (inv_mem hg2)
    simpa [mul_assoc] using this
  have e : π.pl (c • v) = π.pl (g • v) := by
    rw [hgc, mul_smul]; exact (hpl _ _).2 (place_gal_smul hm _)
  rw [e]
  exact he _ _ (hd v.ideal (ArtinSoluble.Main.LayerFamilies.pl k (g • v)) a ⟨v.isMaximal, rfl⟩ ⟨(g • v).isMaximal, rfl⟩ ha)

theorem dual_of_isBaseChange {π π₁ : ArtinSoluble.Z.Form} (h : π.IsBC π₁) (hN : π₁.N = π.N) {c : GQ}
    (hf : ∀ g, c * g * c⁻¹ ∈ π.G ↔ g ∈ π.G) (hf₁ : ∀ g, c * g * c⁻¹ ∈ π₁.G ↔ g ∈ π₁.G)
    (hd : Dual π c) : Dual π₁ c := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hd.1, h.frob, (tendsto_smul c).eventually h.frob] with v ⟨a, ha, ha'⟩ ⟨b, hb, eb⟩ ⟨d, hd, ed⟩
    refine ⟨a.map (· ^ (ArtinSoluble.Z.resDeg π₁.G v / ArtinSoluble.Z.resDeg π.G v)), ?_, ?_⟩
    · rw [eb]; exact ArtinSoluble.Z.ofRoots_pow_congr (hb.symm.trans ha) (h.deg_ne_zero v)
    · rw [ed, ArtinSoluble.Z.resDeg_conj hf, ArtinSoluble.Z.resDeg_conj hf₁,
        ArtinSoluble.Z.ofRoots_pow_congr (hd.symm.trans ha') (h.deg_ne_zero v)]
      simp [Multiset.map_map, inv_pow]
  · filter_upwards [hd.2, h.frob] with v hv ⟨b, hb, eb⟩ he
    obtain ⟨u, hu, hσ⟩ := fixed_dec (k := π₁.K) he
    have e : π.pl (c • v) = π.pl v := by
      rw [← ArtinSoluble.Z.Form.place_smul₄ (h.le hu) (c • v), ← mul_smul, (MulAction.mem_stabilizer_iff.1 hσ : (u * c) • v = v)]
    obtain ⟨a, ha, hc, hp⟩ := hv e
    refine ⟨a.map (· ^ (ArtinSoluble.Z.resDeg π₁.G v / ArtinSoluble.Z.resDeg π.G v)), ?_, ?_, ?_⟩
    · rw [eb]; exact ArtinSoluble.Z.ofRoots_pow_congr (hb.symm.trans ha) (h.deg_ne_zero v)
    · rw [Multiset.card_map, hc, hN]
    · rw [Multiset.prod_map_pow, Multiset.map_id', hp, one_pow]

theorem unr_form {π : ArtinSoluble.Z.Form} {kF kK : Fld} {g c : GQ} {v : QPlace} (hle : π.G ≤ Gal kK)
    (hFK : Gal kK ≤ Gal kF) (hgF : g ∈ Gal kF) (hgK : g ∉ Gal kK) (hc : g⁻¹ * c ∈ Gal kK)
    (hd : v.D ⊓ Gal kF ≤ Gal kK) : ¬ π.pl (c • v) = π.pl v := by
  intro he
  obtain ⟨u, hu, hσ⟩ := fixed_dec (k := π.K) he
  have huK : u ∈ Gal kK := hle hu
  have hcF : c ∈ Gal kF := by simpa using mul_mem hgF (hFK hc)
  have h1 : u * c ∈ Gal kK := hd ⟨hσ, mul_mem (hFK huK) hcF⟩
  have h2 := mul_mem (mul_mem (inv_mem huK) h1) (inv_mem hc)
  exact hgK (by simpa using h2)

theorem pol_form {π : ArtinSoluble.Z.Form} {c : GQ} (hf : ∀ g, c * g * c⁻¹ ∈ π.G ↔ g ∈ π.G) (hsq : c * c ∈ π.G)
    (hodd : Odd π.N) (hd : Dual π c) (hu : ∀ v, π.pl (c • v) = π.pl v → π.Unr v) : π.Polarised c where
  field := hf
  sq := hsq
  dual := hd.1
  unr := hu
  central := by
    filter_upwards [hd.2] with v hv he
    obtain ⟨a, ha, hc, hp⟩ := hv he
    rw [ha]
    exact coeff_ofRoots hc hodd hp

end ArtinGaloisProofs.FamilyPolarisation
