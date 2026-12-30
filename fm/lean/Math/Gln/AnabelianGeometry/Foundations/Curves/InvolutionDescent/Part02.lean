import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.FixedFields

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace AntiInvariantDescentLemma

theorem aux (hL : TowerLevelProperty) (hP0c : TowerPairThirdStep) (hPu : PuP) (hA6 : InfIsFunctionField) :
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l → ∀ M : Subgroup 𝒯.Pg, M = Sab 𝒯.d 𝒯.ρ' ∅ →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → N.Normal →
  ∀ χ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ, (∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) →
    ∀ s : ℕ, orderOf χ = l ^ s →
    (∀ g : ℕ, B.IsGenus k (fx k 𝒯.ρ (M)) g → 2 * g ^ 2 < orderOf χ) →
  ∀ (Z : IntermediateField k 𝒯.T) (hZ : Z ≤ fx k 𝒯.ρ N), B.IsFunField k Z →
    (∀ g ∈ 𝒯.d.ker, ∀ z : Z, ∃ z₁ : Z, (z₁ : 𝒯.T) = 𝒯.ρ g z) →
    (∀ g ∈ 𝒯.d.ker, (∀ z : Z, 𝒯.ρ g z = z) → g ∈ N) →
  ∀ ω : Z ≃ₐ[k] Z,
    (∀ g ∈ 𝒯.d.ker, ∀ z z₁ : Z, (z₁ : 𝒯.T) = 𝒯.ρ g z → ((ω z₁ : Z) : 𝒯.T) = 𝒯.ρ g (ω z : Z)) →
  ∀ n : ℤ, n ≠ 0 →
    (∀ (x' : B.Pic k (fx k 𝒯.ρ' N)) (x : B.Pic k (fx k 𝒯.ρ N)), 𝒯.IsKummerRelated l N x' x →
      ∃ z ∈ AddCommGroup.primaryComponent (B.Pic k Z) l,
        pu (IntermediateField.inclusion hZ) z = n • x ∧ B.Pic.push (kaA ω) z = -z) →
  ∀ ω₂ : ↥(Z ⊓ fx k 𝒯.ρ M) ≃ₐ[k] ↥(Z ⊓ fx k 𝒯.ρ M),
    (∀ z : ↥(Z ⊓ fx k 𝒯.ρ M), ((ω₂ z : ↥(Z ⊓ fx k 𝒯.ρ M)) : 𝒯.T) = ((ω ⟨z, (inf_le_left : Z ⊓ fx k 𝒯.ρ M ≤ Z) z.2⟩ : Z) : 𝒯.T)) →
  ∀ χ' : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ, (∃ N₁ : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N₁ ∧ ∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N₁ → χ' g = 1) →
  ∀ (y : 𝒯.T) (m : ℕ) (f : fx k 𝒯.ρ M) (D : B.HDiv k (fx k 𝒯.ρ M)),
    (∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), 𝒯.ρ g y = algebraMap k 𝒯.T (χ' g) * y) → y ^ (l ^ m) = (f : 𝒯.T) → f ≠ 0 →
    B.IsDivOf k (fx k 𝒯.ρ M) f (l ^ m • D) →
    ∃ e ∈ AddCommGroup.primaryComponent (B.Pic k ↥(Z ⊓ fx k 𝒯.ρ M)) l, B.Pic.push (kaA ω₂) e = -e ∧
      pu (IntermediateField.inclusion (inf_le_right : Z ⊓ fx k 𝒯.ρ M ≤ fx k 𝒯.ρ M)) e = QuotientAddGroup.mk D := by
  intro p l _ _ K _ _ k _ _ _ hlp hK 𝒯 hT M hM N hN hNn χ hχN s hs hgen Z hZ hZf hkeep hfix ω hω n hn H
    ω₂ hcomp χ' hlev y m f D heig hyf hf0 hdiv
  subst hM
  have hk : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have hck : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  have hl : l.Prime := Fact.out
  have hT1 := hT.1.1
  have hLv0 : 𝒯.IsTowerPairLevel (Sab 𝒯.d 𝒯.ρ' ∅) := ⟨∅, by rw [Finset.coe_empty]⟩
  obtain ⟨-, -, -, huniq', hboth⟩ := hL p l K k hlp hK 𝒯 hT _ hLv0
  obtain ⟨⟨J, hJ⟩, -, -, -, -⟩ := hL p l K k hlp hK 𝒯 hT _ hN
  have hKuD : IsKummerClass₂ l 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅) χ' (QuotientAddGroup.mk D) :=
    ⟨m, y, f, D, hyf, hf0, hdiv, rfl, fun g => by rw [heig g, Algebra.smul_def]⟩
  obtain ⟨⟨x'b, hx'b, -⟩, ⟨xb, hxb, hxbu⟩⟩ := hboth χ' hlev
  have hDxb := hxbu _ hKuD
  obtain ⟨J', hJ'⟩ := hN
  have hNd : N ≤ 𝒯.d.ker := fun g hg => by rw [hJ'] at hg; exact (Subgroup.mem_inf.1 hg).1
  have hN0 : N ≤ Sab 𝒯.d 𝒯.ρ' ∅ := fun g hg => (LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ' g).2 (hNd hg)
  have hle : fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅) ≤ fx k 𝒯.ρ N := StableFixedFields.fixedField_antitone₅ 𝒯 𝒯.ρ hN0
  have hle' : fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅) ≤ fx k 𝒯.ρ' N := StableFixedFields.fixedField_antitone₅ 𝒯 𝒯.ρ' hN0
  have hEf : B.IsFunField k (fx k 𝒯.ρ N) := by
    have h := (hT.1.2 J).1
    rwa [← hJ] at h
  have hFf : B.IsFunField k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)) := by
    have h := (hT.1.2 ∅).1
    rwa [Finset.coe_empty, PicardLevelTransport.sab_empty_rho_eq_sab_empty] at h
  have hF'f : B.IsFunField k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅)) := by
    have h := (hT.2.1.2 ∅).1
    rwa [Finset.coe_empty] at h
  have hZ₂f : B.IsFunField k ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)) := by
    have h := hA6 p l K k hlp hK 𝒯 hT N ⟨J', hJ'⟩ hNn Z hZ hZf hkeep hfix
    rwa [PicardLevelTransport.sab_empty_rho_eq_sab_empty] at h
  have hWE := StableFixedFields.stable 𝒯 hT1 N hNn
  have hWZ : ∀ g ∈ 𝒯.d.ker, ∀ w ∈ Z, 𝒯.ρ g w ∈ Z := fun g hg w hw => by
    obtain ⟨z₁, hz₁⟩ := hkeep g hg ⟨w, hw⟩
    rw [← hz₁]; exact z₁.2
  have hNE : ∀ g ∈ N, ∀ w ∈ fx k 𝒯.ρ N, 𝒯.ρ g w = w := fun g hg w hw =>
    LevelInvolutionRestriction.apply_eq_of_mem_fx 𝒯 hT1 N hNd g hg w hw
  have hinj : ∀ g : 𝒯.d.ker, (∀ z ∈ Z, 𝒯.ρ g z = z) → ∀ x ∈ fx k 𝒯.ρ N, 𝒯.ρ g x = x :=
    fun g h x hx => hNE g (hfix g g.2 (fun z => h z z.2)) x hx
  have hidx : N.relIndex 𝒯.d.ker ≠ 0 := by
    obtain ⟨a, ha⟩ := (hT.2.1.2 J').2.1
    rw [← hJ'] at ha
    rw [ha]; exact pow_ne_zero _ hl.ne_zero
  have _ := hNn
  have hfinE := RestrictedSubfieldAction.finite_range 𝒯 hT1 (fx k 𝒯.ρ N) hWE N hidx hNE
  have hfinZ := RestrictedSubfieldAction.finite_range 𝒯 hT1 Z hWZ N hidx (fun g hg w hw => hNE g hg w (hZ hw))
  have hfixE := StableFixedFields.fixedField_range_eq_fieldRange 𝒯 hT1 _ hWE hle
  have hfixZ := StableFixedFields.fixedField_range_eq_fieldRange_inf 𝒯 hT1 Z hWZ
  have hc0 := FinrankNonzero.finrank_ne_zero _ _ hle _ hfixE
  set c := @Module.finrank (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)) (fx k 𝒯.ρ N) _ _ (IntermediateField.inclusion hle).toRingHom.toAlgebra.toModule with hcdef
  have ha0 : (c : ℤ) * c * n ≠ 0 := mul_ne_zero (mul_ne_zero (by exact_mod_cast hc0) (by exact_mod_cast hc0)) hn
  obtain ⟨g', hg'⟩ := (PadicSections.V.CBaseT_base k _ hF'f).1
  have hx'bD := KummerClassPrimary.isKummerClass_mem_primaryComponent l 𝒯.ρ' _ χ' x'b hx'b
  obtain ⟨x3, hx3D, hx3⟩ := (pCt p l k _ hk hlp hF'f g' hg').2 _ ha0 x'b hx'bD
  obtain ⟨χ3, hKu3, -⟩ := huniq' x3 hx3D
  have hKu3' := hKu3
  obtain ⟨n3, y3, f3, D3, hyf3, hf03, -, -, heig3⟩ := hKu3
  have hy30 : y3 ≠ 0 := by
    rintro rfl
    apply hf03
    apply Subtype.ext
    rw [← hyf3, zero_pow (pow_ne_zero _ hl.ne_zero), ZeroMemClass.coe_zero]
  obtain ⟨-, ⟨xt3, hxt3, -⟩⟩ := hboth χ3 (TrivialLevelCover.triv_level 𝒯 χ3 y3 hy30 heig3)
  have hKR : 𝒯.IsKummerRelated l (Sab 𝒯.d 𝒯.ρ' ∅) x3 xt3 := ⟨χ3, hKu3', hxt3⟩
  obtain ⟨hc1, -⟩ := hP0c p l K k hlp hK 𝒯 hT (Sab 𝒯.d 𝒯.ρ' ∅) N hLv0 ⟨J', hJ'⟩ hN0 hle hle'
  obtain ⟨z, hzD, hzpu, hzω⟩ := H _ _ (hc1 x3 xt3 hKR)
  have hbc := SubfieldBaseChange.base_change hPu 𝒯 hT1 hk _ (fx k 𝒯.ρ N) Z (Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)) hle hZ inf_le_right inf_le_left
    hFf hEf hZf hZ₂f hWE hWZ hinj hfinE hfinZ hfixE hfixZ z
  obtain ⟨-, -, -, -, hfr, -, -⟩ := hPu k _ _ _ hk hFf hEf hEf (IntermediateField.inclusion hle) (AlgHom.id k _)
  obtain ⟨-, -, -, -, -, -, hpush⟩ := hPu k _ _ _ hk hZ₂f hZf hZf
    (IntermediateField.inclusion (inf_le_left : (Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)) ≤ Z)) (AlgHom.id k _)
  have hph : ph (IntermediateField.inclusion hle) (pu (IntermediateField.inclusion hZ) z) = n • (c • xt3) := by
    rw [hzpu, map_zsmul, hfr]
  have hpe0 : c • pu (IntermediateField.inclusion (inf_le_right : (Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)) ≤ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)))
      (ph (IntermediateField.inclusion (inf_le_left : (Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)) ≤ Z)) z) = c • (n • (c • xt3)) := by
    rw [← hph]; rw [smul_sub, sub_eq_zero] at hbc; exact hbc.symm
  have he₀ : ph (IntermediateField.inclusion (inf_le_left : (Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)) ≤ Z)) z ∈
      AddCommGroup.primaryComponent (B.Pic k ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅))) l := by
    obtain ⟨M₀, hM₀⟩ := AddCommGroup.mem_primaryComponent.1 hzD
    exact AddCommGroup.mem_primaryComponent.2 ⟨M₀, by rw [← map_nsmul, hM₀, map_zero]⟩
  refine ⟨c • ph (IntermediateField.inclusion (inf_le_left : (Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)) ≤ Z)) z, AddSubgroup.nsmul_mem _ he₀ c, ?_, ?_⟩
  · have h1 := (hpush (kaA ω₂) (kaA ω) (fun x => Subtype.ext (hcomp x).symm) 0 z).2
    rw [map_nsmul, ← h1, hzω, map_neg, smul_neg]
  · rw [map_nsmul, hpe0]
    have h2 : c • (n • (c • xt3)) = ((c : ℤ) * c * n) • xt3 := by
      rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul]
      congr 1; ring
    have hKua' := KummerClassPrimary.isKummerClass_zsmul l 𝒯.ρ' _ χ3 x3 hKu3' ((c : ℤ) * c * n)
    rw [hx3] at hKua'
    obtain ⟨χu, -, hχu⟩ := huniq' x'b hx'bD
    have e3 : χ3 ^ ((c : ℤ) * c * n) = χ' := (hχu _ hKua').trans (hχu _ hx'b).symm
    have hKut := KummerClassPrimary.isKummerClass_zsmul l 𝒯.ρ _ χ3 xt3 hxt3 ((c : ℤ) * c * n)
    rw [e3] at hKut
    rw [h2, hxbu _ hKut, hDxb]



end AntiInvariantDescentLemma

end PadicSections.G.Mv
