import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.PrimeStatement
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace NonHyperellipticAssembly

open NonHyperellipticDiagonalPair PrimaryKummerClasses FixedFieldRestriction HyperellipticInvolutionPush

theorem mem_pointwiseStabilizer_iff {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Group G]
    (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X) (J : Set X) (g : G) :
    g ∈ Sab d ρ J ↔ g ∈ d.ker ∧ ∀ x ∈ J, ρ g x = x := by
  simp only [Sab, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap,
    MulAction.mem_stabilizer_iff]
  rfl

theorem glue (hNI : NIc) (hGC : GenusBoundOfPicardInjection) (hLv0 : TowerLevelProperty) (hPh : TowerPairFirstStep) (hPuP : PuP) (hHI : HyperellipticInvolutionExistsPrime)
    (hH2 : GenusTwoDegreeTwoPencil) (hHG : HGenUp) (hGE : GenEx) : CurveModelFirstProperty := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ _ _ N hLv hDp
  have hk : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  have hfx := (hLv0 p l K k hlp hfg 𝒯 hOK N hLv).2.2.1
  obtain ⟨χ, hχN, hχo⟩ := hDp.2.2
  have hN := hDp.1
  obtain ⟨J', hJ'⟩ := hLv
  have hJN : ∀ x ∈ (J' : Set 𝒯.T'), x ∈ Fxd 𝒯.ρ' N := by
    intro x hx h hh
    rw [hJ', mem_pointwiseStabilizer_iff] at hh
    exact hh.2 x hx
  have hF : B.IsFunField k (fx k 𝒯.ρ' N) := by rw [hJ']; exact (hOK.2.1.2 J').1
  have hord : ∃ s : ℕ, orderOf χ = l ^ s := by
    obtain ⟨a, ha⟩ := (hOK.2.1.2 J').2.1
    exact ord_pow l 𝒯.d 𝒯.ρ' J' a ha (hJ' ▸ hN) χ (fun g hg => hχN g (hJ' ▸ hg))
  have e : Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T') = Sab 𝒯.d 𝒯.ρ (∅ : Set 𝒯.T) := by
    rw [stabilizer_empty_eq_ker, stabilizer_empty_eq_ker]
  have hF0 : B.IsFunField k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) := by
    have := (hOK.1.2 ∅).1
    rw [Finset.coe_empty] at this
    rw [e]; exact this
  have hF0' : B.IsFunField k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) := by
    have := (hOK.2.1.2 ∅).1
    rw [Finset.coe_empty] at this
    exact this
  have hχo' : ∀ g : ℕ, B.IsGenus k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) g →
      2 * g ^ 2 < orderOf χ := by
    intro g hg; exact hχo g (by rw [← e]; exact hg)
  have hLv₀ : 𝒯.IsTowerPairLevel (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) := ⟨∅, by rw [Finset.coe_empty]⟩
  obtain ⟨φ, hφi, -⟩ := hPh p l K k hlp hfg 𝒯 hOK _ hLv₀
  obtain ⟨g0, hg0⟩ := hGE k _ hk hF0
  have hgen : ∀ g : ℕ, B.IsGenus k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) g →
      2 * g ^ 2 < orderOf χ := by
    intro g hg
    have h1 := hGC p l k hk hlp _ _ hF0' hF0 _ φ (AddMonoidHom.id _) hφi
      (fun x => ⟨φ x, by
        obtain ⟨n, hn⟩ := x.2
        have h0 : l ^ n • x = 0 := Subtype.ext (by simpa using hn)
        exact ⟨n, by rw [← map_nsmul, h0, map_zero]⟩, rfl⟩) g g0 hg hg0
    have h2 := hχo' g0 hg0
    have h3 : g ^ 2 ≤ g0 ^ 2 := Nat.pow_le_pow_left h1 2
    omega
  have key : ∀ g : ℤ, B.IsGenus k (fx k 𝒯.ρ' N) g → 2 ≤ g → ∀ D : B.HDiv k (fx k 𝒯.ρ' N),
      B.HDiv.deg D = 2 → 2 ≤ Module.finrank k (B.LSp D) → False := by
    intro g hg h2 D hD hL
    obtain ⟨ω, hωc, hωm⟩ := hHI l k (fx k 𝒯.ρ' N) hk hF g hg h2 D hD hL
    refine hNI p l K k hlp hfg (dg 𝒯) (diagonalPair_ok 𝒯 l hOK) N ⟨J', hJ'⟩ hN χ hχN hord hgen
      (fx k 𝒯.ρ' N) (le_refl _) hF ?_ ?_ ω ?_ 1 one_ne_zero ?_
    · intro g hg z
      exact ⟨res 𝒯.d 𝒯.ρ' hOK.2.1.1 N hN hfx g hg z, rfl⟩
    · show ∀ g : 𝒯.Pg, g ∈ 𝒯.d.ker → (∀ z : fx k 𝒯.ρ' N, 𝒯.ρ' g z = z) → g ∈ N
      intro g hg hz
      rw [hJ', mem_pointwiseStabilizer_iff]
      refine ⟨hg, fun x hx => ?_⟩
      have hxZ : x ∈ (fx k 𝒯.ρ' N : Set 𝒯.T') := by rw [hfx]; exact hJN x hx
      exact hz (⟨x, hxZ⟩ : fx k 𝒯.ρ' N)
    · intro g hg z z₁ hz
      have hz' : z₁ = res 𝒯.d 𝒯.ρ' hOK.2.1.1 N hN hfx g hg z := Subtype.ext hz
      have := DFunLike.congr_fun (hωc (res 𝒯.d 𝒯.ρ' hOK.2.1.1 N hN hfx g hg)) z
      change ω (res 𝒯.d 𝒯.ρ' hOK.2.1.1 N hN hfx g hg z) =
        res 𝒯.d 𝒯.ρ' hOK.2.1.1 N hN hfx g hg (ω z) at this
      show ((ω z₁ : fx k 𝒯.ρ' N) : 𝒯.T') = 𝒯.ρ' g (ω z : fx k 𝒯.ρ' N)
      rw [hz', this]
      rfl
    · intro x' x hx
      obtain ⟨ψ, -, hx2⟩ := hx
      have hp := kummerClass_mem_primaryComponent₂ l 𝒯.ρ' N ψ x hx2
      exact ⟨x, hp, by rw [one_smul]; exact picMap_inclusion_refl hPuP _ hk hF x, hωm x hp⟩
  intro g hg
  obtain ⟨g', hg'2, hg'⟩ := hOK.2.2.2.1
  have hle : fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) ≤ fx k 𝒯.ρ' N := by
    apply IntermediateField.adjoin.mono
    intro y hy h hh
    apply hy
    rw [stabilizer_empty_eq_ker]
    rw [hJ'] at hh
    exact hh.1
  have hg2 : (2 : ℤ) ≤ g := hHG k _ _ hk hF0' hF (IntermediateField.inclusion hle) g' g hg' hg hg'2
  refine ⟨?_, fun D hD => ?_⟩
  · by_contra h3
    have hg2' : g = 2 := by omega
    subst hg2'
    obtain ⟨D, hD, hL⟩ := hH2 k _ hk hF hg
    exact key 2 hg le_rfl D hD hL
  · by_contra hL
    exact key g hg hg2 D hD (by omega)

end NonHyperellipticAssembly

end PadicSections.G.Mv
