import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.Divisors

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace KernelFixerMembership

open B DivisorMultipleCancellation

theorem kernelElementFixingMem_of (hBI : TateMapOnPicard) (hB3 : B3') (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtf : Ktf)
    (hPh : TowerPairFirstStep) (hPhb : TowerPairSecondStep) (hPuP : PuP) (hEq1 : TowerPairAuxiliary) (hNHY : CurveModelFirstProperty) (hLv0 : TowerLevelProperty) :
    KernelFixerAndInvolution.KernelElementFixingMem := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ h1 h2 N hLv hDp 𝓕 h𝓕 g hg hz
  have hk : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  obtain ⟨⟨J, hJ⟩, hfx, hfx', -, -⟩ := hLv0 p l K k hlp hfg 𝒯 hOK N hLv
  have hN := hDp.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hn0, -, hle, hZm, -⟩ := id h𝓕
  have hE : B.IsFunField k (fx k 𝒯.ρ N) := by rw [hJ]; exact (hOK.1.2 J).1
  obtain ⟨J', hJ'⟩ := hLv
  have hE' : B.IsFunField k (fx k 𝒯.ρ' N) := by rw [hJ']; exact (hOK.2.1.2 J').1
  let s' := FixedFieldRestriction.res 𝒯.d 𝒯.ρ' hOK.2.1.1 N hN hfx' g hg
  let s := FixedFieldRestriction.res 𝒯.d 𝒯.ρ hOK.1.1 N hN hfx g hg
  obtain ⟨φ, hφi, hφ⟩ := hPh p l K k hlp hfg 𝒯 hOK N ⟨J', hJ'⟩
  have hnorm : g ∈ Subgroup.normalizer (N : Set 𝒯.Pg) := by
    rw [(Subgroup.normalizer_eq_top_iff).2 hN]; trivial
  have hRz : IsRestrictedAction 𝒯.ρ g (fx k 𝒯.ρ N) (kaA s) := fun z => rfl
  have hRz' : IsRestrictedAction 𝒯.ρ' g (fx k 𝒯.ρ' N) (kaA s') := fun z => rfl
  have hA : ∀ y ∈ AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l,
      𝓕.n • (B.Pic.push (kaA s') y - y) = 0 := by
    intro y hy
    obtain ⟨x, hxdef⟩ : ∃ x, φ ⟨y, hy⟩ = x := ⟨_, rfl⟩
    have hKR : 𝒯.IsKummerRelated l N y x := (hφ ⟨y, hy⟩ x).2 hxdef
    have hKR' := hPhb p l K k hlp hfg 𝒯 hOK N ⟨J', hJ'⟩ g hnorm _ _ hRz hRz' y x hKR
    have hy' : B.Pic.push (kaA s') y ∈ AddCommGroup.primaryComponent _ l :=
      PrimaryKummerClasses.prim_map l _ y hy
    have hφs : φ ⟨_, hy'⟩ = B.Pic.push (kaA s) x := (hφ ⟨_, hy'⟩ _).1 hKR'
    obtain ⟨D₂, hD₂⟩ := PullbackClassDivisibility.lift hBI hB3 hKta hKtb hKtc hKtf hlp h2 h𝓕 hle y hy x hKR
    have hfix : B.Pic.push (kaA s) (𝓕.n • x) = 𝓕.n • x := by
      obtain ⟨-, -, -, -, -, -, hlast⟩ := hPuP k 𝓕.Z (fx k 𝒯.ρ N) (fx k 𝒯.ρ N) hk hZm.1 hE hE
        (IntermediateField.inclusion hle) (AlgHom.id k _)
      have hc : ∀ z : 𝓕.Z, (kaA s).σ (IntermediateField.inclusion hle z) =
          IntermediateField.inclusion hle ((kaA (1 : 𝓕.Z ≃ₐ[k] 𝓕.Z)).σ z) := by
        intro z
        apply Subtype.ext
        exact hz z
      have := (hlast (kaA 1) (kaA s) hc (QuotientAddGroup.mk D₂) 0).1
      rw [InvolutionNegatesClasses.push_one, hD₂] at this
      exact this.symm
    have hu0 : φ (𝓕.n • ((⟨_, hy'⟩ : AddCommGroup.primaryComponent _ l) - ⟨y, hy⟩)) = 0 := by
      rw [map_nsmul, map_sub, hφs, hxdef, smul_sub, ← map_nsmul, hfix, sub_self]
    have h0 := congrArg Subtype.val (hφi (hu0.trans (map_zero φ).symm))
    simpa using h0
  have hdiv : ∀ y ∈ AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l,
      B.Pic.push (kaA s') y = y := by
    intro y hy
    obtain ⟨y'', hy'', hn⟩ := PullbackClassDivisibility.exists_primary_smul_eq hBI hlp h2 h𝓕 y hy
    have := hA y'' hy''
    rw [smul_sub, sub_eq_zero] at this
    rw [← hn, map_nsmul, this]
  have hNH := hNHY p l K k hlp hfg 𝒯 hOK Ω h1 h2 N ⟨J', hJ'⟩ hDp
  obtain ⟨-, hu, -, -, -, -, -⟩ := V.CBaseT_base k _ hE'
  have heq := hEq1 p l k (fx k 𝒯.ρ' N) (fx k 𝒯.ρ' N) hk hlp hE' hE' hNH 0
    (s' : fx k 𝒯.ρ' N →+* fx k 𝒯.ρ' N) (RingHom.id _)
    (fun c => by rw [pow_zero, pow_one]; exact s'.commutes c)
    (fun c => by rw [pow_zero, pow_one]; rfl) 1 (by
      intro m f D D₁ D₂ hf1 hf2 hf3
      by_cases hf : f = 0
      · subst hf; exact (not_div_zero hE' hf1).elim
      have e2 : D₂ = D := nsmul_cancel (pow_ne_zero m (Fact.out : l.Prime).ne_zero)
        (ResidueValueDivisor.div_unique hu hf3 hf1)
      have hp1 := div_push (kaA s') hf1
      rw [map_nsmul] at hp1
      have e1 : D₁ = HDiv.push (kaA s') D := nsmul_cancel (pow_ne_zero m (Fact.out : l.Prime).ne_zero)
        (ResidueValueDivisor.div_unique hu hf2 hp1)
      have hprim : (QuotientAddGroup.mk D : B.Pic k (fx k 𝒯.ρ' N)) ∈
          AddCommGroup.primaryComponent _ l :=
        ⟨m, by rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact ⟨f, hf, hf1⟩⟩
      rw [e1, e2, Units.val_one, one_smul]
      exact hdiv _ hprim)
  show g ∈ N
  rw [hJ', NonHyperellipticAssembly.mem_pointwiseStabilizer_iff]
  refine ⟨hg, fun x hx => ?_⟩
  have hxF : x ∈ Fxd 𝒯.ρ' N := by
    intro h hh
    rw [hJ', NonHyperellipticAssembly.mem_pointwiseStabilizer_iff] at hh
    exact hh.2 x hx
  have hxZ : x ∈ (fx k 𝒯.ρ' N : Set 𝒯.T') := by rw [hfx']; exact hxF
  have := congrArg (fun ψ : fx k 𝒯.ρ' N →+* fx k 𝒯.ρ' N => ((ψ ⟨x, hxZ⟩ : fx k 𝒯.ρ' N) : 𝒯.T')) heq
  exact this

end KernelFixerMembership

end PadicSections.G.Mv
