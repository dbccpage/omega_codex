import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.LocalCharacterRepresentation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
noncomputable section
namespace ArtinGaloisProofs.F8B_hk2
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.Aut
open LocalCorrespondence (lf)
variable {K : Type} [Field K] [NumberField K]

theorem loc_cc {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hcs : ∀ ψ ∈ SatakeSpan φ, Cen ψ c) {w : RamanujanSelberg.Pl K}
    {σ : LocalCorrespondence.Irr (lf w) n} (hl : Loc w φ σ) : σ.IsCentralCharacter (om c w) ∧ IsOpen {z | om c w z = 1} := by
  obtain ⟨hsph, T, hT0, hTi, hTc⟩ := hl
  have hmem : ∀ y, T y ∈ SatakeSpan φ := fun y => by
    by_cases h : T y = 0
    · rw [h]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨hsph, (hTc y h).1, (hTc y h).2⟩
  have hinj : Function.Injective T := by
    have := σ.irr
    let W : Subrepresentation σ.π := ⟨LinearMap.ker T, fun g y hy => by
      rw [LinearMap.mem_ker] at hy ⊢
      funext x; rw [hTi, hy]; rfl⟩
    rcases eq_bot_or_eq_top W with h | h
    · have hk : LinearMap.ker T = ⊥ := congrArg Subrepresentation.toSubmodule h
      exact LinearMap.ker_eq_bot.1 hk
    · have hk : LinearMap.ker T = ⊤ := congrArg Subrepresentation.toSubmodule h
      exact absurd (LinearMap.ker_eq_top.1 hk) hT0
  have hcc : σ.IsCentralCharacter (om c w) := fun z a => hinj (by
    funext x
    rw [hTi, map_smul, Pi.smul_apply, smul_eq_mul, localCharacter_val₃]
    rw [← dia_uF_eq_jFin_dia, ← ArtinGaloisProofs.HeckeCharacterOfForm.scalarMatrix_mul_comm₆]
    exact hcs _ (hmem a) _ x)
  refine ⟨hcc, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, T a ≠ 0 := by
    by_contra hc; push Not at hc; exact hT0 (LinearMap.ext hc)
  have ha0 : a ≠ 0 := fun e => ha (by rw [e, map_zero])
  have e : {z | om c w z = 1} = (fun z : (lf w).Kˣ => (RamanujanSelberg.blockScalarDiagonal n z : GL (Fin n) (lf w).K)) ⁻¹' {g | σ.π g a = a} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hcc z a]
    constructor
    · intro h; rw [h]; simp
    · intro h
      have h2 : ((om c w z : ℂ) - 1) • a = 0 := by rw [sub_smul, h, one_smul, sub_self]
      exact Units.ext (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right ha0))
  rw [e]
  exact (σ.smooth a).preimage ArtinGaloisProofs.HeckeCharacterOfForm.continuous_diagonalUnit

theorem exists_finiteParameter_characterForm_det {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c) (hcs : ∀ ψ ∈ SatakeSpan φ, Cen ψ c)
    {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {w : RamanujanSelberg.Pl K} {V : LocalCorrespondence.WD (lf w) n}
    (hV : HasFiniteLocalParameter r w φ V) : ∃ V1, HasFiniteLocalParameter r w (toG c) V1 ∧ ∀ u, V1.ρ u 0 0 = (V.ρ u).det := by
  obtain ⟨σ, hl, hiso⟩ := hV
  obtain ⟨hcc, hω⟩ := loc_cc hcs hl
  refine ⟨_, finiteParameter_characterForm hk r w hω, fun u => ?_⟩
  refine (Matrix.det_fin_one _).symm.trans ?_
  rw [hL.2.2.cc _ 1 _ _ (chRep_cc _ hω) u, det_iso hiso u, hL.2.2.cc _ n σ _ hcc u]

theorem sum_flip (P : Multiset (ℤ × ℂ)) : (P.map fun x => (-x.1, x.2)).sum = (-P.sum.1, P.sum.2) := by
  induction P using Multiset.induction_on with
  | empty => rfl
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, Prod.fst_add, Prod.snd_add, neg_add]; rfl

theorem embeddingParameter_characterForm_sum {K : DworkFamily.St.Fld} [NumberField K] (hCP : CenParC) (hP1 : HeckeCharComplexParameter) {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hn : 0 < n)
    (hk : IsUnitaryHeckeCharacter₆ c) (hcs : ∀ ψ ∈ SatakeSpan φ, Cen ψ c) (e : K →+* ℂ) (P : Multiset (ℤ × ℂ)) (hP : ArtinGalois.Fam.HasEmbeddingParameter e φ P) :
    ArtinGalois.Fam.HasEmbeddingParameter e (toG c) {P.sum} := by
  intro w hw
  refine ⟨fun he => ?_, fun he => ?_⟩
  · exact hP1 K c w hw P.sum.1 P.sum.2 hk (hCP K n φ c hn hk hcs w hw P ((hP w hw).1 he))
  · have h := hP1 K c w hw _ _ hk (hCP K n φ c hn hk hcs w hw _ ((hP w hw).2 he))
    rw [sum_flip] at h
    rw [Multiset.map_singleton]
    exact h
end ArtinGaloisProofs.F8B_hk2
