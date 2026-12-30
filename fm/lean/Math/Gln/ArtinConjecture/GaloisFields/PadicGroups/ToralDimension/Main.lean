import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.SphericalAndToral
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ToralDimension.CongruenceSubgroups
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ToralDimension.GenericInfiniteDimensional
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ToralDimension.StableSubspaceFixedVector
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ToralDimension.CommutativeImageCharacters
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix LocalCorrespondence LocalCorrespondence.LF Module
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesFixedDimension
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem fix_map {C : Fin n → (x.Kˣ →* ℂˣ)} {K : Subgroup (x.G n)} (L : Lvl C K) (σ : LocalCorrespondence.Irr x n)
    (T : (x.G n → ℂ) →ₗ[ℂ] σ.V) (hs : T '' (ArtinGalois.PrincipalSeriesJacquet.PS C : Set (x.G n → ℂ)) = Set.univ)
    (he : ∀ g, ∀ f ∈ ArtinGalois.PrincipalSeriesJacquet.PS C, T (ArtinGalois.PrincipalSeriesJacquet.rr g f) = σ.π g (T f)) :
    ArtinGalois.Fam.FixedVectorsOfSet σ (K : Set (x.G n)) = (PrincipalSeriesFixedVectors₂ C K).map T := by
  ext y
  rw [mem_fixedVectors_iff, Submodule.mem_map]
  constructor
  · intro hy
    obtain ⟨f, hf, rfl⟩ := hs.ge (Set.mem_univ y)
    obtain ⟨a, ha, s, w, hsK, hw, rfl⟩ := avg L hf
    refine ⟨_, ha, ?_⟩
    rw [map_sum, Finset.sum_congr rfl fun g hg => show T (w g • ArtinGalois.PrincipalSeriesJacquet.rr g f) = w g • T f by
      rw [map_smul, he g f hf, hy g (hsK g hg)], ← Finset.sum_smul, hw, one_smul]
  · rintro ⟨f, hf, rfl⟩ k hk
    rw [← he k f hf.1, hf.2 k hk]

theorem fix_le {C : Fin n → (x.Kˣ →* ℂˣ)} {K : Subgroup (x.G n)} (L : Lvl C K) (σ : LocalCorrespondence.Irr x n)
    (T : (x.G n → ℂ) →ₗ[ℂ] σ.V) (hs : T '' (ArtinGalois.PrincipalSeriesJacquet.PS C : Set (x.G n → ℂ)) = Set.univ)
    (he : ∀ g, ∀ f ∈ ArtinGalois.PrincipalSeriesJacquet.PS C, T (ArtinGalois.PrincipalSeriesJacquet.rr g f) = σ.π g (T f)) :
    finrank ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (K : Set (x.G n))) ≤ Nat.card (BorelDoubleCosets K) ∧
      (finrank ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (K : Set (x.G n))) = Nat.card (BorelDoubleCosets K) ↔ ∀ f ∈ PrincipalSeriesFixedVectors₂ C K, T f = 0 → f = 0) := by
  obtain ⟨hfd, hd⟩ := finrank_fixed_eq_card_borelDoubleCosets L
  have h := LinearMap.finrank_range_add_finrank_ker (T.domRestrict (PrincipalSeriesFixedVectors₂ C K))
  have hr : LinearMap.range (T.domRestrict (PrincipalSeriesFixedVectors₂ C K)) = ArtinGalois.Fam.FixedVectorsOfSet σ (K : Set (x.G n)) := by
    rw [fix_map L σ T hs he, LinearMap.range_domRestrict]
  rw [hr, hd] at h
  refine ⟨by omega, ⟨fun e f hf hT => ?_, fun e => ?_⟩⟩
  · have h0 : LinearMap.ker (T.domRestrict (PrincipalSeriesFixedVectors₂ C K)) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    have : (⟨f, hf⟩ : PrincipalSeriesFixedVectors₂ C K) ∈ LinearMap.ker (T.domRestrict (PrincipalSeriesFixedVectors₂ C K)) := hT
    rw [h0, Submodule.mem_bot] at this
    exact congrArg Subtype.val this
  · have h0 : LinearMap.ker (T.domRestrict (PrincipalSeriesFixedVectors₂ C K)) = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun f hf => Subtype.ext (e f.1 f.2 hf)
    rw [h0, finrank_bot] at h
    omega

theorem comp_one {C : Fin n → (x.Kˣ →* ℂˣ)} (σ : LocalCorrespondence.Irr x n)
    (T : (x.G n → ℂ) →ₗ[ℂ] σ.V) (hs : T '' (ArtinGalois.PrincipalSeriesJacquet.PS C : Set (x.G n → ℂ)) = Set.univ)
    (he : ∀ g, ∀ f ∈ ArtinGalois.PrincipalSeriesJacquet.PS C, T (ArtinGalois.PrincipalSeriesJacquet.rr g f) = σ.π g (T f))
    (hi : ∀ f ∈ ArtinGalois.PrincipalSeriesJacquet.PS C, T f = 0 → f = 0) : ArtinGalois.PrincipalSeriesJacquet.Comp C 1 fun _ => σ := by
  refine ⟨![⊥, ArtinGalois.PrincipalSeriesJacquet.PS C], rfl, rfl, fun k => ?_⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine ⟨bot_le, fun g f hf => ?_, stab C, T, hs, fun f hf => ⟨fun h => (Submodule.mem_bot ℂ).2 (hi f hf h),
    fun h => ?_⟩, he⟩
  · show ArtinGalois.PrincipalSeriesJacquet.rr g f ∈ (⊥ : Submodule ℂ (x.G n → ℂ))
    rw [show f = 0 from (Submodule.mem_bot ℂ).1 hf, map_zero]; exact zero_mem _
  · rw [show f = 0 from (Submodule.mem_bot ℂ).1 h, map_zero]

theorem small (hn : n ≤ 1) {C : Fin n → (x.Kˣ →* ℂˣ)} (σ : LocalCorrespondence.Irr x n) (hσ : σ.Generic)
    (T : (x.G n → ℂ) →ₗ[ℂ] σ.V) (hs : T '' (ArtinGalois.PrincipalSeriesJacquet.PS C : Set (x.G n → ℂ)) = Set.univ) : finrank ℂ σ.V = 1 := by
  let E : PSs C →ₗ[ℂ] ℂ := (LinearMap.proj (1 : x.G n)).comp (PSs C).subtype
  have hE : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    refine Subtype.ext (funext fun g => ?_)
    have h := f.2.2 g 1 (fun i j hij => absurd hij (by
      haveI : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
      rw [Subsingleton.elim j i]; exact lt_irrefl _))
    rw [mul_one, show f.1 1 = 0 from hf, mul_zero] at h
    exact h
  haveI : FiniteDimensional ℂ (PSs C) := FiniteDimensional.of_injective E hE
  have h1 : finrank ℂ (PSs C) ≤ 1 := (LinearMap.finrank_le_finrank_of_injective hE).trans_eq (finrank_self ℂ)
  have ht : (⊤ : Submodule ℂ σ.V) = (PSs C).map T := by
    rw [eq_comm, eq_top_iff]
    intro y _
    obtain ⟨f, hf, rfl⟩ := hs.ge (Set.mem_univ y)
    exact ⟨f, principalSeries_eq C ▸ hf, rfl⟩
  haveI : FiniteDimensional ℂ σ.V := by
    haveI : Module.Finite ℂ (⊤ : Submodule ℂ σ.V) := by rw [ht]; infer_instance
    exact Module.Finite.equiv Submodule.topEquiv
  obtain ⟨ψ, hψ, hψ1⟩ := QuaternionJacquetLanglands.HolomorphicFormsSubspace.exists_psi x.v
  obtain ⟨w, ⟨Λ, a, -, rfl⟩, hW⟩ := hσ ψ hψ hψ1
  haveI : Nontrivial σ.V := by
    refine ⟨a, 0, fun e => hW (funext fun g => ?_)⟩
    show Λ (σ.π g a) = 0
    rw [e, map_zero, map_zero]
  refine le_antisymm ?_ Module.finrank_pos
  calc finrank ℂ σ.V = finrank ℂ (⊤ : Submodule ℂ σ.V) := (finrank_top ℂ σ.V).symm
    _ ≤ finrank ℂ (PSs C) := by rw [ht]; exact Submodule.finrank_map_le _ _
    _ ≤ 1 := h1

theorem deg_comm (a b : x.W) : LocalCorrespondence.LF.deg (a * b * a⁻¹ * b⁻¹) = 0 := by
  simp [LocalCorrespondence.LF.deg]

end ArtinGaloisProofs.PrincipalSeriesFixedDimension

open ArtinGaloisProofs.PrincipalSeriesFixedDimension in
theorem ArtinGalois.Fam.torDimOf_holds : ArtinGalois.Fam.TorDimOf := by
  unfold ArtinGalois.Fam.TorDimOf
  intro hFull hIrr hQuo hSph
  unfold ArtinGalois.Fam.TorDim
  intro x N ar ε r hL σ σ0 hσ hσ0 U0 hU0 hX I hI hlev
  obtain ⟨X, hX⟩ := hX
  have hA : LocalCorrespondence.IsArt ar := hL.1
  obtain ⟨hN0, b0, hb0⟩ := sum_eig hU0
  have one0 : ∀ g, (∀ i, (U0 i).ρ g 0 0 = 1) → LocalCorrespondence.LF.deg g = 0 → (r x N σ).ρ g = 1 := fun g h hg => by
    have h0 : (r x N σ0).ρ g = 1 := by
      refine Matrix.ext_of_mulVec_single fun i => ?_
      have : ((r x N σ0).ρ g).mulVecLin = LinearMap.id := b0.ext fun k => by simp [hb0, h]
      simpa [Matrix.col_apply, funext_iff, Matrix.one_apply, Pi.single_apply] using LinearMap.congr_fun this (Pi.single i 1)
    have := hX g hg
    rw [h0, one_mul] at this
    exact (X.isUnit.mul_eq_left).1 this.symm
  have evne : ∀ i g, ev1 (U0 i) g ≠ 0 := fun i g e => by
    have := (ev1 (U0 i)).map_mul g g⁻¹
    rw [mul_inv_cancel, map_one, e, zero_mul] at this
    exact one_ne_zero this
  have hcomm : ∀ a b, (r x N σ).ρ a * (r x N σ).ρ b = (r x N σ).ρ b * (r x N σ).ρ a := fun a b => by
    have h : a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
    rw [← map_mul, ← map_mul, h, map_mul _ (a * b * a⁻¹ * b⁻¹), one0 _ (fun i => ?_) (deg_comm a b), one_mul]
    show ev1 (U0 i) _ = 1
    refine mul_right_cancel₀ (evne i (b * a)) ?_
    rw [← map_mul, ← h, one_mul, map_mul, map_mul, mul_comm]
  obtain ⟨U, hU⟩ := sum_of_comm (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x N σ)) rfl hcomm
  obtain ⟨C, e, T, hC, hs, he⟩ := hQuo ar ε r hL x N σ U hU
  obtain ⟨-, bU, hbU⟩ := sum_eig hU
  have hμ : ∀ i, IsOpen {w | (ev1 (U0 i)).toHomUnits w = 1} := fun i => by
    have : IsOpen {w | ev1 (U0 i) w = 1} :=
      open_one (U0 i).smooth _ fun w h => by show (U0 i).ρ w 0 0 = 1; rw [h]; rfl
    convert this using 2
    funext w
    exact propext ⟨fun h => by simpa using congrArg Units.val h, fun h => Units.ext (by simpa using h)⟩
  choose C0 hc0 hC0 using fun i => ArtinGaloisProofs.e_e22.exChar hL x (ev1 (U0 i)).toHomUnits (hμ i)
  have hch0 : ∀ i, ArtinGalois.PrincipalSeriesJacquet.ChU ar (U0 i) (C0 i) := fun i w => by
    rw [hC0]; rfl
  have hsum0 : LocalCorrespondence.WD.IsSum U0 0 (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x N σ0)) := (ArtinGaloisProofs.f43.isSum_semisimplification_iff hN0).2 hU0
  obtain ⟨W, hW0, hW1, hfac⟩ := hFull ar ε r hL x N σ0 hσ0 hN0 C0 ⟨U0, hsum0, hch0⟩
  obtain ⟨-, -, -, T0, hs0, hk0, he0⟩ := hfac 0
  have e0 : W (0 : Fin 1).castSucc = ⊥ := hW0
  have e1 : W (0 : Fin 1).succ = ArtinGalois.PrincipalSeriesJacquet.PS C0 := hW1
  rw [e1] at hs0 hk0 he0
  rw [e0] at hk0
  have hi0 : ∀ f ∈ ArtinGalois.PrincipalSeriesJacquet.PS C0, T0 f = 0 → f = 0 := fun f hf h => (Submodule.mem_bot ℂ).1 ((hk0 f hf).1 h)
  suffices h : finrank ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (ArtinGalois.Fam.PrincipalCongruenceSet₂ N I)) ≤ finrank ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ0 (ArtinGalois.Fam.PrincipalCongruenceSet₂ N I)) ∧
      (0 < finrank ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (ArtinGalois.Fam.PrincipalCongruenceSet₂ N I)) →
        finrank ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (ArtinGalois.Fam.PrincipalCongruenceSet₂ N I)) = finrank ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ0 (ArtinGalois.Fam.PrincipalCongruenceSet₂ N I)) →
        (r x N σ).N = 0) from
    ⟨h.1, fun a b => ⟨U, (ArtinGaloisProofs.f43.isSum_semisimplification_iff (h.2 a b)).1 hU⟩⟩
  rcases cg_cases (n := N) I hI with ⟨γ, hγ1, ⟨b, hb, hb0', hbγ⟩, hK⟩ | hdeg
  ·
    have triv : ∀ (u : x.Kˣ), Valued.v (u : x.K) = 1 → Valued.v ((u : x.K) - 1) ≤ γ →
        ∃ g, ar x g = u ∧ LocalCorrespondence.LF.deg g = 0 ∧ ∀ i, (U0 i).ρ g 0 0 = 1 := fun u hu hu' => by
      obtain ⟨g, hg⟩ := (hA x).1 u
      refine ⟨g, hg, (ArtinGaloisProofs.f43.deg_zero hA g).2 (by rw [hg]; exact hu), fun i => ?_⟩
      refine hlev i u _ hu ⟨b, hb, hbγ ▸ hu'⟩ fun g' hg' => ?_
      rw [hch0 i g', hch0 i g, hg, hg']
    have L0 : Lvl C0 (CongruenceSubgroupOfDepth₂ x N γ) := lvl ⟨b, hb0', hbγ⟩ fun i u hu hu' => by
      obtain ⟨g, hg, -, h1⟩ := triv u hu hu'
      exact Units.ext (by rw [← hg, ← hch0 i g, h1 i]; rfl)
    have L : Lvl C (CongruenceSubgroupOfDepth₂ x N γ) := lvl ⟨b, hb0', hbγ⟩ fun i u hu hu' => by
      obtain ⟨g, hg, hd, h1⟩ := triv u hu hu'
      have h := hbU (e.symm i) g
      rw [show (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x N σ)).ρ g = 1 from one0 g h1 hd, Matrix.one_mulVec] at h
      have h' : (U (e.symm i)).ρ g 0 0 = 1 :=
        smul_left_injective ℂ (bU.ne_zero _) (h.symm.trans (one_smul ℂ _).symm)
      have hh := hC (e.symm i) g
      rw [Equiv.apply_symm_apply, h', hg] at hh
      exact Units.ext hh.symm
    have r1 := fix_le L σ T hs he
    have r0 := (fix_le L0 σ0 T0 hs0 he0).2.2 fun f hf h => hi0 f hf.1 h
    rw [hK, r0]
    refine ⟨r1.1, fun hpos heq => ?_⟩
    by_cases hlt : γ < 1
    · have hinj := r1.2.1 heq
      let W' : Submodule ℂ (x.G N → ℂ) := ArtinGalois.PrincipalSeriesJacquet.PS C ⊓ LinearMap.ker T
      have hst : ArtinGalois.PrincipalSeriesJacquet.Stab W' := fun g f hf => ⟨stab C g f hf.1, by
        rw [SetLike.mem_coe, LinearMap.mem_ker, he g f hf.1, show T f = 0 from hf.2, map_zero]⟩
      have hW' : W' = ⊥ := by
        by_contra hne
        obtain ⟨f, hf, hfx, hf0⟩ := ker_fix hlt L W' inf_le_left hst hne
        exact hf0 (hinj f hfx hf.2)
      exact hIrr ar ε r hL x N σ C (comp_one σ T hs he fun f hf h =>
        (Submodule.mem_bot ℂ).1 (hW' ▸ (⟨hf, h⟩ : f ∈ W')))
    · have hγ : γ = 1 := le_antisymm hγ1 (not_lt.1 hlt)
      haveI : Module.Finite ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (CongruenceSubgroupOfDepth₂ x N γ : Set (x.G N))) := Module.finite_of_finrank_pos hpos
      obtain ⟨y, hy⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).1 hpos
      exact hSph ar ε r hL x N σ hσ ⟨y.1, fun h => hy (Subtype.ext h), fun k hk =>
        mem_fixedVectors_iff.1 y.2 k (hγ ▸ KO_le_congruenceSubgroup_one hk)⟩
  ·
    rw [fix_top hdeg, fix_top hdeg, finrank_top, finrank_top]
    by_cases hn : 2 ≤ N
    · rw [finrank_of_not_finite (not_fin hn σ hσ), finrank_of_not_finite (not_fin hn σ0 hσ0)]
      exact ⟨le_rfl, fun h => absurd h (lt_irrefl 0)⟩
    · have hn1 : N ≤ 1 := by omega
      rw [small hn1 σ hσ T hs, small hn1 σ0 hσ0 T0 hs0]
      refine ⟨le_rfl, fun _ _ => ?_⟩
      interval_cases N
      · exact Subsingleton.elim _ _
      · exact nil_one _
