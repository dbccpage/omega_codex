import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.HeckeKernels.Mean
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors
open Loc
open Op hiding Level
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Fam.Source B} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔰.𝔈 (𝒦 v)} {N : ℕ}
  {X : Frame 𝔰.Q K 𝒦} {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {ϰ : U →* ℂ_[p]ˣ} {S : Set (RamanujanSelberg.Pl K)}
  {π : Z.Form} {Λ : ∀ v, Line (𝒦 v) N} {k : Kern K 𝒦 𝒱} {fund : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N} {η : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)}

theorem IsZeta.isKer (h : IsZeta X ϰ S k) (fit : Fits X 𝒱 hU ϰ S Λ) (hf : IsFund fund)
    (line : ∀ w s (g : (Λ w).J), kernelTranslate X s (atP X w g) k = ((Λ w).ϰ g : ℂ_[p]) • k) :
    IsKer (X.level 𝒱 hU ϰ) (X.level 𝒱 hU ϰ) (top K N) k ∧ ∀ π η, ClassOf X hU ϰ π η → ClassOf X hU ϰ π (cap (fund U) k η) := by
  have e s u := HeckeKernels.eigen fit h u fun w g _ => line w s g
  have hk := HeckeKernels.isKer (hU := hU) (hU' := hU) h (e _) (e _)
  exact ⟨hk, fun _ _ => HeckeKernels.class_cap hk h.closed hf fit.finite fit.std fit.std (by simpa only [HeckeKernels.orb_sum] using h.sph)⟩

theorem IsZeta.exact (h : IsZeta X ϰ S k) (fit : Fits X 𝒱 hU ϰ S Λ) (hf : IsFund fund) {v : P} {c : ℕ}
    (line : ∀ w ≠ v, ∀ s (g : (Λ w).J), kernelTranslate X s (atP X w g) k = ((Λ w).ϰ g : ℂ_[p]) • k)
    (lev : ∀ s, ∀ g ∈ cong (𝒦 v) N c, kernelTranslate X s (atP X v g) k = k) {ω} (sph : HasSph X 𝒱 π (Λ v) ω) (hη : ClassOf X hU ϰ π η)
    {s x} (hx : Rel s ω x) :
    Exact (X.level 𝒱 hU ϰ).IsCo (comb x fun g => cap (fund U) (kernelLineProj X (Λ v) (kernelTranslate X s (atP X v g) k)) η) := by
  have sm : k ∈ HeckeKernels.smooth X 𝒱 Λ v := fun s => ⟨mem_of_superset (hasBasis_cong.mem c) (lev s), (line · · s)⟩
  have m := HeckeKernels.kernelMean_mem_zetaKernels_inf_smooth sm h
  show (comb x fun g => HeckeKernels.capBilinearMap (fund U) η (HeckeKernels.mn X Λ (HeckeKernels.mn X Λ (HeckeKernels.km X 𝒱 s (atP X v g) k) v false) v true)) ∈ HeckeKernels.exacts _
  cases s
  · obtain ⟨l, hl⟩ := HeckeKernels.exists_linear_eq_kernelMean X 𝒱 Λ v false
    have swap {k} (sm : k ∈ HeckeKernels.smooth X 𝒱 Λ v) (h : IsZeta X ϰ S k) : HeckeKernels.mn X Λ (HeckeKernels.mn X Λ k v true) v false = HeckeKernels.mn X Λ (HeckeKernels.mn X Λ k v false) v true := by
      rw [← hl _ (HeckeKernels.kernelMean_mem_zetaKernels_inf_smooth sm h _).2, HeckeKernels.map_kernelMean sm]
      exact congrArg (Λ v).mean (funext fun g => by rw [hl _ (HeckeKernels.km_mem_smooth sm _ _), HeckeKernels.km_mean_comm sm (by decide)])
    simpa only [HeckeKernels.km_mean_comm sm Bool.false_ne_true, swap (HeckeKernels.km_mem_smooth sm _ _) (HeckeKernels.isZeta_km h _ _)] using HeckeKernels.source fit hf (m true).2 (m true).1 sph hη hx (HeckeKernels.km_kernelMean_eq_smul fit sm h)
  · simpa only [HeckeKernels.km_mean_comm sm Bool.false_ne_true.symm] using HeckeKernels.target fit hf (m false).2 (m false).1 sph hη hx (HeckeKernels.km_kernelMean_eq_smul fit sm h)

end ArtinSoluble.L.Multivectors
