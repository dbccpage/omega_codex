import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Radical.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Shapiro
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation.LeviFactorOperator
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh
open scoped Topology ArtinAllFields.Cx.Lc

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R]

def blkCut (B : Blk N M K) (S : Set (Pl K)) : Blk N M K := ⟨B.V ∩ S, B.o, B.le⟩

theorem isTri_cut (X : Side p K) (B : Blk N M K) (S : Set (Pl K)) (b : GA K N) (g : GA K M) (t : Fin N → (Af K)ˣ) :
    (blkCut B S).IsTri X (part S b) g t ↔ B.IsTri X (part S b) g t := by
  rw [Par.isTri_iff, Par.isTri_iff]
  refine forall_congr' fun v => ?_
  by_cases hv : v ∈ S
  · have hh : ∀ i, (blkCut B S).Has v i ↔ B.Has v i := fun i => by simp [Blk.Has, blkCut, hv]
    have e₁ : Par.lab (blkCut B S) v = Par.lab B v := funext fun i => by simp [Par.lab, hh]; rfl
    have e₂ : ∀ m : Matrix (Fin N) (Fin N) (v.adicCompletion K), Par.bl (blkCut B S) v m = Par.bl B v m := fun m => by
      unfold Par.bl
      exact if_congr (by simp [blkCut, hv]) rfl rfl
    have e₃ : ∀ (m : Matrix (Fin N) (Fin N) (v.adicCompletion K)) i, Par.dl (blkCut B S) v m i = Par.dl B v m i := fun m i => by
      simp [Par.dl, hh]
    simp only [e₁, e₂, e₃]
  · rw [show evG v (part S b) = 1 by simp [hv]]
    simp [Matrix.blockTriangular_one]

theorem parRel_cut [Algebra ℤ_[p] R] (X : Side p K) (B : Blk N M K) (S : Set (Pl K)) (δ : Fin N → (Af K)ˣ →* Rˣ) :
    parRel X S δ (blkCut B S) = parRel X S δ B := by
  ext ⟨b, g, r⟩
  refine exists_congr fun t => ?_
  rw [isTri_cut]
  refine and_congr_right fun h => ?_
  have one : ∀ v, v ∉ S → eps p {v} R (X.cls g) = 1 := fun v hv => by
    have eg : part {v} g = 1 := ga_ext fun w => by
      by_cases hw : w = v
      · subst hw
        have := ((Par.isTri_iff.1 h) w).2.1
        refine Units.ext ?_
        simpa [hv] using this
      · simp [hw]
    show Units.map _ ((Classical.epsilon (IsEps p)) (part {v} (X.cls g))) = 1
    rw [← cls_part, eg, map_one, map_one, map_one]
  have hw : (∏ᶠ v ∈ (blkCut B S).V, eps p {v} R (X.cls g) ^ if v ∈ X.P then (blkCut B S).o v else N - M - (blkCut B S).o v)
      = ∏ᶠ v ∈ B.V, eps p {v} R (X.cls g) ^ if v ∈ X.P then B.o v else N - M - B.o v :=
    finprod_mem_inter_mulSupport_eq' _ _ _ fun v hv => ⟨fun m => m.1, fun m => ⟨m, by_contra fun n => hv (by simp [one v n])⟩⟩
  dsimp only
  rw [hw]

theorem indMap_par_surj [Algebra ℤ_[p] R] (X : Side p K) (B : Blk N M K) {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ}
    (hS : IsChar p S δ) {V V' : Rep.{0} R (GA K M)} (φ : V ⟶ V') (sV : IsSmoothRep V) (sV' : IsSmoothRep V')
    (hφ : Function.Surjective φ.hom) : Function.Surjective (indMap (parRel X S δ B) φ) := by
  rw [← parRel_cut X B S δ]
  intro y
  refine (ArtinAllFields.EF.Sh.par_exact X hS.lev.finite hS.nil hS.smooth (B := blkCut B S) Set.inter_subset_right φ
    (0 : V' ⟶ V') sV sV' (fun z => ⟨fun _ => hφ z, fun _ => rfl⟩) y).1 ?_
  exact Subtype.ext (funext fun _ => rfl)

theorem compactInd_map_surjective {T : Set (Pl K)} {J : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt T J) {W W' : Rep.{0} R J} (q : W ⟶ W')
    (sm : IsSmoothRep W) (hq : Function.Surjective q.hom) : Function.Surjective ((compactInductionFunctor R T J).map q).hom := by
  obtain ⟨C, e⟩ := Par.exists_sum hJ
  have sm' : IsSmoothRep W' := fun w => by
    obtain ⟨x, rfl⟩ := hq w
    exact (sm x).mono fun g h => by rw [← Rep.hom_comm_apply, h]
  obtain ⟨E, hE⟩ := e R W sm
  obtain ⟨E', hE'⟩ := e R W' sm'
  intro f
  choose s hs using hq
  refine ⟨E.symm ((E' f).mapRange (fun y => if y = 0 then 0 else s y) (by simp)), E'.injective (Finsupp.ext fun c => ?_)⟩
  rw [hE']
  show q.hom ((E.symm _).1 c) = _
  rw [← hE, LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]
  split_ifs with h
  · rw [map_zero, h]
  · exact hs _

section coef
variable {H : Type} [Group H] {𝔅 : Set (GA K N × H × R)} {V V' : Rep.{0} R H} (φ : V ⟶ V')

theorem coef_pre {S : Set (Pl K)} {U : Subgroup (GA K N)} (hφ : Function.Injective φ.hom) {g : GA K N → V}
    (h : φ.hom ∘ g ∈ coef S U (indSub 𝔅 V')) : g ∈ coef S U (indSub 𝔅 V) := by
  obtain ⟨a, b, c, C, k, e⟩ := h
  refine ⟨fun x => ?_, fun u hu y => hφ (b u hu y), c.mono fun x hx y => hφ (hx y), C, k,
    fun y hy => hφ (by rw [map_zero]; exact e y hy)⟩
  obtain ⟨a, c, C, k, e⟩ := a x
  refine ⟨fun d hd y => hφ ?_, c.mono fun y hy z => hφ (hy z), C, k, fun y hy => hφ (by rw [map_zero]; exact e y hy)⟩
  rw [map_smul, Rep.hom_comm_apply]
  exact a d hd y

theorem coef_lift {S : Set (Pl K)} (off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅) (hφ : Function.Surjective (indMap 𝔅 φ))
    {F : GA K N → V'} (m : F ∈ coef S (cong p K N) (indSub 𝔅 V')) :
    ∃ G ∈ coef S (cong p K N) (indSub 𝔅 V), φ.hom ∘ G = F := by
  obtain ⟨E, hE⟩ := ExactFreeChains.exists_lattices p V off
  obtain ⟨E', hE'⟩ := ExactFreeChains.exists_lattices p V' off
  obtain ⟨y, hy⟩ := E'.surjective ⟨F, m⟩
  obtain ⟨x, rfl⟩ : y ∈ Set.range (Finsupp.mapRange (indMap 𝔅 φ) (map_zero _)) := by
    rw [Finsupp.range_mapRange]
    exact fun l => hφ _
  refine ⟨_, (E x).2, funext fun a => ?_⟩
  have := congrFun (congrArg Subtype.val hy) a
  simp only [hE', Finsupp.mapRange_apply, indMap_apply] at this
  simp [hE, this]

end coef

end ArtinAllFieldsProofs.StrataBlockAnnihilation.LeviFactorOperator
