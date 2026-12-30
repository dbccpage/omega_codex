import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaComponents.DecompositionUniqueness
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
noncomputable section
namespace ArtinSoluble.X.Fr.NonzeroMembersCuspidalSameSpace
open NumberField DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGaloisProofs.SpectralFamilyMembership
variable {k : Fld} [NumberField k] {N m : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)} {F : RamanujanSelberg.G k N → ℂ} {φ : Fin m → RamanujanSelberg.G k N → ℂ} {a : Fin m → RamanujanSelberg.Pl k → Multiset ℂ}

theorem part_mem (h : EigDec Sg F m φ a) (V : Submodule ℂ (RamanujanSelberg.G k N → ℂ)) (st : ∀ f ∈ V, ∀ v ∉ Sg, ∀ x, (fun g => f (g * RamanujanSelberg.finitePlaceEmbedding v x)) ∈ V)
    (mem : F ∈ V) (j) : φ j ∈ V := by
  obtain ⟨sum, -, sat, ne⟩ := h
  have key (s : Finset (Fin m)) (hs : j ∉ s) : ∃ c : Fin m → ℂ, c j ≠ 0 ∧ (∀ i ∈ s, c i = 0) ∧ ∑ i, c i • φ i ∈ V := by
    induction s using Finset.induction with
    | empty => exact ⟨1, one_ne_zero, by simp, by convert mem; ext; simp [sum]⟩
    | insert i s _ ih =>
      rw [Finset.mem_insert, not_or] at hs
      obtain ⟨c, c0, z, mem⟩ := ih hs.2
      obtain ⟨w, hw, ne⟩ := ne j i hs.1
      have := mt (esymm_eq ((sat j w hw).1.trans (sat i w hw).1.symm)) ne
      push Not at this
      obtain ⟨r, -, le, ne⟩ := this
      obtain ⟨ϖ, u⟩ := unifEx w
      have eig (i) := (sat i w hw).2.2 ϖ u r (le.trans (sat j w hw).1.le)
      have hk : RamanujanSelberg.hecke w (RamanujanSelberg.blockScalarDiagonal r ϖ) (∑ i, c i • φ i) ∈ V := by
        rw [funext (ArtinGaloisProofs.SpectralMeasureMeasurability.hecke_eq w _ _), ← Finset.sum_fn]
        exact V.sum_mem fun _ _ => st _ mem w hw _
      let l (i) : ℂ := √(RamanujanSelberg.q w) ^ (r * (N - r)) * (a i w).esymm r
      refine ⟨fun x => (l x - l i) * c x, mul_ne_zero (sub_ne_zero.2 (mt (mul_left_cancel₀ (pow_ne_zero _ (q_ne w))) ne)) c0, by simp +contextual [z], ?_⟩
      convert V.sub_mem hk (V.smul_mem (l i) mem)
      ext g
      simp only [Pi.sub_apply, ArtinGaloisProofs.SpectralMeasureMeasurability.hecke_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at eig ⊢
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, eig]; ring
  obtain ⟨c, c0, z, mem⟩ := key {j}ᶜ (by simp)
  rwa [Fintype.sum_eq_single j fun i h => by rw [z i (by simpa), zero_smul], V.smul_mem_iff c0] at mem

variable {𝕜 : Type} [RCLike 𝕜]

theorem emb_comm {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →ₙ+* C) (g : B →ₙ+* C) (h : ∀ a b, f a * g b = 0)
    (x : GL (Fin N) A) (y) : RamanujanSelberg.emb f x * RamanujanSelberg.emb g y = RamanujanSelberg.emb g y * RamanujanSelberg.emb f x := by
  have : Commute ((x.1 - 1).map f) ((y.1 - 1).map g) := Matrix.ext fun i j => by simp only [Matrix.mul_apply, Matrix.map_apply, mul_comm (g _), h]
  exact Units.ext ((Commute.one_left _).add_left ((Commute.one_right _).add_right this))

theorem capelliEigenfunction_rightTranslate {H : Type} [Group H] {j : GL (Fin N) 𝕜 →* H} {f : H → ℂ} {l} (h : RamanujanSelberg.CapelliAlongHomomorphism.Good j l f) {x : H} (c : ∀ y, j y * x = x * j y) :
    RamanujanSelberg.CapelliAlongHomomorphism.Good j l fun g => f (g * x) := by
  refine ⟨fun g => by simpa only [mul_assoc, c] using h.1 (g * x), fun u g => .trans ?_ (h.2 u (g * x))⟩
  refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  generalize List.finRange N = s
  induction s generalizing g with
  | nil => rfl
  | cons b s ih =>
    rw [List.foldr_cons, List.foldr_cons, funext ih]
    generalize List.foldr _ f s = f'
    simp only [RamanujanSelberg.elementaryLieDerivative, RamanujanSelberg.lie, mul_assoc, c]

theorem part_inf (h : EigDec Sg F m φ a) {τ l} (i : RamanujanSelberg.HasInfinitesimalCharacter τ F l) (j) : RamanujanSelberg.HasInfinitesimalCharacter τ (φ j) l := by
  have key {𝕜 : Type} [RCLike 𝕜] {w : InfinitePlace k} (e : _ ≃+* 𝕜) (i : RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding w e) F l) : RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding w e) (φ j) l :=
    ⟨i.1, part_mem h ⟨⟨⟨{f | RamanujanSelberg.CapelliAlongHomomorphism.Good (RamanujanSelberg.infinitePlaceEmbedding w e) l f}, RamanujanSelberg.CapelliAlongHomomorphism.good_add RamanujanSelberg.capCalc⟩, RamanujanSelberg.CapelliAlongHomomorphism.good_zero RamanujanSelberg.capCalc _ _⟩,
      fun c _ h => RamanujanSelberg.CapelliAlongHomomorphism.good_smul RamanujanSelberg.capCalc h c⟩
      (fun f h v _ x => capelliEigenfunction_rightTranslate h fun y => emb_comm _ _ (fun _ _ => Prod.ext (mul_zero _) (zero_mul _)) y x) i.2 j⟩
  exact ⟨fun e => key e (i.1 e), fun e a b => key e (i.2 e a b)⟩

end ArtinSoluble.X.Fr.NonzeroMembersCuspidalSameSpace
