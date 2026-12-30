import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.CoreReduction
import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypes.PositiveRootCount
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.KTypeCochainVanishing
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.PositiveRootIndex
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem conjEmbedding_conjEmbedding₄ (ι : D.K →+* ℂ) : cj D (cj D ι) = ι := by
  ext x; simp [cj]

include j in
theorem cj_ne_self (ι : D.K →+* ℂ) : cj D ι ≠ ι := by
  rcases phi_or D j ι with h | h
  · exact conjEmbedding_ne_of_phi D j h
  · intro e
    exact conjEmbedding_ne_of_phi D j h (by rw [e, e])

include j in
theorem isC (ι : D.K →+* ℂ) : (InfinitePlace.mk ι).IsComplex :=
  InfinitePlace.isComplex_mk_iff.2 (fun h => cj_ne_self D j ι h)

include j in
theorem ext_bij (ι : D.K →+* ℂ) : Function.Bijective (ext D ι) := by
  have hb := InfinitePlace.Completion.bijective_extensionEmbedding_of_isComplex (isC D j ι)
  have hs : Function.Bijective (starRingEnd ℂ) :=
    Function.Involutive.bijective (fun z => by simp)
  clear j
  unfold ext
  split_ifs
  · exact hb
  · exact hs.comp hb

include j in
theorem ext_conj (ι : D.K →+* ℂ) (f : InfiniteAdeleRing D.K) :
    ext D ι (f (InfinitePlace.mk ι)) =
      starRingEnd ℂ (ext D (cj D ι) (f (InfinitePlace.mk (cj D ι)))) := by
  have h1 : ∀ κ : D.K →+* ℂ, ext D κ (f (InfinitePlace.mk κ)) =
      if (InfinitePlace.mk κ).embedding = κ then
        InfinitePlace.Completion.extensionEmbedding (InfinitePlace.mk κ) (f (InfinitePlace.mk κ))
      else starRingEnd ℂ
        (InfinitePlace.Completion.extensionEmbedding (InfinitePlace.mk κ) (f (InfinitePlace.mk κ))) := by
    intro κ; unfold ext; split_ifs <;> rfl
  have hm : InfinitePlace.mk (cj D ι) = InfinitePlace.mk ι := InfinitePlace.mk_conjugate_eq ι
  rw [h1, h1, hm]
  have hne := cj_ne_self D j ι
  rcases InfinitePlace.embedding_mk_eq ι with he | he
  · have h2 : ¬ (InfinitePlace.mk ι).embedding = cj D ι := by rw [he]; exact fun e => hne e.symm
    rw [if_pos he, if_neg h2]; simp
  · have he' : (InfinitePlace.mk ι).embedding = cj D ι := he
    have h2 : ¬ (InfinitePlace.mk ι).embedding = ι := by rw [he']; exact hne
    rw [if_neg h2, if_pos he']

def eqv (ι : {ι : D.K →+* ℂ // Phi D j ι}) : (InfinitePlace.mk ι.1).Completion ≃+* ℂ :=
  RingEquiv.ofBijective (ext D ι.1) (ext_bij D j ι.1)

def Psi : ({ι : D.K →+* ℂ // Phi D j ι} → ℂ) ≃+* InfiniteAdeleRing D.K :=
  (RingEquiv.piCongrRight (fun ι => (eqv D j ι).symm)).trans
    (RingEquiv.piCongrLeft (fun w : InfinitePlace D.K => w.Completion) (phiEquiv D j))

theorem Psi_spec (z : {ι : D.K →+* ℂ // Phi D j ι} → ℂ) (ι : {ι : D.K →+* ℂ // Phi D j ι}) :
    ext D ι.1 ((Psi D j z) (InfinitePlace.mk ι.1)) = z ι := by
  have h : (Psi D j z) (phiEquiv D j ι) = (eqv D j ι).symm (z ι) := by
    show Equiv.piCongrLeft (fun w : InfinitePlace D.K => w.Completion) (phiEquiv D j)
      (fun ι => (eqv D j ι).symm (z ι)) (phiEquiv D j ι) = _
    exact Equiv.piCongrLeft_apply_apply _ _ _ _
  have h2 : (Psi D j z) (InfinitePlace.mk ι.1) = (eqv D j ι).symm (z ι) := h
  rw [h2]
  exact (eqv D j ι).apply_symm_apply (z ι)

def adeleInfinitePart₂ : RamanujanSelberg.Ad D.K →+* InfiniteAdeleRing D.K := RingHom.fst _ _
def adeleFinitePart₂ : RamanujanSelberg.Ad D.K →+* FiniteAdeleRing (𝓞 D.K) D.K := RingHom.snd _ _
theorem A_ext (x y : RamanujanSelberg.Ad D.K) (h1 : adeleInfinitePart₂ D x = adeleInfinitePart₂ D y) (h2 : adeleFinitePart₂ D x = adeleFinitePart₂ D y) : x = y :=
  Prod.ext h1 h2

def hMat (k : (D.K →+* ℂ) → Matrix (Fin D.N) (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) (RamanujanSelberg.Ad D.K) :=
  Matrix.of fun a b => ((Psi D j (fun ι => k ι.1 a b) : InfiniteAdeleRing D.K),
    (if a = b then 1 else 0 : FiniteAdeleRing (𝓞 D.K) D.K))

theorem hMat_fst (k : (D.K →+* ℂ) → Matrix (Fin D.N) (Fin D.N) ℂ) (a b : Fin D.N) :
    adeleInfinitePart₂ D (hMat D j k a b) =
      Psi D j (fun ι => k ι.1 a b) := rfl

theorem hMat_snd (k : (D.K →+* ℂ) → Matrix (Fin D.N) (Fin D.N) ℂ) (a b : Fin D.N) :
    adeleFinitePart₂ D (hMat D j k a b) =
      if a = b then 1 else 0 := rfl

theorem hMat_mul (k k' : (D.K →+* ℂ) → Matrix (Fin D.N) (Fin D.N) ℂ) (hk : ∀ ι, k ι * k' ι = 1) :
    hMat D j k * hMat D j k' = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  apply A_ext
  · simp only [map_sum, map_mul, hMat_fst]
    have e2 : ∀ c, Psi D j (fun ι => k ι.1 a c) * Psi D j (fun ι => k' ι.1 c b) =
        Psi D j (fun ι => k ι.1 a c * k' ι.1 c b) := fun c => (map_mul _ _ _).symm
    rw [Finset.sum_congr rfl (fun c _ => e2 c)]
    rw [← map_sum]
    have h2 : (∑ c, fun ι : {ι : D.K →+* ℂ // Phi D j ι} => k ι.1 a c * k' ι.1 c b) =
        fun ι => (k ι.1 * k' ι.1) a b := by
      funext ι; simp [Finset.sum_apply, Matrix.mul_apply]
    rw [h2]
    simp only [hk]
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.one_apply_eq, if_true, map_one]
      exact map_one _
    · simp only [Matrix.one_apply_ne hab, if_neg hab, map_zero]
      exact map_zero _
  · simp only [map_sum, map_mul, hMat_snd]
    by_cases hab : a = b <;> simp [hab]

def hU (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : RamanujanSelberg.G D.K D.N :=
  ⟨hMat D j (fun ι => (k ι : Matrix (Fin D.N) (Fin D.N) ℂ)),
    hMat D j (fun ι => (((k ι)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ)),
    hMat_mul D j _ _ (fun ι => by simp), hMat_mul D j _ _ (fun ι => by simp)⟩

theorem isInfiniteCoordinate_adelicLift (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InUnitaryCompactSubgroup D k) : IsInfK D j k (hU D j k) := by
  refine ⟨fun a b => rfl, fun ι => ?_⟩
  unfold twistedInfiniteCoordinate
  split_ifs with hι
  · ext a b
    exact Psi_spec D j (fun ι' => (k ι'.1 : Matrix (Fin D.N) (Fin D.N) ℂ) a b) ⟨ι, hι⟩
  · have hι' : Phi D j (cj D ι) := (phi_or D j ι).resolve_left hι
    set Y := Matrix.GeneralLinearGroup.map ((ext D ι).comp ((Pi.evalRingHom _ (InfinitePlace.mk ι)).comp
      (RingHom.fst _ _))) (hU D j k) with hY
    have hK : (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) * star (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.1 (hk ι).2
    have hYv : (Y : Matrix (Fin D.N) (Fin D.N) ℂ) = (k ι : Matrix (Fin D.N) (Fin D.N) ℂ).map (starRingEnd ℂ) := by
      ext a b
      show ext D ι ((adeleInfinitePart₂ D (hMat D j (fun ι => (k ι : Matrix (Fin D.N) (Fin D.N) ℂ)) a b))
        (InfinitePlace.mk ι)) = _
      rw [hMat_fst, ext_conj D j ι, Psi_spec D j _ ⟨cj D ι, hι'⟩]
      simp only [(hk ι).1]
      rfl
    have hinv : ((Y⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) = (k ι : Matrix (Fin D.N) (Fin D.N) ℂ)ᵀ := by
      apply Units.inv_eq_of_mul_eq_one_right
      rw [hYv]
      have h3 := congrArg Matrix.transpose hK
      rw [Matrix.transpose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose, ← Matrix.transpose_map,
        Matrix.transpose_transpose, Matrix.transpose_one] at h3
      exact h3
    apply Units.ext
    show ((Y⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ)ᵀ = _
    rw [hinv, Matrix.transpose_transpose]

theorem exists_adele_infiniteCoordinate (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InUnitaryCompactSubgroup D k) : ∃ h, IsInfK D j k h :=
  ⟨hU D j k, isInfiniteCoordinate_adelicLift D j k hk⟩

end ArtinGaloisProofs.KTypeCochainVanishing
