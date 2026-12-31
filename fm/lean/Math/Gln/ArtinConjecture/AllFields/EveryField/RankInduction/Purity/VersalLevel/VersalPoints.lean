import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.VersalLevel.CharacterQuotient
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.VersalLevel.UniformLevel
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.Quotient
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Sums
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.VersalLevel
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
  {𝔶 : Ideal (𝒰 O D.K n)} {C : Cut n} {𝔠 : Cond D.K} {B B' K : Type} [CommRing B] [CommRing B'] [Field K] {Z : Set D.K.G}

theorem edge_le (z : C.edge ∈ 𝔠.zero) : sols O n S ⊔ tIdeal O D n {C.edge} ≤ 𝔠.all O n S :=
  sup_le le_sup_left (Ideal.span_le.2 (by rintro _ ⟨j, (h : _ = _), rfl⟩; exact eqn_mem (.zero j (h ▸ z))))

theorem p_mem (m : 𝔠.modp) : (p : 𝒰 O D.K n) ∈ 𝔠.all O n S := by
  rw [← map_natCast (algebraMap O _)]; exact eqn_mem (.modp _ m (IsScal.p_mem (O := O)))

variable (C T Z) in
def IsVersalPoint (f : 𝒰 O D.K n →+* B) (φ : B →+* K) : Prop := letI := φ.toAlgebra; IsVersal B T (quotRep C (φ.comp f) 1) Z

variable (e : C.k' = 0)
include e

theorem quotRep_sum {f : 𝒰 O D.K n →+* B} (h : tIdeal O D n {C.edge} ≤ RingHom.ker f) (ψ) : quotRep C (f.comp (sumMap O D C).toRingHom) ψ = quotRep C f ψ := by
  obtain ⟨a, b, -⟩ := sumMap_sub_mem_tIdeal (O := O) (D := D) (C := C)
  have (g : D.K.G) : (f.comp (sumMap O D C).toRingHom).mapMatrix (ratio O C g) = f.mapMatrix (ratio O C g) := by
    have : C.other O D.K (((uS O D.K C.k').x g⁻¹).y 0 0) = dg O (sh C.c' (0 : Fin 1)) g⁻¹ := congrArg (fun P : Sol D.K C.k' (𝒰 O D.K n) => (P.x g⁻¹).y 0 0) (C.map_other (O := O))
    rw [ratio, InnerPoints.map_smul', InnerPoints.map_smul', ← sub_mat _ (Summands₂.cut_le C), ← sub_mat _ (Summands₂.cut_le C), ← this]
    exact congrArg₂ (fun (a : B) (m : Mat C.k B) => a • m) ((RingHom.sub_mem_ker_iff f).1 (h (b _))) (Matrix.ext fun _ _ => (RingHom.sub_mem_ker_iff f).1 (h (a _)))
  simp only [RingHom.mapMatrix_apply] at this
  simp only [quotRep, quot_eq]
  cases C.first <;> simp only [cond_true, cond_false, Matrix.transpose_map, this]

section
variable {f : 𝒰 O D.K n →+* B} (h : sols O n S ⊔ tIdeal O D n {C.edge} ≤ RingHom.ker f)
include h

theorem quotRep_one (g) : quotRep C f 1 g = (quot O C g).map f := (quotRep_apply e h 1 g).trans (one_smul B _)

theorem quotRep_map (φ : B →+* B') : (quotRep C f 1).map φ = quotRep C (φ.comp f) 1 := MonoidHom.ext fun g => by
  rw [MatRep.map_apply, quotRep_one e h, quotRep_one e (f := φ.comp f) fun _ m => (congrArg φ (h m)).trans (map_zero φ)]; rfl

theorem vers_comp_iff [IsCNL B] [IsCNL B'] [CharP K p] (su : Function.Surjective f) (g : B →+* B') (loc : IsLocalHom (g.comp f)) (φ : B' →+* K) :
    IsVersalPoint S C Z (g.comp f) φ ↔ IsVersalPoint S C Z f (φ.comp g) := by
  have : IsLocalHom f := .of_surjective f su
  algebraize [g, φ, φ.comp g]
  have : IsLocalHom (algebraMap B B') := ⟨su.forall.2 fun r u => (loc.1 r u).map f⟩
  exact isVersal_extend (ρ := quotRep C ((φ.comp g).comp f) 1) (quotRep_map e h (φ.comp g) ▸ (DirectSums.quotRep_isRep e h).base K) B'
end

variable (C 𝔶) in
structure Good (z : Ideal (𝒰 O D.K n)) : Prop where
  le : z ≤ 𝔶
  avoids : (uS O D.K n).Avoids O 0 z
  t : ∀ j : Fin n, j.1 ≠ C.edge → (uS O D.K n).t j ∉ z

variable (y : IsBase A 𝔶) (z : C.edge ∈ 𝔠.zero)
include y z

theorem fit_quotRep_of_good [CharP K p] [IsAlgClosed K] {f : 𝒰 O D.K n →+* K} (l : 𝔠.all O n S ≤ RingHom.ker f) (G : Good 𝔶 C (RingHom.ker f)) : Fit A (quotRep C f 1) := by
  have key (M : MatRep D.K.G (Fin (C.k + 1)) K) (hM : ∀ g, M g = f.mapMatrix (ratio O C g)) : Fit A M := by
    have (g : D.K.G) : (M g - 1).det = f (ratio O C g - 1).det := by rw [RingHom.map_det, map_sub, map_one, hM]
    refine ⟨plain y e l z G.le G.t hM, fun v w => ?_, fun v a => ?_⟩ <;> simp only [this]
    exacts [exists_wild l e z G.avoids ⟨v, w⟩, fun m => det_frob y e a (G.le m)]
  have h := quotRep_one e ((edge_le z).trans l)
  simp only [quot_eq] at h
  generalize quotRep C f 1 = M at h ⊢
  cases s : C.first <;> simp only [s, cond_true, cond_false] at h
  · rw [show M = M.dual.dual from MonoidHom.ext fun g => by simp]
    exact (key _ fun g => by rw [MatRep.dual_apply, h, inv_inv]; rfl).dual
  · exact key M h

theorem eventually_vers_of_good (m : 𝔠.modp) (lv : D.IsLevel A.set S) (hS : S.L1) [IsCNL B] (f : 𝒰 O D.K n →+* B) [IsLocalHom f] (l : 𝔠.all O n S ≤ RingHom.ker f) :
    ∀ᶠ T in far A, ∀ (K : Type) [Field K] [CharP K p] [IsAlgClosed K] (φ : B →+* K), Good 𝔶 C (RingHom.ker (φ.comp f)) →
      IsVersalPoint T C {g | ∃ v, Wild v ∧ g ∈ Dec v} f φ := by
  have h := (edge_le z).trans l
  have pro (g : D.K.G) (m : ↑g ∈ EisensteinLadder.pKer S) : quotRep C f 1 g = 1 := by
    rw [quotRep_one e h, quot_eq]
    cases C.first
    exacts [(congrArg Matrix.transpose (ratio_one l e z (g := g⁻¹) (inv_mem m))).trans Matrix.transpose_one, ratio_one l e z m]
  refine (uniform (Φ := fun I => Good 𝔶 C (I.comap f)) (DirectSums.quotRep_isRep e h) pro lv hS ((map_natCast f p).symm.trans (l (p_mem m)))
    (fun I J le G => ⟨(Ideal.comap_mono le).trans G.le, fun v i j ne => (G.avoids v ne).imp fun _ a b => a (le b), fun j a b => G.t j a (le b)⟩)
    fun K _ _ _ _ G => ?_).mono fun T H K _ _ _ φ G => ?_
  · rw [MatRep.base, quotRep_map e h]
    exact fit_quotRep_of_good e y z (S := S) (fun _ m => (congrArg (algebraMap B K) (l m)).trans (map_zero _)) G
  let := φ.toAlgebra
  have := H K G
  rw [MatRep.base, quotRep_map e h] at this
  obtain ⟨a, b, V, h₁, h₂, h₃, h₄, h₅, h₆⟩ := this
  exact ⟨a, b, V, h₁, h₂, h₃, h₄, fun ξ m g ⟨v, w, d⟩ => h₅ ξ m g ⟨v, S.mem_primes.2 (S.isLevel.pPlaces_subset w), d⟩, h₆⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.VersalLevel
