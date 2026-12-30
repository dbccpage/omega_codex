import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.SatakeUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransposeInverse.SatakeParameters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SatakeAutomorphismTransport
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {w w' : RamanujanSelberg.Pl F}

def lT (e : w.adicCompletion F ≃+* w'.adicCompletion F) :
    GL (Fin n) (w.adicCompletion F) →* GL (Fin n) (w'.adicCompletion F) :=
  GeneralLinearGroup.map e.toRingHom

theorem localGLMap_apply_symm (e : w.adicCompletion F ≃+* w'.adicCompletion F) (g : GL (Fin n) (w'.adicCompletion F)) :
    lT e (lT e.symm g) = g :=
  Units.ext (Matrix.ext fun _ _ => e.apply_symm_apply _)

theorem localGLMap_symm_apply (e : w.adicCompletion F ≃+* w'.adicCompletion F) (g : GL (Fin n) (w.adicCompletion F)) :
    lT e.symm (lT e g) = g :=
  Units.ext (Matrix.ext fun _ _ => e.symm_apply_apply _)

theorem localGLMap_mem_KO {e : w.adicCompletion F ≃+* w'.adicCompletion F} (he : ∀ x, Valued.v (e x) = Valued.v x)
    {g : GL (Fin n) (w.adicCompletion F)} (h : g ∈ RamanujanSelberg.KO w n) : lT e g ∈ RamanujanSelberg.KO w' n := by
  obtain ⟨k, rfl⟩ := h
  let f : w.adicCompletionIntegers F →+* w'.adicCompletionIntegers F :=
    (e.toRingHom.comp (w.adicCompletionIntegers F).subtype).codRestrict
      (w'.adicCompletionIntegers F) fun x => (he _).le.trans x.2
  exact ⟨GeneralLinearGroup.map f k, rfl⟩

theorem val_symm {e : w.adicCompletion F ≃+* w'.adicCompletion F} (he : ∀ x, Valued.v (e x) = Valued.v x)
    (x : w'.adicCompletion F) : Valued.v (e.symm x) = Valued.v x := by
  rw [← he, e.apply_symm_apply]

variable {e : w.adicCompletion F ≃+* w'.adicCompletion F}

theorem hecke_mv (he : ∀ x, Valued.v (e x) = Valued.v x) (A : RamanujanSelberg.G F n →* RamanujanSelberg.G F n)
    (hA : ∀ k, A (RamanujanSelberg.finitePlaceEmbedding w k) = RamanujanSelberg.finitePlaceEmbedding w' (lT e k)) {φ : RamanujanSelberg.G F n → ℂ}
    (hK : ∀ k ∈ RamanujanSelberg.KO w' n, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding w' k) = φ g)
    (t : GL (Fin n) (w.adicCompletion F)) (g : RamanujanSelberg.G F n) :
    RamanujanSelberg.hecke w t (fun x => φ (A x)) g = RamanujanSelberg.hecke w' (lT e t) φ (A g) := by
  have hKi : ∀ k ∈ RamanujanSelberg.KO w' n, lT e.symm k ∈ RamanujanSelberg.KO w n := fun k hk => localGLMap_mem_KO (val_symm he) hk
  let lQ : GL (Fin n) (w.adicCompletion F) ⧸ RamanujanSelberg.KO w n → GL (Fin n) (w'.adicCompletion F) ⧸ RamanujanSelberg.KO w' n :=
    Quotient.map' (lT e) fun a b h => by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      rw [← map_inv, ← map_mul]
      exact localGLMap_mem_KO he h
  have lQ_mk : ∀ a : GL (Fin n) (w.adicCompletion F), lQ a = (lT e a : _ ⧸ RamanujanSelberg.KO w' n) := fun _ => rfl
  refine finsum_mem_eq_of_bijOn lQ ⟨?_, ?_, ?_⟩ fun x _ => ?_
  · rintro _ ⟨k, rfl⟩
    refine ⟨⟨lT e k.1, localGLMap_mem_KO he k.2⟩, ?_⟩
    show _ = lQ ((k.1 * t : GL (Fin n) _) : _ ⧸ RamanujanSelberg.KO w n)
    rw [lQ_mk, map_mul]
    rfl
  · intro x _ y _
    induction x using QuotientGroup.induction_on with
    | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      intro h
      rw [lQ_mk, lQ_mk, QuotientGroup.eq] at h
      have := hKi _ h
      rw [map_mul, map_inv, localGLMap_symm_apply, localGLMap_symm_apply] at this
      exact QuotientGroup.eq.2 this
  · rintro _ ⟨k, rfl⟩
    refine ⟨((lT e.symm k.1 * t : GL (Fin n) _) : _ ⧸ RamanujanSelberg.KO w n), ⟨⟨_, hKi _ k.2⟩, rfl⟩, ?_⟩
    rw [lQ_mk, map_mul, localGLMap_apply_symm]
    rfl
  · obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w' n) (lT e x.out)
    have e' : lQ x = (lT e x.out : _ ⧸ RamanujanSelberg.KO w' n) := by rw [← lQ_mk, QuotientGroup.out_eq']
    show φ (A (g * RamanujanSelberg.finitePlaceEmbedding w x.out)) = _
    rw [e', hk, map_mul, hA, map_mul, ← mul_assoc, hK _ k.2]

theorem sat_mv (he : ∀ x, Valued.v (e x) = Valued.v x) (hq : RamanujanSelberg.q w = RamanujanSelberg.q w') (A : RamanujanSelberg.G F n →* RamanujanSelberg.G F n)
    (hA : ∀ k, A (RamanujanSelberg.finitePlaceEmbedding w k) = RamanujanSelberg.finitePlaceEmbedding w' (lT e k)) {φ : RamanujanSelberg.G F n → ℂ} {a : Multiset ℂ} (h : RamanujanSelberg.Sat w' φ a) :
    RamanujanSelberg.Sat w (fun x => φ (A x)) a := by
  obtain ⟨hc, hK, hT⟩ := h
  refine ⟨hc, fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show φ (A (g * RamanujanSelberg.finitePlaceEmbedding w k)) = φ (A g)
    rw [map_mul, hA, hK _ (localGLMap_mem_KO he hk)]
  · let ϖ' : (w'.adicCompletion F)ˣ := Units.map e.toRingHom.toMonoidHom ϖ
    have ed : lT e (RamanujanSelberg.blockScalarDiagonal (n := n) i ϖ) = RamanujanSelberg.blockScalarDiagonal i ϖ' := Units.ext (Matrix.ext fun a b => by
      show e (Matrix.diagonal _ a b) = Matrix.diagonal _ a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.diagonal_apply_eq]
        split_ifs
        · rfl
        · exact map_one _
      · simp [Matrix.diagonal_apply_ne _ hab])
    rw [hecke_mv he A hA hK, ed, hT ϖ' ((he _).trans hϖ) i hi, hq]

theorem map_jFin (e : w.adicCompletion F ≃+* w'.adicCompletion F) (a : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad F)
    (h : ∀ x, a (show RamanujanSelberg.Ad F from (0, RestrictedProduct.single (fun u : RamanujanSelberg.Pl F => u.adicCompletionIntegers F) w x)) =
      (show RamanujanSelberg.Ad F from (0, RestrictedProduct.single (fun u : RamanujanSelberg.Pl F => u.adicCompletionIntegers F) w' (e x))))
    (k : GL (Fin n) (w.adicCompletion F)) :
    GeneralLinearGroup.map a (RamanujanSelberg.finitePlaceEmbedding w k) = RamanujanSelberg.finitePlaceEmbedding w' (lT e k) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show a ((1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad F)) i j +
      (show RamanujanSelberg.Ad F from (0, RestrictedProduct.single (fun u : RamanujanSelberg.Pl F => u.adicCompletionIntegers F) w
        ((k.val - 1 : Matrix (Fin n) (Fin n) _) i j)))) =
    (1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad F)) i j +
      (show RamanujanSelberg.Ad F from (0, RestrictedProduct.single (fun u : RamanujanSelberg.Pl F => u.adicCompletionIntegers F) w'
        ((k.val.map e - 1 : Matrix (Fin n) (Fin n) _) i j)))
  rw [map_add, h]
  congr 1
  · rw [Matrix.one_apply]
    split_ifs <;> simp
  · by_cases hij : i = j <;> simp [hij] <;> rfl

theorem sat_th (A : RamanujanSelberg.G F n →* RamanujanSelberg.G F n)
    (hA : ∀ {φ : RamanujanSelberg.G F n → ℂ} {a : Multiset ℂ}, RamanujanSelberg.Sat w' φ a → RamanujanSelberg.Sat w (fun x => φ (A x)) a)
    {χ : RamanujanSelberg.G F n → ℂ} {b : Multiset ℂ} (hb : RamanujanSelberg.Sat w' χ b) :
    RamanujanSelberg.Sat w (fun x => χ (ArtinGalois.Fam.inverseTransposeHom₄ (A x))) (b.map (·⁻¹)) := by
  by_cases h0 : χ = 0
  · subst h0
    refine ⟨by rw [Multiset.card_map, hb.1], fun k _ g => rfl, fun ϖ _ i _ g => ?_⟩
    simp [RamanujanSelberg.hecke]
  · exact hA (ArtinGaloisProofs.IntegralityThetaTwist.satake_transposeInverse h0 hb)

end ArtinGaloisProofs.SatakeAutomorphismTransport

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem satMv_holds : ArtinGalois.HarmonicFormComparison.SatMv := by
  unfold ArtinGalois.HarmonicFormComparison.SatMv
  intro B D g gK Ah a _ _ w w' hf hq χ b hb
  obtain ⟨e, hv, he⟩ := hf
  have hA : ∀ {φ : RamanujanSelberg.G D.K D.N → ℂ} {c : Multiset ℂ}, RamanujanSelberg.Sat w' φ c →
      RamanujanSelberg.Sat w (fun x => φ (Matrix.GeneralLinearGroup.map
        (a : AdeleRing (𝓞 D.K) D.K →+* AdeleRing (𝓞 D.K) D.K) x)) c :=
    fun h => ArtinGaloisProofs.SatakeAutomorphismTransport.sat_mv hv hq _ (ArtinGaloisProofs.SatakeAutomorphismTransport.map_jFin e _ he) h
  by_cases hg : g ∈ DworkFamily.St.Gal B.E
  · simp only [AhA, if_pos hg]
    exact hA hb
  · simp only [AhA, if_neg hg, MonoidHom.comp_apply]
    exact ArtinGaloisProofs.SatakeAutomorphismTransport.sat_th _ hA hb

end ArtinGalois.HarmonicFormComparison
end
