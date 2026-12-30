import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnramifiedCharacters.TrivialOnNorms
import Gln.Functoriality.SmallRank.LocalFields.Completions.LocalDegreeAndNorms
import Gln.Functoriality.SmallRank.LocalFields.Completions.Extensions
import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.UnramifiedCharacters
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.xiUnr
open ArtinGalois.Fam.F8B_hk2 ArtinGaloisProofs.F8B_hk2 ArtinGaloisProofs.CharacterNormComposite

section gen
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem under_fin (v : RamanujanSelberg.Pl k) : {P : RamanujanSelberg.Pl K | P.under (𝓞 k) = v}.Finite :=
  (AutomorphicRepresentationsGL.placesOver₃ K v).finite_toSet.subset fun _ hP => AutomorphicRepresentationsGL.mem_placesOver_iff₃.2 (congrArg HeightOneSpectrum.asIdeal hP)

theorem ev_under {p : RamanujanSelberg.Pl k → Prop} (h : ∀ᶠ v in cofinite, p v) :
    ∀ᶠ P : RamanujanSelberg.Pl K in cofinite, p (P.under (𝓞 k)) := by
  rw [Filter.eventually_cofinite] at h ⊢
  exact h.preimage' fun v _ => under_fin v

theorem triv_comp [IsGalois k K] {φ : RamanujanSelberg.G k 1 → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) (hS : ArtinGalois.Aut.Sph φ) {c : (RamanujanSelberg.Ad k)ˣ →* Circle}
    (hk : IsUnitaryHeckeCharacter₆ c) (hc : Cen φ c)
    (hAE : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.res K (fun v m => ArtinGalois.Pair.ps (ArtinGalois.Pair.sat φ v) m)) 1) : c.comp (NN k K) = 1 := by
  refine ArtinGalois.Fam.F8B_hk2.heckeCharTrivialOfAlmostAll_holds K _ (hk_comp_NN hk) ?_
  have hU : ∀ᶠ P : RamanujanSelberg.Pl K in cofinite, P.asIdeal.ramificationIdx (𝓞 k) = 1 := by
    filter_upwards [ev_under (K := K) (SimpleTraceFormula.CompletionExtension₄.unram_cofinite (F := k) (L := K))] with P hP
    exact (SimpleTraceFormula.CompletionExtension₄.unram_iff _).1 hP P rfl
  filter_upwards [hU, ev_under (K := K) hS, hAE] with P he hs hd x
  rw [MonoidHom.comp_apply, norm_localIdele_eq_localIdele_localNorm]
  refine loc_triv c P (fun u => cen_unit hc hφ.ne _ hs.choose_spec.2.1 u)
    (fun ϖ hϖ => pow_of_sat hc hφ.ne hs ?_ ϖ hϖ) he x
  have h1 := hd 1 one_pos
  simpa [ArtinGalois.Pair.res, mul_one] using h1

end gen

theorem scalar_det_gl_one {A : Type} [CommRing A] (g : GL (Fin 1) A) : RamanujanSelberg.blockScalarDiagonal 1 (Matrix.GeneralLinearGroup.det g) = g := by
  ext i j; fin_cases i; fin_cases j; simp [RamanujanSelberg.blockScalarDiagonal]

theorem cen_right {k : Type} [Field k] [NumberField k] {φ : RamanujanSelberg.G k 1 → ℂ} {c : (RamanujanSelberg.Ad k)ˣ →* Circle} (hc : Cen φ c)
    (w : RamanujanSelberg.Pl k) (t : (w.adicCompletion k)ˣ) (g : RamanujanSelberg.G k 1) :
    φ (g * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal 1 t)) = (c (uF w t) : ℂ) * φ g := by
  rw [gl_one_mul_comm₄, ← hc]
  congr 2
  unfold uF
  rw [scalar_det_gl_one]

theorem mat_one {n : ℕ} (h : n = 1) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.det = 1) : A = 1 := by
  subst h; ext i j; fin_cases i; fin_cases j; simpa [Matrix.det_fin_one] using hA

theorem unr_norm {M L : DworkFamily.St.Fld} [NumberField M] [NumberField L] (hL : M ≤ L) (hG : letI := ArtinGalois.alg hL; IsGalois M L)
    {w : RamanujanSelberg.Pl M}
    (hw : letI := ArtinGalois.alg hL; ∀ P : RamanujanSelberg.Pl L, P.asIdeal.under (𝓞 M) = w.asIdeal → P.asIdeal.ramificationIdx (𝓞 M) = 1)
    {t : (w.adicCompletion M)ˣ} (ht : ‖(t : w.adicCompletion M)‖ = 1) :
    letI := ArtinGalois.alg hL; ∃ (P : RamanujanSelberg.Pl L) (b : (P.adicCompletion L)ˣ),
      uF w t = uF (P.under (𝓞 M)) (Units.map (AutomorphicRepresentationsGL.nmL (P.under (𝓞 M)) P) b) := by
  letI := ArtinGalois.alg hL
  haveI := hG
  have hU : SimpleTraceFormula.Unram L w := (SimpleTraceFormula.CompletionExtension₄.unram_iff w).2 fun x hx => hw x (congrArg HeightOneSpectrum.asIdeal hx)
  obtain ⟨P, b, hP, hb⟩ := SimpleTraceFormula.LocalDegreesAndTwists.exists_localNorm_eq_unit_of_unramified hL rfl hU ht
  have hP' : P.under (𝓞 M) = w := (SimpleTraceFormula.LocalDegreesAndTwists.dn_eq_und hL rfl P).trans hP
  refine ⟨P, b, ?_⟩
  subst hP'
  rw [← hb]

theorem ram_tower {F M L : DworkFamily.St.Fld} [NumberField F] [NumberField M] [NumberField L] (hM : F ≤ M) (hL : M ≤ L)
    (u : RamanujanSelberg.Pl F) (hu : ArtinGalois.BrauerParameterFamilies.UnrIn F L (hM.trans hL) u) (w : RamanujanSelberg.Pl M)
    (hwu : letI := ArtinGalois.alg hM; w.asIdeal.under (𝓞 F) = u.asIdeal) :
    letI := ArtinGalois.alg hL; ∀ P : RamanujanSelberg.Pl L, P.asIdeal.under (𝓞 M) = w.asIdeal → P.asIdeal.ramificationIdx (𝓞 M) = 1 := by
  letI iFM := ArtinGalois.alg hM
  letI iML := ArtinGalois.alg hL
  letI iFL := ArtinGalois.alg (hM.trans hL)
  haveI : IsScalarTower F M L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro P hP
  have h1 := hu P (by rw [← hwu, ← hP, Ideal.under_under])
  haveI : P.asIdeal.LiesOver w.asIdeal := ⟨hP.symm⟩
  have h2 := Ideal.ramificationIdx_tower (R := 𝓞 F) (q := w.asIdeal) (r := P.asIdeal)
  rw [h1] at h2
  exact (mul_eq_one.1 h2.symm).2

end ArtinGaloisProofs.xiUnr
