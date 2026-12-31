import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.IntermediateTower
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.DegreeOneTowers
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.locBdJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.BoundedStepLemmas
open DworkFamily.St (Fld Qb)

theorem bounded_of_iso {x : LocalCorrespondence.LF} {n : ℕ} {V U : LocalCorrespondence.WD x n} (h : V.Iso U) (hV : HasBoundedWeilImage V) : HasBoundedWeilImage U := by
  obtain ⟨X, -, hX⟩ := h
  obtain ⟨C, hC⟩ := hV
  set Y : LocalCorrespondence.Mat n := ((X⁻¹ : (LocalCorrespondence.Mat n)ˣ) : LocalCorrespondence.Mat n)
  have e : ∀ w, U.ρ w = (X : LocalCorrespondence.Mat n) * V.ρ w * Y := by
    intro w; rw [← hX w, mul_assoc, Units.mul_inv, mul_one]
  set t : Fin n → Fin n → ℝ := fun i j => ∑ l, ∑ k, ‖(X : LocalCorrespondence.Mat n) i k‖ * max C 0 * ‖Y l j‖
  have ht : ∀ i j, 0 ≤ t i j := fun i j =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)
  refine ⟨∑ i, ∑ j, t i j, fun w i j => ?_⟩
  rw [e w]
  calc ‖((X : LocalCorrespondence.Mat n) * V.ρ w * Y) i j‖ ≤ t i j := by
        rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [norm_mul, Matrix.mul_apply, ← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)) (norm_nonneg _)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hC w k l).trans (le_max_left _ _)) (norm_nonneg _)
    _ ≤ ∑ j, t i j := Finset.single_le_sum (fun j _ => ht i j) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, t i j :=
        Finset.single_le_sum (f := fun i => ∑ j, t i j) (fun i _ => Finset.sum_nonneg fun j _ => ht i j)
          (Finset.mem_univ i)

theorem ae_tr {F : Type} [Field F] [NumberField F] {a b c : Dat F} (h1 : EqAtAlmostAllPlaces a b) (h2 : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c := by
  filter_upwards [h1, h2] with v e1 e2 m hm
  rw [e1 m hm, e2 m hm]

theorem res_res' {k K M : Fld} [NumberField k] [NumberField K] [NumberField M] (h : k ≤ K) (hKM : K ≤ M)
    (a : Dat k) :
    (letI := ArtinGalois.alg hKM; res M (letI := ArtinGalois.alg h; res K a)) = (letI := ArtinGalois.alg (h.trans hKM); res M a) := by
  let _ := ArtinGalois.alg h
  let _ := ArtinGalois.alg hKM
  let _ := ArtinGalois.alg (h.trans hKM)
  have hT : IsScalarTower (𝓞 k) (𝓞 K) (𝓞 M) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  funext w m
  show a ((w.under (𝓞 K)).under (𝓞 k)) ((w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 k) * (w.asIdeal.inertiaDeg (𝓞 K) * m)) =
    a (w.under (𝓞 k)) (w.asIdeal.inertiaDeg (𝓞 k) * m)
  have hu : (w.under (𝓞 K)).under (𝓞 k) = w.under (𝓞 k) := by
    ext x; rfl
  have hL : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have hf := Ideal.inertiaDeg_tower (R := 𝓞 k) (S := 𝓞 K) (T := 𝓞 M) (w.under (𝓞 K)).asIdeal w.asIdeal
  rw [hu, hf, mul_assoc]

theorem res_self {K : Fld} [NumberField K] (a : Dat K) : (letI := ArtinGalois.alg (le_refl K); res K a) = a := by
  let _ := ArtinGalois.alg (le_refl K)
  have hT : IsScalarTower (𝓞 K) (𝓞 K) (𝓞 K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  funext w m
  show a (w.under (𝓞 K)) (w.asIdeal.inertiaDeg (𝓞 K) * m) = a w m
  have hu : w.under (𝓞 K) = w := by
    ext x; rfl
  have hL : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have hf := Ideal.inertiaDeg_tower (R := 𝓞 K) (S := 𝓞 K) (T := 𝓞 K) (w.under (𝓞 K)).asIdeal w.asIdeal
  rw [hu] at hf
  have hpos : 0 < w.asIdeal.inertiaDeg (𝓞 K) := ArtinGaloisProofs.WeakTransferDataEquality.deg_pos (F := K) (K := K) w
  have h1 : w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    have := hf
    nlinarith
  rw [hu, h1, one_mul]

theorem under_under {k F F' : Fld} [NumberField k] [NumberField F] [NumberField F'] (h1 : k ≤ F) (h2 : F ≤ F')
    (w : RamanujanSelberg.Pl F') :
    (letI := ArtinGalois.alg h2; letI := ArtinGalois.alg h1; (w.under (𝓞 F)).under (𝓞 k)) = (letI := ArtinGalois.alg (h1.trans h2); w.under (𝓞 k)) := by
  let _ := ArtinGalois.alg h1
  let _ := ArtinGalois.alg h2
  let _ := ArtinGalois.alg (h1.trans h2)
  ext x; rfl

theorem over_ex {F F' : Fld} [NumberField F] [NumberField F'] (h : F ≤ F') (v : RamanujanSelberg.Pl F) :
    letI := ArtinGalois.alg h; ∃ w : RamanujanSelberg.Pl F', w.under (𝓞 F) = v := by
  letI := ArtinGalois.alg h
  have hinj : Function.Injective (algebraMap (𝓞 F) (𝓞 F')) := fun x y hxy => by
    have := congrArg (fun z : 𝓞 F' => ((z : F') : Qb)) hxy
    exact Subtype.ext (Subtype.ext this)
  have hker : RingHom.ker (algebraMap (𝓞 F) (𝓞 F')) ≤ v.asIdeal := by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q, hQ, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral _ hker
  have hQb : Q ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [← hc, Ideal.comap_bot_of_injective _ hinj]
  exact ⟨⟨Q, hQ.isPrime, hQb⟩, HeightOneSpectrum.ext hc⟩

end ArtinGaloisProofs.locBdJ
