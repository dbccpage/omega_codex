import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompletedLocalRing
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.FrameExistenceUniqueness
open ArtinGalois.ReciprocityTheoremAssembly

theorem mem_span_X {O : Type} [CommRing O] {m : ℕ} (f : MvPowerSeries (Fin m) O)
    (hf : MvPowerSeries.constantCoeff f = 0) :
    f ∈ Ideal.span (Set.range (MvPowerSeries.X : Fin m → MvPowerSeries (Fin m) O)) := by
  classical
  have key : ∀ s : Finset (Fin m), ∀ f : MvPowerSeries (Fin m) O,
      (∀ n : Fin m →₀ ℕ, (∀ j ∈ s, n j = 0) → MvPowerSeries.coeff n f = 0) →
      f ∈ Ideal.span (Set.range (MvPowerSeries.X : Fin m → MvPowerSeries (Fin m) O)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro f hf
      have : f = 0 := by ext n; simpa using hf n (by simp)
      simp [this]
    | insert i s hi ih =>
      intro f hf
      let f₀ : MvPowerSeries (Fin m) O := fun n => if n i = 0 then MvPowerSeries.coeff n f else 0
      have h0 : ∀ n, MvPowerSeries.coeff n f₀ = if n i = 0 then MvPowerSeries.coeff n f else 0 :=
        fun n => rfl
      have hd : (MvPowerSeries.X i : MvPowerSeries (Fin m) O) ∣ f - f₀ := by
        rw [MvPowerSeries.X_dvd_iff]
        intro n hn
        simp [h0, hn]
      obtain ⟨g, hg⟩ := hd
      have h1 : f₀ ∈ Ideal.span (Set.range (MvPowerSeries.X : Fin m → MvPowerSeries (Fin m) O)) := by
        refine ih f₀ fun n hn => ?_
        rw [h0]
        split_ifs with h
        · refine hf n fun j hj => ?_
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact h
          · exact hn j hj
        · rfl
      have : f = f₀ + MvPowerSeries.X i * g := by rw [← hg]; ring
      rw [this]
      exact Ideal.add_mem _ h1 (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩))
  refine key Finset.univ f fun n hn => ?_
  have : n = 0 := by ext j; simpa using hn j (Finset.mem_univ j)
  subst this
  simpa using hf

theorem residue_approx (hB : HatBasic) {A : Type} [CommRing A] [IsNoetherianRing A] (𝔭 : Ideal A)
    [h𝔭 : 𝔭.IsMaximal] (x : Hat 𝔭) : ∃ b : A, ¬ IsUnit (x - toHat 𝔭 b) := by
  obtain ⟨⟨-, hl, -⟩, -, hu, happ, -, -⟩ := hB A 𝔭
  obtain ⟨a, s, hs, hn⟩ := happ x
  obtain ⟨y, i, hi, hyi⟩ := Ideal.IsMaximal.exists_inv h𝔭 hs
  refine ⟨y * a, ?_⟩
  have h1 : toHat 𝔭 y * toHat 𝔭 s + toHat 𝔭 i = 1 := by rw [← map_mul, ← map_add, hyi, map_one]
  have e : x - toHat 𝔭 (y * a) = toHat 𝔭 y * (x * toHat 𝔭 s - toHat 𝔭 a) + x * toHat 𝔭 i := by
    rw [map_mul]; linear_combination (-x) * h1
  rw [e, ← mem_nonunits_iff, ← mem_maximalIdeal]
  refine add_mem (Ideal.mul_mem_left _ _ ((mem_maximalIdeal _).2 hn))
    (Ideal.mul_mem_left _ _ ((mem_maximalIdeal _).2 fun h => (hu i).1 h hi))

theorem toHat_surj (hB : HatBasic) {A : Type} [CommRing A] [IsNoetherianRing A] (𝔭 : Ideal A)
    [𝔭.IsMaximal] [IsPrecomplete 𝔭 A] : Function.Surjective (toHat 𝔭) := by
  obtain ⟨⟨hnoeth, hl, -⟩, -, hu, -, -, -⟩ := hB A 𝔭
  have hmax : maximalIdeal (Hat 𝔭) = 𝔭.map (toHat 𝔭) := ArtinSoluble.CompletedLocal.maximalIdeal_eq 𝔭
  have hle : 𝔭.map (toHat 𝔭) ≤ maximalIdeal (Hat 𝔭) := hmax.ge
  have : IsHausdorff (𝔭.map (toHat 𝔭)) (Hat 𝔭) :=
    IsHausdorff.of_isLocalRing _ _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hle)
  apply surjective_of_mk_map_comp_surjective (I := 𝔭) (toHat 𝔭)
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨b, hb⟩ := residue_approx hB 𝔭 x
  refine ⟨b, ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq, ← hmax, ← neg_sub]
  exact neg_mem ((mem_maximalIdeal _).2 hb)

theorem complete_of_surj {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (h : Function.Surjective (toHat (maximalIdeal A))) : IsAdicComplete (maximalIdeal A) A := by
  have : IsNoetherianRing (Localization.AtPrime (maximalIdeal A)) :=
    IsLocalization.isNoetherianRing (maximalIdeal A).primeCompl _ inferInstance
  have hinj : Function.Injective (toHat (maximalIdeal A)) := by
    have e : (toHat (maximalIdeal A) : A → Hat (maximalIdeal A)) =
        AdicCompletion.of _ _ ∘ algebraMap A (Localization.AtPrime (maximalIdeal A)) := by
      funext a; rfl
    rw [e]
    refine (AdicCompletion.of_injective _ _).comp (IsLocalization.injective (M := (maximalIdeal A).primeCompl) _ ?_)
    intro s hs
    exact (IsLocalRing.notMem_maximalIdeal.1 hs).mem_nonZeroDivisors
  let e := RingEquiv.ofBijective (toHat (maximalIdeal A)) ⟨hinj, h⟩
  have hm : maximalIdeal (Hat (maximalIdeal A)) = (maximalIdeal A).map e :=
    ArtinSoluble.CompletedLocal.maximalIdeal_eq _
  have : IsAdicComplete (maximalIdeal (Hat (maximalIdeal A))) (Hat (maximalIdeal A)) := inferInstance
  rw [hm] at this
  exact (IsAdicComplete.congr_ringEquiv _ e).1 this

theorem surj_finite (hB : HatBasic) (hF : HatFinite) {S T : Type} [CommRing S] [CommRing T]
    [IsNoetherianRing S] [IsNoetherianRing T] [Algebra S T] [Module.Finite S T] (𝔭 : Ideal T) [𝔭.IsPrime]
    (h : Function.Surjective (toHat (𝔭.comap (algebraMap S T)))) : Function.Surjective (toHat 𝔭) := by
  obtain ⟨F, hF1, -⟩ := (hB T 𝔭).2.2.2.2.2 S (algebraMap S T)
  have hcl := ((hF S T (𝔭.comap (algebraMap S T))).1 𝔭 F hF1).2.1
  have hle : Subring.closure (Set.range F ∪ Set.range (toHat 𝔭)) ≤ (toHat 𝔭).range := by
    rw [Subring.closure_le]
    rintro _ (⟨z, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, rfl⟩ := h z
      exact ⟨algebraMap S T a, (hF1.2 a).symm⟩
    · exact ⟨a, rfl⟩
  intro y
  exact hle (hcl ▸ Subring.mem_top y)

theorem comap_max {S T : Type} [CommRing S] [CommRing T] [IsLocalRing S] [IsLocalRing T] [Algebra S T]
    [Algebra.IsIntegral S T] : (maximalIdeal T).comap (algebraMap S T) = maximalIdeal S :=
  IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)

theorem complete_of_finite (hB : HatBasic) (hF : HatFinite) {S T : Type} [CommRing S] [CommRing T]
    [IsNoetherianRing S] [IsLocalRing S] [IsLocalRing T] [Algebra S T] [Module.Finite S T]
    [IsNoetherianRing T] [IsPrecomplete (maximalIdeal S) S] : IsAdicComplete (maximalIdeal T) T := by
  apply complete_of_surj
  apply surj_finite (S := S) hB hF
  have e := comap_max (S := S) (T := T)
  have : ((maximalIdeal T).comap (algebraMap S T)).IsMaximal := e ▸ maximalIdeal.isMaximal S
  have : IsPrecomplete ((maximalIdeal T).comap (algebraMap S T)) S := e ▸ inferInstance
  exact toHat_surj hB _

end ArtinGaloisProofs.FrameExistenceUniqueness
