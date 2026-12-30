import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.TorsionLimits
import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks
noncomputable section
namespace ArtinAllFieldsProofs.FramedLiftingRing
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal AutomorphyLiftingStatement IsLocalRing
open scoped Topology
variable {p : ℕ} [Fact p.Prime] {E : PField p}

theorem jac (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (n : ℕ) {a : A.R} :
    a ∈ Ring.jacobson A.R ^ n • (⊤ : Submodule A.R A.R) ↔ a ∈ maximalIdeal A.R ^ n := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, smul_eq_mul, Ideal.mul_top]

theorem res_one {m : ℕ} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) {y : Mat m A.R} (h : IsResiduallyTrivial y) : IsUnit y := by
  rw [Matrix.isUnit_iff_isUnit_det]
  refine (isUnit_map_iff (residue A.R) _).1 ?_
  rw [RingHom.map_det]
  have : (residue A.R).mapMatrix y = 1 := by
    ext i k
    have h1 := (residue_eq_zero_iff ((y - 1) i k)).2 ((mem_maximalIdeal _).2 (h i k))
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h1
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, h1, Matrix.one_apply, Matrix.one_apply, apply_ite (residue A.R), map_one, map_zero]
  rw [this, Matrix.det_one]
  exact isUnit_one

theorem one_of {G : Type} [Group G] [TopologicalSpace G] {m : ℕ} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) {x : G → Mat m A.R} (h : IsLift x) :
    x 1 = 1 := by
  have h1 := h.mul 1 1
  rw [one_mul] at h1
  exact (res_one A (h.res 1)).mul_left_cancel (h1.symm.trans (mul_one _).symm)

theorem isLift_map {G : Type} [Group G] [TopologicalSpace G] {m : ℕ} {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {x : G → Mat m A.R}
    [ContinuousMul G] (h : IsLift x) (v : A.R →ₐ[LocalLiftingRing.OE E] B.R) : IsLift fun s => (x s).map v := by
  refine ⟨fun g g' => ?_, IsCont.pi fun i => IsCont.pi fun k => ?_, fun g i k => ?_⟩
  · rw [h.mul, Matrix.map_mul]
  · have a : IsCont A.R fun t => x t i k := (h.cont.apply i).apply k
    refine ⟨⊤, ⟨{1}, by simp⟩, fun _ => trivial, fun n t => ?_⟩
    filter_upwards [a.eventually_mem_top n t] with t' e
    rw [jac] at e ⊢
    rw [Matrix.map_apply, Matrix.map_apply, ← map_sub]
    have le : maximalIdeal A.R ≤ (maximalIdeal B.R).comap v := fun r hr => Ideal.mem_comap.2 (LocalLiftingRing.A.map_max v hr)
    exact Ideal.le_comap_pow v n (Ideal.pow_right_mono le n e)
  · have e : ((x g).map v - 1) i k = v ((x g - 1) i k) := by
      by_cases hik : i = k <;> simp [hik]
    rw [e]
    exact (mem_maximalIdeal _).1 (LocalLiftingRing.A.map_max v ((mem_maximalIdeal _).2 (h.res g i k)))

theorem exists_univ (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (m : ℕ) (E : PField p) [FiniteDimensional ℚ_[p] E] :
    ∃ (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ₁ : 𝒦.fixingSubgroup → Mat m R.R), IsLift ρ₁ ∧
      ∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : 𝒦.fixingSubgroup → Mat m B.R), IsLift ρ →
        ∃! v : R.R →ₐ[LocalLiftingRing.OE E] B.R, ∀ s, (ρ₁ s).map v = ρ s := by
  obtain ⟨j, P, hP, -, hI⟩ := PadicHodge.exists_place (p := p)
  obtain ⟨k, fk, hl⟩ := PadicHodge.every_local_field hI 𝒦 inferInstance
  let ρb : Rep (m + 1) (kl p) := fun _ => 1
  have ho : LocalLiftingRing.Over E (loc k P) ρb := ⟨fun _ _ _ _ => (mul_one _).symm, ⟨⊥, inferInstance, fun _ _ _ => rfl⟩,
    fun g _ a b => ⟨if a = b then 1 else 0, by simp [ρb, Matrix.one_apply, apply_ite (LocalLiftingRing.rs E)]⟩⟩
  obtain ⟨R, r, hr, hu⟩ := LocalLiftingRing.univ_exists p (m + 1) E k P ρb inferInstance fk hP ho
  have hf := (PadicHodge.res_homeo hI).1
  let f : 𝒦.fixingSubgroup → CharactersWithLocalConditions.G := fun s => PadicHodge.res j s.1
  have fmul : ∀ s t, f (s * t) = f s * f t := fun s t => map_mul (PadicHodge.res j) s.1 t.1
  have fin : ∀ s, f s ∈ loc k P := fun s => hl.ge s.2
  have fsurj : ∀ g ∈ loc k P, ∃ s, f s = g := fun g hg => by
    obtain ⟨γ, rfl⟩ := ((PadicHodge.res_homeo hI).2.ge hg.1 : g ∈ (PadicHodge.res j).range)
    exact ⟨⟨γ, hl.le hg⟩, rfl⟩
  have find : Topology.IsInducing f := hf.isInducing.comp .subtypeVal
  have finj : Function.Injective f := fun s t e => Subtype.ext (hf.injective e)
  have f1 : f 1 = 1 := map_one (PadicHodge.res j)
  refine ⟨R, fun s => (r (f s)).1, ⟨fun s t => ?_, IsCont.pi fun a => IsCont.pi fun b => ?_, fun s a b => ?_⟩,
    fun B ρ hρ => ?_⟩
  · rw [fmul, hr.hom _ (fin s) _ (fin t), Units.val_mul]
  · refine ⟨⊤, ⟨{1}, by simp⟩, fun _ => trivial, fun n t => ?_⟩
    obtain ⟨U, hU, h⟩ := hr.cont n
    have hc : Continuous fun t' => f (t⁻¹ * t') := find.continuous.comp (continuous_const_mul _)
    have hU' : U ∈ 𝓝 (f (t⁻¹ * t)) := by rwa [inv_mul_cancel, f1]
    filter_upwards [hc.continuousAt.preimage_mem_nhds hU'] with t' ht'
    rw [jac]
    have e : (r (f t')).1 a b - (r (f t)).1 a b = ((r (f t)).1 * ((r (f (t⁻¹ * t'))).1 - 1)) a b := by
      rw [mul_sub, mul_one, ← Units.val_mul, ← hr.hom _ (fin _) _ (fin _), ← fmul, mul_inv_cancel_left]
      rfl
    rw [e, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_left _ _ (h _ ht' (fin _) c b)
  · obtain ⟨o, h1, h2⟩ := hr.red _ (fin s) a b
    have h3 : LocalLiftingRing.A.rr R ((r (f s)).1 a b) = LocalLiftingRing.rs E o := by
      rw [← LocalLiftingRing.A.residueMap_algebraMap₃ R o, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, LocalLiftingRing.A.ker_residueMap]
      exact h1
    refine (mem_maximalIdeal _).1 ?_
    rw [← LocalLiftingRing.A.ker_residueMap, RingHom.mem_ker, Matrix.sub_apply, map_sub, h3, h2]
    by_cases hab : a = b <;> simp [ρb, Matrix.one_apply, hab]
  · classical
    let σ : Rep (m + 1) B.R := fun g => if h : ∃ s, f s = g then (res_one B (hρ.res h.choose)).unit else 1
    have hσ : ∀ s, (σ (f s)).1 = ρ s := fun s => by
      have h : ∃ t, f t = f s := ⟨s, rfl⟩
      simp only [σ, dif_pos h, IsUnit.unit_spec]
      rw [finj h.choose_spec]
    have hs : LocalLiftingRing.IsLift E (loc k P) ρb (maximalIdeal B.R) σ := by
      refine ⟨fun a ha b hb => ?_, fun N => ?_, fun g hg a b => ?_⟩
      · obtain ⟨s, rfl⟩ := fsurj a ha
        obtain ⟨t, rfl⟩ := fsurj b hb
        refine Units.ext ?_
        rw [← fmul, Units.val_mul, hσ, hσ, hσ, hρ.mul]
      · have hev : ∀ᶠ s in 𝓝 (1 : 𝒦.fixingSubgroup), ∀ a b, (ρ s - 1) a b ∈ maximalIdeal B.R ^ N := by
          refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
          filter_upwards [((hρ.cont.apply a).apply b).eventually_mem_top N 1] with s e
          rw [jac, one_of B hρ] at e
          exact e
        rw [find.nhds_eq_comap, f1] at hev
        obtain ⟨U, hU, hUs⟩ := Filter.mem_comap.1 hev
        refine ⟨U, hU, fun g hgU hg a b => ?_⟩
        obtain ⟨s, rfl⟩ := fsurj g hg
        rw [hσ]
        exact hUs hgU a b
      · obtain ⟨s, rfl⟩ := fsurj g hg
        refine ⟨if a = b then 1 else 0, ?_, by simp [ρb, Matrix.one_apply, apply_ite (LocalLiftingRing.rs E)]⟩
        rw [hσ]
        have e := (mem_maximalIdeal _).2 (hρ.res s a b)
        rw [Matrix.sub_apply, Matrix.one_apply] at e
        simpa [apply_ite] using e
    obtain ⟨v, hv, hv'⟩ := hu B σ hs
    refine ⟨v, fun s => ?_, fun w hw => hv' w fun g hg => ?_⟩
    · rw [← hσ s, ← hv _ (fin s)]
      rfl
    · obtain ⟨s, rfl⟩ := fsurj g hg
      exact Units.ext ((hw s).trans (hσ s).symm)

theorem exists_family (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (m N : ℕ) (I : Type) [Finite I] (E : PField p)
    [FiniteDimensional ℚ_[p] E] :
    ∃ (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (wA : A.R) (ρA : I → 𝒦.fixingSubgroup → Mat m A.R) (zA : I → Fin N → A.R),
      (∀ u, IsLift (ρA u)) ∧ wA ∈ maximalIdeal A.R ∧ (∀ u i, zA u i - 1 ∈ maximalIdeal A.R) ∧
      ∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (w : B.R) (ρ : I → 𝒦.fixingSubgroup → Mat m B.R) (z : I → Fin N → B.R),
        (∀ u, IsLift (ρ u)) → w ∈ maximalIdeal B.R → (∀ u i, z u i - 1 ∈ maximalIdeal B.R) →
        ∃! v : A.R →ₐ[LocalLiftingRing.OE E] B.R, v wA = w ∧ (∀ u s, (ρA u s).map v = ρ u s) ∧ ∀ u i, v (zA u i) = z u i := by
  obtain ⟨R, ρ₁, h₁, hu⟩ := exists_univ 𝒦 m E
  have := Fintype.ofFinite I
  let X := Option (I × Fin N)
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  obtain ⟨⟨A, f, x, hA⟩, -⟩ := PolarisedDeformation.C.cop p E I (fun _ => R) (Fintype.card X) inferInstance
  refine ⟨A, x (e none), fun u s => (ρ₁ s).map (f u), fun u i => x (e (some (u, i))) + 1,
    fun u => isLift_map h₁ (f u), hA.mem _, fun u i => by simpa using hA.mem _, fun B w ρ z hρ hw hz => ?_⟩
  choose g hg hg' using fun u => hu B (ρ u) (hρ u)
  let a : Fin (Fintype.card X) → B.R := fun t => (e.symm t).elim w fun q => z q.1 q.2 - 1
  obtain ⟨v, ⟨v1, v2⟩, vu⟩ := hA.up B g a fun t => by
    simp only [a]
    cases e.symm t with
    | none => exact hw
    | some q => exact hz _ _
  refine ⟨v, ⟨by simp [v2, a], fun u s => ?_, fun u i => by simp [v2, a]⟩, fun v' ⟨w1, w2, w3⟩ => vu v' ⟨fun u => ?_, fun t => ?_⟩⟩
  · rw [← hg u s, ← v1 u, Matrix.map_map]
    rfl
  · exact hg' u _ fun s => by rw [← w2 u s, Matrix.map_map]; rfl
  · obtain ⟨q, rfl⟩ := e.surjective t
    rcases q with - | q
    · simpa [a] using w1
    · have := w3 q.1 q.2
      rw [map_add, map_one] at this
      simpa [a] using eq_sub_of_add_eq this

end ArtinAllFieldsProofs.FramedLiftingRing
