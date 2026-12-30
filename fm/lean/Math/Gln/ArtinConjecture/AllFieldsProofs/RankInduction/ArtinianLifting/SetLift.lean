import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.ObstructionRepresentation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftOfKilledObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA DiscreteCohomology Filter IsLocalRing TensorProduct ArtinAllFieldsProofs.BasePointObstruction

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem reps (S : D.K.Lev) : ∃ (σ : Type) (_ : Fintype σ) (v : σ → Place p),
    IsReps D.K.K S.set v ∧ ∀ i, (D.K.prime (v i)).place = v i := by
  refine ⟨S.primes, inferInstance, fun i => i.1.place, ⟨fun i => (S.mem_primes).1 i.2, fun w hw => ?_, fun i j g hg e => ?_⟩,
    fun i => by simp⟩
  · obtain ⟨g, hg, e⟩ := (D.K.prime_eq_iff (v := w) (w := (D.K.prime w).place)).1 (Fld.prime_place _ _).symm
    obtain ⟨h, hh, e'⟩ := (D.K.prime_eq_iff (v := (D.K.prime w).place) (w := w)).1 (Fld.prime_place _ _)
    refine ⟨⟨D.K.prime w, (S.mem_primes).2 ?_⟩, g, hg, e⟩
    rw [← e']
    exact S.isLevel.stable h hh w hw
  · have k := (D.K.prime_eq_iff (v := j.1.place) (w := i.1.place)).2 ⟨g, hg, e⟩
    simp only [Fld.prime_place] at k
    exact Subtype.ext k.symm

theorem sol_mod (S : D.K.Lev) (C : Type) [CommRing C] [Algebra O C] [IsCNL C] [IsArtinianRing C] (N : Ideal C)
    (g : 𝒰 O D.K n →ₐ[O] C) [IsLocalHom g] (hN : N ≠ ⊤) (hI : ∀ r ∈ sols O n S, g r ∈ N) :
    IsSol S ((uS O D.K n).map fun r => Ideal.Quotient.mk N (g r)) := by
  have : Nontrivial (C ⧸ N) := Ideal.Quotient.nontrivial_iff.2 hN
  have : IsCNL (C ⧸ N) := CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk N) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mkₐ O N) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑hx.unit⁻¹ : C ⧸ N)
    have h1 : Ideal.Quotient.mk N (x * y) = 1 := by
      rw [map_mul, hy, ← Ideal.Quotient.mkₐ_eq_mk O]
      exact hx.mul_val_inv
    have h2 : x * y - 1 ∈ maximalIdeal C :=
      IsLocalRing.le_maximalIdeal hN (Ideal.Quotient.eq.1 (h1.trans (map_one _).symm))
    have h3 : IsUnit (x * y) := by
      by_contra h
      have h4 : (1 : C) ∈ maximalIdeal C := by
        simpa using (maximalIdeal C).sub_mem ((IsLocalRing.mem_maximalIdeal _).2 h) h2
      exact (maximalIdeal.isMaximal C).ne_top ((Ideal.eq_top_iff_one _).2 h4)
    exact isUnit_of_mul_isUnit_left h3
  have : IsLocalHom ((Ideal.Quotient.mkₐ O N).comp g) := Rep.local_comp _ g
  exact (sols_le_ker (S := S) ((Ideal.Quotient.mkₐ O N).comp g)).1 fun r hr => by
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hI r hr)

theorem set_lift (S : D.K.Lev) (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (N : Ideal C)
    (P : Sol D.K n (C ⧸ N)) (hP : IsSol S P) (t : Fin n → C) (ht : ∀ j, Ideal.Quotient.mk N (t j) = P.t j) :
    ∃ x₀ : D.K.G → El n C, IsLocallyConstant x₀ ∧ x₀ 1 = 1 ∧ (∀ a ∈ inertiaOff D.K.G S.set, x₀ a = 1) ∧
      (∀ a, ∀ j ∈ inertiaOff D.K.G S.set, x₀ (a * j) = x₀ a) ∧
      (∀ a, (x₀ a).map (Ideal.Quotient.mk N) = P.x a) ∧
      ∀ a b, (groupLaw₂ t (x₀ a) (x₀ b)).map (Ideal.Quotient.mk N) = (x₀ (a * b)).map (Ideal.Quotient.mk N) := by
  classical
  have hs : ∀ r : C ⧸ N, ∃ c : C, Ideal.Quotient.mk N c = r ∧ (r = 0 → c = 0) := fun r => by
    by_cases h : r = 0
    · exact ⟨0, by simp [h], fun _ => rfl⟩
    · obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨c, hc, fun e => absurd e h⟩
  choose σ hσ hσ0 using hs
  let L : El n (C ⧸ N) → El n C := fun z => ElementCoordinate.of fun a => σ (a.val z)
  have hL : ∀ z, (L z).map (Ideal.Quotient.mk N) = z := fun z => by
    ext i j <;> simp [L, ElementCoordinate.of, ElementCoordinate.val, El.map, hσ, Matrix.one_apply, apply_ite (Ideal.Quotient.mk N)]
  have hL1 : L 1 = 1 := by
    simp only [L, Rep.val_one, hσ0 _ rfl, Rep.of_zero]
  have hlc : IsLocallyConstant P.x := by
    rcases subsingleton_or_nontrivial (C ⧸ N) with hN | hN
    · have h1 : P.x = fun _ => 1 := funext fun a => Rep.eq_one.2 fun c => Subsingleton.elim _ _
      rw [h1]
      exact IsLocallyConstant.const _
    · have : IsLocalRing (C ⧸ N) := IsLocalRing.of_surjective' (Ideal.Quotient.mk N) Ideal.Quotient.mk_surjective
      obtain ⟨K, hK⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := C ⧸ N)
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hK
      have hc : ∀ a : ElementCoordinate n, IsLocallyConstant fun g => a.val (P.x g) := fun a => Rep.smooth hK (hP.rep.cont a)
      rw [IsLocallyConstant.iff_exists_open]
      intro g
      refine ⟨⋂ a : ElementCoordinate n, {g' | a.val (P.x g') = a.val (P.x g)}, isOpen_iInter_of_finite fun a => (hc a).isOpen_fiber _,
        by simp, fun g' hg' => ?_⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hg'
      rw [← Rep.of_val (P.x g'), ← Rep.of_val (P.x g)]
      simp only [hg']
  have ht' : (fun j => Ideal.Quotient.mk N (t j)) = P.t := funext ht
  refine ⟨fun a => L (P.x a), hlc.comp L, by simp only [hP.rep.one, hL1], fun a ha => by simp only [hP.unr a ha, hL1],
    fun a j hj => ?_, fun a => hL _, fun a b => ?_⟩
  · simp only [hP.rep.mul, hP.unr j hj, groupMul_one]
  · simp only [map_groupMul, hL, hP.rep.mul]
    rw [← ht'] ; rfl

end ArtinAllFieldsProofs.LiftOfKilledObstruction
