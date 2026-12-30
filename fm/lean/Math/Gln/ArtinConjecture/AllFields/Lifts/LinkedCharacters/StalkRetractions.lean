import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Stalk
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Fibre
noncomputable section
namespace ArtinAllFields.GaloisLifts.LinkedCharacters
open ArtinSoluble ArtinSoluble.CA IsLocalRing CyclicPatchedModules
variable {p : ℕ} [Fact p.Prime] {A R K G U : Type} [CommRing A] [CommRing R] [IsCNL R] [Field K] [CommGroup G] [CommGroup U] {I J : Ideal R}

theorem regular_retract (s : R →+* R) (a : I ≤ J.comap s) (b : ∀ r, r - s r ∈ I) (ne : I ≠ ⊤) (le : J ≤ I) (h : IsRegularLocalRing (R ⧸ J)) :
    IsRegularLocalRing (R ⧸ I) := by
  have m := le_maximalIdeal ne
  induction J using WellFoundedGT.induction with | _ J ih
  by_cases k : I ≤ J ⊔ maximalIdeal R ^ 2; swap
  · obtain ⟨x, i, n⟩ := SetLike.not_le_iff_exists.1 k
    exact ih _ (left_lt_sup.2 fun l => n (Ideal.mem_sup_left (l (Ideal.mem_span_singleton_self x)))) (a.trans (Ideal.comap_mono le_sup_left))
      (sup_le le ((Ideal.span_singleton_le_iff_mem _).2 i)) (Common.regular_cut h (m i) n)
  refine le.antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) fun x i => ?_) ▸ h
  obtain ⟨x, j, z, l, rfl⟩ := Submodule.mem_sup.1 (k i)
  refine Submodule.mem_sup.2 ⟨x + s z, J.add_mem j (a ((I.add_mem_iff_right (le j)).1 i)), z - s z, ?_, by ring⟩
  rw [sq] at l
  refine Submodule.mul_induction_on l (fun u i v j => ?_) fun u v i j => OneModule₂.mem_eq (Ideal.add_mem _ i j) (by rw [map_add]; ring)
  exact OneModule₂.mem_eq (Ideal.add_mem _ (Ideal.mul_mem_mul i (b v)) (Ideal.mul_mem_mul (Ideal.sub_mem _ j (m (b v))) (b u))) (by rw [map_mul]; ring)

theorem regular_down [IsLocalRing A] {ι : A →+* R} {r : R →+* A} (e : ∀ a, r (ι a) = a) {I : Ideal A} (up : I ≤ J.comap ι) (down : J ≤ I.comap r)
    (h : IsRegularLocalRing (R ⧸ J)) : IsRegularLocalRing (A ⧸ I) :=
  have := regular_retract (I := I.comap r) (ι.comp r) (fun _ m => up m) (by simp [e])
    (Ideal.comap_ne_top _ (ne_top_of_le_ne_top ((Common.isPrime_of_regular h).comap ι).ne_top up)) down h
  .of_ringEquiv (.ofBijective (Ideal.quotientMap I r le_rfl) ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective fun a => ⟨_, e a⟩⟩)

theorem regular_etale {C : Type} [CommRing C] [IsRegularLocalRing A] [FFinite p A] [IsLocalRing C] [IsNoetherianRing C] [FFinite p C] {f : A →+* C} (h : PEtale p f)
    (m : (p : C) ∈ maximalIdeal C) : IsRegularLocalRing C := by
  have : IsRegularRing A := by apply ArtinAllFields.RegularLocalRings.isRegularRing
  have := ((ArtinAllFields.Stalk.etale_local h _ (maximalIdeal C) rfl).regular_iff (by
    simpa only [map_natCast] using (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (maximalIdeal C)) (maximalIdeal C) _).2 m)).2 inferInstance
  exact .of_ringEquiv (IsLocalization.atUnits C (maximalIdeal C).primeCompl (S := Localization.AtPrime (maximalIdeal C)) fun _ => not_not.1).symm.toRingEquiv

theorem regular_map [FFinite p A] [FFinite p R] [PComplete p R] {f : A →+* R} (et : PEtale p f) {I : Ideal A} (h : IsRegularLocalRing (A ⧸ I)) (ne : I.map f ≠ ⊤) :
    IsRegularLocalRing (R ⧸ I.map f) := by
  have := LocalRingTheory.loc_quot ne
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I.map f))
  exact regular_etale (et.quotient I) (map_nonunit (Ideal.Quotient.mk _) _ (PComplete.mem_maximalIdeal p R))

theorem exists_twist [CharP K p] [PerfectField K] {r : R →+* K} (su : Function.Surjective r) {χ : G →* A} (h : IsPatch p χ) (ψ : G →* R) (b : A →+* K) :
    ∃ s : A →+* R, r.comp s = b ∧ ∀ g, b (χ g) = r (ψ g) → s (χ g) = ψ g := by
  obtain ⟨w, ⟨-, e⟩, -⟩ := MovedPoints.lift' (p := p) (f := Int.castRingHom (WittVector p K)) su (by apply PEtale.wittVector) (Int.castRingHom R) WittVector.constantCoeff (RingHom.ext_int _ _)
  have e (x) : r (w x) = _ := RingHom.congr_fun e x
  have inv (g) : r (ψ g) * r (ψ g⁻¹) = 1 := by simp [← map_mul]
  obtain ⟨s, ⟨a, c⟩, -⟩ := MovedPoints.patch_lift su h (ψ * (w.toMonoidHom.comp (WittVector.teichmuller p)).comp (b.toMonoidHom.comp χ * r.toMonoidHom.comp (ψ.comp invMonoidHom))) b
    fun g => by simp [e]; rw [mul_left_comm, inv, mul_one]
  exact ⟨s, c, fun g k => (a g).trans (show ψ g * w (WittVector.teichmuller p (b (χ g) * r (ψ g⁻¹))) = _ by rw [k, inv]; simp)⟩

theorem exists_kill {χ : G →* R} (h : IsPatch p χ) (π : G →* G) (hp : (p : R) ∈ I) (ne : I ≠ ⊤) (m : ∀ g, χ (π g) - 1 ∈ I) :
    ∃ s : R →+* R, (∀ g, s (χ g) = χ (g / π g)) ∧ ∀ r, r - s r ∈ I := by
  have le := le_maximalIdeal ne
  have := MovedPoints.charP (le hp)
  have k (g) : χ g - χ (g / π g) ∈ I := by simpa [mul_sub, ← map_mul] using I.mul_mem_left (χ (g / π g)) (m g)
  obtain ⟨s, ⟨a, c⟩, -⟩ := MovedPoints.patch_lift residue_surjective h (χ.comp (.id G / π)) (residue R) fun g => Ideal.Quotient.eq.2 (le (k g))
  have := LocalRingTheory.loc_quot ne
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
  exact ⟨s, a, fun r => Ideal.Quotient.eq.1 (RingHom.congr_fun (h.ext (maximalIdeal (R ⧸ I)) (Ideal.le_radical (map_nonunit (Ideal.Quotient.mk I) _ (le hp)))
    (x := Ideal.Quotient.mk I) (y := (Ideal.Quotient.mk I).comp s) (fun g => (Ideal.Quotient.eq.2 (k g)).trans (congrArg _ (a g).symm))
    fun r => map_nonunit (Ideal.Quotient.mk I) (r - s r) (Ideal.Quotient.eq.1 (RingHom.congr_fun c r).symm)) r)⟩

theorem dim_min [IsCM R] (cm : IsCM (R ⧸ I)) (h : J ∈ I.minimalPrimes) : ringKrullDim (R ⧸ J) = ringKrullDim (R ⧸ I) := by
  have ne := ne_top_of_le_ne_top h.1.1.ne_top h.1.2
  have := (IsCM.height_add_dim h.1.1.ne_top).trans (IsCM.height_add_dim ne).symm
  obtain ⟨k, e⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top ne)
  rw [LocalRingTheory.height_min cm h, ← e] at this
  exact ENat.WithBot.natCast_add_cancel.1 this

end ArtinAllFields.GaloisLifts.LinkedCharacters
