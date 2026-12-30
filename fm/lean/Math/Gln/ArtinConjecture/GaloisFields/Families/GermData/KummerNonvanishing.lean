import Gln.ArtinConjecture.GaloisFields.Families.GermData.PlaceIndexing
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField Pointwise
open Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8
open ArtinSoluble.Main (Data MiddleAt FamilyTheorems Ground)
noncomputable section
namespace ArtinGaloisProofs.GermDataExistence
open ArtinGalois.JG ArtinSoluble

variable (U : At) (q : U.Δ.d11.gs) {i : Fin U.Gr.D.r}

theorem char_ne_p (n : ℕ) : (indexedPlaceOver U q n).char ≠ U.B.p := fun h =>
  ((U.auxDataAdmissible n).max q).2 (by have := (indexedPlaceOver U q n).char_mem; rwa [h] at this)

theorem absNorm_q {n : ℕ} (h : ArtinGalois.Fam.Lies (indexedPlaceOver U q n).ideal (U.Gr.D.q i n)) :
    Ideal.absNorm (U.Gr.D.q i n).asIdeal = (indexedPlaceOver U q n).char ^ Z.resDeg (Gal U.Gr.D.F) (indexedPlaceOver U q n) := by
  rw [← h.2]; exact ArtinSoluble.Main.LayerFamilies.absNorm_place

theorem isMoving_ofSeq_placeOver (h : ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.Lies (indexedPlaceOver U q n).ideal (U.Gr.D.q i n)) :
    (Place.ofSeq U.B.p (indexedPlaceOver U q)).IsMoving := by
  refine Cheb.isMoving_iff.2 fun N => ?_
  have hJ : Ideal.span {((N.factorial : ℕ) : 𝓞 U.Gr.D.F)} ≠ 0 := by
    simpa [Ideal.span_singleton_eq_bot] using N.factorial_ne_zero
  have fin : {u : RamanujanSelberg.Pl U.Gr.D.F | ((N.factorial : ℕ) : 𝓞 U.Gr.D.F) ∈ u.asIdeal}.Finite :=
    (Ideal.finite_factors hJ).subset fun u hu => Ideal.dvd_span_singleton.2 hu
  have inj : Function.Injective fun n => U.Gr.D.q i n := fun a b e =>
    (Prod.ext_iff.1 (U.Gr.D.hq (a₁ := (i, a)) (a₂ := (i, b)) e)).2
  have hf : ∀ᶠ n in NatHyperfilter, ((N.factorial : ℕ) : 𝓞 U.Gr.D.F) ∉ (U.Gr.D.q i n).asIdeal :=
    (Set.Finite.compl_mem_cofinite (fin.preimage inj.injOn)) |> Filter.hyperfilter_le_cofinite
  filter_upwards [h, hf] with n hn hm
  by_contra hle
  refine hm ?_
  rw [← hn.2, Ideal.mem_comap, map_natCast, QPlace.natCast_mem_iff]
  exact (indexedPlaceOver U q n).char_prime.dvd_factorial.2 (not_lt.1 hle)

theorem fieldSeq_K : Z.IsFieldSeq U.M.S.K.toSubgroup fun _ => Gal U.Gr.D.K :=
  ArtinSoluble.Main.LayerFamilies.fieldSeq U.M.fits.K

theorem I_le_K {w : Place U.B.p} (hw : w.IsMoving) : w.I ≤ U.M.S.K.toSubgroup := fun g hg =>
  (U.M.fits.K g).2 (by rw [Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia hw hg]; exact Subgroup.one_mem _)

theorem gal_K_le_gal_F₂ : Gal U.Gr.D.K ≤ Gal U.Gr.D.F := IntermediateField.fixingSubgroup_antitone U.Gr.D.hFK

theorem D_inf_F_le_K {n : ℕ} (h : ArtinGalois.Fam.Lies (indexedPlaceOver U q n).ideal (U.Gr.D.q i n)) {g : GQ}
    (hD : g ∈ (indexedPlaceOver U q n).D) (hF : g ∈ Gal U.Gr.D.F) : g ∈ Gal U.Gr.D.K :=
  U.Gr.D.q_splitsCompletely i n _ h.1 h.2 ⟨(indexedPlaceOver U q n).D_eq.le hD, hF⟩

theorem kummer_one_ne {n : ℕ} (hI : (indexedPlaceOver U q n).I ≤ Gal U.Δ.d9.F) :
    PadicInt.toZModPow 1 (Qb.kummer U.B.p (indexedPlaceOver U q n).char ((U.Q n).τ q)) ≠ 0 := by
  let p := U.B.p
  let v := indexedPlaceOver U q n
  let z := ArtinSoluble.Qb.root p (v.char : ArtinSoluble.Qb) 1
  have l0 : v.char ≠ 0 := v.char_prime.ne_zero
  obtain ⟨hτ, gen⟩ := (U.auxDataAdmissible n).tame q
  intro h0
  have cy : ∀ a ∈ v.I, (cyclotomicCharacter ArtinSoluble.Qb p a.toRingEquiv : ℤ_[p]ˣ) = 1 := fun a ha =>
    Cheb.padicCyclotomicCharacter_inertia (char_ne_p U q n) ha
  let f : GQ → Multiplicative (ZMod (p ^ 1)) := fun g =>
    .ofAdd (PadicInt.toZModPow 1 (Qb.kummer p v.char g))
  have hom : IsHom (Ine ((U.Q n).P q) ⊓ Gal U.Δ.d9.F) f := fun a ha b hb => by
    show Multiplicative.ofAdd _ = _
    rw [Qb.kummer_mul l0, cy a ha.1, Units.val_one, one_mul, map_add]; rfl
  have sm : IsLocallyConstantOnSubgroup (Ine ((U.Q n).P q) ⊓ Gal U.Δ.d9.F) f := by
    refine ⟨IntermediateField.adjoin ℚ {z}, IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral z), fun g hg u hu => ?_⟩
    have : f u = 1 := by
      show Multiplicative.ofAdd _ = 1
      have e : u z = z := hu.2 ⟨z, IntermediateField.subset_adjoin ℚ _ rfl⟩
      rw [(Qb.toZModPow_kummer l0 (k := 0)).2 (by simpa [z] using e), Nat.cast_zero, ofAdd_zero]
    rw [hom g hg u hu.1, this, mul_one]
  have pw : ∀ g ∈ Ine ((U.Q n).P q) ⊓ Gal U.Δ.d9.F, ∃ a : ℕ, f g ^ p ^ a = 1 := fun g _ =>
    ⟨1, by show Multiplicative.ofAdd _ ^ _ = 1; rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]⟩
  obtain ⟨t0, ht0, prim⟩ := v.exists_isTameGen
  have := gen _ f hom sm pw t0 ⟨ht0, hI ht0⟩
  have f0 : f ((U.Q n).τ q) = 1 := by show Multiplicative.ofAdd _ = 1; rw [h0, ofAdd_zero]
  rw [f0, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at this
  have k0 : PadicInt.toZModPow 1 (Qb.kummer p v.char t0) = ((0 : ℕ) : ZMod (p ^ 1)) := by
    rw [Nat.cast_zero]; exact Multiplicative.ofAdd.injective (this.trans ofAdd_zero.symm)
  have fix : t0 z = z := by simpa [z] using (Qb.toZModPow_kummer l0).1 k0
  have hcop : p.Coprime v.char := (Nat.coprime_primes Fact.out v.char_prime).2 (Ne.symm (char_ne_p U q n))
  have pr := prim p hcop z (by simpa [z] using Qb.root_pow (p := p) (v.char : ArtinSoluble.Qb) 1)
  rw [fix, div_self (show z ≠ 0 from Qb.root_ne_zero l0 1)] at pr
  exact (Fact.out : p.Prime).one_lt.ne (pr.unique IsPrimitiveRoot.one).symm

end ArtinGaloisProofs.GermDataExistence
