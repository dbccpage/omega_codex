import Gln.ArtinConjecture.AllFieldsProofs.EveryField.KoszulRegularity.ChamberGrading
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartModule.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
open ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFieldsProofs.DiamondOperatorTwists Finset
variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}

variable (p N g) in
abbrev PowerUnitsAtPrime (j : ι) : Subgroup (Fld (wp g) j)ˣ := Loc.powUnits (Fld (wp g) j) (ord p g j)
variable (p N g) in
abbrev TorusPowerUnitsAtPrime (j : ι) : Subgroup (Fin N → (Fld (wp g) j)ˣ) := Subgroup.pi Set.univ fun _ => PowerUnitsAtPrime p g j
variable (p N g) in
abbrev TorusGradingGroup : Type := ∀ j : ι, (Fin N → (Fld (wp g) j)ˣ) ⧸ TorusPowerUnitsAtPrime p N g j

variable (p N g) in
def τE : (Fin N → (Af K)ˣ) →* TorusGradingGroup p N g :=
  Pi.monoidHom fun j => (QuotientGroup.mk' (TorusPowerUnitsAtPrime p N g j)).comp (Pi.monoidHom fun i => (Top.PrincipalSeries₂.cu (wp g j)).comp (Pi.evalMonoidHom _ i))

theorem mk_eq_one (j : ι) (t : Fin N → (Fld (wp g) j)ˣ) : (QuotientGroup.mk' (TorusPowerUnitsAtPrime p N g j) t) = 1 ↔ ∀ i, t i ∈ PowerUnitsAtPrime p g j := by
  simp [Subgroup.mem_pi]

theorem τE_apply (t : Fin N → (Af K)ˣ) (j : ι) : τE p N g t j = (QuotientGroup.mk' (TorusPowerUnitsAtPrime p N g j)) fun i => Top.PrincipalSeries₂.cu (wp g j) (t i) := rfl

theorem τE_surjective (hw : Function.Injective (wp g)) : Function.Surjective (τE p N g) := by
  intro e
  choose x hx hx' using fun j i => exists_idele (wp g j) ((e j).out i)
  refine ⟨fun i => ∏ j, x j i, funext fun k => ?_⟩
  rw [τE_apply, QuotientGroup.mk'_apply]
  conv_rhs => rw [← Quotient.out_eq (e k)]
  refine congrArg _ (funext fun i => ?_)
  rw [map_prod, Finset.prod_eq_single k]
  · exact hx' k i
  · intro j _ ne
    rw [← hx j i, unitComponent_part_singleton, if_neg (fun c => ne (hw c).symm)]
  · simp

section chart
variable (h : IsChart p g η I)
include h

theorem tor_congr (j : ι) {s t : Fin N → (Fld (wp g) j)ˣ} (e : QuotientGroup.mk' (TorusPowerUnitsAtPrime p N g j) s = QuotientGroup.mk' (TorusPowerUnitsAtPrime p N g j) t) :
    Loc.tor R (PowerUnitsAtPrime p g j) s = Loc.tor R (PowerUnitsAtPrime p g j) t := by
  have m : ∀ i, (s⁻¹ * t) i ∈ PowerUnitsAtPrime p g j := (mk_eq_one j _).1 (by rw [map_mul, map_inv, e, inv_mul_cancel])
  conv_rhs => rw [show t = s * (s⁻¹ * t) by group]
  rw [Loc.tor_mul (isDeep_powUnits₂ h j)]
  rw [show Loc.tor R (PowerUnitsAtPrime p g j) (s⁻¹ * t) = LinearMap.id from Loc.hecke_eq_one_of_mem (Loc.ApartmentLocalization.diag_mem_iwahori m (tameU j))]
  exact (mul_one _).symm

theorem alg_T (t : Fin N → (Af K)ˣ) (v : ∀ j, LG (wp g) N j ⧸ lvU p N g j →₀ R) :
    alg h (MonoidAlgebra.of R _ t) (T (wp g) (lvU p N g) h.inj v) =
      T (wp g) (lvU p N g) h.inj fun j => Loc.tor R (PowerUnitsAtPrime p g j) (fun i => Top.PrincipalSeries₂.cu (wp g j) (t i)) (v j) := by
  rw [alg_of]
  refine (hecke_tensor_eq_tensor_local _ h.inj finite_levelU_levelU _ _).trans ?_
  refine congrArg _ (funext fun j => ?_)
  rw [atPlace_diag_eq_localDiag]; rfl

theorem T_ext {M : Type} [AddCommGroup M] [Module R M] {f f' : ChartLevelModule p N R g →ₗ[R] M}
    (e : ∀ s : ∀ j, LG (wp g) N j ⧸ lvU p N g j, f (T (wp g) (lvU p N g) h.inj fun j => Finsupp.single (s j) 1) =
      f' (T (wp g) (lvU p N g) h.inj fun j => Finsupp.single (s j) 1)) : f = f' := by
  refine Finsupp.lhom_ext' fun z => LinearMap.ext_ring ?_
  induction z using QuotientGroup.induction_on with | H x =>
  have := e fun j => (atPlace₂ (wp g j) x : LG (wp g) N j ⧸ lvU p N g j)
  rwa [T_single] at this

theorem T_map (f : ChartLevelModule p N R g →ₗ[R] ChartLevelModule p N R g) (φ : ∀ j, (LG (wp g) N j ⧸ lvU p N g j →₀ R) →ₗ[R] LG (wp g) N j ⧸ lvU p N g j →₀ R)
    (e : ∀ s : ∀ j, LG (wp g) N j ⧸ lvU p N g j, f (T (wp g) (lvU p N g) h.inj fun j => Finsupp.single (s j) 1) =
      T (wp g) (lvU p N g) h.inj fun j => φ j (Finsupp.single (s j) 1))
    (v : ∀ j, LG (wp g) N j ⧸ lvU p N g j →₀ R) :
    f (T (wp g) (lvU p N g) h.inj v) = T (wp g) (lvU p N g) h.inj fun j => φ j (v j) := by
  suffices hs : ∀ s : Finset ι, ∀ v : ∀ j, LG (wp g) N j ⧸ lvU p N g j →₀ R, (∀ j ∉ s, ∃ y, v j = Finsupp.single y 1) →
      f (T (wp g) (lvU p N g) h.inj v) = T (wp g) (lvU p N g) h.inj fun j => φ j (v j) from hs Finset.univ v (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro v hv
    choose y hy using fun j => hv j (Finset.notMem_empty j)
    rw [show v = fun j => Finsupp.single (y j) 1 from funext hy]
    exact e y
  | insert a s ha ih =>
    intro v hv
    have e₂ (c) : (fun j => φ j (Function.update v a c j)) = Function.update (fun j => φ j (v j)) a (φ a c) := by
      funext j; rcases eq_or_ne j a with rfl | ne <;> simp [*]
    have key : ∀ c, f (T (wp g) (lvU p N g) h.inj (Function.update v a c)) =
        T (wp g) (lvU p N g) h.inj (Function.update (fun j => φ j (v j)) a (φ a c)) := fun c => by
      refine LinearMap.congr_fun (f := f ∘ₗ slot (wp g) (lvU p N g) h.inj v a)
        (g := slot (wp g) (lvU p N g) h.inj (fun j => φ j (v j)) a ∘ₗ φ a) ?_ c
      refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
      refine (ih (Function.update v a (Finsupp.single y 1)) fun j hj => ?_).trans (by rw [e₂]; rfl)
      rcases eq_or_ne j a with rfl | ne
      · exact ⟨y, by simp⟩
      · rw [Function.update_of_ne ne]; exact hv j (by simp [ne, hj])
    simpa using key (v a)

theorem T_eq_zero {v : ∀ j, LG (wp g) N j ⧸ lvU p N g j →₀ R} (j : ι) (hv : v j = 0) : T (wp g) (lvU p N g) h.inj v = 0 := by
  ext z
  rw [T_apply, Finsupp.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hv]; rfl)

theorem exists_gr : ∃ gr : ChartLevelModule p N R g →ₗ[R] TorusGradingGroup p N g →₀ ChartLevelModule p N R g, (∀ v, ∑ e ∈ (gr v).support, gr v e = v) ∧
    ∀ t v e, gr (alg h (MonoidAlgebra.of R _ t) v) (τE p N g t * e) = alg h (MonoidAlgebra.of R _ t) (gr v e) := by
  choose G G1 G2 using fun j => exists_grading (Λ := R) (U := PowerUnitsAtPrime p g j) (isDeep_powUnits₂ h j) (q := QuotientGroup.mk' (TorusPowerUnitsAtPrime p N g j)) (mk_eq_one j)
  let s₀ (z : GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g)) (j : ι) := Finsupp.single (toLoc (wp g) (lvU p N g) z j) (1 : R)
  obtain ⟨gr, hgr⟩ : ∃ gr : ChartLevelModule p N R g →ₗ[R] TorusGradingGroup p N g →₀ ChartLevelModule p N R g, ∀ z e,
      gr (Finsupp.single z 1) e = T (wp g) (lvU p N g) h.inj fun j => G j (s₀ z j) (e j) := by
    refine ⟨Finsupp.linearCombination R fun z => ∑ e ∈ Fintype.piFinset fun j => (G j (s₀ z j)).support,
      Finsupp.single e (T (wp g) (lvU p N g) h.inj fun j => G j (s₀ z j) (e j)), fun z e => ?_⟩
    rw [Finsupp.linearCombination_single, one_smul, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with m
    · rfl
    · simp only [Fintype.mem_piFinset, Finsupp.mem_support_iff, not_forall, not_not] at m
      exact (T_eq_zero h m.choose m.choose_spec).symm
  have grT (v : ∀ j, LG (wp g) N j ⧸ lvU p N g j →₀ R) (e : TorusGradingGroup p N g) :
      gr (T (wp g) (lvU p N g) h.inj v) e = T (wp g) (lvU p N g) h.inj fun j => G j (v j) (e j) := by
    refine T_map h ((Finsupp.lapply e).comp gr) (fun j => (Finsupp.lapply (e j)).comp (G j)) (fun s => ?_) v
    obtain ⟨z, hz⟩ : ∃ z, toLoc (wp g) (lvU p N g) z = s := ⟨_, toLoc_fromLoc _ h.inj _ s⟩
    have : T (wp g) (lvU p N g) h.inj (fun j => Finsupp.single (s j) (1 : R)) = Finsupp.single z 1 := by
      rw [← hz]
      induction z using QuotientGroup.induction_on with | H x =>
      simp only [toLoc_mk]; exact T_single _ _ _ x
    rw [this]
    show gr (Finsupp.single z 1) e = _
    rw [hgr, ← hz]; rfl
  refine ⟨gr, fun v => ?_, fun t v e => ?_⟩
  · have lin : (Finsupp.lsum R fun _ : TorusGradingGroup p N g => LinearMap.id) ∘ₗ gr = (LinearMap.id : ChartLevelModule p N R g →ₗ[R] _) := by
      refine T_ext h fun s => ?_
      set w := fun j => Finsupp.single (s j) (1 : R)
      show (gr (T _ _ h.inj w)).sum (fun _ x => x) = T _ _ h.inj w
      have sub : (gr (T (wp g) (lvU p N g) h.inj w)).support ⊆ Fintype.piFinset fun j => (G j (w j)).support := fun e he => by
        rw [Fintype.mem_piFinset]; intro j
        rw [Finsupp.mem_support_iff] at he ⊢
        exact fun z => he (by rw [grT]; exact T_eq_zero h j z)
      rw [Finsupp.sum_of_support_subset _ sub _ (fun _ _ => rfl)]
      simp only [grT]
      ext z
      simp only [Finsupp.finset_sum_apply, T_apply]
      rw [← Finset.prod_univ_sum (fun j => (G j (w j)).support) (fun j x => G j (w j) x (toLoc (wp g) (lvU p N g) z j))]
      refine Finset.prod_congr rfl fun j _ => ?_
      conv_rhs => rw [← G1 j (w j), Finsupp.finset_sum_apply]
    exact LinearMap.congr_fun lin v
  · refine LinearMap.congr_fun (f := (Finsupp.lapply (τE p N g t * e)).comp (gr.comp (alg h (MonoidAlgebra.of R _ t))))
      (g := (alg h (MonoidAlgebra.of R _ t)).comp ((Finsupp.lapply e).comp gr)) (T_ext h fun s => ?_) v
    simp only [LinearMap.comp_apply, Finsupp.lapply_apply, alg_T, grT, Pi.mul_apply, τE_apply]
    exact congrArg _ (funext fun j => G2 j _ _ _)

end chart
end ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
