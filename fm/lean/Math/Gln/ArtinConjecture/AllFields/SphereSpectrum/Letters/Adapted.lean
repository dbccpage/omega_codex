import Gln.ArtinConjecture.AllFields.SphereSpectrum.Letters.LeadingCoefficient
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPointDefs
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.LeadingCoefficient₂
open ArtinSoluble Fld CyclicPatchedModules Iwasawa IsLocalRing
variable {p N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O κ G Γ : Type} [CommRing O] [IsCoef p O] [Field κ] [CharP κ p]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

local instance isCNL : CA.IsCNL (Iwasawa O Γ) := {}

theorem isLetter_mk {l : G → ZMod p × Γ} (h : Continuous l) : IsLetter fun c => (l c).1.val • of O (l c).2 := by
  have a := isLetter_padicIntHom_comp (Λ := Iwasawa O Γ) ((continuous_of_discreteTopology (f := fun a : ZMod p => (a.val : ℤ_[p]))).comp h.fst)
  have b : IsLetter fun c => of O (l c).2 := fun n => by
    obtain ⟨U, hU⟩ := isLetter_of (Λ := O) (G := Γ) n
    have : ∀ᶠ u in nhds (1 : G), ∀ g ∈ Set.univ, (l g).2⁻¹ * (l (g * u)).2 ∈ U := isCompact_univ.eventually_forall_of_forall_eventually fun g _ =>
      (U.isOpen.preimage (f := fun z : G × G => (l z.2).2⁻¹ * (l (z.2 * z.1)).2) (by fun_prop)).mem_nhds (by simp)
    obtain ⟨V, hV⟩ := IsFiniteZpModule.exists_openSubgroup this
    exact ⟨V, fun g u hu => by simpa only [mul_inv_cancel_left] using hU (l g).2 _ (hV hu g trivial)⟩
  simpa only [Pi.mul_def, Function.comp, map_natCast, nsmul_eq_mul] using a.mul b

theorem exists_untwist (χ : G →ₜ* Γ) (x : Pt O Γ κ) {l : G → Iwasawa O Γ} (hl : IsLetter l) {f : G → ℤ_[p]} (hf : Continuous f)
    (e : ∀ c, x (l c) = x (of O (χ c)⁻¹) * padicIntHom p κ (f c)) : ∃ Θ : Iwasawa (Iwasawa O Γ) G →+* Iwasawa κ G,
    (∀ χ' ν, Θ (((Pt.univ O Γ).pull χ').taylor ν) = (x.pull (χ' / χ)).taylor ν) ∧ ∀ μ, integ μ l ∈ x.centre ↔ measureIntegral (Θ μ) f = 0 := by
  have ch (χ : G →ₜ* Γ) (c) : (((Pt.univ O Γ).pull χ).chr c).1 = of O (χ c) := push_of χ c
  have sm (χ : G →ₜ* Γ) : Pt.Small p ((Pt.univ O Γ).pull χ).chr :=
    ⟨maximalIdeal _, inferInstance, PComplete.mem_maximalIdeal p _, fun a => by rw [ch]; simp [Iwasawa.isUnit_iff]⟩
  obtain ⟨y, ya, yo⟩ : ∃ y : Pt (Iwasawa O Γ) G (Iwasawa O Γ), (∀ a, y (algebraMap _ _ a) = a) ∧ ∀ c, y (of _ c) = of O (χ c)⁻¹ :=
    ⟨_, Pt.ofChr_algebraMap (.id _), fun c => (Pt.ofChr_of (.id _) (sm χ⁻¹) c).trans (ch _ c)⟩
  have : IsLocalHom y := .of_surjective _ fun a => ⟨_, ya a⟩
  refine ⟨(mapCoeff G x).comp y.taylor, fun χ' ν => ?_, fun μ => ?_⟩
  · have : ((Pt.univ O Γ).pull χ').taylor.map y = (Pt.univ O Γ).pull (χ' / χ) :=
      (Pt.ofChr_eq _ (sm _) (fun a => by rw [Pt.map_apply, Pt.taylor_algebraMap, ya]; simp [Pt.pull_apply]) fun c => by
        rw [Pt.map_apply, Pt.taylor_of, map_mul, ya, yo, ch, ch, ← map_mul, div_eq_mul_inv]; rfl).trans (Pt.ofChr_chr _ (sm _))
    rw [RingHom.comp_apply, Pt.taylor_taylor, this, ← Pt.map_apply, ← Pt.taylor_map, ← Pt.map_pull, Pt.univ_map]
  have lf := isLetter_padicIntHom_comp (Λ := Iwasawa O Γ) hf
  rw [RingHom.comp_apply, ← map_moment _ hf, ← integral_padicIntHom_comp _ hf, lf.integ_taylor, show y.comp (algebraMap _ _) = .id _ from RingHom.ext ya, mapCoeff_id,
    Ideal.mem_comap, maximalIdeal_eq_bot, Ideal.mem_bot]
  simp only [Pt.coe_chr, yo]
  refine Eq.congr_left ((RingHom.sub_mem_ker_iff x).1 (hl.integ_congr_mod μ ((isLetter_of.comp χ⁻¹).mul lf) fun c => (RingHom.sub_mem_ker_iff x).2 ?_))
  rw [e, ← map_padicIntHom₂ x, ← map_mul]; rfl

theorem map_J (g : Iwasawa O S.LevelClassGroup →+* Iwasawa κ S.LevelClassGroup) (h : ∀ c, g (of O c) = of κ c) : (S.J O).map g = S.J κ := by
  refine (map_prod (Ideal.mapHom g) _ _).trans (Finset.prod_congr rfl fun v _ => (Pt.map_augIdeal g _).trans ?_)
  simp only [Pt.coe_chr, h]; rfl

theorem adapted {Pa : Patched E O} (K : Associated (Pa.katz S) (mapCoeff S.LevelClassGroup (padicIntHom p O) S.zeta)) {x : Pt O (S.Tor N) κ} {f}
    (sh : Sharp x f) (hf : ∀ j, S.IsFn (f j)) {l : Fin N → S.LevelClassGroup → S.𝔸 O N} (hl : ∀ j, IsLetter (l j))
    (e : ∀ j c, x (l j c) = x (of O (S.glob j c)⁻¹) * padicIntHom p κ (f j (S.out c))) : Pa.IsAdapted (.id _) x.centre x.centre (.ofFn l) := by
  choose Θ a b using fun j => exists_untwist (S.glob j) x (hl j) (hf j).continuous (e j)
  have tl (j k) : Associated (Θ j (Pa.tail (.id _) le_rfl k)) (∏ i : Fin N with k ≤ i.1, zetaAt x i j) := by
    rw [Patched.tail, map_prod]
    refine Associated.prod _ _ _ fun i _ => ?_
    have : ((ContinuousMonoidHom.id _).comp (S.glob i)).comp (Lev.lower le_rfl) = S.glob i := by
      ext1 c; obtain ⟨g, rfl⟩ := toCl_surjective _ _ c
      exact congrArg (S.glob i) (Lev.Sd.lower_toCl le_rfl g)
    rw [this, CyclicPatchedModules.shift, a]
    exact (K.map _).trans (.of_eq (Pt.taylor_mapCoeff ..))
  refine ⟨List.forall_mem_ofFn_iff.2 hl, List.forall_mem_ofFn_iff.2 fun j => mt (b j _).1 ((sh j).1 _ (by simpa using tl j 0)),
    fun j => ⟨_, List.mem_map_of_mem (List.mem_ofFn.2 ⟨j, rfl⟩), (hl j).conv _, fun ν hν => ?_⟩⟩
  obtain ⟨u, hu⟩ := (tl j (j + 1)).symm
  rw [(hl j).integ_conv, b, map_mul, ← hu, mul_assoc, mul_comm, CyclicPatchedModules.shift, a,
    show Finset.univ.filter (fun i : Fin N => j.1 + 1 ≤ i.1) = Finset.Ioi j by ext; simp]
  refine (sh j).2 _ (Ideal.mul_mem_left _ _ ((map_J _ fun c => ?_).le (Ideal.mem_map_of_mem _ hν)))
  rw [show (ContinuousMonoidHom.id _).comp (S.glob j) = S.glob j from rfl, div_self', Pt.taylor_of]; simp

end ArtinAllFields.SphereSpectrum.LeadingCoefficient₂
