import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.FiniteOrderCharacters
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SliceExistenceAndDensity
open ArtinSoluble ArtinSoluble.Iwasawa
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {A B G H : Type} [CommRing A] [CommRing B] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H]

theorem exists_spec [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p B] (f : A →+* B) (χ : G →* Bˣ)
    (h : IsOpen (χ.ker : Set G)) :
    ∃ F : Iwasawa A (H × G) →+* Iwasawa B H, (∀ a, F (algebraMap A _ a) = algebraMap B _ (f a)) ∧
      ∀ x y, F (of A (x, y)) = of B x * algebraMap B _ (χ y : B) := by
  let χ' : G →* (Iwasawa B H)ˣ := (Units.map (algebraMap B (Iwasawa B H)).toMonoidHom).comp χ
  have h' : IsOpen (χ'.ker : Set G) := Subgroup.isOpen_mono (fun g hg => by
    have hg' : χ g = 1 := hg
    show χ' g = 1
    rw [MonoidHom.comp_apply, hg', map_one]) h
  have : IsTopologicalGroup G := IsFiniteZpModule.isTopologicalGroup
  obtain ⟨E, hE, hE'⟩ := ArtinGaloisProofs.F8_zero.exists_evalHom (RingHom.id (Iwasawa B H)) χ' h'
  refine ⟨E.comp ((prodEquiv B H G).toRingEquiv.toRingHom.comp (mapCoeff (H × G) f)), fun a => ?_, fun x y => ?_⟩
  · show E (prodEquiv B H G (mapCoeff (H × G) f (algebraMap A _ a))) = _
    rw [mapCoeff_algebraMap, AlgEquiv.commutes, algebraMap_apply (R := B) (A := Iwasawa B H), hE]
    rfl
  · show E (prodEquiv B H G (mapCoeff (H × G) f (of A (x, y)))) = _
    rw [mapCoeff_of, prodEquiv_of, map_mul, hE, hE']
    rfl

def mapAdd (l : A →+ B) : Iwasawa A G →+ Iwasawa B G :=
  AddMonoidHom.mk' (fun x => Iwasawa.mk (fun U => MonoidAlgebra.map l (proj U x)) fun U V hUV => by
    rw [← transition_proj hUV x]
    generalize proj U x = y
    induction y using Level.induction with
    | single g a => rw [MonoidAlgebra.map_single, transition_single, transition_single, MonoidAlgebra.map_single]
    | add y z hy hz => rw [MonoidAlgebra.map_add, map_add, map_add, MonoidAlgebra.map_add, hy, hz])
    fun x y => Iwasawa.ext fun U => by
      rw [map_add, proj_mk, proj_mk, proj_mk, map_add, MonoidAlgebra.map_add]

theorem proj_mapAdd (l : A →+ B) (U : OpenSubgroup G) (x : Iwasawa A G) :
    proj U (mapAdd l x) = MonoidAlgebra.map l (proj U x) := rfl

theorem exists_coeff_ne {x : Iwasawa A G} (hx : x ≠ 0) :
    ∃ (U : OpenSubgroup G) (q : G ⧸ U.toSubgroup), (proj U x).coeff q ≠ 0 := by
  by_contra hc
  push Not at hc
  refine hx (Iwasawa.ext fun U => ?_)
  rw [map_zero]
  exact MonoidAlgebra.ext (Finsupp.ext fun q => by rw [hc U q]; rfl)

theorem finite_map {σ : Type} {f : A →+* B} (hf : f.Finite) : (MvPowerSeries.map (σ := σ) f).Finite := by
  let _ := f.toAlgebra
  obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Module.finite_def.1 hf)
  let _ := (MvPowerSeries.map (σ := σ) f).toAlgebra
  show Module.Finite _ _
  refine ⟨Submodule.fg_iff_exists_fin_generating_family.2 ⟨n, fun i => MvPowerSeries.C (v i), ?_⟩⟩
  refine eq_top_iff.2 fun x _ => ?_
  have hc : ∀ d, ∃ a : Fin n → A, ∑ i, a i • v i = MvPowerSeries.coeff d x := fun d =>
    (Submodule.mem_span_range_iff_exists_fun A).1 (by rw [hv]; trivial)
  choose a ha using hc
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => (show MvPowerSeries σ A from fun d => a d i), ?_⟩
  ext d
  rw [map_sum, ← ha d]
  refine Finset.sum_congr rfl fun i _ => ?_
  show MvPowerSeries.coeff d (MvPowerSeries.map f (show MvPowerSeries σ A from fun d => a d i) * MvPowerSeries.C (v i)) = f (a d i) * v i
  rw [MvPowerSeries.coeff_mul_C]
  rfl

theorem finite_mapCoeff [PComplete p A] [PComplete p B] {d : ℕ}
    (e : G ≃ₜ* Multiplicative (Fin d → ℤ_[p])) {f : A →+* B} (hf : f.Finite) : (mapCoeff G f).Finite := by
  have he : mapCoeff G f = (coords B e).toRingEquiv.symm.toRingHom.comp
      ((MvPowerSeries.map f).comp (coords A e).toRingEquiv.toRingHom) := RingHom.ext fun x => by
    show _ = (coords B e).symm (MvPowerSeries.map f (coords A e x))
    rw [← coords_mapCoeff, AlgEquiv.symm_apply_apply]
  rw [he]
  exact (RingHom.Finite.of_surjective _ (coords B e).toRingEquiv.symm.surjective).comp
    ((finite_map hf).comp (RingHom.Finite.of_surjective _ (coords A e).toRingEquiv.surjective))

theorem exists_retract {O W : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [TopologicalSpace O]
    [IsTopologicalRing O] [CompactSpace O] [T2Space O] [CommRing W] [IsDomain W] [Algebra O W]
    [FaithfulSMul O W] (hloc : ∀ o : O, IsUnit (algebraMap O W o) → IsUnit o) :
    ∃ l : W →ₗ[O] O, l 1 = 1 := by
  classical
  let C : W × W × O → Set (W → O) := fun t => {f | f 1 = 1 ∧ f (t.1 + t.2.1) = f t.1 + f t.2.1 ∧ f (t.2.2 • t.1) = t.2.2 * f t.1}
  have hC : ∀ t, IsClosed (C t) := fun t => by
    have h1 : IsClosed {f : W → O | f 1 = 1} := isClosed_eq (continuous_apply _) continuous_const
    have h2 : IsClosed {f : W → O | f (t.1 + t.2.1) = f t.1 + f t.2.1} :=
      isClosed_eq (continuous_apply _) ((continuous_apply (A := fun _ : W => O) t.1).add (continuous_apply (A := fun _ : W => O) t.2.1))
    have h3 : IsClosed {f : W → O | f (t.2.2 • t.1) = t.2.2 * f t.1} :=
      isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))
    exact h1.inter (h2.inter h3)
  obtain ⟨f, -, hf⟩ := isCompact_univ.inter_iInter_nonempty C hC fun u => by
    let M : Submodule O W := Submodule.span O (↑(insert 1 (u.image Prod.fst ∪ u.image fun t => t.2.1)) : Set W)
    have : Module.Finite O M := Module.Finite.iff_fg.2 (Submodule.fg_span (Finset.finite_toSet _))
    have h1M : (1 : W) ∈ M := Submodule.subset_span (Finset.mem_insert_self _ _)
    have hMu : ∀ t ∈ u, t.1 ∈ M ∧ t.2.1 ∈ M := fun t ht => ⟨Submodule.subset_span (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))), Submodule.subset_span (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))⟩
    have : Module.IsTorsionFree O W := FaithfulSMul.to_isTorsionFree (R := O) (A := W)
    have : Module.Free O M := Module.free_of_finite_type_torsion_free'
    let bM := Module.Free.chooseBasis O M
    let e1 : M := ⟨1, h1M⟩
    obtain ⟨g, hg⟩ : ∃ g : M →ₗ[O] O, g e1 = 1 := by
      let I : Ideal O := Ideal.span (Set.range fun i => bM.repr e1 i)
      have hI : I = ⊤ := by
        obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal I).principal
        have hdv : ∀ i, ∃ a, a * d = bM.repr e1 i := fun i => Ideal.mem_span_singleton'.1 (by
          rw [← Ideal.submodule_span_eq, ← hd]; exact Ideal.subset_span ⟨i, rfl⟩)
        choose a ha using hdv
        have he : e1 = d • ∑ i, a i • bM i := by
          conv_lhs => rw [← bM.sum_repr e1]
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [← ha i, smul_smul, mul_comm]
        have hu : IsUnit (algebraMap O W d) := IsUnit.of_mul_eq_one ((∑ i, a i • bM i : M) : W) (by
          rw [← Algebra.smul_def, ← Submodule.coe_smul, ← he])
        rw [hd, Ideal.submodule_span_eq, Ideal.span_singleton_eq_top]
        exact hloc d hu
      obtain ⟨b, hb⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (show (1 : O) ∈ I from hI ▸ trivial)
      refine ⟨∑ i, b i • bM.coord i, ?_⟩
      simpa [LinearMap.sum_apply] using hb
    let F : W → O := fun w => if h : w ∈ M then g ⟨w, h⟩ else 0
    have hF : ∀ w (h : w ∈ M), F w = g ⟨w, h⟩ := fun w h => dif_pos h
    refine ⟨F, trivial, Set.mem_iInter₂.2 fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hMu t ht
    refine ⟨(hF _ h1M).trans hg, ?_, ?_⟩
    · rw [hF _ h1, hF _ h2, hF _ (M.add_mem h1 h2), ← map_add]
      rfl
    · rw [hF _ h1, hF _ (M.smul_mem _ h1), ← smul_eq_mul, ← map_smul]
      rfl
  have hf' : ∀ t, f ∈ C t := Set.mem_iInter.1 hf
  let l : W →ₗ[O] O :=
    { toFun := f
      map_add' := fun x y => (hf' (x, y, 1)).2.1
      map_smul' := fun o x => (hf' (x, x, o)).2.2 }
  exact ⟨l, (hf' (1, 1, 1)).1⟩

end ArtinGaloisProofs.SliceExistenceAndDensity
