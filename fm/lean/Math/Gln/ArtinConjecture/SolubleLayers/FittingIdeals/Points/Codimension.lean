import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.HarmlessPrimes
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.TorusHeight
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
namespace ArtinSoluble.R.Setting
open Filter
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : SliceRing p D.d} {y y' : D.Pt X} {w : Place p} {q : D.Probe}
  {g : 𝔾 p} {x : D.W} {S : Set (Place p)} {G : Type} [CommGroup G] [TopologicalSpace G]
open Iwasawa

theorem PointWeights.finite_mapCoeff [IsFiniteZpModule p G] [IsMulTorsionFree G] {A B : Type} [CommRing A] [CommRing B] [PComplete p A] [PComplete p B]
    {f : A →+* B} (hf : f.Finite) : (mapCoeff G f).Finite := by
  obtain ⟨m, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) G
  let _ := f.toAlgebra
  have : Module.Finite A B := hf
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := A) (M := B)
  choose c hc using fun x : B => (Submodule.mem_span_range_iff_exists_fun A).1 (hb.ge (Submodule.mem_top (x := x)))
  let _ := (mapCoeff G f).toAlgebra
  refine ⟨Submodule.fg_iff_exists_fin_generating_family.2 ⟨n, fun i => algebraMap B _ (b i), eq_top_iff.2 fun x _ => ?_⟩⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin n → MvPowerSeries (Fin m) A, ∀ i d, (s i).coeff d = c ((coords B e x).coeff d) i :=
    ⟨fun i d => c ((coords B e x).coeff d) i, fun _ _ => rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => (coords A e).symm (s i), ?_⟩
  change ∑ i, mapCoeff G f _ * algebraMap B _ (b i) = x
  refine (coords B e).injective (MvPowerSeries.ext fun d => ?_)
  simp only [map_sum, map_mul, coords_mapCoeff, AlgEquiv.apply_symm_apply, AlgEquiv.commutes, MvPowerSeries.algebraMap_apply,
    MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_map, hs]
  exact hc _

variable (D X) in
theorem PointWeights.exists_finite : ∃ F : Iwasawa X.𝔽 (D.W × D.Γ) →+* Iwasawa X.Λbar D.Γ,
    F.Finite ∧ Function.Injective F ∧ ∀ a, F (of _ a) = D.bracket X a := by
  let c := coords (p := p) X.𝔽 (ContinuousMulEquiv.refl D.W)
  let e := prodEquiv X.𝔽 D.W D.Γ
  refine ⟨(mapCoeff D.Γ (X.axis.comp c.toRingEquiv.toRingHom)).comp e.toRingEquiv.toRingHom,
    (finite_mapCoeff (X.axis_finite.comp (.of_surjective _ c.surjective))).comp (.of_surjective _ e.surjective),
    (mapCoeff_injective (f := X.axis.comp c.toRingEquiv.toRingHom) (X.axis_injective.comp c.injective)).comp e.injective, fun a => ?_⟩
  simp [e, c, bracket_apply, coe_θtw, SliceRing.axis₀, coe_θ₀, ← coords_mapCoeff]

open PointWeights
variable (D X) in
theorem nonempty_cover {n : ℕ} (hn : n ≤ 2 * p) : Nonempty (D.Cover X n) := by
  obtain ⟨r, v, hv⟩ := (isLevel_pPlaces D.K.toSubgroup).toIsPrimeSet.exists_reps
  let H : Option (Option (Fin r × ZMod p)) → Subgroup (D.W × D.Γ)
    | none => (MonoidHom.inl _ _).range
    | some none => (∏ j, wtHom D j).range
    | some (some t) => ((v t.1).D.subgroupOf _).map (wtHom D t.2)
  have h1 {w : Place p} {g : D.GK} (h : ↑g ∈ w.I) : ↑g ∈ D.K1 := D.K1_unram w ⟨h, D.K_le_F g.2⟩
  have h2 j (g : D.GK) h : (wtHom D j ⟨g, h⟩).2 = D.toΓ g := congrArg Prod.snd (wt_eq j g.2)
  obtain ⟨a, ha, hne, hh⟩ := Transversal.exists_cover (p := p) X.𝔽 H (n := n) (by
    rintro (_ | _ | t)
    · have hd := hn.trans D.le_d
      refine ⟨fun i => (.ofAdd (Pi.single (Fin.castLE hd i) 1), 1), fun i => ⟨.mk' (fun a => .ofAdd (a.1.toAdd (Fin.castLE hd i))) fun _ _ => rfl,
        (continuous_apply (A := fun _ => ℤ_[p]) _).comp (continuous_toAdd.comp continuous_fst)⟩, fun i => ⟨_, rfl⟩, fun i j => ?_⟩
      change (Pi.single (Fin.castLE hd j) 1 : Fin D.d → ℤ_[p]) (Fin.castLE hd i) = 0 ↔ _
      simp [Pi.single_apply]
    · obtain ⟨g, a, hg, ha⟩ := D.local_rank D.E.v_mem hn
      refine ⟨fun i => (∏ j, wtHom D j) ⟨g i, h1 (hg i)⟩, fun i => (a i).comp (.snd _ _), fun i => ⟨_, rfl⟩, fun i j => ?_⟩
      change a i ((∏ j, wtHom D j) ⟨g j, h1 (hg j)⟩).2 = 1 ↔ _
      simp [Prod.snd_prod, h2, ha, (Fact.out : p.Prime).ne_zero]
    · obtain ⟨g, a, hg, ha⟩ := D.local_rank (hv.mem t.1) hn
      refine ⟨fun i => wtHom D t.2 ⟨g i, h1 (hg i)⟩, fun i => (a i).comp (.snd _ _), fun i => ⟨_, Place.I_le_D _ (hg i), rfl⟩, fun i j => ?_⟩
      rw [← ha, ← h2 t.2 _ (h1 (hg j))]; rfl)
  let f i := ∏ t, (D.bracket X (a i t) - 1)
  have hf i (y : D.Pt X) : f i ∈ y.asIdeal ↔ ∃ t, a i t ∈ D.ptKer y := by
    simp only [f, Ideal.IsPrime.prod_mem_iff, mem_ptKer, Finset.mem_univ, true_and]
  have hf' {i} {y : D.Pt X} (h : f i ∉ y.asIdeal) t {b} (e : b = a i t) : b ∉ D.ptKer y := fun hb => h ((hf i y).2 ⟨t, e ▸ hb⟩)
  choose x hx using fun i => (ha i none : ∃ x, (x, 1) = a i none)
  refine ⟨f, x, fun i h => ?_, fun i => ?_, fun i y h => ⟨⟨x i, hf' h _ (hx i)⟩, ?_, fun w hw => ?_⟩, fun i y h => hf' h _ (hx i), fun y h => ?_⟩
  · obtain ⟨t, ht⟩ := (hf i ⊥).1 (h ▸ zero_mem _)
    exact hne i t (mem_ptKer_bot.1 ht)
  · exact Ideal.prod_mem _ (Finset.mem_univ none) (bracket_sub_one _)
  · obtain ⟨g, e⟩ := ha i (some none)
    exact ⟨g, g.2, hf' h _ (Eq.trans (by simp [wtHom]) e)⟩
  · obtain ⟨k, g, hg, rfl⟩ := hv.surj w hw
    refine NoInv.smul (fun j => ?_) (D.setting_le_conjugationFixedField hg)
    obtain ⟨g, hg, e⟩ := ha i (some (some (k, j)))
    exact ⟨g, hg, g.2, hf' h _ e⟩
  · obtain ⟨F, hF, hi, e⟩ := exists_finite D X
    rw [← CA.height_comap_of_isIntegral F hF.to_isIntegral hi]
    exact hh _ _ (isClosed_ptKer y) (fun _ _ hm => (pow_mem_ptKer hm).1) (fun g hg => by simpa [e] using mem_ptKer.1 hg) fun i => (hf i y).1 (h i)

theorem Cover.dir_ne_one {n : ℕ} (C : D.Cover X n) (i) : C.dir i ≠ 1 :=
  fun e => C.dir_notMem i ⊥ (C.f_ne_zero i) (e ▸ one_mem _)

theorem Cover.isParam {n : ℕ} (C : D.Cover X n) : CA.IsParam C.f :=
  CA.isParam_of_height C.f_mem fun P hP h => by simpa using C.height ⟨P, hP⟩ h

theorem Cover.exists_notMem {n : ℕ} (C : D.Cover X n) (h : y.asIdeal.height < n) : ∃ i, C.f i ∉ y.asIdeal :=
  not_forall.1 fun e => (C.height y e).not_gt h

theorem memOpenSet_of_height_lt_five (h : y.asIdeal.height < 5) : D.MemOpenSet y := by
  obtain ⟨C⟩ := D.nonempty_cover X (n := 5) (by have := D.seven_le; omega)
  obtain ⟨i, hi⟩ := C.exists_notMem h
  exact C.inU i y hi

theorem memOpenSet_bot : D.MemOpenSet (⊥ : D.Pt X) := memOpenSet_of_height_lt_five (by simp)
end ArtinSoluble.R.Setting
