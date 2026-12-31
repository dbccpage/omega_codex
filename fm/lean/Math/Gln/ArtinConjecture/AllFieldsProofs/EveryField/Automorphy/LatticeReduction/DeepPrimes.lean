import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.DeepPrimesDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory MonoidalCategory
open ArtinSoluble ArtinSoluble.L

theorem S1DeepPPatch_holds : S1DeepPPatch := by
  intro R _ A ι _ x hx Y Y' φ t t' hφ ht
  have : IsIso ((Sh.patchingFunctor x).map (X := Y) (Y := Y') φ) := hx.map_isIso hφ
  refine ⟨asIso ((Sh.patchingFunctor x).map (X := Y) (Y := Y') φ), rfl, fun k => ?_⟩
  rw [asIso_hom, ← Functor.map_comp, ← Functor.map_comp]
  exact hx.map_congr ((ht k).mono fun i h => h)

theorem S1DeepPStage_holds : S1DeepPStage := by
  intro hCZ p N _ K R ι _ _ _ _ _ X g η I L 𝒜 hch hp2 hη h𝒜 hL hW hWL hdiff V hV
  subst hη h𝒜
  obtain ⟨e, -⟩ := hCZ p N K R ι g 0 I hch hp2 rfl
  rw [← hdiff] at e
  obtain ⟨E, hE⟩ := Sh.chains_lat (N := N) (R := R) X hL hW hWL (A := ∅) (Or.inl rfl)
  have hA : ∀ k, Sh.IsAt (ArtinAllFields.Cx.wild p K) (V.X k) := fun k => ⟨(hV k).smooth, (hV k).at_⟩
  obtain ⟨f, hf1, -, -, hf4⟩ := Sh.Oper.exists_push (N := N) X hL (RingHom.id R) hW hWL
  let Φ1 := Sh.chains X L (Sh.idRel N R L) (∅ : Set (ArtinAllFields.Cx.Pos K))
  let Φ2 := Sh.chains X (ArtinAllFields.Cx.wild p K) (Sh.idRel N R (ArtinAllFields.Cx.wild p K)) (∅ : Set (ArtinAllFields.Cx.Pos K))
  let c : ∀ k, Φ1.obj (V.X k ⊗ Sh.chart p N g 0) ≅ Φ2.obj (V.X k) := fun k =>
    Φ1.mapIso (whiskerLeftIso (V.X k) e) ≪≫ E (V.X k) (hA k)
  let Dd : (Sh.onComplexes Φ1).obj ((Sh.onComplexes (tensorRight (Sh.chart p N g 0))).obj V) ≅ (Sh.onComplexes Φ2).obj V :=
    HomologicalComplex.Hom.isoOfComponents c (by
      intro i j _
      have n := (hE (V.X i) (hA i)).1 (V.X j) (hA j) (V.d i j)
      dsimp only [c, Iso.trans_hom, Functor.mapIso_hom, whiskerLeftIso_hom]
      change (Φ1.map (V.X i ◁ e.hom) ≫ (E (V.X i) (hA i)).hom) ≫ Φ2.map (V.d i j) =
        Φ1.map (V.d i j ▷ Sh.chart p N g 0) ≫ Φ1.map (V.X j ◁ e.hom) ≫ (E (V.X j) (hA j)).hom
      rw [Category.assoc, ← n, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
        whisker_exchange])
  refine ⟨(HomologicalComplex₂.totalFunctor (ModuleCat R) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)).mapIso Dd,
    fun w k hw => ?_⟩
  have hpush : (Sh.Oper.hecke (N := N) X L w k).push (RingHom.id R) (ArtinAllFields.Cx.wild p K) = Sh.Oper.hecke (N := N) X (ArtinAllFields.Cx.wild p K) w k := by
    rw [← hf1]; exact hf4 w hw k
  change (HomologicalComplex₂.totalFunctor (ModuleCat R) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map _ ≫
      (HomologicalComplex₂.totalFunctor (ModuleCat R) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map Dd.hom =
    (HomologicalComplex₂.totalFunctor (ModuleCat R) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map Dd.hom ≫
      (HomologicalComplex₂.totalFunctor (ModuleCat R) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext n : 1
  simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f]
  change _ ≫ (Φ1.map (V.X n ◁ e.hom) ≫ (E (V.X n) (hA n)).hom) = (Φ1.map (V.X n ◁ e.hom) ≫ (E (V.X n) (hA n)).hom) ≫ _
  have car : (Sh.Oper.nat (Sh.idRel N R L) (Sh.Oper.hecke X L w k) ∅).app (V.X n ⊗ Sh.lat N R (L \ ArtinAllFields.Cx.wild p K)) ≫
      (E (V.X n) (hA n)).hom = (E (V.X n) (hA n)).hom ≫
      (Sh.Oper.nat (Sh.idRel N R (ArtinAllFields.Cx.wild p K)) (Sh.Oper.hecke X (ArtinAllFields.Cx.wild p K) w k) ∅).app (V.X n) := by
    have h0 := (hE (V.X n) (hA n)).2.1 (Sh.Oper.hecke X L w k)
    dsimp only at h0
    rw [hpush] at h0
    exact h0
  show (Sh.Oper.nat (Sh.idRel N R L) (Sh.Oper.hecke X L w k) ∅).app (V.X n ⊗ Sh.chart p N g 0) ≫
      ((Sh.chains X L (Sh.idRel N R L) ∅).map (V.X n ◁ e.hom) ≫ (E (V.X n) (hA n)).hom) =
    ((Sh.chains X L (Sh.idRel N R L) ∅).map (V.X n ◁ e.hom) ≫ (E (V.X n) (hA n)).hom) ≫
      (Sh.Oper.nat (Sh.idRel N R (ArtinAllFields.Cx.wild p K)) (Sh.Oper.hecke X (ArtinAllFields.Cx.wild p K) w k) ∅).app (V.X n)
  rw [← Category.assoc, ← NatTrans.naturality, Category.assoc, car, Category.assoc]

theorem eventually_snd_of_eventually {P : ℕ → Prop} (h : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), P m) :
    ∀ᶠ i in (ArtinAllFields.Pat.StageUltrafilter₃ : Filter ArtinAllFields.Pat.StageIndex₂), P i.2 := by
  show {i : ArtinAllFields.Pat.StageIndex₂ | P i.2} ∈ (ArtinAllFields.Pat.StageUltrafilter₃ : Filter ArtinAllFields.Pat.StageIndex₂)
  exact Filter.mem_bind'.2 (Filter.univ_mem' fun j => h)

theorem S1DeepPNotUnit {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.L.PField p} (B : Dom E) (b : B.Pt) : ¬ IsUnit (p : B.R) := by
  rintro ⟨u, hu⟩
  have h1 : b.f (↑u⁻¹ : B.R) * (p : PadicAlgCl p) = 1 := by
    rw [← map_natCast b.f, ← hu, ← map_mul, Units.inv_mul, map_one]
  have h2 := b.le (↑u⁻¹ : B.R)
  have h3 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have e : (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) := by simp
    rw [e, PadicAlgCl.norm_extends, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h4 := congrArg norm h1
  rw [norm_mul, norm_one] at h4
  nlinarith [norm_nonneg (b.f (↑u⁻¹ : B.R)), norm_nonneg (p : PadicAlgCl p)]

set_option maxHeartbeats 1600000 in
theorem S1DeepPJoin_holds : S1DeepPJoin := by
  intro hSt hPa hCZ p _ D 𝔫 V S hdeep δ ρ L hconst Tw htw
  let _ := L.alg
  have hp : ¬ IsUnit (p : L.B.R) := S1DeepPNotUnit L.B L.b
  have hp2 : p ≠ 2 := by have := D.B.seven_le; omega
  have hOk := Sh.Datum.Small.ok L.small hdeep hp
  have hinj : Function.Injective L.b.f := by
    intro a c h
    obtain ⟨a', rfl⟩ := hconst.1.2 a
    obtain ⟨c', rfl⟩ := hconst.1.2 c
    rw [L.b.lin, L.b.lin] at h
    rw [Subtype.ext h]
  have hη0 : ∀ (v : Sh.Tame S) (k : Fin D.N), L.y.η v k = 0 := fun v k =>
    hinj ((L.tame v ⟨v.1.1, v.2⟩ rfl k).1.trans (map_zero L.b.f).symm)
  have hpoly : ∀ i, (L.y.st.at_ i).poly = 0 := fun i => by
    funext v
    simp [Sh.Datum.poly, Sh.Datum.map, hη0]
  have hW : ArtinAllFields.Cx.IsLev p (ArtinAllFields.Cx.wild p 𝔫.K) :=
    ⟨(Sh.Num.isLev 𝔫 S 0).finite.subset (Sh.Num.isLev 𝔫 S 0).wild, le_rfl⟩
  have comp_eq_chart := Sh.Num.isChart 𝔫 hOk
  have hst : ∀ j, Sh.IsSt p (Sh.TruncatedStageRing L.B.R j) := Sh.isSt_st hp
  have hAE : Sh.FactorsThroughGerm (L.f.comp (Sh.lim L.B)) := (Sh.factorsThroughGerm_of_isLim (Sh.isLim_lim L.B.R)).comp L.f
  let W := (𝔫.charted L.y.st).obj Tw
  let Y : ∀ i : ArtinAllFields.Pat.StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (Sh.TruncatedStageRing L.B i.1) := fun i =>
    (Sh.tot (Sh.chains 𝔫.X (𝔫.lev S i.2) (Sh.idRel D.N _ (𝔫.lev S i.2)) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).obj (W i)
  let Y' : ∀ i : ArtinAllFields.Pat.StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (Sh.TruncatedStageRing L.B i.1) := fun i =>
    (Sh.tot (Sh.chains 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K) (Sh.idRel D.N _ (ArtinAllFields.Cx.wild p 𝔫.K)) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).obj (Tw i)
  let t : FixedTameHeckeIndex S → ∀ i, Y i ⟶ Y i := fun k i =>
    (Sh.totMap ((Sh.Oper.hecke 𝔫.X (𝔫.lev S i.2) (𝔫.pl (D.K.prime (Place.ofQ p k.1.1)) i.2) k.2).nat
      (Sh.idRel D.N _ (𝔫.lev S i.2)) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).app (W i)
  let t' : FixedTameHeckeIndex S → ∀ i, Y' i ⟶ Y' i := fun k i =>
    (Sh.totMap ((Sh.Oper.hecke 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K) (Sh.FieldType₂.under 𝔫.fld k.1.1) k.2).nat
      (Sh.idRel D.N _ (ArtinAllFields.Cx.wild p 𝔫.K)) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).app (Tw i)
  have hstage : ∀ i : ArtinAllFields.Pat.StageIndex₂, ∃ φ : Y i ⟶ Y' i,
      Sh.IsChart p (fun v : Sh.Tame S => 𝔫.gen v.1.1 i.2) (L.y.st.at_ i).poly (nilradical _) → IsIso φ ∧
      ∀ (w : ArtinAllFields.Cx.Pl 𝔫.K) (k : ℕ), w ∉ 𝔫.lev S i.2 →
        (Sh.totMap ((Sh.Oper.hecke 𝔫.X (𝔫.lev S i.2) w k).nat (Sh.idRel D.N _ (𝔫.lev S i.2))
          ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).app (W i) ≫ φ =
        φ ≫ (Sh.totMap ((Sh.Oper.hecke 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K) w k).nat (Sh.idRel D.N _ (ArtinAllFields.Cx.wild p 𝔫.K))
          ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).app (Tw i) := by
    intro i
    by_cases hc : Sh.IsChart p (fun v : Sh.Tame S => 𝔫.gen v.1.1 i.2) (L.y.st.at_ i).poly (nilradical _)
    · obtain ⟨φ, hφ⟩ := hSt hCZ p D.N 𝔫.K (Sh.TruncatedStageRing L.B i.1) (Sh.Tame S) 𝔫.X (fun v => 𝔫.gen v.1.1 i.2)
        (L.y.st.at_ i).poly (nilradical _) (𝔫.lev S i.2) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2) hc hp2 (hpoly i) rfl
        (Sh.Num.isLev 𝔫 S i.2) hW (Sh.Num.isLev 𝔫 S i.2).wild (Sh.Num.lev_diff 𝔫 S i.2) (Tw i) (fun k => htw.mod i k)
      exact ⟨φ.hom, fun _ => ⟨⟨⟨φ.inv, φ.hom_inv_id, φ.inv_hom_id⟩⟩, hφ⟩⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose φ hφ using hstage
  have hcomm : ∀ k, ∀ᶠ i in ArtinAllFields.Pat.StageUltrafilter₃, t k i ≫ φ i = φ i ≫ t' k i := by
    intro k
    have hv : D.K.prime (Place.ofQ p k.1.1) ∉ S.primes := k.1.2
    have hpl : ∀ m, 𝔫.pl (D.K.prime (Place.ofQ p k.1.1)) m = Sh.FieldType₂.under 𝔫.fld k.1.1 := fun m => 𝔫.gen_const _ _
    filter_upwards [comp_eq_chart, eventually_snd_of_eventually (Sh.Num.mem_lev 𝔫 S (D.K.prime (Place.ofQ p k.1.1)))] with i hc hmi
    have hw : 𝔫.pl (D.K.prime (Place.ofQ p k.1.1)) i.2 ∉ 𝔫.lev S i.2 := fun h => hv (hmi.1 h)
    have h0 := (hφ i hc).2 _ k.2 hw
    simp only [t, t']
    rw [hpl] at h0 ⊢
    exact h0
  obtain ⟨e, -, he2⟩ := hPa (Sh.TruncatedStageRing L.B) (PadicAlgCl p) (FixedTameHeckeIndex S) (L.f.comp (Sh.lim L.B)) hAE Y Y' φ t t'
    (comp_eq_chart.mono fun i h => (hφ i h).1) hcomm
  refine ⟨e.symm, fun k => ?_⟩
  have h1 := he2 k
  change (Sh.patchingFunctor _).map (t' k) ≫ e.inv = e.inv ≫ (Sh.patchingFunctor _).map (t k)
  rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]

theorem S1DeepPLift {A ι : Type} [CommRing A] {C C' : ArtinAllFields.OperatorCalculus.Cx A} (e : C ≅ C') (f : ι → End C) (g : ι → End C')
    (h : ∀ k, f k ≫ e.hom = e.hom ≫ g k) (T : FreeAlgebra A ι) :
    FreeAlgebra.lift A f T ≫ e.hom = e.hom ≫ FreeAlgebra.lift A g T := by
  induction T using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change (r • 𝟙 C) ≫ e.hom = e.hom ≫ (r • 𝟙 C')
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  | grade1 k => rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; exact h k
  | mul a b ha hb =>
    rw [map_mul, map_mul, End.mul_def, End.mul_def, Category.assoc, ha, ← Category.assoc, hb, Category.assoc]
  | add a b ha hb => rw [map_add, map_add, Preadditive.add_comp, Preadditive.comp_add, ha, hb]

theorem S1DeepPTransfer {A ι : Type} [CommRing A] {C C' : ArtinAllFields.OperatorCalculus.Cx A} (e : C ≅ C') (f : ι → End C) (g : ι → End C')
    (h : ∀ k, f k ≫ e.hom = e.hom ≫ g k) (θ : FreeAlgebra A ι → A) :
    Absent C (FreeAlgebra.lift A f) θ → Absent C' (FreeAlgebra.lift A g) θ := by
  intro habs n
  obtain ⟨T, hT, h0⟩ := habs n
  refine ⟨T, hT, ?_⟩
  have h1 : FreeAlgebra.lift A g T = e.inv ≫ FreeAlgebra.lift A f T ≫ e.hom := by
    rw [S1DeepPLift e f g h T, Iso.inv_hom_id_assoc]
  rw [h1, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, h0, Limits.zero_comp, Limits.comp_zero]

theorem S1DeepIso_holds : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.DeepPrimesStatements.S1DeepIso := S1DeepPJoin_holds S1DeepPStage_holds S1DeepPPatch_holds

end ArtinAllFieldsProofs.EfAuto

open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule in
theorem ArtinAllFieldsProofs.EfAuto.fa.S1Deep_holds : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.S1Deep := by
  intro hCZ p _ D 𝔫 V S hdeep δ ρ L hconst Tw htw habs
  obtain ⟨e, he⟩ := ArtinAllFieldsProofs.EfAuto.S1DeepIso_holds hCZ p D 𝔫 V S hdeep δ ρ L hconst Tw htw
  exact ArtinAllFieldsProofs.EfAuto.S1DeepPTransfer e _ _ he _ habs
