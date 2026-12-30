import Gln.Functoriality.SmallRank.PadicHodgeTheory.TopClass.KummerClass
import Gln.Functoriality.SmallRank.Schemes.TopForms.EtaleCharts

open CategoryTheory CategoryTheory.Limits Function PadicHodge Ideal AlgebraicGeometry UnitarySimilitudeShimura
namespace PerfectRingCohomology.K
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d n : ℕ}
theorem locally_charted_of_isAffineOpen {Y : SmallScheme₃} (g : Y ⟶ Sp R₀) [SmoothOfRelativeDimension d g] {U : Y.Opens}
    (hU : IsAffineOpen U) : LCh R₀ (Sec g U) d := by
  let G : Set (Sec g U) := {a | ∃ T : Fin d → Localization.Away a, Chart R₀ T}
  have h : span G = ⊤ := by
    refine (hU.iSup_basicOpen_eq_self_iff (s := G)).1 (le_antisymm
      (iSup_le fun a => Y.basicOpen_le _) fun x hx => ?_)
    obtain ⟨a, ha, T, h1, h2⟩ := T.chart (f := g) (d := d) hU hx
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨⟨a, ?_⟩, ha⟩
    let := (Sec.res g (Y.basicOpen_le (U := U) a)).toRingHom.toAlgebra
    have := PerfectRingCohomology.T.loc_res (f := g) hU a (Y.basicOpen_le (U := U) a) rfl
    have : IsScalarTower R₀ (Sec g U) (Sec g (Y.basicOpen (U := U) a)) :=
      .of_algebraMap_eq fun r => ((Sec.res g _).commutes r).symm
    let e := (IsLocalization.algEquiv (Submonoid.powers a) (Sec g (Y.basicOpen (U := U) a))
      (Localization.Away a)).restrictScalars R₀
    refine ⟨fun i => e (T i), fun i => (h1 i).map e, ?_⟩
    have := RingHom.Etale.stableUnderComposition _ e.toAlgHom.toRingHom h2
      (RingHom.Etale.of_bijective e.bijective)
    convert this
    exact (congrArg AlgHom.toRingHom (MvPolynomial.comp_aeval T e.toAlgHom)).symm
  obtain ⟨s, hs, h1⟩ := Submodule.mem_span_finite_of_mem_span ((eq_top_iff_one _).1 h)
  exact ⟨s, (eq_top_iff_one _).2 h1, fun x hx => hs hx⟩
variable {X : SmallScheme₃} (f : X ⟶ Sp R₀)
def Rep (h : TestObjectOverScheme ι f ⥤ Type) : Prop := ∃ (Y : SmallScheme₃) (w : Y ⟶ X) (_ : IsAffine Y) (_ : Etale w)
  (η : ∀ c, h.obj c → (Sp c.1.A ⟶ Y)),
    (∀ ⦃c c'⦄ (a : c ⟶ c') z, η c' (h.map a z) = spectrumMap₂ a.1.g ≫ η c z) ∧ (∀ c z, η c z ≫ w = c.2.1) ∧
    (∀ c, Injective (η c)) ∧ ∀ (c : TestObjectOverScheme ι f) y, y ≫ w = c.2.1 → ∃ z, η c z = y
variable {ι f}
theorem Rep.fib {R : Type} [CommRing R] (v : Sp R ⟶ X) [Etale v] : Rep ι f (fib ι f v) :=
  ⟨_, v, inferInstance, inferInstance, fun _ z => spectrumMap₂ z.1, fun _ _ a z => by
    rw [← Spec.map_comp]; rfl, fun _ z => z.2, fun _ _ _ e => Subtype.ext
      (congrArg CommRingCat.Hom.hom (Spec.map_injective e)), fun _ y e =>
      ⟨⟨(Spec.preimage y).hom, (congrArg (· ≫ v) (Spec.map_preimage y)).trans e⟩, Spec.map_preimage y⟩⟩
theorem Rep.of {h h' : TestObjectOverScheme ι f ⥤ Type} (r : Rep ι f h) (a : h' ⟶ h) (b : ∀ c, Bijective (a.app c)) :
    Rep ι f h' := by
  obtain ⟨Y, w, i1, i2, η, h1, h2, h3, h4⟩ := r
  refine ⟨Y, w, i1, i2, fun c z => η c (a.app c z), fun _ _ g z => ?_, fun _ _ => h2 _ _,
    fun c => (h3 c).comp (b c).1, fun c y e => ?_⟩
  · beta_reduce; rw [NatTrans.naturality_apply, h1]
  · obtain ⟨z, rfl⟩ := h4 c y e
    obtain ⟨z, rfl⟩ := (b c).2 z
    exact ⟨z, rfl⟩
theorem Rep.prod [IsSeparated f] {h h₁ h₂ : TestObjectOverScheme ι f ⥤ Type} (r₁ : Rep ι f h₁) (r₂ : Rep ι f h₂)
    (a₁ : h ⟶ h₁) (a₂ : h ⟶ h₂) (b : ∀ c, Bijective fun z => (a₁.app c z, a₂.app c z)) : Rep ι f h := by
  obtain ⟨Y, w, i1, i2, η, h1, h2, h3, h4⟩ := r₁
  obtain ⟨Y', w', i1', i2', η', h1', h2', h3', h4'⟩ := r₂
  have : IsAffineHom w := IsAffineHom.of_comp w f
  refine ⟨pullback w w', pullback.fst _ _ ≫ w, inferInstance, inferInstance,
    fun c z => pullback.lift (η c (a₁.app c z)) (η' c (a₂.app c z)) ((h2 _ _).trans (h2' _ _).symm),
    fun _ _ g z => ?_, fun _ _ => by rw [pullback.lift_fst_assoc, h2], fun c z z' e => (b c).1 ?_,
    fun c y e => ?_⟩
  · apply pullback.hom_ext <;> simp [NatTrans.naturality_apply, h1, h1']
  · have e1 := congrArg (· ≫ pullback.fst _ _) e
    have e2 := congrArg (· ≫ pullback.snd _ _) e
    simp only [pullback.lift_fst, pullback.lift_snd] at e1 e2
    exact Prod.ext (h3 c e1) (h3' c e2)
  · obtain ⟨z, hz⟩ := h4 c (y ≫ pullback.fst _ _) (by rw [Category.assoc, e])
    obtain ⟨z', hz'⟩ := h4' c (y ≫ pullback.snd _ _) (by rw [Category.assoc, ← pullback.condition, e])
    obtain ⟨t, ht⟩ := (b c).2 (z, z')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
    exact ⟨t, by apply pullback.hom_ext <;> simp [hz, hz']⟩
theorem Rep.nv [IsSeparated f] {h : TestObjectOverScheme ι f ⥤ Type} (r : Rep ι f h) (u : h ⟶ ptF _) (a : ℕ) :
    Rep ι f (cechNerveTuples u a) := by
  induction a with
  | zero =>
    exact r.of ⟨fun _ => TypeCat.ofHom fun z => z.1 0, fun _ _ _ => rfl⟩ fun c =>
      ⟨fun z z' e => Subtype.ext (funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; exact e),
        fun y => ⟨⟨fun _ => y, fun _ _ => rfl⟩, rfl⟩⟩
  | succ a ih =>
    refine r.prod ih ⟨fun _ => TypeCat.ofHom fun z => z.1 0, fun _ _ _ => rfl⟩ (cechNerveFace u 0) fun c =>
      ⟨fun z z' e => Subtype.ext (funext fun i => ?_), fun y =>
        ⟨⟨Fin.cons y.1 y.2.1, fun _ _ => rfl⟩, rfl⟩⟩
    refine Fin.cases (congrArg Prod.fst e) (fun i => ?_) i
    exact congrFun (congrArg (fun t => t.2.1) e) i
theorem Rep.tot [SmoothOfRelativeDimension d f] {h : TestObjectOverScheme ι f ⥤ Type} (r : Rep ι f h) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra R₀ R), LCh R₀ R d ∧
      ∃ η : h ⟶ CategoryOfElements.π _ ⋙ ptR ι R, IsTot η := by
  obtain ⟨Y, w, i1, i2, η, h1, h2, h3, h4⟩ := r
  have : SmoothOfRelativeDimension (0 + d) (w ≫ f) := inferInstance
  rw [zero_add] at this
  have hU := isAffineOpen_top Y
  have : IsIso hU.fromSpec := by rw [IsAffineOpen.fromSpec_top]; infer_instance
  let v : Sp (Sec (w ≫ f) ⊤) ⟶ X := hU.fromSpec ≫ w
  have hv : v ≫ f = spectrumMap₂ (algebraMap R₀ _) := (Category.assoc _ _ _).trans (T.from_alg hU)
  have e (c z) : spectrumMap₂ (Spec.preimage (η c z ≫ inv hU.fromSpec)).hom = η c z ≫ inv hU.fromSpec :=
    Spec.map_preimage _
  let a : h ⟶ PerfectRingCohomology.fib ι f v := ⟨fun c => TypeCat.ofHom fun z =>
    ⟨(Spec.preimage (η c z ≫ inv hU.fromSpec)).hom, (congrArg (· ≫ v) (e c z)).trans (by
      simp only [v, Category.assoc, IsIso.inv_hom_id_assoc, h2])⟩, fun c c' g => by
    ext z : 3
    refine Subtype.ext (congrArg CommRingCat.Hom.hom (Spec.map_injective
      (show spectrumMap₂ _ = Spec.map (CommRingCat.ofHom _ ≫ CommRingCat.ofHom g.1.g) from ?_)))
    rw [Spec.map_comp]
    exact (e _ _).trans ((congrArg (· ≫ _) (h1 g z)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (e c z).symm)))⟩
  have b (c) : Bijective (a.app c) := ⟨fun z z' k => h3 c ((cancel_mono (inv hU.fromSpec)).1
    ((e c z).symm.trans ((congrArg (fun t => spectrumMap₂ t.1) k).trans (e c z')))), fun y => by
    obtain ⟨z, hz⟩ := h4 c (spectrumMap₂ y.1 ≫ hU.fromSpec) ((Category.assoc _ _ _).trans y.2)
    refine ⟨z, Subtype.ext (congrArg CommRingCat.Hom.hom (Spec.map_injective
      (show spectrumMap₂ _ = spectrumMap₂ y.1 from (e c z).trans ?_)))⟩
    rw [hz, Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩
  refine ⟨_, _, _, locally_charted_of_isAffineOpen (w ≫ f) hU, a ≫ ηv ι f v hv, fun c => ?_⟩
  exact (ηv_tot ι f v hv c).comp (f := fun z : Σ x, h.obj (Functor.elementsMk _ c x) =>
      (⟨z.1, a.app (Functor.elementsMk _ c z.1) z.2⟩ : Σ x, (PerfectRingCohomology.fib ι f v).obj (Functor.elementsMk _ c x)))
    ⟨fun ⟨x, z⟩ ⟨x', z'⟩ k => by
      obtain ⟨rfl, k⟩ := Sigma.mk.inj k
      exact congrArg _ ((b _).1 (eq_of_heq k)),
    fun ⟨x, y⟩ => ((b _).2 y).elim fun z k => ⟨⟨x, z⟩, congrArg _ k⟩⟩
end
end PerfectRingCohomology.K
