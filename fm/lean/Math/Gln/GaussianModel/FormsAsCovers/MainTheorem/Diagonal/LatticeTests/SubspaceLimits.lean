import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.LatticeIrregularity
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.ComplexLimits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Tests.Limit Filter Topology Cardinal
open CochainComplex (mappingCone)
open scoped ENNReal NNReal

variable {I : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {U : Ultrafilter I} {c : I → ℝ≥0} (L : Lim R U c) {V W : Fam R}
  (Z Z' : ∀ i, Submodule (R i) (V i)) (f : V ⟶ W) {x : ℝ≥0}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

abbrev incl : (fun i => .of _ (Z i) : Fam R) ⟶ V := fun i => ModuleCat.ofHom (Z i).subtype

abbrev proj : V ⟶ (fun i => .of _ (V i ⧸ Z i) : Fam R) := fun i => ModuleCat.ofHom (Z i).mkQ

def lim : Submodule L.S (L.Φ.obj V) := (L.Φ.map (incl Z)).hom.range

theorem range_eq_ker {X : Fam R} {f : V ⟶ W} {g : W ⟶ X} (h : ∀ i, (f i).hom.range = (g i).hom.ker) : (L.Φ.map f).hom.range = (L.Φ.map g).hom.ker :=
  ((exact_of_ev R (T := .mk f g (funext fun i => ModuleCat.hom_ext (LinearMap.range_le_ker_iff.1 (h i).le)))
    fun i => (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 (h i)).map L.Φ).moduleCat_range_eq_ker

theorem lim_ker : lim L (fun i => (f i).hom.ker) = (L.Φ.map f).hom.ker := range_eq_ker L (by simp)

theorem ker_proj : (L.Φ.map (proj Z)).hom.ker = lim L Z := by simp [← lim_ker]

theorem lim_range : lim L (fun i => (f i).hom.range) = (L.Φ.map f).hom.range := (ker_proj ..).symm.trans (range_eq_ker L (by simp)).symm

theorem lim_map : lim L (fun i => (Z i).map (f i).hom) = (lim L Z).map (L.Φ.map f).hom := by
  simpa [LinearMap.range_comp, lim.eq_1 L Z] using lim_range L (incl Z ≫ f)

theorem lim_comap (f : W ⟶ V) : lim L (fun i => (Z i).comap (f i).hom) = (lim L Z).comap (L.Φ.map f).hom := by
  simpa [LinearMap.ker_comp, ker_proj] using lim_ker L (f ≫ proj Z)

@[simp] theorem lim_bot : lim (V := V) L (fun _ => ⊥) = ⊥ := by simpa using lim_ker L (𝟙 V)

theorem lim_sup : lim L (fun i => Z i ⊔ Z' i) = lim L Z ⊔ lim L Z' := by
  have := lim_comap L (fun i => (Z i).map (proj Z' i).hom) (proj Z')
  rw [lim_map, Submodule.comap_map_eq, ker_proj] at this
  simpa [sup_comm (Z' _)] using this

theorem lim_inf : lim L (fun i => Z i ⊓ Z' i) = lim L Z ⊓ lim L Z' := by
  have := lim_map L (fun i => (Z' i).comap (incl Z i).hom) (incl Z)
  rw [lim_comap, Submodule.map_comap_eq] at this
  simpa using! this

variable {Z Z'}

theorem lim_mono (h : ∀ i, Z i ≤ Z' i) : lim L Z ≤ lim L Z' := inf_eq_left.1 (by simp [← lim_inf, h])

variable (V) in
def Sees : Prop := ∀ i, #(V i) ≤ L.κ

theorem eventually_sees {ι : Type} (V : ι → Fam R) : ∀ᶠ L in big R U c, ∀ k, Sees L (V k) :=
  (tendsto_comap.eventually (eventually_ge_atTop (.sum fun p : ι × I => #(V p.1 p.2)))).mono fun _ l k i => (le_sum (fun p : ι × I => #(V p.1 p.2)) (k, i)).trans l

theorem gauge_eq {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] (M N : Submodule R V) : 𝔤 M N = elen (.of R (M.map N.mkQ)) :=
  .trans (by rw [QuaternionForms.Gauge.map_bot, N.ker_mkQ]) (Grand.ParametrisedFamilies.gauge_bot _)

variable {L}

theorem Sees.tendsto (h : Sees L V) (l : ∀ᶠ i in U, c i * 𝔤 (Z i) (Z' i) ≤ x) : Tendsto (fun i => c i * 𝔤 (Z i) (Z' i)) U (𝓝 (𝔤 (lim L Z) (lim L Z'))) := by
  have k := lim_ker L (incl fun i => (Z i).map (proj Z' i).hom)
  rw [← ker_proj L Z', ← QuaternionForms.Gauge.map_bot, ← lim_map, Grand.ParametrisedFamilies.gauge_bot, moduleLength, lim, ← objectLength_congr (LinearEquiv.ofInjective _
    (LinearMap.ker_eq_bot.1 (k.symm.trans (by simp)))).toModuleIso]
  simp only [gauge_eq] at l ⊢
  exact L.tendsto (X := fun i => .of _ ((Z i).map (Z' i).mkQ)) (fun i => (mk_subtype_le _).trans ((mk_le_of_surjective (Z' i).mkQ_surjective).trans (h i))) ENNReal.coe_ne_top l

theorem Sees.le (h : Sees L V) (l : ∀ᶠ i in U, c i * 𝔤 (Z i) (Z' i) ≤ x) : 𝔤 (lim L Z) (lim L Z') ≤ x := le_of_tendsto (h.tendsto l) l

theorem Sees.le_bot (h : Sees L V) (l : ∀ᶠ i in U, c i * 𝔤 (Z i) ⊥ ≤ x) : 𝔤 (lim L Z) ⊥ ≤ x := lim_bot L ▸ h.le l

variable (L V) in
def onEnd : (∀ i, Module.End (R i) (V i)) →+* Module.End L.S (L.Φ.obj V) := .mk' ⟨⟨fun g => (L.Φ.map (X := V) (Y := V) fun i => ModuleCat.ofHom (g i)).hom,
  congrArg ModuleCat.Hom.hom (L.Φ.map_id V)⟩, fun _ _ => congrArg ModuleCat.Hom.hom (L.Φ.map_comp (fun _ => ModuleCat.ofHom _) fun _ => ModuleCat.ofHom _)⟩
  fun _ _ => congrArg ModuleCat.Hom.hom (L.Φ.map_add (f := fun _ => ModuleCat.ofHom _) (g := fun _ => ModuleCat.ofHom _))

theorem map_onEnd (g) : (lim L Z).map (onEnd L V g) = lim L fun i => (Z i).map (g i) := (lim_map ..).symm

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {ρ : ∀ i, B →+* Module.End (R i) (V i)} {N : ∀ i, G → Submodule (R i) (V i)}

variable (L ρ) in
abbrev limAct : B →+* Module.End L.S (L.Φ.obj V) := (onEnd L V).comp (.pi ρ)

variable (L) in
theorem Keeps.lim (h : ∀ i, Keeps 𝒜 (ρ i) (N i)) : Keeps 𝒜 (limAct L ρ) fun a => lim L (N · a) := .of_map fun _ _ _ m => (map_onEnd _).trans_le (lim_mono L fun i => (h i).map_le m)

theorem eventually_shows {K : ∀ i, GradedComplex 𝒜 (R i)} (s : ∀ i a, 𝔸.Saturated (K i) a) : ∀ᶠ L in big R U c, Shows 𝔸 ((mapFamCochainComplex L.Φ).obj (piComplex K)) := by
  obtain ⟨⟨P⟩, u, l, iso⟩ := exists_isLocal 𝔸 ((HomotopyCategory.quotient ..).obj (piComplex K))
  obtain ⟨u, rfl⟩ := (HomotopyCategory.quotient ..).map_surjective (Y := P) u
  have key {S : Type} [Ring S] [BigLength S] (F : Fam R ⥤ ModuleCat.{0} S) [F.Additive] (a) :
      (∀ j, IsIso ((GenericFibreTheory.Rational.toQuot S).map ((PartCohomology 𝒜 S a j).map ((mapFamCochainComplex F).map u)))) ↔ ∀ j, elen ((PartCohomology 𝒜 S a j).obj ((mapFamCochainComplex F).obj (mappingCone u))) = 0 :=
    letI := HasDerivedCategory.standard (ModuleCat.{0} S)
    (forall_congr' fun _ => Serre.isIso_q ..).trans ((Serre.isoMod_iff_cone (P := BigLength.null S) ((part 𝒜 S a).map ((mapFamCochainComplex F).map u))).trans (forall_congr' fun j =>
      (objectLength_congr (HomologicalComplex.homologyMapIso (mappingCone.mapHomologicalComplexIso u (GrMod.mapCoefficientsFunctor 𝒜 F ⋙ GrMod.eval 𝒜 _ a)) j).symm).congr_left))
  have zero i a := (key (ev R i) a).1 fun j => by
    have : IsIso ((𝔸.Q _).map ((mapFamCochainComplex (ev R i)).map u)) := iso i
    have k := (NatIso.isIso_map_iff (Rate.Roof.rowIso 𝔸 (R i) a j) ((mapFamCochainComplex (ev R i)).map u)).2 (Functor.map_isIso (Rate.Roof.Row 𝔸 _ a j) ((𝔸.Q _).map _))
    have := l (ev R i) a j; have : IsIso ((𝔸.toH _ a j).app ((mapFamCochainComplex (ev R i)).obj (piComplex K))) := s i a j
    rw [(IsIso.eq_comp_inv _).2 ((𝔸.toH _ a j).naturality ((mapFamCochainComplex (ev R i)).map u)), Functor.map_comp, Functor.map_comp]
    exact IsIso.comp_isIso' (IsIso.comp_isIso' inferInstance k) inferInstance
  filter_upwards [sees (mappingCone u)] with L h a j
  replace h a := (key L.Φ a).2 fun j => tendsto_nhds_unique (h a j 0 (by simp) (.of_forall fun i => by rw [zero, mul_zero])) (by simp only [zero, mul_zero, tendsto_const_nhds])
  have : IsIso ((𝔸.Q _).map ((mapFamCochainComplex L.Φ).map u)) := (𝔸.isTri_cone _).isIso_left.2 <| isZero_Q_iff.2 fun j => negligible_of_null fun a =>
    (objectLength_congr (((Serre.homologyIso (GrMod.eval 𝒜 _ a) j).app _).symm ≪≫ (PartCohomology 𝒜 _ a j).mapIso (mappingCone.mapHomologicalComplexIso u _).symm)).trans ((key L.Φ a).1 (h a) j)
  have k := (NatIso.isIso_map_iff (Rate.Roof.rowIso 𝔸 L.S a j) ((mapFamCochainComplex L.Φ).map u)).2 (Functor.map_isIso (Rate.Roof.Row 𝔸 _ a j) ((𝔸.Q _).map _))
  have n := congrArg (GenericFibreTheory.Rational.toQuot _).map ((𝔸.toH _ a j).naturality ((mapFamCochainComplex L.Φ).map u))
  rw [Functor.map_comp, Functor.map_comp] at n
  have := l L.Φ a j
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ k (IsIso.comp_isIso' (h a j) inferInstance) n.symm

open Infinity.True.Inverse.Down

theorem tendsto_kl (l) (X : FamCochainComplex (spaceDeg r) R) {a : ℤ} (h : ∀ b, a - List.length l ≤ b → b ≤ a → ∀ i j, c i * rl ((mapFamCochainComplex (ev R i)).obj X) b j ≤ x) :
    ∀ᶠ L in big R U c, ∀ j, Tendsto (fun i => c i * kl l ((mapFamCochainComplex (ev R i)).obj X) a j) U (𝓝 (kl l ((mapFamCochainComplex L.Φ).obj X) a j)) := by
  induction l generalizing X x with
  | nil => exact (sees X).mono fun L k j => by simpa only [kl, gradedHomologyLength_eq_elength_part] using! k a j x (by simp) (.of_forall fun i => by simpa only [gradedHomologyLength_eq_elength_part] using! h a (by simp) le_rfl i j)
  | cons y l ih =>
    let τ : GrMod.twistF (spaceDeg r) (Fam R) (-1) ⟶ 𝟭 _ := ⟨fun N => GrMod.homMk (fun a => N.act _ a y.1) fun _ _ x h =>
      (N.act_comp (by simpa) _ _).trans (.trans (by rw [mul_comm]) (N.act_comp' h _ _).symm), fun _ _ f => GrMod.hom_ext fun _ => (f.comm ..).symm⟩
    have e {S : Type} [Ring S] [BigLength S] (F : Fam R ⥤ ModuleCat.{0} S) [F.Additive] (l) :
        kl l ((mapFamCochainComplex F).obj (mappingCone ((τ.mapHomologicalComplex _).app X))) = kl (y :: l) ((mapFamCochainComplex F).obj X) := kl_iso (mappingCone.mapHomologicalComplexIso ..)
    rw [List.length_cons] at h
    simpa only [e] using ih (x := x + x) (mappingCone ((τ.mapHomologicalComplex _).app X)) fun b p q i j => by
      grw [show rl _ = rl (koszul y _) from e (ev R i) [], (gradedHomologyLength_koszul_le ..).2, mul_add, h b (by omega) q, h _ (by omega) (by omega), ENNReal.coe_add]

theorem total_eq_sum {R : Type} [Ring R] [BigLength R] (M : GrMod (spaceDeg r) (ModuleCat.{0} R)) (a) :
    total (all (plain r)) (one.obj M) a = ∑ j ∈ .Icc (-(r + 1) : ℤ) 0, kl (all (plain r)) (one.obj M) a j := tsum_eq_sum fun j m => kl_one (by grind)

theorem eventually_tendsto_koszulIrregularity {ρ : ∀ i, _ →+* Module.End (R i) (V i)} {N : ∀ i, ℤ → Submodule (R i) (V i)} (k : ∀ i, Keeps (spaceDeg r) (ρ i) (N i)) {a : ℤ}
    (h : ∀ b, a - (r + 1) ≤ b → b ≤ a → ∀ i, c i * 𝔤 (N i b) ⊥ ≤ x) :
    ∀ᶠ L in big R U c, Tendsto (fun i => c i * koszulIrregularity (ρ i) (N i) a) U (𝓝 (koszulIrregularity (limAct L ρ) (fun a => lim L (N · a)) a)) := by
  have e {S : Type} [Ring S] [BigLength S] (F : Fam R ⥤ ModuleCat.{0} S) [F.Additive] (M : GrMod (spaceDeg r) _) :
      kl (all (plain r)) ((mapFamCochainComplex F).obj (one.obj M)) = kl (all (plain r)) (one.obj (M.map F)) := kl_iso ((HomologicalComplex.singleMapHomologicalComplex ..).app M)
  filter_upwards [tendsto_kl (U := U) (c := c) (x := x) (a := a) (all (plain r)) (one.obj (piMod fun i => (k i).mod)) fun b p q i j => by
    rw [show rl ((mapFamCochainComplex (ev R i)).obj (one.obj (piMod fun i => (k i).mod))) = rl (one.obj (k i).mod) from
      kl_iso (l := []) ((HomologicalComplex.singleMapHomologicalComplex (GrMod.mapCoefficientsFunctor _ (ev R i)) _ 0).app (piMod fun i => (k i).mod)), rl_one_obj_eq_ite]
    split_ifs
    exacts [(congrArg _ (Grand.ParametrisedFamilies.gauge_bot _)).ge.trans (h b (by rwa [length_all] at p) q i), by simp]] with L t
  have inj a : Function.Injective (L.Φ.map (incl (N · a))).hom := LinearMap.ker_eq_bot.1 (by simp [← lim_ker])
  have i : (piMod fun i => (k i).mod).map L.Φ ≅ (Keeps.lim L k).mod := Hom.isoMk' (fun a => (LinearEquiv.ofInjective _ (inj a)).toModuleIso) fun a b x m => by
    have : (piMod fun i => (k i).mod).act a b x ≫ incl (N · b) = incl (N · a) ≫ fun i => ModuleCat.ofHom (ρ i x) :=
      funext fun i => show (k i).mod.act a b x ≫ _ = _ by rw [GrMod.mk'_act m]; rfl
    replace := (L.Φ.map_comp ..).symm.trans ((congrArg L.Φ.map this).trans (L.Φ.map_comp ..))
    rw [GrMod.mk'_act m]; ext v; first | exact congr($this v) | exact congr($this.symm v)
  simp only [e, kl_iso (one.mapIso i)] at t
  simpa only [(k _).koszulIrregularity_eq_total, (Keeps.lim L k).koszulIrregularity_eq_total, total_eq_sum, Finset.mul_sum] using! tendsto_finsetSum _ fun j _ => t j

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
