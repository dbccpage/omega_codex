import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Retraction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.RowFunctor
import Gln.GaussianModel.FormsAsCovers.NearClass.InverseImage.ProductValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.FreeResolution

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound Filter Topology Tests.Filtration Diagonal
open GenericFibreTheory.Rational (Spaces isFinite toQuot)
open Transport.Frame (points length_points_obj erank_points)
open Grand.Limit (Divisors)
open Tests.Limit (Fam)
open Language.Thick (coh)

variable {ι R S : Type} [Ring R] [BigLength R] {U : Ultrafilter ι} {V W Z : Spaces R}

variable (R U) in
structure Power where
  S : Type
  [ring : Ring S]
  [algebra : Algebra ℚ S]
  [big : BigLength S]
  Φ : Fam (fun _ : ι => R) ⥤ ModuleCat.{0} S
  [additive : Φ.Additive]
  [exact : Φ.PreservesHomology]
  len (M : Fam fun _ : ι => R) : ∀ x ≠ ⊤, Tendsto (elen <| M ·) U (𝓝 x) → elen (Φ.obj M) = x

attribute [instance] Power.ring Power.algebra Power.big Power.additive Power.exact

instance [Algebra ℚ R] : Nonempty (Power R U) :=
  let ⟨S, _, _, _, Φ, _, _, h⟩ := Near.Inverse.exists_values (fun _ : ι => R) U 1; ⟨S, Φ, by simpa using h⟩

namespace Power
set_option backward.isDefEq.respectTransparency false
variable (L : Power R U)

theorem erank_map {M N : Fam fun _ : ι => R} (f : M ⟶ N) {x} (fin : x ≠ ⊤) (h : ∀ᶠ i in U, erank (f i) = x) : erank (L.Φ.map f) = x := by
  let J : Fam fun _ : ι => R := fun i => image (f i)
  let e : M ⟶ J := fun i => factorThruImage (f i)
  let m : J ⟶ N := fun i => image.ι (f i)
  have : Epi e := ⟨fun _ _ h => funext fun i => (cancel_epi (factorThruImage (f i))).1 (congrFun h i)⟩
  have : Mono m := ⟨fun _ _ h => funext fun i => (cancel_mono (image.ι (f i))).1 (congrFun h i)⟩
  rw [show f = e ≫ m from funext fun i => (image.fac (f i)).symm, L.Φ.map_comp, imageLength_comp_mono, imageLength_of_epi]
  exact L.len J x fin (tendsto_const_nhds.congr' (h.mono fun i k => show x = elen (image (f i)) by
    rw [← imageLength_of_epi (factorThruImage (f i)), ← imageLength_comp_mono _ (image.ι (f i)), image.fac, k]))

theorem elen_obj_points_eq_len (V : Spaces R) : elen (L.Φ.obj fun _ => (points R).obj V.obj) = .ofReal (RamanujanBound.len V) := L.len _ _ (by simp) (by simp [length_points_obj])

def obj (V : Spaces R) : Spaces L.S := ⟨(toQuot _).obj _, (L.elen_obj_points_eq_len V).trans_ne (by simp)⟩

def lift : (ι → (V ⟶ W)) →+ (L.obj V ⟶ L.obj W) := .mk' (fun f => ObjectProperty.homMk ((L.Φ ⋙ toQuot _).map fun i => (points R).map (f i).hom))
  fun _ _ => ObjectProperty.hom_ext _ ((congrArg _ (funext fun _ => (points R).map_add)).trans (L.Φ ⋙ toQuot _).map_add)

theorem lift_comp (f : ι → (V ⟶ W)) (g : ι → (W ⟶ Z)) : L.lift f ≫ L.lift g = L.lift fun i => f i ≫ g i :=
  ObjectProperty.hom_ext _ ((congrArg _ (funext fun _ => (points R).map_comp ..)).trans ((L.Φ ⋙ toQuot _).map_comp ..)).symm

theorem rank_lift {f : ι → (V ⟶ W)} {x} (h : ∀ᶠ i in U, rank (f i) = x) : rank (L.lift f) = x := by
  rw [Language.Thick.rank_eq_erank (L.lift f) (L.Φ.map fun i => (points R).map (f i).hom) (.refl _),
    L.erank_map _ (x := .ofReal x) (by simp) (h.mono fun _ e => e ▸ erank_points _), ENNReal.toReal_ofReal (h.exists.elim fun _ e => e ▸ rank_nonneg _)]

theorem lift_congr {f g : ι → (V ⟶ W)} (h : ∀ᶠ i in U, f i = g i) : L.lift f = L.lift g := by
  rw [← sub_eq_zero, ← map_sub, ← RamanujanBound.rank_eq_zero_iff]; exact L.rank_lift (h.mono fun _ e => by simp [e])

@[reducible] def J : Spaces R ⥤ Spaces L.S where
  obj := L.obj
  map f := L.lift fun _ => f
  map_id V := ObjectProperty.hom_ext _ ((congrArg _ (funext fun _ => (points R).map_id V.obj)).trans ((L.Φ ⋙ toQuot _).map_id _))
  map_comp _ _ := (L.lift_comp ..).symm

instance : L.J.Additive := ⟨L.lift.map_add ..⟩

@[simp] theorem rank_map (f : V ⟶ W) : rank (L.J.map f) = rank f := L.rank_lift (by simp)

@[simp] theorem len_obj (V) : RamanujanBound.len (L.J.obj V) = RamanujanBound.len V := by rw [← rank_id, ← L.J.map_id, rank_map, rank_id]

@[simp] theorem isoError_map (f : V ⟶ W) : isoError (L.J.map f) = isoError f := by rw [isoError_eq, isoError_eq, rank_map, len_obj, len_obj]

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}

open Rate.Fast Axes in
theorem exists_copy (E : 𝔸.Mod R) : ∃ F : 𝔸.Mod L.S, ∀ j, Nonempty (coh j F ≅ (coh j E).map L.J) := by
  let := HasDerivedCategory.standard (GrMod 𝒜 (ModuleCat.{0} R)); let := HasDerivedCategory.standard (GrMod 𝒜 (ModuleCat.{0} L.S))
  let Δ : ModuleCat.{0} R ⥤ Fam fun _ : ι => R := .pi' fun _ => 𝟭 _
  have : Δ.Additive := ⟨rfl⟩
  have : PreservesFiniteLimits Δ := ⟨fun _ _ _ => ⟨⟨fun l => ⟨⟨fun s i => l.lift ⟨s.pt i, ⟨(s.π.app · i), fun _ _ f => congrFun (s.π.naturality f) i⟩⟩,
    fun _ _ => funext fun _ => l.fac .., fun _ _ h => funext fun i => l.hom_ext fun j => (congrFun (h j) i).trans (by simp)⟩⟩⟩⟩⟩
  have : Δ.PreservesEpimorphisms := ⟨fun f _ => ⟨fun _ _ h => funext fun i => (cancel_epi f).1 (congrFun h i)⟩⟩
  have := Δ.preservesHomology_of_preservesEpis_and_kernels; have := Δ.preservesFiniteColimits_of_preservesHomology
  have := L.Φ.preservesFiniteLimits_of_preservesHomology; have := comp_preservesFiniteLimits Δ L.Φ
  have := L.Φ.preservesFiniteColimits_of_preservesHomology; have := comp_preservesFiniteColimits Δ L.Φ
  let T := GrMod.mapCoefficientsFunctor 𝒜 (Δ ⋙ L.Φ)
  obtain ⟨K, m, sat⟩ : ∃ K, Models 𝔸 K E ∧ ∀ a, 𝔸.Saturated ((T.mapHomologicalComplex _).obj K) a :=
    have i K := (𝔸.loc L.S).prop_iff_of_iso (T.mapDerivedCategoryFactors.app K)
    ⟨_, ⟨⟨E.obj.complexIso ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app _))⟩, 𝔸.saturated_cech _⟩, 𝔸.saturated_of_loc ((i _).1
      (𝔸.cech_induction ((𝔸.loc L.S).inverseImage T.mapDerivedCategory) (fun k _ c => (i _).2 (𝔸.loc_of_inverts (𝔸.form k) (fun _ t => t k) fun n a b e =>
        have := c n a b e; (Δ ⋙ L.Φ).map_isIso _)) _))⟩
  obtain ⟨u, e⟩ := Classical.skolem.1 m.rows
  have len j a : elen ((T.obj (K.homology j)).obj a) = elen ((K.homology j).obj a) := L.len _ _ (u j a) tendsto_const_nhds
  have fin : isFin _ ((𝔸.Q _).obj ((T.mapHomologicalComplex _).obj K)) := Grand.GradedComplexes.isFin_of_homologyLength_lt_top fun n _ => lt_of_eq_of_lt (congrArg _ (funext fun j =>
    (Transport.homologyLength_of_saturated (sat _) j).trans (((objectLength_congr ((GrMod.eval _ _ _).mapIso ((K.sc j).mapHomologyIso T))).trans (len j _)).trans
      ((Large.cohomologyLength_congr₂ m.1.some ..).trans (Transport.homologyLength_of_saturated (m.2 _) j)).symm))) (Large.esum_cohomologyLength_lt_top E.2 (n • 𝔸.h))
  refine ⟨⟨_, fin⟩, fun j => ?_⟩
  obtain ⟨v, ⟨e'⟩⟩ := Models.rows (X := ⟨_, fin⟩) ⟨⟨.refl _⟩, sat⟩ j
  let N := toSpaces.obj ⟨T.obj (K.homology j), fun a => (len j a).trans_ne (u j a)⟩
  let φ : N ⟶ (toSpaces.obj ⟨_, u j⟩).map L.J := ⟨fun _ => ObjectProperty.homMk ((Δ ⋙ L.Φ ⋙ toQuot _).map ((Transport.Frame.toPoints R).app _)),
    fun _ _ _ => ObjectProperty.hom_ext _ ((Functor.whiskerRight (Transport.Frame.toPoints R) (Δ ⋙ L.Φ ⋙ toQuot _)).naturality _)⟩
  have : IsIso φ := (GrMod.isIso_iff _).2 fun a => isoError_eq_zero_iff.1 <| by
    let p := (Transport.Frame.toPoints R).app ((K.homology j).obj a)
    have k := Transport.Frame.elen_kernel_add_erank p
    rw [show elen (kernel p) = 0 from ((ObjectProperty.SerreClassLocalization.isIso_map_iff (toQuot R) (BigLength.null R) p).1 inferInstance).1, zero_add] at k
    rw [isoError_eq, Language.Thick.rank_eq_erank (φ.app a) (L.Φ.map (Δ.map p)) (.refl _), L.erank_map (Δ.map p) (u j a) (.of_forall fun _ => k), two_mul, sub_eq_zero]
    exact congrArg₂ _ (congrArg ENNReal.toReal (len j a)) (L.len_obj _)
  exact ⟨e' ≪≫ toSpaces.mapIso (Y := ⟨T.obj (K.homology j), fun a => (len j a).trans_ne (u j a)⟩) (ObjectProperty.isoMk _ ((K.sc j).mapHomologyIso T)) ≪≫ asIso φ ≪≫ (GrMod.mapCoefficientsFunctor 𝒜 L.J).mapIso (e j).some.symm⟩

@[irreducible] def copy (E : 𝔸.Mod R) : 𝔸.Mod L.S := (L.exists_copy E).choose

def cohCopy (E : 𝔸.Mod R) (j) : coh j (L.copy E) ≅ (coh j E).map L.J := Nonempty.some (by unfold copy; exact (L.exists_copy E).choose_spec j)

variable (E : 𝔸.Mod R)
open Transport

@[simp] theorem len_copy (j a) : RamanujanBound.len ((coh j (L.copy E)).obj a) = RamanujanBound.len ((coh j E).obj a) := (len_congr ((GrMod.eval _ _ a).mapIso (L.cohCopy E j))).trans (L.len_obj _)

@[simp] theorem rank_copy (j a b x) : rank ((coh j (L.copy E)).act a b x) = rank ((coh j E).act a b x) :=
  (rank_congr ((GrMod.eval _ _ a).mapIso (L.cohCopy E j)) ((GrMod.eval _ _ b).mapIso (L.cohCopy E j)) ((L.cohCopy E j).hom.comm ..).symm).trans (L.rank_map _)

@[simp] theorem row_copy (a) : Tests.Mods.row (L.copy E) a = Tests.Mods.row E a := (hasSum_row _ a).unique (by simpa only [len_copy] using hasSum_row E a)

@[simp] theorem irreg_copy (a) : Frame.irreg (L.copy E) a = Frame.irreg E a := by simp only [Frame.irreg, row_copy, len_copy]

@[simp] theorem chi_copy : (L.copy E).obj.chi = E.obj.chi := funext fun a =>
  let ⟨_, u, v⟩ := ((Frame.chi_eq_sum (L.copy E) a).and (Frame.chi_eq_sum E a)).exists; by simp only [u, v, len_copy]

@[simp] theorem loss_copy (h g s) : loss h g s (L.copy E) = loss h g s E := by
  simp only [loss_eq_sum]
  exact Finset.sum_congr rfl fun _ _ => (hasSum_lossAt ..).unique (by simpa only [isoError_eq, len_copy, rank_copy] using hasSum_lossAt _ _ s E)

end Power

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {a b : Deg H}

instance wide_isWhole : X.self.wide.IsWhole := ⟨rfl⟩

variable (R X H) in
structure SecMod where
  obj : Deg H → Spaces R
  act (a b : Deg H) : X.self.Fn → (obj a ⟶ obj b)
  one (a : Deg H) : act a a 1 = 𝟙 _
  add {a b : Deg H} {s t} : s ∈ secs X ↑(b - a) → t ∈ secs X ↑(b - a) → act a b (s + t) = act a b s + act a b t
  mul {a b c : Deg H} {s t} : s ∈ secs X ↑(b - a) → t ∈ secs X ↑(c - b) → act a c (t * s) = act a b s ≫ act b c t

namespace SecMod
set_option backward.isDefEq.respectTransparency false
variable (M : SecMod R X H)

abbrev ground : GrMod (X.self.all.deg H) (Spaces R) := .mk' M.obj (fun a b x _ => M.act a b (X.self.fn (X.self.all.value x)))
  (fun _ _ _ _ p q => by rw [RingHom.map_add, RingHom.map_add, M.add (PartialClassEmbedding.fn_mem (value_mem p)) (PartialClassEmbedding.fn_mem (value_mem q))])
  (fun _ _ => by rw [RingHom.map_one, RingHom.map_one, M.one])
  fun _ _ _ _ _ p q _ => by rw [RingHom.map_mul, RingHom.map_mul, M.mul (PartialClassEmbedding.fn_mem (value_mem p)) (PartialClassEmbedding.fn_mem (value_mem q))]

variable {U : Ultrafilter (X.self.flat.Fn → X.self.Fn)} (h : IsRetraction X U) (L : Power R U)

abbrev sharp : GrMod (X.self.wide.deg H) (Spaces L.S) := .mk' (L.obj <| M.obj ·) (fun a b x _ => L.lift fun r => M.act a b (r (X.self.wide.value x)))
  (fun _ _ x y p q => .trans (L.lift_congr <| by
    filter_upwards [h.mem (value_mem p), h.mem (value_mem q), h.add (X.self.wide.value x) (X.self.wide.value y)] with r u v e
    rw [RingHom.map_add, e]; exact M.add u v) (L.lift.map_add ..))
  (fun a _ => .trans (L.lift_congr ((h.back 1).mono fun r e => by rw [RingHom.map_one, ← map_one (termwise X), e, M.one])) (L.J.map_id _))
  fun _ _ _ x y p q _ => .trans (L.lift_congr <| by
    filter_upwards [h.mem (value_mem p), h.mem (value_mem q), h.mul (X.self.wide.value y) (X.self.wide.value x)] with r u v e
    rw [RingHom.map_mul, e]; exact M.mul u v) (L.lift_comp ..).symm

theorem sharp_act {x s} (m : x ∈ X.self.wide.deg H (b - a)) (e : X.self.wide.value x = termwise X s) : (M.sharp h L).act a b x = L.J.map (M.act a b s) :=
  (GrMod.mk'_act m).trans (L.lift_congr ((h.back s).mono fun _ k => by rw [e, k]))

def groundIso : (PartialClassEmbedding.termMap X H).res (M.sharp h L) ≅ M.ground.map L.J := Axes.Hom.isoMk' (fun _ => .refl _) fun a b x m => by
  obtain ⟨s, n, rfl⟩ := exists_of m
  refine (Category.comp_id _).trans (((PartialClassEmbedding.termMap X H).res_act _ n).trans ((M.sharp_act h L (of_mem ..) (value_of (F := X.self.wide) (PartialClassEmbedding.fn_mem n))).trans ?_))
  exact ((Category.id_comp _).trans (congrArg L.J.map ((GrMod.mk'_act m).trans (by rw [value_of n])))).symm

end SecMod
end FormsAsCovers.Summit.Far.Line
