import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerLift.Descent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Selmer.StalkDefs
noncomputable section
namespace ArtinSoluble.L.Rep.SelmerComparison
open ArtinSoluble.R R.Setting R.Bounds LinearMap TensorProduct Function
variable {ℭ B G ι E E' : Type} [CommRing ℭ] [CommRing B] [Algebra ℭ B] [Group G] [Preorder ι]
  [AddCommGroup E] [Module ℭ E] [Module B E] [IsScalarTower ℭ B E] [AddCommGroup E'] [Module ℭ E'] [Module B E'] [IsScalarTower ℭ B E']

section
variable (η : G →* Bˣ) (M : R.Sys ℭ G ι) {N : R.Sys ℭ G ι} {T : Dir ι} {L : ι} (g : G)

variable (ℭ E) in
def sc : E →ₗ[ℭ] E := (lsmul B E (η g)).restrictScalars ℭ

def twistedTensorAction : M.obj L ⊗[ℭ] E →ₗ[ℭ] M.obj L ⊗[ℭ] E := map (M.ρ L g) (sc ℭ E η g)

@[simp] theorem twistedTensorAction_tmul (x : M.obj L) (e : E) : twistedTensorAction η M g (x ⊗ₜ e) = M.ρ L g x ⊗ₜ ((η g : B) • e) := rfl

abbrev co {P : Type} [AddCommGroup P] [Module ℭ P] (φ : E →ₗ[B] E') : P ⊗[ℭ] E →ₗ[ℭ] P ⊗[ℭ] E' := (φ.restrictScalars ℭ).lTensor P

theorem twistedTensorAction_co (φ : E →ₗ[B] E') (x : M.obj L ⊗[ℭ] E) : twistedTensorAction η M g (co φ x) = co φ (twistedTensorAction η M g x) := by
  induction x <;> simp [*]

theorem twistedTensorAction_mul (h) (x : M.obj L ⊗[ℭ] E) : twistedTensorAction η M (g * h) x = twistedTensorAction η M g (twistedTensorAction η M h x) := by
  induction x <;> simp [mul_smul, *]

theorem app_twistedTensorAction (f : M.Hom N) (x : M.obj L ⊗[ℭ] E) : (f.app L).rTensor E (twistedTensorAction η M g x) = twistedTensorAction η N g ((f.app L).rTensor E x) := by
  induction x <;> simp [f.app_ρ, *]

def twistedLimitAction : (M.tensor E).lim T →ₗ[ℭ] (M.tensor E).lim T := (coeff M (sc ℭ E η g)).lim T ∘ₗ (M.tensor E).limρ T g

theorem lact_of_eq_twistedTensorAction (hL : L ∈ T.set) (x) : twistedLimitAction η M g ((M.tensor E).of T L x) = (M.tensor E).of T L (twistedTensorAction η M g x) := by
  rw [twistedLimitAction, LinearMap.comp_apply, R.Sys.limρ_of _ hL, coeff_of hL]
  exact congrArg _ congr($(lTensor_comp_rTensor (f := M.ρ L g) (g := sc ℭ E η g)) x)

theorem lact_mul_apply (h) (x : (M.tensor E).lim T) : twistedLimitAction η M (g * h) x = twistedLimitAction η M g (twistedLimitAction η M h x) :=
  R.Sys.lim_induction x fun L hL x => by simp only [lact_of_eq_twistedTensorAction _ _ _ hL, twistedTensorAction_mul]

theorem lact_coeff_lim_comm (φ : E →ₗ[B] E') (x : (M.tensor E).lim T) :
    twistedLimitAction η M g ((coeff M (φ.restrictScalars ℭ)).lim T x) = (coeff M (φ.restrictScalars ℭ)).lim T (twistedLimitAction η M g x) :=
  R.Sys.lim_induction x fun L hL x => by simp only [lact_of_eq_twistedTensorAction _ _ _ hL, coeff_of hL, twistedTensorAction_co]

theorem tensor_lim_lact_comm (f : M.Hom N) (x) : (f.tensor E).lim T (twistedLimitAction η M g x) = twistedLimitAction η N g ((f.tensor E).lim T x) := by
  simp only [twistedLimitAction, LinearMap.comp_apply, coeff_lim, R.Sys.Hom.lim_ρ]

theorem lact_eq_lim_action_of_char_eq_one (h : η g = 1) (x) : twistedLimitAction η M g x = (M.tensor E).limρ T g x := by
  have : sc ℭ E η g = .id := by ext; simp [sc, h]
  rw [twistedLimitAction, LinearMap.comp_apply, this]
  exact R.Sys.lim_induction ((M.tensor E).limρ T g x) fun L hL x => by rw [coeff_of hL, lTensor_id_apply]

variable (X : Cplx ℭ G ι) {Y : Cplx ℭ G ι}
structure IsTw (x : X.C1.obj L ⊗[ℭ] E) (y : G → X.C0.obj L ⊗[ℭ] E) : Prop where
  cyc : (X.d1.app L).rTensor E x = 0
  d : ∀ g, (X.d0.app L).rTensor E (y g) = twistedTensorAction η X.C1 g x - x
  mul : ∀ g h, y (g * h) = y g + twistedTensorAction η X.C0 g (y h)

variable {X} in
def VanishesInLocalization (loc : X.Hom Y) (x : X.C1.obj L ⊗[ℭ] E) (y : G → X.C0.obj L ⊗[ℭ] E) : Prop :=
  ∃ b, (Y.d0.app L).rTensor E b = (loc.f1.app L).rTensor E x ∧ ∀ g, (loc.f0.app L).rTensor E (y g) = twistedTensorAction η Y.C0 g b - b

theorem kerι_map (f : E →ₗ[ℭ] E') (v : (X.tensor E).V T) :
    (X.d0.tensor E').kerι.lim T ((X.fn T).map f v) = (coeff X.C0 f).lim T ((X.d0.tensor E).kerι.lim T v) :=
  R.Sys.lim_induction v fun _ hL x => (congrArg _ (X.coefficientMapLimitH0_of f hL x)).trans <| ((X.d0.tensor E').kerι_of hL _).trans <|
    (coeff_of hL X.C0 f x.1).symm.trans (congrArg _ ((X.d0.tensor E).kerι_of hL x).symm)
end

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {n : ℕ} {X Y : Cplx ℭ D.GK (D.Adm n)} {T : Dir (D.Adm n)} {𝔫 : Ideal ℭ}
  {V : MatRep D.GK (ZMod p) ℭ} (rep : X.Represents T 𝔫 V) (k : R.Lift.Nil 𝔫 E) (k' : R.Lift.Nil 𝔫 E') (η : D.GK →* Bˣ) {L : D.Adm n}

def emb : (ZMod p → E) →ₗ[ℭ] (X.C0.tensor E).lim T := (X.d0.tensor E).kerι.lim T ∘ₗ (rep.iso k).toLinearMap

theorem emb_inj : Injective (emb rep k) := (X.d0.tensor E).kerι_injective.comp (rep.iso k).injective

theorem emb_exact (a) : (X.d0.tensor E).lim T a = 0 ↔ ∃ v, emb rep k v = a :=
  ((X.d0.tensor E).kerι_exact a).trans (rep.iso k).surjective.exists

theorem emb_map (f : E →ₗ[ℭ] E') (v) : emb rep k' (f ∘ v) = (coeff X.C0 f).lim T (emb rep k v) :=
  (congrArg ((X.d0.tensor E').kerι.lim T) (rep.nat k k' f v).symm).trans (kerι_map X f _)

theorem iso_act (g v) : rep.iso k (((V.base B).twist η).tensor E g v) = (X.fn T).map (sc ℭ E η g) ((X.tensor E).ρV T g (rep.iso k v)) := by
  rw [rep.act, rep.nat k k]
  congr 1
  ext i
  simp [mvec, sc, R.Lift.matAct, MatRep.base, mul_smul, smul_comm (η g : B) (V g i _)]

theorem kerι_act (Y : Cplx ℭ D.GK (D.Adm n)) (g v) : (Y.d0.tensor E).kerι.lim T ((Y.fn T).map (sc ℭ E η g) ((Y.tensor E).ρV T g v)) =
    twistedLimitAction η Y.C0 g ((Y.d0.tensor E).kerι.lim T v) :=
  (kerι_map Y _ _).trans (congrArg _ ((Y.d0.tensor E).kerι.lim_ρ g v))

theorem emb_act (g v) : emb rep k (((V.base B).twist η).tensor E g v) = twistedLimitAction η X.C0 g (emb rep k v) :=
  (congrArg ((X.d0.tensor E).kerι.lim T) (iso_act rep k η g v)).trans (kerι_act η X g _)

def IsEdge (x : X.C1.obj L ⊗[ℭ] E) (y : D.GK → X.C0.obj L ⊗[ℭ] E) (h : D.GK → ZMod p → E) : Prop :=
  ∃ a, (X.d0.tensor E).lim T a = (X.C1.tensor E).of T L x ∧
    ∀ g, emb rep k (h g) = twistedLimitAction η X.C0 g a - a - (X.C0.tensor E).of T L (y g)

variable {η} {x : X.C1.obj L ⊗[ℭ] E} {y : D.GK → X.C0.obj L ⊗[ℭ] E} {h : D.GK → ZMod p → E} (all : ∀ L, L ∈ T.set)

include all in
theorem exists_prim {T' : Dir (D.Adm n)} (ac : (X.tensor E).Acyclic T') (hL : L ∈ T'.set) (hx : (X.d1.app L).rTensor E x = 0) :
    ∃ N ∈ T'.set, ∃ a, (X.d0.tensor E).lim T ((X.C0.tensor E).of T N a) = (X.C1.tensor E).of T L x :=
  let ⟨N, hN, l, a, e⟩ := ac L hL x hx
  ⟨N, hN, a, ((X.d0.tensor E).lim_of (all N) a).trans ((congrArg _ e).trans ((X.C1.tensor E).of_res (all _) (all _) l x))⟩

include all in
theorem IsTw.exists_edge (t : IsTw η X x y) (ac : (X.tensor E).Acyclic T) :
    ∃ h, IsEdge rep k η x y h ∧ ∀ g g', h (g * g') = h g + ((V.base B).twist η).tensor E g (h g') := by
  obtain ⟨N, -, a, ha⟩ := exists_prim all ac (all L) t.cyc
  generalize (X.C0.tensor E).of T N a = a at ha
  choose h hh using fun g => (emb_exact rep k (twistedLimitAction η X.C0 g a - a - (X.C0.tensor E).of T L (y g))).1 (by
    rw [map_sub, map_sub, tensor_lim_lact_comm, ha, lact_of_eq_twistedTensorAction _ _ _ (all L), R.Sys.Hom.lim_of _ (all L), ← map_sub, ← t.d]; exact sub_self _)
  refine ⟨h, ⟨a, ha, hh⟩, fun g g' => emb_inj rep k ?_⟩
  simp only [map_add, emb_act, hh, t.mul, lact_mul_apply, map_sub, lact_of_eq_twistedTensorAction _ _ _ (all L)]
  abel

namespace IsEdge
variable {rep k} (e : IsEdge rep k η x y h)
include e

theorem map (hL : L ∈ T.set) (φ : E →ₗ[B] E') : IsEdge rep k' η (co φ x) (fun g => co φ (y g)) fun g i => φ (h g i) := by
  obtain ⟨a, ha, hh⟩ := e
  refine ⟨(coeff X.C0 (φ.restrictScalars ℭ)).lim T a, by rw [coeff_lim, ha, coeff_of hL], fun g => ?_⟩
  refine (emb_map rep k k' (φ.restrictScalars ℭ) (h g)).trans ?_
  rw [hh, map_sub, map_sub, lact_coeff_lim_comm, coeff_of hL]

include all
theorem trivialOn {loc : X.Hom Y} {Z J} (r : Local.Retractions Z 𝔫 J (R.Main.act X T) (R.Main.act Y T) (loc.fn T))
    (kJ : R.Lift.Kills J E) (d : VanishesInLocalization η loc x y) : h ∈ ArtinSoluble.trivialOn (((V.base B).twist η).tensor E) Z := fun v hv => by
  obtain ⟨a, ha, hh⟩ := e
  obtain ⟨b, b1, b2⟩ := d
  have c (a) : (Y.d0.tensor E).lim T ((loc.f0.tensor E).lim T a) = (loc.f1.tensor E).lim T ((X.d0.tensor E).lim T a) :=
    R.Sys.lim_induction a fun L hL x => by
      iterate 4 rw [R.Sys.Hom.lim_of _ hL]
      exact congrArg _ ((loc.tensor E).comm0 x)
  have c' (w : (X.tensor E).V T) : (Y.d0.tensor E).kerι.lim T ((loc.fn T).app E w) = (loc.f0.tensor E).lim T ((X.d0.tensor E).kerι.lim T w) :=
    R.Sys.lim_induction w fun L hL x => (congrArg _ ((loc.tensor E).z0.lim_of hL x)).trans <| ((Y.d0.tensor E).kerι_of hL _).trans <|
      ((loc.f0.tensor E).lim_of hL x.1).symm.trans (congrArg _ ((X.d0.tensor E).kerι_of hL x).symm)
  obtain ⟨m : (Y.fn T).obj E, hm⟩ := ((Y.d0.tensor E).kerι_exact ((loc.f0.tensor E).lim T a - (Y.C0.tensor E).of T L b)).1 (by
    rw [map_sub, c, ha, R.Sys.Hom.lim_of _ (all L), R.Sys.Hom.lim_of _ (all L), sub_eq_zero]; exact congrArg _ b1.symm)
  obtain ⟨w, hw⟩ := (rep.iso k).surjective (r.r E v m)
  refine ⟨w, fun g (hg : (g : 𝔾 p) • v = v) => (rep.iso k).injective ?_⟩
  have key : (loc.fn T).app E (rep.iso k (h g)) = (Y.fn T).map (sc ℭ E η g) ((Y.tensor E).ρV T g m) - m :=
    (Y.d0.tensor E).kerι_injective <| (c' _).trans <| (congrArg _ (hh g)).trans <| by
      rw [map_sub, map_sub, map_sub, kerι_act, hm, map_sub, tensor_lim_lact_comm, lact_of_eq_twistedTensorAction _ _ _ (all L), R.Sys.Hom.lim_of _ (all L),
        show (loc.f0.tensor E).app L (y g) = _ from b2 g, map_sub]
      abel
  have := r.equiv kJ v hv g m
  rw [hg] at this
  rw [← r.retract kJ v hv (rep.iso k (h g)), key, map_sub, map_sub, iso_act, hw, r.nat kJ kJ v hv]
  exact congrArg (fun z => (X.fn T).map _ z - _) this

variable (hη : ∀ g ∈ L.L.sub, η g = 1) (hy : ∀ g ∈ L.L.sub, y g = 0)
include hη hy

theorem isCob {N} (l : L ≤ N) (d : Desc (X.tensor E) T N.L.sub N) (hx : (X.d1.app L).rTensor E x = 0)
    (c : h ∈ range (cobd (((V.base B).twist η).tensor E))) : IsCob X N ((X.C1.res l).rTensor E x) := by
  obtain ⟨a, ha, hh⟩ := e
  obtain ⟨v, rfl⟩ := c
  refine (d ((X.C1.tensor E).res l x) (a - emb rep k v) (((X.d1.tensor E).app_res l x).trans ((congrArg _ hx).trans (map_zero _)))
    ?_ fun g hg => (lact_eq_lim_action_of_char_eq_one η X.C0 g (hη g (l hg)) _).symm.trans ?_).imp fun _ h => h.1
  · change (X.d0.tensor E).lim T _ = (X.C1.tensor E).of T N _
    rw [map_sub, ha, (emb_exact rep k _).2 ⟨v, rfl⟩, sub_zero, R.Sys.of_res _ (all _) (all _)]
  · have := hh g
    rw [hy g (l hg), map_zero, sub_zero, cobd_apply, map_sub, emb_act] at this
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub, this]

variable (fix : ∀ N : D.Adm n, ∀ g ∈ N.L.sub, ∀ x, X.C0.ρ N g x = x)
include fix

omit e hy in
theorem fixes {N : D.Adm n} {g} (h1 : g ∈ L.L.sub) (h2 : g ∈ N.L.sub) (a : X.C0.obj N ⊗[ℭ] E) :
    twistedLimitAction η X.C0 g ((X.C0.tensor E).of T N a) = (X.C0.tensor E).of T N a := by
  rw [lact_of_eq_twistedTensorAction _ _ _ (all N)]
  congr 1
  induction a with
  | zero => exact map_zero _
  | tmul a b => simp [hη g h1, fix N g h2]
  | add a b i j => rw [map_add, i, j]

theorem exists_layer : ∃ N : D.Layer, ∀ g ∈ N.sub, h g = 0 := by
  obtain ⟨a, -, hh⟩ := e
  obtain ⟨N, -, l, a, rfl⟩ := (X.C0.tensor E).exists_of_ge (all L) a
  exact ⟨N.L, fun g hg => emb_inj rep k (by
    rw [hh, fixes all hη fix (l hg) hg, hy g (l hg), map_zero, map_zero, sub_self, sub_self])⟩

theorem eq_zero {T' : Dir (D.Adm n)} (ac : (X.tensor E).Acyclic T') (hL : L ∈ T'.set) (hx : (X.d1.app L).rTensor E x = 0)
    {g} (hg : ∀ N ∈ T'.set, g ∈ N.L.sub) (hV : V g = 1) : h g = 0 := by
  obtain ⟨a, ha, hh⟩ := e
  obtain ⟨N, hN, b, hb⟩ := exists_prim all ac hL hx
  obtain ⟨v, hv⟩ := (emb_exact rep k (a - (X.C0.tensor E).of T N b)).1 (by rw [map_sub, ha, hb, sub_self])
  have : ((V.base B).twist η).tensor E g v = v := by simp [MatRep.base, hV, hη g (hg L hL), matVec_one]
  apply emb_inj rep k
  rw [hh, ← eq_sub_iff_add_eq.1 hv, map_add, ← emb_act, this, fixes all hη fix (hg L hL) (hg N hN), hy g (hg L hL),
    map_zero, map_zero, sub_self, sub_self]
end IsEdge

end ArtinSoluble.L.Rep.SelmerComparison
