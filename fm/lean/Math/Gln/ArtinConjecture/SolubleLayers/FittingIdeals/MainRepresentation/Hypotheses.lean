import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.Symbol
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.ContinuousLifts
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Frame
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Representability.DirectedSets
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.ExactFunctors

namespace ArtinSoluble.R.Main

open TensorProduct LinearMap Lift

variable {p : ℕ} [Fact p.Prime] {D : Setting p} [D.Strict] {A : Type} [CommRing A] {𝔫 : Ideal A} {n m : ℕ} {lam : ℤ_[p]ˣ}

section Limit

variable {G ι Ω W : Type} [Group G] [Preorder ι] [MulAction G Ω] [AddCommGroup W] [Module A W]
  {X Y : Cplx A G ι} {T : Dir ι}

open Classical in
noncomputable def cls (Y : Cplx A G ι) (T : Dir ι) (L : ι) (y : Y.C0.obj L) : Y.V T :=
  if h : Y.d0.app L y = 0 then Y.d0.ker.of T L ⟨y, h⟩ else 0

theorem cls_eq {L : ι} (y : Y.d0.ker.obj L) : cls Y T L y.1 = Y.d0.ker.of T L y := dif_pos y.2

variable (loc : X.Hom Y) {Z : Set Ω} {π : Representation A G W} (all : ∀ L, L ∈ T.set) (e : W ≃ₗ[A] X.V T)
  (he : ∀ g x, X.ρV T g (e x) = e (π g x)) (r : Ω → Y.V T →ₗ[A] X.V T)
  (hr : ∀ v ∈ Z, ∀ x, r v (loc.z0.lim T x) = x) (hg : ∀ v ∈ Z, ∀ g y, r (g • v) (Y.ρV T g y) = X.ρV T g (r v y))

noncomputable def Values.ofLim : Values loc Z π where
  r L y v := e.symm (r v (cls Y T L y))
  sub {L y y'} h h' v _ := by
    rw [← map_sub, ← map_sub, cls_eq ⟨y, h⟩, cls_eq ⟨y', h'⟩, ← map_sub, ← cls_eq]; rfl
  res {L L' y} l h v _ := by
    rw [cls_eq ⟨y, h⟩, ← Y.d0.ker.of_res (all L) (all L') l, ← cls_eq]; rfl
  equiv {L y} g h v hv := by
    rw [e.symm_apply_eq, ← he, e.apply_symm_apply, ← hg v hv, cls_eq ⟨y, h⟩, Y.d0.ker.limρ_of (all L), ← cls_eq]; rfl
  const {L x} h v hv v' hv' := by
    have : cls Y T L (loc.f0.app L x) = _ := (cls_eq (loc.z0.app L ⟨x, h⟩)).trans (loc.z0.lim_of (all L) _).symm
    rw [this, hr v hv, hr v' hv']

theorem Values.ofLim_inj (inj : ∀ y, (∀ v ∈ Z, r v y = 0) → y = 0) : (Values.ofLim loc all e he r hr hg).Inj := by
  intro L y hy hc
  obtain ⟨a, ha⟩ : ∃ a, ∀ v ∈ Z, r v (cls Y T L y) = a := by
    rcases Z.eq_empty_or_nonempty with h | ⟨v', hv'⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨_, fun v hv => e.symm.injective (hc v hv v' hv')⟩
  have h1 := sub_eq_zero.1 (inj (loc.z0.lim T a - cls Y T L y) fun v hv => by rw [map_sub, ha v hv, hr v hv, sub_self])
  obtain ⟨L', -, l, x, rfl⟩ := X.d0.ker.exists_of_ge (all L) a
  rw [loc.z0.lim_of (all L'), cls_eq ⟨y, hy⟩, ← Y.d0.ker.of_res (all L) (all L') l, Y.d0.ker.of_eq_of (all L')] at h1
  obtain ⟨N, -, l', h⟩ := h1
  rw [← loc.z0.app_res, Y.d0.ker.res_res] at h
  exact ⟨N, l.trans l', _, (X.d0.ker.res l' x).2, congrArg Subtype.val h⟩

end Limit

noncomputable abbrev act (X : Cplx A D.GK (D.Adm n)) (T : Dir (D.Adm n)) : Local.Act D.K.toSubgroup (X.fn T) :=
  ⟨fun E _ _ => (X.tensor E).ρV T, X.coefficientMapLimitH0_action T⟩

structure Input (C : Pair (D.frame n lam) 𝔫) (V : MatRep D.GK (ZMod p) A) where
  isLift : IsLift D 𝔫 V
  T : Dir (D.Adm n)
  all : ∀ L, L ∈ T.set
  rep : C.X.Represents T 𝔫 V
  acyclic : ∀ (E : Type) [AddCommGroup E] [Module A E], Nil 𝔫 E → (C.X.tensor E).Acyclic T
  forbid : ∀ w ∉ D.pR, ∀ L : D.Adm n, w.Unram D.K L.L.U → ∃ T : Dir (D.Adm n), L ∈ T.set ∧
    (∀ N ∈ T.set, w.Unram D.K N.L.U) ∧ ∀ (E : Type) [AddCommGroup E] [Module A E], Nil 𝔫 E → (C.X.tensor E).Acyclic T
  retr : ∀ t m, Local.Retractions (D.strictAt t) 𝔫 (𝔫 ^ (m + 1)) (act C.X T) (act (C.Y t) T) ((C.loc t).fn T)

namespace Input

variable {C : Pair (D.frame n lam) 𝔫} {V : MatRep D.GK (ZMod p) A} (I : Input C V) (t : Bool)
  {E E' : Type} [AddCommGroup E] [Module A E] [AddCommGroup E'] [Module A E']

theorem nil_of (k : Kills (𝔫 ^ m) E) : Nil 𝔫 E := ⟨m, k⟩

noncomputable def val (k : Kills (𝔫 ^ (m + 1)) E) : Values ((C.loc t).tensor E) (D.strictAt t) (V.tensor E) :=
  .ofLim _ I.all (I.rep.iso (nil_of k)) (I.rep.act (nil_of k)) ((I.retr t m).r E) ((I.retr t m).retract k)
    ((I.retr t m).equiv k)

theorem val_inj (k : Kills (𝔫 ^ (m + 1)) (A ⧸ 𝔫)) : (I.val t k).Inj :=
  Values.ofLim_inj _ _ _ _ _ _ _ (I.retr t m).inj

theorem iso_val (k : Kills (𝔫 ^ (m + 1)) E) (L y v) :
    I.rep.iso (nil_of k) ((I.val t k).r L y v) = (I.retr t m).r E v (cls ((C.Y t).tensor E) I.T L y) :=
  LinearEquiv.apply_symm_apply _ _

theorem val_nat (k : Kills (𝔫 ^ (m + 1)) E) (k' : Kills (𝔫 ^ (m + 1)) E') (φ : E →ₗ[A] E') {L y v}
    (hy : ((C.Y t).tensor E).d0.app L y = 0) (hv : v ∈ (D.strictAt t)) :
    (I.val t k').r L (φ.lTensor _ y) v = φ ∘ (I.val t k).r L y v := by
  apply (I.rep.iso (nil_of k')).injective
  rw [← I.rep.nat (nil_of k), iso_val, iso_val, ← (I.retr t m).nat k k' v hv, cls_eq (Y := (C.Y t).tensor E) ⟨y, hy⟩]
  exact congrArg _ ((cls_eq (((C.Y t).coefficientMapH0 φ).app L ⟨y, hy⟩)).trans ((C.Y t).coefficientMapLimitH0_of φ (I.all L) _).symm)

end Input

end ArtinSoluble.R.Main
