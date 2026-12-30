import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.LimitForms.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ThetaDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Main
noncomputable section
namespace ArtinSoluble.L.Fix.LimitFormRealisation
open Fam (Forms Values)
open Polynomial Filter Topology

section
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {V : Values B W} {K : LimitField p}
  {Λ Λ' : Type} [CommRing Λ] [CA.IsCNL Λ] [CommRing Λ'] [CA.IsCNL Λ'] (e : Λ ≃+* Λ')

local instance isLocalHom_toRingHom : IsLocalHom e.toRingHom := ⟨fun _ => (isUnit_map_iff e _).1⟩

theorem pt_iff (x : Λ' →+* Ultra ℂ_[p]) (P : Fam.Coef p → Prop) :
    (∃ y : Fam.Pt p Λ, y.x = x.comp e.toRingHom ∧ P y.C) ↔ ∃ y : Fam.Pt p Λ', y.x = x ∧ P y.C :=
  ⟨fun ⟨y, h, k⟩ => ⟨⟨y.C, y.f.comp e.symm.toRingHom⟩, RingHom.ext fun a => (DFunLike.congr_fun h _).trans (by simp), k⟩,
    fun ⟨y, h, k⟩ => ⟨⟨y.C, y.f.comp e.toRingHom⟩, h ▸ rfl, k⟩⟩

def carry (Y : Forms B W K Λ) : Forms B W K Λ' where
  pts := {x | x.comp e.toRingHom ∈ Y.pts}
  dense a h := e.symm.map_eq_zero_iff.1 (Y.dense _ fun x hx => h (x.comp e.symm.toRingHom) (by simpa [RingHom.comp_assoc] using hx))
  π x := Y.π (x.comp e.toRingHom)
  S₀ := Y.S₀
  lim x hx := (pt_iff e x _).1 (Y.lim _ hx)

theorem lift_const {k : Subgroup GQ} (hG : Z.IsFieldSeq K.toSubgroup fun _ => k) (hK : ∀ g ∈ K, toAbsoluteGalois p g ∈ k) {ν : Fam.Ch K} (fin : IsOfFinOrder ν) {U} (hU : U ∈ 𝓝 (1 : GQ))
    (one : ∀ g : K.toSubgroup, toAbsoluteGalois p g ∈ U → ν g = 1) {ν'} (h : Fam.IsLift B ν ν' 0) : ∀ᶠ m in NatHyperfilter, ∀ g : K.toSubgroup, ν' m (toAbsoluteGalois p g) = ν g := by
  refine (Z.los_eventually_forall (Q := fun _ _ => True) (P := fun m (g : K.toSubgroup) => ν' m (toAbsoluteGalois p g) = ν g) fun s _ => ?_).mono fun _ h g => h g trivial
  have m := (hG fun m => toAbsoluteGalois p (s m)).2 (.of_forall fun m => hK _ (s m).2)
  have l : Tendsto (fun m => toAbsoluteGalois p (s m)) NatHyperfilter (𝓝 (toAbsoluteGalois p (⟨_, m⟩ : K.toSubgroup))) := by rw [toAbsGaloisRat_ofSeq]; exact ((hyperfilter ℕ).map _).le_nhds_lim
  have l' := h.lim _ m
  generalize (⟨_, m⟩ : K.toSubgroup) = g at l l'
  obtain ⟨n, n0, pow⟩ := h.pow
  obtain ⟨r, r0, e⟩ := fin.exists_pow_eq_one
  have f := ((nthRootsFinset (n * r) (1 : ℂ_[p])).finite_toSet.diff (t := {(ν g).1})).isClosed.compl_mem_nhds fun h => h.2 rfl
  filter_upwards [pow _ hG, l' f, (tendsto_div_nhds_one_iff.2 l) hU] with m a b c
  rw [div_eq_one.1 ((map_div ν (s m) g).symm.trans (one _ (by rwa [Subgroup.coe_div, _root_.map_div])))]
  refine by_contra fun ne => b ⟨(mem_nthRootsFinset (Nat.mul_pos n0 r0) _).2 ?_, ne⟩
  rw [pow_mul, a _ (hK _ (s m).2), pow_right_comm, ← Units.val_pow_eq_pow_val, ← ContinuousMonoidHom.pow_apply, e]; exact one_pow _
end

attribute [local instance] isLocalHom_toRingHom
variable {J : ArtinGalois.Fam.Base} {B : Base J.p} {K K' : LimitField J.p} {A A' Λ Λ' : Type} [CommRing A] [CommRing A'] [CommRing Λ] [CA.IsCNL Λ] [CommRing Λ'] [CA.IsCNL Λ']
  {X : Z.Family B.toZ K A} {X' : Z.Family B.toZ K' A'} {e : Λ ≃+* A} {e' : Λ' ≃+* A'} {Y : Forms B ⟨J.b, J.κ⟩ K Λ} {Y' : Forms B ⟨J.b, J.κ⟩ K' Λ'}

variable (X) in
def gen : Filter (A →+* Ultra ℂ_[J.p]) where
  sets := {s | ∃ d ∈ nonZeroDivisors A, ∀ x ∈ X.pts, x d ≠ 0 → x ∈ s}
  univ_sets := ⟨1, one_mem _, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨d, n, h⟩ k => ⟨d, n, fun x a b => k (h x a b)⟩
  inter_sets := fun ⟨d, n, h⟩ ⟨d', n', h'⟩ => ⟨d * d', mul_mem n n', fun x a b => by rw [map_mul, mul_ne_zero_iff] at b; exact ⟨h x a b.1, h' x a b.2⟩⟩

variable (X) in
theorem gen_pts : ∀ᶠ x in gen X, x ∈ X.pts := ⟨1, one_mem _, fun _ h _ => h⟩

theorem dense {P} (h : ∀ᶠ x in gen X, P x) : Fam.Dense P := fun a k => by
  obtain ⟨d, n, h⟩ := h
  exact (mul_right_mem_nonZeroDivisors_eq_zero_iff n).1 (X.dense _ fun x hx => by rw [map_mul, mul_eq_zero, or_iff_not_imp_right]; exact fun e => k x (h x hx e))

theorem isCompleteNoetherianLocal₃ (X : Z.Family B.toZ K A) : CA.IsCNL A := by
  have := X.isLocalRing; have := X.isNoetherianRing; have := X.complete
  exact {}

variable (X e Y) in
def RestrictsToLimitPoints : Prop := ∀ x : A →+* Ultra ℂ_[J.p], (x.comp e.toRingHom ∈ Y.pts ↔ x ∈ X.pts ∧ Lim X x) ∧ Y.π (x.comp e.toRingHom) = X.π x

theorem comp_symm {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (e : R ≃+* S) (x : S →+* T) : (x.comp e.toRingHom).comp e.symm.toRingHom = x :=
  RingHom.ext fun _ => by simp

theorem on_of (h : ∀ x, x ∈ Y.pts ↔ x.comp e.symm.toRingHom ∈ X.pts ∧ ∃ y : Fam.Pt J.p Λ, y.x = x ∧ Fam.IsLim B ⟨J.b, J.κ⟩ K (Y.π x) X.S₀ y.C)
    (k : ∀ x, Y.π x = X.π (x.comp e.symm.toRingHom)) : RestrictsToLimitPoints X e Y := fun x => by
  have := isCompleteNoetherianLocal₃ X
  rw [h, k, comp_symm]; exact ⟨and_congr_right' (pt_iff e x _), rfl⟩

theorem RestrictsToLimitPoints.rel (h : RestrictsToLimitPoints X e Y) (h' : RestrictsToLimitPoints X' e' Y') {b : Λ' →+* Λ} {j : A' →+* A} (ej : j = (e.toRingHom.comp b).comp e'.symm.toRingHom)
    (g : ∀ᶠ x in gen X, Lim X x ∧ Lim X' (x.comp j) ∧ x.comp j ∈ X'.pts ∧ ∀ᶠ m in NatHyperfilter, (X.π x m).IsBC (X'.π (x.comp j) m)) :
    Y.Rel Y' b fun _ => Z.Form.IsBC := fun a k =>
  e.map_eq_zero_iff.1 (dense ((gen_pts X).and g) _ fun x ⟨m, l, l', m', bc⟩ => k (x.comp e.toRingHom) (by
    beta_reduce
    rw [show (x.comp e.toRingHom).comp b = (x.comp j).comp e'.toRingHom from RingHom.ext fun _ => by simp [ej], (h _).1, (h _).2, (h' _).1, (h' _).2]
    exact ⟨⟨m, l⟩, ⟨m', l'⟩, bc⟩))

theorem RestrictsToLimitPoints.forall (h : RestrictsToLimitPoints X e Y) {P : _ → Prop} (k : ∀ x ∈ X.pts, P (x.comp e.toRingHom)) : ∀ x ∈ Y.pts, P x := fun x => by
  rw [← comp_symm e.symm x]; exact fun m => k _ ((h _).1.1 m).1

end ArtinSoluble.L.Fix.LimitFormRealisation
