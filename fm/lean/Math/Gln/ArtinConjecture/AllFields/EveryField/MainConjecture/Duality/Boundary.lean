import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.Boundary
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.InductionInStages
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.PrincipalSeriesProduct
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.MC.OperatorDuality
open Ch _root_.ArtinAllFields.Cx Lc Sh.Face Sh.ExactFreeChains _root_.ArtinAllFields.EF.Op.DualOperator
open Sh (Oper)
open Sh.Oper (twistBy)
variable {p N n n' : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)} {b : Bool}

theorem endMap_eq {π : Submodule R (GA K (n + n') → R)} {π₁ : Submodule R (GA K n → R)} {π₂ : Submodule R (GA K n' → R)} {σ σ'} {μ μ' : R →ₗ[R] R →ₗ[R] R}
    (h : IsProd p S σ μ π₁ π₂) (k : IsProd p S σ' μ' π₁ π₂) (e : μ' = μ) : endMap X S b π σ μ π₁ π₂ {b} = endMap X S b π σ' μ' π₁ π₂ {b} := by
  subst e
  have le {σ σ'} : IsProd p S σ μ' π₁ π₂ → IsProd p S σ' μ' π₁ π₂ → lcoef p S σ ≤ lcoef p S σ' := fun ⟨e, a⟩ ⟨f, b⟩ x m => by
    have : Submodule.subtype _ ∘ₗ e.toLinearMap = Submodule.subtype _ ∘ₗ f.toLinearMap := TensorProduct.ext' fun _ _ => (a _ _).trans (b _ _).symm
    rw [show x = (f (e.symm ⟨x, m⟩)).1 by simpa using LinearMap.congr_fun this (e.symm ⟨x, m⟩)]; exact Subtype.prop _
  have : leviSys X S σ = leviSys X S σ' := by unfold leviSys; rw [le_antisymm (le h k) (le k h)]
  unfold Sh.Face.endMap leviAlexanderWhitney toLevi Sh.Face.IsAlexanderWhitney; rw! [this]; try rfl

def swap (δ : Fin (n + n') → (Af K)ˣ →* Rˣ) (i : Fin (n' + n)) : (Af K)ˣ →* Rˣ := (δ (i.cast (n'.add_comm n)).rev)⁻¹

theorem isChar_inv {δ : Fin N → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) (f : Fin n → Fin N) : IsChar p S fun i => (δ (f i))⁻¹ :=
  ⟨c.lev, c.nil, fun i => (c.smooth (f i)).comp (·⁻¹)⟩

variable {δ : Fin (n + n') → (Af K)ˣ →* Rˣ}

theorem swap_fst : swap δ ∘ Fin.castAdd n = fun i => ((δ ∘ Fin.natAdd n) i.rev)⁻¹ := funext fun i => congrArg (fun i => (δ i)⁻¹) (Fin.ext (by simp; omega))
theorem swap_snd : swap δ ∘ Fin.natAdd n' = fun i => ((δ ∘ Fin.castAdd n') i.rev)⁻¹ := funext fun i => congrArg (fun i => (δ i)⁻¹) (Fin.ext (by simp; omega))

theorem tw_eps (lev : IsLev p S) (nil : IsNilpotent (p : R)) (j : ℕ) (δ : Fin N → (Af K)ˣ →* Rˣ) :
    IsCoeffTwist X S (ep p K R j) (X.principalSeriesAt R S fun i => eps p .univ R ^ j * δ i) (X.principalSeriesAt R S δ) := by
  rw [show (fun i => eps p .univ R ^ j * δ i) = (δ · * ep p K R j) from funext fun _ => MonoidHom.ext fun _ => by simp [ep_apply_eq_eps_pow, mul_comm]]
  refine ⟨isClassFn_epsPow X lev nil _, fun f => ⟨fun m => ?_, BorelIwasawa.twist_mem X (isClassFn_epsPow X lev nil _)⟩⟩
  rw [← twistFun_inv_twistFun (X := X) (χ := ep p K R j) f]
  refine BorelIwasawa.twist_mem X (by rw [ep_inv_eq_ep_neg]; exact isClassFn_epsPow X lev nil _) ?_
  exact (congrArg (X.ps R S) (funext fun i => mul_inv_cancel_right (δ i) (ep p K R j))).ge m

theorem hasBdAt [NeZero n] [NeZero n'] (ch : IsChar p S δ) {T : Oper (n + n') R X S} {T' : Oper (n' + n) R X S} {len} {T₁ : ℕ → Oper n R X S} {T₂ : ℕ → Oper n' R X S}
    (H : T'.HasBdAt b (swap δ) (swap δ ∘ Fin.castAdd n) (swap δ ∘ Fin.natAdd n') len T₂ T₁) (eq : HEq T T') :
    T.flip.HasBdAt b δ (δ ∘ Fin.castAdd n') (δ ∘ Fin.natAdd n) len (fun i => (T₁ i).flip) fun i => (T₂ i).flip := by
  have h : IsStep X S (X.principalSeriesAt R S δ) (pair (X.principalSeriesAt R S fun i => eps p .univ R ^ n' * (δ ∘ Fin.castAdd n') i) (X.principalSeriesAt R S (δ ∘ Fin.natAdd n))) := isStep_flagged_pair ch
  have c₁ : IsChar p S (δ ∘ Fin.castAdd n') := ⟨ch.lev, ch.nil, fun _ => ch.smooth _⟩
  have c₂ : IsChar p S (δ ∘ Fin.natAdd n) := ⟨ch.lev, ch.nil, fun _ => ch.smooth _⟩
  rw [swap_fst, swap_snd] at H
  generalize δ ∘ Fin.castAdd n' = δ₁, δ ∘ Fin.natAdd n = δ₂ at *
  have k := isProd_left (X := X) (X.principalSeriesAt R S fun i => eps p .univ R ^ n' * δ₁ i) c₂
  have c := Nat.add_comm n n'
  have cl := isClassFn_epsPow X h.lev h.nil
  have t₀ := tw_eps (X := X) h.lev h.nil n' δ₁
  have t {N N'} (c : N = N') (δ : Fin N → (Af K)ˣ →* Rˣ) : IsCoeffTwist X S (ep p K R (1 - N)) (fn c (X.principalSeriesAt R S δ)) (X.principalSeriesAt R S fun i => (δ (i.cast c.symm).rev)⁻¹) := by
    subst c; exact tw_fn_flagged_rev_inv h.lev h.nil δ
  replace t : IsCoeffTwist X S _ _ (X.principalSeriesAt R S (swap δ)) := t c δ
  have u := tw_fn_flagged_rev_inv (X := X) (W := R) h.lev h.nil δ₂
  have v := tw_eps (X := X) h.lev h.nil n fun i => (δ₂ i.rev)⁻¹
  have t₂ := u.trans v.symm
  have t₁ := t₀.dual.trans (tw_fn_flagged_rev_inv h.lev h.nil δ₁)
  have e₁ : (1 - n + -n' : ℤ) = 1 - (n + n' : ℕ) := by omega
  rw [ep_inv_eq_ep_neg, epsPow_mul] at t₁ t₂
  rw [e₁] at t₁
  rw [show (-n + (1 - n') : ℤ) = 1 - (n + n' : ℕ) by omega] at t₂
  have r : Raw T' len T₂ T₁ (LinearMap.rTensor _ (Sys.map _ _ id (X.twist fun z => (eps p .univ R z : R) ^ n)) ∘ₗ endMap X S b _ _ _ _ _ {b}) := H
  have m := (map_then X.valid_sys (t₂.sys ∅) (v.sys ∅) (tf X (ep p K R (1 - n'))) fun _ _ f _ => by rw [twistFun_twistFun, epsPow_mul]; congr 2; omega).2
  simp only [← LinearMap.comp_apply, ← LinearMap.ext_iff] at m
  replace r := r.pre h.lev t
  rw [← tf_ep_natCast_eq, endMap_eq (isProd_left (X := X) _ (isChar_inv c₁ Fin.rev)) (isProd_tw t₂ t₁ (isProd k)) (LinearMap.ext₂ fun _ _ => mul_comm _ _),
    LinearMap.comp_assoc, endMap_twist (isStep c h) (isProd k) t t₂ t₁, ← LinearMap.comp_assoc, LinearMap.rTensor_comp_map, m] at r
  have q {N N'} (h : N = N') {T : Oper N R X S} {T' : Oper N' R X S} (e : HEq T T') (χ) : HEq (twistBy χ T) (twistBy χ T') := by subst h e; rfl
  simp only [Oper.HasBdAt, Oper.flip_eq, ← tf_ep_natCast_eq]
  refine ((r.back u t₁).dual c h k (q c eq _)).post (U₁ := fun i => (twistBy (ep p K R (1 - n)) (T₁ i)).dual) (g := .id)
    ((t₀.sys ∅).isHom X.valid_sys X.valid_sys) .id (fun i x => ?_) fun _ _ => rfl
  rw [← lin_twist _ empty_supp t₀, Oper.twistBy_dual _ (cl _), ep_inv_eq_ep_neg, ← Oper.twistBy_mul _ (cl _) (cl _), epsPow_mul, e₁]

end ArtinAllFields.EF.MC.OperatorDuality
