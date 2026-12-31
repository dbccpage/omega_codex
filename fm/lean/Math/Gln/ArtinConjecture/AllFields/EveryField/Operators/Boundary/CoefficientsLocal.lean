import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CoefficientsOrder
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OperatorPushforward
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Boundedness.Main
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Op.Bd.BoundaryCoefficients
open Ch ArtinAllFields.Cx Finset
open Sh (Oper HasCen)
open Sh.Face (low ends high pair IsStep)
variable {p n n' N : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] [NeZero N] {K R A B W J : Type} [Field K] [NumberField K] [CommRing R] [CommRing A] [CommRing B]
  [Algebra ℤ_[p] R] [Algebra ℤ_[p] A] [Algebra R B] [AddCommGroup W] [Module R W] {X : Side p K} {S S' : Set (Pl K)} {𝒵 𝒵₁ 𝒵₂ : Set ((Af K)ˣ × R)}

namespace Env
variable {ℓ : B →ₗ[R] R} {T : Subalgebra R (Module.End R W)} (E : Env ℓ T)

theorem cen_lift {π : Submodule R (GA K N → W)} (h : HasCen X S π 𝒵) : HasCen X S (E.lift π) (Prod.map id (algebraMap R E.A) '' 𝒵) :=
  Set.forall_mem_image.2 fun z k _ m a => E.coefficientProj_ext fun c => (E.pr_algebraMap_smul ..).trans (h z k _ (E.mem_lift.1 m c) a)

theorem hasCen_flagged {δ : Fin N → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) {π} (e : coef S (cong p K N) π = X.ps R S δ) (h : HasCen X S π 𝒵) :
    HasCen X S (X.principalSeriesAt E.A S (E.chr δ)) (Prod.map id (algebraMap R E.A) '' 𝒵) := Set.forall_mem_image.2 fun z k f m a => by
  obtain ⟨g, mg, one⟩ := ArtinAllFields.Cx.Bd.exists_value (X := X) c 1 (1 : R)
  have := h z k _ ((e.ge mg).1 1) 1
  replace := (congrArg (z.2 • ·) (mg.1 1 (X.nat (Cx.diag fun _ => z.1)) (fun _ => z.1) (fun _ _ _ => rfl) 1)).symm.trans this
  simp only [slice, map_one, mul_one, one, smul_eq_mul] at this
  rw [Prod.map_fst, id, m _ (fun _ => z.1) (fun _ _ _ => rfl) a, E.wt_chr, smul_smul, Prod.map_snd, ← map_mul, this, map_one, one_smul]

theorem coef_lift {π π' : Submodule R (GA K N → W)} (e : coef S (cong p K N) π ≤ coef S (cong p K N) π') :
    coef S (cong p K N) (E.lift π) ≤ coef S (cong p K N) (E.lift π') :=
  fun _ m => ⟨fun x a => (e (coef_comp (E.pr a) (map_zero _) (fun _ h => E.mem_lift.1 h a) m)).1 x, m.2⟩

theorem lift_twSub (π : Submodule R (GA K N → W)) : E.lift (Sh.Face.twSub X S n' π) = Sh.Face.twSub X S n' (E.lift π) := by
  ext F
  simp only [mem_lift, Sh.Face.mem_twSub]
  refine forall_congr' fun a => iff_of_eq (congrArg (· ∈ π) (funext fun y => ?_))
  exact (E.pr_algebraMap_smul ..).symm.trans (congrArg (fun r : E.A => E.pr a (r • F y)) (map_pow _ _ n'))
end Env

variable (𝒵₁ 𝒵₂) in
structure Pack.Fits (P : Pack n n' R X S) (π₀ : Submodule R (GA K n → P.W₁)) : Prop where
  bij : Set.BijOn (Sh.Face.tw n' R X) (coef S (cong p K n) P.π₁) (coef S (cong p K n) π₀ : Set (GA K n → P.W₁))
  fst : HasCen X S π₀ 𝒵₁
  snd : HasCen X S P.π₂ 𝒵₂

def Pack.Extends (P : Pack n n' R X S) : Prop := ∀ 𝒵₁ 𝒵₂ π₀, P.Fits 𝒵₁ 𝒵₂ π₀ → ∀ (B : Type) [CommRing B] [Algebra R B] (ℓ : B →ₗ[R] R)
  (E : Env ℓ (⊥ : Subalgebra R (Module.End R P.W))), ∃ (P' : Pack n n' E.A X S) (u : Hom (algebraMap R E.A) P P') (π' : _),
    P'.Fits (Prod.map id (algebraMap R E.A) '' 𝒵₁) (Prod.map id (algebraMap R E.A) '' 𝒵₂) π' ∧ IsChange u.w₁ (low X S π₀) (low X S π') ∧
    ∃ f, Good E.φ ℓ (E.x 1) E.x (TensorProduct.map (change u.w₁ (low X S π₀) (low X S π')) (change u.w₂ (low X S P.π₂) (low X S P'.π₂))) f

theorem extends_left {π} {τ : Submodule R (GA K n → W)} {δ : Fin n' → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) (h : IsStep X S π (pair τ (X.principalSeriesAt W S δ))) :
    (Pack.mk h (Sh.Face.isProd_left τ c)).Extends := fun _ _ (π₀ : Submodule R (GA K n → W)) f B _ _ ℓ (E : Env (W := W) ℓ ⊥) => by
  have k := Sh.Face.isProd_left (X := X) (E.lift τ) (E.isChar c)
  rw [← E.lift_flaggedFunctions_eq, ← E.lift_pair] at k
  refine ⟨⟨E.isStep h, k⟩, ⟨E.up, E.up, (algebraMap R E.A).toSemilinearMap, fun x r => E.up.map_smulₛₗ r x, E.up_mem bot_le, E.up_mem bot_le, E.alg_mem X S δ⟩,
    E.lift π₀, ⟨?_, E.cen_lift f.fst, E.hasCen_flagged c rfl f.snd⟩, isChange_sys X S (E.up_mem bot_le) ∅, _, (E.good X S bot_le).left (E.isExt X c)⟩
  have e : coef S (cong p K n) (Sh.Face.twSub X S n' π₀) = coef S (cong p K n) τ := SetLike.coe_injective <|
    (Sh.Face.twist_inv (X := X) (eps p .univ R ^ n')).injective.image_injective ((Sh.Face.bijOn_twSub c.lev c.nil).image_eq.trans f.bij.image_eq.symm)
  have := Sh.Face.bijOn_twSub (X := X) (n' := n') (π₀ := E.lift π₀) c.lev (E.isChar c).nil
  rwa [← E.lift_twSub, (E.coef_lift e.le).antisymm (E.coef_lift e.ge)] at this

theorem exists_div {δ : Fin n → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) {ε : (Af K)ˣ →* Rˣ} (h : IsClassFn S ε) : ∃ γ, IsChar p S γ ∧ (fun i => ε * γ i) = δ := by
  refine ⟨fun i => ε⁻¹ * δ i, ⟨c.lev, c.nil, fun i => ?_⟩, by ext; simp⟩
  have := (h.smooth.comp_continuous (f := part S) (Lc.continuous_part S)).comp₂ (c.smooth i) fun a b => a⁻¹ * b
  simpa only [Function.comp_def, MonoidHom.mul_apply, MonoidHom.inv_apply] using this

set_option maxHeartbeats 600000 in
theorem extends_right {π} {τ : Submodule R (GA K n' → W)} {δ : Fin n → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) (h : IsStep X S π (pair (X.principalSeriesAt W S δ) τ)) :
    (Pack.mk h (Sh.Face.isProd_right c τ)).Extends := fun _ _ (π₀ : Submodule R (GA K n → R)) f B _ _ ℓ (E : Env (W := W) ℓ ⊥) => by
  have k := Sh.Face.isProd_right (X := X) (E.isChar c) (E.lift τ)
  rw [← E.lift_flaggedFunctions_eq, ← E.lift_pair] at k
  obtain ⟨γ, c', eq⟩ := exists_div c h.isClassFn_tw
  have ep (x : (Af K)ˣ) : algebraMap R E.A (eps p .univ R x) = eps p .univ E.A x := map_padic c.nil _ _
  have a := Sh.Face.bijOn_twSub (X := X) (n' := n') (π₀ := X.principalSeriesAt R S γ) c.lev c.nil
  have a' := Sh.Face.bijOn_twSub (X := X) (n' := n') (π₀ := X.principalSeriesAt E.A S (E.chr γ)) c.lev (E.isChar c).nil
  rw [Sh.Face.twSub_flagged_eq_flagged_eps_pow] at a a'
  rw [eq] at a
  rw [show (fun i => eps p .univ E.A ^ n' * E.chr γ i) = E.chr δ by rw [← eq]; ext; simp [Env.chr, ep]] at a'
  have e : coef S (cong p K n) π₀ = X.ps R S γ := SetLike.coe_injective (f.bij.image_eq.symm.trans a.image_eq)
  have key (Ψ) (e : Ψ = low X S (X.principalSeriesAt R S γ)) : IsChange (algebraMap R E.A).toSemilinearMap Ψ (low X S (X.principalSeriesAt E.A S (E.chr γ))) ∧
      IsExt (change (algebraMap R E.A).toSemilinearMap Ψ (low X S (X.principalSeriesAt E.A S (E.chr γ)))) := by subst e; exact ⟨isChange_sys X S (E.alg_mem X S γ) ∅, E.isExt X c'⟩
  obtain ⟨ch, ex⟩ := key (low X S π₀) (congrArg (X.sys · ∅) e)
  exact ⟨⟨E.isStep h, k⟩, ⟨E.up, (algebraMap R E.A).toSemilinearMap, E.up, fun r x => E.up.map_smulₛₗ r x, E.up_mem bot_le, E.alg_mem X S δ, E.up_mem bot_le⟩,
    X.principalSeriesAt E.A S (E.chr γ), ⟨a', E.hasCen_flagged c' e f.fst, E.cen_lift f.snd⟩, ch, _, (E.good X S bot_le).right ex⟩

theorem Lifts.mul [Algebra R A] {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module A M'] {φ : B →ₐ[R] A} {u : M →ₛₗ[algebraMap R A] M'} {Y Y'}
    (h : Lifts φ u u Y Y') (r : B) : Lifts φ u u (fun ℓ => Y (ℓ ∘ₗ .mulLeft R r)) (φ r • Y') := fun x =>
  let ⟨ι, f, a, y, s, e⟩ := h x; ⟨ι, f, (r * a ·), y, fun _ => s _, by simp [e, smul_sum, mul_smul]⟩

variable [Algebra ℤ_[p] B] {χ χ₁ χ₂ : Kˣ →* B} {la : (Af K)ˣ → B} (le : S ⊆ S')
include le

theorem push_coeff {c : Ker N N K B} (z : IsZeta X S' χ c la) (ℓ : B →+ R) (φ : R →+* A) :
    (coeffOp X S S' c la ℓ).push φ S = coeffOp X S S' c la (φ.toAddMonoidHom.comp ℓ) := Oper.push_eq φ le_rfl _ <| by
  rintro ⟨W, π, _, a⟩ ⟨W', π', _, a'⟩ w k x
  rw [← lin_eq_ch_of_isSupp, ← lin_eq_ch_of_isSupp, lin_coeff z le _ _ a, lin_coeff z le _ _ a']
  exact z.change ℓ (Sh.ExactFreeChains.isOrd le z.lev _) (Sh.ExactFreeChains.isOrd le z.lev _) k x

variable {c : Ker (n + n') (n + n') K B} (z : IsZeta X S' χ c la) {b : Bool} {c₁ : Ker n n K B} {c₂ : Ker n' n' K B} {la₁ la₂ : ℕ → (Af K)ˣ → B}
  (z₁ : ∀ i, IsZeta X S' χ₁ c₁ (la₁ i)) (z₂ : ∀ i, IsZeta X S' χ₂ c₂ (la₂ i)) {r : ℕ → B} {len : ℕ}
  (H : (Oper.zeta X S S' c la).HasBd b (Prod.map id (algebraMap R B) '' 𝒵₁) (Prod.map id (algebraMap R B) '' 𝒵₂) len
    (fun i => r i • Oper.zeta X S S' c₁ (la₁ i)) fun i => Oper.zeta X S S' c₂ (la₂ i))
  {𝔊 : Filter J} {m : J → ℕ} {ℓ : B →ₗ[R] R} {ℓ₁ ℓ₂ : J → ℕ → ℕ → B →+ R}
  (eq : ∀ i < len, ∀ x y, ∀ᶠ j in 𝔊, ℓ (r i * (x * y)) = ∑ k ∈ range (m j), ℓ₁ j i k x * ℓ₂ j i k y)
include z z₁ z₂ H eq

set_option maxHeartbeats 800000 in
theorem Pack.Extends.loc (φ : R →+* A) {P : Pack n n' A X S} (ex : P.Extends) {π₀} (f : P.Fits (Prod.map id φ '' 𝒵₁) (Prod.map id φ '' 𝒵₂) π₀) :
    let e := Sh.Face.faceMap X S b P.π P.σ P.μ P.π₁ P.π₂ π₀ {b}
    let i := (ends X S P.π {b}).map (high X S P.π {b}) id id
    ∀ F, i ∘ₗ F = ((coeffOp X S S' c la ℓ.toAddMonoidHom).push φ S).lin P.π _ ∘ₗ i → ∃ G : Module.End A _, Htpy A (-(deg K * (n * n') : ℕ)) (e ∘ₗ F) (G ∘ₗ e) ∧
      ∀ y, ∀ᶠ j in 𝔊, (∑ a ∈ range (len * m j), TensorProduct.map (((coeffOp X S S' c₁ (la₁ (a / m j)) (ℓ₁ j (a / m j) (a % m j))).push φ S).lin π₀ ∅)
        (((coeffOp X S S' c₂ (la₂ (a / m j)) (ℓ₂ j (a / m j) (a % m j))).push φ S).lin P.π₂ ∅)) y = G y := by
  intro e _ F h
  have lev := P.step.lev
  rw [push_coeff le z] at h
  obtain rfl := (on_ends z le lev _ _ _).1 h
  obtain ⟨C, _, _, _, ι, L, sq, hL⟩ : ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C) (_ : Algebra ℤ_[p] C) (ι : B →+* C) (L : C →ₗ[A] A),
      (∀ x, ι (algebraMap R B x) = algebraMap A C (φ x)) ∧ ∀ x, L (ι x) = φ (ℓ x) :=
    let _ := φ.toAlgebra
    ⟨A ⊗[R] B, inferInstance, inferInstance, ((algebraMap A _).comp (algebraMap _ A)).toAlgebra, Algebra.TensorProduct.includeRight.toRingHom,
      (Algebra.linearMap R A ∘ₗ ℓ).liftBaseChange A, AlgHom.commutes _, fun _ => one_mul _⟩
  obtain ⟨E⟩ := nonempty_env_of_subalgebra (W := P.W) L ⊥
  obtain ⟨P', u, π', f', ch, _, dg, dg', D, hD, lin, -, ret⟩ := ex _ _ _ f C L E
  have good : Good (J := Empty) E.φ L (E.x 1) 0 _ 0 := ⟨dg, dg', D, hD, lin, fun j => j.elim, ret⟩
  let ψ := E.φ.toRingHom.comp ι
  have im (𝒵 : Set ((Af K)ˣ × R)) : Prod.map id (algebraMap A E.A) '' (Prod.map id φ '' 𝒵) = Prod.map id ψ '' (Prod.map id (algebraMap R B) '' 𝒵) := by
    simp [Set.image_image, Prod.map, ψ, sq]
  rw [im, im] at f'
  have em : X.IsSupp S ∅ := fun _ h => h.elim
  have ol {N} [NeZero N] {R W : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] (π : Submodule R (GA K N → W)) : X.IsOrd S' (low X S π) :=
    Sh.ExactFreeChains.isOrd le z.lev ⟨W, π, _, em⟩
  have lz {k} [NeZero k] {χ} {c : Ker k k K B} {la} (z : IsZeta X S' χ c la) {W : Type} [AddCommGroup W] [Module E.A W] (π : Submodule E.A (GA K k → W)) :
      ((Oper.zeta X S S' c la).push ψ S).lin π ∅ = X.zeta S' (ψ ∘ c ·) (ψ ∘ la) _ := by
    rw [zeta_eq z le, push_coeff le z, lin_coeff z le _ _ em]; exact z.coeff_ringHom (ol π) ψ
  have sm (r : B) (T : Oper n B X S) : ((r • T).push ψ S).lin π' ∅ = ψ r • (T.push ψ S).lin π' ∅ := by
    rw [show (r • T).push ψ S = ψ r • T.push ψ S from Oper.push_eq ψ le_rfl _ fun C C' w k x => by
      simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply, LinearMap.map_smulₛₗ, Oper.ov_ch_push_ch ψ le_rfl T C C' w k x], lin_eq_ch_of_isSupp _ _ em, lin_eq_ch_of_isSupp _ _ em, map_smul]; rfl
  replace H := H E.A _ _ _ ψ _ _ _ π' _ _ _ P'.step P'.prod rfl f'.bij f'.fst f'.snd (X.zeta S' (ψ ∘ c ·) (ψ ∘ la) _) (by
    rw [zeta_eq z le, push_coeff le z]; exact (on_ends z le lev _ _ _).2 (z.coeff_ringHom (isOrd_ends z le lev _) ψ).symm)
  simp only [sm, lz (z₁ _) π', lz (z₂ _) P'.π₂, TensorProduct.map_smul_left, sum_range] at H eq
  have comm := P.step.faceMap_change P.prod f.bij P'.step P'.prod f'.bij (Set.mem_singleton b) u.w u.w₁ u.w₂ u.hμ u.h u.h₁ u.h₂
  have up : IsChange u.w (ends X S P.π {b}) (ends X S P'.π {b}) := isChange_rel X S u.h _ _
  have l₁ (i) := lifts_zeta ((z₁ i).map ι) (ol _) (ol _) E.φ ch
  have l₂ (i) := lifts_zeta ((z₂ i).map ι) (ol _) (ol _) E.φ (isChange_sys X S u.h₂ ∅)
  obtain ⟨G, dG, eG, -⟩ := good.descend (g := 0) (up.isHom X.valid_rel X.valid_rel) (fun j => j.elim)
    ((lifts_zeta (z.map ι) (isOrd_ends z le lev _) (isOrd_ends z le lev _) E.φ up).post _ _ comm)
    ((Lifts.sum fun i : Fin len => ((l₁ i).box (l₂ i)).mul (ι (r i))).pre _ _ comm) H
  rw [coeffs, z.coeff_map (isOrd_ends z le lev _), show L.toAddMonoidHom.comp ι.toAddMonoidHom = φ.toAddMonoidHom.comp ℓ.toAddMonoidHom from AddMonoidHom.ext hL] at eG
  refine ⟨_, ⟨G, dG, eG⟩, fun y => ?_⟩
  induction y with
  | zero => exact .of_forall fun _ => by rw [map_zero, map_zero]
  | add _ _ a b => filter_upwards [a, b] with j a b; rw [map_add, map_add, a, b]
  | tmul x y =>
  choose _ a s hs using fun i : Fin len => (z₁ i).finite (ol π₀) x
  choose _ a' t ht using fun i : Fin len => (z₂ i).finite (ol P.π₂) y
  have box (i : Fin len) := IsSum.box (l₁ i).isFin (l₂ i).isFin (x := x) (y := y) (a := fun k => ι (a i k)) (s := s i) (b := fun k => ι (a' i k)) (t := t i)
    (fun L => by rw [coeffs, (z₁ i).coeff_map (ol _), hs]; rfl) fun L => by rw [coeffs, (z₂ i).coeff_map (ol _), ht]; rfl
  filter_upwards [Filter.eventually_all.2 fun i : Fin len => Filter.eventually_all.2 fun k : Fin _ × Fin _ => eq i i.2 (a i k.1) (a' i k.2)] with j eq
  simp only [push_coeff le (z₁ _) _ φ, push_coeff le (z₂ _) _ φ, lin_coeff (z₁ _) le _ π₀ em, lin_coeff (z₂ _) le _ P.π₂ em, sum_range, LinearMap.sum_apply,
    TensorProduct.map_tmul]
  refine (finProdFinEquiv.symm.sum_comp fun k : Fin len × Fin (m j) => coeff X S' c₁ (la₁ k.1) (φ.toAddMonoidHom.comp (ℓ₁ j k.1 k.2)) _ x ⊗ₜ[A]
    coeff X S' c₂ (la₂ k.1) (φ.toAddMonoidHom.comp (ℓ₂ j k.1 k.2)) _ y).trans ((Fintype.sum_prod_type _).trans (sum_congr rfl fun i _ => ?_))
  rw [box i]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← map_mul, hL, eq, map_sum, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [hs, ht, TensorProduct.sum_tmul, Fintype.sum_prod_type]
  simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul, map_mul]; rfl

end ArtinAllFields.EF.Op.Bd.BoundaryCoefficients
