import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Extension.Charts
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Analytic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.FarTwists
noncomputable section
namespace ArtinSoluble.L.Multivectors.MultivectorExtension
open Filter Topology Chars Function
open Blk (H twist IsSec AvoidsH2Collisions Frame)
variable {p : ℕ} [Fact p.Prime] {N k : ℕ} {C A R G G' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G']
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [Algebra R A] [IsScalarTower ℂ_[p] R A]

@[elab_as_elim] theorem pi_induction' {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} (S : ∀ i, Set (X i)) {Q : (∀ i, X i) → Prop}
    (base : ∀ x, (∀ i, x i ∈ S i) → Q x) (step : ∀ x i y, (∀ a ∈ S i, Q (update x i a)) → Q (update x i y)) (y : ∀ i, X i) : Q y :=
  pi_induction S y base fun x i => step x i _

section One
variable {K : PField p} [FiniteDimensional ℚ_[p] K] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E] {Ψ : Chars Kˣ C} {ψ : Chars Kˣ ℂ_[p]}

variable (Ψ ψ) in
def Agrees : Prop := ∀ u : Kˣ, ‖(u : K)‖ = 1 → algebraMap ℂ_[p] C (ψ u) = Ψ u

theorem Agrees.wt_iff (h : Agrees Ψ ψ) (σ : Emb p K) (n : ℕ) : wt Ψ σ = n ↔ wt ψ σ = n := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] C
  rw [wt_congr (δ' := up C ψ) ((LocalCharacterWeights.eventually_norm p K).mono fun u m => Units.ext (h u m).symm),
    wt_map ψ (algebraMap ℂ_[p] C) (continuous_algebraMap _ _) (fun _ => (IsScalarTower.algebraMap_apply ..).symm) (η := up C ψ) fun _ => rfl,
    ← map_natCast (algebraMap ℂ_[p] C), (algebraMap ℂ_[p] C).injective.eq_iff]

theorem Agrees.high_iff (h : Agrees Ψ ψ) : High k Ψ ↔ High k ψ := by simp only [High, h.wt_iff]

theorem mem_range_of_high (h : High k Ψ) {u : Kˣ} (hu : ‖(u : K)‖ = 1) : ∃ c, algebraMap ℂ_[p] C c = Ψ u := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] C
  have := LocalCharacterWeights.ultra p K
  have hp : p.Prime := Fact.out
  choose w _ e using h
  obtain ⟨j, hj⟩ := Vec.CoefficientExtension₂.exists_pow_mem p K (continuous_subtype_val.tendsto (1 : Vec.CoefficientExtension₂.U K)
    ((wt_eq_int_iff Ψ fun σ : Emb p K => w σ).1 (by simpa using e)))
  obtain ⟨m, hm, v, t⟩ := Vec.CoefficientExtension₂.teich p hu
  rw [div_pow, div_eq_one] at t
  have i : IsIntegral ℂ_[p] (Ψ u : C) := by
    refine .of_pow (n := m) (Nat.pos_of_ne_zero (by rintro rfl; simp [hp.ne_one] at hm)) (.of_pow (pow_pos hp.pos j) ?_)
    simp only [← Units.val_pow_eq_pow_val, ← map_pow, t]
    rw [show (Ψ ((v.1 ^ m) ^ p ^ j) : C) = _ from hj (v ^ m), IsScalarTower.algebraMap_apply _ ℂ_[p] C]
    exact isIntegral_algebraMap
  exact minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible i))

theorem agrees_lift {χ : Chars G C} {φ : Kˣ →ₜ* G} (h : High k (χ.comp φ)) {ξ} (m : ξ ∈ (lift p ℂ_[p] χ).X) : Agrees (χ.comp φ) (ξ.comp φ) :=
  fun u hu => let ⟨c, e⟩ := mem_range_of_high h hu; (congrArg _ ((lift p ℂ_[p] χ).same ξ m (φ u) c e)).trans e

open Classical in
def transp (δ δ' : Kˣ →ₜ* Aˣ) : H δ →ₗ[A] H δ' := if h : δ = δ' then (Blk.H.cast h).toLinearMap else 0

theorem transp_eq {δ δ' : Kˣ →ₜ* Aˣ} (e : δ = δ') {x : H δ} {y : H δ'} (h : HEq y x) : transp δ δ' x = y := by
  subst e; simp [transp, eq_of_heq h]

namespace Spot
variable (P : Spot N R K E) (Fr : Frame K) (t : Bool)

def Crit (ψ : Chars Kˣ ℂ_[p]) (g : R) (e : E) : Prop := e ∈ P.T ψ ∧ ∀ ℓ ∈ P.forms ψ, ℓ e = g * P.z ψ ℓ fun a => Fr.exp _ (enum K t a.2)

def HasWt (k : ℕ) (ν : Chars Kˣ ℂ_[p]) : Prop :=
  ∀ i (σ : Emb p K) (ψ : Chars Kˣ ℂ_[p]), wt (twist (P.β i) (.id _) (ν * ψ)) σ = k + algebraMap ℂ_[p] R (wt ψ σ)

def HasVec (k : ℕ) (ν : Chars Kˣ ℂ_[p]) (φ : Kˣ →ₜ* G) : Prop :=
  ∃ (κ : ℕ → Chars Kˣ ℂ_[p] → R) (q : ℕ → Kˣ), (∀ n ψ ψ', (∀ u : Kˣ, ‖(u : K)‖ = 1 → ψ u = ψ' u) → κ n ψ = κ n ψ') ∧
    ∀ 𝓔 : Edge p G, Blk.IsLocal 𝓔 φ → ∃ a : Chars G ℂ_[p] → E, 𝓔.OverFun a ∧ 𝓔.Far fun n δ => ∀ (ζ : Roots p ℂ_[p]) χ, χ = 𝓔.θ ζ n * δ →
      High k (χ.comp φ) → ∀ ψ, ψ = ν * χ.comp φ → P.IsGood ψ → IsUnit (κ n ψ) ∧ P.Crit Fr t ψ (algebraMap ℂ_[p] R (ψ (q n)) * κ n ψ) (a χ)

end Spot
end One

variable {V : Type} [Fintype V] [DecidableEq V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {E : V → Type} [∀ v, NormedAddCommGroup (E v)] [∀ v, NormedSpace ℂ_[p] (E v)] [(retr ℂ_[p] C).NeBot] [Module.Free R A]

namespace Data
variable {D : Data N C A R G K E} {χ : Chars G C} {v : V} {Fr : ∀ v, Frame (K v)} {t : Bool} {z : Chars G C → ∀ δ : Blocks N A K, Multi δ}

variable (D χ v) in
theorem to_lift : To ((fun ξ => D.ν v * ξ.comp (D.loc v)) '' (lift p ℂ_[p] χ).X) (D.Ψ χ v) (D.x χ v) :=
  ⟨(lift p ℂ_[p] χ).aff.affine _ _, D.clim χ v, .of_forall fun ρ => ⟨_, (lift p ℂ_[p] χ).mem ρ, rfl⟩⟩

theorem gives_exp (hw : (D.P v).HasWt k (D.ν v)) (high : High k (χ.comp (D.loc v))) (gd : Good (blk D.β D.loc χ v)) {g : (C → ℂ_[p]) → R} {c : A}
    (l : Lim (fun ρ => algebraMap R A (g ρ)) c) (e : Chars G ℂ_[p] → E v)
    (h : ∀ᶠ ρ in retr ℂ_[p] C, (D.P v).Crit (Fr v) t (D.x χ v ρ) (g ρ) (e ((lift p ℂ_[p] χ).x ρ))) :
    D.Gives χ v (fun a => ePos Fr t (blk D.β D.loc χ) ⟨v, a⟩) c (1 : Fin 1 → R) fun _ => e := by
  have tl := D.to_lift χ v
  refine ⟨_, fun a _ => (Fr v).exp _ (enum _ t a.2), g, tl,
    (D.ok v).adm tl ((lift p ℂ_[p] χ).null.affine (lift p ℂ_[p] χ).aff _ _ fun _ m => ⟨_, m, rfl⟩) (D.isTw χ v) gd, fun a => ?_, l,
    h.mono fun ρ h => ⟨fun _ => h.1, fun ℓ m => (h.2 ℓ m).symm.trans (by simp)⟩⟩
  obtain ⟨w, lt, e⟩ := high (enum _ t a.2)
  refine tl.val_exp D.odd (D.isTw χ v a.1) (Fr v) (n := k + w) (by omega) (Set.forall_mem_image.2 fun ξ m => ?_)
  rw [hw, ((agrees_lift high m).wt_iff _ _).1 e, map_natCast, Nat.cast_add]

theorem IsMultivectorAtGoodTwists.value (hz : D.IsMultivectorAtGoodTwists z) (hw : ∀ v, (D.P v).HasWt k (D.ν v)) {χ : Chars G ℂ_[p]} (high : ∀ v, High k (χ.comp (D.loc v)))
    (gd : ∀ v, Good (blk D.β D.loc (up C χ) v)) (g : V → R) (e : ∀ v, E v)
    (h : ∀ v, (D.P v).IsGood (D.ν v * χ.comp (D.loc v)) → (D.P v).Crit (Fr v) t (D.ν v * χ.comp (D.loc v)) (g v) (e v)) :
    atChar D.σ χ e = algebraMap R A (∏ v, g v) * z (up C χ) _ (ePos Fr t (blk D.β D.loc (up C χ))) := by
  rw [map_prod, ← hz _ gd _ _ _ _ _ fun v => gives_exp (hw v) ((Agrees.high_iff (ψ := χ.comp (D.loc v)) fun _ _ => rfl).2 (high v)) (gd v)
    (g := fun _ => g v) (.const _) (fun _ => e v) ((Spot.good (D.to_lift _ v) (D.isTw _ v) (gd v)).mono fun ρ => ?_), ext_map]
  · simp [sumAt]
  · rw [show D.x (up C χ) v ρ = D.ν v * χ.comp (D.loc v) by rw [Data.x, lift_map]]; exact h v

def mix (v : V) {δ δ' : Blocks N A K} (e : Position δ') (x : Position δ) : Position δ' := fun a => if a.1 = v then e a else transp _ _ (x a)

theorem comp_eq {X : Type} [CommGroup X] [TopologicalSpace X] {φ : X →ₜ* G} {π : G →ₜ* G'} (h : π.comp φ = 1) (χ : Chars G C) (ξ : Chars G' C) :
    (χ * ξ.comp π).comp φ = χ.comp φ := ContinuousMonoidHom.ext fun u => by simp [show π (φ u) = 1 from DFunLike.congr_fun h u]

theorem blk_eq {π : G →ₜ* G'} (h : π.comp (D.loc v) = 1) (χ : Chars G C) (ξ : Chars G' C) : blk D.β D.loc χ v = blk D.β D.loc (χ * ξ.comp π) v :=
  funext fun _ => by simp only [blk, twist, comp_eq h]

set_option maxHeartbeats 800000 in
theorem IsMultivectorAtGoodTwists.exists_over (hz : D.IsMultivectorAtGoodTwists z) {𝓔 : Edge p G} {𝓔' : Edge p G'} {π : G →ₜ* G'} (hπ : 𝓔.IsHom 𝓔' π) (triv : ∀ w ≠ v, π.comp (D.loc w) = 1)
    (gd : ∀ w ≠ v, Good (blk D.β D.loc χ w)) {a : Chars G ℂ_[p] → E v} (ha : 𝓔.OverFun a) (x : Position (blk D.β D.loc χ)) :
    ∃ f : Chars G' C → A, 𝓔'.OverFun f ∧ ∀ ξ : Chars G' C, Good (blk D.β D.loc (χ * ξ.comp π) v) → ∀ (e : Position (blk D.β D.loc (χ * ξ.comp π))) c,
      D.Gives (χ * ξ.comp π) v (fun b => e ⟨v, b⟩) c (1 : Fin 1 → R) (fun _ => a) → f ξ = c * z (χ * ξ.comp π) _ (mix v e x) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] C
  obtain ⟨r, r0, r1, m⟩ := exists_ball (p := p) χ
  obtain ⟨s, lt, s1⟩ := exists_between r1
  have mem (ξ : Chars G' C) : χ * ξ.comp π ∈ ball C {g | π g = 1} r := fun g (h : π g = 1) => by simpa [h] using m g trivial
  obtain ⟨d, ha⟩ := tame_of_over ha
  have this (w) : ∃ S : ∀ i, Set (H (blk D.β D.loc χ w i)), (w = v → ∀ i, S i = .univ) ∧ (∀ i, Submodule.span A (S i) = ⊤) ∧
      ∀ x : Position (blk D.β D.loc χ), (∀ b, x ⟨w, b⟩ ∈ S b.1) → ∃ (u : C) (n : ℕ) (ρ : Fin n → R) (t : Fin n → Chars G ℂ_[p] → E w), u ≠ 0 ∧
        (∀ j, Tame (𝓔.laurent ℂ_[p]) (𝓔.nearSet ℂ_[p] (d + 1) ∩ ball ℂ_[p] {g | π g = 1} s) (t j)) ∧
        ∀ (ξ : Chars G' C) (e : Position (blk D.β D.loc (χ * ξ.comp π))) c, D.Gives (χ * ξ.comp π) v (fun b => e ⟨v, b⟩) c (1 : Fin 1 → R) (fun _ => a) →
          D.Gives (χ * ξ.comp π) w (fun b => mix v e x ⟨w, b⟩) (algebraMap C A u * if w = v then c else 1) ρ t := by
    rcases eq_or_ne w v with rfl | ne
    · refine ⟨fun _ => .univ, fun _ _ => rfl, fun _ => Submodule.span_univ, fun x _ =>
        ⟨1, 1, 1, fun _ => a, one_ne_zero, fun _ => ha.mono le_rfl Set.inter_subset_left, fun ξ e c h => ?_⟩⟩
      simp only [mix, if_true, map_one, one_mul]; exact h
    obtain ⟨g, S, -, g0, -, sp, h⟩ := D.chart_one (B := {g | π g = 1}) (fun u _ => DFunLike.congr_fun (triv w ne) u) lt (r0.trans lt).le s1
      (fun g _ => m g trivial) (gd w ne)
    refine ⟨_, ne.elim, sp, fun x hx => ?_⟩
    choose y hy ey using hx
    obtain ⟨n, ρ, t, ht, h⟩ := h y hy
    refine ⟨_, n, ρ, t, g0, fun j => (ht j).mono (le_laurent 𝓔) Set.inter_subset_right, fun ξ e c _ => ?_⟩
    have eq := comp_eq (triv w ne) χ ξ
    have this (b) : mix v e x ⟨w, b⟩ = y b ((χ * ξ.comp π).comp (D.loc w)) :=
      (if_neg ne).trans (transp_eq (congrFun (blk_eq (triv w ne) χ ξ) _) ((congr_arg_heq (y b) eq).trans (heq_of_eq (ey b))))
    rw [funext this, if_neg ne, mul_one, ← congrArg g eq]
    exact h _ (mem ξ) (eq ▸ g0)
  choose S univ sp h using this
  induction x using pi_induction' fun b : Slot N K => S b.1 b.2.1 with
  | base x hx =>
    choose u n ρ t u0 ht k using fun w => h w x fun b => hx ⟨w, b⟩
    have o := (tame_sumAt (p := p) D.σ ρ (le_laurent 𝓔) (fun X a m l => (𝓔.laurent_bdd (c := d + 1) a m l).imp fun _ h χ m => h χ ⟨m.1, m.2.1⟩) ht).overFun
      hπ mem lt (r0.trans lt).le s1
    refine ⟨_, .mul (.const (algebraMap C A (∏ w, u w)⁻¹)) o, fun ξ g e c l => ?_⟩
    rw [hz _ (fun w => ?_) _ _ n ρ t fun w => k w ξ e c l, Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun w _ => u0 w), map_one, one_mul, Fintype.prod_ite_eq']
    rcases eq_or_ne w v with rfl | ne
    exacts [g, blk_eq (triv w ne) χ ξ ▸ gd w ne]
  | step x b y ih =>
    by_cases ne : b.1 = v
    · exact ih y ((univ _ ne _).ge trivial)
    have up {δ : Blocks N A K} (e : Position δ) (y) : mix v e (δ := blk D.β D.loc χ) (update x b y) = update (mix v e x) b (transp _ _ y) :=
      funext fun b' => by
        rcases eq_or_ne b' b with rfl | n
        · simp only [mix, update_self, if_neg ne]
        · simp only [mix, update_of_ne n]
    simp only [up] at ih ⊢
    have hy : y ∈ Submodule.span A (S b.1 b.2.1) := (sp _ _).ge trivial
    induction hy using Submodule.span_induction with
    | mem y m => exact ih y m
    | zero => exact ⟨_, .const 0, fun _ _ _ _ _ => by rw [LinearMap.map_zero, MultilinearMap.map_update_zero, mul_zero]⟩
    | add _ _ _ _ i j =>
      obtain ⟨f, hf, i⟩ := i
      obtain ⟨g, hg, j⟩ := j
      exact ⟨_, hf.add hg, fun ξ g e c l => by rw [LinearMap.map_add, MultilinearMap.map_update_add, mul_add, i ξ g e c l, j ξ g e c l]⟩
    | smul u _ _ i =>
      obtain ⟨f, hf, i⟩ := i
      exact ⟨_, .mul (.const u) hf, fun ξ g e c l => by rw [LinearMap.map_smul, MultilinearMap.map_update_smul, smul_eq_mul, i ξ g e c l, mul_left_comm]⟩

theorem exists_gives (hw : (D.P v).HasWt k (D.ν v)) (hv : (D.P v).HasVec (Fr v) t k (D.ν v) (D.loc v)) :
    ∃ c : ℕ → Chars (K v)ˣ C → Aˣ, ∀ 𝓔 : Edge p G, Blk.IsLocal 𝓔 (D.loc v) → ∃ a : Chars G ℂ_[p] → E v, 𝓔.OverFun a ∧
      𝓔.Far fun n δ => ∀ (ζ : Roots p C) χ, χ = 𝓔.θ ζ n * δ → High k (χ.comp (D.loc v)) → Good (blk D.β D.loc χ v) ∧
        D.Gives χ v (fun b => ePos Fr t (blk D.β D.loc χ) ⟨v, b⟩) (c n (χ.comp (D.loc v))) (1 : Fin 1 → R) fun _ => a := by
  obtain ⟨κ, q, cg, h⟩ := hv
  have this (n) (Ψ : Chars (K v)ˣ C) : ∃ c : Rˣ, ∀ ψ, Agrees Ψ ψ → IsUnit (κ n (D.ν v * ψ)) → κ n (D.ν v * ψ) = c := by
    by_cases h : ∃ ψ, Agrees Ψ ψ ∧ IsUnit (κ n (D.ν v * ψ))
    · obtain ⟨ψ, a, u⟩ := h
      exact ⟨u.unit, fun ψ' b _ => cg _ _ _ fun u h => congrArg (D.ν v u * ·) (Units.ext ((algebraMap ℂ_[p] C).injective ((b u h).trans (a u h).symm)))⟩
    · exact ⟨1, fun ψ a b => (h ⟨ψ, a, b⟩).elim⟩
  choose c hc using this
  refine ⟨fun n Ψ => ((up C (D.ν v) * Ψ) (q n)).map (algebraMap C A).toMonoidHom * (c n Ψ).map (algebraMap R A).toMonoidHom,
    fun 𝓔 hE => (h 𝓔 hE).imp fun a => And.imp_right fun h => ?_⟩
  have gd : 𝓔.Far fun n δ => ∀ ζ : Roots p C, Good (blk D.β D.loc (𝓔.θ ζ n * δ) v) := fun _ r1 =>
    let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] C
    (eventually_prod_principal_iff.1 ((Vec.FarTwistSite.near_all r1).eventually (eventually_good C D.β hE))).mono fun _ h _ δ m ζ => h (ζ, δ) m
  refine ((far_lift C h).and gd).mono ?_
  rintro n δ - ⟨h, gd⟩ ζ χ e high
  replace gd : Good (blk D.β D.loc χ v) := e ▸ gd ζ
  refine ⟨gd, gives_exp hw high gd (g := fun ρ => algebraMap ℂ_[p] R (D.x χ v ρ (q n)) * c n (χ.comp (D.loc v))) ?_ a ?_⟩
  · simp only [(algebraMap R A).map_mul, ← IsScalarTower.algebraMap_apply]
    exact ((D.clim χ v (q n)).lim A).mul (.const _)
  filter_upwards [h ζ (lift p ℂ_[p] χ).x (by rw [← e]; exact (lift p ℂ_[p] χ).lim), Spot.good (D.to_lift χ v) (D.isTw χ v) gd] with ρ h g
  have ag := agrees_lift high ((lift p ℂ_[p] χ).mem ρ)
  obtain ⟨u, cr⟩ := h (ag.high_iff.1 high) _ rfl g
  rwa [← hc n _ _ ag u]

theorem IsMultivectorAtGoodTwists.hasFar (hz : D.IsMultivectorAtGoodTwists z) (hw : ∀ v, (D.P v).HasWt k (D.ν v)) (hv : ∀ v t, (D.P v).HasVec (Fr v) t k (D.ν v) (D.loc v)) :
    HasFar D.β D.loc z Fr k := fun v t => by
  obtain ⟨c, h⟩ := exists_gives (hw v) (hv v t)
  refine ⟨fun n Ψ => (c n Ψ)⁻¹, fun G' _ _ _ π 𝓔' triv hE χ gd x => ?_⟩
  obtain ⟨𝓔, hπ, hℓ, hE⟩ : ∃ 𝓔 : Edge p G, 𝓔.IsHom 𝓔' π ∧ (∀ g, 𝓔'.ℓ (π g) = 𝓔.ℓ g) ∧ Blk.IsLocal 𝓔 (D.loc v) := by
    have := LocalCharacterWeights.ultra p (K v)
    obtain ⟨ℓ, ⟨u, ne⟩, e⟩ := Vec.CoefficientExtension₂.exists_ℓ p (K v)
    have cl : IsClosed (𝓔'.D : Set G') := (isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace 𝓔'.D))).isClosed
    refine ⟨.of (𝓔'.ℓ.comp π) (𝓔'.D.comap π.toMonoidHom) (.subgroup _ (cl.preimage π.continuous))
      ⟨D.loc v u, hE.mem u.2, fun (h : 𝓔'.ℓ (π.comp (D.loc v) u) = 1) => ne ?_⟩, ⟨fun _ h => h, fun _ _ => .rfl⟩, fun _ => rfl, hE⟩
    have := hE.norm_ℓ u.2
    rw [h, ← e] at this
    simpa using this.symm
  obtain ⟨a, ha, h⟩ := h 𝓔 hE
  obtain ⟨f, ⟨⟨d, hol⟩, bdd⟩, val⟩ := hz.exists_over hπ triv gd ha x
  let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] C
  refine ⟨f, ⟨⟨_, hol⟩, bdd⟩, (h.affine χ hπ.mem).mono ?_⟩
  rintro n δ - h ζ _ rfl high y off at_v
  obtain ⟨g, l⟩ := h ζ _ (by rw [mul_left_comm, ← Edge.θ_comp hℓ]; rfl) high
  rw [val _ g _ _ l, Units.inv_mul_cancel_left]
  refine congrArg _ (funext fun b => ?_)
  unfold mix
  split_ifs with e
  exacts [at_v b e, (transp_eq (congrFun (blk_eq (triv _ e) _ _) _) (off b e)).symm]

end Data
end ArtinSoluble.L.Multivectors.MultivectorExtension
