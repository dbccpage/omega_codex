import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.NeatLevels
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Equivariant
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.Cl
set_option linter.unusedSectionVars false
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open Loc
variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {v w : RamanujanSelberg.Pl K}
  {F δ : Type} [Field F] [CharZero F] [Fintype δ] [DecidableEq δ] {ι : ℂ →+* F} {η : AdelicCochain K N F δ} {θ : AdelicCochain K N ℂ δ} {L L₁ : Level K N F δ}
  {V : GL (Fin N) K →* Matrix δ δ ℂ}

theorem cob_hom {I A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B) (h : ∀ x y, f (x + y) = f x + f y) (c : List I → A) :
    cob (fun t => f (c t)) = fun t => f (cob c t) := funext fun t => (Z.K.map_cob (AddMonoidHom.mk' f h) c t).symm

def rt (x : FiniteAdelicGeneralLinear₂ K N) : Module.End F (AdelicCochain K N F δ) := ⟨⟨fun η t a => η t (a * x), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def hop {I : Type} (s : Finset I) (x : I → FiniteAdelicGeneralLinear₂ K N) (e : F) : Module.End F (AdelicCochain K N F δ) := ∑ i ∈ s, rt (x i) - e • 1

theorem heckeOperator_apply₂ {I : Type} (s : Finset I) (x : I → FiniteAdelicGeneralLinear₂ K N) (e : F) (η : AdelicCochain K N F δ) :
    hop s x e η = fun t a => ∑ i ∈ s, η t (a * x i) - e • η t a := by ext; simp [hop, rt]

theorem coboundary_hop_comm {I : Type} (s : Finset I) (x : I → FiniteAdelicGeneralLinear₂ K N) (e : F) : cob (hop s x e η) = hop s x e (cob η) := by
  simp only [heckeOperator_apply₂]
  exact cob_hom (fun (f : FiniteAdelicGeneralLinear₂ K N → δ → F) a => ∑ i ∈ s, f (a * x i) - e • f a)
    (fun _ _ => by ext1; simp [Finset.sum_add_distrib, add_sub_add_comm]) η

theorem sph_eq (y) (e : F) (η : AdelicCochain K N F δ) : sph w y η - e • η = hop (finite_orbit y).toFinset (finitePlaceInclusion₂ w ·.out) e η := by
  funext t a; simp [heckeOperator_apply₂, sph, finsum_mem_eq_finite_toFinset_sum _ (finite_orbit y)]

theorem heckeOperator_mul_right₃ (h : ∀ g ∈ RamanujanSelberg.KO w N, ∀ t a, η t (a * finitePlaceInclusion₂ w g) = η t a) {u} (m : cpt w u ∈ RamanujanSelberg.KO w N) {A : Matrix δ δ F}
    (hu : ∀ t a, η t (a * u) = η t a ᵥ* A) (y) (e : F) (t a) :
    hop (finite_orbit y).toFinset (finitePlaceInclusion₂ w ·.out) e η t (a * u) = hop (finite_orbit y).toFinset (finitePlaceInclusion₂ w ·.out) e η t a ᵥ* A := by
  simp only [heckeOperator_apply₂, sub_vecMul, smul_vecMul, hu, sum_vecMul]
  refine congrArg (· - _) (Finset.sum_equiv (MulAction.toPerm (⟨_, m⟩ : RamanujanSelberg.KO w N)) (fun i => ?_) fun i _ => ?_)
  · simp only [Set.Finite.mem_toFinset, ← MulAction.orbit_eq_iff, MulAction.toPerm_apply, MulAction.orbit_smul]
  obtain ⟨b, e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) (cpt w u • i.out)
  rw [MulAction.Quotient.mk_smul_out] at e
  rw [mul_assoc, mul_localEmbedding u, MulAction.toPerm_apply, show ((⟨_, m⟩ : RamanujanSelberg.KO w N) • i).out = _ from e]
  simp only [AdelicRules.localEmbedding_mul₅, ← mul_assoc, hu, h _ b.2, h _ (inv_mem m), smul_eq_mul]

def Finer (L₁ L : Level K N F δ) : Prop := ∀ u : L₁.U, ∃ h : u.1 ∈ L.U, L.σ ⟨u, h⟩ = L₁.σ u

theorem Finer.isCo (h : Finer L₁ L) (hη : L.IsCo η) : L₁.IsCo η := ⟨hη.nil, hη.left, fun u => (h u).2 ▸ hη.right ⟨u, (h u).1⟩⟩
theorem Finer.exact (h : Finer L₁ L) : Exact L.IsCo η → Exact L₁.IsCo η := .imp fun _ => .imp_left h.isCo

theorem class_mono {C C' : AdelicCochain K N F δ → Prop} {H} (h : IsClass C H η) (le : ∀ η, C η → C' η) : IsClass C' H η :=
  ⟨le _ h.mem, h.deg, h.closed, h.eig.mono fun _ k ϖ u j l => (k ϖ u j l).imp fun _ => .imp fun _ => .imp_left (le _)⟩

theorem Finer.of_exact (h : Finer L₁ L) (hη : L.IsCo η) : Exact L₁.IsCo η → Exact L.IsCo η := by
  rintro ⟨θ, hθ, e⟩
  obtain ⟨I, _, _, g, hg⟩ := exists_mean L.neat.compact L₁.neat.isOpen
  refine ⟨_, ⟨?_, fun γ t a => ?_, fun u t a => ?_⟩, (cob_hom (fun (f : FiniteAdelicGeneralLinear₂ K N → δ → F) a => (Fintype.card I : F)⁻¹ • ∑ i, f (a * (g i).1) ᵥ* L.σ (g i)⁻¹)
    (fun _ _ => by ext1; simp [Finset.sum_add_distrib, add_vecMul]) θ).trans ?_⟩
  · ext1; simp [hθ.nil]
  · simp only [mul_assoc, hθ.left]
  · rw [← hg (fun k => θ t (a * k.1) ᵥ* L.σ k⁻¹) (fun k b m => by
      rw [Subgroup.coe_mul, ← mul_assoc, hθ.right ⟨b, m⟩, ← (h _).2]; simp [← map_mul]) u]
    simp [smul_vecMul, sum_vecMul, ← map_mul, mul_assoc]
  · ext; simp [e, hη.right, ← map_mul]

theorem isCo_central (h : L.IsCo η) (y) (e : F) : L.IsCo (hop {()} (fun _ => GeneralLinearGroup.scalar _ y) e η) := by
  rw [heckeOperator_apply₂]
  exact ⟨by ext1; simp [h.nil], by simp [mul_assoc, h.left], fun u t a => by
    simp [← (commute_scalar y u.1).right_comm a, h.right, sub_vecMul, smul_vecMul]⟩

variable (L) in
def exacts : Submodule F (AdelicCochain K N F δ) where
  carrier := {η | Exact L.IsCo η}
  zero_mem' := ⟨0, ⟨rfl, by simp, by simp⟩, cob_hom (fun _ : ℤ => 0) (by simp) 0⟩
  add_mem' := by
    rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩
    exact ⟨fun t => a t + b t, ⟨by simp [h.nil, k.nil], by simp [h.left, k.left], by simp [h.right, k.right, add_vecMul]⟩, funext fun _ => Z.K.cob_add ..⟩
  smul_mem' := by
    rintro c _ ⟨a, h, rfl⟩
    exact ⟨c • a, ⟨by simp [h.nil], by simp [h.left], by simp [h.right, smul_vecMul]⟩, cob_hom _ (smul_add c) a⟩

open Z.K (prism) in
theorem exact_central (h : L.IsCo η) (cl : cob η = 0) {z : GL (Fin N) K} (hz : ∀ γ, Commute z γ) (ha : ∀ a, Commute (iK K N z) a) :
    Exact L.IsCo (hop {()} (fun _ => iK K N z) 1 η) := by
  have m (γ : GL (Fin N) K) (c : List (GL (Fin N) K) → δ → F) (t : List (GL (Fin N) K)) :
      prism id (z⁻¹ * ·) c (t.map (γ * ·)) = prism id (z⁻¹ * ·) (fun t => c (t.map (γ * ·))) t := by
    induction t generalizing c <;> simp [prism, Function.comp_def, (hz γ).inv_left.left_comm, *]
  refine ⟨fun t a => prism id (z⁻¹ * ·) (η · a) t, ⟨rfl, fun γ t a => by simp only [m, h.left], fun u t a => ?_⟩, funext₂ fun t a => ?_⟩
  · simp only [h.right]
    exact (Z.K.map_prism (L.σ u).vecMulLinear _ _ _ _).symm
  rw [Z.K.cob_apply, Z.K.cob_prism, show cob (η · a) = fun _ => 0 - 0 by ext1; simp [← Z.K.cob_apply, cl], Z.K.prism_sub, ← h.left z]
  simp [heckeOperator_apply₂, Function.comp_def, (ha a).eq]

variable (ι) (T : FiniteAdelicGeneralLinear₂ K N →* Matrix δ δ F)

abbrev ComplexLinearForm := {ℓ : F →+ ℂ // ∀ c x, ℓ (ι c * x) = c * ℓ x}

theorem exists_retract : ∃ r : (ComplexLinearForm ι → ℂ) →ₛₗ[ι] F, ∀ x, r (·.1 x) = x := by
  letI := ι.toAlgebra
  obtain ⟨r, h⟩ := (LinearMap.pi fun ℓ : ComplexLinearForm ι => (⟨ℓ.1, ℓ.2⟩ : F →ₗ[ℂ] ℂ)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x h => (Module.forall_dual_apply_eq_zero_iff ℂ x).1 fun ℓ => congrFun h ⟨ℓ, ℓ.map_smul⟩)
  exact ⟨⟨r, r.map_smul⟩, LinearMap.congr_fun h⟩

def rise (θ : AdelicCochain K N ℂ δ) : AdelicCochain K N F δ := fun t a => ι ∘ θ t a ᵥ* T a

variable (L V) in
structure Fits : Prop where
  left : ∀ γ, T (iK K N γ) = (V γ).map ι
  right : ∀ u, L.σ u = T u

def Twists (H : RamanujanSelberg.Pl K → Polynomial F) (H' : RamanujanSelberg.Pl K → Polynomial ℂ) : Prop := ∀ᶠ w in cofinite, ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ j ≤ N, ∃ c ≠ 0,
  (∀ h ∈ (finite_orbit (N := N) (RamanujanSelberg.blockScalarDiagonal j ϖ)).toFinset, T (finitePlaceInclusion₂ w h.out)⁻¹ = ι c • 1) ∧ ι (eigen w (H' w) j) = ι c * eigen w (H w) j

variable {ι} (ℓ : ComplexLinearForm ι)

def dn (η : AdelicCochain K N F δ) : AdelicCochain K N ℂ δ := fun t a i => ℓ.1 ((η t a ᵥ* T a⁻¹) i)

variable {T}

theorem cob_dn : cob (dn T ℓ η) = dn T ℓ (cob η) :=
  cob_hom (fun (f : FiniteAdelicGeneralLinear₂ K N → δ → F) a i => ℓ.1 ((f a ᵥ* T a⁻¹) i)) (fun _ _ => by ext; simp [add_vecMul]) η

theorem dn_rise : dn T ℓ (rise ι T θ) = ℓ.1 1 • θ := by
  ext t a i
  simpa [dn, rise, ← map_mul, mul_comm] using ℓ.2 (θ t a i) 1

theorem hop_dn_eq_dn_smul_hop {I : Type} {s : Finset I} {x : I → FiniteAdelicGeneralLinear₂ K N} {c e : F} {e'} (h : ∀ i ∈ s, T (x i)⁻¹ = c • 1) (he : ι e' = c * e) :
    hop s x e' (dn T ℓ η) = dn T ℓ (c • hop s x e η) := by
  ext t a j
  simp +contextual [heckeOperator_apply₂, dn, h, ← ℓ.2, he, smul_vecMul, vecMul_smul, sub_vecMul, sum_vecMul, mul_sub, Finset.mul_sum, mul_assoc]

theorem iter_dn {I : Type} {s : Finset I} {x : I → FiniteAdelicGeneralLinear₂ K N} {c e e'} (h : ∀ i ∈ s, T (x i)⁻¹ = ι c • 1) (he : ι e' = ι c * e) (n : ℕ) :
    (hop (δ := δ) s x e' ^ n) (dn T ℓ η) = dn T ℓ (ι c ^ n • (hop (δ := δ) s x e ^ n) η) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ', Module.End.mul_apply, ih, hop_dn_eq_dn_smul_hop ℓ h he, map_smul, mul_smul]

theorem iter_sph (y) (e : F) (n : ℕ) : (fun θ => sph w y θ - e • θ)^[n] η = (hop (δ := δ) (finite_orbit y).toFinset (finitePlaceInclusion₂ w ·.out) e ^ n) η := by
  simp only [sph_eq, Module.End.pow_apply]

variable (V) in
def cx (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) : Submodule ℂ (AdelicCochain K N ℂ δ) where
  carrier := {η | IsComplexCochain V U η}
  zero_mem' := ⟨rfl, by simp, by simp⟩
  add_mem' h k := ⟨by simp [h.nil, k.nil], by simp [h.left, k.left, add_vecMul], fun u m => by simp [h.right u m, k.right u m]⟩
  smul_mem' c _ h := ⟨by simp [h.nil], by simp [h.left, smul_vecMul], fun u m => by simp [h.right u m]⟩

def cochainCoboundaryEnd : Module.End F (AdelicCochain K N F δ) := ⟨⟨cob, fun a b => funext fun _ => Z.K.cob_add⟩, fun c η => by exact cob_hom (c • ·) (smul_add c) η⟩

namespace Fits
variable (h : Fits ι L V T)
include h

theorem isComplexCochain_of_isCochain (hη : L.IsCo η) : IsComplexCochain V L.U (dn T ℓ η) := by
  refine ⟨by ext; simp [dn, hη.nil], fun γ t a => ?_, fun u m t a => by ext; simp [dn, hη.right ⟨u, m⟩, h.right, ← map_mul]⟩
  have this (x : δ → F) : (fun i => ℓ.1 (x i)) ᵥ* V γ = fun i => ℓ.1 ((x ᵥ* T (iK K N γ)) i) := by
    ext; simp [h.left, vecMul, dotProduct, mul_comm (x _), ℓ.2, mul_comm (ℓ.1 _)]
  exact (this _).trans (by ext; simp [dn, hη.left, ← map_mul])

theorem isCo {I : Type} (r : (I → ℂ) →ₛₗ[ι] F) {θ : I → AdelicCochain K N ℂ δ} (hθ : ∀ i, IsComplexCochain V L.U (θ i)) :
    L.IsCo fun t a => (fun j => r (θ · t a j)) ᵥ* T a := by
  refine ⟨by simp [(hθ _).nil, ← Pi.zero_def], fun γ t a => ?_, fun u t a => by simp [(hθ _).right u u.2, h.right]⟩
  rw [map_mul, ← vecMul_vecMul, h.left]
  refine congrArg (· ᵥ* T a) (funext fun j => ?_)
  rw [show (θ · t a j) = ∑ c, V γ c j • (θ · (t.map (γ * ·)) (iK K N γ * a) c) by ext; simp [← (hθ _).left γ t a, vecMul, dotProduct, mul_comm]]
  simp [vecMul, dotProduct, mul_comm]

theorem exists_sum {n : ℕ} (θ : Fin n → AdelicCochain K N ℂ δ) (H : ∀ ℓ : ComplexLinearForm ι, ∃ c : Fin n → ℂ, Exact (IsComplexCochain V L.U) (dn T ℓ η - ∑ i, c i • θ i)) :
    ∃ c : Fin n → F, Exact L.IsCo (η - ∑ i, c i • rise ι T (θ i)) := by
  choose c β hβ e using H
  obtain ⟨r, hr⟩ := exists_retract ι
  refine ⟨fun i => r (c · i), _, h.isCo r hβ, (cob_hom (fun (f : ComplexLinearForm ι → FiniteAdelicGeneralLinear₂ K N → δ → ℂ) a => (fun j => r (f · a j)) ᵥ* T a)
    (fun _ _ => funext fun a => .trans (congrArg (· ᵥ* T a) (funext fun _ => r.map_add _ _)) (add_vecMul _ _ _)) fun t => (β · t)).trans
      (funext₂ fun t a => ?_)⟩
  have : (fun j => r (cob (fun t => (β · t)) t · a j)) = η t a ᵥ* T a⁻¹ - ∑ i, r (c · i) • ι ∘ θ i t a := funext fun j => by
    rw [show (cob (fun t => (β · t)) t · a j) = (fun ℓ : ComplexLinearForm ι => ℓ.1 ((η t a ᵥ* T a⁻¹) j)) - ∑ i, θ i t a j • (c · i) by
      ext ℓ; rw [Z.K.cob_apply, e]; simp [dn, mul_comm]]
    simp [hr, mul_comm]
  simp [this, sub_vecMul, sum_vecMul, smul_vecMul, rise, ← map_mul]

theorem exact_iff : Exact L.IsCo η ↔ ∀ ℓ : ComplexLinearForm ι, Exact (IsComplexCochain V L.U) (dn T ℓ η) :=
  ⟨fun ⟨_, k, e⟩ ℓ => ⟨_, h.isComplexCochain_of_isCochain ℓ k, e ▸ cob_dn ℓ⟩, by simpa using h.exists_sum (η := η) ![]⟩

variable {H : RamanujanSelberg.Pl K → Polynomial F} {H' : RamanujanSelberg.Pl K → Polynomial ℂ}

theorem isClass_dn (tw : Twists ι T H H') (hη : IsClass L.IsCo H η) : IsClass (IsComplexCochain V L.U) H' (dn T ℓ η) := by
  refine ⟨h.isComplexCochain_of_isCochain ℓ hη.mem, fun t l => by ext; simp [dn, hη.deg t l], by rw [cob_dn, hη.closed]; ext; simp [dn], ?_⟩
  filter_upwards [tw, hη.eig] with w a b ϖ u j l
  obtain ⟨c, -, a, e⟩ := a ϖ u j l
  simp only [iter_sph, iter_dn ℓ a e] at b ⊢
  exact (b ϖ u j l).imp fun n k => h.exact_iff.1 ((exacts L).smul_mem _ k) ℓ

theorem isClass_rise (tw : Twists ι T H H') (hθ : IsClass (IsComplexCochain V L.U) H' θ) : IsClass L.IsCo H (rise ι T θ) := by
  refine ⟨h.isCo (I := Unit) (ι.toSemilinearMap.comp (.proj ())) fun _ => hθ.mem, fun t l => by ext1; simp [rise, hθ.deg t l],
    (cob_hom (fun (f : FiniteAdelicGeneralLinear₂ K N → δ → ℂ) a => ι ∘ f a ᵥ* T a) (fun _ _ => by ext1; simp [add_vecMul]) θ).trans (by ext; simp [hθ.closed]), ?_⟩
  filter_upwards [tw, hθ.eig] with w a b ϖ u j l
  obtain ⟨c, c0, a, e⟩ := a ϖ u j l
  simp only [iter_sph] at b ⊢
  refine (b ϖ u j l).imp fun n k => ((exacts L).smul_mem_iff (pow_ne_zero n ((map_ne_zero ι).2 c0))).1 (h.exact_iff.2 fun ℓ => ?_)
  rw [← iter_dn ℓ a e, dn_rise, map_smul]
  exact ((cx V L.U).map cochainCoboundaryEnd).smul_mem _ k

theorem exact_rise : Exact L.IsCo (rise ι T θ) ↔ Exact (IsComplexCochain V L.U) θ := by
  simp only [h.exact_iff, dn_rise]
  obtain ⟨r, hr⟩ := exists_retract ι
  obtain ⟨ℓ, n⟩ := Function.ne_iff.1 (ne_zero_of_map ((hr 1).trans_ne one_ne_zero))
  exact ⟨fun k => (((cx V L.U).map cochainCoboundaryEnd).smul_mem_iff n).1 (k ℓ), fun k _ => ((cx V L.U).map cochainCoboundaryEnd).smul_mem _ k⟩

end Fits

end ArtinSoluble.L.Op.Cl
