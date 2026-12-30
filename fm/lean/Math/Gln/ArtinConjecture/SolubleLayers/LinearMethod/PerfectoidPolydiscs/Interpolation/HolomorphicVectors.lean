import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Interpolation.AnnulusRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Interpolation.Characters
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.AffinoidInterpolation
open Loc Blk Chars
open IteratedIntegrals (uniformiserPowers)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K}
  {A B : Type} [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedAlgebra ℂ_[p] A] [IsScalarTower (PadicAlgCl p) ℂ_[p] A]
  [NormedCommRing B] [NormedAlgebra (PadicAlgCl p) B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B]
  [NormedAlgebra ℂ_[p] B] [IsScalarTower (PadicAlgCl p) ℂ_[p] B]
  [HasQuad K] {Λ : Legs F} {N a : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [IsUltrametricDist V] [CompleteSpace V]

variable (Λ N a V) in
structure Dat where
  hp : p ≠ 2
  Fr : Frame K
  ε : Fin N → Chars Kˣ ℂ_[p]
  m : ℤ
  n : ℕ
  rels : Set (Kˣ →₀ V →L[ℂ_[p]] V)
  T : (Fin N × Fin a → Kˣ) → Kˣ →₀ V →L[ℂ_[p]] V
  v : Chars Kˣ ℂ_[p] → (Fin N × Fin a → Emb p K) → (Fin N × Fin a → Kˣ) → V
  pos : 0 < n
  smooth : ∀ k, IsLocallyConstant (ε k)
  far : ∀ {χ}, Good n m χ → ∀ k, ε k * algHom (fun _ => m) * χ ∉ plain
  has : IteratedIntegrals.HasVectors Λ Fr (fun j => ε j.1) m n v
  rel : ∀ {χ}, Good n m χ → ∀ σ u, ∀ P ∈ rels, Chars.poly P χ (v (χ * algHom fun _ => m) σ u) = 0
  hecke : ∀ {χ}, Good n m χ → ∀ σ u u', v (χ * algHom fun _ => m) σ (u * u') = Chars.poly (T u) χ (v (χ * algHom fun _ => m) σ u')

theorem uniformiserPowers_add (k l : Fin N × Fin a → ℤ) : uniformiserPowers Λ (k + l) = uniformiserPowers Λ k * uniformiserPowers Λ l := funext fun _ => zpow_add ..
theorem pis_zero_eq_one : uniformiserPowers Λ (0 : Fin N × Fin a → ℤ) = 1 := funext fun _ => zpow_zero _
theorem prod_pis_single (b : Fin N × Fin a → Kˣ →ₜ* Aˣ) (i) : ∏ j, (b j (uniformiserPowers Λ (Pi.single i 1) j) : A) = b i (pi Λ) :=
  (Fintype.prod_eq_single i fun j n => by simp [uniformiserPowers, n]).trans (by simp [uniformiserPowers, pi])

namespace Dat
variable (D : Dat Λ N a V) {χ : Chars Kˣ ℂ_[p]}

abbrev θ (k : Fin N) := D.ε k * algHom fun _ => D.m

def τ (χ : Chars Kˣ ℂ_[p]) (k : Fin N × Fin a → ℤ) : V →L[ℂ_[p]] V := (∏ j, (χ (uniformiserPowers Λ (-k) j) : ℂ_[p])) • Chars.poly (D.T (uniformiserPowers Λ k)) χ

theorem hol_τ (k) : Chars.Hol (D.τ · k) := by
  have key (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ_[p] W] (P : Kˣ →₀ W) (u : Fin N × Fin a → Kˣ) :
      Chars.Hol fun χ : Chars Kˣ ℂ_[p] => (∏ j, (χ (u j) : ℂ_[p])) • Chars.poly P χ :=
    (Hol.prod .univ fun j _ => Hol.apply (C := ℂ_[p]) (u j)).smul (Hol.poly P)
  exact key (V →L[ℂ_[p]] V) (D.T (uniformiserPowers Λ k)) (uniformiserPowers Λ (-k))

theorem τ_v (g : Good D.n D.m χ) (k σ u) :
    D.τ χ k (D.v (χ * algHom fun _ => D.m) σ u) = (∏ j, (χ (uniformiserPowers Λ (-k) j) : ℂ_[p])) • D.v (χ * algHom fun _ => D.m) σ (uniformiserPowers Λ k * u) := by rw [D.hecke g]; rfl

def S (χ : Chars Kˣ ℂ_[p]) : Set V := {w | ∀ P ∈ D.rels, Chars.poly P χ w = 0}

def exponentialCoordinates₂ (δ : Kˣ →ₜ* Aˣ) : H δ →ₗ[A] Emb p K → A := Classical.epsilon fun l => ∀ x c, l x = c ↔ x = ∑ σ, c σ • D.Fr.exp δ σ

variable {δ : Kˣ →ₜ* Aˣ} {k : Fin N} (h : AgreesWithScalarOnUnits (D.θ k) δ) (g : Good D.n D.m χ)
include h g

theorem isPos (σ) : Pos (twist δ (.id _) χ) σ := by
  have s := isAlg_of_smooth (D.smooth k)
  have t := isAlg_algHom (K := K) fun _ => D.m
  have u := (s.1.mul t.1).1.mul g.isAlg
  exact (h.twist χ).pos u.1 (by rw [u.2, (s.1.mul t.1).2, s.2, t.2, zero_add]; exact g.pos σ)

theorem coord_twist_eq_iff_eq_sum_exp : ∀ x c, D.exponentialCoordinates₂ (twist δ (.id _) χ) x = c ↔ x = ∑ σ, c σ • D.Fr.exp _ σ := by
  have o := (h.twist χ).off (D.far g k)
  obtain ⟨b, e⟩ := D.Fr.exists_basis_exp D.hp (D.isPos h g) o.1.2 o.2
  exact Classical.epsilon_spec (p := fun l : H _ →ₗ[A] Emb p K → A => ∀ x c, l x = c ↔ x = ∑ σ, c σ • D.Fr.exp _ σ)
    ⟨b.equivFun, fun x c => by rw [← e, ← b.equivFun_symm_apply]; exact b.equivFun.eq_symm_apply.symm⟩

theorem map_eq {f : A →+* B} {η} (s : Spec f (twist δ (.id _) χ) η) (l : IsLin p f) (x) : s.map x = ∑ σ, f (D.exponentialCoordinates₂ _ x σ) • D.Fr.exp η σ :=
  (congrArg s.map ((D.coord_twist_eq_iff_eq_sum_exp h g x _).1 rfl)).trans (by simp only [map_sum, LinearMap.map_smulₛₗ, D.Fr.map_exp D.hp s l (D.isPos h g _)])

end Dat

structure Lvl (D : Dat Λ N a V) where
  U : Set (Chars Kˣ ℂ_[p])
  aff : Affinoid U
  dense : ∀ f : Chars Kˣ ℂ_[p] → V, Approx U f → (∀ χ ∈ U, Good D.n D.m χ → f χ = 0) → ∀ χ ∈ U, f χ = 0
  L : ℝ
  large : (D.has U aff).choose ≤ L
  τ_le : ∀ e, ∀ χ ∈ U, ‖D.τ χ (gen e)‖ ≤ L
  𝒜 : AffinoidInterpolation.Ann p (Fin N × Fin a) L
  b : Fin N × Fin a → Kˣ →ₜ* 𝒜.Rˣ
  on : ∀ j, AgreesWithScalarOnUnits (D.θ j.1) (b j)
  α_eq : ∀ k, ∏ j, (b j (uniformiserPowers Λ k j) : 𝒜.R) = 𝒜.α k
  R : Fn p 𝒜.R (monomials Kˣ ℂ_[p]) U
  η : Fin N × Fin a → Kˣ →ₜ* R.Rˣ
  u : ∀ j, R.IsUniversalCharacter₂ (η j) (twist (b j) (.id _))

namespace Lvl
variable {D : Dat Λ N a V} (E : Lvl D) {χ : Chars Kˣ ℂ_[p]} {t t' : Chars Kˣ ℂ_[p] → V}

theorem eq (h : Approx E.U t) (h' : Approx E.U t') (e : ∀ χ ∈ E.U, Good D.n D.m χ → t χ = t' χ) (m : χ ∈ E.U) : t χ = t' χ :=
  sub_eq_zero.1 (E.dense _ (h.sub h') (by simpa only [sub_eq_zero]) χ m)

theorem reg_v (m : χ ∈ E.U) (g : Good D.n D.m χ) (σ) : Ann.Reg (D.τ χ) E.L (D.v (χ * algHom fun _ => D.m) σ 1) :=
  ⟨fun e => E.τ_le e χ m, by simp [D.τ_v g, pis_zero_eq_one], fun k l => by simp [D.τ_v g, uniformiserPowers_add, Finset.prod_mul_distrib, smul_smul]⟩

def vec (χ : Chars Kˣ ℂ_[p]) (σ : Fin N × Fin a → Emb p K) : E.𝒜.R →L[ℂ_[p]] V := E.𝒜.op (D.τ χ) (D.v (χ * algHom fun _ => D.m) σ 1)

theorem vec_α (m : χ ∈ E.U) (g : Good D.n D.m χ) (σ k) :
    E.vec χ σ (E.𝒜.α k) = (∏ j, (χ (uniformiserPowers Λ (-k) j) : ℂ_[p])) • D.v (χ * algHom fun _ => D.m) σ (uniformiserPowers Λ k) := by
  rw [vec, (E.𝒜.op_spec (E.reg_v m g σ)).1, D.τ_v g, mul_one]

theorem τ_vec (m : χ ∈ E.U) (g : Good D.n D.m χ) (σ k f) : D.τ χ k (E.vec χ σ f) = E.vec χ σ (E.𝒜.α k * f) := E.𝒜.op_mul (E.reg_v m g σ) k f

theorem vec_mem (m : χ ∈ E.U) (g : Good D.n D.m χ) (σ f) : E.vec χ σ f ∈ D.S χ := fun P h =>
  E.𝒜.ext ((Chars.poly P χ).comp (E.vec χ σ)) 0 (by simp [E.vec_α m g, D.rel g _ _ P h]) f

structure Rel (r : E.R.R) (C : ∀ χ ∈ E.U, (Fin N × Fin a → Emb p K) → E.𝒜.R) (t : Chars Kˣ ℂ_[p] → V) : Prop where
  hol : Approx E.U t
  eq : ∀ {χ} m, Good D.n D.m χ → t χ = ∑ σ, E.vec χ σ (E.R.ev χ r * C χ m σ)

def coef (w : ∀ j, H (E.η j)) (χ) (m : χ ∈ E.U) (σ : Fin N × Fin a → Emb p K) : E.𝒜.R := ∏ j, D.exponentialCoordinates₂ _ ((E.u j χ m).map (w j)) (σ j)

theorem exists_rel (x : E.R.R →+* ℂ_[p]) (hx : Continuous x) (l : IsLin p x)
    (o : ∀ e : Fin N × Fin a → ℕ, e ≠ 0 → ∑ j, e j ≤ 2 ^ Fintype.card (Fin N × Fin a) → AvoidsH2Collisions (push x hx (∏ j, E.η j ^ e j))) (w) :
    ∃ r t, x r ≠ 0 ∧ E.Rel r (E.coef w) t := by
  obtain ⟨c, bd, sum⟩ := E.𝒜.exists_const V
  obtain ⟨one, h⟩ := (D.has E.U E.aff).choose_spec
  obtain ⟨r, t, ne, hol, val⟩ := h E.𝒜.R E.b c E.on (fun k f => by
    rw [E.α_eq]; exact le_trans (by have := E.large; unfold len; gcongr) (bd k f)) E.R E.η E.u x hx l o w
  refine ⟨r, (t · 1), ne, (hol.unif.map (.apply ℂ_[p] V (1 : E.𝒜.R))).approx, fun {χ} m g => ?_⟩
  obtain ⟨y, e, s⟩ := val χ m g
  simp only [coef, fun j => (D.coord_twist_eq_iff_eq_sum_exp (E.on j) g _ _).2 (e j)]
  refine (s 1).unique (hasSum_sum fun σ _ => (sum _ _).congr_fun fun k => ?_)
  rw [E.vec_α m g, one_mul, smul_smul, mul_comm (c _), ← smul_eq_mul _ (c _), ← map_smul, ← smul_mul_assoc, ← E.α_eq, ← Finset.prod_smul]
  simp only [twist_apply, Algebra.smul_def, mul_comm (algebraMap _ _ _)]; rfl

variable {E} {r : E.R.R} {C : ∀ χ ∈ E.U, (Fin N × Fin a → Emb p K) → E.𝒜.R}

theorem Rel.mem (h : E.Rel r C t) (m : χ ∈ E.U) : t χ ∈ D.S χ := fun P k =>
  E.dense _ (approx_clm E.aff (.poly P) h.hol) (fun ψ m g => by simp [h.eq m g, E.vec_mem m g _ _ P k]) χ m

theorem Rel.reg (h : E.Rel r C t) (m : χ ∈ E.U) : Ann.Reg (D.τ χ) E.L (t χ) := by
  have ap {t} (h : Approx E.U t) (k) := approx_clm E.aff (D.hol_τ k) h
  refine ⟨fun e => E.τ_le e χ m, E.eq (ap h.hol 0) h.hol (fun ψ m g => ?_) m, fun k l => E.eq (ap (ap h.hol l) k) (ap h.hol (k + l)) (fun ψ m g => ?_) m⟩ <;>
    simp [h.eq m g, E.τ_vec m g, AddChar.map_add_eq_mul, mul_assoc]

theorem Rel.mul (h : E.Rel r C t) (s) : E.Rel (s * r) C fun χ => E.𝒜.op (D.τ χ) (t χ) (E.R.ev χ s) := by
  obtain ⟨M, bd⟩ := h.hol.unif.bdd E.aff.unif
  have sp {χ} (m : χ ∈ E.U) := E.𝒜.op_spec (h.reg m)
  refine ⟨(E.𝒜.unifLim E.aff.unif _ (C := M) (fun χ m f => by grw [(sp m).2, bd χ m])
    (fun k => (approx_clm E.aff (D.hol_τ k) h.hol).unif.congr fun χ m => ((sp m).1 k).symm) (E.R.hol s)).approx, fun {χ} m g => ?_⟩
  refine (E.𝒜.ext _ (∑ σ, (E.vec χ σ).comp (.mul ℂ_[p] E.𝒜.R (E.R.ev χ r * C χ m σ))) (fun k => ?_) _).trans ?_
  · rw [(sp m).1, h.eq m g]; simp [E.τ_vec m g, mul_comm]
  · simp [mul_rotate (E.R.ev χ s)]

end Lvl
end ArtinSoluble.L.BerkovichSpaces.AffinoidInterpolation
