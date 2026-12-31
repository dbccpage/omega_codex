import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts.FontaineRings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts.PolarParts
set_option linter.unusedSectionVars false
open TensorProduct Matrix
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineLifts
section
variable {k A A' B G W ν N : Type} [NormedField k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing A'] [Algebra k A']
  [Module.Finite k A] [Fintype ν] [DecidableEq ν] [Group G] [TopologicalSpace G] [R : Aug k A] {F : Fund k B G ν} {U : G → Matrix ν ν A}
  {ψ : G → ν → A} {Y : Matrix ν ν (A ⊗[k] B)} [AddCommGroup N] [Module A' N]

theorem Fund.Iso.entry (h : F.Iso U (diagonal <| ψ ·) Y F.E) (g i j) : ∑ l, U g i l • tm A (F.σ g) (Y l j) = ψ g j • Y i j :=
  (inc_mul ..).symm.trans ((congrFun₂ (h.eq g) i j).trans (mul_diag ..))

theorem Fund.Iso.column (h : F.Iso U (diagonal <| ψ ·) Y F.E) (hU : F.Rep U) {j} (r : ∀ g, R.r (ψ g j) = F.χ j g) (γ : W → G) (M : Submodule k B)
    (st : ∀ w, ∀ b ∈ M, F.σ (γ w) b ∈ M) (H : ∀ i, ∀ b ∈ F.E, (∀ w, ((F.χ i / F.χ j) (γ w) : k) • F.σ (γ w) b - b ∈ M) → b ∈ M) (i μ) : co μ (Y i j) ∈ M := by
  refine devissage k (fun I => ∀ φ : A →ₗ[k] k, (∀ x ∈ I, φ x = 0) → ∀ i, co φ (Y i j) ∈ M) ⊤ (fun φ h i => by induction Y i j <;> simp [add_mem, *])
    (fun I _ J μ ϑ C ih φ z i => H i _ (h.mem i j φ) fun w => ?_) μ (by simp) i
  have key {y : A ⊗[k] B} (m : ∀ φ : A →ₗ[k] k, (∀ x ∈ I, φ x = 0) → co φ y ∈ M) (a) : M.mkQ (co φ (a • y)) = R.r a • M.mkQ (co φ y) := by
    have c (a) (y : A ⊗[k] B) : co (φ ∘ₗ .mulLeft k a) y = co φ (a • y) := by induction y <;> simp [smul_tmul', *]
    have := m (φ ∘ₗ .mulLeft k (a - algebraMap k A (R.r a))) fun x h => z _ (C.ker _ (I.mul_mem_left _ h) ((C.small x h _).trans (by simp)))
    rw [c, sub_smul, algebraMap_smul, map_sub, map_smul _ (R.r a)] at this
    exact (Submodule.Quotient.eq M).2 this
  have e := congrArg (M.mkQ <| co φ ·) (h.entry (γ w) i j)
  have s (l) := key (y := tm A (F.σ (γ w)) (Y l j)) fun φ h => by rw [coord_tensorMap]; exact st w _ (ih φ h l)
  simp only [map_sum, s, key fun φ h => ih φ h i, hU.entry, r, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at e
  rw [← M.ker_mkQ, LinearMap.mem_ker, map_sub, map_smul, div_val, div_eq_inv_mul, mul_smul, ← coord_tensorMap, e, inv_smul_smul₀ (Units.ne_zero _), sub_self]

theorem exists_extend (f : A →ₐ[k] A') (Φ : B →+ N) (h : ∀ (a : k) b, Φ (a • b) = algebraMap k A' a • Φ b) : ∃ Ψ : A ⊗[k] B →+ N, (∀ (a : A) x, Ψ (a • x) = f a • Ψ x) ∧ Ψ 1 = Φ 1 ∧
    ∀ (w : N →ₗ[A'] N) (c : A') (σ : B →ₐ[k] B) x, (∀ μ, w (Φ (co μ x)) = c • Φ (σ (co μ x))) → w (Ψ x) = c • Ψ (tm A σ x) := by
  obtain ⟨Ψ, e⟩ : ∃ Ψ : A ⊗[k] B →+ N, ∀ a b, Ψ (a ⊗ₜ b) = f a • Φ b := ⟨liftAddHom (((smulAddHom A' N).comp f.toAddMonoidHom).compl₂ Φ) fun t a b => by
    change f (t • a) • Φ b = f a • Φ (t • b); rw [h, map_smul, Algebra.smul_def, mul_comm, mul_smul], fun _ _ => rfl⟩
  exact ⟨Ψ, fun a x => by induction x <;> simp [smul_tmul', mul_smul, *], (e 1 1).trans (by simp), fun w c σ x H =>
    co_ind x (fun x => w (Ψ x) = c • Ψ (tm A σ x)) (by simp +contextual) fun a μ => by rw [tensorMap_tmul₃, e, e, map_smul, H, smul_comm]⟩
end

open PadicHodge (Qp)
open P (BdRScalarExtension toPadicComplex₂)
open Blk
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ν A₀ A : Type} [CommRing A₀] [Algebra (Qp p) A₀] [Module.Finite (Qp p) A₀]
  [R : Aug (Qp p) A₀] [Fintype ν] [DecidableEq ν] {χ : ν → K.fixingSubgroup →ₜ* (Qp p)ˣ}
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] (f : A₀ →ₐ[Qp p] A)

structure Column {B : Type} [CommRing B] [Algebra (Qp p) B] (F : Fund (Qp p) B K.fixingSubgroup ν) (j : ν) (m : Emb p K → ℕ) where
  l : Per p ℂ_[p]
  ne : l ≠ 0
  eq : ∀ w : weil K, w.1 • l = toPadicComplex₂ (∏ σ : Emb p K, σ (recip w) ^ m σ) • l
  Ψ : A₀ ⊗[Qp p] B →+ Per p A
  smul : ∀ (a : A₀) x, Ψ (a • x) = f a • Ψ x
  one : Ψ 1 = Per.map (isHom_scalarMap p A) l
  act : ∀ {U Y} {ψ : _ → ν → A₀}, F.Iso U (diagonal <| ψ ·) Y F.E → F.Rep U → (∀ g, R.r (ψ g j) = F.χ j g) → ∀ (w : weil K) i,
    w.1 • Ψ (Y i j) = algebraMap _ A (∏ σ : Emb p K, σ (recip w) ^ m σ) • Ψ (tm A₀ (F.σ (weilToGalois w)) (Y i j))

theorem exists_column (p2 : p ≠ 2) {n : ν → Emb p K → ℤ} (ty : ∀ i, HasType (χ i) (n i)) (j) (m : Emb p K → ℕ) (le : ∀ i σ, n i σ - n j σ ≤ m σ) :
    Nonempty (Column f (fund χ) j m) := by
  obtain ⟨F⟩ := nonempty_frame K p2
  obtain ⟨l, ne, eq⟩ := exists_eigen F p2 m
  obtain ⟨Φ, hΦ⟩ := exists_mul l F p2
  have s (a : Qp p) (x) : Per.map (isHom_scalarMap p A) (toPadicComplex₂ a • x) = algebraMap _ A a • Per.map (isHom_scalarMap p A) x := by rw [Per.map_smul, ← cp_coe_eq_algebraMap (R := A)]; rfl
  obtain ⟨Ψ, a, b, c⟩ := exists_extend f ((Per.map (isHom_scalarMap p A)).toAddMonoidHom.comp Φ.toAddMonoidHom) fun a b =>
    (congrArg (Per.map (isHom_scalarMap p A)) (Φ.map_smulₛₗ a b)).trans (s ..)
  have tw (w : weil K) {b y} (h : Rel l b y) := h.tw ((one_smul ℂ_[p] _).trans (eq w))
  refine ⟨l, ne, eq, Ψ, a, b.trans (congrArg (Per.map (isHom_scalarMap p A)) (hΦ _ _ (rel_one l))), fun h hU r w i => c (DistribSMul.toLinearMap A _ w.1) _ _ _ fun μ => ?_⟩
  obtain ⟨y, e⟩ := h.column hU r weilToGalois (poles l) (fun w b ⟨_, h⟩ => ((poles l).smul_mem_iff (by simp [Finset.prod_eq_zero_iff])).1 ⟨_, tw w h⟩)
    (fun i b => ((ty i).div (ty j)).mem_poles (m := (m ·)) F p2 (le i) (by simpa only [mono, zpow_natCast] using eq)) i μ
  have := congrArg (Per.map (isHom_scalarMap p A)) (hΦ _ _ (tw w e))
  rw [Φ.map_smulₛₗ, s, one_smul, ← hΦ _ _ e, Per.map_act] at this
  exact this.symm

end ArtinSoluble.L.Crys.CrystallineLifts
