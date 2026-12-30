import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Positions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.GaussianForms
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod
section
variable {κ ρ B C : Type} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] [NontriviallyNormedField C]

theorem ev_minor (M : Matrix (κ ⊕ κ) (κ ⊕ ρ) C) (N a) (t : κ → C) :
    G.ev (LagrangianBundles.minor M N · a) t = (Matrix.of (Sum.elim (fun j => t j • M (.inr j) + M (.inl j)) fun i => N (a i))).det := by
  let f := (Matrix.detRowAlternating (n := κ ⊕ ρ) (R := C)).toMultilinearMap.currySum
  refine .trans ?_ (DFunLike.congr_fun (f.map_add_univ (fun j => t j • M (.inr j)) fun j => M (.inl j)) fun i => N (a i)).symm
  rw [MultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun J _ => (mul_comm _ _).trans <|
    (DFunLike.congr_fun (f.map_piecewise_smul t (fun j => M (Charts.sel J j)) J) fun i => N (a i)).symm.trans ?_
  refine DFunLike.congr_fun (congrArg f (funext fun j => ?_)) _
  by_cases m : j ∈ J <;> simp [m, Charts.sel]

theorem isGauss_of_det (i₀ : ρ) {β : ρ → B} {z : Finset κ → (ρ → ρ ⊕ ρ) → C} (c : C) (G₀ : Matrix (κ ⊕ ρ) (κ ⊕ ρ) C) (G₁ : κ → κ ⊕ ρ → C)
    (g : B → ρ ⊕ ρ → κ ⊕ ρ → C) (h : ∀ a t (u : C), u ^ Fintype.card ρ * G.ev (z · a) t =
      c * (G₀ + .of (Sum.elim (fun j => t j • G₁ j) fun i => u • g (β i) (a i))).det) : LagrangianBundles.IsGauss β z := by
  let M : Matrix (κ ⊕ κ) (κ ⊕ ρ) C := .of (Sum.elim (fun j => G₀ (.inl j)) G₁)
  let N : Matrix (ρ ⊕ ρ) (κ ⊕ ρ) C := .of fun k => g (k.elim β β) k
  obtain ⟨X, rfl⟩ : ∃ X : Matrix (κ ⊕ ρ) (κ ⊕ ρ) C, X.det = c := ⟨.diagonal (Pi.mulSingle (.inr i₀) c), by simp⟩
  have mul (J a) : LagrangianBundles.minor (M * X) (N * X) J a = X.det * LagrangianBundles.minor M N J a := by
    rw [LagrangianBundles.minor, LagrangianBundles.minor, mul_comm, ← Matrix.det_mul, Matrix.fromRows_mul]; rfl
  suffices ∀ a : LagrangianBundles.Bal β, (z · a.1) = (LagrangianBundles.minor (M * X) (N * X) · a.1) from
    fun P k => (congrArg (P.aeval ·) (funext fun k => congrFun (this k.2) k.1)).trans (k C _ _)
  refine fun ⟨a, bal⟩ => G.ev_injective fun t => ?_
  let Y : Matrix (κ ⊕ ρ) (κ ⊕ ρ) C := .of (Sum.elim (fun j => t j • M (.inr j) + M (.inl j)) fun i => N (a i))
  let Y' : Matrix (κ ⊕ ρ) (κ ⊕ ρ) C := .of (Sum.elim 0 fun i => G₀ (.inr i))
  have : (fun _ => G.ev (z · a) t) = fun u : C => X.det * (Y + u • Y').det :=
    Continuous.ext_on (dense_compl_singleton (0 : C)) continuous_const (by fun_prop) fun u (n : u ≠ 0) => by
      have : Y + u • Y' = .diagonal (Sum.elim 1 fun _ => u) * (G₀ + .of (Sum.elim (fun j => t j • G₁ j) fun i => u⁻¹ • g (β i) (a i))) := by
        ext (i | i) k <;> rw [Matrix.diagonal_mul] <;> simp [Y, Y', M, N, bal, mul_add, n, add_comm]
      rw [this, Matrix.det_mul, mul_left_comm, ← h]; simp [n]
  refine (congrFun this 0).trans ?_
  rw [zero_smul, add_zero, ← ev_minor]
  simp only [G.ev, mul, Finset.mul_sum, mul_assoc]
end

variable {p N : ℕ} [Fact p.Prime] {B : Base p} {K L : LimitField p} {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] {c : Cocycle N B K C} [B.Over L.toSubgroup] {χ : 𝔾 p → Cˣ} {δ : BlockCharacters N B L C}

namespace Space
variable (E : Space c) (h : c.IsBlk χ δ)
include h

theorem exists_col_of (v : B.PrimesAboveP L) (i) (x : Blk.H (δ v i)) :
    ∃ e, E.pre.IsCol L.toSubgroup χ (E.pre.slot ⟨v.emb, i⟩) e ∧ E.proj v.emb i _ (e ⟨v.emb, i⟩) = x :=
  (E.exists_col h.isChar ⟨v.emb, i⟩ fun u m => E.inc_mem (h.fits v i) x u ((B.fixingSubgroup_fld L _).ge m)).imp
    fun _ k => ⟨k.1, by rw [k.2, E.proj_inc (h.fits v i)]⟩

theorem exists_dual_rows : ∃ φ : (Multivectors.Slot N fun v : B.PrimesAboveP L => v.K) → Row p N → C,
    (∀ a, E.pre.IsRow L.toSubgroup χ (E.pre.slot ⟨a.1.emb, a.2.1⟩) (φ a)) ∧ ∀ e : _ → Row p N → E.V, (∀ a, e a ∈ E.cols) →
      ∀ a, E.pos δ (∑ b, φ b • e b) a = E.proj a.1.emb a.2.1 _ (e a ⟨a.1.emb, a.2.1⟩) := by
  classical
  choose u one eig using fun r : Row p N => exists_eig h.isChar.inv r fun l _ e => by
    obtain rfl : l = 1 := by simpa using congrArg Row.g e
    exact h.isChar.inv.map_one
  refine ⟨fun a r => if r ∈ orb L.toSubgroup (row a) then u (row a) r else 0, fun a => ⟨fun l m r => ?_, fun r n => if_neg ?_⟩, fun e m a => ?_⟩
  · simp only [smul_mem_orb m]
    split_ifs with k
    exacts [congrArg Units.val (eig _ l m r k), (smul_zero _).symm]
  · rintro ⟨l, m, rfl⟩; exact n (E.mem_orb.2 ⟨_, l, m, rfl⟩)
  · simp only [map_sum, Finset.sum_apply, E.pos_col (m _)]
    rw [Fintype.sum_eq_single a fun b n => by rw [if_neg (mt row_inj n), zero_smul], if_pos mem_orb_self, one, Units.val_one, one_smul]

end Space
end ArtinSoluble.L.Purity₂.Mod
