import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.PeriodRings
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K K' : PField p} {R S n m : Type} [NormedCommRing R] [NormedCommRing S]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

variable (K R n) in
abbrev ContinuousWeilRep : Type := weil K →ₜ* Matrix n n R

def cocycles {G : Type} [Group G] [TopologicalSpace G] (r : G → Matrix n n R) : Submodule R (G → n → R) where
  carrier := {z | Continuous z ∧ ∀ g h, z (g * h) = z g + r g *ᵥ z h}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun g h => by simp only [Pi.add_apply, a.2, b.2, Matrix.mulVec_add]; abel⟩
  smul_mem' t _ a := ⟨a.1.const_smul t, fun g h => by simp [a.2, Matrix.mulVec_smul]⟩

variable [Algebra (Unr p) R] [Algebra (Unr p) S] [Coef p R] [Coef p S] (ρ : ContinuousWeilRep K R n)

def tw (w : weil K) : (n → Per p R) →L[R] n → Per p R where
  toFun x i := ∑ j, ρ w i j • w.1 • x j
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' a x := by ext; simp [Finset.smul_sum, smul_comm w.1 a, smul_comm _ a]
  cont := continuous_pi fun i => continuous_finsetSum _ fun j _ =>
    (continuous_const_smul (ρ w i j)).comp ((continuous_const_smul (T := Per p R) w.1).comp (continuous_apply j))

theorem tw_apply (w x i) : tw ρ w x i = ∑ j, ρ w i j • w.1 • x j := rfl

def Z1 : Submodule R (weil K → n → Per p R) where
  carrier := {c | Continuous c ∧ ∀ v w, c (v * w) = c v + tw ρ v (c w)}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun g h => by simp only [Pi.add_apply, a.2, b.2, map_add]; abel⟩
  smul_mem' t _ a := ⟨a.1.const_smul t, fun g h => by simp [a.2]⟩

def cob : (n → Per p R) →ₗ[R] weil K → n → Per p R := .pi fun w => (tw ρ w).toLinearMap - .id

theorem cob_apply (x w) : cob ρ x w = tw ρ w x - x := rfl

def Coh : Type := Z1 ρ ⧸ (LinearMap.range (cob ρ)).comap (Z1 ρ).subtype
instance : AddCommGroup (Coh ρ) := Submodule.Quotient.addCommGroup _
instance : Module R (Coh ρ) := Submodule.Quotient.module _

def Coh.mk : Z1 ρ →ₗ[R] Coh ρ := Submodule.mkQ _

open Classical in
def cls (c : weil K → n → Per p R) : Coh ρ := if h : c ∈ Z1 ρ then Coh.mk ρ ⟨c, h⟩ else 0

def ofGal (z : K.fixingSubgroup → n → R) : Coh ρ := cls ρ fun w i => algebraMap R _ (z (weilToGalois w) i)

variable {ρ} {c c' : weil K → n → Per p R} {f : R →+* S}

theorem cls_eq (h : c ∈ Z1 ρ) : cls ρ c = Coh.mk ρ ⟨c, h⟩ := dif_pos h
theorem Coh.exists_cls (x : Coh ρ) : ∃ c ∈ Z1 ρ, cls ρ c = x :=
  let ⟨c, h⟩ := Submodule.mkQ_surjective _ x; ⟨c.1, c.2, (cls_eq c.2).trans h⟩
theorem cls_eq_zero (h : c ∈ Z1 ρ) : cls ρ c = 0 ↔ ∃ x, cob ρ x = c := by
  rw [cls_eq h]; exact Submodule.Quotient.mk_eq_zero _
@[simp] theorem cls_zero : cls ρ 0 = 0 := (cls_eq_zero (zero_mem _)).2 ⟨0, map_zero _⟩
theorem cls_add (h : c ∈ Z1 ρ) (k : c' ∈ Z1 ρ) : cls ρ (c + c') = cls ρ c + cls ρ c' := by
  rw [cls_eq h, cls_eq k, cls_eq (add_mem h k), ← map_add]; rfl
theorem cls_sub (h : c ∈ Z1 ρ) (k : c' ∈ Z1 ρ) : cls ρ (c - c') = cls ρ c - cls ρ c' := by
  rw [eq_sub_iff_add_eq, ← cls_add (sub_mem h k) k, sub_add_cancel]
theorem cls_smul (a : R) (h : c ∈ Z1 ρ) : cls ρ (a • c) = a • cls ρ c := by
  rw [cls_eq h, cls_eq (Submodule.smul_mem _ a h), ← map_smul]; rfl
theorem cls_eq_iff (h : c ∈ Z1 ρ) (k : c' ∈ Z1 ρ) : cls ρ c = cls ρ c' ↔ ∃ x, cob ρ x = c - c' := by
  rw [← sub_eq_zero, ← cls_sub h k, cls_eq_zero (sub_mem h k)]

structure Mor (f : R →+* S) (ρ : ContinuousWeilRep K R n) (ρ' : ContinuousWeilRep K' S m) where
  φ : weil K' →ₜ* weil K
  F : (n → Per p R) →SL[f] m → Per p S
  comm : ∀ w x, F (tw ρ (φ w) x) = tw ρ' w (F x)

namespace Mor
variable {ρ' : ContinuousWeilRep K' S m} (M : Mor f ρ ρ')
theorem mem (h : c ∈ Z1 ρ) : (fun w => M.F (c (M.φ w))) ∈ Z1 ρ' :=
  ⟨M.F.continuous.comp (h.1.comp M.φ.continuous), fun v w => by simp only [map_mul, h.2, map_add, M.comm]⟩
def oneCocyclesMap : Z1 ρ →ₛₗ[f] Z1 ρ' where
  toFun c := ⟨_, M.mem c.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ => M.F.map_add _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => M.F.map_smulₛₗ _ _)
irreducible_def map : Coh ρ →ₛₗ[f] Coh ρ' := Submodule.mapQ _ _ M.oneCocyclesMap <| by
  rintro ⟨_, h⟩ ⟨x, rfl : cob ρ x = _⟩
  exact ⟨M.F x, funext fun w => by simp [oneCocyclesMap, cob_apply, M.comm]⟩
theorem map_cls (h : c ∈ Z1 ρ) : M.map (cls ρ c) = cls ρ' fun w => M.F (c (M.φ w)) := by
  rw [cls_eq h, cls_eq (M.mem h), map_def]; rfl
end Mor

structure Over (f : R →+* S) (ρ : ContinuousWeilRep K R n) (ρ' : ContinuousWeilRep K S n) : Prop where
  hom : IsHom p f
  eq : ∀ w i j, f (ρ w i j) = ρ' w i j

namespace Over
variable {ρ' : ContinuousWeilRep K S n} (h : Over f ρ ρ')
def mor : Mor f ρ ρ' where
  φ := .id _
  F := { toFun x i := Per.map h.hom (x i)
         map_add' x y := by ext; simp
         map_smul' a x := by ext; simp
         cont := continuous_pi fun i => (Per.continuous_map h.hom).comp (continuous_apply i) }
  comm w x := by ext; simp [tw_apply, h.eq]
def map : Coh ρ →ₛₗ[f] Coh ρ' := h.mor.map
theorem mem (k : c ∈ Z1 ρ) : (fun w i => Per.map h.hom (c w i)) ∈ Z1 ρ' := h.mor.mem k
theorem map_cls (k : c ∈ Z1 ρ) : h.map (cls ρ c) = cls ρ' fun w i => Per.map h.hom (c w i) := h.mor.map_cls k
end Over

def IsPeriod (X : Matrix m n (Per p R)) (ρ : ContinuousWeilRep K R n) (ρ' : ContinuousWeilRep K R m) : Prop :=
  ∀ w i k, ∑ j, ρ w j k • X i j = ∑ j, ρ' w i j • w.1 • X j k

namespace IsPeriod
variable {ρ' : ContinuousWeilRep K R m} {X : Matrix m n (Per p R)} (h : IsPeriod X ρ ρ')
def mor : Mor (.id R) ρ ρ' where
  φ := .id _
  F := { toFun x := X *ᵥ x
         map_add' := X.mulVec_add
         map_smul' := X.mulVec_smul
         cont := continuous_const.matrix_mulVec continuous_id }
  comm w x := by
    ext i
    have := Finset.sum_congr (s₁ := .univ) rfl fun k _ => congrArg (· * w.1 • x k) (h w i k)
    simp only [Finset.sum_mul] at this
    rw [Finset.sum_comm, eq_comm, Finset.sum_comm] at this
    simpa [Matrix.mulVec, dotProduct, tw_apply, Finset.mul_sum, Finset.smul_sum] using this.symm
def mul : Coh ρ →ₗ[R] Coh ρ' := h.mor.map
include h in
theorem mem (k : c ∈ Z1 ρ) : (fun w => X *ᵥ c w) ∈ Z1 ρ' := h.mor.mem k
theorem mul_cls (k : c ∈ Z1 ρ) : h.mul (cls ρ c) = cls ρ' fun w => X *ᵥ c w := h.mor.map_cls k
end IsPeriod

structure Conj (s : Weil p) (ρ : ContinuousWeilRep K R n) (ρ' : ContinuousWeilRep K' R n) : Prop where
  conj_mem : ∀ w : weil K', s⁻¹ * w * s ∈ weil K
  eq : ∀ w, ρ ⟨_, conj_mem w⟩ = ρ' w

namespace Conj
variable {ρ' : ContinuousWeilRep K' R n} {s : Weil p} (h : Conj s ρ ρ')
def mor : Mor (.id R) ρ ρ' where
  φ := { toFun w := ⟨_, h.conj_mem w⟩
         map_one' := by simp
         map_mul' a b := by simp [mul_assoc]
         continuous_toFun := by fun_prop }
  F := { toFun x := s • x
         map_add' := smul_add s
         map_smul' a x := smul_comm s a x
         cont := continuous_const_smul s }
  comm w x := by
    ext i
    show s • tw ρ ⟨_, h.conj_mem w⟩ x i = tw ρ' w (s • x) i
    simp [tw_apply, h.eq, Finset.smul_sum, smul_comm s (_ : R), mul_smul]
def pull : Coh ρ →ₗ[R] Coh ρ' := h.mor.map
theorem mem (k : c ∈ Z1 ρ) : (fun w => s • c ⟨_, h.conj_mem w⟩) ∈ Z1 ρ' := h.mor.mem k
theorem pull_cls (k : c ∈ Z1 ρ) : h.pull (cls ρ c) = cls ρ' fun w => s • c ⟨_, h.conj_mem w⟩ := h.mor.map_cls k
end Conj

end ArtinSoluble.L.Blk
