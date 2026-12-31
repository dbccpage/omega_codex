import Gln.GaussianModel.AllRanks.Transport.UltrafilterLimit
import Gln.GaussianModel.AllRanks.Transport.Defs
import Gln.GaussianModel.AllRanks.Families.Koszul

noncomputable section
namespace Grand.Transport
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Converse
open Submodule (span)
open scoped ENNReal

variable {R R' ι U : Type} [OpField R] [OpField R'] [AddCommGroup U] (φ : R →+* R') {N : Submodule Rᵐᵒᵖ (ι → R)}

theorem push_span (S : Set (ι → R)) : Mx.push φ (span Rᵐᵒᵖ S) = span R'ᵐᵒᵖ ((fun x i => φ (x i)) '' S) :=
  le_antisymm (Mx.push_le.2 fun _ => Variety.map_mem_span φ (φ.toAddMonoidHom.compLeft ι) fun _ _ => funext fun _ => map_mul φ ..)
    (Submodule.span_mono (Set.image_mono Submodule.subset_span))

theorem fg_push (h : N.FG) : (Mx.push φ N).FG := by obtain ⟨t, rfl⟩ := h; rw [push_span]; exact Submodule.fg_span (t.finite_toSet.image _)

theorem Rk_push_le (N N' : Submodule Rᵐᵒᵖ (ι → R)) : Rk (Mx.push φ N) (Mx.push φ N') ≤ Rk N N' :=
  (Variety.Rk_image_le φ (φ.toAddMonoidHom.compLeft ι) (fun _ _ => funext fun _ => map_mul φ ..) N fun _ => Mx.mem_push φ).trans (by simp)

theorem Rk_push [Fintype ι] (N : Submodule Rᵐᵒᵖ (ι → R)) : Rk (Mx.push φ N) ⊥ = Rk N ⊥ := by
  refine le_antisymm (by simpa using Rk_push_le φ N ⊥) (ENNReal.le_of_add_le_add_left (Rk.ne_top ⊤ N) ?_)
  rw [Rk.add_of_le le_top bot_le, Rk_top_pi, ← Rk_top_pi (A := R'), ← Rk.add_of_le (Y := Mx.push φ N) le_top bot_le]
  exact add_le_add (by simpa using Rk_push_le φ ⊤ N) le_rfl

theorem mod_injective {X Y : (lin R).Sub ι} (e : mod X = mod Y) : X = Y := SetLike.ext fun x => (SetLike.ext_iff (A := Submodule _ _)).1 e x

theorem Rk_mod [Fintype ι] (X : (lin R).Sub ι) : Rk (mod X) ⊥ = .ofReal (rk X) := by
  classical
  suffices ∀ (t : Finset ι) (X : (lin R).Sub ι), (∀ x ∈ X, ∀ i ∉ t, x i = 0) → Rk (mod X) ⊥ = .ofReal (rk X) from this .univ X (by simp)
  intro t
  induction t using Finset.induction with
  | empty =>
    intro X h
    have z x (m : x ∈ X) : x = 0 := funext fun i => h x m i (by simp)
    rw [show mod X = ⊥ from bot_unique z, show X = ⊥ from bot_unique z]; simp [rk_bot]
  | insert i t _ ih =>
    intro X h
    obtain ⟨e, m, r, l⟩ := exists_line (X.map (.pull fun _ : Unit => i))
    obtain ⟨y, k, eq⟩ := Lin.Sub.mem_map.1 m
    rw [← Rk.map_add_ker (.proj i), ← rk_exact (.pull fun _ : Unit => i), ENNReal.ofReal_add (rk_nonneg _) (rk_nonneg _), ← r, add_comm,
      ← ih (X ⊓ .ker (.pull fun _ : Unit => i)) fun x m j n => (eq_or_ne j i).elim (fun e => by simpa [e, funext_iff] using (Lin.Sub.mem_inf.1 m).2) fun e => h x m.1 j (by simp [e, n]), show (mod X).map (.proj i) = img e from le_antisymm
        (Submodule.map_le_iff_le_comap.2 fun x n => mem_img.2 ⟨_, (l (fun _ => x i) (Lin.Sub.mem_map.2 ⟨x, n, by simp⟩)).symm⟩)
        (img_le.2 ⟨y, k, by simpa using congrFun eq ()⟩), Rk_img]
    congr 2; ext; simp [funext_iff]

@[simp] theorem toReal_Rk_mod [Fintype ι] (X : (lin R).Sub ι) : (Rk (mod X) ⊥).toReal = rk X := by rw [Rk_mod, ENNReal.toReal_ofReal (rk_nonneg _)]

def toSub [Fintype ι] (N : Submodule Rᵐᵒᵖ (ι → R)) : (lin R').Sub ι := ⨆ ξ : N, line fun i => φ (ξ.1 i)

theorem toSub_le [Fintype ι] {X} : toSub φ N ≤ X ↔ ∀ ξ ∈ N, (fun i => φ (ξ i)) ∈ X := iSup_le_iff.trans (by simp)

theorem mod_toSub [Fintype ι] (h : N.FG) : mod (toSub φ N) = Mx.push φ N :=
  le_antisymm ((toSub_le φ (X := ⟨_, _, fg_push φ h, rfl⟩)).2 fun _ => Mx.mem_push φ) (Mx.push_le.2 ((toSub_le φ).1 le_rfl))

theorem mod_spread [Fintype ι] {Φ : Type} {S : Set Φ} (f : S.Finite) (ρ : Φ → ι → Op (lin R)) :
    mod (spread ρ S ((⊤ : (lin R).Sub Unit).map (.pull fun _ => ()))) = span Rᵐᵒᵖ ((fun f i => ofOp R (ρ f i)) '' S) := by
  refine le_antisymm ((spread_le_iff (L := lin R) (Y := ⟨_, _, Submodule.fg_span (f.image fun f i => ofOp R (ρ f i)), rfl⟩)).2 fun f m x k => ?_)
    (Submodule.span_le.2 (Set.image_subset_iff.2 fun f m => ?_))
  · obtain ⟨x, -, rfl⟩ := Lin.Sub.mem_map.1 k
    refine Set.mem_of_eq_of_mem (funext fun i => (op_apply ..).trans (by simp)) ((span Rᵐᵒᵖ _).smul_mem (.op (x ())) (Submodule.subset_span (Set.mem_image_of_mem _ m)))
  · exact Eq.subst (motive := (· ∈ spread ρ S _)) (funext fun i => (op_apply (ρ f i) 1).trans (mul_one _))
      (mem_spread (ρ := ρ) (x := fun _ => 1) m (Lin.Sub.mem_map.2 ⟨1, Lin.Sub.mem_top, by simp⟩))

variable (R) in
def cut (m : ℕ) : (ℕ → R) →ₗ[Rᵐᵒᵖ] Fin m → R := .funLeft _ _ Fin.val

@[simp] theorem cut_apply (m ξ k) : cut R m ξ k = ξ k := rfl

def Seen (m : ℕ) (M : Submodule Rᵐᵒᵖ (ℕ → R)) : Prop := ∀ ξ ∈ M, (∀ k < m, ξ k = 0) → ξ = 0

variable {M M' : Submodule Rᵐᵒᵖ (ℕ → R)} {m k : ℕ}

theorem cut_push : (Mx.push φ M).map (cut R' m) = Mx.push φ (M.map (cut R m)) := by
  simp only [Mx.push, Submodule.map_span, Submodule.map_coe, Set.image_image]; rfl

namespace Seen
variable (h : Seen m M)
include h

theorem mono (l : m ≤ k) : Seen k M := fun ξ p z => h ξ p fun i n => z i (n.trans_le l)

theorem eq {ξ ζ} (a : ξ ∈ M) (b : ζ ∈ M) (e : ∀ k < m, ξ k = ζ k) : ξ = ζ := sub_eq_zero.1 (h _ (sub_mem a b) fun k l => sub_eq_zero.2 (e k l))

theorem Rk_cut : Rk (M.map (cut R m)) ⊥ = Rk M ⊥ := by
  rw [← Rk.map_add_ker (cut R m) M, show M ⊓ (cut R m).ker = ⊥ from bot_unique fun ξ p => h ξ p.1 fun k l => congrFun p.2 ⟨k, l⟩]; simp

theorem push : Seen m (Mx.push φ M) := fun ξ p z => funext fun k => by
  have e := Rk.map_add_ker (.funLeft R'ᵐᵒᵖ R' (Fin.castAdd (n := m) (k + 1))) ((Mx.push φ M).map (cut R' _))
  rw [← Submodule.map_comp, show _ ∘ₗ cut R' _ = cut R' m from rfl, cut_push, cut_push, Rk_push, Rk_push, (h.mono le_self_add).Rk_cut, ← h.Rk_cut] at e
  exact congrFun (saturated_bot_pi ((ENNReal.add_right_inj (Rk.ne_top _ _)).1 (e.trans (add_zero _).symm))
    ⟨(cut_push φ).le ⟨ξ, p, rfl⟩, funext fun i => z i i.2⟩) ⟨k, by omega⟩

theorem Rk_push : Rk (Mx.push φ M) ⊥ = Rk M ⊥ := by rw [← (h.push φ).Rk_cut, cut_push, Transport.Rk_push, h.Rk_cut]

theorem mem {ξ} (p : ∀ k, cut R k ξ ∈ M.map (cut R k)) : ξ ∈ M := by
  choose ζ p e using p
  refine Set.mem_of_eq_of_mem (funext fun k => (congrFun (e (m + k + 1)) ⟨k, by omega⟩).symm.trans (congrFun (h.eq (p _) (p m) fun i l => ?_) k)) (p m)
  exact (congrFun (e (m + k + 1)) ⟨i, by omega⟩).trans (congrFun (e m) ⟨i, l⟩).symm

end Seen

variable (R) in
structure Filt (χ : Chow U →ₗ[ℝ] ℝ) where
  M : (Val U → ℝ) → Submodule Rᵐᵒᵖ (ℕ → R)
  exact : ExactFrom M 0
  fg {P} : IsPolytope P → (M P).FG
  rank {P} : IsPolytope P → (Rk (M P) ⊥).toReal = χ (Chow.ch P)
  seen {P} : IsPolytope P → ∃ m, Seen m (M P)

theorem saturated_of_fg (h : N.FG) : Saturated N := sup_bot_eq N ▸ Saturated.sup_of_field (Y := ⊥) (saturated_bot_pi (A := R) (ι := ι)) h

theorem inf_le_push (f : M.FG) (f' : M'.FG) (g : (M ⊓ M').FG) (h : Seen m (M ⊔ M')) : Mx.push φ M ⊓ Mx.push φ M' ≤ Mx.push φ (M ⊓ M') := by
  have k N (l : N ≤ M ⊔ M') : Rk (Mx.push φ N) ⊥ = Rk N ⊥ := Seen.Rk_push (m := m) φ fun ξ p => h ξ (l p)
  have e := Rk.sup_add_inf (X := Mx.push φ M) (Y := Mx.push φ M') bot_le
  rw [k M le_sup_left, k M' le_sup_right, ← Rk.sup_add_inf (X := M) (Y := M') bot_le, ← Mx.push_sup, k (M ⊔ M') le_rfl,
    ENNReal.add_right_inj (Rk_ne_top (f.sup f') ⊥), ← k (M ⊓ M') inf_le_sup] at e
  have l : Mx.push φ (M ⊓ M') ≤ Mx.push φ M ⊓ Mx.push φ M' := le_inf (Mx.push_mono _ inf_le_left) (Mx.push_mono _ inf_le_right)
  exact (Gauge.Closed.eq_of_le (saturated_of_fg (fg_push φ g)) l bot_le e.le (Rk_ne_top (fg_push φ g) ⊥)).ge

def Filt.push {χ : Chow U →ₗ[ℝ] ℝ} (F : Filt R χ) : Filt R' χ where
  M P := Mx.push φ (F.M P)
  fg p := fg_push φ (F.fg p)
  rank p := (F.seen p).elim fun _ h => by rw [h.Rk_push, F.rank p]
  seen p := (F.seen p).imp fun _ h => h.push φ
  exact := ⟨F.exact.polytope, fun p q l => Mx.push_mono _ (F.exact.mono p q l), fun p q r => (Mx.push_mono _ (F.exact.sup p q r)).trans (Mx.push_sup _).le, fun {P Q} p q r => by
    have a := F.exact.sup_eq p q r
    have b := F.exact.inf_eq p q r
    simp only [zero_add] at a b ⊢
    obtain ⟨m, h⟩ := F.seen (P := P ⊔ Q) (p.sup q)
    rw [b]; exact inf_le_push φ (F.fg p) (F.fg q) (b ▸ F.fg r) (a ▸ h)⟩

end Grand.Transport
