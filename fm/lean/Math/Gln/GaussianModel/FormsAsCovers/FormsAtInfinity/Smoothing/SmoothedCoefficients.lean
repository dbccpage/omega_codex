import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.NewtonOperatorOrders
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.MatrixCoefficientDecay
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.LeafForms

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Matrix Asymptotics

attribute [-simp] Complex.coe_smul

variable {n k K : ℕ} {κ : Type} {H u t : ℝ} {c d : ℤ}

def clL (o e : Bool) (h : Flat n) : ExteriorFockSpace (Idx n) →ₗ[ℂ] ExteriorFockSpace (Idx n) where
  toFun w := clAt o e w h
  map_add' _ _ := by simp only [clAt, map_add, smul_add, sum_add_distrib]
  map_smul' c _ := by simp only [clAt, map_smul, smul_sum, RingHom.id_apply, smul_comm c]

lemma clL_apply (o e) (h : Flat n) (w) : clL o e h w = clAt o e w h := rfl

lemma clL_anticomm (o e e' : Bool) (h g : Flat n) (w) :
    clL false e h (clL o e' g w) + clL o e' g (clL false e h w) = (if o ∧ e = e' then tw e (h ⬝ᵥ g) else 0) • w := by
  have (a b : Period n) : cl false e a (cl o e' b w) + cl o e' b (cl false e a w) = if (o ∧ e = e') ∧ a = b then w else 0 := by
    cases o; simp [cl, ExteriorFockSpace.contract_contract (idx e a)]; simp [cl, ExteriorFockSpace.contract_wedge]
  simp only [clL_apply, clAt, map_sum, map_smul, smul_sum, smul_smul]
  rw [sum_comm (f := fun b a => (tw e' (g b) * _) • _)]
  simp only [← sum_add_distrib, mul_comm (tw e' (g _)), ← smul_add, this]
  by_cases p : o ∧ e = e'
  · obtain ⟨rfl, rfl⟩ := p; simp [dotProduct, sum_smul, -Fintype.sum_sum_type]
  · simp [p]

def word (l : ℝ) (x : Point n) : List (Bool × Flat n) → ExteriorFockSpace (Idx n) →ₗ[ℂ] ℂ
  | [] => .proj ∅
  | q :: L => word l x L ∘ₗ clL false q.1 (per false l x q.2)

lemma word_cons (l) (x : Point n) (q L w) : word l x (q :: L) w = word l x L (clL false q.1 (per false l x q.2) w) := rfl

lemma word_eq_zero (l) (x : Point n) (L : List _) {w : ExteriorFockSpace (Idx n)} (h : ∀ s : Finset _, s.card = L.length → w s = 0) : word l x L w = 0 := by
  induction L generalizing w with
  | nil => exact h ∅ rfl
  | cons q L p =>
    refine p fun s e => ?_
    rw [clL_apply, clAt, Finset.sum_apply]
    refine sum_eq_zero fun a _ => ?_
    by_cases m : idx q.1 a ∈ s <;> simp [cl, ExteriorFockSpace.contract_apply, m]; exact .inr (.inr (h _ (by simp [m, e])))

def Datum.unit (u : ℝ) (a : Datum k H) : ℝ := a.R ^ u * a.l ^ 2 / a.R ^ (4 * (k + 1))

lemma Datum.R_pos (a : Datum k H) : 0 < a.R := one_pos.trans_le a.radius

def Sharp (u : ℝ) (c : ℤ) (X : ℝ → κ → Forms (k + 2)) : Prop := ∀ d B, Deg d B → ∀ H,
  (fun a : κ × Datum k H => B (X a.2.R a.1) a.2.x ∅) =O[⊤] fun a => a.2.R ^ (c + d) * a.2.unit u

variable {X Y : ℝ → κ → Forms (k + 2)}

lemma Sharp.op {B} {j : ℤ} (s : Sharp u c X) (b : Deg d B) (h : c + d ≤ j := by omega) : Sharp u j fun R i => B (X R i) :=
  fun e A a H => add_sub_cancel c (j + e) ▸ s _ _ (a.mul b) H

lemma Sharp.add (s : Sharp u c X) (r : Sharp u c Y) : Sharp u c fun R i => X R i + Y R i :=
  fun d B b H => ((s d B b H).add (r d B b H)).congr_left (by simp)

lemma Sharp.zero : Sharp u c fun _ (_ : κ) => (0 : Forms (k + 2)) := fun _ _ _ _ => (isBigO_zero ..).congr_left (by simp)

inductive IsSizedCombination (u : ℝ) (σ : κ × Datum k H → ℝ) : (κ × Datum k H → ExteriorFockSpace (Idx (k + 2))) → Prop
  | of {c : ℤ} {X : ℝ → κ → Forms (k + 2)} (f : κ × Datum k H → ℂ) : Sharp u c X → f =O[⊤] (fun a => σ a / a.2.R ^ c) →
    IsSizedCombination u σ fun a => f a • X a.2.R a.1 a.2.x
  | zero : IsSizedCombination u σ fun _ => 0
  | add {v w : _} : IsSizedCombination u σ v → IsSizedCombination u σ w → IsSizedCombination u σ fun a => v a + w a

variable {σ ρ : κ × Datum k H → ℝ} {w : κ × Datum k H → ExteriorFockSpace (Idx (k + 2))}

lemma IsSizedCombination.empty (h : IsSizedCombination u σ w) : (w · ∅) =O[⊤] fun a => σ a * a.2.unit u := by
  induction h with
  | of f s b => exact (b.mul (s 0 1 .one H)).congr_right fun a => by have := a.2.R_pos; rw [add_zero]; field_simp
  | zero => exact isBigO_zero ..
  | add _ _ a b => exact a.add b

def Sized (ρ : κ × Datum k H → ℝ) (v : κ × Datum k H → Flat (k + 2)) : Prop :=
  ∀ u e σ w, IsSizedCombination u σ w → IsSizedCombination u (fun a => ρ a * σ a) fun a => clL false e (v a) (w a)

lemma Sized.add {v v'} (p : Sized ρ v) (q : Sized ρ v') : Sized ρ fun a => v a + v' a := fun u e σ w h => by
  simp only [clL_apply, clAt_add]; exact (p u e σ w h).add (q u e σ w h)

lemma Sized.sum {J} (s : Finset J) {v : J → _} (p : ∀ j, Sized ρ (v j)) : Sized ρ fun a => ∑ j ∈ s, v j a := by
  classical induction s using Finset.induction with
  | empty => exact fun _ _ _ _ _ => by simpa [clL_apply, clAt] using IsSizedCombination.zero
  | insert a s m h => simpa [m] using (p a).add h

lemma ActsWithDegree.sized {F} (g : ActsWithDegree (cliffordAction false) d F) {f : κ × Datum k H → ℂ} (b : f =O[⊤] fun a => ρ a / a.2.R ^ d) : Sized ρ fun a => f a • F a.2.x := by
  intro u e σ w h
  obtain ⟨B, g, q⟩ := g e
  induction h with
  | @of c X h s p =>
    convert IsSizedCombination.of (fun a => tw e (f a) * h a) (s.op g le_rfl) ((((IsBigO.of_bound' (f := fun a => tw e (f a)) (by simp)).trans b).mul p).congr_right
      (g₂ := fun a => ρ a * σ a / a.2.R ^ (c + d)) fun a => by rw [zpow_add₀ a.2.R_pos.ne']; ring) using 2 with a
    rw [map_smul, clL_apply, clAt_smul, q _ _ a.2.nat.mem, mul_comm, mul_smul]; rfl
  | zero => simpa using IsSizedCombination.zero
  | add _ _ a b => simpa using a.add b

def Datum.ratio (a : Datum k H) (j : Fin (k + 1)) : ℝ := a.R / a.l ^ if j = 0 then 2 else 1

open Datum in
lemma split (c : Flat (k + 2)) : ∃ (f : Fin (k + 1) → κ × Datum k H → ℂ) (v : _), Sized (·.2.R) v ∧
    (∀ j, Sized (fun a => a.2.R * a.2.ratio j) fun a => f j a • Sum.elim (a.2.b j.succ) 0) ∧
    ∀ a, per false a.2.l a.2.x c = v a + ∑ j, f j a • Sum.elim (a.2.b j.succ) 0 := by
  have up {f : Datum k H → ℂ} {g : Datum k H → ℝ} (h : f =O[⊤] g) : (fun a : κ × Datum k H => f a.2) =O[⊤] fun a => g a.2 := h.comp_tendsto le_top
  have ne (a : Datum k H) : (a.l : ℂ) ≠ 0 := lam_ne a
  have l : (fun a : Datum k H => (a.l : ℂ) ^ 2) =O[⊤] fun a => a.R := isBigO_top.2 ⟨H, fun a => by simpa [abs_of_pos a.R_pos] using a.near⟩
  have one (a : κ × Datum k H) : 1 = a.2.R / a.2.R ^ (1 : ℤ) := by simp [a.2.R_pos.ne']
  have s := (sym_g (ι := Datum k H)).mulVec (.const (c ∘ .inl))
  have p := (actsWithDegree_contraction_vector (d := 1) (fun i => steady_base (isBase_pCoord i)) (.inr ⟨le_rfl, rfl⟩)).sized ((up (bound (sym_t.dot s))).congr_right one)
  have q := Sized.sum univ fun j => (actsWithDegree_clifford_wV_vecMul j).sized (ρ := fun a : κ × Datum k H => a.2.R)
    (f := fun a => ((a.2.l : ℂ) • (c ∘ .inr) ᵥ* (gm a.2.x)⁻¹) ⬝ᵥ uV j a.2.x.2.1) (by
      rcases j with _ | j
      · exact (up (bound ((IsVectorSymbol.const (c ∘ .inr)).dot nat_p))).congr (by simp [uV, Tail.nat, pt, pS, lam, dotProduct_mulVec]) one
      · exact (up (l.mul (bound ((IsVectorSymbol.const (c ∘ .inr)).vecMul sym_i j)))).congr
          (fun a => by simp [uV, iS, pt, lam, vecMul_smul]; field_simp [ne a.2]) (by simp [wt]))
  refine ⟨fun j a => star (a.2.b j.succ) ⬝ᵥ gS a.2.pt *ᵥ c ∘ .inl, _, p.add q, fun j => ?_, fun ⟨_, a⟩ => ?_⟩
  · have dot {r : Datum k H → Fin (k + 2) → ℂ} (b : Bd r) : (fun a => r a ⬝ᵥ c ∘ .inl) =O[⊤] fun _ => (1 : ℝ) :=
      .fun_sum fun i _ => ((b i).const_mul_left _).congr_left fun _ => mul_comm ..
    have inv : (fun a : Datum k H => (a.l : ℂ)⁻¹) =O[⊤] fun a => a.l⁻¹ := .of_bound' (by simp)
    have : (fun a : Datum k H => star (a.b j.succ) ⬝ᵥ gS a.pt *ᵥ c ∘ .inl) =O[⊤] fun a => (a.l ^ if j = 0 then 2 else 1)⁻¹ := by
      split_ifs with h
      · exact ((inv.pow 2).mul (dot bd_tiny)).congr (fun a => by simp [h, gS, pt, lam, dotProduct_mulVec, vecMul_smul]; field_simp [ne a]) (by simp)
      · exact (inv.mul (dot (bd_flat (Datum.sym_b j.succ).star fun a => a.adapted.p j.succ_ne_zero))).congr
          (by simp [gS, pt, lam, dotProduct_mulVec, vecMul_smul]) (by simp)
    convert Sized.sum univ fun i => (actsWithDegree_contraction_vector (d := 2) (fun m => algebraMap_mem _ ((Pi.single i 1 : _ → ℂ) m)) (.inl le_rfl)).sized
      (ρ := fun a : κ × Datum k H => a.2.R * a.2.ratio j)
      ((up (this.mul (bd (Datum.sym_b j.succ) i))).congr_right fun a => by have := a.2.R_pos; unfold ratio; field_simp) using 2
    ext (_ | _) <;> simp only [Finset.sum_apply, Pi.smul_apply, Sum.elim_inl, Coef.algebraMap_apply] <;> simp [Pi.single_apply, pt]
  have full (s : Fin (k + 2) → ℂ) : s = (star (a.b 0) ⬝ᵥ s) • a.b 0 + ∑ j : Fin (k + 1), (star (a.b j.succ) ⬝ᵥ s) • a.b j.succ := by
    have : a.bᵀ * a.b.map star = 1 := mul_eq_one_comm.1 (Matrix.ext a.adapted.orth)
    rw [← Fin.sum_univ_succ fun j => (star (a.b j) ⬝ᵥ s) • a.b j]
    conv_lhs => rw [← one_mulVec s, ← this, ← mulVec_mulVec, mulVec_transpose, vecMul_eq_sum]
    rfl
  have full (s : Fin (k + 2) → ℂ) : s = (tau a.x ⬝ᵥ s) • a.x.2.1 + ∑ j : Fin (k + 1), (star (a.b j.succ) ⬝ᵥ s) • a.b j.succ := by
    have p := full a.x.2.1; simp only [a.adapted.p (Fin.succ_ne_zero _), zero_smul, sum_const_zero, add_zero] at p
    have o := congr(tau a.x ⬝ᵥ $p); rw [tau_p a.nat.mem, dotProduct_smul, smul_eq_mul] at o
    have z := congr(tau a.x ⬝ᵥ $(full s)); simp [dotProduct_sum, a.adapted.tau] at z
    refine (full s).trans (congrArg (· + _) ?_)
    rw [p, smul_smul, z]; congr 1; linear_combination star (a.b 0) ⬝ᵥ s * o
  ext (i | i)
  · simpa [per_false, gS, pt, lam, smul_mulVec, tS] using congr($(full (gS a.pt *ᵥ c ∘ .inl)) i)
  · simpa [per_false, sum_vecMul, smul_vecMul, inv_gm a.nat.mem, -Fintype.sum_option] using
      congr(($(sum_w a.x.2.1 ((a.l : ℂ) • (c ∘ .inr) ᵥ* (gm a.x)⁻¹)) ᵥ* gm a.x) i).symm

lemma IsSizedCombination.word (L : List (Bool × Flat (k + 2))) (F : Finset (Bool × Fin (k + 1))) (h : IsSizedCombination u σ w)
    (z : ∀ q ∉ F, ∀ a, clL false q.1 (Sum.elim (a.2.b q.2.succ) 0) (w a) = 0) :
    (fun a => word a.2.l a.2.x L (w a)) =O[⊤] fun a => (∏ q ∈ F, a.2.ratio q.2) * (a.2.R ^ L.length * σ a * a.2.unit u) := by
  induction L generalizing F σ w with
  | nil =>
    refine ((IsBigO.finsetProd (s := F) (f := fun _ _ => (1 : ℂ)) (g := fun q (a : κ × Datum k H) => a.2.ratio q.2) fun q _ =>
      isBigO_top.2 ⟨H, fun ⟨_, a⟩ => ?_⟩).mul h.empty).congr (by simp [Tail.word]) (by simp)
    have := a.R_pos; have := one_pos.trans_le a.one
    rw [norm_one, Datum.ratio, Real.norm_of_nonneg (by positivity), ← mul_div_assoc, one_le_div (by positivity)]
    exact (pow_le_pow_right₀ a.one (by split_ifs <;> omega)).trans a.near
  | cons q L p =>
    obtain ⟨f, v, r, s, e⟩ := split (κ := κ) (H := H) q.2
    have anti (e e' h g) (w : ExteriorFockSpace (Idx (k + 2))) : clL false e h (clL false e' g w) = -clL false e' g (clL false e h w) :=
      eq_neg_of_add_eq_zero_left ((clL_anticomm ..).trans (by simp))
    refine (((p F (r u q.1 σ w h) fun j m a => by simp [anti j.1, z j m a]).congr_right fun a => by simp only [List.length_cons]; ring).add
      (IsBigO.fun_sum (s := univ) (A := fun j a => Tail.word a.2.l a.2.x L (clL false q.1 (f j a • Sum.elim (a.2.b j.succ) 0) (w a)))
        fun j _ => ?_)).congr_left fun a => ?_
    · have sm (c : ℂ) (h) (w : ExteriorFockSpace (Idx (k + 2))) : clL false q.1 (c • h) w = tw q.1 c • clL false q.1 h w := clAt_smul ..
      by_cases m : (q.1, j) ∈ F; swap
      · exact (isBigO_zero ..).congr_left fun a => by rw [sm, z _ m a]; simp
      refine (p (F.erase (q.1, j)) (s j u q.1 σ w h) fun i o a => ?_).congr_right fun a => by rw [← mul_prod_erase _ _ m, List.length_cons]; ring
      by_cases y : i = (q.1, j)
      · subst y; rw [sm, map_smul, self_eq_neg.1 (anti ..), smul_zero]
      · rw [anti, z i (by simpa [y] using o) a]; simp
    · rw [← map_sum, ← map_add, word_cons, e, clL_apply _ _ (_ + _), clAt_add]; congr 2
      exact (map_sum (AddMonoidHom.mk' _ (clAt_add false q.1 (w a))) _ _).symm

theorem Sharp.word (s : Sharp u c X) (g : ∀ R i, IsDegree K (X R i)) (L H) : (fun a : κ × Datum k H => word a.2.l a.2.x L (X a.2.R a.1 a.2.x))
    =O[⊤] fun a => a.2.R ^ u * a.2.R ^ c * a.2.R ^ K / (a.2.R * a.2.l) ^ (2 * (k + 1)) := by
  by_cases e : L.length = K; swap
  · exact (isBigO_zero ..).congr_left fun a => (word_eq_zero _ _ _ fun s h => g _ _ _ s (h ▸ e)).symm
  refine ((IsSizedCombination.of (H := H) (σ := fun a => a.2.R ^ c) (fun _ => 1) s (.of_bound' (.of_forall fun a => by
    rw [div_self (zpow_pos a.2.R_pos _).ne']; simp))).word L univ (by simp)).congr (by simp) fun a => ?_
  have := a.2.R_pos; have := one_pos.trans_le a.2.one
  simp [Fintype.prod_prod_type, Fin.prod_univ_succ, Datum.ratio, Datum.unit, e, -prod_div_distrib, div_pow]; field_simp; ring

end FormsAsCovers.Infinity.Tail
