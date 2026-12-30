import Gln.GaussianModel.Arakelov.GradedModules.KoszulEstimates
import Gln.GaussianModel.Arakelov.GradedModules.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Graded.Mod
open Finset Function
open QuaternionForms (Gauge)
open scoped ENNReal NNReal
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r : ℕ} (μ : Gauge Λ) (x : 𝒜.Axes r) (c : ℕ) {S T : 𝒜.Mod Λ} {a : G}

def Splits (I J : T.Sub) : Prop := J ≤ I ∧
  ∀ j, ∃ p : (T.twist (-(c • x.unit))).Hom T, ∀ a m, p a m ∈ J a ∧ (m ∈ I _ → p a m = T.act _ _ (x.form j ^ c) m)

def upper (I : T.Sub) (k : ℕ) (a : G) : ℝ≥0∞ :=
  μ (.pi .univ (fun U => if k ≤ #U then I (x.from a U) else ⊥) ⊓ (T.koszul x.form (x.from a)).ker) (.map (T.koszul x.form (x.from a)) (.pi .univ fun _ => I _))

theorem Sub.koszulInexactness_sub_le_upper (I : T.Sub) : I.mod.koszulDefect μ x a ≤ upper μ x I 0 a := by
  refine μ.le_of_map (.pi fun U => I.incl _ ∘ₗ .proj U) (fun m z => ⟨by simp, funext fun U => ?_⟩) fun m _ ⟨b, h, e⟩ =>
    ⟨fun U => ⟨b U, h U trivial⟩, funext fun U => Subtype.ext ((I.incl.koszul ..).trans (congrFun e U))⟩
  exact (I.incl.koszul m U).symm.trans congr(($z U).1)

theorem upper_top (I : T.Sub) : upper μ x I (r + 2) a = 0 := μ.eq_zero fun m h => by
  have (U : Finset (Fin (r + 1))) : ¬r + 2 ≤ #U := by have := U.card_le_univ; simp at this; omega
  obtain rfl : m = 0 := funext fun U => by simpa [this] using h.1 U trivial
  exact zero_mem _

theorem upper_le {I : T.Sub} (φ : S.Hom T) (l : φ.range ≤ I) (k) :
    upper μ x I k a ≤ ∑ U, μ (I (x.from a U)) (φ _).range + (upper μ x φ.ker (k + 1) a + S.koszulDefect μ x a) := by
  let f : (∀ U, S (x.from a U)) →ₗ[Λ] ∀ U, T (x.from a U) := .pi fun U => φ _ ∘ₗ .proj U
  let d := S.koszul x.form (x.from a)
  have comm (m) : f (d m) = T.koszul x.form _ (f m) := funext (φ.koszul m)
  let P : Submodule Λ (∀ U, S (x.from a U)) := .pi .univ fun U => if k ≤ #U then ⊤ else ⊥
  refine (μ.le_inf_add _ (P.map f) _).trans (add_le_add ?_ ?_)
  · refine (μ.mono inf_le_left (Y' := .pi .univ fun U => if k ≤ #U then (φ _).range else ⊥) fun m h => ?_).trans ((μ.pi ..).trans_le (sum_le_sum fun U _ => by split_ifs <;> simp))
    have (U : Finset _) : ∃ s, s ∈ (if k ≤ #U then ⊤ else ⊥ : Submodule Λ (S (x.from a U))) ∧ φ _ s = m U := by have := h U trivial; by_cases k ≤ #U <;> simp_all only [ite_true, ite_false] <;> simp_all
    choose s p e using this
    exact ⟨s, fun U _ => p U, funext e⟩
  let Z := P ⊓ (f ∘ₗ d).ker
  let K : Submodule Λ (∀ U, S (x.from a U)) := .pi .univ fun _ => φ.ker _
  refine (μ.le_of_onto f (X' := Z) (Y' := K ⊔ d.range) ?_ ?_).trans ((μ.triangle _ (K ⊔ d.ker) _).trans (add_le_add ?_ ((μ.sup_sup ..).trans (by rw [μ.self, zero_add]; rfl))))
  · rintro _ ⟨⟨-, z⟩, s, p, rfl⟩; exact ⟨s, ⟨p, (comm s).trans z⟩, rfl⟩
  · intro _ h
    obtain ⟨u, p, _, ⟨s, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
    exact ⟨f s, fun U _ => l _ ⟨_, rfl⟩, by rw [map_add, show f u = 0 from funext (p · trivial), zero_add, comm]⟩
  refine μ.le_of_map d (fun m ⟨p, z⟩ => ⟨fun U _ => ?_, S.koszul_sq m⟩) fun m _ ⟨s, p, e⟩ =>
    Submodule.mem_sup.2 ⟨s, p, m - s, (map_sub d ..).trans (sub_eq_zero.2 e.symm), by simp⟩
  dsimp only; split_ifs with h
  · exact congrFun z U
  refine (S.koszul_apply ..).trans (sum_eq_zero fun j n => ?_)
  have := card_erase_add_one n
  rw [show m (U.erase j) = 0 by simpa [show ¬k ≤ #(U.erase j) by omega] using p (U.erase j) trivial]; simp

variable (Λ) in
structure Step where
  M : 𝒜.Mod Λ
  I : M.Sub
  p : Fin (r + 1) → (M.twist (-(c • x.unit))).Hom M
  mem : ∀ j a m, p j a m ∈ I a
  eq : ∀ j a m, m ∈ I _ → p j a m = M.act _ _ (x.form j ^ c) m

namespace Step
variable {x c} (s : Step Λ x c) {ε : ℝ≥0∞} {n : ℕ}

def onto : (pi fun _ : Fin (r + 1) => s.M.twist (-(c • x.unit))).Hom s.M := ∑ j, (s.p j).comp (.eval _ j)
theorem onto_apply (m) : s.onto a m = ∑ j, s.p j a (m j) := by simp [onto]
theorem onto_single (j m) : s.onto a (Pi.single j m) = s.p j a m := by rw [onto_apply, Fintype.sum_eq_single j] <;> simp +contextual
theorem onto_mem (m) : s.onto a m ∈ s.I a := s.onto_apply m ▸ sum_mem fun _ _ => s.mem ..

def back (j : Fin (r + 1)) : ((pi fun _ : Fin (r + 1) => s.M.twist (-(c • x.unit))).twist (-(c • x.unit))).Hom (pi fun _ : Fin (r + 1) => s.M.twist (-(c • x.unit))) :=
  .pi fun k => if k = j then s.onto.twist _ else 0
theorem back_apply (j m) : s.back j a m = Pi.single j (s.onto _ m) := funext fun k => by by_cases h : k = j <;> simp [h, back]

def next : Step Λ x c where
  M := pi fun _ : Fin (r + 1) => s.M.twist (-(c • x.unit))
  I := s.onto.ker
  p j := Mod.mul _ ⟨x.form j ^ c, Subring.mem_center_iff.2 fun f => ((x.central j f).pow_left c).symm⟩ (x.pow_mem j c rfl) - s.back j
  mem j a m := by
    rw [Hom.sub_app, LinearMap.sub_apply, Hom.ker_obj, LinearMap.mem_ker, map_sub, back_apply, onto_single, s.eq _ _ _ (s.onto_mem m)]
    exact sub_eq_zero.2 (s.onto.comm ..)
  eq j a m z := by rw [Hom.sub_app, LinearMap.sub_apply, back_apply, show s.onto _ m = 0 from z, Pi.single_zero]; exact sub_zero _

def iter (s : Step Λ x c) : ℕ → Step Λ x c | 0 => s | p + 1 => (iter s p).next

theorem koszulInexactness_iter_le_pow_mul (h : ∀ q : ℤ, |q| ≤ n → s.M.koszulDefect μ x (a + q • x.unit) ≤ ε) {k : ℕ} :
    ∀ p ≤ k, ∀ q : ℤ, |q| + k * c ≤ n → (s.iter p).M.koszulDefect μ x (a + q • x.unit) ≤ (r + 1) ^ k * ε := by
  induction k with
  | zero => simpa [iter] using h
  | succ k H =>
    rintro (_ | p) l q m
    · exact (h q (le_trans (le_add_of_nonneg_right (by positivity)) m)).trans (le_mul_of_one_le_left' (one_le_pow₀ le_add_self))
    have := H p (by omega) (q - c) (by push_cast [add_mul] at m; grind)
    rw [show a + (q - c) • x.unit = -(c • x.unit) + (a + q • x.unit) by module, ← koszulDefect_twist] at this
    refine (homology_pi μ fun _ : Fin (r + 1) => (s.iter p).M.twist (-(c • x.unit))).trans ((sum_le_sum fun _ _ => this).trans ?_)
    simp [pow_succ', mul_assoc]

def complex : Complex Λ 𝒜 where
  K | 0 => s.I.quot | p + 1 => (s.iter p).M
  d | 0 => s.I.proj.app | p + 1 => (s.iter p).onto.app
  op | 0 => s.I.proj.isOp | p + 1 => (s.iter p).onto.isOp
  dd | 0, _, m => (Submodule.Quotient.mk_eq_zero _).2 (s.onto_mem m) | p + 1, _, m => (s.iter (p + 1)).onto_mem m

theorem gap_le (h : ∀ q : ℤ, |q| ≤ (Axes.reach r (c + 1) + (r + 1) * c : ℕ) → s.M.koszulDefect μ x (a + q • x.unit) ≤ ε) :
    μ (s.I a) (s.onto a).range ≤ Axes.loss r (c + 1) * ((r + 1) ^ (r + 1) * ε) := by
  refine le_trans (by rw [← (s.I a).ker_mkQ]; rfl) (x.complex_le μ (a := a) s.complex c.succ_pos (fun p _ q _ j b e m z => ?_) fun p l q k => ?_)
  · have k : m ∈ (s.iter p).I _ := by cases p; exacts [(Submodule.Quotient.mk_eq_zero _).1 z, z]
    refine ⟨Pi.single j ((s.iter p).M.act _ _ (x.form j) m), ((onto_single ..).trans ((s.iter p).eq _ _ _ (Sub.mem _ _ _ k))).trans ?_⟩
    subst e
    exact (act_act _ (x.maps j (by simp; module)) (x.pow_mem j c) m).trans (by rw [← pow_succ']; rfl)
  · exact natCast_zsmul x.unit q ▸ s.koszulInexactness_iter_le_pow_mul μ h p l q (by simpa)

end Step

theorem exists_span (r c : ℕ) : ∃ n C : ℕ, ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} (μ : Gauge Λ) {x : 𝒜.Axes r} (s : Step Λ x c) {a ε},
    (∀ q : ℤ, |q| ≤ n → s.M.koszulDefect μ x (a + q • x.unit) ≤ ε) → μ (s.I a) (s.onto a).range ≤ C * ε ∧ upper μ x s.I 0 a ≤ C * ε := by
  set n := Axes.reach r (c + 1) + (r + 1) * c with hn
  set C := Axes.loss r (c + 1) * (r + 1) ^ (r + 1) with hC
  generalize hk : 0 = k
  have l : k ≤ r + 2 := by omega
  clear hk
  induction l using Nat.decreasingInduction with
  | self => exact ⟨n, C, fun μ _ s _ _ h => ⟨by simpa [hC, mul_assoc] using s.gap_le μ h, by simp [upper_top]⟩⟩
  | of_succ k _ H =>
    obtain ⟨n, C, H⟩ := H
    refine ⟨n + r + 1 + c, C + (2 ^ (r + 1) * C + (C * (r + 1) + (r + 1))), fun μ x s a ε h => ?_⟩
    have next (q : ℤ) (l : |q| ≤ n) : s.next.M.koszulDefect μ x (a + q • x.unit) ≤ (r + 1) * ε := (s.koszulInexactness_iter_le_pow_mul μ h 1 le_rfl q (by omega)).trans (by rw [pow_one])
    refine ⟨(H μ s fun q l => h q (by omega)).1.trans (by gcongr; omega), ?_⟩
    grw [upper_le μ x s.onto (fun _ _ ⟨m, e⟩ => e ▸ s.onto_mem m), sum_le_card_nsmul _ _ (C * ε) fun U _ => (H μ s fun q l => ?_).1]
    · refine (add_le_add le_rfl (add_le_add (H μ s.next next).2 (show s.next.M.koszulDefect μ x a ≤ (r + 1) * ε by simpa using next 0 (by simp)))).trans ?_
      rw [Nat.cast_add, add_mul (C : ℝ≥0∞)]; refine le_add_left (le_of_eq ?_); simp; ring
    · have := U.card_le_univ
      simpa [Axes.from, add_smul, add_assoc] using h (#U + q) (by simp at this; grind)

def _root_.Arakelov.Graded.Axes.span (r c : ℕ) : ℕ := (exists_span r c).choose
def _root_.Arakelov.Graded.Axes.cost (r c : ℕ) : ℕ := (exists_span r c).choose_spec.choose

namespace Splits
variable {x c} {I J : T.Sub} (h : Splits x c I J)
include h

theorem left : Splits x c I I := ⟨le_rfl, fun j => (h.2 j).imp fun _ k a m => ⟨h.1 a (k a m).1, (k a m).2⟩⟩
theorem right : Splits x c J J := ⟨le_rfl, fun j => (h.2 j).imp fun _ k a m => ⟨(k a m).1, fun l => (k a m).2 (h.1 _ l)⟩⟩

theorem le (a) : μ (I a) (J a) ≤ Axes.cost r c * T.defect μ x (x.near (Axes.span r c) {a}) ∧
    I.mod.koszulDefect μ x a ≤ Axes.cost r c * T.defect μ x (x.near (Axes.span r c) {a}) := by
  choose p k using h.2
  let s : Step Λ x c := ⟨T, I, p, fun _ a _ => h.1 a (k ..).1, fun _ _ _ => (k ..).2⟩
  have := (exists_span r c).choose_spec.choose_spec μ s (a := a) fun q l => koszulInexactness_le_defect μ (W := x.near (Axes.span r c) {a}) ⟨a, rfl, q, l, rfl⟩
  exact ⟨this.1.trans' (μ.anti_right fun _ ⟨m, e⟩ => e ▸ s.onto_apply m ▸ sum_mem fun _ _ => (k ..).1), (I.koszulInexactness_sub_le_upper μ x).trans this.2⟩

variable {W W' : Set G} (reg : T.Regular x W)
include reg

omit h in
theorem _root_.Arakelov.Graded.Mod.Regular.defect_eq (l : W' ⊆ W) : T.defect μ x W' = 0 := le_bot_iff.1 (iSup₂_le fun _ m => (reg.koszulDefect_eq_zero_of_regular μ (l m)).le)

theorem eq (l : x.near (Axes.span r c) {a} ⊆ W) : I a = J a := le_antisymm (by simpa [reg.defect_eq _ l] using (h.le (.strict Λ) a).1) (h.1 a)

theorem regular (l : x.near (Axes.span r c) W' ⊆ W) : I.mod.Regular x W' := regular_iff.2 fun a m => by
  simpa only [reg.defect_eq _ ((Axes.near_mono (Set.singleton_subset_iff.2 m) le_rfl).trans l), mul_zero, nonpos_iff_eq_zero] using (h.le (.strict Λ) a).2

end Splits
end Arakelov.Graded.Mod
