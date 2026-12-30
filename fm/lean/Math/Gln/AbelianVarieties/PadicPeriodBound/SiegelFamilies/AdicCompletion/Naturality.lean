import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.Uniqueness

open Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.M
open Amb
variable {q n n' n'' g : ℕ} [Fact q.Prime] {κ : Type} {Y : Amb q n g κ} {Y' : Amb q n' g κ} {Z : Amb q n'' g κ}

theorem mp_comp {F : Hm Y Y'} {G : Hm Y' Z} (h : Mp F) (h' : Mp G) : Mp (G.comp F) :=
  ⟨fun x => (h'.1 _).trans (h.1 x), fun x hx => h'.2 _ (h.2 x hx)⟩
theorem jac_comp {F : Hm Y Y'} {G : Hm Y' Z} {M N} (h : Jac F M) (h' : Jac G N) : Jac (G.comp F) (M.map G * N) := fun x t => by
  rw [RingHom.comp_apply, h']
  simp only [h x, map_sum, map_mul, Finset.sum_mul, mul_apply, Finset.mul_sum, map_apply, RingHom.comp_apply, mul_assoc]
  exact Finset.sum_comm
theorem cg_tr {F F' G G' : Hm Y Y'} (h1 : Cg F G) (h2 : Cg F F') (h3 : Cg F' G') : Cg G G' :=
  ⟨fun x hx => (h1.1 x hx).symm.trans ((h2.1 x hx).trans (h3.1 x hx)), fun i j => by
    convert ultrametric_norm_sub_lt₇ (ultrametric_norm_add_lt₉ (h2.2 i j) (h3.2 i j)) (h1.2 i j) using 2; ring⟩
theorem sh_map {F F' : Hm Y Y'} {G : Hm Y' Z} {t} (h : Sh F F' t) (hG : Mp G) : Sh (G.comp F) (G.comp F') fun s => G (t s) :=
  ⟨⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => (hG.1 _).trans ((norm_le_pi_norm t s).trans h.1.1), fun k => (hG.1 _).trans_lt (h.1.2 k)⟩,
    fun x => by
      convert (h.2 x).map G.toAddMonoidHom (cont G hG.1) using 1
      ext a; simp [dp_map]⟩

theorem op_lin {r : ℕ} {β : Type} [Fintype β] (t : Fin r → Z.A) (d : Fin r → Derivation ℤ Y'.A Y'.A) (G : Hm Y' Z) (c : β → Y'.A)
    (hc : ∀ s b, d s (c b) = 0) (m : ℕ) (y : β → Y'.A) :
    op Z t (fun s => d s) G m (∑ b, c b * y b) = ∑ b, G (c b) * op Z t (fun s => d s) G m (y b) := by
  induction m generalizing y with
  | zero => simp [op]
  | succ m ih =>
    simp only [op, map_sum, fun s b => derivation_const_mul (d s) (hc s b), ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [Fintype κ]
theorem isSmallShift_mulVec (ok : Z.Ok) {N : Mx g Z.A} (h1 : ∀ s t, ‖N s t‖ ≤ 1) (h2 : ∀ k l, ‖N (zi k) (wi l)‖ < 1) {t} (ht : Sml t) : Sml (N *ᵥ t) := by
  have h3 : ∀ s, ‖t s‖ ≤ 1 := fun s => (norm_le_pi_norm t s).trans ht.1
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => show ∑ u, N s u * t u ∈ ball ok.odd.2.1.le from sum_mem fun u _ => mul_le1 (h1 s u) (h3 u),
    fun k => show ∑ u, N (zi k) u * t u ∈ ob Z.A from sum_mem fun u _ => ?_⟩
  induction u using Fin.addCases with
  | left l => rw [mul_comm]; exact mul_lt1 (ht.2 l) (h1 _ _)
  | right l => exact mul_lt1 (h2 k l) (h3 _)
theorem derivationMatrix_mulVec (ok : Z.Ok) {N : Mx g Z.A} (h1 : ∀ s t, N s t ∈ Z.X.L) (h) : dM (N *ᵥ h) = N * dM h := by
  ext s t
  simp only [dM, of_apply, mulVec, dotProduct, map_sum, mul_apply, fun u => derivation_const_mul (Z.X.d t) (ok.rules.1.base.1 t _ (h1 s u))]

theorem sh_nat (hE : ExpRow) (ok : Y.Ok) (ok' : Y'.Ok) {φ : Hm Y Y'} {N} {F F' : Hm Y' Y'} {t} (hφ : Mp φ) (hN : Jac φ N) (h1 : ∀ s t, N s t ∈ Y'.X.L)
    (h2 : ∀ k l, N (zi k) (wi l) = 0) (hF : Mp F) (h : Sh F F' t) : Sh (F.comp φ) (F'.comp φ) (N.map F *ᵥ t) := by
  obtain ⟨G, -, -, hG⟩ := hE q n n' g κ Y Y' ok ok' _ (mp_comp hφ hF) _ (isSmallShift_mulVec ok' (N := N.map F)
    (fun s t => (hF.1 _).trans (ok'.sat.1.2.1 _ (h1 s t))) (fun k l => by rw [map_apply, h2, map_zero, norm_zero]; exact one_pos) h.1)
  convert hG
  ext x
  refine eq_of_op Y' ok'.rules.1.com.1 ok.rules.1.com.1 (h.2 (φ x)) (hG.2 x) fun m => ?_
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [op, hN x, mul_comm (φ _), fun u => op_lin t Y'.X.d F (fun s => N s u) fun s b => ok'.rules.1.base.1 s _ (h1 b u), ih,
      mulVec, dotProduct, map_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end MumfordTateTateForms.LG.LevelRing.M

namespace MumfordTateTateForms.LG.LevelRing
open M Amb
theorem natRow_of (hE : ExpRow) (hU : UniRow) : NatRow := by
  intro q n n' g _ κ _ Y Y' ok ok' α i j V φ N F F' T T' hc hφ hN h1 h2 ⟨s, h, w⟩ ⟨s', h', w'⟩ hV k
  have e : ∀ a, N.map (F' k) = N.map (F' a) := fun a => Matrix.ext fun u v => ((s' k).2.2 a).1 _ (h1 u v)
  have nL : ∀ u v, N.map (F' k) u v ∈ Y'.X.L := fun u v => (s' k).1.2 _ (h1 u v)
  have c1 : ∀ a b, Cg (φ.comp (F a)) (φ.comp (F b)) := fun a b => ⟨fun x hx => congrArg φ (((s a).2.2 b).1 x hx), fun u v => by
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub]; exact (hφ.1 _).trans_lt (((s a).2.2 b).2 u v)⟩
  refine (hU q n n' g κ Y Y' ok ok' α i V (fun a => φ.comp (F (i a))) (fun a => (F' (j a)).comp φ) (T.map φ * N) (N.map (F' k) * T') (fun a u => φ (h (i a) u))
    (fun a => N.map (F' k) *ᵥ h' (j a)) hc (fun a => ⟨mp_comp (s _).1 hφ, fun x hx => (hV a).2.2.1 _ ((s _).2.1 x hx), fun b => c1 _ _⟩)
    (fun a => ⟨mp_comp hφ (s' _).1, fun x hx => (hV a).2.1 _ ((hV a).2.2.1 x hx), fun b => cg_tr (hV a).2.2.2 (c1 _ _) (hV b).2.2.2⟩)
    (fun a => (hV a).2.2.2) ⟨fun u v => show ∑ x, φ (T u x) * N x v ∈ Y'.X.L from sum_mem fun x _ => mul_mem (hφ.2 _ (w.1 u x)) (h1 x v), fun a => ⟨fun u => (hV a).2.2.1 _ ((w.2 _).1 u), ?_, fun b => ?_⟩⟩
    ⟨fun u v => show ∑ x, N.map (F' k) u x * T' x v ∈ Y'.X.L from sum_mem fun x _ => mul_mem (nL u x) (w'.1 x v), fun a =>
      ⟨fun u => (hV a).1 (show ∑ x, N.map (F' k) u x * h' (j a) x ∈ Y'.X.G {j a} from sum_mem fun x _ => mul_mem (B.localisation_B_le_G ok' _ (B.localisation_L_le_B ok' _ (nL u x))) ((w'.2 _).1 x)), ?_, fun b => ?_⟩⟩).symm
  · convert jac_comp (w.2 (i a)).2.1 hN using 1
    rw [Matrix.map_add _ (map_add φ), add_mul]
    congr 1
    ext u v
    exact hN _ v
  · convert sh_map ((w.2 (i a)).2.2 (i b)) hφ using 1
    ext u; simp
  · rw [derivationMatrix_mulVec ok' nL, ← mul_add, e (j a)]
    exact jac_comp hN (w'.2 _).2.1
  · rw [← mulVec_sub, e (j a)]
    exact sh_nat hE ok ok' hφ hN h1 h2 (s' _).1 ((w'.2 _).2.2 _)
end MumfordTateTateForms.LG.LevelRing
