import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part24
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T Multiplicative Subgroup ProPGrothendieck.CurveTowers.T.K
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v)
include na
theorem val_prod_sub_prod_lt_prod {I : Type} (s : Finset I) {x y : I → F} {ρ : I → ℝ} (h : ∀ i, v (x i - y i) < ρ i) (k : ∀ i, v (y i) ≤ ρ i) : v (∏ i ∈ s, x i - ∏ i ∈ s, y i) < ∏ i ∈ s, ρ i ∧ v (∏ i ∈ s, y i) ≤ ∏ i ∈ s, ρ i := by
  refine ⟨?_, by rw [map_prod]; exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => k i⟩
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    simp only [Finset.prod_cons]
    rw [show ∀ A B C D : F, A * B - C * D = A * (B - D) + (A - C) * D from fun _ _ _ _ => by ring]
    refine et_alt na ?_ ?_ <;> rw [map_mul]
    · exact mul_lt_mul' (absoluteValue_le_of_sub_le na (h i).le (k i)) ih (v.nonneg _) ((v.nonneg _).trans_lt (h i))
    rw [mul_comm, mul_comm (ρ i), map_prod]
    exact mul_lt_mul' (Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => k i) (h i) (v.nonneg _) ((v.nonneg _).trans_lt ih)
theorem inv_le_and_le_of_pow_eq_prod {c ρ' : ℝ} (c0 : 0 < c) {n : ℕ} (n0 : n ≠ 0) {ρ : Fin n → ℝ} (r0 : 0 < ρ') (e : ρ' ^ n = ∏ i, ρ i) (h : ∀ i, c⁻¹ ≤ ρ i ∧ ρ i ≤ c) : c⁻¹ ≤ ρ' ∧ ρ' ≤ c := by
  have := inv_pos.2 c0
  rw [← pow_le_pow_iff_left₀ this.le r0.le n0, ← pow_le_pow_iff_left₀ r0.le c0.le n0, e, ← Fin.prod_const, ← Fin.prod_const]
  exact ⟨Finset.prod_le_prod₀ (fun _ _ => this.le) fun i _ => (h i).1, Finset.prod_le_prod₀ (fun i _ => this.le.trans (h i).1) fun i _ => (h i).2⟩
theorem exists_val_pow_sub_prod_lt_prod {p : ℕ} (p0 : p ≠ 0) {X : ℝ → Set F} (b : ∀ ρ, ∀ x ∈ X ρ, v x ≤ ρ) {c : ℝ} (c0 : 0 < c)
    (G : ∀ (ξ : Fin p → F) (ρ : _ → ℝ) (ρ' : ℝ), 0 < ρ' → ρ' ^ p = ∏ i, ρ i → (∀ i, c⁻¹ ≤ ρ i ∧ ρ i ≤ c ∧ ξ i ∈ X (ρ i)) → ∃ μ ∈ X ρ', v (μ ^ p - ∏ i, ξ i) < ∏ i, ρ i) (a : ℕ) :
    ∀ (ξ : Fin (p ^ a) → F) (ρ : _ → ℝ) (ρ' : ℝ), 0 < ρ' → ρ' ^ p ^ a = ∏ i, ρ i → (∀ i, c⁻¹ ≤ ρ i ∧ ρ i ≤ c ∧ ξ i ∈ X (ρ i)) → ∃ μ ∈ X ρ', v (μ ^ p ^ a - ∏ i, ξ i) < ∏ i, ρ i := by
  induction a with
  | zero =>
    intro (ξ : Fin 1 → F) (ρ : Fin 1 → ℝ) ρ' r (e : ρ' ^ 1 = ∏ i : Fin 1, ρ i) h
    rw [pow_one, Fin.prod_univ_one] at e
    exact ⟨ξ 0, e ▸ (h (0 : Fin 1)).2.2, show v (ξ 0 ^ 1 - ∏ i : Fin 1, ξ i) < ∏ i : Fin 1, ρ i by simpa [← e] using r⟩
  | succ a ih =>
    intro ξ ρ ρ' r e h
    have pr : ∀ {M : Type} [CommMonoid M] (f : Fin (p ^ (a + 1)) → M), ∏ l : Fin (p ^ a), ∏ i : Fin p, f (finProdFinEquiv (l, i)) = ∏ i, f i := fun f =>
      (Fintype.prod_prod_type fun j : Fin (p ^ a) × Fin p => f (finProdFinEquiv j)).symm.trans (Equiv.prod_comp finProdFinEquiv f)
    have : ∀ l : Fin (p ^ a), ∃ σ > 0, σ ^ p = ∏ i : Fin p, ρ (finProdFinEquiv (l, i)) := fun l =>
      have o := Finset.prod_pos (s := .univ) fun (i : Fin p) _ => (inv_pos.2 c0).trans_le (h (finProdFinEquiv (l, i))).1
      ⟨_, Real.rpow_pos_of_pos o _, Real.rpow_inv_natCast_pow o.le p0⟩
    choose σ s0 s1 using this
    choose μ m t using fun l => G (fun i => ξ (finProdFinEquiv (l, i))) _ _ (s0 l) (s1 l) fun i => h _
    have q : (∏ l, σ l) ^ p = ∏ i, ρ i := by rw [← Finset.prod_pow, ← pr ρ]; exact Finset.prod_congr rfl fun l _ => s1 l
    obtain ⟨ν, u, w⟩ := ih μ σ ρ' r ((pow_left_inj₀ (by positivity) (Finset.prod_pos fun l _ => s0 l).le p0).1 (by rw [← pow_mul, ← pow_succ, e, q]))
      fun l => have o := inv_le_and_le_of_pow_eq_prod na c0 p0 (s0 l) (s1 l) fun i => ⟨(h _).1, (h _).2.1⟩; ⟨o.1, o.2, m l⟩
    have A := (val_prod_sub_prod_lt_prod na (.univ : Finset (Fin p)) (fun _ => w) fun _ => (val_prod_sub_prod_lt_prod na .univ (x := μ) (fun l => by simpa using s0 l) fun l => b _ _ (m l)).2).1
    have B := (val_prod_sub_prod_lt_prod na .univ t fun l => (val_prod_sub_prod_lt_prod na .univ (x := fun i => ξ (finProdFinEquiv (l, i))) (fun i => by simpa using (inv_pos.2 c0).trans_le (h _).1) fun i => b _ _ (h _).2.2).2).1
    rw [Fin.prod_const, Fin.prod_const, Fin.prod_const, q, ← Finset.prod_pow, ← pow_mul, ← pow_succ] at A
    replace B := ((congrArg (fun y => v (∏ l, μ l ^ p - y)) (pr ξ)).symm.trans_lt B).trans_eq (pr ρ)
    exact ⟨ν, u, by simpa using et_alt na A B⟩
end
theorem meansOfNearSizes_of_leadsFormGroups (lu : K.SmoothLayersFormModPower) (mp : K.MeanOfTwoForms) (dv : K.FormDivisionLemma) (xb : LeadsFormGroups) : MeansOfNearSizes := by
  intro q
  obtain ⟨c₁, c1, two⟩ := exists_killingClassForm_mean_of_two lu mp dv q (1 / 2) (by norm_num)
  obtain ⟨c, h1, h2, h3⟩ : ∃ c : ℝ, c < 1 ∧ c₁ ≤ c ∧ 1 / 2 ≤ c := ⟨_, max_lt c1 (by norm_num), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨κ, k1, k2, k3⟩ := (((Continuous.tendsto' (f := fun κ : ℝ => c * κ ^ q * κ ^ q) (by fun_prop) 1 c (by simp)).eventually_lt_const h1).and ((Continuous.tendsto' (f := fun κ : ℝ => c * κ * κ) (by fun_prop) 1 c (by simp)).eventually_lt_const h1)).exists_gt
  refine ⟨κ, k1, ?_⟩
  rintro p hp Y T v D ζ t x na cv z rt iv ke sm dx B K U l n kt fk u rfl
  replace xb := fun ρ r => (xb p Y T v D ζ t x na cv z rt iv ke sm dx B K U l n kt fk u ρ r).2.1
  have k0 : 0 < κ := one_pos.trans k1
  have c0 : 0 < c := by linarith
  have NU : K ⊔ t.range ⊓ U.toSubgroup ≤ (B ⊓ U.toOpenSubgroup).toSubgroup := le_inf ((sup_le_sup_left inf_le_left _).trans l) (sup_le (kt.trans u) inf_le_right)
  have ie : ∀ a ∈ B ⊓ U.toOpenSubgroup, ∃ d ∈ DistinguishedElements T v, d⁻¹ * a ∈ K ⊔ t.range ⊓ U.toSubgroup := fun a m =>
    have o : t (a * (t a)⁻¹) = 1 := by rw [map_mul, map_inv, rt.2.1, mul_inv_cancel]
    ⟨_, (ke _).1 o, mem_sup_right ⟨⟨a, by simp⟩, U.toSubgroup.mul_mem (U.toSubgroup.inv_mem (u o)) m.2⟩⟩
  replace fk : EveryKillingClassIsNorm p K (B ⊓ U.toOpenSubgroup).toSubgroup := fun V o => fk V (o.trans inf_le_left)
  have KN : K ≤ K ⊔ t.range ⊓ U.toSubgroup := le_sup_left
  generalize K ⊔ t.range ⊓ U.toSubgroup = N, B ⊓ U.toOpenSubgroup = V at *
  choose s ls using fun O => ((lu p Y T v D ζ ⊤ x na cv z sm).2.2.1 O le_top).1
  have kr : ∀ {M : Subgroup Y.Q} {O O' : OpenSubgroup Y.Q} (h : O'.toSubgroup ≤ O.toSubgroup) {e : O.toSubgroup →* Multiplicative ℤ_[p]}, M ≤ O' → ClassKillsSubgroup M e → ClassKillsSubgroup M (e.comp (inclusion h)) := fun h _ a b =>
    ⟨a, b.2.1.comp (continuous_subtype_val.subtype_mk _), fun d m => b.2.2 _ m⟩
  have gr : ∀ M ≤ N, ∀ d > 0, ∃ S : AddSubgroup T.KK, S = KillingClassForms T (fun _ : Unit => v) D ζ (fun _ => κ) M N V d := fun M a d d0 => ⟨.ofSub (KillingClassForms T (fun _ : Unit => v) D ζ (fun _ => κ) M N V d) ⟨0, V, 1, NU, le_rfl, ⟨a.trans NU, continuous_const, fun _ _ => rfl⟩, fun _ => ⟨by simpa using k0.le,
      w_ex na cv z (ls V) continuous_const (.of_forall fun m => ⟨1, ⟨one_ne_zero, fun d => by rw [map_one, (g2_c1 (z m).1 _).2 (by simp), one_smul]⟩, by simpa using mul_pos d0 k0⟩)⟩⟩ (by
    rintro ξ ⟨O, e, a1, a2, a3, a4⟩ ξ' ⟨O', e', b1, b2, b3, b4⟩
    have i := kr (O' := O ⊓ O') inf_le_left (a.trans (le_inf a1 b1)) a3
    have j := kr (O' := O ⊓ O') inf_le_right (a.trans (le_inf a1 b1)) b3
    have r := lead_comp_inclusion₂ na cv z (O' := O ⊓ O') inf_le_right (ls _) (b4 ()).2
    refine ⟨O ⊓ O', _ * _⁻¹, le_inf a1 b1, le_trans inf_le_left a2, ⟨i.1, i.2.1.mul j.2.1.inv, fun d m => by rw [MonoidHom.mul_apply, MonoidHom.inv_apply, i.2.2 d m, j.2.2 d m, inv_one, mul_one]⟩,
      fun _ => ⟨(na _ _).trans (max_le (a4 ()).1 ((v.map_neg _).trans_le (b4 ()).1)), w_ad na cv z (ls _) (lead_comp_inclusion₂ na cv z _ (ls _) (a4 ()).2) (w_ex na cv z (ls _) j.2.1.inv (r.2.mono fun m o => ?_))⟩⟩
    obtain ⟨y, k⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z _ _ r.1 m
    have y0 := k.1
    refine ⟨y⁻¹, ⟨inv_ne_zero y0, fun d => by
      rw [map_inv₀, k.2, inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_left]
      rw [smul_mul_smul_comm, ← xa_appr (z m).1.pow_eq_one, (g2_c1 (z m).1 _).2 (by simp), one_smul, mul_inv_cancel₀ y0]⟩, ?_⟩
    rw [← v.map_neg]
    convert o y k using 2
    rw [Derivation.leibniz_inv]; simp only [smul_eq_mul]; field_simp; ring), rfl⟩
  obtain ⟨S, hS⟩ := gr N le_rfl (1 / 2) (by norm_num)
  obtain ⟨S', hS'⟩ := gr K KN c c0
  refine exists_val_pow_sub_prod_lt_prod na hp.out.ne_zero (X := LeadsOfSize T v D ζ N) (fun ρ x ⟨_, _, _, _, _, o⟩ => (o ()).1) k0 fun ξ ρ ρ' r e h => ?_
  have : ∀ i, v (ξ i) ≤ ρ i ∧ ∃ a ∈ S, v (a - ξ i) < ρ i := fun i => by
    obtain ⟨-, b, O, e, a1, -, a3, a4⟩ := h i
    have r := lead_comp_inclusion₂ na cv z (O' := O ⊓ V) inf_le_left (ls _) (a4 ()).2
    obtain ⟨m, o, o'⟩ := (r.2.and (eventually_pow_mul_lt (g2_v1 cv (z 1).1) (D (s (O ⊓ V))) (mul_pos one_half_pos k0))).exists
    obtain ⟨⟨y, k⟩, w⟩ := (lu p Y T v D ζ _ _ na cv z (ls _)).2.2.2 _ m r.1
    have f := (o y k).trans_eq (one_mul _)
    exact ⟨(a4 ()).1, _, hS.ge ⟨_, _, le_inf a1 NU, inf_le_right, kr _ (le_inf a1 NU) a3, fun _ => ⟨(absoluteValue_le_of_sub_le na f.le (a4 ()).1).trans b, w _ y k o'⟩⟩, f⟩
  choose b a m f using this
  obtain ⟨μ, i, j⟩ := gm_one hp.out (fun _ : Unit => v) (fun _ => na) (fun _ => κ) S S' (fun x o => (hS.le o).elim fun _ ⟨_, _, _, _, o⟩ j => (o j).1) (fun x o => (hS'.le o).elim fun _ ⟨_, _, _, _, o⟩ j => (o j).1) c (fun _ => by
      rw [← map_natCast (algebraMap (Qb p) T.KK), cv, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p]
      exact (inv_anti₀ two_pos (by exact_mod_cast hp.out.two_le)).trans ((one_div _).ge.trans h3))
    (fun x o y o' => (two p Y T Unit _ D ζ _ K N V (fun _ => s V) z KN fk (fun _ => ⟨na, cv, k0, ls V, ie⟩) rfl x (hS.le o) y (hS.le o')).imp fun μ w => ⟨hS'.ge (gm_mono T _ D ζ (fun _ => k0) K N V h2 w.1), fun j =>
      (w.2 j).trans (((hp.out.odd_of_ne_two Y.odd).pow_le_pow.2 (mul_le_mul_of_nonneg_right h2 k0.le)).trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_of_le_one c0.le h1.le hp.out.ne_zero) (by positivity)))⟩) a m
  have g := (inv_le_and_le_of_pow_eq_prod na k0 hp.out.ne_zero r e fun i => ⟨(h i).1, (h i).2.1⟩).1
  obtain ⟨w, w'⟩ := val_prod_sub_prod_lt_prod na .univ f b
  have o : v (μ ^ p - ∏ i, ξ i) < ∏ i, ρ i := by
    simpa using et_alt na ((j ()).trans_lt (((lt_div_iff₀ (pow_pos k0 p)).2 k2).trans_le (by rw [← e, one_div, ← inv_pow]; exact pow_le_pow_left₀ (inv_pos.2 k0).le g _))) w
  obtain ⟨O, e', a1, -, a3, a4⟩ := hS'.le i
  exact ⟨μ, xb ρ' r ⟨O, e', a1, le_top, a3, fun _ => ⟨(pow_le_pow_iff_left₀ (v.nonneg _) r.le hp.out.ne_zero).1 (by rw [← map_pow, e]; exact absoluteValue_le_of_sub_le na o.le w'),
    lead_mono_radius (a4 ()).2 (((lt_div_iff₀ k0).2 k3).le.trans (by rwa [one_div, one_mul]))⟩⟩, o⟩
theorem meansOfUnequalSizes_of_meansOfNearSizes (gp : MeansOfNearSizes) : MeansOfUnequalSizes := fun q => (gp q).imp fun c h => ⟨h.1, by
  rintro p hp Y T v D ζ t x na cv z rt iv ke sm dx K U n kt fk u e a b ρ ρ' ξ r rfl l m y k
  have c1 := inv_le_one_of_one_le₀ h.1.le
  have i : p ^ b + (p ^ (b + a) - p ^ b) = p ^ (b + a) := Nat.add_sub_cancel' (Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right b a))
  have pr : ∀ {M : Type} [CommMonoid M] (u : M) (f : Fin (p ^ (b + a) - p ^ b) → M), ∏ j, (Fin.append (fun _ => u) f ∘ Fin.cast i.symm) j = u ^ p ^ b * ∏ j, f j := fun u f =>
    (Fin.prod_congr' _ i.symm).trans (by simp [Fin.prod_univ_add])
  have := h.2 p Y T v D ζ t x na cv z rt iv ke sm dx ⊤ K U le_top inferInstance kt fk u e (b + a) (Fin.append (fun _ => y) ξ ∘ Fin.cast i.symm) (Fin.append (fun _ => ρ' ^ p ^ a) 1 ∘ Fin.cast i.symm) ρ' (one_pos.trans_le r)
    (by rw [pr, ← pow_mul, ← pow_add, add_comm a]; simp) fun j => by
      simp only [Function.comp_apply]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast i.symm j) <;> simp only [Fin.append_left, Fin.append_right]
      exacts [⟨c1.trans (one_le_pow₀ r), l, k⟩, ⟨c1, h.1.le, m j⟩]
  simpa only [pr, Pi.one_apply, Finset.prod_const_one, mul_one] using this⟩
end ProPGrothendieck.CurveTowers.W
