import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.ConstantOnCurves
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.LeafDeterminant
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.NullSets

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Grand.Limit hiding Tame
open FormsAsCovers.Graph Set Filter Topology Fn
open Complex (I normSq)
open Function (support)
open scoped ContDiff

variable {d k : ℕ} {P : Type} [Meets d P] [TopologicalSpace P] [DiscreteTopology P] {A : units P} {Z : Sheet k A} {i j : Fin k}
  {κ f : Fn A} {Θ : Graph.Cycle P} {φ ψ a b : P → ℝ}

abbrev Still (κ : Fn A) (Θ : Graph.Cycle P) := AgreeingOnSubalgebra (constants κ Θ) (support κ)

theorem still_max (h : φ ∈ Still κ Θ) (k : ψ ∈ Still κ Θ) : φ ⊔ ψ ∈ Still κ Θ := by
  obtain ⟨f, m, e⟩ := sub_mem h k
  have : f.pos + (-f).pos ∈ constants κ Θ := (isClosed_constants κ Θ).closure_subset <| Metric.mem_closure_iff.2 fun ε p =>
    ⟨_, comp_mem_constants m (F := fun t => √(t ^ 2 + (ε / 2) ^ 2)) (.sqrt (by fun_prop) fun _ => by positivity), by
      rw [dist_eq_norm']
      refine (Fn.norm_le fun q => ?_).trans_lt (half_lt_self p)
      have h₁ : |f q| ≤ √(f q ^ 2 + (ε / 2) ^ 2) := Real.abs_le_sqrt (by simp; positivity)
      have h₂ : √(f q ^ 2 + (ε / 2) ^ 2) ≤ |f q| + ε / 2 := (Real.sqrt_le_left (by positivity)).2 (by nlinarith [sq_abs (f q), abs_nonneg (f q)])
      simp only [Fn.sub_apply, Fn.comp_apply, Fn.add_apply, pos_apply, Fn.neg_apply, max_zero_add_max_neg_zero_eq_abs_self, _root_.abs_le]
      constructor <;> linarith⟩
  exact on_congr (Subalgebra.smul_mem _ (add_mem (add_mem h k) (⟨_, this, fun _ _ => rfl⟩ : ⇑(f.pos + (-f).pos) ∈ Still κ Θ)) 2⁻¹) le_rfl
    fun p m => by simp [e p m]; grind

theorem Limiting.comb {x y z : P → ℝ} (h : Limiting Θ κ x) (k : Limiting Θ κ y) (hφ : φ ∈ Still κ Θ) (hψ : ψ ∈ Still κ Θ) (ha : a ∈ Still κ Θ)
    (e : ∀ p, κ p ≠ 0 → z p = φ p * x p + ψ p * y p + a p) : Limiting Θ κ z := fun ε pε => by
  obtain ⟨f, mf, ef⟩ := hφ
  obtain ⟨g, mg, eg⟩ := hψ
  obtain ⟨c, mc, ec⟩ := ha
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt pε (‖f‖ + ‖g‖)
  obtain ⟨F, zF, hF⟩ := h η p
  obtain ⟨G, zG, hG⟩ := k η p
  refine ⟨f * F + g * G + c, by simp [mf F, mg G, zF, zG, (mem_constants.1 mc).1], fun p ne => ?_⟩
  rw [show z p - (f * F + g * G + c) p = f p * (x p - F p) + g p * (y p - G p) by simp [e p ne, ef p ne, eg p ne, ec p ne]; ring]
  grw [abs_add_le, abs_mul, abs_mul, hF p ne, hG p ne, f.abs_le p, g.abs_le p]; linarith

theorem det_on {B : Subalgebra ℝ (Fn A)} {S : Set P} (ne : ∀ p ∈ S, Z.u i j p ≠ 0) (g : ∀ a b, (fun p => (Z.pt p).1 a b) ∈ OnC B S)
    (r : ∀ a b, (fun p => Z.u a b p / Z.u i j p) ∈ OnC B S) (s : (fun p => normSq (Z.u i j p)) ∈ AgreeingOnSubalgebra B S) :
    (fun p => normSq (detAt (Z.pt p))) ∈ AgreeingOnSubalgebra B S ∧ (fun p => normSq (detSigma (Z.pt p))) ∈ AgreeingOnSubalgebra B S := by
  have det (M : P → Matrix (Fin k) (Fin k) ℂ) (h : ∀ a b, (M · a b) ∈ OnC B S) : (fun p => (M p).det) ∈ OnC B S :=
    onC_congr (sum_mem (t := .univ) fun (σ : Equiv.Perm (Fin k)) _ => zsmul_mem (prod_mem (t := .univ) fun a _ => h (σ a) a) σ.sign) le_rfl
      fun p _ => by simp [Matrix.det_apply']
  have adj (a b : Fin k) := det (fun p => (Matrix.of (Z.pt p).1).updateRow a (Pi.single b 1)) fun a' b' => by
    simp only [Matrix.updateRow_apply]; split_ifs; exacts [Subalgebra.algebraMap_mem _ _, g a' b']
  refine ⟨on_normSq (det _ g), on_congr (mul_mem s (on_normSq (sum_mem (t := .univ) fun b _ => sum_mem (t := .univ) fun a _ =>
    mul_mem (adj a b) (r a b)))) le_rfl fun p m => ?_⟩
  have := ne p m
  simp only [Pi.mul_apply, ← map_mul, Finset.sum_apply, detSigma, dotProduct, Matrix.mulVec, Matrix.adjugate_apply, Finset.mul_sum]
  congr! 3; field_simp; simp only [Sheet.u]; ring

namespace Sheet.Affine

variable (X : Z.Affine i j)

def coord (t : Option (Fin 4 × Fin k × Fin k)) : Fn A := t.elim X.s fun t => ![X.ga, X.gb, X.ra, X.rb] t.1 t.2.1 t.2.2

structure Contracts (b : P → ℝ) (κ : Fn A) (Θ : Graph.Cycle P) : Prop where
  nef : NefOn A {p | κ p ≠ 0} Θ
  pos (p) : 0 ≤ κ p
  sub (p) : κ p ≠ 0 → 0 < X.χ p
  coord (t) : X.coord t ∈ constants κ Θ
  length : (fun p => normSq (detAt (Z.pt p)) + normSq (detSigma (Z.pt p))) ∈ Still κ Θ
  first : Limiting Θ κ b
  second : Limiting Θ κ (b · ^ 2)

def wall : Option ({a // a ≠ i} ⊕ {b // b ≠ j}) → Fn A
  | none => X.ga i j
  | some (.inl a) => X.ra a j
  | some (.inr b) => X.ra i b

theorem flat_wall (t) : X.region.Flat (X.wall t) := by obtain _ | _ | _ := t; exacts [(flat_entry i j).1, X.region_flat_ratio _ _, X.region_flat_ratio _ _]

theorem contracts (h : Z.IsBase a b) (cut : X.region.Cutoff κ) (one : ∀ p, κ p ≠ 0 → X.region.cut p = 1) (nef : NefOn A {p | κ p ≠ 0} Θ)
    (zero : ∀ t, meet Θ κ (X.wall t ^ 2) = 0) : X.Contracts b κ Θ := by
  have sub (p) (ne : κ p ≠ 0) : 0 < X.χ p := X.pos (by simp [one p ne])
  have crit {f} := nef.mem_constants (f := f) cut.nonneg fun _ => id
  have wall (t) : X.wall t ∈ constants κ Θ := by
    have fl := (X.flat_wall t).lap cut Θ
    have (u : Fn A) : lap κ Θ (X.wall t ^ 2) u ≤ 0 := by
      have := grad_nonneg nef cut.nonneg (X.wall t) (u := C ‖u‖ * 1 - u) fun p => mul_nonneg (cut.nonneg p) (by simpa using le_of_abs_le (u.abs_le p))
      rw [grad, fl, smul_zero, sub_zero, sub_zero, ← sq, map_sub, Dist.map_C, lap_apply, mul_one, meet_comm, zero] at this; linarith
    exact crit fl (DFunLike.ext _ _ fun u => (this u).antisymm (by simpa using this (-u)))
  have line (a b) (h : a = i ∧ b = j ∨ X.ra a b ∈ constants κ Θ) : (fun p => Z.u a b p / Z.u i j p) ∈ OnC (constants κ Θ) (support κ) := by
    obtain h | h := h
    · exact onC_congr (one_mem _) le_rfl fun p m => by simp [h, X.mem (sub p m)]
    have f₁ : X.region.Flat (X.rb a b) := flat_ratio (-I) a b 1 fun p l => by simp [X.r_eq l]
    have f₂ : X.region.Flat (X.ra a b ^ 2 - X.rb a b ^ 2) := flat_ratio 1 a b 2 fun p l => by simp [X.r_eq l, sq]
    have := f₂.lap cut Θ
    rw [map_sub, (mem_constants.1 (pow_mem h 2)).1, zero_sub, neg_eq_zero] at this
    exact ⟨⟨_, h, fun p m => (X.r_eq (sub p m) a b).1⟩, _, crit (f₁.lap cut Θ) this, fun p m => (X.r_eq (sub p m) a b).2⟩
  have r (a b) : (fun p => Z.u a b p / Z.u i j p) ∈ OnC (constants κ Θ) (support κ) :=
    onC_congr (mul_mem (line a j ((em (a = i)).imp (⟨·, rfl⟩) fun ne => wall (some (.inl ⟨a, ne⟩))))
      (line i b ((em (b = j)).imp (⟨rfl, ·⟩) fun ne => wall (some (.inr ⟨b, ne⟩))))) le_rfl fun p m => by
        obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (X.mem (sub p m)).2
        simp only [Pi.mul_apply, Sheet.u]; field_simp
  have on {φ f} (m : φ ∈ Still κ Θ) (e : ∀ p, 0 < X.χ p → (f : Fn A) p = φ p) : f ∈ constants κ Θ :=
    m.elim fun _ m => constants_congr m.1 fun p ne => (m.2 p ne).trans (e p (sub p ne)).symm
  have ra (a b) := on (r a b).1 fun _ l => (X.r_eq l a b).1
  have rb (a b) := on (r a b).2 fun _ l => (X.r_eq l a b).2
  have H (f m) := (X.harmonic f m).lap cut Θ
  simp only [List.forall_mem_cons] at H
  obtain ⟨la, -, -, s₁, -, -, -, s₂, -⟩ := H
  have ma : ∀ g, lap κ Θ (X.region.a * g) = X.region.a • lap κ Θ g := wall none
  rw [map_sub, lap_ofNat_mul, ma, la, smul_zero, smul_zero, zero_sub, neg_eq_zero] at s₁
  simp only [map_add, map_sub, lap_ofNat_mul, ma, la, s₁] at s₂
  have s : X.region.s ∈ constants κ Θ := crit s₁ (Dist.cancel 3 (by rw [sq]; linear_combination (norm := module) s₂))
  have entry (a b) {f} (fl : X.region.Flat f) (h : X.region.Flat (2 * f ^ 2 - (X.ra a b * X.ra a b + X.rb a b * X.rb a b) * X.region.s)) :
      f ∈ constants κ Θ := crit (fl.lap cut Θ) <| Dist.cancel 2 <| by
    have := h.lap cut Θ
    rw [map_sub, lap_ofNat_mul, add_mem (mul_mem (ra a b) (ra a b)) (mul_mem (rb a b) (rb a b)) X.region.s, s₁] at this
    linear_combination (norm := module) this
  have ga (a b) := entry a b (flat_entry a b).1 (flat_product 1 1 a b a b fun p l => by simp [region, X.g_eq l, X.r_eq l, sq, -map_div₀])
  have gb (a b) := entry a b (flat_entry a b).2 (flat_product I I a b a b fun p l => by simp [region, X.g_eq l, X.r_eq l, sq, -map_div₀, add_comm])
  obtain ⟨mA, mB⟩ := det_on (fun p m => (X.mem (sub p m)).2)
    (fun a b => ⟨⟨_, ga a b, fun p m => (X.g_eq (sub p m) a b).1⟩, _, gb a b, fun p m => (X.g_eq (sub p m) a b).2⟩) r ⟨_, s, fun p m => X.s_eq (sub p m)⟩
  have mN := add_mem mA mB
  have lim (t) : Limiting Θ κ _ := fun ε p => ((X.vanishes h t).flat ε p).imp fun _ k => ⟨k.1.lap cut Θ, fun p ne => k.2 p (one p ne)⟩
  have ne (p) (m : κ p ≠ 0) : normSq (detAt (Z.pt p)) + normSq (detSigma (Z.pt p)) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 (norm_pos_iff.1 (lt_of_lt_of_le (by simp) (Z.label (X.mem (sub p m)).1)))) (Complex.normSq_nonneg _)).ne'
  refine ⟨nef, cut.nonneg, sub, ?_, mN, (lim false).comb (lim true) (Subalgebra.smul_mem _ (pow_mem mN 3) (-2⁻¹)) (zero_mem _) mB fun p m => ?_,
    (lim false).comb (lim true) (Subalgebra.smul_mem _ (pow_mem mN 4) (-2⁻¹)) (Subalgebra.smul_mem _ (pow_mem mN 5) 6⁻¹) (pow_mem mB 2) fun p m => ?_⟩
  · rintro (_ | ⟨t, a, b⟩)
    · exact s
    · fin_cases t; exacts [ga a b, gb a b, ra a b, rb a b]
  all_goals
    have := ne p m
    simp only [zonal_sub (h.length (X.mem (sub p m)).1) this, Pi.smul_apply, Pi.pow_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul]; field_simp; ring

def Determines (b : P → ℝ) : Prop := ∀ {κ Θ} {N : ℝ}, X.Contracts b κ Θ → (∀ p, κ p ≠ 0 → majorant p ≤ N * fib A p) →
  ∀ U ∈ units P, (fun p => U p / fib A p) ∈ Still κ Θ

theorem almost_eq_zero (h : Z.IsBase a b) (det : X.Determines b) (dim : d = 2 * k - 1) (cut : X.region.Cutoff κ) {N : ℝ}
    (one : ∀ p, κ p ≠ 0 → X.region.cut p = 1 ∧ majorant p ≤ N * fib A p) (zero : deg (kl κ * kl X.s * X.Ω) = 0) :
    ∀ᶠ p in almost P, fib A p * κ p ≤ 0 := by
  obtain ⟨δ, pδ, sub⟩ := cut.sub
  have key {x} (m : Made IsPoly x) (s : Finset _) : deg (kl κ * ((∏ t ∈ s, kl (X.wall t ^ 2)) * x)) = 0 := by
    induction m generalizing s with
    | one =>
      rw [mul_one]
      obtain rfl | ne := eq_or_ne s .univ
      · have := X.harmonic (2 * (X.ga i j * X.ga i j) - X.s) (by simp [region]) δ pδ X.Ω κ sub
        simp only [two_mul, map_sub, map_add, mul_sub, mul_add, sub_mul, add_mul, zero, ← sq] at this
        have e (i : Fin k) (f : Fin k → Graph.Cycle P) := Finset.prod_subtype (Finset.univ.erase i) (p := (· ≠ i)) (F := inferInstance) (by simp) f
        rw [show ∏ t, kl (X.wall t ^ 2) = kl (X.ga i j ^ 2) * X.Ω by rw [Fintype.prod_option, Fintype.prod_sum_type, Ω, e, e]; rfl, ← mul_assoc]
        linarith
      have l := (Finset.card_lt_iff_ne_univ s).2 ne
      have := Meets.graded (P := P) (Fin.cons (fun p => fib A p * κ p) fun t p => fib A p * (X.wall (s.equivFin.symm t).1 ^ 2) p)
        (by have := i.pos; simp at l; omega)
      rwa [Fin.prod_univ_succ, Fin.cons_zero, Fintype.prod_equiv s.equivFin.symm _ (fun t => kl (X.wall t.1 ^ 2)) (by intro; rfl),
        Finset.prod_coe_sort s fun t => kl (X.wall t ^ 2)] at this
    | @cons H x poly m ih =>
      have nef (s : Finset _) : NefOn A (X.region.above δ) ((∏ t ∈ s, kl (X.wall t ^ 2)) * x) := by
        induction s using Finset.cons_induction with
        | empty => simpa using nefOn_of_nef m.nef
        | cons t s m ih => rw [Finset.prod_cons, mul_assoc]; exact ih.mul_sq (X.flat_wall t δ pδ)
      have c := X.contracts h cut (fun p ne => (one p ne).1) (fun y n u a b => nef s y n u a fun p ne => sub p (b p ne)) fun t => by
        rw [meet_apply]
        by_cases m : t ∈ s
        · rw [← Finset.mul_prod_erase _ _ m]
          simpa only [mul_assoc] using (X.flat_wall t δ pδ).sq_sq ((∏ t ∈ s.erase t, kl (X.wall t ^ 2)) * x) κ sub
        · simpa only [Finset.prod_insert m, mul_assoc] using ih (insert t s)
      obtain ⟨S, ne, units, e⟩ := id poly
      obtain ⟨f, mf, ef⟩ := S.sup'_induction ne (fun U p => U p / fib A p) (p := (· ∈ Still κ _)) (fun _ a _ => still_max a)
        fun U m => det c (fun p ne => (one p ne).2) U (units U m)
      have := DFunLike.congr_fun (mem_constants.1 mf).1 1
      rwa [lap_apply, mul_one, meet_comm, meet_apply, kl_apply f, kl_mul_cl f.divisor poly.convex.isDivisor fun p l ne => by
        rw [ef p ne, e, Finset.sup'_apply, ← Finset.sup'_div₀ l.le, mul_div_cancel₀ _ l.ne'], mul_assoc, mul_left_comm (cl H)] at this
  exact almost_nonpos fun H poly ε p => ⟨_, κ.divisor, fun p => mul_nonneg (fib_nonneg A p) (cut.nonneg p), fun _ => le_rfl,
    le_of_eq_of_le (by simpa [kl_apply] using key (.prod (s := .univ) poly) ∅) p.le⟩

theorem almost (h : Z.IsBase a b) (det : X.Determines b) (dim : d = 2 * k - 1) {δ : ℝ} (eδ : Z.δ = 20 * δ) :
    ∀ᶠ p in almost P, p ∈ Z.S → offset (Z.pt p) < δ → ‖(Z.pt p).2.1‖ ≤ ‖(Z.pt p).2.1 i‖ → ‖(Z.pt p).2.2‖ ≤ ‖(Z.pt p).2.2 j‖ →
      b p = normSq (detSigma (Z.pt p)) := by
  have pδ : 0 < δ := by linarith [Z.δ_pos]
  let o (a b : Fin k) : ℂ := if a = b then 1 else 0
  have off (p) {r : ℝ} (pr : 0 ≤ r) : offset (Z.pt p) ≤ r ↔ (∀ a b, ‖(Z.pt p).1 a b - o a b‖ ≤ r) ∧ ∀ a b, ‖Z.u a b p‖ ≤ r := by
    simp only [offset, Prod.dist_eq, max_le_iff, dist_pi_le_iff pr, Pi.zero_apply, dist_zero_right]
    simp only [dist_eq_norm, pi_norm_le_iff_of_nonneg pr]; rfl
  have disc {φ : P → ℂ} (m : (fun p => normSq (φ p)) ∈ AgreeingOnSubalgebra (⊤ : Subalgebra ℝ (Fn A)) {p | 0 < X.χ p}) {r : ℝ} (pr : 0 < r) :
      ∃ f : Fn A, ∀ p, 0 < X.χ p → (0 < f p ↔ ‖φ p‖ < r) := m.elim fun f e =>
    ⟨C (r ^ 2) - f, fun p l => by rw [Fn.sub_apply, e.2 p l]; simp [← Complex.sq_norm, sq_lt_sq₀, pr.le]⟩
  have r (a b) := on_normSq (B := (⊤ : Subalgebra ℝ (Fn A))) (S := {p | 0 < X.χ p}) (φ := fun p => Z.u a b p / Z.u i j p)
    ⟨⟨_, trivial, fun _ l => (X.r_eq l a b).1⟩, _, trivial, fun _ l => (X.r_eq l a b).2⟩
  choose f₁ h₁ using fun a b => disc (φ := fun p => (Z.pt p).1 a b - o a b) (on_normSq ⟨⟨X.ga a b - C (o a b).re, trivial,
    fun _ l => by simp [X.g_eq l]⟩, X.gb a b - C (o a b).im, trivial, fun _ l => by simp [X.g_eq l]⟩) pδ
  choose f₂ h₂ using fun a b => disc (φ := Z.u a b) (on_congr (mul_mem (r a b) ⟨X.s, trivial, fun _ => X.s_eq⟩) le_rfl fun _ l => by simp [X.mem l]) pδ
  choose f₃ h₃ using fun a b => disc (r a b) (r := 1.1) (by norm_num)
  choose F _ near using fun m : ℕ => (X.vanishes h false).flat (1 / (m + 1)) (by positivity)
  choose G hG using fun m : ℕ => exists_fn_eq_clip_div_fib (A := A) .majorant m.cast_nonneg
  let κ (m : ℕ) : Fn A := X.χ.pos * ((∏ a, ∏ b, (f₁ a b).pos * ((f₂ a b).pos * (f₃ a b).pos)) *
    ((X.s - C (1 / (m + 1))).pos * ((F m ^ 2 - C ((2 * (1 / (m + 1))) ^ 2)).pos * (C m - G m).pos)))
  have prod (f : Fin k → Fn A) (p : P) : (∏ a, f a) p = ∏ a, f a p := map_prod (ev p) ..
  have supp (m : ℕ) (p) : κ m p ≠ 0 ↔ 0 < X.χ p ∧ (∀ a b, 0 < f₁ a b p ∧ 0 < f₂ a b p ∧ 0 < f₃ a b p) ∧ 1 / (m + 1) < X.s p ∧
      (2 * (1 / (m + 1))) ^ 2 < F m p ^ 2 ∧ G m p < m := by
    simp only [κ, mul_apply, prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
    simp only [pos_apply, Ne, max_eq_right_iff, not_le, Fn.sub_apply, sub_pos, C_apply, Fn.pow_apply]
  have one {p} (m : p ∈ Z.S) (a : offset (Z.pt p) ≤ δ) (b : ‖(Z.pt p).2.1‖ ≤ 1.1 * ‖(Z.pt p).2.1 i‖) (c : ‖(Z.pt p).2.2‖ ≤ 1.1 * ‖(Z.pt p).2.2 j‖) :
      X.region.cut p = 1 := (ramp_nonneg_le_one_spec _ p).2.2.2 <| by
    simp; linarith [X.one m (by linarith) (by linarith [norm_nonneg ((Z.pt p).2.1 i)]) (by linarith [norm_nonneg ((Z.pt p).2.2 j)])]
  have big {p} (m : p ∈ Z.S) : 4⁻¹ ≤ normSq (detAt (Z.pt p)) + normSq (detSigma (Z.pt p)) := by
    grw [← Complex.normSq_nonneg (detSigma _), ← Complex.sq_norm, ← Z.label m]; norm_num
  have pN {p} (m : p ∈ Z.S) := lt_of_lt_of_le (show (0 : ℝ) < 4⁻¹ by simp) (big m)
  have (m : ℕ) : ∀ᶠ p in Graph.almost P, fib A p * κ m p ≤ 0 := by
    have nn (p) : 0 ≤ κ m p := by simp only [κ, mul_apply, prod, pos_apply]; positivity
    have inner (p) (ne : κ m p ≠ 0) : p ∈ Z.S ∧ offset (Z.pt p) ≤ δ ∧ ‖(Z.pt p).2.1‖ ≤ 1.1 * ‖(Z.pt p).2.1 i‖ ∧ ‖(Z.pt p).2.2‖ ≤ 1.1 * ‖(Z.pt p).2.2 j‖ := by
      obtain ⟨l, all, -⟩ := (supp m p).1 ne
      simp only [h₁ _ _ p l, h₂ _ _ p l, h₃ _ _ p l] at all
      obtain ⟨n₁, n₂⟩ := mul_ne_zero_iff.1 (X.mem l).2
      refine ⟨(X.mem l).1, (off p pδ.le).2 ⟨fun a b => (all a b).1.le, fun a b => (all a b).2.1.le⟩,
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (div_le_iff₀ (norm_pos_iff.2 n₁)).1 ?_,
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => (div_le_iff₀ (norm_pos_iff.2 n₂)).1 ?_⟩
      · simpa [Sheet.u, mul_div_mul_right _ _ n₂] using (all a j).2.2.le
      · simpa [Sheet.u, mul_div_mul_left _ _ n₁] using (all i b).2.2.le
    replace one (p ne) := have ⟨a, b, c, d⟩ := inner p ne; one a b c d
    have pη : (0 : ℝ) < 1 / (m + 1) := by positivity
    refine X.almost_eq_zero h det dim (N := m) ⟨nn, _, pη, fun p ne => ⟨by simp [one p ne], ((supp m p).1 ne).2.2.1.le⟩⟩ (fun p ne => ⟨one p ne, ?_⟩)
      (X.volume_eq_zero h eδ _ (min (1 / (m + 1)) ((1 / (m + 1) / 128) ^ 2)) (by positivity) nn fun p ne => ?_)
    · have := ((supp m p).1 ne).2.2.2.2
      rw [hG, clip] at this
      exact (div_le_iff₀ (Z.pos (inner p ne).1)).1 ((min_lt_iff.1 (max_lt_iff.1 this).2).resolve_right (lt_irrefl _)).le
    obtain ⟨a₁, a₂, a₃, a₄⟩ := inner p ne
    obtain ⟨l, -, b₁, b₂, -⟩ := (supp m p).1 ne
    refine ⟨a₁, a₂, a₃, a₄, min_le_of_left_le (b₁.le.trans (X.s_eq l).le), min_le_of_right_le (sq_le_sq.2 ?_)⟩
    have := (abs_sub_abs_le_abs_sub ..).trans ((abs_sub_comm ..).trans_le (near m p (one p ne)))
    have q := pN a₁
    grw [(zonal_sub (h.length a₁) q.ne').1, abs_mul, abs_of_pos (a := 2 / _) (by positivity), ← big a₁] at this
    rw [abs_of_pos (by positivity)]; norm_num only at this
    linarith [lt_of_abs_lt (sq_lt_sq.1 b₂)]
  filter_upwards [eventually_countable_forall.2 this] with p H m lt l₁ l₂
  by_contra ne
  replace one := one m lt.le (by linarith [norm_nonneg ((Z.pt p).2.1 i)]) (by linarith [norm_nonneg ((Z.pt p).2.2 j)])
  have l : 0 < X.χ p := X.pos (by simp [one])
  have q := pN m
  have px := abs_pos.2 ((zonal_sub (h.length m) q.ne').1.trans_ne (mul_ne_zero (sub_ne_zero.2 (Ne.symm ne)) (by positivity)))
  have T := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨n, n₁, n₂, n₃⟩ := ((T.eventually_lt_const ((Complex.normSq_pos.2 (X.mem l).2).trans_eq (X.s_eq l).symm)).and
    ((T.eventually_lt_const (div_pos px three_pos)).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop |majorant p / fib A p|))).exists
  obtain ⟨g, u⟩ := (off p dist_nonneg).1 le_rfl
  refine (supp n p).2 ⟨l, fun a b => ⟨(h₁ a b p l).2 ((g a b).trans_lt lt), (h₂ a b p l).2 ((u a b).trans_lt lt), (h₃ a b p l).2 ?_⟩, n₁,
    sq_lt_sq.2 ?_, by rw [hG, clamp_eq_self_of_abs_le n₃.le]; exact lt_of_abs_lt n₃⟩
    ((nonpos_of_mul_nonpos_right (H n) (Z.pos m)).antisymm (by simp only [κ, mul_apply, prod, pos_apply]; positivity))
  · rw [norm_div]
    exact (div_le_one_of_le₀ ((norm_mul_le_of_le ((norm_le_pi_norm _ a).trans l₁) ((norm_le_pi_norm _ b).trans l₂)).trans (norm_mul ..).ge)
      (norm_nonneg _)).trans_lt (by norm_num)
  · rw [abs_of_pos (by positivity)]; linarith [(abs_sub_abs_le_abs_sub ..).trans (near n p one)]

end Sheet.Affine

end FormsAsCovers.Infinity.Patch
