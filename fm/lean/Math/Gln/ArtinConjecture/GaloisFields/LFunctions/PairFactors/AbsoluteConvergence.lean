import Gln.ArtinConjecture.GaloisFields.LFunctions.PairFactors.BilinearBounds
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FactorAbsoluteConvergence
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

lemma sh_add' {B : Places} (u v : B.P → ℂ) (z : ℂ) : sh (u + v) z = sh u z + sh v z := by
  funext p
  simp [sh, add_mul]

lemma sh_sub' {B : Places} (u v : B.P → ℂ) (z : ℂ) : sh (u - v) z = sh u z - sh v z := by
  funext p
  simp [sh, sub_mul]

lemma J_nil {B : Base} (W : TowerWithFamilies B) : W.J [] = 0 := by simp [TowerWithFamilies.J]

lemma J_cons {B : Base} (W : TowerWithFamilies B) (a : Ptc B) (l : List (Ptc B)) : W.J (a :: l) = W.chg a + W.J l := by
  simp [TowerWithFamilies.J]

lemma length_members_le_two {B : Base} (ξ : KindPoint B) : (kindPointMembers ξ).length ≤ 2 := by
  obtain ⟨π | ⟨π, π', z⟩, s⟩ := ξ <;> simp [kindPointMembers]

section world
variable {B : Base} {c : Consts} {W : TowerWithFamilies B} (M : ArtinGalois.MeanValueSeriesProperties.Mono) (hW : W.Ax c)
include M hW

lemma pairingSummableBounded_and_pairFactor_eq_D {i : W.Fam} {b η : ℝ} (hb : 0 ≤ b) (hη : 0 < η)
    (hd : ∀ π, W.Pool c i π → Summable (fun p => ‖sh (W.dat π) (η : ℂ) p‖ ^ 2) ∧
      nsq (sh (W.dat π) (η : ℂ)) ≤ b)
    (γ : ℂ) (a a' : Ptc B) (ha : W.Pool c i a.1) (ha' : W.Pool c i a'.1)
    (h : |a.2.re| + |a'.2.re| + 2 * η ≤ γ.re) :
    PairingSummableBounded (sh (W.chg a) γ) (W.chg a') (4 * b) ∧ W.pf γ a a' = D (sh (W.chg a) γ) (W.chg a') := by
  obtain ⟨π, s⟩ := a
  obtain ⟨π₁, s₁⟩ := a'
  dsimp only at ha ha' h
  have hs := pool_star hW ha
  have hs₁ := pool_star hW ha'
  have b1 := neg_abs_le s.re
  have b2 := le_abs_self s.re
  have b3 := neg_abs_le s₁.re
  have b4 := le_abs_self s₁.re
  have pb : ∀ (ρ ρ' : B.Form) (w w' : ℂ), W.Pool c i ρ → W.Pool c i ρ' → 2 * η ≤ (γ + w + w').re →
      PairingSummableBounded (sh (sh (W.dat ρ) w) γ) (sh (W.dat ρ') w') b ∧
      pr (sh (sh (W.dat ρ) w) γ) (sh (W.dat ρ') w') = pr (sh (W.dat ρ) (γ + w + w')) (W.dat ρ') := by
    intro ρ ρ' w w' h1 h2 hre
    rw [sh_sh M hW.pl]
    refine ⟨pairingSummableBounded_shift M hW.pl _ _ _ _ (γ + w + w' - η) η η b hb (by ring) ?_ (by simp) (hd ρ h1) (hd ρ' h2), ?_⟩
    · simp only [Complex.sub_re, Complex.ofReal_re]
      linarith
    · rw [pairing_shift_shift_eq_of_add_eq M hW.pl _ _ (z₁' := γ + w + w') (z₂' := 0) (by ring), sh_zero]
  have st2 : ∀ ρ : B.Form, B.star (B.star ρ) = ρ := fun ρ => (hW.a4.star ρ).1
  obtain ⟨A1, E1⟩ := pb (B.star π) (B.star π₁) (-s) (-s₁) hs hs₁ (by simp; linarith)
  obtain ⟨A2, E2⟩ := pb (B.star π) π₁ (-s) s₁ hs ha' (by simp; linarith)
  obtain ⟨A3, E3⟩ := pb π (B.star π₁) s (-s₁) ha hs₁ (by simp; linarith)
  obtain ⟨A4, E4⟩ := pb π π₁ s s₁ ha ha' (by simp; linarith)
  obtain ⟨L1, F1⟩ := pairingSummableBounded_sub_right A1 A2
  obtain ⟨L2, F2⟩ := pairingSummableBounded_sub_right A3 A4
  obtain ⟨L, F⟩ := pairingSummableBounded_sub_left L1 L2
  have ec : sh (W.chg (π, s)) γ = sh (sh (W.dat (B.star π)) (-s)) γ - sh (sh (W.dat π) s) γ := sh_sub' _ _ _
  have ec₁ : W.chg (π₁, s₁) = sh (W.dat (B.star π₁)) (-s₁) - sh (W.dat π₁) s₁ := rfl
  rw [ec, ec₁]
  refine ⟨⟨L.1, L.2.trans (by linarith)⟩, ?_⟩
  have sw : pr (sh (W.dat π₁) (γ + s₁ - s)) (W.dat (B.star π))
      = pr (sh (W.dat (B.star π)) (γ + s₁ - s)) (W.dat π₁) := by
    rw [pairing_comm_data M hW.pl]
    have hsp := pairing_shift_shift_eq_of_add_eq M hW.pl (W.dat (B.star π)) (W.dat π₁) (z₁ := 0) (z₂ := γ + s₁ - s)
      (z₁' := γ + s₁ - s) (z₂' := 0) (by ring)
    rw [sh_zero, sh_zero] at hsp
    exact hsp
  unfold TowerWithFamilies.pf
  rw [DL_eq_D_shift_star M hW hs.1 ha'.1 (by simp; linarith), DL_eq_D_shift_star M hW ha.1 hs₁.1 (by simp; linarith),
    DL_eq_D_shift_star M hW ha.1 ha'.1 (by simp; linarith), DL_eq_D_shift_star M hW ha'.1 ha.1 (by simp; linarith)]
  simp only [D, st2, sw, F, F1, F2, E1, E2, E3, E4, ← Complex.exp_neg, ← Complex.exp_add]
  ring_nf

lemma J_right {i : W.Fam} {b η : ℝ} (hb : 0 ≤ b) (hη : 0 < η)
    (hd : ∀ π, W.Pool c i π → Summable (fun p => ‖sh (W.dat π) (η : ℂ) p‖ ^ 2) ∧
      nsq (sh (W.dat π) (η : ℂ)) ≤ b)
    (γ : ℂ) (a : Ptc B) (ha : W.Pool c i a.1) (l' : List (Ptc B))
    (h : ∀ a' ∈ l', W.Pool c i a'.1 ∧ |a.2.re| + |a'.2.re| + 2 * η ≤ γ.re) :
    PairingSummableBounded (sh (W.chg a) γ) (W.J l') (l'.length * (4 * b)) ∧
      (l'.map fun a' => W.pf γ a a').prod = D (sh (W.chg a) γ) (W.J l') := by
  induction l' with
  | nil => simp [PairingSummableBounded, pr, J_nil, D]
  | cons x l ih =>
    obtain ⟨hx, hx'⟩ := h x (List.mem_cons_self ..)
    obtain ⟨P, e⟩ := pairingSummableBounded_and_pairFactor_eq_D M hW hb hη hd γ a x ha hx hx'
    obtain ⟨Q, f⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨R, g⟩ := pairingSummableBounded_add_right P Q
    rw [J_cons]
    refine ⟨⟨R.1, R.2.trans ?_⟩, ?_⟩
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · simp only [List.map_cons, List.prod_cons, f, e, D, g, Complex.exp_add]

lemma J_both {i : W.Fam} {b η : ℝ} (hb : 0 ≤ b) (hη : 0 < η)
    (hd : ∀ π, W.Pool c i π → Summable (fun p => ‖sh (W.dat π) (η : ℂ) p‖ ^ 2) ∧
      nsq (sh (W.dat π) (η : ℂ)) ≤ b)
    (γ : ℂ) (l l' : List (Ptc B)) (hl' : l'.length ≤ 2)
    (h : ∀ a ∈ l, ∀ a' ∈ l', W.Pool c i a.1 ∧ W.Pool c i a'.1 ∧ |a.2.re| + |a'.2.re| + 2 * η ≤ γ.re)
    (hne : l' ≠ []) :
    PairingSummableBounded (sh (W.J l) γ) (W.J l') (l.length * (8 * b)) ∧
      (l.map fun a => (l'.map fun a' => W.pf γ a a').prod).prod = D (sh (W.J l) γ) (W.J l') := by
  induction l with
  | nil =>
    have e : sh (0 : B.P → ℂ) γ = 0 := by
      funext p
      simp [sh]
    simp [PairingSummableBounded, pr, J_nil, D, e]
  | cons x l ih =>
    obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨P, e⟩ := J_right M hW hb hη hd γ x (h x (List.mem_cons_self ..) a₀ ha₀).1 l'
      (fun a' ha' => (h x (List.mem_cons_self ..) a' ha').2)
    obtain ⟨Q, f⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨R, g⟩ := pairingSummableBounded_add_left P Q
    rw [J_cons, sh_add']
    refine ⟨⟨R.1, R.2.trans ?_⟩, ?_⟩
    · have h2 : (l'.length : ℝ) ≤ 2 := by exact_mod_cast hl'
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith
    · simp only [List.map_cons, List.prod_cons, f, e, D, g, Complex.exp_add]

lemma differentiableAt_DL_and_ne_zero {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (W.DL π π') z ∧ W.DL π π' z ≠ 0 := by
  constructor
  · have hD : DifferentiableAt ℂ (W.DD π π') z := by
      refine (hW.a4.hol π π' h h' z ?_).differentiableAt
      have : (0 : ℝ) < c.ϑ := div_pos one_pos (by positivity)
      show -c.ϑ ≤ z.re
      linarith
    have hz0 : z ≠ 0 := by
      intro he
      rw [he] at hz
      simp at hz
    unfold TowerWithFamilies.DL
    by_cases he : π = π'
    · simp only [if_pos he]
      exact (hD.mul (differentiableAt_id.add_const 1)).div differentiableAt_id hz0
    · simp only [if_neg he]
      exact hD
  · rw [DL_eq_D_shift_star M hW h h' hz]
    exact Complex.exp_ne_zero _

lemma differentiableAt_pairFactor {i : W.Fam} (π π₁ : B.Form) (ha : W.Pool c i π) (ha' : W.Pool c i π₁)
    (f g h : ℂ × ℂ × ℂ → ℂ) (v : ℂ × ℂ × ℂ) (hf : DifferentiableAt ℂ f v) (hg : DifferentiableAt ℂ g v)
    (hh : DifferentiableAt ℂ h v) (hlt : |(g v).re| + |(h v).re| < (f v).re) :
    DifferentiableAt ℂ (fun u => W.pf (f u) (π, g u) (π₁, h u)) v := by
  have hs := pool_star hW ha
  have hs₁ := pool_star hW ha'
  have b1 := neg_abs_le (g v).re
  have b2 := le_abs_self (g v).re
  have b3 := neg_abs_le (h v).re
  have b4 := le_abs_self (h v).re
  obtain ⟨d1, -⟩ := differentiableAt_DL_and_ne_zero M hW hs.1 ha'.1 (z := f v - g v - h v) (by simp; linarith)
  obtain ⟨d2, -⟩ := differentiableAt_DL_and_ne_zero M hW ha.1 hs₁.1 (z := f v + g v + h v) (by simp; linarith)
  obtain ⟨d3, n3⟩ := differentiableAt_DL_and_ne_zero M hW ha.1 ha'.1 (z := f v + g v - h v) (by simp; linarith)
  obtain ⟨d4, n4⟩ := differentiableAt_DL_and_ne_zero M hW ha'.1 ha.1 (z := f v + h v - g v) (by simp; linarith)
  have D1 : DifferentiableAt ℂ (fun u => W.DL (B.star π) π₁ (f u - g u - h u)) v :=
    DifferentiableAt.comp (f := fun u => f u - g u - h u) v d1 ((hf.sub hg).sub hh)
  have D2 : DifferentiableAt ℂ (fun u => W.DL π (B.star π₁) (f u + g u + h u)) v :=
    DifferentiableAt.comp (f := fun u => f u + g u + h u) v d2 ((hf.add hg).add hh)
  have D3 : DifferentiableAt ℂ (fun u => W.DL π π₁ (f u + g u - h u)) v :=
    DifferentiableAt.comp (f := fun u => f u + g u - h u) v d3 ((hf.add hg).sub hh)
  have D4 : DifferentiableAt ℂ (fun u => W.DL π₁ π (f u + h u - g u)) v :=
    DifferentiableAt.comp (f := fun u => f u + h u - g u) v d4 ((hf.add hh).sub hg)
  simp only [TowerWithFamilies.pf]
  exact ((D1.mul D2).mul (D3.inv n3)).mul (D4.inv n4)

end world

def memberOffsets {B : Base} : Kind B → List (B.Form × ℂ)
  | .inl π => [(π, 0)]
  | .inr (π, π', z) => [(π, 0), (π', z)]

lemma mems_eq_map_offs {B : Base} (κ : Kind B) (s : ℂ) : kindPointMembers (κ, s) = (memberOffsets κ).map fun q => (q.1, s - q.2) := by
  obtain π | ⟨π, π', z⟩ := κ <;> simp [kindPointMembers, memberOffsets]

lemma diff_list_prod {α : Type} (l : List α) (F : α → ℂ × ℂ × ℂ → ℂ) (v : ℂ × ℂ × ℂ)
    (h : ∀ a ∈ l, DifferentiableAt ℂ (F a) v) : DifferentiableAt ℂ (fun u => (l.map fun a => F a u).prod) v := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h x (List.mem_cons_self ..)).mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

lemma differentiableAt_list_prod_prod {α β : Type} (l : List α) (m : List β) (F : α → β → ℂ × ℂ × ℂ → ℂ) (v : ℂ × ℂ × ℂ)
    (h : ∀ a ∈ l, ∀ b ∈ m, DifferentiableAt ℂ (F a b) v) :
    DifferentiableAt ℂ (fun u => (l.map fun a => (m.map fun b => F a b u).prod).prod) v :=
  diff_list_prod l (fun a u => (m.map fun b => F a b u).prod) v
    fun a ha => diff_list_prod m (F a) v (h a ha)

theorem fAbs_proof : ArtinGalois.FactorConvergenceClaims.InteractionAbsolutelyConvergent := by
  intro hT B c W hW
  have M : ArtinGalois.MeanValueSeriesProperties.Mono := hT.1.1
  refine ⟨fun i κ κ₁ v hv => DifferentiableAt.differentiableWithinAt ?_, fun ε hε => ?_⟩
  · simp only [pfG, mems_eq_map_offs, List.map_map, Function.comp_def]
    have key : ∀ q ∈ memberOffsets κ, ∀ r ∈ memberOffsets κ₁,
        DifferentiableAt ℂ (fun u : ℂ × ℂ × ℂ => W.pf u.1 (q.1, u.2.1 - q.2) (r.1, u.2.2 - r.2)) v := by
      intro q hq r hr
      obtain ⟨h1, h2, h3⟩ := hv (q.1, v.2.1 - q.2) (by rw [mems_eq_map_offs]; exact List.mem_map.2 ⟨q, hq, rfl⟩)
        (r.1, v.2.2 - r.2) (by rw [mems_eq_map_offs]; exact List.mem_map.2 ⟨r, hr, rfl⟩)
      exact differentiableAt_pairFactor M hW q.1 r.1 h1 h2 (fun u => u.1) (fun u => u.2.1 - q.2) (fun u => u.2.2 - r.2) v
        (by fun_prop) (by fun_prop) (by fun_prop) h3
    exact differentiableAt_list_prod_prod (memberOffsets κ) (memberOffsets κ₁) _ v key
  · obtain ⟨T₀, hT₀⟩ := dat_small hW (δ := ε / 16) (by positivity)
    refine ⟨1, T₀, one_pos, fun i hi γ ξ ξ₁ x x₁ hx hx₁ hγ => ?_⟩
    obtain ⟨hL, hd⟩ := hT₀ i hi
    have hι : 0 < W.ι i := div_pos one_pos (by linarith)
    have hne : kindPointMembers ξ₁ ≠ [] := by
      obtain ⟨π | ⟨π, π', z⟩, s⟩ := ξ₁ <;> simp [kindPointMembers]
    obtain ⟨P, e⟩ := J_both M hW (b := ε / 16 * W.𝓛 i) (η := W.ι i / 4) (by positivity) (by linarith)
      (fun π hπ => hd π hπ _ le_rfl) γ (kindPointMembers ξ) (kindPointMembers ξ₁) (length_members_le_two ξ₁)
      (fun a ha a' ha' => ⟨(hx a ha).1, (hx₁ a' ha').1, by linarith [(hx a ha).2, (hx₁ a' ha').2]⟩) hne
    refine ⟨e, ?_⟩
    rw [show pfG W γ ξ ξ₁ = D (sh (chG W ξ) γ) (chG W ξ₁) from e, one_mul, D, Complex.norm_exp,
      Real.rpow_def_of_pos (by linarith [hW.T1 i]), Real.exp_le_exp]
    refine (Complex.re_le_norm _).trans (P.2.trans ?_)
    have h2 : ((kindPointMembers ξ).length : ℝ) ≤ 2 := by exact_mod_cast length_members_le_two ξ
    have h3 : 0 ≤ ε * W.𝓛 i := by positivity
    change _ ≤ W.𝓛 i * ε
    nlinarith

end ArtinGaloisProofs.FactorAbsoluteConvergence
