import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.Absorption
namespace ArtinSoluble.L.Purity₂.GluingLines
open Matrix Lin Filter
set_option linter.unusedSectionVars false
variable {k ι m n : Type} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {ζ ζ' : Matrix m n k → (ι → k) → k}

theorem Merged.rank_one (h : Merged ζ) (o : ζ 0 0 = 1) (a) : ∃ u v, ∀ α β, J ζ (Pi.single a 1) 0 α β = -((α ⬝ᵥ u) * (β ⬝ᵥ v)) := by
  by_cases! z : ∀ α β, J ζ (Pi.single a 1) 0 α β = 0
  · exact ⟨0, 0, by simpa⟩
  obtain ⟨α', β', ne⟩ := z
  obtain ⟨N, e⟩ := h.bil (Pi.single a 1) 0
  refine ⟨N *ᵥ β', (-(J ζ (Pi.single a 1) 0 α' β')⁻¹) • (α' ᵥ* N), fun α β => ?_⟩
  have := ((h.klein o α α' β β').choose_spec.2 a a _ rfl).2.1
  rw [dotProduct_smul, dotProduct_comm β, ← dotProduct_mulVec, ← e, ← e, smul_eq_mul]
  rw [pm] at this; field_simp; linear_combination this

theorem Merged.jets (h : Merged ζ) (o : ζ 0 0 = 1) (ind : Indep ζ 0) : ∃ G : Matrix (n ⊕ ι) (m ⊕ ι) k, ∀ a b, a ≠ b → ∀ α β x y,
    gs G (vecMulVec β α) (Pi.single a x + Pi.single b y) = ζ (vecMulVec β α) (Pi.single a x + Pi.single b y) := by
  choose u v e using h.rank_one o
  choose! A A₁ A₀ using (ind.dual e).1
  choose! B B₁ B₀ using (ind.dual e).2
  obtain ⟨M, hM⟩ := h.one 0
  refine ⟨fromBlocks M (of u)ᵀ (of v) (of fun a b => if a = b then ζ 0 (Pi.single a 1) - 1 else J₂ ζ a b (A a b) (B b a)),
    fun a b ne α β x y => ?_⟩
  have rel := fun a b α α' β β' => ((h.klein o α α' β β').choose_spec.2 a b _ rfl).2.2
  have sy : J₂ ζ b a = J₂ ζ a b := by ext; simp only [J₂, add_comm]; ring
  have r₁ := (rel a b α (A a b) β (B a b)).1
  have r₂ := (rel b a α (A b a) (B a b) (B b a)).1
  have r₃ := (rel b a (A a b) (A b a) β (B b a)).1
  have r₄ := (rel b a (A a b) (A b a) (B a b) (B b a)).1
  obtain ⟨r₅, r₆⟩ := rel a b (A a b) (A b a) (B a b) (B b a)
  simp only [pm, e, sy, A₁ _ _ ne, A₀ _ _ ne, B₁ _ _ ne, B₀ _ _ ne, A₁ _ _ ne.symm, A₀ _ _ ne.symm, B₁ _ _ ne.symm, B₀ _ _ ne.symm]
    at r₁ r₂ r₃ r₄ r₅ r₆
  have val : ζ (vecMulVec β α) (Pi.single a x + Pi.single b y) = (1 + α ⬝ᵥ M *ᵥ β) * ζ 0 (Pi.single a x + Pi.single b y) +
      x * J ζ (Pi.single a 1) 0 α β + y * J ζ (Pi.single b 1) 0 α β + x * y * J₂ ζ a b α β := by
    simp only [fun W => (h.ma W).face a b x y, J₂, J, zero_add, hM, o]; ring
  rw [gs_two_line_expansion, val, (h.ma 0).face, e, e, o, if_pos rfl, if_pos rfl, if_neg ne, if_neg ne.symm, sy]
  linear_combination x * y * (r₁ + (β ⬝ᵥ v a) * r₂ + (α ⬝ᵥ u a) * r₃ - (α ⬝ᵥ u a) * (β ⬝ᵥ v a) * r₄ +
    (1 + α ⬝ᵥ M *ᵥ β) * (r₆ + J₂ ζ a b (A b a) (B b a) * r₄ - (ζ 0 (Pi.single b 1) - 1) * r₅))

variable [Nontrivial ι]

theorem Merged.absorb (h : Merged ζ) (o : ζ 0 0 = 1) (ind : Indep ζ 0) : ∃ G, gs G = ζ := by
  obtain ⟨G, f⟩ := h.jets o ind
  refine ⟨G, ?_⟩
  have h' := merged_blockDet G; have o' := blockDet_zero_zero G
  generalize gs G = ζ' at f h' o'
  choose u v e using h.rank_one o
  have f₀ : ∀ α β, ζ' (vecMulVec β α) 0 = ζ (vecMulVec β α) 0 := fun α β =>
    let ⟨a, b, ne⟩ := exists_pair_ne ι; by simpa using f a b ne α β 0 0
  refine h.ext h' fun α β t => ?_
  have gen : ∀ᶠ A : Bool → n → k in zariskiGeneralPointFilter k _, ∀ᶠ B : Bool → m → k in zariskiGeneralPointFilter k _,
      ζ' (vecMulVec (B true) (A true)) t = ζ (vecMulVec (B true) (A true)) t := by
    filter_upwards [(ind.dual e).1.ev] with A hA
    filter_upwards [(ind.dual e).2.ev] with B hB
    obtain ⟨E, K, hE⟩ := h.klein o (A true) (A false) (B true) (B false)
    obtain ⟨E', K', hE'⟩ := h'.klein o' (A true) (A false) (B true) (B false)
    have := K.unique K' (fun a b x y ne => by
      have d : ∀ x y, ζ' 0 (Pi.single a x + Pi.single b y) = ζ 0 (Pi.single a x + Pi.single b y) := by simpa using f a b ne 0 0
      have j : ∀ x y, J ζ' (Pi.single a x + Pi.single b y) 0 = J ζ (Pi.single a x + Pi.single b y) 0 := fun x y => by
        ext; simp only [J, zero_add, d, f a b ne, f₀, o, o']
      have j₁ := j 1 0; have j₂ := j 0 1
      simp only [Pi.single_zero, add_zero, zero_add] at j₁ j₂
      simp only [d, j, (hE a b _ rfl).1, (hE' a b _ rfl).1, j₁, j₂]) (fun a b x y ne hx hy => by
      have z : ∀ a x, E (Pi.single a x) = 0 := fun a x => by simpa using (hE a a _ rfl).1 x 0
      have j : ∀ a x α β, J ζ (Pi.single a x) 0 α β = x * -((α ⬝ᵥ u a) * (β ⬝ᵥ v a)) := fun a x α β => by
        rw [← e, J, J, h.ma _ 0 a x, h.ma _ 0 a x]; ring
      convert mul_ne_zero (mul_ne_zero hx (neg_ne_zero.2 hy)) (mul_ne_zero (hA a b ne) (hB a b ne)) using 1
      simp [kl_apply, z, j]; ring) t
    have d : ζ' 0 t = ζ 0 t := congrFun this 0
    simpa [J, o, o', d, f₀] using congrFun this 1
  obtain ⟨N, p⟩ := h.one t; obtain ⟨N', p'⟩ := h'.one t
  simp only [p, p'] at gen ⊢
  refine ((IsPolynomialOnLines.const _).add (lp_dot _ true)).eq ((IsPolynomialOnLines.const _).add (lp_dot _ true)) (gen.mono fun A g => ?_) fun _ => α
  simp only [dotProduct_mulVec, dotProduct_comm (_ ᵥ* _)] at g ⊢
  exact ((IsPolynomialOnLines.const _).add (lp_dot _ true)).eq ((IsPolynomialOnLines.const _).add (lp_dot _ true)) g fun _ => β

def LineGauge (G G' : Matrix (n ⊕ ι) (m ⊕ ι) k) : Prop :=
  ∃ d : ι → k, (∀ q, d q ≠ 0) ∧ G' * diagonal (Sum.elim (1 : m → k) d) = diagonal (Sum.elim (1 : n → k) d) * G

theorem lineGauge_of_gs_eq_of_indep_zero {G G' : Matrix (n ⊕ ι) (m ⊕ ι) k} (ind : Indep (gs G) 0) (e : gs G' = gs G) : LineGauge G G' := by
  have ex : ∀ G : Matrix (n ⊕ ι) (m ⊕ ι) k, ∃ M u v g, fromBlocks M (of u)ᵀ (of v) (of g) = G := fun G =>
    ⟨_, G.toBlocks₁₂ᵀ, _, _, fromBlocks_toBlocks G⟩
  obtain ⟨M, u, v, g, rfl⟩ := ex G; obtain ⟨M', u', v', g', rfl⟩ := ex G'
  obtain ⟨du, dv⟩ := ind.dual (u := u) (v := v) fun a α β => by
    have p := gs_two_line_expansion M u v g α β a a 0 0; have q := gs_two_line_expansion M u v g α β a a 1 0; have r := gs_two_line_expansion M u v g 0 0 a a 1 0
    simp at p q r
    simp [J, p, q, r]; ring
  have f := fun α β a b x y => congrFun₂ e (vecMulVec β α) (Pi.single a x + Pi.single b y)
  simp only [gs_two_line_expansion] at f
  obtain rfl : M' = M := ext_bil fun α β => let ⟨a, b, _⟩ := exists_pair_ne ι; by simpa using f α β a b 0 0
  have dg : ∀ a, g' a a = g a a := fun a => by simpa using f 0 0 a a 1 0
  have one : ∀ a, ∃ d : k, d ≠ 0 ∧ u' a = d⁻¹ • u a ∧ v' a = d • v a := fun a => by
    have p : ∀ α β, (α ⬝ᵥ u' a) * (β ⬝ᵥ v' a) = (α ⬝ᵥ u a) * (β ⬝ᵥ v a) := fun α β => by simpa [dg] using f α β a a 1 0
    obtain ⟨b, ne⟩ := exists_ne a
    obtain ⟨α, x, -⟩ := du a b ne.symm; obtain ⟨β, y, -⟩ := dv a b ne.symm
    have q := p α β; rw [x, y, mul_one] at q
    have z := right_ne_zero_of_mul_eq_one q
    refine ⟨_, z, funext fun j => ?_, funext fun i => ?_⟩
    · have := p (Pi.single j 1) β; simp [y] at this ⊢; rw [← this]; field_simp
    · have := p α (Pi.single i 1); simp [x] at this ⊢; rw [← this]; linear_combination -v' a i * q
  choose d nz hu hv using one
  refine ⟨d, nz, ?_⟩
  ext (j | a) (i | b) <;> simp [hu, hv]
  · field_simp [nz b]
  by_cases ne : a = b
  · rw [ne, dg, mul_comm]
  obtain ⟨α, x, x'⟩ := du a b ne; obtain ⟨β, y, y'⟩ := dv b a (Ne.symm ne)
  have p := f 0 0 a b 1 1; have q := f α β a b 1 1
  simp [dg] at p
  simp [dg, p, hu, hv, x, x', y, y'] at q
  rw [← q]; field_simp [nz a]

theorem Indep.shift {t} (ind : Indep ζ t) {c : k} (e : ∀ W s, ζ W (t + s) = c * ζ' W s) : Indep ζ' 0 := by
  have e₀ := fun W => e W 0
  simp only [add_zero] at e₀
  have j : ∀ y α β, J ζ y t α β = c ^ 2 * J ζ' y 0 α β := fun y α β => by simp only [J, e, e₀, zero_add]; ring
  simp only [Indep, j] at ind
  exact fun a b ne => (ind a b ne).imp (fun ⟨p, q, r, s, x⟩ => ⟨p, q, r, s, fun z => x (by linear_combination c ^ 4 * z)⟩)
    fun ⟨p, q, r, s, x⟩ => ⟨p, q, r, s, fun z => x (by linear_combination c ^ 4 * z)⟩

theorem Merged.exists_eq_mul_blockDet_of_merged (h : Merged ζ) {t} (ne : ζ 0 t ≠ 0) (ind : Indep ζ t) : ∃ G, ∀ W s, ζ W s = ζ 0 0 * gs G W s := by
  have h' : Merged fun W s => (ζ 0 t)⁻¹ * ζ W (t + s) := ⟨fun W => ((h.ma W).shift t).const_mul _, by simpa, fun s z =>
    (h.pure _ (right_ne_zero_of_mul z)).imp fun G e W => by rw [e, mul_assoc]⟩
  obtain ⟨G, e⟩ := h'.absorb (by simp [ne]) (ind.shift (c := ζ 0 t) (by simp [ne]))
  obtain ⟨H, -, f⟩ := exists_blockDet_add_eq_mul G (t := -t) (by simp [e, ne, h.ne])
  exact ⟨H, fun W s => by simpa [e, mul_assoc, ne] using f W s⟩

theorem lineGauge_of_gs_eq_of_indep {G G' : Matrix (n ⊕ ι) (m ⊕ ι) k} {t} {c : k} (hG : ∀ W s, ζ W s = c * gs G W s) (ne : ζ 0 t ≠ 0) (ind : Indep ζ t)
    (e : gs G' = gs G) : LineGauge G G' := by
  have nz : gs G 0 t ≠ 0 := right_ne_zero_of_mul (hG 0 t ▸ ne)
  obtain ⟨H, p, f⟩ := exists_blockDet_add_eq_mul G nz; obtain ⟨H', p', f'⟩ := exists_blockDet_add_eq_mul G' (e ▸ nz)
  obtain ⟨d, z, g⟩ := lineGauge_of_gs_eq_of_indep_zero (G := H) (G' := H') (ind.shift (c := c * gs G 0 t) fun W s => by rw [hG, f, mul_assoc])
    (funext₂ fun W s => mul_left_cancel₀ nz (by rw [← f, ← e, f']))
  refine ⟨d, z, ?_⟩
  have com : diagonal (Sum.elim (1 : m → k) d) * fromBlocks (0 : Matrix m n k) 0 0 (diagonal t) =
      fromBlocks (0 : Matrix m n k) 0 0 (diagonal t) * diagonal (Sum.elim (1 : n → k) d) := by
    ext (i | i) (j | j) <;> simp [diagonal_apply]; grind
  generalize fromBlocks (0 : Matrix m n k) 0 0 (diagonal t) = T, diagonal (Sum.elim (1 : m → k) d) = R,
    diagonal (Sum.elim (1 : n → k) d) = C at p p' g com
  have a : (1 - H' * T) * G' = H' := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add]; simpa [Matrix.mul_add, Matrix.mul_assoc] using p'.symm
  have b : (1 - H' * T) * (C * G) = H' * R := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add]
    conv_lhs => rw [← p, ← Matrix.mul_assoc, ← g, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc R, com]
    simp only [Matrix.mul_assoc]
  have i : (1 + G' * T) * (1 - H' * T) = 1 := mul_eq_one_comm.1 (by rw [Matrix.mul_add, ← Matrix.mul_assoc, a]; simp)
  rw [← Matrix.one_mul (C * G), ← i, Matrix.mul_assoc, b, ← Matrix.mul_assoc, ← a, ← Matrix.mul_assoc, i, Matrix.one_mul]

end ArtinSoluble.L.Purity₂.GluingLines
