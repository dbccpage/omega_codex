import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.KleinQuadric
namespace ArtinSoluble.L.Purity₂.GluingLines
open Matrix Lin Filter
set_option linter.unusedSectionVars false
variable {k ι m n : Type} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {ζ ζ' : Matrix m n k → (ι → k) → k}

def J (ζ : Matrix m n k → (ι → k) → k) (y t : ι → k) (α : n → k) (β : m → k) : k :=
  ζ 0 t * ζ (vecMulVec β α) (t + y) - ζ 0 (t + y) * ζ (vecMulVec β α) t

theorem det_one (α : n → k) (β : m → k) (G : Matrix n m k) : (1 + vecMulVec β α * G).det = 1 + α ⬝ᵥ G *ᵥ β := by
  simpa using det_sum (fun _ : Unit => β) (fun _ => α) G

theorem ext_bil {G H : Matrix n m k} (h : ∀ α β, α ⬝ᵥ G *ᵥ β = α ⬝ᵥ H *ᵥ β) : G = H := by
  ext j i; simpa using h (Pi.single j 1) (Pi.single i 1)

theorem IsMultiAffine₂.face {D : (ι → k) → k} (h : IsMultiAffine₂ D) (a b x y) : D (Pi.single a x + Pi.single b y) = (1 - x) * (1 - y) * D 0 +
    x * (1 - y) * D (Pi.single a 1) + (1 - x) * y * D (Pi.single b 1) + x * y * D (Pi.single a 1 + Pi.single b 1) := by
  have p := h 0 a x; have q := h (Pi.single b 1) a x
  simp only [add_comm (Pi.single b 1 : ι → k)] at q; simp only [zero_add] at p
  rw [h, p, q]; ring

theorem biquadratic_identity_coeffs {g h d e₀ e₁ e₂ e A B P Q R S : k} (H : ∀ x y, (1 + g * x + h * y + d * x * y) * (e₀ + e₁ * x + e₂ * y + e * x * y) =
    A * x ^ 2 + B * y ^ 2 + S * x * y + P * x ^ 2 * y + Q * x * y ^ 2 + R * x ^ 2 * y ^ 2) :
    e₀ = 0 ∧ e₁ = 0 ∧ e₂ = 0 ∧ e = S ∧ A = 0 ∧ P = g * S ∧ R = d * S := by
  obtain rfl : e₀ = 0 := by linear_combination H 0 0
  obtain rfl : e₁ = 0 := by linear_combination (H 1 0 - H (-1) 0) / 2
  obtain rfl : e₂ = 0 := by linear_combination (H 0 1 - H 0 (-1)) / 2
  obtain rfl : A = 0 := by linear_combination -H 1 0
  obtain rfl : B = 0 := by linear_combination -H 0 1
  obtain rfl : e = S := by linear_combination (H 1 1 - H 1 (-1) - H (-1) 1 + H (-1) (-1)) / 4
  exact ⟨rfl, rfl, rfl, rfl, rfl, by linear_combination -(H 1 1 - H 1 (-1) + H (-1) 1 - H (-1) (-1)) / 4,
    by linear_combination -(H 1 1 + H 1 (-1) + H (-1) 1 + H (-1) (-1)) / 4⟩

def pm (P Q : (n → k) → (m → k) → k) (α α' : n → k) (β β' : m → k) : k := P α β * Q α' β' + P α' β' * Q α β - P α β' * Q α' β - P α' β * Q α β'

def J₂ (ζ : Matrix m n k → (ι → k) → k) (a b : ι) (α : n → k) (β : m → k) : k :=
  J ζ (Pi.single a 1 + Pi.single b 1) 0 α β - J ζ (Pi.single a 1) 0 α β - J ζ (Pi.single b 1) 0 α β

namespace Merged
variable (h : Merged ζ)
include h

theorem lp (W) : IsPolynomialOnLines (ζ W) := (h.ma W).lp

theorem ev : ∀ᶠ t in zariskiGeneralPointFilter k _, ζ 0 t ≠ 0 := (h.lp 0).ev h.ne

theorem one (t) : ∃ N : Matrix n m k, ∀ α β, ζ (vecMulVec β α) t = ζ 0 t + α ⬝ᵥ N *ᵥ β := by
  let N (t) : Matrix n m k := .of fun j i => ζ (vecMulVec (Pi.single i 1) (Pi.single j 1)) t - ζ 0 t
  refine ⟨N t, fun α β => (h.lp _).eq (v := fun t => ζ 0 t + α ⬝ᵥ N t *ᵥ β) ((h.lp 0).add
    (.sum _ fun j => (IsPolynomialOnLines.const _).mul (.sum _ fun i => ((h.lp _).sub (h.lp 0)).mul (.const _)))) (h.ev.mono fun t ne => ?_) t⟩
  obtain ⟨G, e⟩ := h.pure t ne
  have : N t = ζ 0 t • G := by ext; simp only [N, of_apply]; rw [e, det_one]; simp; ring
  rw [this, e, det_one, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring

theorem bil (y t) : ∃ N : Matrix n m k, ∀ α β, J ζ y t α β = α ⬝ᵥ N *ᵥ β := by
  obtain ⟨N, e⟩ := h.one t; obtain ⟨N', e'⟩ := h.one (t + y)
  exact ⟨ζ 0 t • N' - ζ 0 (t + y) • N, fun α β => by simp [J, e, e', sub_mulVec, smul_mulVec]; ring⟩

theorem two (α α' β β') : ∀ t, ζ 0 t * ζ (vecMulVec β α + vecMulVec β' α') t =
    ζ (vecMulVec β α) t * ζ (vecMulVec β' α') t - (ζ (vecMulVec β' α) t - ζ 0 t) * (ζ (vecMulVec β α') t - ζ 0 t) := by
  refine ((h.lp _).mul (h.lp _)).eq (((h.lp _).mul (h.lp _)).sub (((h.lp _).sub (h.lp _)).mul ((h.lp _).sub (h.lp _)))) (h.ev.mono fun t ne => ?_)
  obtain ⟨G, e⟩ := h.pure t ne
  have := det_sum ![β, β'] ![α, α'] G
  simp [det_fin_two] at this
  simp only [e (_ + _), e (vecMulVec _ _), det_one, this]; ring

theorem ext (h' : Merged ζ') (e : ∀ α β t, ζ' (vecMulVec β α) t = ζ (vecMulVec β α) t) : ζ' = ζ := by
  refine funext fun W => funext ((h'.lp W).eq (h.lp W) (h.ev.mono fun t ne => ?_))
  have z : ζ' 0 t = ζ 0 t := by simpa using e 0 0 t
  obtain ⟨G, g⟩ := h.pure t ne; obtain ⟨G', g'⟩ := h'.pure t (z ▸ ne)
  rw [g, g', z, ext_bil (G := G') (H := G) fun α β => by have := e α β t; rw [g, g', z] at this; simpa [det_one, ne] using this]

theorem klein (o : ζ 0 0 = 1) (α α' β β') : ∃ E : (ι → k) → k,
    Klein (fun t => ![ζ 0 t, J ζ t 0 α β, J ζ t 0 α β', J ζ t 0 α' β, J ζ t 0 α' β', E t]) ∧ ∀ a b S,
      S = pm (J ζ (Pi.single a 1) 0) (J ζ (Pi.single b 1) 0) α α' β β' → (∀ x y, E (Pi.single a x + Pi.single b y) = x * y * S) ∧
      pm (J ζ (Pi.single a 1) 0) (J ζ (Pi.single a 1) 0) α α' β β' / 2 = 0 ∧
      pm (J ζ (Pi.single a 1) 0) (J₂ ζ a b) α α' β β' = (ζ 0 (Pi.single a 1) - 1) * S ∧
      pm (J₂ ζ a b) (J₂ ζ a b) α α' β β' / 2 = (ζ 0 (Pi.single a 1 + Pi.single b 1) - ζ 0 (Pi.single a 1) - ζ 0 (Pi.single b 1) + 1) * S := by
  have j : ∀ α β, IsMultiAffine₂ fun t => J ζ t 0 α β := fun α β => by
    simpa [J, o, mul_comm] using (h.ma (vecMulVec β α)).sub ((h.ma 0).const_mul (ζ (vecMulVec β α) 0))
  obtain ⟨E, ma, e⟩ : ∃ E, IsMultiAffine₂ E ∧ ∀ t, ζ 0 t * E t = J ζ t 0 α β * J ζ t 0 α' β' - J ζ t 0 α β' * J ζ t 0 α' β := by
    refine ⟨_, (((((h.ma (vecMulVec β α + vecMulVec β' α')).sub ((j α β).const_mul (ζ (vecMulVec β' α') 0))).sub
      ((j α' β').const_mul (ζ (vecMulVec β α) 0))).add ((j α β').const_mul (ζ (vecMulVec β α') 0 - 1))).add
      ((j α' β).const_mul (ζ (vecMulVec β' α) 0 - 1))).sub ((h.ma 0).const_mul (ζ (vecMulVec β α + vecMulVec β' α') 0)), fun t => ?_⟩
    have := h.two α α' β β' 0
    simp only [J, o, zero_add] at this ⊢
    linear_combination h.two α α' β β' t - ζ 0 t ^ 2 * this
  refine ⟨E, ⟨fun i => ?_, fun t => by simp [kl_apply]; linear_combination 2 * e t⟩, fun a b S hS => ?_⟩
  · fin_cases i; exacts [h.ma 0, j α β, j α β', j α' β, j α' β', ma]
  have z : ∀ α β, J ζ 0 0 α β = 0 := by simp [J]
  have : ∀ P : Prop, E 0 = 0 ∧ E (Pi.single a 1) - E 0 = 0 ∧ E (Pi.single b 1) - E 0 = 0 ∧
      E (Pi.single a 1 + Pi.single b 1) - E (Pi.single a 1) - E (Pi.single b 1) + E 0 = S ∧ P →
      (∀ x y : k, E (Pi.single a x + Pi.single b y) = x * y * S) ∧ P := fun P r =>
    ⟨fun x y => by linear_combination ma.face a b x y + r.1 + x * r.2.1 + y * r.2.2.1 + x * y * r.2.2.2.1, r.2.2.2.2⟩
  apply this
  refine biquadratic_identity_coeffs (h := ζ 0 (Pi.single b 1) - 1) (B := pm (J ζ (Pi.single b 1) 0) (J ζ (Pi.single b 1) 0) α α' β β' / 2)
    (Q := pm (J ζ (Pi.single b 1) 0) (J₂ ζ a b) α α' β β') fun x y => ?_
  have := e (Pi.single a x + Pi.single b y)
  simp only [ma.face a b x y, (h.ma 0).face a b x y, fun α β => (j α β).face a b x y, z, o] at this
  simp only [hS, pm, J₂]
  linear_combination this

end Merged

def gs (G : Matrix (n ⊕ ι) (m ⊕ ι) k) (W : Matrix m n k) (t : ι → k) : k := (1 + fromBlocks W 0 0 (diagonal t) * G).det

theorem exists_blockDet_add_eq_mul (G : Matrix (n ⊕ ι) (m ⊕ ι) k) {t} (ne : gs G 0 t ≠ 0) :
    ∃ H : Matrix (n ⊕ ι) (m ⊕ ι) k, H * (1 + fromBlocks (0 : Matrix m n k) 0 0 (diagonal t) * G) = G ∧ ∀ W s, gs G W (t + s) = gs G 0 t * gs H W s := by
  obtain ⟨H, e⟩ : ∃ H : Matrix (n ⊕ ι) (m ⊕ ι) k, H * (1 + fromBlocks (0 : Matrix m n k) 0 0 (diagonal t) * G) = G :=
    ⟨_, nonsing_inv_mul_cancel_right _ G ne.isUnit⟩
  refine ⟨H, e, fun W s => ?_⟩
  rw [mul_comm, gs, gs, gs, ← det_mul, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.one_mul, add_assoc, ← Matrix.add_mul, fromBlocks_add]
  simp; rfl

@[simp] theorem blockDet_zero_zero (G : Matrix (n ⊕ ι) (m ⊕ ι) k) : gs G 0 0 = 1 := by simp [gs]

theorem blocks_single (W : Matrix m n k) (t : ι → k) (q u) : fromBlocks W 0 0 (diagonal (t + Pi.single q u)) =
    fromBlocks W 0 0 (diagonal t) + u • vecMulVec (Pi.single (.inr q) 1) (Pi.single (.inr q) 1) := by
  ext (i | i) (j | j) <;> simp [vecMulVec_apply, diagonal_apply, Pi.single_apply]; grind

theorem merged_blockDet (G : Matrix (n ⊕ ι) (m ⊕ ι) k) : Merged (gs G) where
  ma W t q u := by simpa only [gs, blocks_single, one_mul, one_smul] using (IsForm.det 1 G).affine _ _ _ u
  ne := by simp
  pure t ne := by
    obtain ⟨H, -, e⟩ := exists_blockDet_add_eq_mul G ne
    refine ⟨H.toBlocks₁₁, fun W => ?_⟩
    rw [← add_zero t, e, add_zero]; congr 1
    rw [gs, ← fromBlocks_toBlocks H, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_add]; simp

theorem gs_two_line_expansion (M : Matrix n m k) (u : ι → n → k) (v : ι → m → k) (g : ι → ι → k) (α β a b x y) :
    gs (fromBlocks M (of u)ᵀ (of v) (of g)) (vecMulVec β α) (Pi.single a x + Pi.single b y) =
      (1 + α ⬝ᵥ M *ᵥ β) * ((1 + x * g a a) * (1 + y * g b b) - x * y * g a b * g b a) - x * (α ⬝ᵥ u a) * (β ⬝ᵥ v a) * (1 + y * g b b) -
      y * (α ⬝ᵥ u b) * (β ⬝ᵥ v b) * (1 + x * g a a) + x * y * ((α ⬝ᵥ u a) * g a b * (β ⬝ᵥ v b) + (α ⬝ᵥ u b) * g b a * (β ⬝ᵥ v a)) := by
  have : fromBlocks (vecMulVec β α) 0 0 (diagonal (Pi.single a x + Pi.single b y)) = ∑ i, vecMulVec
      (![Sum.elim β 0, Sum.elim 0 (Pi.single a 1), Sum.elim 0 (Pi.single b 1)] i)
      (![Sum.elim α 0, Sum.elim 0 (Pi.single a x), Sum.elim 0 (Pi.single b y)] i) := by
    ext (i | i) (j | j) <;> simp [Fin.sum_univ_three, vecMulVec_apply, diagonal_apply, Pi.single_apply]; grind
  have e : ∀ a, (of v *ᵥ β) a = β ⬝ᵥ v a := fun a => dotProduct_comm _ _
  rw [gs, this, det_sum, det_fin_three]
  simp [fromBlocks_mulVec, e, -Sum.elim_zero_single]; ring

def Dual (u : ι → n → k) : Prop := ∀ a b, a ≠ b → ∃ α, α ⬝ᵥ u a = 1 ∧ α ⬝ᵥ u b = 0

theorem Dual.of {u : ι → n → k} (h : ∀ a b, a ≠ b → ∃ α α', (α ⬝ᵥ u a) * (α' ⬝ᵥ u b) - (α' ⬝ᵥ u a) * (α ⬝ᵥ u b) ≠ 0) : Dual u := fun a b ne => by
  obtain ⟨α, α', e⟩ := h a b ne
  refine ⟨((α ⬝ᵥ u a) * (α' ⬝ᵥ u b) - (α' ⬝ᵥ u a) * (α ⬝ᵥ u b))⁻¹ • ((α' ⬝ᵥ u b) • α - (α ⬝ᵥ u b) • α'), ?_, ?_⟩ <;>
    simp only [smul_dotProduct, sub_dotProduct, smul_eq_mul]
  · linear_combination inv_mul_cancel₀ e
  · ring

theorem lp_dot (u : n → k) (l : Bool) : IsPolynomialOnLines fun A : Bool → n → k => A l ⬝ᵥ u :=
  .sum _ fun j => ((IsPolynomialOnLines.apply j).comp (LinearMap.proj l : (Bool → n → k) →ₗ[k] _)).mul (.const _)

theorem Dual.ev {u : ι → n → k} (h : Dual u) : ∀ᶠ A : Bool → n → k in zariskiGeneralPointFilter k _, ∀ a b, a ≠ b →
    (A true ⬝ᵥ u a) * (A false ⬝ᵥ u b) - (A false ⬝ᵥ u a) * (A true ⬝ᵥ u b) ≠ 0 := by
  simp only [eventually_all]
  intro a b ne
  obtain ⟨α, p, q⟩ := h a b ne; obtain ⟨α', p', q'⟩ := h b a ne.symm
  exact (((lp_dot _ _).mul (lp_dot _ _)).sub ((lp_dot _ _).mul (lp_dot _ _))).ev (x := fun l => cond l α α') (by simp [*])

def Indep (ζ : Matrix m n k → (ι → k) → k) (t : ι → k) : Prop := ∀ a b, a ≠ b →
  (∃ α α' β β', J ζ (Pi.single a 1) t α β * J ζ (Pi.single b 1) t α' β' ≠ J ζ (Pi.single a 1) t α' β * J ζ (Pi.single b 1) t α β') ∧
  ∃ β β' α α', J ζ (Pi.single a 1) t α β * J ζ (Pi.single b 1) t α' β' ≠ J ζ (Pi.single a 1) t α β' * J ζ (Pi.single b 1) t α' β

theorem Indep.dual (h : Indep ζ 0) {u : ι → n → k} {v : ι → m → k} (e : ∀ a α β, J ζ (Pi.single a 1) 0 α β = -((α ⬝ᵥ u a) * (β ⬝ᵥ v a))) :
    Dual u ∧ Dual v := by
  simp only [Indep, e] at h
  refine ⟨.of fun a b ne => ?_, .of fun a b ne => ?_⟩
  · obtain ⟨α, α', β, β', x⟩ := (h a b ne).1
    exact ⟨α, α', fun z => x (by linear_combination (β ⬝ᵥ v a) * (β' ⬝ᵥ v b) * z)⟩
  · obtain ⟨α, α', β, β', x⟩ := (h a b ne).2
    exact ⟨α, α', fun z => x (by linear_combination (β ⬝ᵥ u a) * (β' ⬝ᵥ u b) * z)⟩

end ArtinSoluble.L.Purity₂.GluingLines
