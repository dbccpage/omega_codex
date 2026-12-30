import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.LocalCohomology.FoxCalculus
noncomputable section
namespace ArtinSoluble.FoxCalculus₃
open Filter Topology Matrix
variable {p n : ℕ} {G C R : Type} [Group G] [TopologicalSpace G] [NormedField C] [NormedCommRing R] {ψ c : G → R}

variable (p ψ) in
structure IsChar : Prop where
  mul : ∀ a b, ψ (a * b) = ψ a * ψ b
  cont : Continuous ψ
  lim : ∀ g, Tendsto (fun k => ψ (g ^ p ^ k)) atTop (𝓝 1)

variable (ψ c) in
def IsCharCocycle : Prop := Continuous c ∧ ∀ a b, c (a * b) = c a + ψ a * c b

theorem IsChar.cob (h : IsChar p ψ) : IsCharCocycle ψ (ψ · - 1) := ⟨h.cont.sub continuous_const, fun a b => by simp only [h.mul]; ring⟩

variable [hp : Fact p.Prime] [CompactSpace G] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [NormedAlgebra C R] [FiniteDimensional C R]
  {ε α β x e k : G → C}

theorem IsChar.rep (h : IsChar p ψ) : IsRep p fun g => LinearMap.mulLeft C (ψ g) :=
  ⟨by simp [h.mul], h.cont.snd'.mul continuous_fst, fun g v => by simpa using (h.lim g).mul_const v⟩

variable (p α β x) in
structure IsCorner : Prop where
  sub : IsChar p α
  quot : IsChar p β
  cont : Continuous x
  mul : ∀ a b, x (a * b) = α a * x b + x a * β b

def ext₂ (α β x : G → C) (g : G) : C × C →ₗ[C] C × C := .prod (α g • .fst C C C + x g • .snd C C C) (β g • .snd C C C)
theorem ext₂_apply (g v) : ext₂ α β x g v = (α g * v.1 + x g * v.2, β g * v.2) := rfl

variable (p C) in
theorem tendsto_p : Tendsto (fun k => ((p ^ k : ℕ) : C)) atTop (𝓝 0) := fun _ h =>
  (eventually_small p C h _).mono fun _ h => by simpa using h 1 le_rfl

theorem IsCorner.rep (h : IsCorner p α β x) : IsRep p (ext₂ α β x) := by
  have ⟨⟨ma, _, la⟩, ⟨mb, _, lb⟩, _, mx⟩ := h
  refine ⟨fun a b v => by simp only [ext₂_apply, ma, mb, mx]; congr 1 <;> ring, by simp only [ext₂_apply]; fun_prop, fun g v => ?_⟩
  suffices l : Tendsto (fun k => x (g ^ p ^ k)) atTop (𝓝 0) by
    simpa [ext₂_apply] using (((la g).mul_const v.1).add (l.mul_const v.2)).prodMk_nhds ((lb g).mul_const v.2)
  have a1 : α 1 = 1 := by simpa using la 1
  by_cases e : β g = α g
  · have (m : ℕ) : x (g ^ m) = m * α (g ^ m) * (α g⁻¹ * x g) := by
      induction m with
      | zero => simpa [a1, show β 1 = 1 by simpa using lb 1] using mx 1 1
      | succ m ih =>
        have := ma g g⁻¹; rw [mul_inv_cancel, a1] at this
        rw [pow_succ, mx, ma, ih, e]; push_cast; linear_combination α (g ^ m) * x g * this
    simpa [this] using ((tendsto_p p C).mul (la g)).mul_const (α g⁻¹ * x g)
  · have (m : ℕ) : x (g ^ m) = (β (g ^ m) - α (g ^ m)) * x g / (β g - α g) := eq_div_of_mul_eq (sub_ne_zero.2 e) (by
      linear_combination mx g (g ^ m) - mx (g ^ m) g + congrArg x (pow_mul_comm' g m))
    simpa [this] using (((lb g).sub (la g)).mul_const (x g)).div_const (β g - α g)

theorem IsCorner.int (h : IsCorner p α β x) (μ : Meas p C G) (v) : μ.int (ext₂ α β x · v) = (μ.int α * v.1 + μ.int x * v.2, μ.int β * v.2) := by
  have c : Continuous (ext₂ α β x · v) := h.rep.cont.comp (.prodMk_right v)
  rw [← μ.mul_const h.sub.cont, ← μ.mul_const h.cont, ← μ.mul_const h.quot.cont, ← μ.add (h.sub.cont.mul_const _) (h.cont.mul_const _)]
  exact Prod.ext (μ.map c (.fst C C C)).symm (μ.map c (.snd C C C)).symm

namespace Pres
variable (D : Pres p n ε)

def rel (ψ : G → R) (i : Fin (n + 2)) : R := (D.r i).int ψ
def foxDerivative₃ (ψ : G → R) (g : G) (i : Fin (n + 2)) : R := (D.u g i).int ψ

theorem fox_dotProduct_of_cocycle (h : IsChar p ψ) (z : IsCharCocycle ψ c) : D.rel ψ ⬝ᵥ c ∘ D.x = 0 ∧ ∀ g, D.foxDerivative₃ ψ g ⬝ᵥ c ∘ D.x = c g := by
  have := (D.spec h.rep).1 c z; simp only [LinearMap.mulLeft_apply, Meas.mul_const _ h.cont] at this; exact this

theorem cocycle_foxDerivative_dotProduct (h : IsChar p ψ) {y} (z : D.rel ψ ⬝ᵥ y = 0) : IsCharCocycle ψ (D.foxDerivative₃ ψ · ⬝ᵥ y) ∧ ∀ i, D.foxDerivative₃ ψ (D.x i) ⬝ᵥ y = y i := by
  obtain ⟨c, k, e⟩ := (D.spec h.rep).2.1 y (by simp only [LinearMap.mulLeft_apply, Meas.mul_const _ h.cont]; exact z)
  obtain rfl : c ∘ D.x = y := funext e
  simp only [(D.fox_dotProduct_of_cocycle h k).2]; exact ⟨k, e⟩

theorem rel_eq_zero (h : IsChar p α) : D.rel α = 0 ↔ α = ε := by
  have := (D.spec h.rep).2.2; simp only [LinearMap.mulLeft_apply, Meas.mul_const _ h.cont] at this
  exact dotProduct_eq_zero_iff.symm.trans (this.trans ⟨fun h => funext fun g => by simpa using h g 1, fun h _ _ => h ▸ rfl⟩)

theorem sum_int (h : IsCorner p α β x) (y : _ → C × C) :
    ∑ i, (D.r i).int (ext₂ α β x · (y i)) = (D.rel α ⬝ᵥ Prod.fst ∘ y + D.rel x ⬝ᵥ Prod.snd ∘ y, D.rel β ⬝ᵥ Prod.snd ∘ y) := by
  simp only [h.int, ← prod_mk_sum, Finset.sum_add_distrib]; rfl

theorem of_lifts (h : IsCorner p α β x) (z : IsCharCocycle β k) (c : Continuous e) (m : ∀ a b, e (a * b) = e a + (α a * e b + x a * k b)) :
    D.rel α ⬝ᵥ e ∘ D.x + D.rel x ⬝ᵥ k ∘ D.x = 0 :=
  congrArg Prod.fst ((D.sum_int h _).symm.trans ((D.spec h.rep).1 (fun g => (e g, k g)) ⟨c.prodMk z.1, fun a b => Prod.ext (m a b) (z.2 a b)⟩).1)

theorem exists_lifts (h : IsCorner p α β x) (z : IsCharCocycle β k) (o : D.rel x ⬝ᵥ k ∘ D.x = 0) :
    ∃ e : G → C, Continuous e ∧ ∀ a b, e (a * b) = e a + (α a * e b + x a * k b) := by
  obtain ⟨f, c, e⟩ := (D.spec h.rep).2.1 (fun i => (0, k (D.x i))) ((D.sum_int h _).trans
    (Prod.ext (by simpa [Function.comp_def] using o) (D.fox_dotProduct_of_cocycle h.quot z).1))
  obtain rfl : (fun g => (f g).2) = k := funext fun g => by
    rw [← (D.fox_dotProduct_of_cocycle h.quot z).2, ← (D.fox_dotProduct_of_cocycle h.quot ⟨c.1.snd, fun a b => congrArg Prod.snd (c.2 a b)⟩).2]; simp only [Function.comp_def, e]
  exact ⟨_, c.1.fst, fun a b => congrArg Prod.fst (c.2 a b)⟩

theorem nondeg (h : IsCorner p ε ε x) {i} (ne : ε (D.x i) ≠ 1) (z : ∀ j, D.rel x (i.succAbove j) = 0) (g) : x g = 0 := by
  have r0 := (D.rel_eq_zero h.sub).2 rfl
  have : D.rel x = 0 := funext ((Fin.forall_iff_succAbove i).2 ⟨by
    simpa [r0, dotProduct, Fin.sum_univ_succAbove _ i, z, sub_eq_zero, ne] using D.of_lifts h h.sub.cob h.cont fun a b => by rw [h.mul]; ring, z⟩)
  simpa [ext₂_apply] using (D.spec h.rep).2.2.1 (fun y => by simp [D.sum_int h, r0, this]) g (0, 1)

end ArtinSoluble.FoxCalculus₃.Pres
