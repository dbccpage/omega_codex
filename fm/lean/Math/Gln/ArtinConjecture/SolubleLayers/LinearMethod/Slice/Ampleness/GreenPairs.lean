import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Ampleness.GreenMatrices
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.ArcPolynomials
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.Ampleness
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceAmpleness
open Matrix MatRep Function
open G (Distinct New Spec SkewPair rk)
open G.Base (InducedSubgroupH bdd_union bdd_range conj_mem_of_mem)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X} {κ O O' ι σ : Type} [Field κ] [Infinite κ] [CharP κ p]
  [CommRing O] [CommRing O'] {v : Marked p} {w : ι → Marked p} {z : σ → Marked p} {c : ι → ι} {b : Bool} {F T : Set (Place p)}
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {P : AnticyclotomicAxisPoint M κ}
  {W : Bool → Type} [∀ b, Fintype (W b)] [∀ b, DecidableEq (W b)]
open Charts
open G (diff)

def slopeData (a : Finset (ι ⊕ σ ⊕ σ) → O) (s : σ → O) (J : Finset ι) : O := G.ev (fun J' => a (J.disjSum J')) (Sum.elim s (-s))

namespace AnticyclotomicAxisPoint
variable (C : ∀ b, P.Green b) {w : ∀ b, W b → Marked p} {c : ∀ b, W b → W b}

theorem two_ne (_ : AnticyclotomicAxisPoint M κ) : (2 : κ) ≠ 0 := Ring.two_ne_zero ((ringChar.eq _ p).trans_ne D.p_ne_two)

def Dominant (w : ∀ b, W b → Marked p) (c : ∀ b, W b → W b) (z : σ → Marked p) : Prop := ∀ g : MvPolynomial (Σ b, Bool × Finset (W b)) ℤ,
  (∀ s, letI N b e := slopeData (pminor ((C b).pair (Sum.elim (w b) (pairs D z)) e)) s
    (∀ b e, N b e ∅ ≠ 0) → g.aeval (fun x => N x.1 x.2.1 x.2.2 / N x.1 x.2.1 ∅) = 0) →
  ∀ H : ∀ b, G.Pair (W b) κ, (∀ b, SkewPair (c b) (rk D.toR D.K) (H b)) → g.aeval (fun x => pminor (H x.1 x.2.1) x.2.2) = 0

variable (n : ∀ b, Norm D (w b) (c b)) (t : ∀ b i, P.PassesThroughLine₂ b (w b i))
include n t

theorem tangent_mem (x : ∀ b, Bool → W b → κ) (hx : ∀ b, ∃ u, x b false - x b true = diff ((C b).pair (w b)) *ᵥ u) (j) :
    (fun i => x i.1 i.2.1 (c _ i.2.2)) ∈ values (fun i : Σ b, Bool × W b => (C i.1).k i.2.1 (w _ i.2.2)) j := by
  have one (b : Bool) : (fun i : Bool × W b => x b i.1 (c b i.2)) ∈
      (values (fun i : Σ b, Bool × W b => (C i.1).k i.2.1 (w _ i.2.2)) j).map (LinearMap.funLeft κ κ (Sigma.mk b)) := by
    rw [values, Submodule.map_span, ← Set.range_comp]
    refine mem_values (fun i : Bool × W b => (C b).mem (t b) i.1 i.2) (fun a ha => ?_) j
    obtain ⟨u, hu⟩ := hx b
    have hs (i : W b) : a (true, i) = -a (false, i) := by
      simpa [Fintype.sum_prod_type, (C b).sz_k (t b) (n b).distinct, eq_neg_iff_add_eq_zero] using ((t b i).cobd ha).1
    have hf (v : W b) : ∑ i, a (false, i) * diff ((C b).pair (w b)) (c b i) v = 0 := by
      obtain ⟨v, rfl⟩ := (n b).invol.surjective v
      have := ((t b v).cobd ha).2
      simp only [diff, Matrix.sub_apply, (C b).skew (n b) (t b) _ _ _]
      simp [Fintype.sum_prod_type, hs] at this
      simp [mul_add, Finset.sum_add_distrib, Green.pair]
      linear_combination -this
    trans ∑ i, a (false, i) * (x b false - x b true) (c b i)
    · simp [Fintype.sum_prod_type, hs, mul_sub]; ring
    simp only [hu, mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hf, zero_mul, Finset.sum_const_zero]
  choose y hy e using one
  have hσ (b : Bool) := mul_mem_values (P := P) (b := Sigma.fst)
    (fun i : Σ b, Bool × W b => cocycles_mono (Set.subset_univ _) ((C i.1).mem (t i.1) i.2.1 i.2.2)) D.σK (hy b)
  rw [← Submodule.smul_mem_iff _ P.two_ne]
  convert add_mem (add_mem (hy false) (hσ false)) (sub_mem (hy true) (hσ true)) using 1
  ext ⟨b, i⟩
  have : y b ⟨b, i⟩ = _ := congrFun (e b) i
  cases b <;> simp [this, two_mul]

variable (hF : G.Bdd F) (mem : ∀ b i, (w b i).w ∈ F)
include hF mem

theorem dominant_of_rank (hr : ∀ b, rk D.toR D.K ≤ (diff ((C b).pair (w b))).rank) :
    ∃ (m : ℕ) (z : Fin m → Marked p), P.Tests F z ∧ Dominant C w c z := by
  let I := Σ b, Bool × W b
  let k (i : I) := (C i.1).k i.2.1 (w _ i.2.2)
  have hk (i : I) : k i ∈ P.CocyclesRamifiedAtLines (fun i : I => w _ i.2.2) i.1 :=
    cocycles_mono (fun _ => Or.imp_right fun h => Set.mem_iUnion.2 ⟨i, h⟩) ((C i.1).k_mem _ (t _ i.2.2))
  let β : (I → κ) →ₗ[κ] (I → κ) →ₗ[κ] ∀ b, Bool → W b → W b → κ :=
    .mk₂ κ (fun x y b e i j => x ⟨b, e, c b i⟩ * y ⟨b, e, j⟩ - y ⟨b, e, c b i⟩ * x ⟨b, e, j⟩)
      (by intros; ext; simp; ring) (by intros; ext; simp; ring) (by intros; ext; simp; ring) (by intros; ext; simp; ring)
  obtain ⟨m, γ, hγ⟩ := G.Base.exists_finite_span (κ := κ) fun γ => β (fun i => P.f₁ γ (k i)) fun i => P.f₂ γ (k i)
  obtain ⟨z, hz, ez⟩ := P.exists_markedPrimes_eval_eq γ (Bundle.level P.level fun i : I => w _ i.2.2).1 hF
  have sk (b : Bool) := (C b).skewPair ((n b).sum hz.norm fun a v ⟨i, e⟩ => hz.new' a v (e ▸ mem b i)) (Sum.rec (t b) (hz.thr b))
  refine ⟨m, z, hz, fun g hg H hH => ?_⟩
  have := G.dominant P.two_ne hz.norm.invol (fun b => (n b).invol) sk hr (fun x y h => ?_)
    (MvPolynomial.aeval (fun x : Σ b, Bool × Finset (W b) => pminor (.of fun i j => .X ⟨x.1, x.2.1, i, j⟩) x.2.2) g) (fun s hs hu => ?_) H hH
  · simp only [G.Base.map_aeval', G.Base.map_pminor'] at this
    simp only [Matrix.map, of_apply, MvPolynomial.eval_X] at this; exact this
  · obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun κ).1 <| bilinear_mem hk β _ hγ
      (tangent_mem C n t x fun b => let ⟨u, _, e⟩ := h b; ⟨u, e.1⟩) (tangent_mem C n t y fun b => let ⟨_, u, e⟩ := h b; ⟨u, e.2⟩)
    refine ⟨Sum.elim s (-s), by simp, fun b e => ?_⟩
    have row := fun i (a : Fin m ⊕ Fin m) => (sk b).skew e (.inr a.swap) (.inl (c b i))
    simp only [Sum.map_inl, Sum.map_inr, (n b).invol _, Sum.swap_swap] at row
    ext i j
    replace hs := congrArg (· b e i j) hs
    simp only [β, Finset.sum_apply, Pi.smul_apply, LinearMap.mk₂_apply, (n b).invol i, smul_eq_mul, ← (ez _ (hk _)).1, ← (ez _ (hk _)).2] at hs
    rw [G.wedge, of_apply, ← hs, mul_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_diagonal, toBlocks₁₂, toBlocks₂₁, of_apply, row]
    simp [Green.pair, k]; ring
  obtain ⟨s, rfl⟩ : ∃ s' : Fin m → κ, s = Sum.elim s' (-s') := ⟨s ∘ .inl, by ext (i | i); exacts [rfl, hs (.inl i)]⟩
  have e1 {b} (a : Finset (W b ⊕ _) → κ) (J) : slopeData a s J = _ := (congrFun (SliceInductiveStep.shift_inl a _) J).symm
  have e0 {b} (a : Finset (W b ⊕ _) → κ) : slopeData a s ∅ = G.ev a (Sum.elim 0 (Sum.elim s (-s))) := by simp [e1, G.part, G.shift, G.ev]
  rw [G.Base.map_aeval', ← hg s (by simpa only [e0] using hu)]
  refine congrArg (MvPolynomial.aeval · g) (funext fun x => ?_)
  beta_reduce
  rw [G.Base.map_pminor', e0, e1, ← inv_mul_eq_div, ← Ring.inverse_eq_inv, G.part, ← G.slope, G.slope_pminor (hu _ _).isUnit]
  simp only [Matrix.map, of_apply, MvPolynomial.eval_X]
  symm; exact (congrFun (G.part_pminor_eq_pminor_submatrix (Sum.inl_injective (α := W x.1) (β := Fin m ⊕ Fin m)) _) x.2.2).trans rfl

theorem exists_dominant : ∃ (m : ℕ) (z : Fin m → Marked p), P.Tests F z ∧ Dominant C w c z := by
  classical
  obtain ⟨σ, _, u, hu, det⟩ := P.exists_detect hF
  have n' (b : Bool) := (n b).sum hu.norm fun a v ⟨i, e⟩ => hu.new' a v (e ▸ mem b i)
  have t' (b : Bool) : ∀ i, P.PassesThroughLine₂ b (Sum.elim (w b) (pairs D u) i) := Sum.rec (t b) (hu.thr b)
  obtain ⟨m, z, hz, dom⟩ := dominant_of_rank C n' t' (bdd_union hF (bdd_range fun a => (pairs D u a).w))
    (fun b => Sum.rec (fun i => .inl (mem b i)) fun a => .inr ⟨a, rfl⟩)
    fun b => ((C b).rank_eq (n' b) (t' b) fun k hk e => det b k hk fun s => e (.inr (.inl s))).ge
  refine ⟨m, z, ⟨hz.test, fun s v h => hz.new s v (.inl h), hz.inj⟩, fun g hg H hH => ?_⟩
  choose A hA eA using fun b => G.Sk.exists_extension (n' b).invol Sum.inl_injective (fun _ => rfl) (hH b)
  have key (b e : Bool) (s) (J : Finset (W b)) : slopeData (pminor ((C b).pair (Sum.elim (Sum.elim (w b) (pairs D u)) (pairs D z)) e)) s (J.image .inl) =
      slopeData (pminor ((C b).pair (Sum.elim (w b) (pairs D z)) e)) s J := by
    refine congrArg (G.ev · _) (funext fun J' => ?_)
    refine (congrArg _ ?_).trans ((congrFun (G.part_pminor_eq_pminor_submatrix (Sum.inl_injective.sumMap injective_id) _) (J.disjSum J')).trans (congrArg (pminor · _) ?_))
    · ext (i | i | i) <;> simp
    · ext (i | i) (j | j) <;> rfl
  refine .trans ?_ (dom (g.rename fun x => ⟨x.1, x.2.1, x.2.2.image .inl⟩) (fun s h => ?_) A hA) <;> rw [MvPolynomial.aeval_rename]
  · refine congrArg (MvPolynomial.aeval · g) (funext fun x => ?_)
    rw [← eA]; exact (congrFun (G.part_pminor_eq_pminor_submatrix Sum.inl_injective _) _).symm
  · have := hg s
    simp only [← key, Finset.image_empty] at this
    exact this h

end AnticyclotomicAxisPoint
end ArtinSoluble.L.SliceTheory.SliceAmpleness
