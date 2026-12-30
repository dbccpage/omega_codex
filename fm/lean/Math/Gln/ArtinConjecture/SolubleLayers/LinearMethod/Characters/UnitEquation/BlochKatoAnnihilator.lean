import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Local
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
noncomputable section
namespace ArtinSoluble.C.Mix.UnitEquationBranches
open Matrix
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {A R S I G σ ι : Type} [CommRing A] [CommRing R] [Algebra A R] [Field S] [Fintype σ] [DecidableEq σ]
  [Fintype ι] [DecidableEq ι] {F : Families A R I Unit}

theorem dagger_kills {e : G → I} {d : (Option (σ ⊕ ι) → G) → R} (hd : Gal.IsDet F e d) (f : R →+* S) {χ h c} (dag : Gal.IsDagger χ (f ∘ d) h c)
    (dual : ∀ i : Option σ, ∃ l, ∀ j, Gal.val l (Option.elim' (χ - 1) h j) = (1 : Matrix _ _ S) i j) (i j) : Gal.val (c i) (h j) = 0 := by
  choose l hl using dual
  obtain ⟨n, _, _, D, u, -, hd⟩ := hd
  obtain ⟨φ, hφ, -⟩ := Gal.exists_multilinear (f ∘ d)
  let ix : Option (σ ⊕ ι) ≃ ι ⊕ Option σ := ⟨Option.elim' (.inr none) (Sum.elim (.inr ∘ some) .inl), Sum.elim (some ∘ .inr) (Option.map .inl),
    by rintro (_ | _ | _) <;> rfl, by rintro (_ | _ | _) <;> rfl⟩
  let y := Finsupp.linearCombination S fun g j => Option.elim' (χ - 1) h j g
  have hy : ∀ l j, y l j = Gal.val l (Option.elim' (χ - 1) h j) := fun l j => Finsupp.apply_linearCombination S (LinearMap.proj (φ := fun _ => S) j) _ l
  have key : (φ.domDomCongr ix).currySum c = (detRowAlternating (R := S)).toMultilinearMap.compLinearMap fun _ => y :=
    Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne) fun g => .trans (by
      rw [hφ]; exact congrArg φ (funext (by rintro (_ | _ | _) <;> rfl))) ((dag.2 g).trans (congrArg det (by ext; simp [y])))
  have key : φ (Sum.elim c (Function.update l (some j) (c i)) ∘ ix) = det (updateRow 1 (some j) (y (c i))) :=
    (DFunLike.congr_fun key (Function.update l (some j) (c i))).trans (congrArg det (by
      ext a b; by_cases q : a = some j <;> simp [q, hy, hl]))
  rw [← cramer_transpose_apply, transpose_one, cramer_one, Module.End.one_apply, hy, ← hφ,
    Gal.app_det (D := D.map f) (fun g k => f (u (e g) () k)) fun g => by
      rw [Function.comp_apply, hd, f.map_det]; congr 1; ext (_ | _) _ <;> rfl] at key
  exact key.symm.trans (det_zero_of_row_eq (i := .inr (some (.inl j))) (j := .inr (some (.inr i))) (by simp) 
    (congrArg (Finsupp.linearCombination S fun g k => f (u (e g) () k)) (show Function.update l (some j) (c i) (some j) = c i by simp)))

theorem exists_dual {k : Type} [Field k] (f : k →+* S) {x : σ → G → k} (h : LinearIndependent k x) {w : σ → S} (w0 : ∀ i, w i ≠ 0) (i : σ) :
    ∃ l, ∀ j, Gal.val l (fun g => f (x j g) / w j) = (1 : Matrix _ _ S) i j := by
  obtain ⟨l, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((span_flip_eq_top_iff_linearIndependent.2 h).ge (Submodule.mem_top (x := Pi.single i 1)))
  refine ⟨∑ g ∈ l.support, .single g (w i * f (l g)), fun j => .trans ?_ ((congrArg (fun v => w i / w j * f (v j)) e).trans ?_)⟩
  · simp only [Gal.val, map_sum, Finsupp.sum, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [Finsupp.linearCombination_single]; simp [flip]; ring
  · obtain rfl | n := eq_or_ne i j <;> simp [*]

theorem kills (hp : p ≠ 2) {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) {μ} (hμ : P.IsChar H μ) (nb : ¬ P.HasBePeriod H (P.ofChar μ))
    {s : σ → Γ p} (inj : ∀ i j, (s i)⁻¹ * s j ∈ H → i = j) {Φ : Set (Γ p)} (cov : ∀ t ∈ Φ, ∃ j, t⁻¹ * s j ∈ H) {z} {x : σ → _} {Ω : σ → _}
    (ex : ∀ i, IsExpAt z H μ (s i) (x i) (Ω i)) {e : H → I} {d : (Option (σ ⊕ ι) → H) → R} (hd : Gal.IsDet F e d) (f : R →+* 𝕌 p) {c}
    (dag : Gal.IsDagger (fun g : H => emb (μ g).1) (f ∘ d) (fun i g => emb (x i g) / algebraMap ℂ_[p] _ (Ω i)) c) (i) {y}
    (hy : y ∈ Submodule.span (Qp p) {h | ∃ z Ω, ∃ t ∈ Φ, IsExpAt z H μ t h Ω}) : Gal.val (c i) (fun g => emb (y g)) = 0 := by
  have sc : ∀ (r : 𝕌 p) (a b : H → 𝕌 p), Gal.val (c i) a = 0 → (∀ g, b g = r * a g) → Gal.val (c i) b = 0 := fun r a b h k => by
    rw [← mul_zero r, ← h]; simp only [Gal.val_eq, k, Finset.mul_sum, mul_left_comm]
  obtain ⟨N, hN⟩ : ∃ N : Submodule (Qp p) (Γ p → Qp p), ∀ {y}, y ∈ N ↔ Gal.val (c i) (fun g => emb (y g)) = 0 :=
    ⟨{ carrier := {y | Gal.val (c i) (fun g => emb (y g)) = 0}
       zero_mem' := by simp [Gal.val_eq]
       add_mem' := by simp +contextual [Gal.val_eq, mul_add, Finset.sum_add_distrib]
       smul_mem' := fun r y h => sc (emb r) _ _ h fun g => emb.map_mul _ _ }, .rfl⟩
  refine hN.1 (Submodule.span_le.2 ?_ hy)
  rintro h ⟨_, _, t, m, k⟩
  obtain ⟨_, k⟩ := Loc.exp_indep z k
  obtain ⟨j, hj⟩ := cov t m
  obtain ⟨a, -, -, u, b⟩ := ((ex j).iff z hp o hμ).1 (mul_inv_cancel_left t (s j) ▸ k.mul z hp o hμ hj)
  refine (N.smul_mem_iff (μ (t⁻¹ * s j)).ne_zero).1 ((N.sub_mem_iff_left (N.smul_mem a (x := x j) (hN.2 ?_))).1
    (hN.2 (sc (emb u) _ _ (dag.1 i) fun g => by rw [b g g.2, Loc.ofChar_eq]; simp; ring)))
  have Ω0 : ∀ j, algebraMap ℂ_[p] (𝕌 p) (Ω j) ≠ 0 := fun j => by obtain ⟨_, _, _, _, -, -, -, -, n, -⟩ := ex j; simpa
  have ind : LinearIndependent (Qp p) (Option.elim' (fun g : H => (μ g).1 - 1) fun j g => x j g) := Fintype.linearIndependent_iff.2 fun a h => by
    have h : ∀ g ∈ H, a none * ((μ g).1 - 1) + ∑ j, a (some j) * x j g = 0 := fun g m => by simpa using congrFun h ⟨g, m⟩
    have a0 : ∀ j, a (some j) = 0 := congrFun (exp_independent z hp o hμ inj (fun e => nb e.1) ex (a := fun j => a (some j))
      ⟨-a none, fun g m => by simp [Loc.ofChar_eq]; linear_combination h g m⟩)
    refine Option.forall.2 ⟨by_contra fun n => ?_, a0⟩
    obtain ⟨k, _, _, _, k0, w, -⟩ := ex j
    rw [P.wt_of_finOrder o fun g m => by rw [show μ g = 1 by simpa [a0, n, sub_eq_zero] using h g m]; exact .one] at w
    exact k0.ne (by exact_mod_cast w)
  refine sc _ _ _ (dagger_kills hd f dag (fun a => (exists_dual emb ind (w := Option.elim' 1 fun j => algebraMap ℂ_[p] _ (Ω j))
    (Option.forall.2 ⟨one_ne_zero, Ω0⟩) a).imp fun l h b => ?_) i j) fun g => (mul_div_cancel₀ _ (Ω0 j)).symm
  rw [← h]; congr 1; ext g; cases b <;> simp

end ArtinSoluble.C.Mix.UnitEquationBranches
