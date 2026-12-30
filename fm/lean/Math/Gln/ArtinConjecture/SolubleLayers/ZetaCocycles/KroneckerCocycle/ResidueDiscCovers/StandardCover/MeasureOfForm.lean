import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.TensorProducts
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.MultilinearMeasure
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
noncomputable section
open Matrix NumberField Filter Topology Function
namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
open C.Rec (Disc M Emb Pole)
open scoped C.Rec.Symb
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {n J : Type} [Fintype n] [Fintype J]
  {S : Set (n → Af k)} {Λ : ((n → Af k) → M p (Fin (dim k n))) →ₗ[ℂ_[p]] ℂ_[p]}

theorem exists_restrict {α β : Type} {N : α ⊕ β → Type} [∀ j, AddCommMonoid (N j)] [∀ j, Module ℂ_[p] (N j)] [∀ j, TopologicalSpace (N j)]
    (E : ContinuousMultilinearMap ℂ_[p] (fun a : n × (α ⊕ β) => N a.2) ℂ_[p]) (V : ∀ a : n × (α ⊕ β), N a.2) :
    ∃ Θ : ContinuousMultilinearMap ℂ_[p] (fun a : n × α => N (.inl a.2)) ℂ_[p], ∀ (x : ∀ a : n × α, N (.inl a.2)) (y : ∀ a : n × (α ⊕ β), N a.2),
      (∀ i u, y (i, .inl u) = x (i, u)) → (∀ i j, y (i, .inr j) = V (i, .inr j)) → Θ x = E y := by
  let g (x : ∀ a : n × α, N (.inl a.2)) (a : n × (α ⊕ β)) : N a.2 := Sum.rec (fun u => x (a.1, u)) (fun j => V (a.1, .inr j)) a.2
  have := Classical.decEq (n × (α ⊕ β))
  have up [DecidableEq (n × α)] x a y : g (update x a y) = update (g x) (a.1, .inl a.2) y :=
    eq_update_iff.2 ⟨update_self a y x, by rintro ⟨i, u | j⟩ h; exacts [update_of_ne (a := (i, u)) (by rintro rfl; exact h rfl) y x, rfl]⟩
  exact ⟨⟨⟨fun x => E (g x), by simp [up], by simp [up]⟩, E.cont.comp (continuous_pi (by rintro ⟨i, u | j⟩; exacts [continuous_apply (i, u), continuous_const]))⟩,
    fun x y a b => (congrArg E (funext (by rintro ⟨i, u | j⟩; exacts [a i u, b i j]))).symm⟩

theorem etale_cont (Q P) (x : n → Af k) {m} (h : m ≠ 0) (e) : Continuous (etale ι Q P x m e) :=
  ((isSchwartz_schwartz _ _ h).2.2.const.comp ι).continuous.mul
    (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun s _ => ((Ad.continuous_padicEmb ι s).comp (continuous_apply i)).pow _)

theorem etale_congr {Q P P' : Set (Pl k)} (h : P \ Q = P' \ Q) : etale (n := n) ι Q P = etale ι Q P' := by unfold etale; rw [h]

theorem form_congr (h : IsForm S Λ) {f g} (e : S.EqOn f g) : Λ f = Λ g := by
  simpa [sub_eq_zero] using h.bound (f - g) ((continuousOn_const (c := 0)).congr fun y hy => sub_eq_zero.2 (e hy)) 0 le_rfl fun y hy => by simp [e hy]

variable (Λ) in
def form₂ : ((n → Af k) → ℂ_[p]) →ₗ[ℂ_[p]] M p (Fin (dim k n)) →ₗ[ℂ_[p]] ℂ_[p] :=
  .compr₂ (.mk₂ ℂ_[p] (fun f α y => f y • α) (fun _ _ _ => funext fun _ => add_smul _ _ _) (fun _ _ _ => funext fun _ => mul_smul _ _ _)
    (fun _ _ _ => funext fun _ => smul_add _ _ _) fun _ _ _ => funext fun _ => smul_comm _ _ _) Λ

theorem form_le (h : IsForm S Λ) {f} (c : Continuous f) {r : ℝ} (r0 : 0 ≤ r) (b : ∀ y ∈ S, ‖f y‖ ≤ r) (α) : ‖form₂ Λ f α‖ ≤ r * ‖α‖ :=
  h.bound (f · • α) (c.smul continuous_const).continuousOn _ (by positivity) fun y hy => by grw [norm_smul, b y hy]

theorem form_clm (h : IsForm S Λ) {f : (n → Af k) → ℂ_[p]} (c : Continuous f) : ∃ L : M p (Fin (dim k n)) →L[ℂ_[p]] ℂ_[p], ∀ α, L α = Λ fun y => f y • α :=
  (h.compact.exists_bound_of_continuousOn c.continuousOn).elim fun r b =>
    ⟨(form₂ Λ f).mkContinuous _ (form_le h c (abs_nonneg r) fun y hy => (b y hy).trans (le_abs_self r)), fun _ => rfl⟩

theorem Leg.exists_dirac {X : CMTypeData k p} (l : Leg k X.ι) {α : M p (Fin l.d)} (h : ∀ b, α b ∈ Witt p) : ∃ μ, l.IsMeas μ ∧ μ (l.ball 0 1) = α :=
  ⟨(LinearMap.proj 0 : (l.K → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]).smulRight α, ⟨fun g _ _ r b => (norm_smul (g 0) α).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) (C.Rec.Symb.norm_le.2 fun b => (l.unr.2.2.ge (h b)).2)).trans (b 0)),
    fun g _ _ w b => mul_mem (w 0) (h b)⟩, by simp [Fld.ball]⟩

open Classical in
theorem exists_dist (X : CMTypeData k p) {l : J → Leg k X.ι} (h : Lists (fun j => (l j).toFld) X.conn) (ε : Fin (dim k n) ≃ Σ a : n × J, Fin (l a.2).d)
    (hS : S ⊆ zeroAt X.conn) (hΛ : IsForm S Λ) {w} (hw : w ∈ X.mult) (μ : ∀ a : n × J, ((l a.2).K → ℂ_[p]) →ₗ[ℂ_[p]] M p (Fin (l a.2).d))
    (hμ : ∀ a, (l a.2).IsMeas (μ a)) : ∃ ν : AdelicDistribution k p n, IsDist ν ∧ ∀ x m e, m ≠ 0 → ν (X.test x m e) = Λ fun y => etale X.ι X.conn {w} x m e y •
      tens ε fun a => μ a (if (l a.2).w ∈ X.mixed then (l a.2).ball 0 1 else (l a.2).test (x a.1) m (e a.1)) := by
  refine exists_measure X h hw ⟨⟨fun f => (form₂ Λ f).compMultilinearMap ((tens ε).1.compLinearMap μ), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
    (fun f g c cg r s b bg => ?_) fun f g c cg b bg => hΛ.witt (f · • tens ε fun a => μ a (g a)) (c.smul continuous_const).continuousOn
      fun y _ _ => mul_mem (b y) (prod_mem fun a _ => (hμ a).witt _ (cg a).1 (cg a).2 (bg a) _)
  have r0 := (norm_nonneg _).trans (b 0 fun _ _ _ => rfl)
  exact (form_le hΛ c r0 (fun y hy => b y (hS hy)) _).trans (mul_le_mul_of_nonneg_left ((norm_tens ε fun a => μ a (g a)).trans
    (Finset.prod_le_prod₀ (by simp) fun a _ => (hμ a).bound _ (cg a).1 (cg a).2 _ (bg a))) r0)

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
