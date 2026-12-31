import Gln.GaussianModel.Cohomology.Formula.GenericMaps
import Gln.GaussianModel.Cohomology.Rank.Ultraproduct
import Gln.GaussianModel.Cohomology.Field.MatrixLimits
import Mathlib.SetTheory.Cardinal.Free

noncomputable section
namespace GaussianCohomology.Formula
open GaussianFoundations GaussianFoundations.Laurent Filter Topology
open FormsAsCovers.Hall (wild mem_wild)
variable {R N N' B X J I α : Type} [OpField R] [Ring N] [Ring N'] [Ring B]

theorem comp_lift (j : B →+* N) (v : X → B) : j.comp (FreeRing.lift v) = FreeRing.lift (j ∘ v) := by ext; simp

variable (B) in
theorem exists_shapes [Countable B] : ∃ e : ℕ → System B, ∀ t : System B, ∃ n, ∀ (N : Type) [Ring N] (φ : B →+* N), (e n).space φ = t.space φ := by
  have : Nonempty (Σ m n, (Fin m → B) × (Fin m → Fin n → B)) := ⟨0, 0, 0⟩
  obtain ⟨e, s⟩ := exists_surjective_nat (Σ m n, (Fin m → B) × (Fin m → Fin n → B))
  refine ⟨fun n => ⟨(e n).2.2.1, .of (e n).2.2.2⟩, fun t => ?_⟩
  have a := (Fintype.equivFin t.ι).symm
  have b := (Fintype.equivFin t.κ).symm
  refine (s ⟨_, _, t.out ∘ a, fun i k => t.eqs (a i) (b k)⟩).imp fun n h N _ φ => ?_
  ext u; dsimp only; rw [h, System.mem_mk, System.mem_space, (a.injective.surjective_comp_right (γ := N)).exists]
  simp only [b.surjective.forall, ← a.sum_comp]; rfl

variable (J) in
def shape [Countable J] : ℕ → System (FreeRing (J ⊕ ℕ)) := (exists_shapes _).choose

theorem exists_shape [Countable J] [Finite I] {z : J → N} {π : α → N} {A : Set α} (ne : A.Nonempty) {U : I → Submodule N N}
    (h : ∀ i, Definable (words z (π '' A)) (U i)) : ∃ l : ℕ → α, (∀ n, l n ∈ A) ∧ ∀ i, ∃ n, (shape J n).space (FreeRing.lift (Sum.elim z (π ∘ l))) = U i := by
  classical
  have := ne.to_subtype
  obtain ⟨F, h⟩ := (eventually_all.2 fun i => (h i).eventually_words (l := atTop) (Λ' := fun F : Finset A => (π ·.1) '' (F : Set A))
    fun _ ⟨a, m, e⟩ => (eventually_ge_atTop {⟨a, m⟩}).mono fun _ l => ⟨⟨a, m⟩, l (by simp), e⟩).exists
  obtain ⟨l, s⟩ := Set.countable_iff_exists_subset_range.1 F.countable_toSet
  refine ⟨(l ·), fun n => (l n).2, fun i => ?_⟩
  obtain ⟨t, e⟩ := (h i).lift (FreeRing.lift (Sum.elim z fun n => π (l n))) (words_le (fun j => ⟨.of (.inl j), by simp⟩) fun _ ⟨a, m, e⟩ =>
    let ⟨n, q⟩ := s m; ⟨.of (.inr n), by simpa [q] using e⟩)
  exact ((exists_shapes _).choose_spec t).imp fun n h => (h ..).trans e

theorem System.img_le (t : System B) {φ φ' : B →+* N} {e : N} (h : ∀ b, e * φ' b = φ b * e) : img (t.space φ) e ≤ t.space φ' := Formula.img_le.2 fun u m => by
  obtain ⟨v, a, rfl⟩ := (t.mem_space φ).1 m
  have k (b : t.ι → B) : ∑ i, v i * e * φ' (b i) = (∑ i, v i * φ (b i)) * e := by simp [Finset.sum_mul, mul_assoc, h]
  exact (t.mem_space φ').2 ⟨(v · * e), fun _ => by rw [k, a, zero_mul], k _⟩

def mixture (e a b : N) : N := e * a + (1 - e) * b

@[simp] theorem mixture_self (e a : N) : mixture e a a = a := by simp [mixture, sub_mul]

variable [Norm N] [Neumann N] [Norm N'] [Neumann N'] (s t : System (FreeRing X))

def cokernelOnFormula (x f ψ : N) (v : X → N) : ℝ := coker x f ψ (s.space (FreeRing.lift v)) (t.space (FreeRing.lift v))

theorem exists_cokernelFun_eq_dim_sub (x f ψ : B) (v : X → B) : ∃ a b : System B, ∀ {N : Type} [Ring N] [Norm N] [Neumann N] (j : B →+* N),
    cokernelOnFormula s t (j x) (j f) (j ψ) (j ∘ v) = a.dim j - b.dim j :=
  ⟨_, _, fun j => .trans (by simp [cokernelOnFormula, coker, comp_lift])
    (System.relDim_space ((s.map (FreeRing.lift v)).img x) (((s.map (FreeRing.lift v)).img (f * ψ * x)).sup (t.map (FreeRing.lift v))) j)⟩

theorem cokernelFun_map (j : N →+* N') (x f ψ : N) (v : X → N) : cokernelOnFormula s t (j x) (j f) (j ψ) (j ∘ v) = cokernelOnFormula s t x f ψ v := by
  obtain ⟨a, b, h⟩ := exists_cokernelFun_eq_dim_sub s t x f ψ v
  exact (h j).trans ((congrArg₂ _ (a.dim_comp (.id N) j) (b.dim_comp (.id N) j)).trans (h (.id N)).symm)

theorem cokernelFun_smul (s t : System (FreeRing (J ⊕ ℕ))) {x f ψ : R} {z : J → R} {S : Set Site} (o : Lies S (x, f, ψ, z)) {g : Laurent.Sym} (h : ∀ s ∈ S, g s = s)
    (l : ℕ → R) : cokernelOnFormula s t x f ψ (Sum.elim z (g • l)) = cokernelOnFormula s t x f ψ (Sum.elim z l) := by
  have e := o.fixed h
  simp only [Prod.smul_mk, Prod.mk.injEq] at e
  rw [← cokernelFun_map s t (MulSemiringAction.toRingHom _ R g) x f ψ (Sum.elim z l), Sum.comp_elim]
  change _ = cokernelOnFormula s t (g • x) (g • f) (g • ψ) (Sum.elim (g • z) (g • l))
  simp only [e]

theorem tendsto_cokernelOnFormula {U : Ultrafilter I} (π : (I → N) →+* N') (lim : ∀ x, Tendsto (‖x ·‖) U (𝓝 ‖π x‖)) (x f ψ : I → N) (v : X → I → N) :
    Tendsto (fun i => cokernelOnFormula s t (x i) (f i) (ψ i) (v · i)) U (𝓝 (cokernelOnFormula s t (π x) (π f) (π ψ) (π ∘ v))) := by
  obtain ⟨a, b, h⟩ := exists_cokernelFun_eq_dim_sub s t x f ψ v
  have k (a : System (I → N)) : Tendsto (fun i => a.dim (Pi.evalRingHom _ i)) U (𝓝 (a.dim π)) := by
    simp only [System.dim_eq]; exact (tendsto_mrank U π lim fun i => a.full.map (· i)).sub (tendsto_mrank U π lim fun i => a.eqs.map (· i))
  rw [h π]; exact ((k a).sub (k b)).congr fun i => (h (Pi.evalRingHom _ i)).symm

theorem System.limit_dim (t : System B) (U : Ultrafilter I) {φ : (X → R) → B →+* R} (term : ∀ b, IsTerm fun v => φ v b) (v : I → X → R) :
    ∀ᶠ L in limits R U, Tendsto (fun i => t.dim (φ (v i))) U (𝓝 (t.dim (φ fun a => L (v · a)))) := by
  have m {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ B) :
      ∀ᶠ L in limits R U, Tendsto (fun i => mrank (A.map (φ (v i)))) U (𝓝 (mrank (A.map (φ fun a => L (v · a))))) := by
    have e : ∀ᶠ L in limits R U, Limit.mat L (fun i => A.map (φ (v i))) = A.map (φ fun a => L (v · a)) := Limit.mat_ext fun a b => (Limit.term U (term (A a b)) v :)
    filter_upwards [Limit.tendsto_mrank U fun i => A.map (φ (v i)), e] with L a b
    rwa [b] at a
  filter_upwards [m t.full, m t.eqs] with L p q
  simp only [System.dim_eq]; exact p.sub q

theorem tendsto_cokernelFun_limits (U : Ultrafilter I) (x f ψ : R) (v : X → I → R) :
    ∀ᶠ L in limits R U, Tendsto (fun i => cokernelOnFormula s t x f ψ (v · i)) U (𝓝 (cokernelOnFormula s t x f ψ (L ∘ v))) := by
  obtain ⟨a, b, h⟩ := exists_cokernelFun_eq_dim_sub (B := FreeRing (R ⊕ X)) s t (.of (.inl x)) (.of (.inl f)) (.of (.inl ψ)) fun a => .of (.inr a)
  have term (b : FreeRing (R ⊕ X)) : IsTerm fun v : X → R => FreeRing.lift (Sum.elim id v) b := by
    induction b using FreeRing.induction_on with
    | neg_one => simp only [map_neg, map_one]; exact .const _
    | of b => simp only [FreeRing.lift_of]; exact b.rec .const .var
    | add _ _ a b => simp only [map_add]; exact a.add b
    | mul _ _ a b => simp only [map_mul]; exact a.mul b
  replace h (v : X → R) := h (FreeRing.lift (Sum.elim id v))
  simp only [Function.comp_def, FreeRing.lift_of, Sum.elim_inl, Sum.elim_inr, id] at h
  filter_upwards [a.limit_dim U term fun i => (v · i), b.limit_dim U term fun i => (v · i)] with L p q
  simp only [h]; exact p.sub q

theorem cokernelFun_mixture {ρ : R →+* N} {T : Set Site} (c : T.Countable) {e : R} (i : e * e = e) (o : Lies Tᶜ e) {x f ψ ψ' : N} {v v' : X → N} (hx : x ∈ wild ρ T)
    (hf : f ∈ wild ρ T) (hψ : ψ ∈ wild ρ T) (hψ' : ψ' ∈ wild ρ T) (hv : ∀ a, v a ∈ wild ρ T) (hv' : ∀ a, v' a ∈ wild ρ T) :
    cokernelOnFormula s t x f (mixture (ρ e) ψ ψ') (fun a => mixture (ρ e) (v a) (v' a)) = ‖e‖ * cokernelOnFormula s t x f ψ v + (1 - ‖e‖) * cokernelOnFormula s t x f ψ' v' := by
  obtain ⟨a, b, h⟩ := exists_cokernelFun_eq_dim_sub (B := wild ρ T × wild ρ T) s t (⟨x, hx⟩, ⟨x, hx⟩) (⟨f, hf⟩, ⟨f, hf⟩) (⟨ψ, hψ⟩, ⟨ψ', hψ'⟩) fun a => (⟨_, hv a⟩, ⟨_, hv' a⟩)
  have j : ρ e * ρ e = ρ e := by rw [← map_mul, i]
  have j' (a) : ρ e * (ρ e * a) = ρ e * a := by rw [← mul_assoc, j]
  have k (a : wild ρ T) := (mem_wild.1 a.2 e o).symm
  let φ : wild ρ T × wild ρ T →+* N := .mk' ⟨⟨fun a => mixture (ρ e) a.1 a.2, by simp⟩, fun a b => by
    simp [mixture, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, (k _).left_comm, j']⟩ fun a b => by simp [mixture, mul_add, add_add_add_comm]
  have val (a) : φ a = mixture (ρ e) a.1 a.2 := rfl
  clear_value φ
  have part (t : System _) (p : _ →+* wild ρ T) {e : R} (o : Lies Tᶜ e) (i : e * e = e) (h : ∀ b, ρ e * p b = φ b * ρ e ∧ ρ e * φ b = p b * ρ e) :
      exc (img (t.space φ) (ρ e)) ⊥ = ‖e‖ * t.dim ((wild ρ T).subtype.comp p) := by
    rw [System.dim, ← ((t.definable (φ := (wild ρ T).subtype.comp p) fun b => (p b).2).lying le_rfl).dim_img c o, ← relDim_bot]
    congr 1; apply le_antisymm <;> conv_lhs => rw [← i, map_mul, ← img_img]
    exacts [img_mono (t.img_le fun b => (h b).1), img_mono (t.img_le fun b => (h b).2)]
  have d (t : System _) : t.dim φ = ‖e‖ * t.dim ((wild ρ T).subtype.comp (.fst ..)) + (1 - ‖e‖) * t.dim ((wild ρ T).subtype.comp (.snd ..)) := by
    rw [← rank_one_sub i, ← part t _ o i, ← part t _ (sub_mem (lying R Tᶜ).one_mem o) (IsIdempotentElem.one_sub i), map_sub, map_one,
      ← relDim_split_idempotent j (mem_keeping.2 (t.img_le _)) (mem_keeping.2 img_bot.le), relDim_bot, System.dim]
    all_goals intro b; simp [val, mixture, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, (k _).eq, j']
  have := h φ
  simp only [d, val, Function.comp_def, mixture_self] at this
  refine this.trans (Eq.trans (by ring) congr(‖e‖ * $(h ((wild ρ T).subtype.comp (.fst ..))) + (1 - ‖e‖) * $(h ((wild ρ T).subtype.comp (.snd ..)))).symm)

end GaussianCohomology.Formula
