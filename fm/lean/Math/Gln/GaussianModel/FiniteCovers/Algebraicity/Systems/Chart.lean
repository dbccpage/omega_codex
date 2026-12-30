import Gln.GaussianModel.FiniteCovers.Algebraicity.Systems.TransitiveGates
import Gln.GaussianModel.FiniteCovers.Entropy.FlagSupport

noncomputable section
namespace FiniteCoverTheory.Systems
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Function

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω A ι κ : Type} {M : Model G Ω} {q : ι → Setoid Ω}
  {Q : (ι → ℝ) → L.SubspaceFlag}

theorem cone_induction [Finite ι] {P : (ι → ℝ) → Prop} (c : ι → ℝ) (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ a, ∀ t ≥ (0 : ℝ), P a → P (t • a)) (neg : P (-1)) (level : ∀ t, P ({k | t ≤ c k}.indicator 1)) : P c := by
  have (s : Finset ℝ) : ∀ a, (∀ k, c k < a → c k ∈ s) → P fun k => min (c k) a := by
    induction s using Finset.induction_on_max with
    | empty =>
      intro a h
      replace h : ∀ k, a ≤ c k := by simpa using h
      rcases le_total 0 a with p | p
      · convert smul _ a p (level a) using 1; ext k; simp [h]
      · convert smul _ (-a) (by simpa) neg using 1; ext k; simp [h]
    | insert b s lt ih =>
      intro a h
      simp only [Finset.mem_insert] at h
      rcases le_total a b with p | p
      · exact ih a fun k l => (h k l).resolve_left (by linarith)
      convert add _ _ (ih b fun k l => (h k (l.trans_le p)).resolve_left l.ne) (smul _ (a - b) (by simpa) (level a)) using 1
      ext k
      rcases le_or_gt a (c k) with l | l
      · simp [l, p.trans l]
      · simp [l, l.le, (h k l).elim Eq.le fun m => (lt _ m).le]
  obtain ⟨a, h⟩ := Finite.exists_le c
  simpa [h] using this (Set.finite_range c).toFinset a (by simp)

structure IsLinear (M : Model G Ω) (q : ι → Setoid Ω) (Q : (ι → ℝ) → L.SubspaceFlag) : Prop where
  add (a b) : Q (a + b) = Q a + Q b
  smul (a) {t : ℝ} : 0 ≤ t → Q (t • a) = t • Q a
  neg : Q (-1) = M.total (-1)
  flag (S : Set ι) : Q (S.indicator 1) = M.flag fun x (k : S) => Quotient.mk (q k) x

namespace IsLinear
variable (h : IsLinear M q Q)
include h

theorem congr [Finite ι] [Finite κ] {q' : κ → Setoid Ω} {Q' c c'} (k : IsLinear M q' Q')
    (e : ∀ (t : ℝ) x y, (∀ k, t ≤ c k → q k x y) ↔ ∀ k, t ≤ c' k → q' k x y) : Q c = Q' c' :=
  cone_induction (P := fun d => Q (d ∘ Sum.inl) = Q' (d ∘ Sum.inr)) (Sum.elim c c')
    (fun a b u v => by simp only [Pi.add_comp, h.add, k.add, u, v])
    (fun a t p u => by simp only [Pi.smul_comp, h.smul _ p, k.smul _ p, u]) (h.neg.trans k.neg.symm)
    fun t => (h.flag {k | t ≤ c k}).trans <| .trans (M.flag_congr (by simpa [funext_iff, Quotient.eq] using e t))
      (k.flag {k | t ≤ c' k}).symm

theorem isIn [Finite ι] {P : Class L} (cl : P.Closed) (a : ∀ (B : Type) (k : Ω → B), (M.flag k).In (P ·))
    (b : (M.total (-1)).In (P ·)) (c) : (Q c).In (P ·) :=
  have lat : IsLat fun X : L.Sub Unit => P X := ⟨P.bot, P.top, P.inf, P.sup⟩
  cone_induction (P := fun c => (Q c).In (P ·)) c (fun a b u v => h.add a b ▸ u.add v lat (cl _))
    (fun a _ p u => h.smul a p ▸ u.smul lat _) (h.neg ▸ b) fun _ => h.flag _ ▸ a _ _

theorem gate (γ : Gates) : IsLinear (γ • M) q fun c => G.gate γ • Q c :=
  ⟨fun a b => by rw [h.add, aut_add], fun a t p => by rw [h.smul _ p, aut_smul], by rw [h.neg, gate_smul_total_neg_one],
    fun S => by rw [h.flag, gate_smul_flag_eq_smul_model_flag]⟩

theorem restrict (l : Lens Ω A) {p : κ → Setoid A} {j : κ → ι} (inj : Injective j)
    (get : ∀ k x y, q (j k) x y ↔ p k (l.get x) (l.get y)) (rest : ∀ x y, (∀ k ∉ Set.range j, q k x y) ↔ l.rest x = l.rest y) :
    IsLinear (M.restrict l) p fun c => Q (extend j c 0) where
  add a b := by rw [← h.add, ← extend_add, add_zero]
  smul a t m := by rw [← h.smul _ m, ← extend_smul, smul_zero]
  neg := by
    have : extend j (-1) (0 : ι → ℝ) = (Set.range j)ᶜ.indicator 1 + -1 := funext fun k => by
      by_cases m : ∃ a, j a = k
      · obtain ⟨a, rfl⟩ := m; simp [inj.extend_apply]
      · simp [m]
    rw [this, h.add, h.neg, h.flag, total_restrict]
    exact M.neg_congr fun x y => by rw [← rest]; simp [funext_iff, Quotient.eq]
  flag S := by
    have : extend j (S.indicator 1) (0 : ι → ℝ) = (j '' S).indicator 1 := funext fun k => by
      by_cases m : ∃ a, j a = k
      · obtain ⟨a, rfl⟩ := m; rw [inj.extend_apply, Set.indicator_image inj]; rfl
      · rw [extend_apply' _ _ _ m, Set.indicator_of_notMem fun n => m (Set.image_subset_range _ _ n)]; rfl
    rw [this, h.flag, M.flag_restrict]
    exact M.flag_congr fun x y => by
      simp only [funext_iff, Quotient.eq, Subtype.forall, ← get]
      exact Set.forall_mem_image (p := fun k => q k x y)

end IsLinear

def bits (M : Model G Ω) (q : ι → Setoid Ω) : (ι → ℝ) → L.SubspaceFlag := Classical.epsilon (IsLinear M q)

variable [Finite ι]

theorem IsLinear.eq (h : IsLinear M q Q) : bits M q = Q :=
  funext fun _ => (Classical.epsilon_spec (p := IsLinear M q) ⟨Q, h⟩).congr h fun _ _ _ => .rfl

variable (M) (h : Bijective fun x k => Quotient.mk (q k) x)
include h

theorem bits_spec [Fintype Ω] [Fintype ι] : IsLinear M q (bits M q) ∧
    (∀ c, (bits M q c).law = ProbabilityTheory.gaussianReal 0 (∑ i, c i ^ 2 * ent (Quotient.mk (q i))).toNNReal) ∧
    ∀ c c', pair (bits M q c) (bits M q c') = ∑ i, c i * c' i * ent (Quotient.mk (q i)) := by
  obtain ⟨Q, a, b, s, f⟩ := M.exists_chart (.ofBijective _ h)
  have k : IsLinear M q Q := ⟨fun x y => (b x y).1, fun c t => s c t, by
    rw [← M.neg_const ()]
    simpa using (f ∅).2.trans (M.neg_congr (k' := fun _ => ()) (by simp [funext_iff])), fun S => (f S).1⟩
  rw [k.eq]
  exact ⟨k, fun c => (a c).2.2, fun x y => (b x y).2⟩

variable [Finite Ω]

theorem isLinear : IsLinear M q (bits M q) :=
  have := Fintype.ofFinite Ω; have := Fintype.ofFinite ι; (bits_spec M h).1

theorem bits_smul (γ : Gates) (c) : bits (γ • M) q c = G.gate γ • bits M q c := congrFun ((isLinear M h).gate γ).eq c

theorem neutral_bits (c) : (bits M q c).In (Neutral ·) :=
  (isLinear M h).isIn closed_neutral (fun _ => M.neutral_flag) (M.neutral_total _) c

theorem on_bits {T : Finset Reg} (k : Carries T M) (c) : (bits M q c).In (On (G.sitesOf T) ·) :=
  (isLinear M h).isIn (On.closed _) (fun _ => M.sited_flag k.get) (M.sited_total k.get k.set _) c

end FiniteCoverTheory.Systems
