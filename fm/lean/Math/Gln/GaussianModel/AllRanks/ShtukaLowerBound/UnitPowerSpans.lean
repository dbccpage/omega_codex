import Gln.GaussianModel.AllRanks.ShtukaLowerBound.MatrixSpan

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type*} {β γ : Type} [Fintype β] [Fintype γ]

namespace Cost
variable (h : Cost k) (X Y Z : InvertibleMatrixClass Ω)

theorem matrixClass_one : h (1 : InvertibleMatrixClass Ω).graph = 0 := by rw [← Grand.matrixClass_one, h.apply_graph_matrixClass]; exact h.const (Auto.one_mem _)

theorem matrixClass_inv : h X⁻¹.graph = h X.graph := by obtain ⟨a, rfl⟩ := X.exists_rep; rw [← Grand.matrixClass_inv, h.apply_graph_matrixClass, h.apply_graph_matrixClass, h.inv_eq]

theorem triangle : h (X / Z).graph ≤ h (X / Y).graph + h (Y / Z).graph := by
  obtain ⟨a, b, c, i, j, k, rfl, rfl, rfl⟩ := InvertibleMatrixClass.exists_triple X Y Z
  have e {a b : Auto Ω} (i : Indep a.1.graph b.1.graph) : matrixClass a / matrixClass b = matrixClass (a * b⁻¹) := by
    rw [matrixClass_mul_of_indep (Auto.indep_inv i.symm).symm, Grand.matrixClass_inv, div_eq_mul_inv]
  simpa only [e i, e j, e k, apply_graph_matrixClass, mul_assoc, inv_mul_cancel_left] using h.mul_le (a * b⁻¹) (b * c⁻¹)

theorem le_div_add : h X.graph ≤ h (X / Y).graph + h Y.graph := by simpa using h.triangle X Y 1

theorem div_comm : h (X / Y).graph = h (Y / X).graph := by rw [← h.matrixClass_inv, inv_div]

theorem comp_mul (a b : Auto Ω) : h (matrixClass (a * b) * (X * Y)).graph ≤ h (matrixClass a * X).graph + h (matrixClass b * Y).graph := by
  obtain ⟨x, i, j, rfl⟩ := X.exists_indep a b
  obtain ⟨S, c, p, q, r⟩ := Site.exists_large ((eventually_on a.1.graph).and ((eventually_on b.1.graph).and (eventually_on x.1.graph)))
  obtain ⟨y, o, rfl⟩ := Y.exists_off c
  have u := Auto.indep_mul (Auto.indep_mul i j).symm (Auto.indep_mul (On.indep_compl p o) (On.indep_compl q o)).symm
  simp only [← matrixClass_mul_of_indep (On.indep_compl r o), ← matrixClass_mul_of_indep (On.indep_compl q o), ← matrixClass_mul_of_indep i, ← matrixClass_mul_of_indep u.symm, apply_graph_matrixClass]
  rw [(Auto.commute j).mul_mul_mul_comm]; exact h.mul_le ..

end Cost

variable (c : I → Cost k) (l : Filter I)

def Agree (X Y : I → InvertibleMatrixClass Ω) : Prop := Tendsto (fun n => c n (X n / Y n).graph) l (𝓝 0)

def IsPair (k : SubField Ω) (X : Sys Ω) (v : InvertibleMatrixClass Ω) : Prop := ∃ a, matrixClass a = v ∧ Spans k X fun b : Fin 2 => (a ^ b.1).1

def IsSpan (x : I → InvertibleMatrixClass Ω) (X : I → Sys Ω) (w : β → ℕ) : Prop :=
  ∃ g : I → β → Auto Ω, (∀ n, Spans k (X n) fun b => (g n b).1) ∧ ∀ b, Agree c l (fun n => matrixClass (g n b)) (x ^ w b)

variable {c l}

namespace Agree
variable {X Y Z X' Y' : I → InvertibleMatrixClass Ω} {a b : I → Auto Ω}

theorem of_le (h : Agree c l X Y) (h' : Agree c l X' Y') {U V : I → InvertibleMatrixClass Ω}
    (le : ∀ n, c n (U n / V n).graph ≤ c n (X n / Y n).graph + c n (X' n / Y' n).graph) : Agree c l U V :=
  squeeze_zero (fun n => (c n).nonneg _) le (by simpa using Tendsto.add h h')

protected theorem one : Agree c l 1 1 := by simpa [Agree, Cost.matrixClass_one] using tendsto_const_nhds
protected theorem symm (h : Agree c l X Y) : Agree c l Y X := Tendsto.congr (fun n => (c n).div_comm ..) h
protected theorem trans (h : Agree c l X Y) (h' : Agree c l Y Z) : Agree c l X Z := h.of_le h' fun n => (c n).triangle ..
protected theorem inv (h : Agree c l X Y) : Agree c l X⁻¹ Y⁻¹ := by simpa [Agree, inv_mul_eq_div] using h.symm

protected theorem mul (h : Agree c l X Y) (h' : Agree c l X' Y') : Agree c l (X * X') (Y * Y') :=
  h.of_le h' fun n => by simpa only [Pi.mul_apply, div_mul_div_comm] using (c n).apply_graph_mul_le_add (X n / Y n) (X' n / Y' n)

protected theorem pow (h : Agree c l X Y) : ∀ p : ℕ, Agree c l (X ^ p) (Y ^ p)
  | 0 => by simpa using .one
  | p + 1 => by simpa only [pow_succ] using (h.pow p).mul h

theorem comp (h : Agree c l (fun n => matrixClass (a n)) X) (h' : Agree c l (fun n => matrixClass (b n)) Y) : Agree c l (fun n => matrixClass (a n * b n)) (X * Y) :=
  h.of_le h' fun n => by simpa only [div_eq_mul_inv, Pi.mul_apply, mul_inv] using (c n).comp_mul (X n)⁻¹ (Y n)⁻¹ (a n) (b n)

theorem ratio (h : Agree c l (fun n => matrixClass (a n)) X) (h' : Agree c l (fun n => matrixClass (b n)) (X * Y)) (y : Agree c l Y Y) :
    Agree c l (fun n => matrixClass ((a n)⁻¹ * b n)) Y := by
  have x : Agree c l (X⁻¹ * X) 1 := by simpa [Agree, inv_mul_eq_div] using h.symm.trans h
  exact (comp (X := X⁻¹) (by simpa [Pi.inv_def] using h.inv) h').trans (by simpa [mul_assoc] using x.mul y)

theorem tendsto (h : Agree c l X Y) {t} (y : Tendsto (fun n => c n (Y n).graph) l (𝓝 t)) : Tendsto (fun n => c n (X n).graph) l (𝓝 t) :=
  y.congr_dist <| squeeze_zero (fun _ => dist_nonneg) (fun n => abs_sub_le_iff.2
    ⟨by linarith [(c n).le_div_add (Y n) (X n), (c n).div_comm (X n) (Y n)], by linarith [(c n).le_div_add (X n) (Y n)]⟩) h

end Agree

variable {x : I → InvertibleMatrixClass Ω} {X Y : I → Sys Ω} {w : β → ℕ} {w' : γ → ℕ}

namespace IsSpan

protected theorem one : IsSpan c l x 1 fun _ : Unit => 0 := ⟨1, fun _ => spans_one, fun _ => Agree.one⟩

theorem reindex (s : IsSpan c l x X w) (π : β ≃ γ) (e : ∀ b, w' (π b) = w b) : IsSpan c l x X w' :=
  let ⟨g, p, q⟩ := s; ⟨fun n b => g n (π.symm b), fun n => (p n).reindex π.symm, fun b => by simpa [← e] using q (π.symm b)⟩

protected theorem mul (s : IsSpan c l x X w) (t : IsSpan c l x Y w') : IsSpan c l x (X * Y) fun b : β × γ => w b.1 + w' b.2 := by
  obtain ⟨g, p, q⟩ := s
  obtain ⟨g', p', q'⟩ := t
  choose σ i s using fun n => (p n).mul (p' n)
  refine ⟨fun n b => g n b.1 * Auto.copy (σ n) (g' n b.2), s, fun b => ?_⟩
  convert (q b.1).mul (q' b.2) using 1
  · ext1 n; rw [matrixClass_mul_of_indep (by rw [Auto.graph_copy]; exact i ..), matrixClass_copy]; rfl
  · exact pow_add ..

theorem pair {v : I → InvertibleMatrixClass Ω} {e : ℕ} (p : ∀ n, IsPair k (X n) (v n)) (h : Agree c l v (x ^ e)) : IsSpan c l x X fun b : Fin 2 => e * b := by
  choose a m s using p
  exact ⟨fun n b => a n ^ b.1, s, Fin.forall_fin_two.2 ⟨Agree.one, by simpa [m] using h⟩⟩

theorem box {P : ℕ → I → Sys Ω} {v : ℕ → I → InvertibleMatrixClass Ω} (p : ∀ j n, IsPair k (P j n) (v j n)) (h : ∀ j, Agree c l (v j) (x ^ 2 ^ j)) :
    ∀ a, IsSpan c l x (∏ j ∈ range a, P j) (Fin.val (n := 2 ^ a))
  | 0 => IsSpan.one.reindex finOneEquiv.symm fun _ => Fin.val_eq_zero _
  | a + 1 => by
    rw [prod_range_succ_comm]
    exact ((pair (p a) (h a)).mul (box p h a)).reindex (finProdFinEquiv.trans (finCongr (pow_succ' 2 a).symm)) (by simp [add_comm])

protected theorem pow (p : ∀ n, IsPair k (X n) (x n)) (h : Agree c l x x) :
    ∀ a, ∃ (β : Type) (_ : Fintype β) (w : β → ℕ), Nonempty β ∧ IsSpan c l x (X ^ a) w ∧ ∀ b, w b ≤ a
  | 0 => ⟨_, _, _, inferInstance, .one, by simp⟩
  | a + 1 => by
    obtain ⟨β, _, w, _, s, le⟩ := IsSpan.pow p h a
    exact ⟨_, _, _, inferInstance, pow_succ X a ▸ s.mul (pair (e := 1) p (by simpa)), fun b => by have := le b.1; omega⟩

variable [Complete Ω]

theorem «over» [Nonempty β] (s : IsSpan c l x X w) (r : k.Rich) (n) : (X n).Over k ⊤ :=
  let ⟨_, p, _⟩ := s; ((p n).cost_over_top_and_sys_eq_rels r (b := Classical.arbitrary β) (Units.isUnit _)).1

theorem cost_sys_le_of_isSpan [Nonempty β] (s : IsSpan c l x X w) (t : IsSpan c l x Y w') (r : k.Rich) (π : β → γ) (e : ∀ b, w' (π b) = w b) :
    ∃ z : β → I → InvertibleMatrixClass Ω, (∀ b, Agree c l (z b) 1) ∧ ∀ (n) (h : Cost k), h.sys (X n) ≤ h.sys (Y n) + ∑ b, h (z b n).graph := by
  obtain ⟨g, p, q⟩ := s
  obtain ⟨g', p', q'⟩ := t
  obtain ⟨b⟩ := ‹Nonempty β›
  refine ⟨fun b n => matrixClass ((g' n (π b))⁻¹ * g n b), fun b => (q' (π b)).ratio (by simpa [e] using q b) .one, fun n h => ?_⟩
  simp only [((p n).cost_over_top_and_sys_eq_rels r (b := b) (Units.isUnit _)).2, ((p' n).cost_over_top_and_sys_eq_rels r (b := π b) (Units.isUnit _)).2, h.apply_graph_matrixClass]
  simpa using h.rels_comp (g := fun b => (g' n b).1) π fun b => ((g' n (π b))⁻¹ * g n b).1

end IsSpan

variable [Complete Ω] {P : Sys Ω} {v : InvertibleMatrixClass Ω}

theorem isPair_pairSys (r : k.Rich) (v : InvertibleMatrixClass Ω) : IsPair k (pairSys k v) v := ⟨_, v.matrixClass_rep, spans_pairSys r v⟩

theorem IsPair.over (p : IsPair k P v) (r : k.Rich) : P.Over k ⊤ := let ⟨_, _, s⟩ := p; (s.cost_over_top_and_sys_eq_rels r (b := 0) (Units.isUnit _)).1

theorem IsPair.cost (p : IsPair k P v) (r : k.Rich) (h : Cost k) : h.sys P = h v.graph := by
  obtain ⟨a, rfl, s⟩ := p; rw [s.cost_sys_eq_graph_of_spans_pair r, h.apply_graph_matrixClass]

end Grand.Lower
