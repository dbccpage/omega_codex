import Gln.GaussianModel.Ramanujan.Lattice.Minors

noncomputable section

namespace ArthurParameters.Ambient.Plucker

open RamanujanBound RamanujanBound.Minors Matrix Submodule Function Module

variable {k S : Type} [Field k] {n d D ν r t : ℕ} {v w : Fin d → Fin n → k}

theorem alt_append (ω : Alt k n (ν + d)) {x y : Fin ν → Fin n → k} (M : Matrix (Fin ν) (Fin ν) k) (N : Matrix (Fin d) (Fin d) k)
    (h : ∀ i, y i - ∑ j, M i j • x j ∈ span k (.range v)) (e : ∀ i, ∑ j, N i j • v j = w i) :
    ω (Fin.append y w) = M.det * N.det * ω (Fin.append x v) := by
  choose P p using fun i => (mem_span_range_iff_exists_fun k).1 (h i)
  rw [← det_fromBlocks_zero₂₁ M (of P) N, ← det_submatrix_equiv_self finSumFinEquiv.symm, ← alt_comb]
  congr 1; ext1 i
  induction i using Fin.addCases <;> simp [Fin.sum_univ_add, p, e]

variable (ν) in
theorem exists_factors (h : ∀ i, w i ∈ span k (.range v)) : ∃ c, (∀ ω : Alt k n d, ω w = c * ω v) ∧
    ∀ (σ : k →+* k) x (ω : Alt k n (ν + d)), ω (Fin.append x (σ ∘ w ·)) = σ c * ω (Fin.append x (σ ∘ v ·)) := by
  choose M e using fun i => (mem_span_range_iff_exists_fun k).1 (h i)
  obtain rfl := funext e
  exact ⟨_, fun ω => alt_comb ω (of M), fun σ x ω => (alt_append (x := x) (v := (σ ∘ v ·)) ω 1 (σ.mapMatrix (of M)) (by simp [one_apply])
    fun i => by ext; simp).trans (by rw [det_one, one_mul, σ.map_det])⟩

theorem alt_append_mem {C : Subalgebra k (S → k)} (ω : Alt k n (ν + d)) {x : S → Fin ν → Fin n → k} {v : S → Fin d → Fin n → k}
    (m : ∀ i j, (x · i j) ∈ C) (h : ∀ i j, (v · i j) ∈ C) : (fun s => ω (Fin.append (x s) (v s))) ∈ C :=
  alt_mem ω (Fin.addCases (by simpa) (by simpa))

def mon (I : Index n d r × Index n D t) (v : Fin d → Fin n → k) (w : Fin D → Fin n → k) : k :=
  (∏ l, minor (I.1 l) v) * ∏ l, minor (I.2 l) w

variable {χ : Index n d r × Index n D t → k} {w : Fin D → Fin n → k} {κ : k}

theorem left_spec (e : ∀ I, χ I = κ * mon I v w) (h : Index n d r × Index n D t) :
    (∀ j, rows (χ ⟨·, h.2⟩) h.1 j ∈ span k (.range v)) ∧ minor (h.1 0) (rows (χ ⟨·, h.2⟩) h.1) = χ h ^ d :=
  rows_spec (κ := κ * ∏ l, minor (h.2 l) w) (fun _ => by rw [e, mon]; ring) _

theorem right_spec (e : ∀ I, χ I = κ * mon I v w) (h : Index n d r × Index n D t) :
    (∀ j, rows (χ ⟨h.1, ·⟩) h.2 j ∈ span k (.range w)) ∧ minor (h.2 0) (rows (χ ⟨h.1, ·⟩) h.2) = χ h ^ D :=
  rows_spec (κ := κ * ∏ l, minor (h.1 l) v) (fun _ => by rw [e, mon]; ring) _

def InCone (σ : k →+* k) (χ : Index n d r × Index n D t → k) : Prop :=
  ∃ κ v w, (∀ j, v j ∈ span k (.range w) ∧ σ ∘ v j ∈ span k (.range w)) ∧ ∀ I, χ I = κ * mon I v w

theorem inCone_iff (σ : k →+* k) : InCone σ χ ↔ ∀ h : Index n d r × Index n D t,
    letI v := rows (χ ⟨·, h.2⟩) h.1; letI w := rows (χ ⟨h.1, ·⟩) h.2
    (∀ I J, χ I * mon J v w = χ J * mon I v w) ∧ minor (h.1 0) v = χ h ^ d ∧ minor (h.2 0) w = χ h ^ D ∧
      ∀ j (ω : Alt k n (D + 1)), ω (vecCons (v j) w) = 0 ∧ ω (vecCons (σ ∘ v j) w) = 0 := by
  refine ⟨fun ⟨κ, v, w, m, e⟩ h => ?_, fun e => ?_⟩
  · obtain ⟨⟨a, a'⟩, b, b'⟩ := And.intro (left_spec e h) (right_spec e h)
    obtain ⟨⟨_, c, -⟩, _, c', -⟩ := And.intro (exists_factor a) (exists_factor b)
    refine ⟨fun I J => ?_, a', b', fun j ω =>
      ⟨alt_eq_zero ω (comp_mem_span (.id k) (m · |>.1) (a j)) b, alt_eq_zero ω (comp_mem_span σ (m · |>.2) (a j)) b⟩⟩
    rw [e I, e J]; simp only [mon, c, c', Finset.prod_mul_distrib]; ring
  by_cases! z : ∀ h, χ h = 0
  · exact ⟨0, 0, 0, by simp [funext_iff], by simpa only [zero_mul]⟩
  obtain ⟨h, z⟩ := z
  obtain ⟨e, a, b, m⟩ := e h
  generalize rows (χ ⟨·, h.2⟩) h.1 = v, rows (χ ⟨h.1, ·⟩) h.2 = w at e a b m
  have key {x} (e : ∀ ω : Alt k n (D + 1), ω (vecCons x w) = 0) : x ∈ span k (.range w) := by_contra fun l =>
    let ⟨_, i⟩ := exists_minor (linearIndependent_finCons.2 ⟨independent (b ▸ pow_ne_zero _ z), l⟩); i (e _)
  let J : Index n d r × Index n D t := ⟨fun _ => h.1 0, fun _ => h.2 0⟩
  exact ⟨χ J / mon J v w, v, w, fun j => ⟨key (m j · |>.1), key (m j · |>.2)⟩, fun I => by
    rw [div_mul_eq_mul_div, ← e, mul_div_cancel_right₀ _ (by simp [mon, J, a, b, z])]⟩

open RamanujanBound.Affine in
theorem closed_inCone {p : ℕ} {A : Affine k p S} (σ : k →+* k) (s : ∀ f ∈ A.ring, σ ∘ f ∈ A.ring) {χ : Index n d r × Index n D t → S → k}
    (m : ∀ I, χ I ∈ A.ring) : A.Closed {s | InCone σ (χ · s)} := by
  simp only [inCone_iff]
  refine closed_forall fun h => ?_
  have a (I : Index n d r × Index n D t) : (fun s => mon I (rows (χ ⟨·, h.2⟩ s) h.1) (rows (χ ⟨h.1, ·⟩ s) h.2)) ∈ A.ring :=
    A.ring.mul_mem (fun_prod_mem fun _ => alt_mem _ fun _ _ => m _) (fun_prod_mem fun _ => alt_mem _ fun _ _ => m _)
  exact (closed_forall fun I => closed_forall fun J => closed_eq (mul_mem (m I) (a J)) (mul_mem (m J) (a I))).inter <|
    .inter (closed_eq (alt_mem _ fun _ _ => m _) (pow_mem (m h) _)) <| .inter (closed_eq (alt_mem _ fun _ _ => m _) (pow_mem (m h) _)) <|
      closed_forall fun j => closed_forall fun ω => .inter (closed_zeros (alt_cons_mem ω (fun _ => m _) fun _ _ => m _))
        (closed_zeros (alt_cons_mem ω (fun _ => s _ (m _)) fun _ _ => m _))

end ArthurParameters.Ambient.Plucker
