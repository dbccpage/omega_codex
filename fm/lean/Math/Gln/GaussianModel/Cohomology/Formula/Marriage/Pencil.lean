import Gln.GaussianModel.Cohomology.Formula.Marriage.Gluing
import Gln.GaussianModel.Cohomology.Formula.ApproximateHomomorphisms
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.HallPencils.HallOnePencil

noncomputable section
namespace GaussianCohomology.Formula.Marriage
open GaussianFoundations GaussianFoundations.Laurent Matrix
open RamanujanBound (IsHard)
open FormsAsCovers.Hall (wilds mem_wilds mem_wild)
variable {R N J ι κ : Type} [OpField R] [Ring N] {ρ : R →+* N} {τ : N} {z : J → R} {ε : ℝ} {B : Subring N}

variable (ρ τ) in
abbrev allowed : Subring N := words ρ {f | Commute f τ ∧ ∀ x, Commute f (ρ x)}

def pencil (a b c : Matrix ι κ B) (w u v : N) : Matrix ι κ N := .of fun i k => b i k * u + a i k * w + v * c i k

variable [Norm N] [Neumann N]

def IsPencil (B : Subring N) (F : N → ℝ) : Prop := ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (a b c : Matrix ι κ B) (r : ℝ),
  (∀ w, mrank (pencil a b c w 1 1) = F w + r) ∧ ∀ w u v, mrank (pencil a b c w u v) ≤ F w + r

theorem IsPencil.add {F G : N → ℝ} (f : IsPencil B F) (g : IsPencil B G) : IsPencil B (F + G) := by
  obtain ⟨ι, κ, _, _, a, b, c, r, e, l⟩ := f
  obtain ⟨ι', κ', _, _, a', b', c', r', e', l'⟩ := g
  have k (w u v) : pencil (fromBlocks a 0 0 a') (fromBlocks b 0 0 b') (fromBlocks c 0 0 c') w u v = fromBlocks (pencil a b c w u v) 0 0 (pencil a' b' c' w u v) := by
    ext (i | i) (j | j) <;> simp [pencil]
  refine ⟨_, _, inferInstance, inferInstance, fromBlocks a 0 0 a', fromBlocks b 0 0 b', fromBlocks c 0 0 c', r + r', fun w => ?_, fun w u v => ?_⟩ <;>
    rw [k, mrank_fromBlocks, Pi.add_apply]
  exacts [by linarith [e w, e' w], by linarith [l w u v, l' w u v]]

theorem isPencil_relDim_img {A C : Submodule N N} (dA : Definable B A) (dC : Definable B C) : IsPencil B fun w => exc (img A w) C := by
  classical
  obtain ⟨⟨s, rfl⟩, t, rfl⟩ := And.intro dA dC
  let a : Matrix (s.ι ⊕ t.ι) ((s.κ ⊕ t.κ) ⊕ Unit) B := fromCols 0 (replicateCol _ (Sum.elim s.out 0))
  let b : Matrix (s.ι ⊕ t.ι) ((s.κ ⊕ t.κ) ⊕ Unit) B := fromCols (fromBlocks s.eqs 0 0 0) 0
  let c : Matrix (s.ι ⊕ t.ι) ((s.κ ⊕ t.κ) ⊕ Unit) B := fromCols (fromBlocks 0 0 0 t.eqs) (replicateCol _ (Sum.elim 0 t.out))
  have e (w) : mrank (pencil a b c w 1 1) = exc (img (s.space B.subtype) w) (t.space B.subtype) +
      (t.dim B.subtype + mrank (fromBlocks (s.eqs.map B.subtype) 0 0 (t.eqs.map B.subtype))) := by
    have := (((s.map B.subtype).img w).sup (t.map B.subtype)).dim_eq (.id N)
    rw [System.dim, System.space_sup, System.space_img, eq_sub_iff_add_eq] at this
    rw [exc, System.dim, ← add_assoc, sub_add_cancel]
    refine .trans (congrArg mrank (?_ : _ = fromCols (fromBlocks (s.eqs.map B.subtype) 0 0 (t.eqs.map B.subtype))
      (replicateCol Unit (Sum.elim (s.out · * w) (t.out ·))))) this.symm
    ext (i | i) ((j | j) | j) <;> simp [pencil, a, b, c]
  refine ⟨_, _, inferInstance, inferInstance, a, b, c, _, e, fun w u v => le_of_eq_of_le (congrArg _ ?_) <|
    (mrank_mul_le_left _ (diagonal (Sum.elim (Sum.elim (fun _ => u) 1) 1))).trans ((mrank_mul_le_right (diagonal (Sum.elim 1 fun _ => v)) _).trans_eq (e w))⟩
  ext (i | i) ((j | j) | j) <;> simp [pencil, a, b, c]

variable [IsHard (lin R)] [Finite J]

theorem hall_element (m : τ ∈ wilds ρ) (hom : ∀ j, Commute (ρ (z j)) τ) {a b c : N} (ha : a ∈ allowed ρ τ) (hb : b ∈ allowed ρ τ) (hc : c ∈ allowed ρ τ) (pos : 0 < ε) :
    ∃ ψ u v, (∀ j, ‖z j * ψ - ψ * z j‖ ≤ ε) ∧ ‖b + a * τ + c‖ ≤ ‖b * ρ u + a * ρ ψ + ρ v * c‖ + ε := by
  have := Fintype.ofFinite J
  obtain ⟨o, r⟩ : ∃ o : N →+* CategoryTheory.End (Spaces.of Nᵐᵒᵖ Nᵐᵒᵖ), ∀ x, RamanujanBound.rank (o x).asHom = ‖x‖ :=
    ⟨(Glue.own _).comp (RingEquiv.opOp N).toRingHom, fun _ => Glue.rank_act_self_eq_norm _⟩
  let F := {f | Commute f τ ∧ ∀ x, Commute f (ρ x)}
  have le : allowed ρ τ ≤ (Subring.closure (.range (o.comp ρ) ∪ .range fun f : F => o f)).comap o :=
    words_le (fun x => Subring.mem_comap.2 (Subring.subset_closure (.inl ⟨x, rfl⟩))) fun f m => Subring.mem_comap.2 (Subring.subset_closure (.inr ⟨⟨f, m⟩, rfl⟩))
  obtain ⟨S, s, m⟩ := mem_wilds.1 m
  have comm {x : N} (c : Commute x τ) (k) : Commute (o x) (o (![1, τ, 1] k)) := .map (by fin_cases k <;> simp [c]) o
  obtain ⟨ψ, ψ', near, big⟩ := FormsAsCovers.Hall.Angles.hall_coefficients (o.comp ρ) (f := fun f : F => o f) (fun f x => (f.2.2 x).map o) (φ := fun _ k => o (![1, τ, 1] k))
    (fun _ k => mem_wilds.2 ⟨S, s, mem_wild.2 fun x l => comm (mem_wild.1 m x l) k⟩) (fun _ k f => comm f.2.1 k) (x := fun _ j => Option.elim j 1 z)
    (y := fun _ j => Option.elim j 1 z) (fun k j => (comm (x := ρ _) (by cases j <;> simp [hom]) k).symm) (a := fun k => o (![b, a, 1] k)) (b := fun k => o (![1, 1, c] k))
    (fun k => le (by fin_cases k <;> simp [ha, hb])) (fun k => le (by fin_cases k <;> simp [hc])) (half_pos pos)
  refine ⟨ψ 1, ψ 0, ψ 2, fun j => ?_, ?_⟩
  · have p := rank_mul_le_right (z j) (ψ 1 - ψ' 1)
    have q := near 1 none; have r := near 1 j
    simp only [Option.elim, mul_sub, mul_one, one_mul] at p q r; rw [norm_sub_rev] at r
    linarith [norm_sub_le_norm_sub_add_norm_sub (z j * ψ 1) (z j * ψ' 1) (ψ 1 * z j)]
  simp only [RingHom.comp_apply, ← map_mul, ← map_sum, r] at big
  simp [Fin.sum_univ_three, show RamanujanBound.len (Spaces.of Nᵐᵒᵖ Nᵐᵒᵖ) = 1 from realDim_self] at big; linarith

theorem hall_pencil (m : τ ∈ wilds ρ) (hom : ∀ j, Commute (ρ (z j)) τ) {F : N → ℝ} (h : IsPencil (allowed ρ τ) F) (pos : 0 < ε) :
    ∃ ψ, (∀ j, ‖z j * ψ - ψ * z j‖ ≤ ε) ∧ F τ ≤ F (ρ ψ) + ε := by
  classical
  obtain ⟨ι, κ, _, _, a, b, c, r, e, l⟩ := h
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, by simp [pos.le], by linarith [e τ, e (ρ 0), congrArg mrank (Subsingleton.elim (pencil a b c τ 1 1) (pencil a b c (ρ 0) 1 1))]⟩
  let σ : N →+* _ := scalar (ι ⊕ κ)
  let pad (A : Matrix ι κ (allowed ρ τ)) : Matrix (ι ⊕ κ) (ι ⊕ κ) _ := fromBlocks 0 A 0 0
  have le : allowed ρ τ ≤ (allowed (σ.comp ρ) (σ τ)).comap σ := words_le (arrow_mem_words (σ.comp ρ) _) fun f m =>
    Subring.mem_comap.2 (mem_words ⟨m.1.map σ, fun x => (m.2 x).map σ⟩)
  have mem (A : Matrix (ι ⊕ κ) (ι ⊕ κ) (allowed ρ τ)) : A.map (↑) ∈ allowed (σ.comp ρ) (σ τ) := by
    have k (i j x) : Commute (single i j 1) (σ x) := by ext; simp [σ, single]
    rw [matrix_eq_sum_single (A.map _)]
    refine sum_mem fun i _ => sum_mem fun j _ => ?_
    convert (allowed (σ.comp ρ) (σ τ)).mul_mem (mem_words ⟨k i j _, fun _ => k i j _⟩) (le (A i j).2)
    ext; simp [σ, single]
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (Fintype.card (ι ⊕ κ))
  obtain ⟨ψ, u, v, near, big⟩ := hall_element (ρ := σ.comp ρ) (mem_wilds.2 <| (mem_wilds.1 m).imp fun _ => .imp_right fun m => mem_wild.2 fun x l => (mem_wild.1 m x l).map σ)
    (fun j => (hom j).map σ) (mem (pad a)) (mem (pad b)) (mem (pad c)) η0
  have k (w u v) : mrank (pencil a b c w u v) = Fintype.card (ι ⊕ κ) * ‖(pad b).map Subtype.val * σ u + (pad a).map Subtype.val * σ w + σ v * (pad c).map Subtype.val‖ := by
    change _ = _ * (mrank _ / _)
    rw [mul_div_cancel₀ _ (mod_cast Fintype.card_ne_zero), ← mrank_submatrix (_ + _) (.refl _) (.sumComm κ ι), ← add_zero (mrank (pencil a b c w u v)),
      ← mrank_zero (R := N) (ι := κ) (κ := ι), ← mrank_fromBlocks]
    congr 1; ext (i | i) (j | j) <;> simp [pad, σ, pencil]
  refine ⟨ψ, fun j => (near j).trans ((le_mul_of_one_le_left η0.le (mod_cast Fintype.card_pos)).trans small.le), ?_⟩
  have p := e τ; have q := l (ρ ψ) (ρ u) (ρ v)
  simp only [k, map_one, mul_one, one_mul, RingHom.comp_apply] at p q big
  linarith [mul_le_mul_of_nonneg_left big (Fintype.card (ι ⊕ κ)).cast_nonneg]

theorem hall_relDim_img [Fintype κ] (m : τ ∈ wilds ρ) (hom : ∀ j, Commute (ρ (z j)) τ) {A C : κ → Submodule N N} (dA : ∀ k, Definable (allowed ρ τ) (A k))
    (dC : ∀ k, Definable (allowed ρ τ) (C k)) (pos : 0 < ε) :
    ∃ ψ, (∀ j, ‖z j * ψ - ψ * z j‖ ≤ ε) ∧ ∑ k, exc (img (A k) τ) (C k) ≤ ∑ k, exc (img (A k) (ρ ψ)) (C k) + ε := by
  simpa using hall_pencil m hom (Finset.sum_induction (s := .univ) _ (IsPencil _) (fun _ _ => .add)
    (by simpa [Pi.zero_def] using isPencil_relDim_img (B := allowed ρ τ) .bot .bot) fun k _ => isPencil_relDim_img (dA k) (dC k)) pos

end GaussianCohomology.Formula.Marriage
