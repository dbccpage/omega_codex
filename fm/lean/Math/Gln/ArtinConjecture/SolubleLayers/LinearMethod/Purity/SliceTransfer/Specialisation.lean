import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.Chevalley
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.CoefficientLists
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Rank
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open Filter G Charts
open MvPolynomial (X aeval)
variable {α σ R Ω C ι ιω κ : Type} [CommRing R] [Field Ω] [Field C] [Fintype ι] [DecidableEq ι] [DecidableEq ιω] [Fintype κ] [DecidableEq κ]

theorem Eqns.minors (a : Finset ι → α) (g : ι → ι → α) : Eqns fun _ _ w => ∀ J, w (a J) = w (a ∅) * pminor (.of fun i j => w (g i j)) J :=
  .all fun J => .eq (X (a J)) (X (a ∅) * pminor (.of fun i j => X (g i j)) J) fun k _ j => by rw [map_mul, pminor, pminor, j.map_det]; rfl

theorem Eqns.rank (g : Bool → ι → ι → α) (r : ℕ) : Eqns fun _ _ w => (diff fun b => .of fun i j => w (g b i j)).rank ≤ r :=
  .congr (.all fun a : Fin (r + 1) → ι => .all fun b => .eq ((diff fun b => .of fun i j => X (g b i j)).submatrix a b).det 0 fun k _ j => by
    rw [j.map_det, map_zero]; congr! 2; ext; simp [diff]) fun k _ w => rank_le_iff _ r

def line (A : Finset κ → R) (t y : κ → R) : Polynomial R := ev (fun J => .C (A J)) fun i => .C (t i) + .X * .C (y i)

theorem eval_line (A : Finset κ → R) (t y : κ → R) (u) : (line A t y).eval u = ev A (t + u • y) :=
  (map_ev (Polynomial.evalRingHom u) ..).trans (by congr <;> ext <;> simp [-Polynomial.X_mul_C])

theorem map_line (j : R →+* C) (A : Finset κ → R) (t y : κ → R) (n) :
    j ((line A t y).coeff n) = (line (fun J => j (A J)) (fun i => j (t i)) fun i => j (y i)).coeff n := by
  rw [← Polynomial.coeff_map]
  exact congrArg (Polynomial.coeff · n) ((map_ev (Polynomial.mapRingHom j) ..).trans (by simp [line]))

theorem ev_gen (u : σ → R) (F : MvPolynomial σ ℤ) : ∀ᶠ v in gen C u, aeval v F = 0 ↔ aeval u F = 0 := mem_iInf_of_mem F (mem_principal_self _)

theorem gen_map (j : R →+* Ω) (i : Function.Injective j) (u : σ → R) : gen C (fun s => j (u s)) = gen C u := by
  simp only [gen, ← map_aeval_int₃, map_eq_zero_iff j i]

theorem exists_of_gen [IsDomain R] {u : σ → R} {P : (σ → C) → Prop} (h : ∀ᶠ v in gen C u, P v) :
    ∃ F : MvPolynomial σ ℤ, aeval u F ≠ 0 ∧ ∀ v, Spec u v → aeval v F ≠ 0 → P v := by
  classical
  obtain ⟨S, fin, h⟩ := (hasBasis_iInf_principal_finite _).eventually_iff.1 h
  refine ⟨∏ F ∈ fin.toFinset with aeval u F ≠ 0, F, by simp [Finset.prod_ne_zero_iff], fun v s n => h (Set.mem_iInter₂.2 fun F m => ⟨fun e => ?_, s F⟩)⟩
  by_contra z
  exact n (by rw [map_prod]; exact Finset.prod_eq_zero (i := F) (by simp [m, z]) e)

variable [Finite σ] [IsAlgClosed Ω] [IsAlgClosed C] {r r' : ℕ} {π : κ → ι} {πω : κ → ιω}

variable (C) in
theorem seen_gen [Finite ιω] (u : σ → Ω) (a : Bool → Finset ι → σ) (A : Bool → Finset κ → σ)
    (h : Seen r π πω (fun b J => u (a b J)) fun b J => u (A b J)) : ∀ᶠ v in gen C u, Seen r π πω (fun b J => v (a b J)) fun b J => v (A b J) := by
  have z : ∀ᶠ v in gen C u, ∀ s, v s = 0 ↔ u s = 0 := eventually_all.2 fun s => by simpa using ev_gen (C := C) u (X s)
  have c : ∀ᶠ v in gen C u, ∀ i j k l : σ, v i * v j = v k * v l ↔ u i * u j = u k * u l := by
    simp only [eventually_all]; exact fun i j k l => by 
      have := ev_gen (C := C) u (X i * X j - X k * X l)
      rw [map_sub, map_mul, map_mul] at this
      simpa [sub_eq_zero] using this
  have s := Eqns.transfer (C := C) (Q := fun k _ u (v : Option (Bool × ι) → k) => (ev (fun J => u (a true J)) fun i => v (true, i)) = 0 ∧
      (line (fun J => u (A true J)) (fun i => v (true, π i)) fun i => v (false, π i)).coeff 1 * v none = 1)
    (.and (.eq (ev (fun J => X (.inl (a true J))) fun i => X (.inr (true, i))) 0 (by simp [map_ev]))
      (.eq ((line (fun J => X (.inl (A true J))) (fun i => X (.inr (some (true, π i)))) fun i => X (.inr (some (false, π i)))).coeff 1 * X (.inr none)) 1
        (by simp [map_line]))) u
  have f (w) := Eqns.transfer (C := C) (Q := fun k _ u (v : Unit → k) => ∀ b, (ev (fun J => u (A b J)) fun i => if πω i = w then v () else 0) = 0)
    (.all fun b => .eq (ev (fun J => X (.inl (A b J))) fun i => if πω i = w then X (.inr ()) else 0) 0 fun k _ j => by simp [map_ev, apply_ite j]) u
  have k := Eqns.transfer (C := C) (Q := fun k _ u (v : Bool × ι × ι → k) => (∀ b J, u (a b J) = u (a b ∅) * pminor (.of fun i j => v (b, i, j)) J) ∧
    (diff fun b => .of fun i j => v (b, i, j)).rank ≤ r - 1) (.and (.all fun b => .minors (fun J => Sum.inl (a b J)) _) (.rank _ _)) u
  filter_upwards [z, c, s, eventually_all.2 f, k] with v z c s f k
  refine ⟨h.nontrivial, fun b => mt (z _).1 (h.a_ne b), fun b => mt (z _).1 (h.A_ne b), ?_, fun w => mt (z _).1 (h.top w), fun w x => ?_,
    fun i j n => mt (c ..).1 (h.coupled i j n), fun g e => ?_⟩
  · obtain ⟨t, y, P, e, n, l⟩ := h.simple
    obtain rfl : line (fun J => u (A true J)) (t ∘ π) (y ∘ π) = P := Polynomial.funext fun x => (eval_line ..).trans (l x)
    obtain ⟨w, e, n⟩ := s.2 ⟨fun o => o.elim ((line (fun J => u (A true J)) (t ∘ π) (y ∘ π)).coeff 1)⁻¹ fun k => cond k.1 t y k.2, e, mul_inv_cancel₀ n⟩
    exact ⟨_, fun i => w (false, i), _, e, left_ne_zero_of_mul_eq_one n, fun x => (eval_line ..).symm⟩
  · by_contra! n
    obtain ⟨y, e⟩ := (f w).1 ⟨fun _ => x, n⟩
    exact (h.free w (y ())).elim fun b n => n (e b)
  · by_contra! n
    obtain ⟨y, e, l⟩ := k.1 ⟨fun k => g k.1 k.2.1 k.2.2, e, Nat.le_sub_one_of_lt n⟩
    have := h.rank _ e
    omega

variable (C r r' π) in
theorem stable_gen (Δ : Set (Equiv.Perm κ)) (u : σ → Ω) (a : Bool → Finset ι → σ) (A : Bool → Finset κ → σ) : ∀ᶠ v in gen C u,
    (StablePair r r' π Δ (fun b J => v (a b J)) fun b J => v (A b J)) → StablePair r r' π Δ (fun b J => u (a b J)) fun b J => u (A b J) := by
  refine (Eqns.transfer (Q := fun k _ u (v : Bool × ι × ι ⊕ Bool × κ × κ → k) =>
    letI g : Pair ι k := fun b => .of fun i j => v (.inl (b, i, j)); letI G : Pair κ k := fun b => .of fun i j => v (.inr (b, i, j))
    (diff g).rank ≤ r ∧ (diff G).rank ≤ r' ∧ ∀ b, (∀ i q, ∑ j with π j = q, G b i j = g b (π i) q) ∧ (∀ (δ : Δ) i j, G b (δ.1 i) (δ.1 j) = G b i j) ∧
      (∀ J, u (a b J) = u (a b ∅) * pminor (g b) J) ∧ ∀ J, u (A b J) = u (A b ∅) * pminor (G b) J)
    (.and (.rank _ _) (.and (.rank _ _) (.all fun b => .and (.all fun i => .all fun q => ?_) (.and (.all fun δ => .all fun i => .all fun j => ?_)
      (.and (.minors (fun J => Sum.inl (a b J)) _) (.minors (fun J => Sum.inl (A b J)) _)))))) u).mono ?_
  · exact .eq (∑ j with π j = q, X (.inr (.inr (b, i, j)))) (X (.inr (.inl (b, π i, q)))) (by simp)
  · exact .eq (X (.inr (.inr (b, δ.1 i, δ.1 j)))) (X (.inr (.inr (b, i, j)))) (by simp)
  rintro v e ⟨g, G, x, y, h⟩
  obtain ⟨w, x, y, h⟩ := e.1 ⟨Sum.elim (fun k => g k.1 k.2.1 k.2.2) fun k => G k.1 k.2.1 k.2.2, x, y,
    fun b => ⟨(h b).1, fun δ => congrFun₂ ((h b).2.1 δ δ.2), (h b).2.2⟩⟩
  exact ⟨_, _, x, y, fun b => ⟨(h b).1, fun δ m => Matrix.ext ((h b).2.1 ⟨δ, m⟩), (h b).2.2⟩⟩

end ArtinSoluble.L.Purity₂.Tr
