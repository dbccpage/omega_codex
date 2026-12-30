import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.ExpansionLemmas
import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.CocycleValues
namespace ArtinSoluble.GenPos
open Expansion
open scoped symmDiff
variable {κ ι : Type} [Field κ] [DecidableEq ι]

def cross (Δ : Finset ι → κ) (J : Finset ι) (w o : ι) : κ := Δ (J ∆ {w}) * Δ (J ∆ {o}) - Δ J * Δ (J ∆ {w, o})

theorem cross_map {σ : Type} [DecidableEq σ] (e : σ ↪ ι) (Δ : Finset ι → κ) (J : Finset σ) (w o : σ) :
    cross Δ (J.map e) (e w) (e o) = cross (fun X => Δ (X.map e)) J w o := by
  simp [cross, Finset.map_eq_image, Finset.image_symmDiff _ _ e.injective]

section
open MvPolynomial
variable [Fintype ι]

def Indep (a : MvPolynomial (ι ⊕ ι) κ) (w : ι) : Prop :=
  ∀ x y : ι ⊕ ι → κ, (∀ s, s.elim id id ≠ w → x s = y s) → eval x a = eval y a

theorem indep_or {Δ : Finset ι → κ} {a b : MvPolynomial (ι ⊕ ι) κ}
    (h : form (fun J => C (Δ J)) (X ∘ Sum.inl) (X ∘ Sum.inr) = a * b) (h0 : a * b ≠ 0) (w : ι) :
    Indep a w ∨ Indep b w := by
  let t : ι → Polynomial (MvPolynomial (ι ⊕ ι) κ) := fun i => if i = w then Polynomial.X else 1
  let φ := eval₂Hom (Polynomial.C.comp C) fun s : ι ⊕ ι => Polynomial.C (X s) * t (s.elim id id)
  have e : φ a * φ b = Polynomial.C (a * b) * Polynomial.X := by
    rw [← map_mul, ← h]
    simp only [form, mono, map_sum, map_mul, map_prod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [show Polynomial.X = ∏ i, t i by simp [t], ← Finset.prod_mul_prod_compl J]
    simp [φ, Finset.prod_mul_distrib]; ring
  have key : ∀ c, (φ c).natDegree = 0 → Indep c w := fun c hc x y hxy => by
    have ev : ∀ (x : ι ⊕ ι → κ) (r : κ),
        eval (fun s => x s * if s.elim id id = w then r else 1) c = eval x ((φ c).coeff 0) := fun x r => by
      rw [show eval (fun s => x s * if s.elim id id = w then r else 1) = (Polynomial.eval₂RingHom (eval x) r).comp φ from
        ringHom_ext (by simp [φ]) fun s => by by_cases hs : s.elim id id = w <;> simp [φ, t, hs],
        RingHom.comp_apply, Polynomial.eq_C_of_natDegree_eq_zero hc]
      simp
    have := fun x => (ev x 1).trans (ev x 0).symm
    simp only [ite_self, mul_one] at this
    rw [this x, this y]
    congr 2; ext s
    by_cases hs : s.elim id id = w <;> simp [hs, hxy]
  have hne := mul_ne_zero_iff.1 (e ▸ mul_ne_zero (Polynomial.C_ne_zero.2 h0) Polynomial.X_ne_zero)
  have := Polynomial.natDegree_mul hne.1 hne.2
  rw [e, Polynomial.natDegree_C_mul_X _ h0] at this
  exact Or.imp (key a) (key b) (by omega)

theorem irreducible_form [Infinite κ] {Δ : Finset ι → κ} {J : Finset ι} (hJ : Δ J ≠ 0) (o : ι)
    (h : ∀ w ≠ o, cross Δ J w o ≠ 0) :
    Irreducible (form (fun J => (C (Δ J) : MvPolynomial (ι ⊕ ι) κ)) (X ∘ Sum.inl) (X ∘ Sum.inr)) := by
  have ev : ∀ x : ι ⊕ ι → κ, eval x (form (fun J => C (Δ J)) (X ∘ Sum.inl) (X ∘ Sum.inr)) =
      form Δ (x ∘ Sum.inl) (x ∘ Sum.inr) := by simp [form, mono]
  refine ⟨fun hu => (hu.map (eval 0)).ne_zero ?_, fun a b e => ?_⟩
  · have : Nonempty ι := ⟨o⟩
    rw [ev]; simp only [form, mono, Function.comp, Pi.zero_apply, Finset.prod_mul_prod_compl]; simp
  let pt : Finset ι → ι ⊕ ι → κ := fun I => Sum.elim (fun i => if i ∈ I then 1 else 0) fun i => if i ∈ I then 0 else 1
  have hΔ : ∀ I, Δ I = eval (pt I) (a * b) := fun I => by rw [← e, ev]; exact (form_indicator Δ I).symm
  have hor := indep_or e fun h0 => hJ (by rw [hΔ, h0, map_zero])
  have key : ∀ a b, (∀ I, Δ I = eval (pt I) (a * b)) → (∀ w, Indep a w ∨ Indep b w) → Indep a o → IsUnit a := by
    intro a b hΔ hor ho
    have hpt : ∀ c w, Indep c w → ∀ I I', (∀ i ≠ w, i ∈ I ↔ i ∈ I') → eval (pt I) c = eval (pt I') c :=
      fun c w hc I I' h => hc _ _ (by rintro (i | i) hi <;> simp [pt, h i hi])
    have hall : ∀ w, Indep a w := fun w => (eq_or_ne w o).elim (· ▸ ho) fun hw => (hor w).resolve_right fun hb => h w hw (by
      simp only [cross, hΔ, map_mul]
      rw [hpt a o ho (J ∆ {o}) J, hpt a o ho (J ∆ {w, o}) (J ∆ {w}), hpt b w hb (J ∆ {w}) J, hpt b w hb (J ∆ {w, o}) (J ∆ {o})]
      · ring
      all_goals intro i hi; simp [Finset.mem_symmDiff, hi])
    have hc : a = C (eval 0 a) := MvPolynomial.funext fun x => by
      have : ∀ I : Finset ι, eval (fun s => if s.elim id id ∈ I then x s else 0) a = eval 0 a := fun I => by
        induction I using Finset.induction_on with
        | empty => simp
        | insert w I _ ih => exact (hall w _ _ fun s hs => by simp [hs]).trans ih
      simpa using this Finset.univ
    rw [hc]
    exact (Ne.isUnit fun h0 => hJ (by rw [hΔ, hc, h0]; simp)).map C
  exact (hor o).imp (key a b hΔ hor) (key b a (mul_comm a b ▸ hΔ) fun w => (hor w).symm)
end

variable {G : Type} [Group G] {H : Subgroup G} {F F' : G → κ}

def IsPoly (H : Subgroup G) (F : G → κ) : Prop := ∀ δ ∈ H, ∀ g, ∃ P : Polynomial κ, ∀ t : ℕ, F (δ ^ t * g) = P.eval ↑t

theorem IsPoly.mul (h : IsPoly H F) (h' : IsPoly H F') : IsPoly H fun g => F g * F' g := fun δ hδ g =>
  let ⟨P, hP⟩ := h δ hδ g; let ⟨Q, hQ⟩ := h' δ hδ g; ⟨P * Q, by simp [hP, hQ]⟩
theorem IsPoly.sub (h : IsPoly H F) (h' : IsPoly H F') : IsPoly H fun g => F g - F' g := fun δ hδ g =>
  let ⟨P, hP⟩ := h δ hδ g; let ⟨Q, hQ⟩ := h' δ hδ g; ⟨P - Q, by simp [hP, hQ]⟩
theorem IsPoly.of_add (h : ∀ δ ∈ H, ∀ g, F (δ * g) = F δ + F g) : IsPoly H F := fun δ hδ g =>
  ⟨.C (F δ) * .X + .C (F g), fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', mul_assoc, h δ hδ, ih]; simp; ring⟩

variable (κ) in
def generic [CharZero κ] (H : Subgroup G) : Filter G where
  sets := {s | ∃ F : G → κ, IsPoly H F ∧ (∃ γ ∈ H, F γ ≠ 0) ∧ ∀ γ, F γ ≠ 0 → γ ∈ s}
  univ_sets := ⟨1, fun _ _ _ => ⟨1, by simp⟩, ⟨1, one_mem _, one_ne_zero⟩, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨F, a, b, c⟩ h => ⟨F, a, b, fun γ hγ => h (c γ hγ)⟩
  inter_sets := by
    rintro s s' ⟨F, a, ⟨γ, hγ, b⟩, c⟩ ⟨F', a', ⟨γ', hγ', b'⟩, c'⟩
    refine ⟨_, a.mul a', ?_, fun g hg => ⟨c g (left_ne_zero_of_mul hg), c' g (right_ne_zero_of_mul hg)⟩⟩
    have hδ := mul_mem hγ' (inv_mem hγ)
    obtain ⟨P, hP⟩ := a _ hδ γ
    obtain ⟨Q, hQ⟩ := a' _ hδ γ
    by_contra! h
    refine mul_ne_zero (a := P) (b := Q) (fun e => b (by simpa [e] using hP 0)) (fun e => b' (by simpa [e] using hQ 1))
      (Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem Nat.cast_injective fun t => ?_))
    simpa [hP, hQ] using h _ (mul_mem (pow_mem hδ t) hγ)

theorem IsPoly.eventually [CharZero κ] (h : IsPoly H F) (h0 : ∃ γ ∈ H, F γ ≠ 0) : ∀ᶠ γ in generic κ H, F γ ≠ 0 :=
  ⟨F, h, h0, fun _ => id⟩

theorem exists_of_generic [CharZero κ] {P : G → Prop} (h : ∀ᶠ γ in generic κ H, P γ) : ∃ γ ∈ H, P γ :=
  let ⟨_, _, ⟨γ, hγ, b⟩, c⟩ := h; ⟨γ, hγ, c γ b⟩

end ArtinSoluble.GenPos
