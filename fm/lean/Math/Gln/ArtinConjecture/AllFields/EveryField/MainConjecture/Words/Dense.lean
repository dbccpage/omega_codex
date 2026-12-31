import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Words.Vanishing
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Words.Group
noncomputable section
namespace ArtinAllFields.EF.MC.TriangularWords
open IsLocalRing MvPowerSeries Matrix
variable {V R S k : Type} {N : ℕ} [CommRing R] [CommRing S]

variable (V N) in
abbrev WordIndex₂ : Type := V × {e : Fin N × Fin N // e.1 ≤ e.2}

def co (x : V → Matrix (Fin N) (Fin N) R) (e : WordIndex₂ V N) : R := (x e.1 - 1) e.2.1.1 e.2.1.2

def mp (g : R →+* S) : (V → Matrix (Fin N) (Fin N) R) →+* V → Matrix (Fin N) (Fin N) S := g.mapMatrix.compLeft V

@[simp] theorem mp_apply (g : R →+* S) (x : V → Matrix (Fin N) (Fin N) R) (v) : mp g x v = (x v).map g := rfl

theorem co_mp (g : R →+* S) (x : V → Matrix (Fin N) (Fin N) R) : co (mp g x) = fun e => g (co x e) := by ext; simp [co, one_apply]

variable [Finite V] [DecidableEq V]

theorem mp_single (g : R →+* S) (v : V) (x : Matrix (Fin N) (Fin N) R) : mp g (Pi.mulSingle v x) = Pi.mulSingle v (x.map g) := by
  ext1 w; by_cases h : w = v <;> simp [h]

theorem dense (p : ℕ) [Fact p.Prime] [CharP R p] [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [IsDomain R]
    {x : WordIndex₂ V N → R} (hx : ∀ i, x i ∈ maximalIdeal R) (kron : ∀ f, (∀ j : ℕ, Van f fun i => x i ^ p ^ j) → f = 0) {π : R} (hπ : π ∈ maximalIdeal R) (π0 : WordIndex₂ V N → π ≠ 0)
    (Γ : Submonoid (V → Matrix (Fin N) (Fin N) R)) (hd : ∀ v : V, Pi.mulSingle v (diagonal fun i => 1 + x (v, ⟨(i, i), le_rfl⟩)) ∈ Γ) (hu : ∀ v : V, Pi.mulSingle v (uni π N) ∈ Γ)
    {f} (h : ∀ a ∈ Γ, Van f (co a)) : f = 0 := by
  let H : Submonoid (V → Matrix (Fin N) (Fin N) R) := ⟨⟨{g | ∀ b, (∀ a ∈ Γ, Van f (co (a * b))) → ∀ a ∈ Γ, Van f (co (a * (g * b)))},
    fun {g g'} x y b hb => by rw [mul_assoc]; exact x _ (y b hb)⟩, fun b hb => by rwa [one_mul]⟩
  have le : Γ ≤ H := fun g hg b hb a ha => mul_assoc a g b ▸ hb _ (mul_mem ha hg)
  have diag (v : V) (d : Fin N → R) (t) (ht : t ∈ maximalIdeal R) : Pi.mulSingle v (1 + t • diagonal d) ∈ H := fun b hb a ha => by
    have c (y : WordIndex₂ V N → R) (a : V → Matrix (Fin N) (Fin N) R) : mp (MvPolynomial.eval y) (mp MvPolynomial.C a) = a := by ext; simp
    have := Van.poly (fun j i => Ideal.pow_mem_of_mem _ (hx i) (p ^ j) (NeZero.pos _)) kron (f := f) (t := fun e => t * d e.2.1.1)
      (co (mp MvPolynomial.C a * (Pi.mulSingle v (diagonal fun i => 1 + MvPolynomial.X (v, ⟨(i, i), le_rfl⟩)) * mp MvPolynomial.C b)))
    simp only [← co_mp, _root_.map_mul, c, mp_single, diagonal_map (_root_.map_zero _), _root_.map_add, _root_.map_one, MvPolynomial.eval_X] at this
    rw [← diagonal_smul, ← diagonal_one, diagonal_add]
    refine this (fun j => le ?_ b hb a ha) fun _ => Ideal.mul_mem_right _ _ ht
    have := pow_mem (hd v) (p ^ j)
    rw [← Pi.mulSingle_pow, diagonal_pow] at this
    simpa only [Pi.pow_def, add_pow_char_pow, one_pow] using this
  have all (t : WordIndex₂ V N → R) : Van f fun e => π ^ 4 * t e := by
    have : (fun v => 1 + ∑ e : {e : Fin N × Fin N // e.1 ≤ e.2}, single e.1.1 e.1.2 (π ^ 4 * t (v, e))) ∈ H := by
      clear_value H
      refine Submonoid.pi_mem_of_mulSingle_mem _ fun v => ?_
      obtain ⟨G, hG⟩ : ∃ G : Submonoid (Matrix (Fin N) (Fin N) R), ∀ m, m ∈ G ↔ Pi.mulSingle v m ∈ H := ⟨H.comap (MonoidHom.mulSingle (fun _ : V => Matrix (Fin N) (Fin N) R) v), fun _ => .rfl⟩
      exact (hG _).1 (tri_mem _ (fun e => single_mem hπ p ((hG _).2 (le (hu v))) (fun d t ht => (hG _).2 (diag v d t ht)) e.2 _) _)
    convert this 1 (by simpa using h) 1 (one_mem _) with e
    simp [co, Matrix.sum_apply, single_apply, ← Prod.ext_iff, ← Subtype.ext_iff]
  have := kron (rescale (fun _ => π ^ 4) f) fun j => ⟨fun i => Ideal.pow_mem_of_mem _ (hx i) (p ^ j) (NeZero.pos _), fun φ hC hX =>
    (all fun i => x i ^ p ^ j).2 (φ.comp (rescale _)) (fun r => by rw [RingHom.comp_apply, rescale_eq_subst, subst_C, hC])
      fun i => by rw [RingHom.comp_apply, rescale_eq_subst, subst_X (.smul_X _), Pi.smul_apply', smul_eq_C_mul, _root_.map_mul, hC, hX]⟩
  exact MvPowerSeries.ext fun d => (mul_eq_zero.1 ((coeff_rescale ..).symm.trans (congrArg (coeff d) this))).resolve_left (Finset.prod_ne_zero_iff.2 fun i _ => by simp [π0 i])

end ArtinAllFields.EF.MC.TriangularWords
