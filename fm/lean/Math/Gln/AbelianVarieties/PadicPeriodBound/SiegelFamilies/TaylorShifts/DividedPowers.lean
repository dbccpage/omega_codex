import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rows

open Finset.HasAntidiagonal
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.N
section
variable {M M' : Type} {r : ℕ} {d : Fin r → M → M}
theorem mon_mem (P : M → Prop) (h : ∀ s x, P x → P (d s x)) (a) {x} (hx : P x) : P (mon d a x) := by
  unfold mon
  induction List.finRange r with
  | nil => exact hx
  | cons s l ih => exact Function.Iterate.rec P ih (h s) _
theorem fold_map {d' : Fin r → M' → M'} (f : M → M') (h : ∀ s x, f (d s x) = d' s (f x)) (a : Fin r → ℕ) (x) (l : List (Fin r)) :
    f (l.foldr (fun s => (d s)^[a s]) x) = l.foldr (fun s => (d' s)^[a s]) (f x) := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [List.foldr_cons, List.foldr_cons, ← ih]; exact (Function.Semiconj.iterate_right (h s) _) _
theorem mon_map {d' : Fin r → M' → M'} (f : M → M') (h : ∀ s x, f (d s x) = d' s (f x)) (a x) : f (mon d a x) = mon d' a (f x) :=
  fold_map f h a x _
theorem mon_zero (x) : mon d 0 x = x := by
  unfold mon
  induction List.finRange r with
  | nil => rfl
  | cons s l ih => exact ih
theorem mon_succ (h : ∀ s t x, d s (d t x) = d t (d s x)) (a s x) : mon d (a + Pi.single s 1) x = mon d a (d s x) := by
  have : ∀ l : List (Fin r), l.Nodup → l.foldr (fun t => (d t)^[(a + Pi.single s 1 : Fin r → ℕ) t]) x =
      l.foldr (fun t => (d t)^[a t]) (if s ∈ l then d s x else x) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.nodup_cons] at hl
      rw [List.foldr_cons, List.foldr_cons, ih hl.2]
      by_cases e : s = t
      · subst e
        simp only [Pi.add_apply, Pi.single_eq_same, hl.1, if_false, List.mem_cons_self, if_true, Function.iterate_succ_apply]
        rw [fold_map (d s) (fun t x => h s t x)]
      · simp [e, Pi.single_eq_of_ne' e]
  simpa [mon] using this _ (List.nodup_finRange r)
theorem split {a : Fin r → ℕ} {s} (h : a s ≠ 0) : ∃ a' : Fin r → ℕ, a = a' + Pi.single s 1 := by
  refine ⟨a - Pi.single s 1, funext fun t => ?_⟩
  by_cases e : t = s
  · subst e; simp; omega
  · simp [e]
theorem sum_succ (a : Fin r → ℕ) (s) : ∑ t, (a + Pi.single s 1 : Fin r → ℕ) t = ∑ t, a t + 1 := by
  simp [Finset.sum_add_distrib]
theorem ind (P : (Fin r → ℕ) → Prop) (h0 : P 0) (h1 : ∀ a s, P a → P (a + Pi.single s 1)) (a) : P a := by
  generalize e : ∑ t, a t = k
  induction k generalizing a with
  | zero => rwa [show a = 0 from funext fun s => Finset.sum_eq_zero_iff.1 e s (Finset.mem_univ s)]
  | succ k ih =>
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := a) (by omega)
    obtain ⟨a, rfl⟩ := split hs
    exact h1 _ _ (ih a (by rw [sum_succ] at e; omega))
theorem mon_add (h : ∀ s t x, d s (d t x) = d t (d s x)) (a b x) : mon d (a + b) x = mon d a (mon d b x) := by
  induction b using ind generalizing x with
  | h0 => rw [add_zero, mon_zero]
  | h1 b s ih => rw [← add_assoc, mon_succ h, mon_succ h, ih]
theorem mon_kill [Zero M] (h : ∀ s t x, d s (d t x) = d t (d s x)) (h0 : ∀ s, d s 0 = 0) {a : Fin r → ℕ} {s x} (ha : a s ≠ 0) (hx : d s x = 0) :
    mon d a x = 0 := by
  obtain ⟨a, rfl⟩ := split ha
  rw [mon_succ h, hx]
  exact mon_mem (· = 0) (fun s x e => by rw [e, h0]) _ rfl
end

def monH {A : Type} [CommRing A] {r} (d : Fin r → Derivation ℤ A A) (a : Fin r → ℕ) : A →+ A :=
  AddMonoidHom.mk' (mon (fun s => d s) a) fun x y => by
    have h := fun (f : A × A → A) h => mon_map (d := fun s (p : A × A) => (d s p.1, d s p.2)) (d' := fun s => d s) f h a (x, y)
    rw [← h (fun p => p.1 + p.2) (by simp), ← h Prod.fst (by simp), ← h Prod.snd (by simp)]

section
open MvPowerSeries
variable {A K : Type} [CommRing A] [Field K] [CharZero K] [Algebra K A] {r : ℕ}
include K in
theorem eq_zero_of_mul_natCast_eq_zero {k : ℕ} (hk : k ≠ 0) {x : A} (h : x * k = 0) : x = 0 := by
  rw [← map_natCast (algebraMap K A), mul_comm, ← Algebra.smul_def] at h
  exact (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 hk)).1 h
include K in
theorem ode (S : Set (MvPowerSeries (Fin r) A)) (h0 : ∀ f ∈ S, coeff 0 f = 0)
    (h1 : ∀ f ∈ S, ∀ s, pderiv (R := A) s f ∈ Submodule.span A S) {f} (hf : f ∈ S) : f = 0 := by
  have : ∀ (a : Fin r → ℕ) (c : Fin r →₀ ℕ), ⇑c = a → ∀ f ∈ S, coeff c f = 0 := by
    intro a
    induction a using ind with
    | h0 => intro c hc; rwa [show c = 0 from Finsupp.coe_eq_zero.1 hc]
    | h1 a s ih =>
      intro c hc f hf
      obtain ⟨a, rfl⟩ := Finsupp.equivFunOnFinite.surjective a
      obtain rfl : c = a + Finsupp.single s 1 := DFunLike.coe_injective (by
        rw [hc, Finsupp.coe_add, Finsupp.single_eq_pi_single]; rfl)
      have h2 : coeff a (pderiv (R := A) s f) = 0 :=
        (Submodule.span_le (p := LinearMap.ker (coeff a))).2 (ih a rfl) (h1 f hf s)
      rw [coeff_pderiv] at h2
      exact eq_zero_of_mul_natCast_eq_zero (K := K) (Nat.succ_ne_zero (a s)) (by simpa using h2)
  exact MvPowerSeries.ext fun c => by simpa using this _ c rfl f hf
def ser (f : (Fin r → ℕ) → A) : MvPowerSeries (Fin r) A := fun c => f c
theorem ser_coeff (f : (Fin r → ℕ) → A) (c) : coeff c (ser f) = f c := rfl
theorem pderiv_series_of_recurrence {f f' : (Fin r → ℕ) → A} {s} {t : A} (h : ∀ a, f (a + Pi.single s 1) * (a s + 1) = t * f' a) :
    pderiv (R := A) s (ser f) = t • ser f' := by
  ext c
  rw [coeff_pderiv, map_smul, ser_coeff, ser_coeff, Finsupp.coe_add, Finsupp.single_eq_pi_single, h, smul_eq_mul]
theorem ser_mul {f f' h : (Fin r → ℕ) → A} (e : ser h - ser f * ser f' = 0) (c : Fin r →₀ ℕ) :
    h c = ∑ p ∈ antidiagonal c, f p.1 * f' p.2 := by
  have := congrArg (coeff c) (sub_eq_zero.1 e)
  rwa [coeff_mul] at this
end

theorem hs_anti {A : Type} [NormedCommRing A] {r} {f : (Fin r → ℕ) × (Fin r → ℕ) → A} {h : (Fin r → ℕ) → A} {y} (hf : HasSum f y)
    (e : ∀ c : Fin r →₀ ℕ, h c = ∑ p ∈ antidiagonal c, f (p.1, p.2)) : HasSum h y := by
  rw [← (Finsupp.equivFunOnFinite.prodCongr Finsupp.equivFunOnFinite).hasSum_iff, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff] at hf
  rw [← Finsupp.equivFunOnFinite.hasSum_iff]
  refine hf.sigma fun c => ?_
  have := e c
  rw [← Finset.sum_coe_sort] at this
  exact (show _ = (h ∘ Finsupp.equivFunOnFinite) c from this.symm) ▸ hasSum_fintype _
theorem summable_on_prod_of_summable {B α β : Type} [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B] {u : α → B} {v : β → B} (hu : Summable u) (hv : Summable v) :
    Summable fun p : α × β => u p.1 * v p.2 := by
  letI : NonarchimedeanRing B :=
    { (inferInstance : IsTopologicalRing B) with
      is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  exact hu.mul_of_nonarchimedean hv

end MumfordTateTateForms.LG.LevelRing.N
