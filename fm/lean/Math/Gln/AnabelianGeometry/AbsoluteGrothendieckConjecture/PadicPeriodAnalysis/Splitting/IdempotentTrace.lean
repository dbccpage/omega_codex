import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open MvPowerSeries

noncomputable section

theorem idem_free {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (f : (Fin n → R) →ₗ[R] (Fin n → R)) (hf : f ∘ₗ f = f) :
    Module.Free R (LinearMap.range f) ∧ Module.Finite R (LinearMap.range f) ∧
      Module.Free R (LinearMap.ker f) ∧ Module.Finite R (LinearMap.ker f) := by
  have hfix : ∀ v, f (f v) = f v := fun v => congrArg (fun h => h v) hf
  have H1 : f.rangeRestrict.comp (LinearMap.range f).subtype = LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    obtain ⟨y, v, rfl⟩ := x
    exact hfix v
  have hP1 : Module.Projective R (LinearMap.range f) :=
    Module.Projective.of_split (LinearMap.range f).subtype f.rangeRestrict H1
  have hF1 : Module.Finite R (LinearMap.range f) := inferInstance
  have hFr1 : Module.Free R (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  let s : (Fin n → R) →ₗ[R] LinearMap.ker f :=
    (LinearMap.id - f).codRestrict (LinearMap.ker f) (fun v => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hfix, sub_self])
  have H2 : s.comp (LinearMap.ker f).subtype = LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    obtain ⟨y, hy⟩ := x
    show y - f y = y
    rw [LinearMap.mem_ker.1 hy, sub_zero]
  have hP2 : Module.Projective R (LinearMap.ker f) :=
    Module.Projective.of_split (LinearMap.ker f).subtype s H2
  have hsurj : Function.Surjective s := fun x =>
    ⟨x, by have := congrArg (fun h => h x) H2; simpa using this⟩
  have hF2 : Module.Finite R (LinearMap.ker f) := Module.Finite.of_surjective s hsurj
  have hFr2 : Module.Free R (LinearMap.ker f) := Module.free_of_flat_of_isLocalRing
  exact ⟨hFr1, hF1, hFr2, hF2⟩

theorem idem_trace_nat {K : Type*} [Field K] [CharZero K] {g n : ℕ}
    (E : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) K)) (hE : E * E = E) :
    ∃ k : ℕ, E.trace = (k : MvPowerSeries (Fin g) K) ∧ (k = 0 → E = 0) := by
  set f := Matrix.toLin' E with hfdef
  have hf : f ∘ₗ f = f := by rw [hfdef, ← Matrix.toLin'_mul, hE]
  obtain ⟨h1, h2, h3, h4⟩ := idem_free f hf
  have hidem : IsIdempotentElem f := hf
  have hproj := (LinearMap.isProj_range_iff_isIdempotentElem f).2 hidem
  have htr := hproj.trace
  refine ⟨Module.finrank (MvPowerSeries (Fin g) K) (LinearMap.range f), ?_, fun hk => ?_⟩
  · rw [← htr, hfdef, Matrix.trace_toLin'_eq]
  · have hsub := (Module.finrank_eq_zero_iff_of_free _ _).1 hk
    have hbot : LinearMap.range f = ⊥ := (Submodule.subsingleton_iff_eq_bot).1 hsub
    have hf0 : f = 0 := LinearMap.range_eq_bot.1 hbot
    exact Matrix.toLin'.injective (by rw [← hfdef, hf0, map_zero])

theorem trace_eq_of_mul_eq_of_mul_eq {R : Type*} [CommRing R] {n : ℕ} {E E' : Matrix (Fin n) (Fin n) R}
    (h1 : E * E' = E') (h2 : E' * E = E) : E.trace = E'.trace := by
  rw [← h1, Matrix.trace_mul_comm, h2]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
