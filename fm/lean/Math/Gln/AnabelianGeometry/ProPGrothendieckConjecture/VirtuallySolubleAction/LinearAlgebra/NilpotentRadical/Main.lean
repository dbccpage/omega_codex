import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.NilpotentRadical.TraceVanishing

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Submodule Module Matrix Pointwise PowerSeries
theorem card_weights_le_rank_pow (s2 : S2) {C Ω : Type} [Field C] [CharZero C] [Field Ω] {r k n : ℕ} (ι : C⟦X⟧ →+* Ω) {T : Set (Matrix (Fin r) (Fin r) C⟦X⟧)} {J : Submodule Ω (Matrix (Fin r) (Fin r) Ω)} {J₀ : Submodule C (Matrix (Fin r) (Fin r) C)} {E E'} {e f h : Matrix (Fin r) (Fin r) C} {w : Fin r → ℤ}
    (m1 : grS ι T * grS ι T ≤ grS ι T) (j1 : ∀ x, x ∈ J ↔ x ∈ grS ι T ∧ ∀ a ∈ grS ι T, (x * a).trace = 0) (z1 : J ^ n * ⊤ = ⊥)
    (k1 : ∀ x, (∀ a ∈ grS ι T, x * a - a * x ∈ grS ι T) → x ∈ grT J 0 ∧ ∀ a ∈ grS ι T, x * a - a * x ∈ J ∧ (IsNilpotent x → (x * a).trace = 0))
    (m0 : grS constantCoeff T * grS constantCoeff T ≤ grS constantCoeff T) (j0 : ∀ x, x ∈ J₀ ↔ x ∈ grS constantCoeff T ∧ ∀ a ∈ grS constantCoeff T, (x * a).trace = 0)
    (k0 : ∀ x, (∀ a ∈ grS constantCoeff T, x * a - a * x ∈ grS constantCoeff T) → x ∈ grT J₀ 0 ∧ ∀ a ∈ grS constantCoeff T, x * a - a * x ∈ J₀ ∧ (IsNilpotent x → (x * a).trace = 0))
    (d1 : finrank Ω (grS ι T) = finrank C (grS constantCoeff T)) (d2 : finrank Ω J = finrank C J₀) (d3 : ∀ i, finrank Ω (J ^ i * ⊤ : Submodule _ _) = finrank C (J₀ ^ i * ⊤ : Submodule _ _))
    (nE : ∀ a ∈ grS ι T, ι.mapMatrix E * a - a * ι.mapMatrix E ∈ grS ι T) (aE : E' - ι.mapMatrix E ∈ grS ι T) (nE' : IsNilpotent E') (ee : e = constantCoeff.mapMatrix E) (eh : h = e * f - f * e)
    (nf : ∀ a ∈ grS constantCoeff T, f * a - a * f ∈ grS constantCoeff T) (he : h * e - e * h - 2 • e ∈ grS constantCoeff T) (hf : h * f - f * h + 2 • f ∈ grS constantCoeff T)
    (ch : h.charpoly = ∏ i, (Polynomial.X - Polynomial.C (w i : C))) : Nat.card {i | w i < -k} + Nat.card {i | k ≤ w i} ≤ (E' ^ k).rank := by
  have ne := gr_ne ι ee d1 nE
  obtain ⟨m, u, mu, un, ds⟩ := exists_isUnit_det_trace_finrank_le j0
  obtain ⟨g1, t1⟩ := gr_gm (J := J) ι un mu (fun x => (j1 x).1) (by rw [d1, d2]; exact ds)
  obtain ⟨g0, t0⟩ := gr_gm (J := J₀) (constantCoeff (R := C)) un mu (fun x => (j0 x).1) ds
  obtain ⟨Y, y1, y2⟩ := exists_sub_mem_span_trace_orthogonal un E
  replace y1 := span_le.2 (Set.range_subset_iff.2 mu) y1
  have a1 : ι.mapMatrix Y - ι.mapMatrix E ∈ grS ι T := by simpa only [map_sub, neg_sub] using neg_mem (mapMatrix_mem_of_mem_span ι y1)
  have a0 : constantCoeff.mapMatrix Y - e ∈ grS constantCoeff T := by simpa only [map_sub, neg_sub, ← ee] using neg_mem (mapMatrix_mem_of_mem_span constantCoeff y1)
  have b1 : E' - ι.mapMatrix Y ∈ J := g1.ge ⟨sub_sub_sub_cancel_right E' _ (ι.mapMatrix E) ▸ sub_mem aE a1, funext fun j => show ((E' - ι.mapMatrix Y) * ι.mapMatrix (u j)).trace = 0 by
    rw [sub_mul, trace_sub, trace_mapMatrix_mul_eq_map_trace, y2, map_zero, ((k1 _ (commutator_mem_of_sub_mem m1 nE aE)).2 _ (mapMatrix_mem_of_mem_span ι (mu j))).2 nE', sub_zero]⟩
  have nh : ∀ a ∈ grS constantCoeff T, h * a - a * h ∈ grS constantCoeff T := fun a o => by
    convert sub_mem (ne _ (nf a o)) (nf _ (ne a o)) using 1; rw [eh]; noncomm_ring
  have z0 : J₀ ^ n * ⊤ = ⊥ := finrank_eq_zero.1 (by rw [← d3, z1, finrank_bot])
  have y0 : ∀ j, (constantCoeff.mapMatrix Y * constantCoeff.mapMatrix (u j)).trace = 0 := fun j => by rw [trace_mapMatrix_mul_eq_map_trace, y2, map_zero]
  obtain ⟨y, ey⟩ : ∃ y, y = constantCoeff.mapMatrix Y := ⟨_, rfl⟩
  rw [← ey] at a0 y0
  have ny := commutator_mem_of_sub_mem m0 ne a0
  have a2 : h * y - y * h - 2 • y ∈ grS constantCoeff T := by convert sub_mem (add_mem he (nh _ a0)) (nsmul_mem a0 2) using 1; noncomm_ring
  have b0 : h * y - y * h - 2 • y ∈ J₀ := g0.ge ⟨a2, funext fun j => gr_b0 z0 (k0 h nh).1 ((k0 y ny).2 _ (mapMatrix_mem_of_mem_span _ (mu j))).1 (y0 j)⟩
  exact gr_fin s2 d3 z0 (k1 _ (commutator_mem_of_sub_mem m1 nE aE)).1 (k1 _ (commutator_mem_of_sub_mem m1 nE a1)).1 b1 k0 ny nf (fun x o => commutator_mem_of_sub_mem m0 nf (by simpa using o)) nh a0 eh b0 hf (fun i => by rw [ey, t0, t1, map_mulLeft_sup_pow_succ_mul_top_eq, map_mulLeft_sup_pow_succ_mul_top_eq]; exact gr_sc ι _) ch
theorem gr_of (s2 : S2) : NilpotentLiftRankLowerBound := by
  intro C Ω Γ _ _ _ _ ι r ρ E E' e f h w A A₀ k _ nl eA eA₀ dd nE aE nE' ee eh nf he hf ch
  have := (RingHom.charZero_iff (ι.comp PowerSeries.C).injective).1 ‹_›
  have st := fun (L : Type) [Field L] [CharZero L] (φ : C⟦X⟧ →+* L) => @gr_st L _ Γ _ _ _ _ _ (φ.mapMatrix.toMonoidHom.comp ρ) fun g m => by have := (nl g m).map φ.mapMatrix; rw [map_sub, map_one] at this; exact this
  obtain ⟨m1, j1, ⟨n, z1⟩, k1⟩ := st Ω ι eA rfl
  obtain ⟨m0, j0, -, k0⟩ := st C constantCoeff eA₀ rfl
  obtain ⟨d1, d2, d3⟩ : finrank Ω A = finrank C A₀ ∧ finrank Ω (span Ω {a ∈ A | IsNilpotent a}) = finrank C (span C {a ∈ A₀ | IsNilpotent a}) ∧
      ∀ i, finrank Ω (span Ω {a ∈ A | IsNilpotent a} ^ i * ⊤ : Submodule _ _) = finrank C (span C {a ∈ A₀ | IsNilpotent a} ^ i * ⊤ : Submodule _ _) := by
    subst eA eA₀; exact ⟨congrArg (·.1) dd, congrArg (·.2.1) dd, congrFun (congrArg (·.2.2) dd)⟩
  clear dd
  generalize span Ω {a ∈ A | IsNilpotent a} = J at *
  generalize span C {a ∈ A₀ | IsNilpotent a} = J₀ at *
  obtain rfl : A = grS ι (Set.range ρ) := by rw [eA, grS, ← Set.range_comp]; rfl
  obtain rfl : A₀ = grS constantCoeff (Set.range ρ) := by rw [eA₀, grS, ← Set.range_comp]; rfl
  exact card_weights_le_rank_pow s2 ι m1 j1 z1 k1 m0 j0 k0 d1 d2 d3 nE aE nE' ee eh nf he hf ch
end ProPGrothendieck.VirtuallySolubleAction
