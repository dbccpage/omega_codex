import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.IdealGenerator
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.SchurNormalForm
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision
open Matrix IsLocalRing ConeAux
variable {Λ D U A X n : Type} [CommRing Λ] [CommRing D] [CommRing A] [CommRing X] [Fintype n] [DecidableEq n] {S : Eis Λ U} {r h m : ℕ}
  {y ℓ : Fin h → Λ} {Z : Set U} {σ : U} {B B' : Matrix n n Λ} {ψ : Λ →+* D} {φ : A →+* X} {𝔶 𝔤 : Ideal Λ} {γ γ' : U → D} (t : Bool)

variable (S) in
@[simps] def side : Eis Λ U := { S with L := bif t then S.L₁ else S.L, L' := bif t then -S.L' else S.L' }

theorem side_L₁ : (side S t).L₁ = S.L + if t then 0 else S.q * S.L' := by cases t <;> simp [Eis.L₁]
theorem side_derivative_L (a) : (side S t).dL a = S.dL a + S.q * if t then S.der a S.L' else 0 := by cases t <;> simp [Eis.L₁, Eis.dL]

@[simp] theorem side_J : (side S t).J = S.J := by
  cases t; · rfl
  refine eq_of_forall_ge_iff fun K => ?_
  rw [J_le, J_le]
  exact and_congr_right fun h => and_congr (K.add_mem_iff_left (K.mul_mem_right _ (q_mem (S := S) h))) K.neg_mem_iff

theorem side_mem (le : S.J ≤ 𝔤) (a) : (side S t).dL a ∈ 𝔤 ↔ S.dL a ∈ 𝔤 := by
  rw [side_derivative_L, 𝔤.add_mem_iff_left (𝔤.mul_mem_right _ (q_mem (J_le.1 le).1))]

theorem side_good (g : (side S t).Good 𝔤) : S.Good 𝔤 := by
  cases t; · exact g
  obtain ⟨a, b, h⟩ := g.indep
  exact ⟨g.prime, side_J (S := S) true ▸ g.le, b, a, by convert h using 2; simp [side_derivative_L]; ring⟩

theorem side_modP (h : S.ModP ψ γ) : (side S t).ModP ψ γ := ⟨fun a b => by
  obtain ⟨e, hq⟩ := S.pow
  have hp : (S.p : D ⧸ Ideal.span {(S.p : D)}) = 0 := Ideal.Quotient.mk_singleton_self (S.p : D)
  have := h.prop a b
  rw [side_p]; rw [← Ideal.Quotient.eq_zero_iff_dvd] at this ⊢
  simpa [side_derivative_L, hq, hp, -mul_ite] using this, h.ne⟩

theorem side_iso (h : S.Iso 𝔶 ψ γ γ') : (side S t).Iso 𝔶 ψ γ γ' := fun k =>
  let ⟨c, c', a, b, H⟩ := h k; ⟨c, c', a, b, fun 𝔤 le g x hx => H 𝔤 le (side_good t g) x (mt (side_mem t (side_good t g).le x).2 hx)⟩

def sideGerm (G : S.Germ r 𝔶 ψ φ) : (side S t).Germ r 𝔶 ψ φ :=
  ⟨G.π, G.ρ, G.t, G.w, G.u, G.γ, ⟨G.site.isPrime, G.site.dom, G.site.prime, by cases t <;> simp [Eis.L₁, G.site.mapL, G.site.mapL'],
    by cases t <;> simp [G.site.mapL'], by simpa using G.site.le, by simpa using G.site.generic⟩, G.π_onto, G.ρ_onto, G.comm, G.ker, G.frame, G.lead,
    side_modP t G.modp, fun 𝔤 le g a ha b hb => G.smooth 𝔤 le (side_good t g) a (mt (side_mem t (side_good t g).le a).2 ha) b (by simpa using hb)⟩

variable [IsLocalRing Λ]
local notation "z" => residue Λ
local notation "𝔪" => maximalIdeal Λ

omit [DecidableEq n] in
theorem ker_transpose {K : Type} [Field K] (M : Matrix n n K) :
    Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) = Module.finrank K (LinearMap.ker M.mulVecLin) := by
  have a := M.mulVecLin.finrank_range_add_finrank_ker
  have b := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
  have c := M.rank_transpose
  unfold rank at c; omega

theorem side_presents (h : (side S true).Presents 𝔪 (B + S.q • B')ᵀ (-B'ᵀ))
    (rk : Module.finrank (ResidueField Λ) (LinearMap.ker (B.map z).mulVecLin) ≤ 2) : S.Presents 𝔪 B B' := by
  have le : S.J ≤ 𝔪 := side_J (S := S) true ▸ h.le
  refine ⟨h.noeth, h.smooth, le, by simpa [side_L₁, -nsmul_eq_mul] using h.det₁, det_transpose (B + S.q • B') ▸ h.det₂, ?_, fun v hv li => ?_⟩
  · have v := h.versal
    have hq : (S.q : Λ ⧸ 𝔪) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (q_mem (J_le.1 le).1)
    generalize Ideal.Quotient.mk 𝔪 = f at v
    rw [← Nat.cast_smul_eq_nsmul Λ] at v
    have e1 : (B + (S.q : Λ) • B')ᵀ.map f = (B.map f)ᵀ := by ext; simp [hq]
    have e2 : (-B'ᵀ).map f = -(B'.map f)ᵀ := by ext; simp
    have e3 (a) : ((B + (S.q : Λ) • B')ᵀ.map (S.der a)).map f = ((B.map (S.der a)).map f)ᵀ := by ext; simp [hq]
    have e4 (a) : ((-B'ᵀ).map (S.der a)).map f = -((B'.map (S.der a)).map f)ᵀ := by ext; simp
    intro R R' a b c d e
    have := v Rᵀ (-R'ᵀ)
    simp only [side_der, e1, e2, e3, e4, neg_mul, mul_neg, neg_neg, ← transpose_mul, ← transpose_add, neg_eq_zero, transpose_eq_zero, trace_transpose] at this
    exact this b a d c fun x => by rw [← e x, trace_add, trace_add, trace_mul_comm R, trace_mul_comm R']
  · exact not_three (B.map z) rk v hv li

theorem Shape.q_eq (H : Shape S y Z σ) : (S.q : ResidueField Λ) = 0 := let ⟨e, h⟩ := S.pow; by simp [h, H.p_eq]

attribute [-simp] residue_eq_zero_iff
theorem Shape.flip (H : Shape S y Z σ) : Shape (side S t) y Z σ := by
  cases t; · exact H
  obtain ⟨e, hq⟩ := S.pow
  obtain ⟨c, f, h⟩ := H.sigma
  obtain ⟨a, τ, m, d⟩ := H.indep
  refine ⟨H.smooth, H.mem, H.free, H.tan, ⟨-c, c * S.p ^ e * S.der σ S.L' - f, by simp [side_derivative_L, hq]; linear_combination -h⟩,
    by simp [side_derivative_L, H.q_eq, H.two], a, τ, m, Eq.trans_ne (congrArg det ?_) d⟩
  ext i l; fin_cases l <;> simp [side_derivative_L, H.q_eq]

theorem Shape.hilb (H : Shape S y Z σ) (h : Hilb S y ℓ Z σ) : Hilb (side S t) y ℓ Z σ := by
  simpa [Hilb, side_derivative_L, H.q_eq, -mul_ite] using h

theorem Shape.normal_side (H : Shape S y Z σ) {B B' : Matrix (Fin m) (Fin m) Λ} (d₂ : Associated B.det S.L) (d₁ : Associated (B + S.q • B').det S.L₁)
    (rk : Module.finrank (ResidueField Λ) (LinearMap.ker (B.map z).mulVecLin) = 2) (null : Null (ideal y) (bif t then (B + S.q • B')ᵀ else B))
    (pos : S.Presents 𝔪 B B' → S.PositiveFor 𝔪 ψ B B' γ) :
    S.Positive 𝔪 ψ γ ∧ ∃ C C', Two (side S t) C C' ∧ (∀ i, C i 0 ∈ ideal y) ∧ IsUnit (C' 0 0) ∧ (side S t).PositiveFor 𝔪 ψ C C' γ := by
  cases t
  · obtain ⟨P, C, C', T, c, u, k⟩ := H.normal (ψ := ψ) (γ := γ) d₂ d₁ rk null
    exact ⟨(pos P).positive, C, C', T, c, u, k (pos P)⟩
  have e : (B + S.q • B')ᵀ + (side S true).q • -B'ᵀ = Bᵀ := by simp [-nsmul_eq_mul]
  obtain ⟨P, C, C', T, c, u, k⟩ := (H.flip true).normal (ψ := ψ) (γ := γ) (B := (B + S.q • B')ᵀ) (B' := -B'ᵀ) (by rwa [det_transpose])
    (by rw [e]; simpa [side_L₁]) (by rwa [transpose_map, ker_transpose, ContinuationLaws.map_twist (by simpa using H.p_eq)]) null
  replace pos := pos (side_presents P rk.le)
  obtain ⟨b, c', Q, hb, hc, hγ, hQ⟩ := pos.form
  refine ⟨pos.positive, C, C', T, c, u, k ⟨side_modP _ pos.toModP, P, c', b, fun a => (Q a)ᵀ, by rwa [transpose_map, mulVec_transpose],
    by rwa [e, transpose_map, vecMul_transpose], fun a => ?_, fun 𝔤 le g => (hQ 𝔤 le (side_good _ g)).imp fun a => ?_⟩⟩
  · rw [transpose_map, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]; exact hγ a
  · rw [← adjugate_transpose, trace_transpose_mul]
    simp only [← Ideal.Quotient.eq_zero_iff_mem, trace, diag, mul_apply, map_sum, map_mul, ← ContinuationLaws.adj_map,
      ContinuationLaws.map_twist (Ideal.Quotient.eq_zero_iff_mem.2 (J_le.1 (side_good _ g).le).1), imp_self]

theorem Shape.exists_curve (H : Shape S y Z σ) {C C' : Matrix (Fin 2) (Fin 2) Λ} (T : Two S C C') (P : S.Presents 𝔪 C C') (col : ∀ i, C i 0 ∈ ideal y) (u : IsUnit (C' 0 0))
    : ∃ r, IsCoord (Sum.elim y ![(S.p : Λ), r]) ∧ S.L₁ ∈ ideal y ⊔ Ideal.span {r} ∧
      (∀ x ∈ ideal y ⊔ Ideal.span {r}, S.q * x ∈ ideal y ⊔ Ideal.span {S.L₁}) ∧
      ∃ 𝔤, S.Good 𝔤 ∧ ideal y ⊔ Ideal.span {r} ≤ 𝔤 ∧ ∀ x ∈ 𝔤, (∀ a, S.der a x ∈ 𝔪) → x ∈ Ideal.span {(S.p : Λ)} ⊔ 𝔪 ^ 2 := by
  obtain ⟨e, hq⟩ := S.pow
  have at' {K x} : MemAt 𝔪 K x ↔ x ∈ K := ⟨fun ⟨s, hs, m⟩ => (Ideal.unit_mul_mem_iff_mem _ (not_not.1 hs)).1 m, fun m => ⟨1, by simp, by simpa⟩⟩
  have mem : ∀ i j, C i j ∈ 𝔪 := fun i j => (residue_eq_zero_iff _).1 (T.mem i j)
  have eis := P.memAt_eis mem
  have hr : trace (C.adjugate * C') + S.q * C'.det = C' 0 0 * C 1 1 - C' 1 0 * C 0 1 + C' 1 1 * C 0 0 - C' 0 1 * C 1 0 + S.q * C'.det := by
    simp only [trace_fin_two, mul_apply]; simp [adjugate_fin_two]; ring
  generalize trace (C.adjugate * C') + S.q * C'.det = r at hr eis
  have co : IsCoord (Sum.elim (Sum.elim y ![(S.p : Λ), r]) ![C 0 1, C'.det]) := FlagBlowupChart.coord_congr (H.coord T col) (by simp) fun R _ g => by
    simp [Fin.forall_fin_succ, and_assoc]
    intro hy hp
    by_cases c : g (C 0 1) = 0 <;> simp [hr, c, hq, hp, FlagBlowupChart.map_zero_of_mem g hy (col _), (u.map g).mul_right_eq_zero]
  have co' : IsCoord (Sum.elim y ![(S.p : Λ), r]) := co.comp Sum.inl_injective
  let g := Ideal.Quotient.mk (ideal y)
  have dv {x c} : x ∈ ideal y ⊔ Ideal.span {c} ↔ g c ∣ g x := by
    rw [sup_comm, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  have c0 (i) : g (C i 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (col i)
  have as : Associated (g S.q * g r) (g S.L₁) := .trans (.of_eq (by
    rw [← Nat.cast_smul_eq_nsmul Λ]; simp [det_fin_two, hr, c0]; ring)) (T.det₁.map g)
  have pr := co'.isFrame.prime
  set 𝔤 := ideal (Sum.elim y ![(S.p : Λ), r])
  have hy : ideal y ≤ 𝔤 := ideal_le.2 fun i => Ideal.subset_span ⟨.inl i, rfl⟩
  have r𝔤 : r ∈ 𝔤 := Ideal.subset_span ⟨.inr 1, rfl⟩
  refine ⟨r, co', dv.2 (dvd_of_mul_left_dvd as.dvd), fun x m => dv.2 (as.dvd'.trans (mul_dvd_mul_left _ (dv.1 m))), 𝔤, ?_,
    sup_le hy ((Ideal.span_singleton_le_iff_mem _).2 r𝔤), fun x m d => ?_⟩
  · have k : ∀ x ∈ ({S.L, S.L'} : Set Λ), x ∈ 𝔤 := fun x m => Ideal.span_le.2 (Set.pair_subset
      (hy (Ideal.Quotient.eq_zero_iff_mem.1 (show g C.det = 0 by simp [det_fin_two, c0]))) r𝔤) (at'.1 ((eis x).1 (at'.2 (Ideal.subset_span m))))
    refine (P.mono (le_maximalIdeal_of_isPrime 𝔤) (J_le.2 ⟨Ideal.subset_span ⟨.inr 0, rfl⟩, k _ (.inl rfl), k _ (.inr rfl)⟩)).good_iff.2 ⟨0, 1, ?_⟩
    have := Box.frame_notMem co.isFrame (V := Set.range Sum.inl) (i := .inr 0) (by simp)
    rw [← Set.range_comp] at this
    rw [adjugate_fin_two]; exact fun m => this (𝔤.neg_mem_iff.1 m)
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
    have r0 : z r = 0 := (residue_eq_zero_iff _).2 (co'.2.1 (.inr 1))
    replace d (a) : ∑ i, z (c (.inl i)) * z (S.der a (y i)) + z (c (.inr 1)) * z (S.der a r) = 0 := by
      simpa [H.mem, H.p_eq, r0] using (residue_eq_zero_iff _).2 (d a)
    have k := (u.map z).mul_right_eq_zero.1 (H.three T col (a := -z (C' 1 0) * z (c (.inr 1))) (b := z (C' 0 0) * z (c (.inr 1))) (c := 0) fun τ m =>
      Eq.trans (by simp [H.tan τ m, hr, T.mem, H.q_eq, H.tan_col col m]; ring) (d τ)).2.1
    have k' := H.free (fun i => z (c (.inl i))) fun a => by simpa [k] using d a
    rw [pow_two]
    have sq {i} (e : z (c i) = 0) := Ideal.mul_mem_mul ((residue_eq_zero_iff _).1 e) (co'.2.1 i)
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    exact add_mem (Ideal.mem_sup_right (sum_mem fun i _ => sq (k' i))) (Submodule.add_mem_sup (Ideal.mem_span_singleton'.2 ⟨_, rfl⟩) (sq k))

end ArtinAllFields.EisensteinContinuation₃.WildCollision
