import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Hurwitz.Universal
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.NodalTangent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Hurwitz
open Series Polynomial

variable {G : Type} [Group G] [Fintype G] {n g : ℕ} {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {W : Cover G n A} {Δ : A[X]} {t : A →ₐ[k] k}

variable (Δ t) in
def IsLimit : Prop :=
  ∃ (p : Ideal A) (d : A) (u v : A[X]), p.IsPrime ∧ p ≤ RingHom.ker t ∧ d ∉ p ∧ Δ * u + Δ.derivative * v = C d

theorem isLimit_of_separable {K : Type} [Field K] (η : A →+* K) (hη : ∀ a, η a = 0 → t a = 0) (hΔ : Δ.Monic)
    (h : (Δ.map η).Separable) : IsLimit Δ t := by
  obtain ⟨u, v, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant Δ Δ.derivative (m := Δ.natDegree)
    (n := (Δ.map η).derivative.natDegree + (Δ.derivative.natDegree + 1)) le_rfl (by omega) (by omega)
  refine ⟨_, _, u, v, RingHom.ker_isPrime η, hη, ?_, e⟩
  rw [RingHom.mem_ker, ← resultant_map_map, ← derivative_map, resultant_add_right_deg _ _ _ _ _ le_rfl,
    ← hΔ.natDegree_map η, (hΔ.map η).coeff_natDegree, one_pow, one_mul]
  exact ((isUnit_resultant_iff_isCoprime (hΔ.map η)).2 h).ne_zero

theorem IsLimit.etale (h : IsLimit Δ t) (N : EtaleNhd t) : IsLimit (Δ.map (N.hom : A →+* N.B)) N.point := by
  obtain ⟨p, d, u, v, h1, h2, h3, e⟩ := h
  obtain ⟨q, h4, h5, h6⟩ := N.exists_isPrime h1 h2
  exact ⟨q, N.hom d, u.map (N.hom : A →+* N.B), v.map (N.hom : A →+* N.B), h4, h5, by rwa [h6],
    by simpa using congrArg (Polynomial.map (N.hom : A →+* N.B)) e⟩

variable {r m : ℕ} {l : Fin r → A} {a c : Fin m → A}

theorem IsLimit.exists_isPrime (h : IsLimit Δ t) (hf : Factors Δ l a c) : ∃ p : Ideal A, p.IsPrime ∧
    p ≤ RingHom.ker t ∧ ∀ i, Sum.elim (1 : Fin r → A) (Sum.elim (1 : Fin m → A) c) i ∉ p := by
  obtain ⟨p, d, u, v, h1, h2, h3, h4⟩ := h
  refine ⟨p, h1, h2, Sum.rec (fun _ => h1.one_notMem) (Sum.rec (fun _ => h1.one_notMem) fun e he => h3 ?_)⟩
  obtain ⟨F, rfl⟩ := hf.dvd (.inr e)
  rw [← eval_C (a := d) (x := a e), ← h4, ← Ideal.Quotient.eq_zero_iff_mem]
  simp [factor, derivative_sq, (Ideal.Quotient.eq_zero_iff_mem (a := c e)).2 he]

variable (g W Δ t) in
structure IsStableLimit : Prop where
  isUniversal : W.IsUniversal k
  isStable : W.IsStable g Δ
  isLimit : IsLimit Δ t

variable (g W t) in
def HasChart : Prop := ∃ (V : Chart k g G n) (ψ : A →ₐ[k] V.A), (ψ : A →+* V.A).Etale ∧ V.centre.comp ψ = t ∧
  V.cover = W.map (ψ : A →+* V.A)

theorem HasChart.of_etale (N : EtaleNhd t) (h : HasChart g (W.map (N.hom : A →+* N.B)) N.point) : HasChart g W t := by
  obtain ⟨V, ψ, h1, h2, h3⟩ := h
  exact ⟨V, ψ.comp N.hom, RingHom.Etale.stableUnderComposition _ _ N.etale h1,
    by rw [← AlgHom.comp_assoc, h2]; exact AlgHom.ext N.point_hom, h3.trans (Cover.map_map ..)⟩

namespace IsStableLimit
variable [CharZero k] (H : IsStableLimit g W Δ t)
include H

theorem etale (N : EtaleNhd t) :
    IsStableLimit g (W.map (N.hom : A →+* N.B)) (Δ.map (N.hom : A →+* N.B)) N.point := by
  let _ := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  have := N.point.toRingHom.domain_nontrivial
  exact ⟨H.isUniversal.etale N.etale, H.isStable.map _, H.isLimit.etale N⟩

theorem movable : Movable k Δ := H.isUniversal.movable H.isStable.toIsAdmissible

theorem hasFields (hf : Factors Δ l a c) : HasFields (Fin r ⊕ Fin m ⊕ Fin m) t := by
  obtain ⟨p, h1, h2, h3⟩ := H.isLimit.exists_isPrime hf
  choose θ hθ using H.movable.exists_field hf
  exact ⟨p, _, _, θ, h1, h2, h3, hθ⟩

theorem rank_tangent_le [IsAlgClosed k] : Module.rank k (tangent t) ≤ Δ.natDegree := by
  let _ := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  choose c h1 h2 using fun δ : tangent t => W.exists_isDeformation (t := (t : A →+* k)) (δ := δ.1.toAddMonoidHom) δ.2
  refine rank_le fun s hs => ?_
  rw [← Fintype.card_coe, ← H.isStable.monic.natDegree_map (t : A →+* k)]
  refine (H.isStable.map _).card_le_natDegree (fun δ : s => c δ) (fun _ => h1 _) fun b hb => _root_.funext
    (Fintype.linearIndependent_iff.1 hs b (Subtype.ext (H.isUniversal.tangent_eq_zero (SetLike.coe_mem _) fun w hw => ?_)))
  convert add_mem (hb _ (W.map_mem _ hw)) (sum_mem (t := .univ) fun (δ : s) _ => Subalgebra.smul_mem _ (h2 δ w hw) (b δ)) using 1
  ext; simp [mul_sub]

variable [Algebra.FiniteType k A]

theorem hasChart_of_separates {s : Fin m → A} {μ : Fin m → ℕ} (hf : Factors Δ l a fun e => s e ^ μ e)
    (hμ : ∀ e, 0 < μ e) (h0 : ∀ e, t (s e) = 0) (hs : Separates t (Sum.elim l (Sum.elim a s))) : HasChart g W t := by
  obtain ⟨N, _, hN⟩ := (H.hasFields hf).exists_isCoordinates hs
  have := hN.smooth
  have hf := hf.map (N.hom : A →+* N.B)
  simp only [map_pow] at hf
  have h := (H.etale N).isStable
  rw [hf.1, Fintype.prod_sum_type] at h
  refine ⟨⟨N.B, N.point, _, r, m, N.hom ∘ l, N.hom ∘ a, N.hom ∘ s, μ, hμ, by simp [h0], ?_, hf.2, h,
    (H.etale N).isUniversal⟩, N.hom, N.etale, AlgHom.ext N.point_hom, rfl⟩
  rwa [← Sum.comp_elim, ← Sum.comp_elim]

variable [IsAlgClosed k]

theorem hasChart_of_isCoordinates [IsDomain A] (hf : Factors Δ l a c) (h0 : ∀ e, t (c e) = 0)
    {y : Fin r ⊕ Fin m ⊕ Fin m → A} (hy : IsCoordinates k y) : HasChart g W t := by
  obtain ⟨p, -, -, hp⟩ := H.isLimit.exists_isPrime hf
  choose θ hθ using H.movable.exists_field hf
  obtain ⟨s, hs, h1, h2⟩ := hy.exists_normalCrossings (t := t) (fun i => (ne_of_mem_of_not_mem p.zero_mem (hp i)).symm) hθ
    (by simp [h0]) (H.movable.exists_component hf)
  choose hs0 μ b u hμ hb hu h3 using fun e => h2 (.inr (.inr e)) fun h : c e = 1 => by simpa [h] using h0 e
  obtain ⟨N, hN⟩ := EtaleNhd.exists_roots hb hu hμ .univ
  choose v h4 h5 using fun e => hN e (Finset.mem_univ e)
  refine .of_etale N ((H.etale N).hasChart_of_separates (l := fun j => N.hom (l j)) (a := fun e => N.hom (a e))
    (s := fun e => N.hom (s (.inr (.inr e))) * v e) ?_ hμ (by simp [hs0]) fun δ hδ h => hs.etale N δ hδ ?_)
  · refine (congrArg _ (_root_.funext fun e => (h4 e).mul_left_cancel ?_)).mp (hf.map (N.hom : A →+* N.B))
    rw [mul_pow, mul_left_comm, h5]
    simpa using congrArg N.hom (h3 e)
  · rintro (j | e | e)
    · simpa [h1 (.inl j) rfl] using h (.inl j)
    · simpa [h1 (.inr (.inl e)) rfl] using h (.inr (.inl e))
    · have : N.point (v e) ≠ 0 := fun h => hu e (by simpa [h, (hμ e).ne'] using congrArg N.point (h5 e).symm)
      simpa [hδ _ _, hs0, this] using h (.inr (.inr e))

theorem hasChart : HasChart g W t := by
  obtain ⟨N, r, m, l, a, c, hf, h0⟩ := exists_factors t H.isStable.monic H.isStable.nodal
  have := N.point.toRingHom.domain_nontrivial
  obtain ⟨y, hy⟩ := exists_separates (hf.natDegree ▸ (H.etale N).rank_tangent_le)
  obtain ⟨M, _, hM⟩ := ((H.etale N).hasFields hf).exists_isCoordinates hy
  exact .of_etale N (.of_etale M (((H.etale N).etale M).hasChart_of_isCoordinates (hf.map _) (by simp [h0]) hM))

end IsStableLimit

end MainClauses.AnabelianReciprocity.Forms.Moduli.Hurwitz
