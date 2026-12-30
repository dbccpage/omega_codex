import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Shapiro
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Blk (Conj ofChar Weil gal weil recip)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L₁ : LimitField p} {a : 𝔾 p} {v v' : B.PrimesAboveP L} {w : B.PrimesAboveP L₁} {s s' : Weil p}

variable (L a w) in
theorem exists_link : ∃ s, Link a (B.pr L (w.emb * a⁻¹)) w s := by
  obtain ⟨t, l, hl, e⟩ := B.pr_eq_iff_exists_mul.1 (B.pr L (w.emb * a⁻¹)).prime_of_embedding_eq
  generalize B.pr L (w.emb * a⁻¹) = v at e
  obtain ⟨s, hs⟩ := Blk.exists_weil_emb (t.toAlgHom.comp v.K.val)
  have m : (gal s)⁻¹ * t ∈ v.K.fixingSubgroup := fun x => (gal s).symm_apply_eq.2 (hs x).symm
  exact ⟨s, _, mul_mem (B.loc L v.emb ⟨_, m⟩).2 hl, by rw [mul_inv_eq_iff_eq_mul.1 e]; simp [Base.dec_apply, mul_assoc]⟩

namespace PlacesOfLimitFields
theorem placeProj_eq_of_link (h : Link a v w s) : B.pr L (w.emb * a⁻¹) = v :=
  h.elim fun l h => (B.pr_eq_iff_exists_mul.2 ⟨_, l, h.1, mul_inv_eq_iff_eq_mul.2 h.2⟩).symm.trans v.prime_of_embedding_eq

theorem unique (h : Link a v w s) (k : Link a v w s') : s⁻¹ * s' ∈ weil v.K := by
  obtain ⟨l, hl, e⟩ := h
  obtain ⟨l', hl', e'⟩ := k
  refine (B.fixingSubgroup_fld L v.emb).ge (show B.dec v.emb (gal (s⁻¹ * s')) ∈ L.toSubgroup from ?_)
  convert mul_mem hl (inv_mem hl') using 1
  rw [Base.dec_apply, map_mul, map_mul, map_inv, map_inv, eq_mul_inv_of_mul_eq (eq_mul_inv_of_mul_eq (mul_right_cancel (e'.symm.trans e)))]
  group

theorem side_comp [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] (h : Link a v w s) (h₀ : a ∈ B.E₀) {j : v.K →ₐ[ℚ_[p]] w.K}
    (hj : ∀ x : v.K, gal s x = j x) (σ : Emb p w.K) : side (σ.comp j) = side σ := by
  obtain ⟨l, hl, e⟩ := h
  have m := w.emb_mem
  rw [e, mul_mem_cancel_right h₀, mul_mem_cancel_right (H := B.E₀) (Base.Over.le_E₀ hl), mul_mem_cancel_right v.emb_mem, ← B.dec_one, B.dec_mem_E₀] at m
  have fix (x : v.K) (h : x ^ p ^ 2 = x) : (j x).1 = x := (hj x).symm.trans (m x (by exact_mod_cast h))
  unfold side
  rw [decide_eq_decide]
  refine ⟨fun k y h => ?_, fun k x h => (k (j x) (by rw [← map_pow, h])).trans (fix x h)⟩
  have hy : y.1 ^ p ^ 2 = y := by exact_mod_cast h
  let x : v.K := ⟨y, HasQuad.mem _ hy⟩
  have hx : x ^ p ^ 2 = x := Subtype.ext hy
  exact (congrArg σ (Subtype.ext (fix x hx) : j x = y)).symm.trans (k x hx)

theorem card_le {ι R H C : Type} [Finite ι] [Finite R] [Group H] [Field C] (μ : ι → H →* Cˣ) (inj : μ.Injective) (r : R → H)
    (h : ∀ g, ∃ x, ∀ i j, μ i ((r x)⁻¹ * g) = μ j ((r x)⁻¹ * g)) : Nat.card ι ≤ Nat.card R := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite R
  have ind := Fintype.linearIndependent_iff.1 <| (linearIndependent_monoidHom H C).comp (fun i => (Units.coeHom C).comp (μ i))
    fun i j e => inj (MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun e g))
  have : LinearIndependent C fun i x => (μ i (r x) : C) := Fintype.linearIndependent_iff.2 fun c z j => ind c (funext fun g => by
    obtain ⟨x, h⟩ := h g
    have e (i) : μ i g = μ i (r x) * μ j ((r x)⁻¹ * g) := by rw [h j i, ← map_mul, mul_inv_cancel_left]
    generalize μ j ((r x)⁻¹ * g) = d at e
    simpa [e, ← mul_assoc, ← Finset.sum_mul] using congrFun z x) j
  simpa using this.fintype_card_le_finrank

variable (B L) in
theorem sum_finrank : ∑ v : B.PrimesAboveP L, Module.finrank ℚ_[p] v.K = L.toSubgroup.index := by
  rw [Subgroup.index, ← Nat.card_congr (B.exists_embEquiv L).choose, Nat.card_sigma]
  simp

variable (hL : ∀ g ∈ L₁.toSubgroup, a * g * a⁻¹ ∈ L.toSubgroup)
include hL

theorem placeProj_placeProj (g : 𝔾 p) : B.pr L ((B.pr L₁ (g * a)).emb * a⁻¹) = B.pr L g := by
  obtain ⟨t, l, hl, e⟩ := B.pr_eq_iff_exists_mul.1 (B.pr L₁ (g * a)).prime_of_embedding_eq.symm
  exact (B.pr_eq_iff_exists_mul.2 ⟨t, _, hL l hl, by rw [e]; group⟩).symm

theorem loc_eq (h : Link a v w s) (t : w.K.fixingSubgroup) : ∃ (m : (gal s)⁻¹ * t * gal s ∈ v.K.fixingSubgroup) (l : L.toSubgroup),
    B.loc L v.emb ⟨_, m⟩ = l * ⟨_, hL _ (B.loc L₁ w.emb t).2⟩ * l⁻¹ := by
  obtain ⟨l, hl, e⟩ := h
  have k (t) : B.dec v.emb ((gal s)⁻¹ * t * gal s) = l * (a * B.dec w.emb t * a⁻¹) * l⁻¹ := by simp [Base.dec_apply, e, mul_assoc]
  exact ⟨(B.fixingSubgroup_fld L v.emb).ge (show B.dec v.emb _ ∈ L.toSubgroup by
    rw [k]; exact mul_mem (mul_mem hl (hL _ (B.loc L₁ w.emb t).2)) (inv_mem hl)), ⟨l, hl⟩, Subtype.ext (k t)⟩

theorem exists_emb (h : Link a v w s) : ∃ j : v.K →ₐ[ℚ_[p]] w.K, ∀ x : v.K, gal s x = j x :=
  ⟨((gal s).toAlgHom.comp v.K.val).codRestrict w.K.toSubalgebra fun x t =>
    (gal s).symm_apply_eq.1 ((loc_eq hL h ⟨t.1, (B.fixingSubgroup_fld L₁ w.emb).ge t.2⟩).1 x), fun _ => rfl⟩

theorem comp_eq (h : Link a v w s) {j : v.K →ₐ[ℚ_[p]] w.K} (hj : ∀ x : v.K, gal s x = j x) {G : Type} [CommGroup G] [TopologicalSpace G] [T2Space G]
    (φ : L.toSubgroup →ₜ* G) (φ₁ : L₁.toSubgroup →ₜ* G) (e : ∀ g, φ₁ g = φ ⟨_, hL g g.2⟩) (u) : B.comp w.emb φ₁ u = B.comp v.emb φ (Blk.normAlong j u) := by
  obtain ⟨t, rfl⟩ := Blk.recip_surjective u
  obtain ⟨m, l, k⟩ := loc_eq hL h (Blk.weilToGalois t)
  rw [← Blk.recip_conj hj, Base.comp, Base.comp, Blk.onUnits_recip, Blk.onUnits_recip]
  refine (e _).trans (.trans ?_ (congrArg φ k).symm)
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]; rfl

open Classical in
theorem count {I C : Type} [Fintype I] [NormedField C] (μ : I → L.toSubgroup →ₜ* Cˣ) (inj : μ.Injective)
    (res : ∀ i j (g : L₁.toSubgroup), μ i ⟨_, hL g g.2⟩ = μ j ⟨_, hL g g.2⟩) (card : Fintype.card I * L.toSubgroup.index = L₁.toSubgroup.index) (v : B.PrimesAboveP L) :
    (∀ w : B.PrimesAboveP L₁, B.pr L (w.emb * a⁻¹) = v →
      (Finset.univ.image fun k => B.comp v.emb (μ k)).card * Module.finrank ℚ_[p] v.K = Module.finrank ℚ_[p] w.K) ∧
    ∀ m ∈ Finset.univ.image fun k => B.comp v.emb (μ k), Nat.card {k // B.comp v.emb (μ k) = m} = Nat.card {w : B.PrimesAboveP L₁ // B.pr L (w.emb * a⁻¹) = v} := by
  let T (v : B.PrimesAboveP L) := Finset.univ.image fun k => B.comp v.emb (μ k)
  let P (v : B.PrimesAboveP L) : Finset (B.PrimesAboveP L₁) := {w | B.pr L (w.emb * a⁻¹) = v}
  have one (v) : ∀ w ∈ P v, (T v).card * Module.finrank ℚ_[p] v.K ≤ Module.finrank ℚ_[p] w.K := fun w e => by
    obtain ⟨s, h⟩ : ∃ s, Link a v w s := (Finset.mem_filter.1 e).2 ▸ exists_link L a w
    let H := w.K.fixingSubgroup.map (MulAut.conj (gal s)⁻¹ : PadicAbsoluteGaloisGroup₂ p →* PadicAbsoluteGaloisGroup₂ p)
    have le : H ≤ v.K.fixingSubgroup := by rintro _ ⟨t, m, rfl⟩; exact (loc_eq hL h ⟨t, m⟩).1
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.finrank_eq_fixingSubgroup_index,
      ← w.K.fixingSubgroup.index_map_equiv (MulAut.conj (gal s)⁻¹), ← Subgroup.relIndex_mul_index le, ← Nat.card_eq_finsetCard]
    have : H.FiniteIndex := ⟨by
      rw [Subgroup.index_map_equiv, ← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'⟩
    choose k _ hk using fun m : T v => Finset.mem_image.1 m.2
    refine Nat.mul_le_mul_right _ (card_le (R := _ ⧸ H.subgroupOf v.K.fixingSubgroup) (fun m => ((μ (k m)).comp (B.loc L v.emb)).toMonoidHom)
      (fun m n e => Subtype.ext ?_) Quotient.out fun g => ⟨g, fun i j => ?_⟩)
    · rw [← hk, ← hk]; exact ContinuousMonoidHom.ext fun u => DFunLike.congr_fun e _
    · have := QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : _ ⧸ H.subgroupOf v.K.fixingSubgroup))
      generalize _ * g = x at this
      obtain ⟨x, hx⟩ := x
      obtain ⟨t, m, rfl : (gal s)⁻¹ * t * gal s = x⟩ := this
      obtain ⟨_, l, e⟩ := loc_eq hL h ⟨t, m⟩
      change μ _ (B.loc L v.emb _) = μ _ (B.loc L v.emb _)
      simp only [e, map_mul, map_inv, mul_inv_cancel_comm]
      exact res _ _ _
  have cP (v) : Nat.card {w : B.PrimesAboveP L₁ // B.pr L (w.emb * a⁻¹) = v} = (P v).card := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have two (v) : ∀ m ∈ T v, Nat.card {k // B.comp v.emb (μ k) = m} ≤ (P v).card := fun m _ => by
    let f (l : L.toSubgroup) : {w : B.PrimesAboveP L₁ // B.pr L (w.emb * a⁻¹) = v} := ⟨B.pr L₁ (v.emb * l * a), by
      rw [placeProj_placeProj hL]; exact (B.pr_eq_iff_exists_mul.2 ⟨1, l, l.2, by simp⟩).symm.trans v.prime_of_embedding_eq⟩
    rw [← cP]
    refine card_le (fun k => (μ k.1).toMonoidHom) (fun i j e => Subtype.ext (inj (ContinuousMonoidHom.ext (MonoidHom.ext_iff.1 e))))
      f.invFun fun g => ⟨f g, fun i j => ?_⟩
    have e : f (f.invFun (f g)) = f g := Function.invFun_eq ⟨g, rfl⟩
    generalize f.invFun (f g) = l at e
    obtain ⟨t, x, hx, e⟩ := B.pr_eq_iff_exists_mul.1 (congrArg Subtype.val e)
    have k : B.dec v.emb t = (g * ⟨_, hL x hx⟩⁻¹ * l⁻¹ : L.toSubgroup) := by
      rw [Base.dec_apply, eq_mul_inv_of_mul_eq (eq_mul_inv_of_mul_eq e.symm)]; simp [mul_assoc]
    have mem : t ∈ v.K.fixingSubgroup := (B.fixingSubgroup_fld L v.emb).ge (show B.dec v.emb t ∈ L.toSubgroup by rw [k]; exact Subtype.prop _)
    have val (i) : (μ i).toMonoidHom (l⁻¹ * g) = μ i (B.loc L v.emb ⟨t, mem⟩) * μ i ⟨_, hL x hx⟩ := by
      rw [show B.loc L v.emb ⟨t, mem⟩ = _ from Subtype.ext k]
      simp only [map_mul, map_inv]
      rw [mul_right_comm, inv_mul_cancel_right, mul_comm]; rfl
    rw [val, val, res i j ⟨x, hx⟩]
    exact congrArg (· * _) (DFunLike.congr_fun (onUnits_injective (i.2.trans j.2.symm)) ⟨t, mem⟩)
  have tot (v) : ∑ m ∈ T v, Nat.card {k // B.comp v.emb (μ k) = m} = Fintype.card I := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (Finset.card_eq_sum_card_image _ _).symm
  have l₂ (v) := Nat.mul_le_mul_right (Module.finrank ℚ_[p] v.K) (Finset.sum_le_sum (two v))
  have l₁ (v) := Finset.sum_le_sum (one v)
  have mid (v) : (∑ _ ∈ T v, (P v).card) * Module.finrank ℚ_[p] v.K = ∑ _ ∈ P v, (T v).card * Module.finrank ℚ_[p] v.K := by simp; ring
  have eq := (Finset.sum_eq_sum_iff_of_le (s := .univ) fun v _ => ((l₂ v).trans (mid v).le).trans (l₁ v)).1 (by
    simp only [tot]
    rw [← Finset.mul_sum, Finset.sum_fiberwise, sum_finrank, sum_finrank, card]) v (by simp)
  have := l₁ v; have := l₂ v; have := mid v
  rw [cP]
  exact ⟨fun w e => (Finset.sum_eq_sum_iff_of_le (one v)).1 (by omega) w (by simp [P, e]),
    (Finset.sum_eq_sum_iff_of_le (two v)).1 (Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := ℚ_[p]) (M := v.K)) (by omega))⟩
end PlacesOfLimitFields

theorem Above.of_norm {N : ℕ} {A : Type} [NormedCommRing A] {η : Blocks N A fun v : B.PrimesAboveP L => v.K} {η₁ : Blocks N A fun w : B.PrimesAboveP L₁ => w.K}
    (hL : ∀ g ∈ L₁.toSubgroup, a * g * a⁻¹ ∈ L.toSubgroup)
    (h : ∀ (v : B.PrimesAboveP L) (w : B.PrimesAboveP L₁) (n : w.Kˣ →* v.Kˣ), B.pr L (w.emb * a⁻¹) = v →
      (∀ u, Algebra.norm ℚ_[p] (n u : v.K) = Algebra.norm ℚ_[p] (u : w.K)) →
      (∀ (χ : Fam.Ch L) u, B.comp w.emb (χ.conj a hL) u = B.comp v.emb χ (n u)) → ∀ i, ∃ i', ∀ u, η₁ w i u = η v i' (n u)) : Above a η η₁ := fun v w s l => by
  obtain ⟨j, hj⟩ := PlacesOfLimitFields.exists_emb hL l
  refine fun i => (h v w (Blk.normAlong j) (PlacesOfLimitFields.placeProj_eq_of_link l) (fun u => ?_) (fun χ => PlacesOfLimitFields.comp_eq hL l hj _ _ fun _ => rfl) i).imp fun _ => Blk.conj_ofChar hj
  let _ := j.toAlgebra
  have : IsScalarTower ℚ_[p] v.K w.K := .of_algHom j
  exact Algebra.norm_norm (S := v.K)

end ArtinSoluble.L.Multivectors
