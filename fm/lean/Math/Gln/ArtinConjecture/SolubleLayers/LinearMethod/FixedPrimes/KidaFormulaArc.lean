import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.TwistedFamilyDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.EulerFactors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.DiscCommutativeAlgebra
namespace ArtinSoluble.L.Fix
open Lines Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime] {B : Base p} {D D' : ArtinSoluble.R.Setting p} [B.Over D.K.toSubgroup] [B.Over D'.K.toSubgroup]
  {Λ Λ' R : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ'] [CommRing R]
  {f : ℕ} {Z : Set (Place p)} {γ : D.GK}
  {Λ₁ : Type} [CommRing Λ₁] [CA.IsCNL Λ₁] [PComplete p Λ₁] {hK : D'.K ≤ D.K} {π : D.GK →* Ups f}
  {Θ' : ∀ T : Lev D'.K, 𝔸 B Λ' T} {H' : Place p → Λ'[X]} {b : Λ' →+* Λ} [IsLocalHom b] {H : Place p → Λ[X]}
  (t : Twisted D hK π Z Θ' H' b H) (j : Λ →+* Λ₁) [IsLocalHom j] (η : Ups f →* Λ₁ˣ) {S : Lev D.K} {φ : D.GK} {z : Place p}

theorem Arc.ord_down (α : Arc B D S φ γ) (y) : α.ord Λ (down B S hK b y) = α.ord Λ' (down B S hK (.id Λ') y) := by
  rw [← α.ord_push Λ' Λ b, down, down, push_push]; rfl

theorem Pair.finite {K : LimitField p} (hZ : IsPrimeSet K.toSubgroup Z) : {v : MulAction.orbitRel.Quotient K.toSubgroup (Place p) | v.out ∈ Z}.Finite := by
  refine System.prime_induction hZ (P := fun Z => {v : MulAction.orbitRel.Quotient K.toSubgroup (Place p) | v.out ∈ Z}.Finite) (by simp)
    fun Y _ _ w _ _ ih => ih.union ((Set.finite_singleton ⟦w⟧).subset fun v ⟨g, a, b⟩ => v.out_eq.symm.trans (Quotient.sound ⟨⟨g, a⟩, b⟩))

theorem Pair.eul_eq {K : LimitField p} [B.Over K.toSubgroup] (hZ : IsPrimeSet K.toSubgroup Z) (S : Lev K) :
    eul B H S Z = ∏ v ∈ (finite hZ).toFinset, at' B S (inK K (Classical.epsilon (v.out.IsFrob K))) (H v.out) :=
  finprod_mem_eq_finite_toFinset_prod _ (finite hZ)

theorem Pair.dvd_norm [NeZero f] (x : MonoidAlgebra R (Ups f)) : x ∣ algebraMap R _ (Algebra.norm R x) := by
  have := _root_.map_dvd (aeval x) (X_dvd_sub_C (p := (Algebra.lmul R _ x).charpoly))
  rw [map_sub, Algebra.aeval_self_charpoly_lmul, aeval_X, aeval_C, zero_sub, dvd_neg] at this
  rw [Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff, map_mul]; exact this.mul_left _

theorem Pair.pow_eq {n : ℕ} (x : MonoidAlgebra R (Ups (p ^ n))) :
    ∃ a z w, x ^ p ^ n = algebraMap R _ a + p * z ∧ Algebra.norm R x ^ p ^ n = a ^ p ^ n + p * w := by
  obtain ⟨a, z, e⟩ : ∃ a z, x ^ p ^ n = algebraMap R (MonoidAlgebra R (Ups (p ^ n))) a + p * z := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by simp [NeZero.ne]⟩
    | add x y a b =>
      obtain ⟨a, z, e⟩ := a
      obtain ⟨b, w, k⟩ := b
      obtain ⟨r, h⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) x y n
      exact ⟨a + b, z + w + x * y * r, by rw [h, e, k, map_add]; ring⟩
    | single g a => exact ⟨a ^ p ^ n, 0, by simp [show g ^ p ^ n = 1 by simpa using pow_card_eq_one (x := g)]⟩
  obtain ⟨w, hw⟩ : (p : R) ∣ Algebra.norm R (x ^ p ^ n) - Algebra.norm R (algebraMap R (MonoidAlgebra R (Ups (p ^ n))) a) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    simp only [Algebra.norm_eq_matrix_det (MonoidAlgebra.basis (Ups (p ^ n)) R), RingHom.map_det]
    rw [e, map_add, ← nsmul_eq_mul, map_nsmul]
    exact congrArg _ (Matrix.ext fun i j => Ideal.Quotient.eq.2 (by
      rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul, Ideal.mem_span_singleton]; exact dvd_mul_right _ _))
  rw [map_pow, Algebra.norm_algebraMap_of_basis (MonoidAlgebra.basis (Ups (p ^ n)) R)] at hw
  exact ⟨a, z, w, e, by simp [← hw]⟩

theorem atChar_single (g) (a : 𝔸 B Λ S) : atChar S j η (.single g a) = push B S S le_rfl subset_rfl j a * algebraMap Λ₁ _ (η g) :=
  MonoidAlgebra.liftNCRingHom_single ..

theorem atChar_algebraMap (a : 𝔸 B Λ S) : atChar S j η (algebraMap _ _ a) = push B S S le_rfl subset_rfl j a :=
  (atChar_single j η 1 a).trans (by simp)

theorem Twisted.normRel : NormRel D (fun S => atChar S j η (t.Θ S)) (fun w => (H w).map j) (η.comp π) := by
  refine ⟨fun w a b c => by simp [t.coeff_zero w a b c], fun S T h hS hT w n e φ hφ => ?_⟩
  have c (x) : lower B h (atChar T j η x) = atChar S j η (MonoidAlgebra.mapRingHom _ (lower B h) x) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [RingHom.map_zero]
    | add x y a b => simp only [RingHom.map_add, a, b]
    | single g a =>
      rw [MonoidAlgebra.mapRingHom_single, atChar_single, atChar_single, RingHom.map_mul, lower, lower, push_algebraMap, push_push, push_push]; rfl
  rw [c, t.lower_eq S T h hS hT w n e φ hφ, RingHom.map_mul, map_aeval_eq_aeval_map (φ := j), at', aeval_comp, aeval_mul, aeval_C, aeval_X,
    atChar_single, push_univ, mul_comm (Units.val _)]
  · rfl
  · refine RingHom.ext fun a => Eq.trans ?_ (atChar_single j η 1 (algebraMap Λ (𝔸 B Λ S) a)).symm
    rw [push_algebraMap]; simp

theorem Twisted.dvd [NeZero f] (hS : D.IsGoodModulus S.S) :
    atChar S j η (t.Θ S) ∣ down B S hK (j.comp b) (Θ' _) * down B S hK (j.comp b) (eul B H' _ Z) := by
  have := _root_.map_dvd (atChar S j η) ((Pair.dvd_norm (R := 𝔸 B Λ S) (t.Θ S)).trans (_root_.map_dvd _ (t.artin S hS).dvd))
  rwa [atChar_algebraMap, down, push_push, RingHom.map_mul] at this

theorem lower_down_eul (hZ : IsPrimeSet D.K.toSubgroup Z) {T : Lev D.K} (h : S.S ⊆ T.S) :
    lower B h (down B T hK b (eul B H' _ Z)) = down B S hK b (eul B H' _ Z) := by
  have : lower B (S := S.up hK) (T := T.up hK) h (eul B H' _ Z) = eul B H' _ Z := by
    simp only [Pair.eul_eq (hZ.mono hK), map_prod, lower, push_at, map_id]
  rw [← this, lower, lower, down, down, push_push, push_push]; rfl

theorem Twisted.kida (hf : ∃ n, f = p ^ n) (hS : D.IsGoodModulus S.S) (α : Arc B D S φ γ) :
    f * α.ord Λ₁ (atChar S j η (t.Θ S)) = α.ord Λ' (down B S hK (.id Λ') (Θ' _ * eul B H' _ Z)) := by
  obtain ⟨n, rfl⟩ := hf
  obtain ⟨a, z, w, e, k⟩ := Pair.pow_eq (t.Θ S)
  have o (Λ : Type) [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] {x a z : 𝔸 B Λ S} (e : x ^ p ^ n = a + p * z) : ↑(p ^ n) * α.ord Λ x = α.ord Λ a := by
    obtain ⟨d, -⟩ := α.disc Λ 1 0 (one_pow _)
    have : α.ord Λ p = ⊤ := by
      rw [← d.v_x, d.v_top, map_natCast, ← map_natCast (algebraMap Λ _)]; exact Ideal.mem_map_of_mem _ (PComplete.mem_maximalIdeal p Λ)
    rw [← nsmul_eq_mul, ← AddValuation.map_pow, e, AddValuation.map_add_supp _ _ (Ideal.mul_mem_right _ _ this)]
  have e := congrArg (atChar S j η) e
  rw [RingHom.map_pow, RingHom.map_add, RingHom.map_mul, map_natCast, atChar_algebraMap] at e
  have le {x y : 𝔸 B Λ S} : x ∣ y → α.ord Λ x ≤ α.ord Λ y := by rintro ⟨z, rfl⟩; rw [AddValuation.map_mul]; exact le_self_add
  rw [o Λ₁ e, α.ord_push, ← α.ord_down (b := b), ← (le (t.artin S hS).dvd).antisymm (le (t.artin S hS).symm.dvd)]
  refine (ENat.mul_right_strictMono (Nat.cast_ne_zero.2 (NeZero.ne (p ^ n))) (ENat.coe_ne_top _)).injective ?_
  simp only [o Λ k, AddValuation.map_pow, nsmul_eq_mul]

theorem Arc.eul_eq (α : Arc B D S φ γ) (hZ : IsPrimeSet D.K.toSubgroup Z) (hz : z ∈ Z) (hzS : z ∉ S.S) (hφ : z.IsFrob D.K φ)
    (ha : ∀ w ∈ Z \ z.prime D.K, ∀ g : D.GK, w.IsFrob D.K g → α.a (toCl _ _ g) ≠ 1)
    (h0 : ∀ w ∈ Z, (H w).coeff 0 = 1) (hs : ∀ g ∈ D.K, H (g • z) = H z) :
    ∃ u, α.ord Λ u = 0 ∧ eul B H S Z = u * at' B S φ (H z) := by
  classical
  have fr (w : Place p) : w.IsFrob D.K (inK D.K (Classical.epsilon (w.IsFrob D.K))).1 := by
    have := Classical.epsilon_spec (Place.exists_isFrob D.K w)
    rwa [inK, dif_pos this.1]
  let v : MulAction.orbitRel.Quotient D.K.toSubgroup (Place p) := ⟦z⟧
  obtain ⟨g, e : g.1 • z = v.out⟩ := Quotient.mk_out (s := MulAction.orbitRel D.K.toSubgroup (Place p)) z
  rw [Pair.eul_eq hZ, ← Finset.prod_erase_mul _ _ ((Pair.finite hZ).mem_toFinset.2 (e ▸ hZ.stable g g.2 z hz : v.out ∈ Z))]
  refine ⟨_, ?_, congrArg _ ?_⟩
  · refine Finset.prod_induction _ (α.ord Λ · = 0) (fun a b x y => by rw [AddValuation.map_mul, x, y, add_zero]) (α.ord Λ).map_one fun w m => ?_
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at m
    exact α.ord_poly Λ _ (ha w.out ⟨m.2, fun ⟨g, a, b⟩ => m.1 (w.out_eq.symm.trans (Quotient.sound ⟨⟨g, a⟩, b⟩))⟩ _ (fr _)) _ (h0 _ m.2)
  · have := fr v.out
    generalize inK D.K (Classical.epsilon (v.out.IsFrob D.K)) = ψ at this
    have := this.smul (inv_mem g.2)
    rw [← e, inv_smul_smul] at this
    have k : toCl _ S.S (φ⁻¹ * (g⁻¹ * ψ * g⁻¹⁻¹)) = 1 := Eq.trans (by rw [cl, dif_pos]; rfl)
      (cl_eq_one_of_mem_ramKer (I_le_ramKer _ hzS (hφ.isFrob_iff.1 this)))
    simp only [inv_inv, map_mul, map_inv, inv_mul_cancel_comm, inv_mul_eq_one] at k
    rw [← e, hs g g.2, at', at', show univ B Λ S φ = univ B Λ S ψ from congrArg (fun z => (S.edge B).univ Λ (Torus.ofCl _ _ z)) k]

end ArtinSoluble.L.Fix
