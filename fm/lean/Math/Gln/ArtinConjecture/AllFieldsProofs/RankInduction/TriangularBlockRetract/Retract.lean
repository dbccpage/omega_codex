import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Smoothness.JacobianCriterion
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TriangularBlockRetract
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ IsLocalRing ArtinSoluble.CA Smo

theorem jacobian_retract {A U V : Type} [CommRing A] [CommRing U] [CommRing V] [IsCNL A] [IsCNL V] {f : A →+* U} {g : A →+* V} (a : U →+* V) (b : V →+* U)
    (ba : ∀ x, b (a x) = x) (fg : ∀ x, a (f x) = g x) {𝔭 : Ideal U} [𝔭.IsPrime] {B : Type} [CommRing B] [IsCNL B] [IsDomain B] {φ : U →+* B}
    (sφ : Function.Surjective φ) (ker : RingHom.ker φ = 𝔭) (h : Jacobian g (𝔭.comap b)) : Jacobian f 𝔭 := by
  obtain ⟨u, hu, st⟩ := strong h
  obtain ⟨n, π, -, -, s, c, -⟩ := split h
  have sb := Function.LeftInverse.surjective ba
  have := IsLocalHom.of_surjective (φ.comp b) (sφ.comp sb)
  choose x hx using fun i => s (a (b (π (.X i))))
  have mx (i) : π (x i) ∈ maximalIdeal V := fun k => X_mem s i (.of_map (φ.comp b) _ (by simpa only [RingHom.comp_apply, hx, ba] using k.map (φ.comp b)))
  obtain ⟨m, m1, m2⟩ := ev (MvPowerSeries.C (R := A)) (maximalIdeal (PS n A)) x fun i k => mx i (k.map π)
  have e : ∀ y, π (m y) = a (b (π y)) := ps_ext (π.comp m) (a.comp (b.comp π)) (by simpa only [RingHom.comp_apply, m2] using mx)
    (by simp [m1, c, ← fg, ba]) (by simp [m2, hx])
  have k (y) : y - m y ∈ RingHom.ker (b.comp π) := by simp [e, ba]
  refine of_weak sφ ker (b.comp π) (sb.comp s) (by simp [c, ← fg, ba]) fun l hl => ?_
  have le : RingHom.ker π ≤ RingHom.ker (b.comp π) := fun y (z : π y = 0) => by simp [z]
  obtain ⟨d, hd, d1, d2⟩ := Strong.weak (st (φ.comp b)) MvPowerSeries.C π s c (l := l) (hl.comp (.id _) (fun _ => rfl) le)
  have : Der (φ.comp (b.comp π)) fun y => l (y - m y) := ⟨fun y z => by rw [map_add, add_sub_add_comm, hl.add _ (k y) _ (k z)], fun y z => by
    rw [show y * z - m (y * z) = y * (z - m z) + m z * (y - m y) by rw [map_mul]; ring,
      hl.add _ (Ideal.mul_mem_left _ _ (k z)) _ (Ideal.mul_mem_left _ _ (k y)), hl.mul _ _ (k z), hl.mul _ _ (k y)]
    simp [e, ba]⟩
  refine ⟨φ (b u), fun z => hu (ker.le z), _, (hd.comp m (by simp [e, ba])).lin this 1 (φ (b u)), by simp [m1, d1, hl.ker.zero_mem.2], fun y (z : b (π y) = 0) => ?_⟩
  have z : π (m y) = 0 := by rw [e, z, map_zero]
  rw [one_mul, d2 _ z, RingHom.comp_apply, ← mul_add, ← hl.add _ (le z) _ (k y), add_sub_cancel]

theorem retract {O σ τ : Type} [CommRing O] [IsCNL O] {a : Ser O σ →ₐ[O] Ser O τ} {b : Ser O τ →ₐ[O] Ser O σ} {I 𝔭 : Ideal (Ser O σ)} {J : Ideal (Ser O τ)}
    {𝔬 : Ideal O} (la : I ≤ J.comap a) (lb : J ≤ I.comap b) (ba : ∀ r, b (a r) - r ∈ I) (q : 𝔭.IsPrime) (l : I ≤ 𝔭)
    (h : SmoothAt (Algebra.ofId O _) 𝔬 J (𝔭.comap b)) : SmoothAt (Algebra.ofId O _) 𝔬 I 𝔭 := by
  refine ⟨h.cnl, q, l, fun x hx => by simpa using lb (h.le hx), ?_⟩
  have := h.cnl
  have := h.isCompleteNoetherianLocal_quotient₄
  have := Ideal.isPrime_map_quotientMk_of_isPrime l
  have inv : Function.LeftInverse (Ideal.quotientMap I b.toRingHom lb) (Ideal.quotientMap J a.toRingHom la) :=
    Ideal.Quotient.mk_surjective.forall.2 fun r => Ideal.Quotient.eq.2 (ba r)
  have := isNoetherianRing_of_surjective _ _ _ inv.surjective
  have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective l)
  have := Ser.isCompleteNoetherianLocal_series_quotient q.ne_top
  refine jacobian_retract (g := Ideal.quotientMap J (Algebra.ofId O _).toRingHom h.le) _ _ inv
    (Ideal.Quotient.mk_surjective.forall.2 fun r => congrArg (Ideal.Quotient.mk J) (a.commutes r)) (Ideal.Quotient.factor_surjective l) (Ideal.Quotient.factor_ker l) ?_
  refine (congrArg _ (Ideal.ext (Ideal.Quotient.mk_surjective.forall.2 fun r => ?_))).mp h.jac
  exact (Ideal.mem_quotient_iff_mem h.mem).trans (Ideal.mem_quotient_iff_mem (x := b r) l).symm

end ArtinAllFieldsProofs.TriangularBlockRetract
