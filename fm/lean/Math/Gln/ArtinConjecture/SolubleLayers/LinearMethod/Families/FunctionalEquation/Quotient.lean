import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Values
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TameFreeQuotients

noncomputable section
namespace ArtinSoluble.L.Fam.FamilyFunctionalEquation
open Filter Topology IsLocalRing
variable {p : ℕ} [hp : Fact p.Prime] {G A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [PComplete p A] [IsAdicComplete (maximalIdeal A) A] {E : Edge p G}

theorem isPoint (y : Pt p A) : IsPoint y.x := y.C.isPoint_ultralimitRing.comp y.f

theorem θ_ne (z : Roots p ℂ_[p]) {g} (h : (E.ℓ g).toAdd ≠ 0) {M : ℕ} (M0 : M ≠ 0) : ∀ᶠ n in atTop, E.θ z n g ^ M ≠ 1 := by
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hp.1.one_lt)).const_mul_atTop
    (norm_pos_iff.2 (mul_ne_zero (Nat.cast_ne_zero.2 M0) h))).eventually_gt_atTop 1] with n lt e
  refine lt.not_ge ?_
  change z.e (.ofAdd _) ^ M = 1 at e
  rw [← map_pow, ← ofAdd_nsmul, z.2] at e
  simpa [mul_assoc] using e

theorem valAt_smul (y : Pt p A) {P : E.𝔸 A} (h : OverAt E y.x P) (v : Iwasawa A G) : OverAt E y.x (algebraMap _ _ v * P) ∧
    ∀ᶠ χ in E.near ℂ_[p], valAt E y.x (algebraMap _ _ v * P) χ = ev y.x v χ * valAt E y.x P χ := by
  have o : (algebraMap _ (E.𝔸 A) v).IsOver := Bdry.isOver_algebraMap v
  refine ⟨(y.overAt_of_isOver o).mul h, ?_⟩
  filter_upwards [(y.overAt_of_isOver o).valAt_mul h, y.valAt_of_isOver o, E.val_algebraMap (isPoint y)] with χ a b c
  rw [a, b, c]

theorem of_cross {P Q : E.𝔸 A} (prim : P.Primitive) (η : G →* Aˣ) (hη) (η₀ δ : Chars G ℂ_[p]) (z : Roots p ℂ_[p]) (g : ℕ → G) (v : (Iwasawa A G)ˣ)
    (h : Dense fun x => OverAt E x P ∧ OverAt E x Q ∧ (∀ g, x (η g) = algebraMap ℂ_[p] _ (η₀ g)) ∧
      ∃ q : Chars G ℂ_[p] → Ultra ℂ_[p], (∀ᶠ χ in E.near ℂ_[p], valAt E x Q χ = q (η₀ * χ)) ∧
      ∀ ξ μ : Chars G ℂ_[p], IsOfFinOrder ξ → IsOfFinOrder μ → (∀ d ∈ E.D, μ d = 1) → ∀ᶠ n in atTop, Even n → ∀ χ, χ = E.θ z n * (δ * ξ) →
        valAt E x P (χ * μ) * (ev x v χ * q χ) = algebraMap ℂ_[p] _ (μ (g n)) * valAt E x P χ * (ev x v (χ * μ) * q (χ * μ))) :
    ∃ (b : E.units.𝔸 A) (v : (Iwasawa A G)ˣ), Q = E.ofD A b * algebraMap _ _ v.1 * E.twist η hη P := by
  obtain ⟨a, ha⟩ : ∃ a, MapClusterPt a atTop fun n => g (n + n) := exists_clusterPt_of_compactSpace _
  obtain ⟨u, hu⟩ := (((Group.isUnit a).map (Iwasawa.of A)).mul v.isUnit).exists_left_inv
  have un := IsUnit.of_mul_eq_one _ hu
  have pr : (E.twist η hη (algebraMap _ _ u * P)).Primitive := fun m => E.primitive_mul.2 ⟨E.primitive_of_isUnit (un.map (algebraMap _ (E.𝔸 A))), prim⟩
    ((Submodule.sub_mem_iff_right _ m).1 (Ideal.le_radical (E.twist_sub_mem η hη _)))
  let I := {y : Pt p A // ∃ b, E.spec y.f Q = E.ofD _ b * E.spec y.f (E.twist η hη (algebraMap _ _ u * P))}
  suffices d : ∀ a, (∀ y : I, y.1.f a = 0) → a = 0 by
    obtain ⟨b, e, -⟩ := E.exists_eq_ofD_mul_of_spec (fun y : I => y.1.f) d pr _ fun y => y.2.choose_spec
    rw [map_mul, Edge.twist_algebraMap, ← mul_assoc] at e
    exact ⟨b, (un.map _).unit, e⟩
  refine fun r z0 => h r fun x ⟨oP, oQ, e, q, hq, h⟩ => ?_
  obtain ⟨y, rfl, -⟩ := id oP
  obtain ⟨o, val⟩ := valAt_smul y oP u
  have o' := o.twist η hη
  refine congrArg Subtype.val (z0 ⟨y, (E.exists_quotient_of_cross y.C.isPoint_ultralimitRing z Subtype.val_injective (y.overAt_iff.1 o') (y.overAt_iff.1 oQ)
    ((E.primitive_spec _).2 pr) (η₀⁻¹ * δ) fun μ fμ hμ ξ fξ => ?_).imp fun _ h => h.2⟩)
  have key (ξ) : ∀ᶠ n in atTop, E.val y.C.WW.subtype (E.spec y.f Q) (E.θ z n * (η₀⁻¹ * δ * ξ)) = q (E.θ z n * (δ * ξ)) ∧
      E.val y.C.WW.subtype (E.spec y.f (E.twist η hη (algebraMap _ _ u * P))) (E.θ z n * (η₀⁻¹ * δ * ξ)) =
        ev y.x u (E.θ z n * (δ * ξ)) * valAt E y.x P (E.θ z n * (δ * ξ)) := by
    filter_upwards [(E.tendsto_θ_mul z (η₀⁻¹ * δ * ξ)).eventually (hq.and ((y.valAt_eq oQ).and ((y.valAt_eq o').and (o.valAt_twist η hη η₀ e)))),
      (E.tendsto_θ_mul z (δ * ξ)).eventually val] with n ⟨a, b, c, d⟩ e
    rw [← b, ← c, a, d, mul_left_comm η₀, mul_assoc η₀⁻¹, mul_inv_cancel_left]
    exact ⟨rfl, e⟩
  have lc : ∀ᶠ g in 𝓝 a, (μ g).1 = μ a := by
    filter_upwards [(Units.continuous_val.comp (map_continuous μ)).tendsto a
      (((Polynomial.nthRootsFinset (orderOf μ) (1 : ℂ_[p])).finite_toSet.diff (t := {(μ a).1})).isClosed.compl_mem_nhds (·.2 rfl))] with g h
    refine by_contra fun ne => h ⟨(Polynomial.mem_nthRootsFinset fμ.orderOf_pos _).2 ?_, ne⟩
    rw [Function.comp, ← Units.val_pow_eq_pow_val, ← ContinuousMonoidHom.pow_apply, pow_orderOf_eq_one]; rfl
  have fr : ∃ᶠ n in atTop, Even n ∧ (μ (g n)).1 = μ a := (tendsto_id.atTop_add_atTop tendsto_id).frequently ((ha.frequently lc).mono fun n h => ⟨⟨n, rfl⟩, h⟩)
  refine fr.mp ?_
  filter_upwards [key ξ, key (ξ * μ), h ξ μ fξ fμ hμ] with n k1 k2 h ⟨even, e⟩
  simp only [← mul_assoc _ _ μ] at k2
  rw [k1.1, k1.2, k2.1, k2.2]
  have h := h even _ rfl
  generalize E.θ z n * (δ * ξ) = χ at h ⊢
  have inv (χ : Chars G ℂ_[p]) : ev y.x u χ * (algebraMap ℂ_[p] _ (χ a) * ev y.x v χ) = 1 := by
    rw [← ((isPoint y).evHom χ).map_one, ← hu, RingHom.map_mul, RingHom.map_mul, ← ev_of y.x]; rfl
  have i2 := inv (χ * μ)
  rw [ContinuousMonoidHom.mul_apply, Units.val_mul, RingHom.map_mul] at i2
  rw [e] at h
  have i1 := inv χ
  clear * - h i1 i2; grind

theorem dist_sq {F : Type} [NormedField F] [IsUltrametricDist F] [NormedAlgebra ℂ_[p] F] (odd : p ≠ 2) {a b : F} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) :
    dist a b = dist (a ^ 2) (b ^ 2) := by
  have two : ‖((2 : ℕ) : F)‖ = 1 := by
    rwa [← map_natCast (algebraMap ℂ_[p] F), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff,
      Nat.coprime_primes hp.1 Nat.prime_two]
  have lt := ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)).trans_eq two.symm
  rw [dist_eq_norm, dist_eq_norm, show a ^ 2 - b ^ 2 = (a - 1 + (b - 1) + (2 : ℕ)) * (a - b) by push_cast; ring, norm_mul,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne, max_eq_right lt.le, two, one_mul]

theorem exists_sqrt (odd : p ≠ 2) (η : G →* Ultra ℂ_[p]) (near : ∀ g, ‖η g - 1‖ < 1) {f : G → ℂ_[p]} (c : Continuous f) (e : ∀ g, η g ^ 2 = algebraMap _ _ (f g)) :
    ∃ η₀ : Chars G ℂ_[p], (∀ g, η g = algebraMap ℂ_[p] _ (η₀ g)) ∧ ∀ a b, f a = f b → f a = η₀ a * η₀ b := by
  have inj := (algebraMap ℂ_[p] (Ultra ℂ_[p])).injective
  have ex (g) : ∃ r, algebraMap ℂ_[p] _ r = η g := by
    obtain ⟨r, h⟩ := IsAlgClosed.exists_pow_nat_eq (f g) two_pos
    have e := e g
    rw [← h, map_pow] at e
    exact (eq_or_eq_neg_of_sq_eq_sq _ _ e).elim (fun e => ⟨r, e.symm⟩) fun e => ⟨-r, by rw [e, map_neg]⟩
  choose r hr using ex
  have e (g) : f g = r g ^ 2 := inj (by rw [map_pow, hr, e])
  have near (g) : ‖r g - 1‖ < 1 := by rw [← norm_algebraMap' (Ultra ℂ_[p]), map_sub, hr, map_one]; exact near g
  have d (a b) : dist (r a) (r b) = dist (f a) (f b) := by rw [e, e, dist_sq odd (near a) (near b)]
  have c : Continuous r := by simpa only [Metric.continuous_iff', d] using c
  let ρ : G →* ℂ_[p] := ⟨⟨r, inj (by rw [hr, map_one, map_one])⟩, fun a b => inj (by simp only [map_mul, hr])⟩
  refine ⟨⟨ρ.toHomUnits, Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩, fun g => (hr g).symm, fun a b h => ?_⟩
  rw [← dist_eq_zero, ← d, dist_eq_zero] at h
  exact (e a).trans ((sq _).trans (congrArg _ h))

end ArtinSoluble.L.Fam.FamilyFunctionalEquation
