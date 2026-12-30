import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring.Norm
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring.Domain
noncomputable section
namespace ArtinAllFields.EF.MC.BoundaryRing₂
open ArtinSoluble ArtinSoluble.CA Iwasawa Function IsLocalRing Polynomial
variable {p : ℕ} [Fact p.Prime] {S G : Type} [CommRing S] [IsCNL S] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {P Q P' Q' : S[X]}

variable (S) in
def dist : Submonoid S[X] := ⟨⟨{P | P.Monic}, Monic.mul⟩, monic_one⟩ ⊓ (Submonoid.powers (X - 1)).comap (mapRingHom (residue S))
def shiftToPowerSeries : S[X] →+* PowerSeries S := coeToPowerSeries.ringHom.comp (compRingHom (X + C 1))

theorem exists_dist {f : PowerSeries S} (h : f.map (residue S) ≠ 0) : ∃ P ∈ dist S, Associated (shiftToPowerSeries P) f := by
  obtain ⟨P, _, d, ⟨u, rfl⟩, rfl⟩ := f.exists_isWeierstrassFactorization h
  exact ⟨P.comp (X - C 1), ⟨d.monic.comp_X_sub_C 1, P.natDegree, by simp [Polynomial.map_comp, show P.map (residue S) = X ^ P.natDegree from d.map_eq_X_pow]⟩, u,
    by simp [shiftToPowerSeries, Polynomial.comp_assoc]⟩
theorem dist_eq (a : P ∈ dist S) (b : Q ∈ dist S) (h : Associated (shiftToPowerSeries P) (shiftToPowerSeries Q)) : P = Q := by
  have k {P} (a : P ∈ dist S) : (P.comp (X + C 1)).IsDistinguishedAt (maximalIdeal S) := by
    obtain ⟨m, d, e : _ = P.map _⟩ := a
    replace m := Monic.comp_X_add_C m 1
    replace e : (P.comp (X + C 1)).map (residue S) = X ^ d := by simp [Polynomial.map_comp, ← e]
    refine ⟨⟨fun l => ?_⟩, m⟩
    rw [← m.natDegree_map (residue S), e, natDegree_X_pow] at l
    rw [← residue_eq_zero_iff, ← coeff_map, e, coeff_X_pow, if_neg l.ne]
  obtain ⟨u, e⟩ := h
  exact taylor_injective 1 (PowerSeries.IsWeierstrassFactorization.elim (g := shiftToPowerSeries Q) ⟨k a, u.isUnit, e.symm⟩ ⟨k b, isUnit_one, (mul_one _).symm⟩).1
theorem dist_unit (a : P ∈ dist S) : IsUnit (P.coeff 0) := by
  obtain ⟨-, d, e : _ = P.map _⟩ := a
  rw [← residue_ne_zero_iff_isUnit, ← coeff_map, ← e, coeff_zero_eq_eval_zero]; simp
theorem dist_expand [PComplete p S] (a : P ∈ dist S) (k) : expand S (p ^ k) P ∈ dist S := by
  obtain ⟨m, d, e : _ = P.map _⟩ := a
  have := charP_residueField S (Fact.out : p.Prime)
  exact ⟨Monic.expand (NeZero.pos _) m, p ^ k * d, by simp [map_expand, ← e, pow_mul, sub_pow_char_pow]⟩

theorem low {n : ℕ} (r : (n : S) ∈ nonZeroDivisors S) (a : IsUnit (P.coeff 0)) (b : IsUnit (Q.coeff 0)) (c : IsUnit (P'.coeff 0)) (l : P.natDegree + Q.natDegree < n)
    (e : expand S n P' * Q ^ n = P ^ n * expand S n Q') : Associated P Q := by
  have n0 : n ≠ 0 := by omega
  have ex (P : S[X]) : X ^ n ∣ expand S n P - C (P.coeff 0) := by simpa using map_dvd (expand S n) (X_dvd_sub_C (p := P))
  have e0 : C (P'.coeff 0 * Q.coeff 0 ^ n) = C (P.coeff 0 ^ n * Q'.coeff 0) := congrArg C (by simpa [coeff_zero_eq_eval_zero, n0] using congrArg (Polynomial.eval 0) e)
  have d : X ^ n ∣ (P * C (Q.coeff 0)) ^ n - (Q * C (P.coeff 0)) ^ n := by
    rw [← (c.map C).dvd_mul_left]
    convert (dvd_sub ((ex P').mul_right (Q ^ n)) ((ex Q').mul_right (P ^ n))).mul_right (C (P.coeff 0) ^ n) using 1
    simp only [map_mul, map_pow] at e0
    linear_combination P ^ n * e0 - C (P.coeff 0) ^ n * e
  rw [← geom_sum₂_mul, X_pow_dvd_iff] at d
  refine (associated_mul_unit_right _ _ (b.map C)).trans (.trans (.of_eq (sub_eq_zero.1 (Polynomial.ext fun i => ?_))) (associated_mul_unit_left _ _ (a.map C)))
  rw [coeff_zero]
  induction i using Nat.strong_induction_on with | _ i ih
  by_cases k : i < n
  swap
  · simp [coeff_eq_zero_of_natDegree_lt (p := P) (n := i) (by omega), coeff_eq_zero_of_natDegree_lt (p := Q) (n := i) (by omega)]
  have := d i k
  rw [coeff_mul, Finset.sum_eq_single_of_mem (0, i) (by simp) fun j m ne => by rw [ih j.2 (by simp [Prod.ext_iff] at m ne; omega), mul_zero]] at this
  dsimp only at this
  rw [← constantCoeff_apply (Finset.sum _ _)] at this
  simp only [map_sum, map_mul, map_pow, constantCoeff_apply P, constantCoeff_apply Q, constantCoeff_apply (C _), coeff_C_zero, mul_comm (Q.coeff 0), geom_sum₂_self] at this
  exact (mul_mem r ((a.mul b).pow _).mem_nonZeroDivisors).1 _ this

variable [PComplete p S] [IsDomain S] [CharZero S]
local notation "Z" => Multiplicative (Unit → ℤ_[p])

theorem assoc_prod {θ Ξ : Iwasawa S (G × Z)} (hθ : Iwasawa.IsPrimitive (push S (.snd G Z) θ)) (hΞ : Iwasawa.IsPrimitive (push S (.snd G Z) Ξ))
    (h : ∀ U : OpenSubgroup (G × Z), (∀ g, (g, 1) ∈ U) → Associated (nm U θ * Ξ ^ U.index) (θ ^ U.index * nm U Ξ)) : Associated θ Ξ := by
  let y : Z := .ofAdd (Pi.single () 1)
  obtain ⟨v, vc, vx⟩ : ∃ v : (Iwasawa S G)[X] →+* Iwasawa S (G × Z), (∀ a, v (C a) = push S (.inl G Z) a) ∧ v X = of S (1, y) :=
    ⟨eval₂RingHom (push S (.inl G Z)).toRingHom _, fun _ => eval₂_C .., eval₂_X ..⟩
  obtain ⟨E, hE⟩ : ∃ E : Iwasawa S (G × Z) ≃+* PowerSeries (Iwasawa S G), ∀ x, E x = coords _ (.refl Z) (prodEquiv S G Z x) :=
    ⟨(prodEquiv S G Z).toRingEquiv.trans (coords _ (.refl Z)).toRingEquiv, fun _ => rfl⟩
  have ev : ∀ P, E (v P) = shiftToPowerSeries P := RingHom.congr_fun (f := E.toRingHom.comp v) <| Polynomial.ringHom_ext
    (fun a => by simp [vc, hE, prodEquiv_push_inl, shiftToPowerSeries]) (by simp [vx, hE, shiftToPowerSeries]; exact (coords_of_basis (A := Iwasawa S G) (.refl Z) ()).trans (add_comm ..))
  have W {a} (h : Iwasawa.IsPrimitive (push S (.snd G Z) a)) : ∃ P ∈ dist _, Associated (v P) a := by
    have e : push S (.snd G Z) a = mapCoeff Z (aug S G).toRingHom (prodEquiv S G Z a) := RingHom.congr_fun (Iwasawa.ringHom_ext' (F := (push S (.snd G Z)).toRingHom)
      (F' := (mapCoeff Z (aug S G).toRingHom).comp (prodEquiv S G Z).toAlgHom.toRingHom) (pIdeal p S Z) natCast_mem_pIdeal (by simp [of_sub_one_mem_adicIdeal])
      (fun a => by simp [Iwasawa.algebraMap_apply (A := Iwasawa S G) a]) (by simp)) a
    have : IsLocalHom (aug S G).toRingHom := ⟨isLocalHom_aug.1⟩
    rw [e, isPrimitive_mapCoeff] at h
    obtain ⟨P, m, k⟩ := exists_dist (f := E a) fun z => h ⟨1, (coords _ (.refl Z)).injective (by rw [pow_one, coords_mapCoeff, ← hE, map_zero]; exact z)⟩
    exact ⟨P, m, by simpa only [← ev, E.symm_apply_apply] using k.map E.symm⟩
  obtain ⟨P, mP, aP⟩ := W hθ
  obtain ⟨Q, mQ, aQ⟩ := W hΞ
  obtain ⟨k, lt⟩ := pow_unbounded_of_one_lt (P.natDegree + Q.natDegree) (Fact.out : p.Prime).one_lt
  let w : Z →ₜ* Z := ⟨powMonoidHom (p ^ k), continuous_pow _⟩
  let ι := (ContinuousMonoidHom.id G).prodMap w
  let U : OpenSubgroup (G × Z) := .comap (.snd G Z) continuous_snd ⟨_, IsFiniteZpModule.isOpen_range_pow (G := Z) k⟩
  have W' {a} (h : Iwasawa.IsPrimitive (push S (.snd G Z) a)) : ∃ P ∈ dist _, Associated (v (expand _ (p ^ k) P)) (nm U a) := by
    obtain ⟨b, e⟩ := (suppRange ι).1 (supp_mono (supp_measureNorm a U) fun g ⟨z, e⟩ => ⟨(g.1, z), Prod.ext rfl e⟩)
    obtain ⟨P, m, q⟩ := W (a := b) <| .of_push w <| by
      have := charP_residueField S (Fact.out : p.Prime)
      have := map_dvd (mapCoeff Z (residue S)) (map_dvd (push S (.snd G Z)) (prime_dvd_measureNorm_sub_pow a U))
      simp only [map_natCast, CharP.cast_eq_zero, zero_dvd_iff, map_sub, sub_eq_zero, map_pow] at this
      rw [push_push, show w.comp (.snd G Z) = (ContinuousMonoidHom.snd G Z).comp ι from rfl, ← push_push, e, Iwasawa.IsPrimitive, this]
      exact fun n => h n.of_pow
    refine ⟨P, m, e ▸ .trans (.of_eq ?_) (q.map (push S ι))⟩
    refine RingHom.congr_fun (f := v.comp (expand _ (p ^ k)).toRingHom) (g := (push S ι).toRingHom.comp v) (Polynomial.ringHom_ext (fun a => ?_) ?_) P
    · simp [vc, push_push, show ι.comp (.inl G Z) = .inl G Z from ContinuousMonoidHom.ext fun _ => Prod.ext rfl (map_one w)]
    · simpa [vx] using (map_pow (of S) ((1, y) : G × Z) (p ^ k)).symm.trans (congrArg (of S) (Prod.ext (y := ι (1, y)) (one_pow _) rfl))
  obtain ⟨P', mP', aP'⟩ := W' hθ
  obtain ⟨Q', mQ', aQ'⟩ := W' hΞ
  have idx : U.index = p ^ k := by
    let f : G × Z →* Multiplicative (ZMod (p ^ k)) := .mk' (fun g => .ofAdd (PadicInt.toZModPow k (g.2.toAdd ()))) (by simp)
    have : U.toSubgroup = f.ker := Subgroup.ext fun g => show _ ↔ g.2.toAdd () ∈ RingHom.ker (PadicInt.toZModPow k) by
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact ⟨fun ⟨z, (e : z ^ _ = g.2)⟩ => by simp [← e], fun ⟨z, e⟩ => ⟨.ofAdd fun _ => z, Multiplicative.toAdd.injective (funext fun () => by simp [e])⟩⟩
    rw [this, Subgroup.index_ker, MonoidHom.range_eq_top.2 fun z => ⟨(1, .ofAdd fun _ => (z.toAdd.val : ℕ)), congrArg Multiplicative.ofAdd ((map_natCast (PadicInt.toZModPow (p := p) k) _).trans (ZMod.natCast_zmod_val z.toAdd))⟩, Subgroup.card_top]
    exact Nat.card_zmod _
  have h := idx ▸ h U fun _ => ⟨1, map_one _⟩
  have := (((aP'.mul_mul aQ.pow_pow).trans h).trans (aP.pow_pow.mul_mul aQ').symm).map E
  rw [← map_pow, ← map_pow, ← map_mul v, ← map_mul v, ev, ev] at this
  exact aP.symm.trans (((low (map_natCast (algebraMap S (Iwasawa S G)) _ ▸ algebraMap_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (NeZero.ne _)))
    (dist_unit mP) (dist_unit mQ) (dist_unit mP') lt (dist_eq (mul_mem (dist_expand mP' k) (pow_mem mQ _)) (mul_mem (pow_mem mP _) (dist_expand mQ' k)) this)).map v).trans aQ)

theorem assoc (γ : G →ₜ* Multiplicative ℤ_[p]) {θ Ξ : Iwasawa S G} (hθ : Iwasawa.IsPrimitive (push S γ θ)) (hΞ : Iwasawa.IsPrimitive (push S γ Ξ))
    (h : ∀ U : OpenSubgroup G, (∀ g, γ g = 1 → g ∈ U) → IsCyclic (G ⧸ U.toSubgroup) → Associated (nm U θ * Ξ ^ U.index) (θ ^ U.index * nm U Ξ)) : Associated θ Ξ := by
  obtain ⟨g, d⟩ := least (.id ℤ_[p]) fun g => (γ g).toAdd
  choose c hc using d
  simp only [RingHom.id_apply] at hc
  by_cases z : (γ g).toAdd = 0
  · have u {a} (h : Iwasawa.IsPrimitive (push S γ a)) : Associated a 1 := by
      have : a - algebraMap S _ (aug S G a) ∈ RingHom.ker (push S γ) := by
        rw [ker_push, Set.eq_univ_of_forall (s := {g | γ g = 1}) fun x => toAdd_eq_zero.1 (by rw [hc, z, zero_mul]), ← ker_aug]; simp
      rw [associated_one_iff_isUnit, Iwasawa.isUnit_iff, ← residue_ne_zero_iff_isUnit]
      exact fun e => h (by simp [(RingHom.sub_mem_ker_iff _).1 this, e])
    exact (u hθ).trans (u hΞ).symm
  obtain ⟨q, q1, qk⟩ : ∃ q : G →ₜ* Z, q g = .ofAdd (Pi.single () 1) ∧ ∀ x, γ x = 1 ↔ q x = 1 := by
    let q : G →* Z := .mk' (fun x => .ofAdd fun _ => c x) fun a b => by
      rw [show c (a * b) = c a + c b from mul_left_cancel₀ z (by rw [mul_add, ← hc, ← hc, ← hc]; simp)]; rfl
    refine ⟨⟨q, IsFiniteZpModule.continuous q⟩, congrArg Multiplicative.ofAdd (funext fun () => by simpa [z] using (hc g).symm), fun x => show _ ↔ q x = 1 from ?_⟩
    rw [← toAdd_eq_zero, hc, mul_eq_zero, or_iff_right z]; simp [q, funext_iff]
  obtain ⟨s, hs⟩ := IsFiniteZpModule.exists_lift fun _ : Unit => g
  have := IsFiniteZpModule.subgroup γ.toMonoidHom.ker (isClosed_singleton.preimage γ.continuous)
  obtain ⟨e, he⟩ := IsFiniteZpModule.exists_split q s (DFunLike.congr_fun (IsFiniteZpModule.pi_ext (f := q.comp s) (f' := .id _) fun i => (congrArg q (hs i)).trans q1)) γ.toMonoidHom.ker qk
  have dec (x) : x = (e x).1 * s (e x).2 := by rw [← he, e.symm_apply_apply]
  have pr {a} (h : Iwasawa.IsPrimitive (push S γ a)) : Iwasawa.IsPrimitive (push S (.snd _ Z) (pushEquiv S e a)) := .of_push (γ.comp s) <| by
    rw [pushEquiv_apply, push_push, push_push]; convert h using 3
    exact ContinuousMonoidHom.ext fun x => ((congrArg γ (dec x)).trans ((map_mul ..).trans (mul_eq_right.2 (e x).1.2))).symm
  suffices k : Associated (pushEquiv S e θ) (pushEquiv S e Ξ) by simpa only [AlgEquiv.symm_apply_apply] using k.map (pushEquiv S e).symm
  refine assoc_prod (pr hθ) (pr hΞ) fun U m => ?_
  let φ : G →ₜ* γ.toMonoidHom.ker × Z := e
  let V := U.comap φ.toMonoidHom φ.continuous
  have k (x) (z : γ x = 1) : x ∈ V := show e x ∈ U by rw [← e.symm_apply_eq.1 ((he (⟨x, z⟩, 1)).trans (by simp : _ = x))]; exact m _
  have := (h V k ⟨g, QuotientGroup.mk_surjective.forall.2 fun x => by
    rw [dec x, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (k _ (e x).1.2), one_mul]
    exact IsFiniteZpModule.apply_mem s ((Subgroup.zpowers (g : G ⧸ V.toSubgroup)).comap (QuotientGroup.mk' _)) ((isClosed_discrete (Subgroup.zpowers (g : G ⧸ V.toSubgroup)).carrier).preimage QuotientGroup.continuous_mk)
      (fun i => by rw [hs]; exact Subgroup.mem_zpowers _) _⟩).map (push S φ)
  simp only [map_mul, map_pow, show V.index = U.index from Subgroup.index_comap_of_surjective _ e.surjective] at this
  rwa [push_measureNorm U (φ := φ) e.surjective, push_measureNorm U (φ := φ) e.surjective] at this

end ArtinAllFields.EF.MC.BoundaryRing₂
