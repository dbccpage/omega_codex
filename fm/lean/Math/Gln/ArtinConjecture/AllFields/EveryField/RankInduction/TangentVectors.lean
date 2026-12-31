import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.VerticalConstants.Main
namespace ArtinAllFields.EF
open IsLocalRing ArtinSoluble.CA Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O σ τ B : Type} [CommRing O] [IsCNL O] [IsScal p O] [CommRing B] [Algebra O B]
  {f : Ser O σ →ₐ[O] Ser O τ} {𝔠 : Ideal (Ser O σ)} {I 𝔭 : Ideal (Ser O τ)}

include p in
theorem exists_tan_of_normal [IsDomain B] [CharZero B] [IsCNL B] (g : Ser O τ →ₐ[O] B) [IsLocalHom g]
    [IsNoetherianRing (Ser O τ ⧸ RingHom.ker g)] (ν : RingHom.ker g →ₛₗ[g.toRingHom] B) :
    ∃ d ∈ Tan g ∅, ∃ u ≠ 0, ∀ r : RingHom.ker g, d r = u * ν r := by
  have : IsCNL (Ser O τ ⧸ RingHom.ker g.toRingHom) := Ser.isCompleteNoetherianLocal_series_quotient (I := RingHom.ker g) (RingHom.ker_ne_top g)
  have ex (x) (m : x ∈ RingHom.ker g.toRingHom) : ∃ y, y = ν ⟨x, m⟩ := ⟨_, rfl⟩
  choose! l hl using ex
  obtain ⟨u, hu, d, hd, c, e⟩ := (VerticalConstants.res_ser (O := O)).normal p g.toRingHom (l := l)
    ⟨fun x m y k => by rw [hl x m, hl y k, hl _ (add_mem m k), ← map_add]; rfl,
      fun x y k => by rw [hl y k, hl _ (Ideal.mul_mem_left _ x k)]; exact ν.map_smulₛₗ x ⟨y, k⟩, fun _ m => m⟩
  obtain ⟨d', m, e'⟩ := hd.tan (s := ∅) c (by simp)
  exact ⟨d', m, u, hu, fun r => by rw [e', e _ r.2, hl _ r.2]⟩
theorem RegAt.smoothAt [IsNoetherianRing (Ser O τ ⧸ I)] (h : RegAt I 𝔭) (h0 : (p : Ser O τ) ∉ 𝔭) : SmoothAt (Algebra.ofId O _) ⊥ I 𝔭 := by
  have le := h.le
  obtain ⟨pr, reg⟩ := h
  have := Ser.isCompleteNoetherianLocal_series_quotient (ne_top_of_le_ne_top pr.ne_top le)
  have := Ideal.isPrime_map_quotientMk_of_isPrime le
  have := IsRegularLocalRing.of_ringEquiv (Smo.loc_equiv _ mk_surjective (Ideal.comap_map_mk le).symm Ideal.mk_ker.ge (Ideal.mk_ker.le.trans (le_sat pr))).some
  have := IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot O).symm
  have := isCNL_of_surjective_of_nontrivial _ (mk_surjective (I := (⊥ : Ideal O)))
  obtain ⟨n, π, s, c⟩ := Smo.pres (f := Algebra.ofId O (Ser O τ)) (I := I) bot_le
  refine ⟨this, pr, le, bot_le, ?_⟩
  convert VerticalConstants.jacobian (O := O) p mk_surjective π s (𝔭.map (Ideal.Quotient.mk I)) (mt (Ideal.mem_quotient_iff_mem le).1 h0)
  exact RingHom.ext (mk_surjective.forall.2 fun a => (c a).symm)

section
variable (A : Type) [CommRing A] [Algebra (Ser O τ ⧸ I) A] [(𝔭.map (Ideal.Quotient.mk I)).IsPrime] [IsLocalization.AtPrime A (𝔭.map (Ideal.Quotient.mk I))]
  (h : SmoothAt f 𝔠 I 𝔭)
include h
theorem VerticalConstants.mem_stalk (J : Ideal _) (r) :
    algebraMap _ A (Ideal.Quotient.mk I r) ∈ (J.map (Ideal.Quotient.mk I)).map (algebraMap _ A) ↔ r ∈ sat (I ⊔ J) 𝔭 := by
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (𝔭.map (Ideal.Quotient.mk I)).primeCompl, mem_sat h.prime, mk_surjective.exists]
  refine exists_congr fun u => and_congr (Ideal.mem_quotient_iff_mem h.mem).not ?_
  rw [← map_mul, Ideal.mem_quotient_iff_mem_sup, sup_comm]
theorem VerticalConstants.ker_stalk : RingHom.ker ((algebraMap _ A).comp (Ideal.Quotient.mk I)) = sat I 𝔭 := Ideal.ext fun r => by simpa using mem_stalk A h ⊥ r

theorem VerticalConstants.stalk (m : 𝔭.comap f = maximalIdeal _) [IsLocalRing (Ser O σ ⧸ 𝔠)] : ∃ _ : Algebra (Ser O σ ⧸ 𝔠) A, Module.Flat (Ser O σ ⧸ 𝔠) A ∧
    ((maximalIdeal (Ser O σ ⧸ 𝔠)).map (algebraMap _ A)).IsPrime ∧ ∀ x, algebraMap _ A (Ideal.Quotient.mk 𝔠 x) = algebraMap _ A (Ideal.Quotient.mk I (f x)) := by
  obtain ⟨_, e⟩ : ∃ _ : Algebra (Ser O σ ⧸ 𝔠) A, algebraMap _ A = (algebraMap _ A).comp (Ideal.quotientMap I f.toRingHom h.le) := ⟨RingHom.toAlgebra _, rfl⟩
  have e' (x) : algebraMap _ A (Ideal.Quotient.mk 𝔠 x) = algebraMap _ A (Ideal.Quotient.mk I (f x)) := by rw [e]; rfl
  have mem (J : Ideal _) (r) : algebraMap _ A (Ideal.Quotient.mk I r) ∈ (J.map (Ideal.Quotient.mk 𝔠)).map (algebraMap _ A) ↔ r ∈ sat (I ⊔ J.map f) 𝔭 := by
    rw [e, ← Ideal.map_map, Smo.map_quot, mem_stalk A h]
  have su (x : A) : ∃ r u, IsUnit u ∧ x = algebraMap _ A (Ideal.Quotient.mk I r) * u := by
    obtain ⟨⟨⟨r⟩, u⟩, q⟩ := IsLocalization.surj (𝔭.map (Ideal.Quotient.mk I)).primeCompl x
    exact ⟨r, _, (IsLocalization.map_units A u).unit⁻¹.isUnit, (Units.eq_mul_inv_iff_mul_eq _).2 q⟩
  refine ⟨‹_›, flat_of_colon fun J a x k => ?_, ?_, e'⟩
  · obtain ⟨r, u, hu, rfl⟩ := su x
    obtain ⟨a, rfl⟩ := mk_surjective a
    rw [Algebra.smul_def (A := A), e', ← mul_assoc, ← map_mul, ← map_mul, ← J.map_comap_of_surjective _ mk_surjective] at k
    rw [← (J.colon _).map_comap_of_surjective _ mk_surjective]
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.mul_unit_mem_iff_mem _ hu, mem] at k ⊢
    exact h.cancel (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)) (by simp [mul_comm]) k
  have s := h.sup m.ge
  rw [sup_of_le_right ((h.le.trans (Ideal.comap_mono h.mem)).trans m.le)] at s
  have q := (s.regAt' (inferInstanceAs (IsRegularLocalRing (ResidueField (Ser O σ))))).isPrime_sat
  rw [← map_maximalIdeal_of_surjective _ (mk_surjective (I := 𝔠))]
  refine ⟨fun t => q.one_notMem ((mem ..).1 (t.ge trivial)), fun {x y} => ?_⟩
  obtain ⟨x, u, hu, rfl⟩ := su x
  obtain ⟨y, v, hv, rfl⟩ := su y
  rw [mul_mul_mul_comm, Ideal.mul_unit_mem_iff_mem _ (hu.mul hv), Ideal.mul_unit_mem_iff_mem _ hu, Ideal.mul_unit_mem_iff_mem _ hv,
    ← map_mul, ← map_mul, mem, mem, mem]
  exact q.mem_or_mem
end

include O in
theorem VerticalConstants.charZero [IsDomain B] (h : (p : B) ≠ 0) : CharZero B :=
  charZero_of_injective_algebraMap (R := O) ((RingHom.injective_iff_ker_eq_bot _).2 <| by_contra fun k =>
    h (by simpa using (eq_maximalIdeal ((RingHom.ker_isPrime _).isMaximal k)).ge (IsScal.p_mem (O := O))))
theorem VerticalConstants.exists_stalk [IsNoetherianRing B] (𝔮 : Ideal B) [𝔮.IsPrime] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra B A), IsLocalization.AtPrime A 𝔮 ∧ IsLocalRing A ∧ IsNoetherianRing A :=
  ⟨Localization.AtPrime 𝔮, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

variable (h : SmoothAt f 𝔠 I 𝔭) (q : 𝔠.IsPrime) (h0 : (p : Ser O σ) ∉ 𝔠) (m : 𝔭.comap f = maximalIdeal _)
include h q h0 m
theorem SmoothAt.isPrime_sat : (sat I 𝔭).IsPrime := by
  have := h.cnl; have := this.isLocalRing; have := h.isCompleteNoetherianLocal_quotient₄; have := h.prime_map
  have := VerticalConstants.charZero (O := O) (B := Ser O σ ⧸ 𝔠) (mt eq_zero_iff_mem.1 h0)
  obtain ⟨A, _, _, _, _, _⟩ := VerticalConstants.exists_stalk (𝔭.map (Ideal.Quotient.mk I))
  obtain ⟨_, _, _, -⟩ := VerticalConstants.stalk A h m
  have := (VerticalConstants.res_ser.map _ (mkₐ_surjective O 𝔠)).isDomain A p
  rw [← VerticalConstants.ker_stalk A h]; exact RingHom.ker_isPrime _
theorem SmoothAt.exists_of_vertical {Y} (e : Y = sat I 𝔭) {a b} (hb : b ∉ Y)
    (H : ∀ d ∈ Tan (mkₐ O Y) (Y ∪ Set.range f), Ideal.Quotient.mk Y b * d a = Ideal.Quotient.mk Y a * d b) : ∃ a', ∃ b' ∉ 𝔠, a * f b' - b * f a' ∈ Y := by
  have := h.cnl; have := this.isLocalRing; have := h.isCompleteNoetherianLocal_quotient₄; have := h.prime_map
  have := VerticalConstants.charZero (O := O) (B := Ser O σ ⧸ 𝔠) (mt eq_zero_iff_mem.1 h0)
  have : Y.IsPrime := e ▸ h.isPrime_sat q h0 m
  have le : I ≤ Y := e ▸ le_sat h.prime
  obtain ⟨A, _, _, _, _, _⟩ := VerticalConstants.exists_stalk (𝔭.map (Ideal.Quotient.mk I))
  have ker (r) : r ∈ Y ↔ algebraMap _ A (Ideal.Quotient.mk I r) = 0 := by rw [e, ← VerticalConstants.ker_stalk A h]; rfl
  have vert (d) (hd : Smo.Der (.id _) d) (c : ∀ x, d (Ideal.Quotient.mk I (f x)) = 0) :
      algebraMap _ A (Ideal.Quotient.mk I b * d (Ideal.Quotient.mk I a) - Ideal.Quotient.mk I a * d (Ideal.Quotient.mk I b)) = 0 := by
    have hD : Smo.Der (mkₐ O Y).toRingHom fun r => factor le (d (Ideal.Quotient.mk I r)) := ⟨by simp [hd.add], by simp [hd.mul]⟩
    obtain ⟨D, t, r⟩ := hD.tan (s := Y ∪ Set.range f) (fun a => by rw [← f.commutes, c, map_zero]) (by
      rintro x (k | ⟨x, rfl⟩)
      swap; · rw [c, map_zero]
      obtain ⟨u, hu, z⟩ := (mem_sat h.prime).1 (e.le k)
      have := (hD.mul u x).symm
      rw [eq_zero_iff_mem.2 z] at this
      simpa [VerticalConstants.der_zero hd, eq_zero_iff_mem.2 k, mt eq_zero_iff_mem.1 fun k => hu (sat_le h.prime h.mem le_rfl (e.le k))] using this)
    refine (mk_surjective.forall (p := fun x => factor le x = 0 → algebraMap _ A x = 0)).2 (fun x z => (ker x).1 (eq_zero_iff_mem.1 z)) _ ?_
    simpa [r, sub_eq_zero] using H D t
  obtain ⟨_, _, _, c⟩ := VerticalConstants.stalk A h m
  obtain ⟨a', b', ne, r⟩ := (VerticalConstants.res_ser.map _ (mkₐ_surjective O 𝔠)).exists_rel p (a := algebraMap _ A (Ideal.Quotient.mk I a)) (mt (ker b).2 hb)
    fun Ω _ _ _ ψ φ al k => by
      replace k (x) := c x ▸ k (Ideal.Quotient.mk 𝔠 x)
      exact (VerticalConstants.res_ser.map _ (mkₐ_surjective O I)).vertical p h.jac ⟨φ.comp (algebraMap _ A), fun a => by simpa using k (algebraMap O _ a)⟩
        (fun x z => by_contra fun n => ((IsLocalization.map_units (M := (𝔭.map (Ideal.Quotient.mk I)).primeCompl) A ⟨x, n⟩).map φ).ne_zero z)
        (mk_surjective.forall.2 fun x => (congrArg (IsAlgebraic O) (k x)).mpr (al _))
        fun d hd c => (congrArg φ (vert d hd fun x => c (Ideal.Quotient.mk 𝔠 x))).trans φ.map_zero
  obtain ⟨a', rfl⟩ := mk_surjective a'
  obtain ⟨b', rfl⟩ := mk_surjective b'
  refine ⟨a', b', mt eq_zero_iff_mem.2 ne, ?_⟩
  simp only [ker, Algebra.smul_def, c, map_sub, map_mul] at r ⊢
  linear_combination r

end ArtinAllFields.EF
