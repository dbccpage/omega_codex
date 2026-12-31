import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Identities
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.SliceHypotheses

noncomputable section

namespace ArtinSoluble.Z

open Filter Ultra Topology Iwasawa IsLocalRing

section
variable {F : Type} [NormedField F] [IsUltrametricDist F] {a : ultrametricIntegerRing F}

theorem ultrametricIntegerRing.mem_span_pow (h : (a : F) ≠ 0) (n : ℕ) (b : ultrametricIntegerRing F) : b ∈ Ideal.span {a} ^ n ↔ ‖(b : F)‖ ≤ ‖(a : F)‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨?_, fun k => ⟨⟨b / a ^ n, ?_⟩, Subtype.ext (mul_div_cancel₀ _ (pow_ne_zero n h)).symm⟩⟩
  · rintro ⟨c, rfl⟩; simpa using mul_le_of_le_one_right (a := ‖(a : F)‖ ^ n) (by positivity) c.2
  · change ‖_‖ ≤ 1; rw [norm_div, norm_pow]; exact div_le_one_of_le₀ k (by positivity)

theorem ultrametricIntegerRing.isAdicComplete [CompleteSpace F] (h : (a : F) ≠ 0) (h1 : ‖(a : F)‖ < 1) :
    IsAdicComplete (Ideal.span {a}) (ultrametricIntegerRing F) := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1
  have e : ∀ (n : ℕ) (b c : ultrametricIntegerRing F), b ≡ c [SMOD (Ideal.span {a} ^ n • ⊤ : Ideal (ultrametricIntegerRing F))] ↔
      dist (b : F) c ≤ ‖(a : F)‖ ^ n := fun n b c => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ultrametricIntegerRing.mem_span_pow h, dist_eq_norm]; rfl
  refine { haus' := fun b hb => ?_, prec' := fun f hf => ?_ }
  · exact Subtype.ext (dist_le_zero.1 (ge_of_tendsto' t fun n => (e _ _ _).1 (hb n)))
  · obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_tendsto_0' (s := fun n => (f n : F)) _ (fun n m k => (e _ _ _).1 (hf k)) t)
    exact ⟨⟨z, le_of_tendsto' hz.norm fun n => (f n).2⟩, fun n => (e _ _ _).2 <|
      le_of_tendsto (tendsto_const_nhds.dist hz) ((eventually_ge_atTop n).mono fun m k => (e _ _ _).1 (hf k))⟩

theorem ultrametricIntegerRing.exists_ideal [CompleteSpace F] {a : F} (h : a ≠ 0) (h1 : ‖a‖ < 1) :
    ∃ J : Ideal (ultrametricIntegerRing F), IsAdicComplete J (ultrametricIntegerRing F) ∧ ∀ b : ultrametricIntegerRing F, ‖(b : F)‖ < 1 → b ∈ J.radical := by
  refine ⟨_, ultrametricIntegerRing.isAdicComplete (a := ⟨a, h1.le⟩) h h1, fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h) hb
  exact ⟨n, by simpa using (ultrametricIntegerRing.mem_span_pow (a := ⟨a, h1.le⟩) h 1 (b ^ n)).2 (by simpa using hn.le)⟩
end

variable {p : ℕ} [Fact p.Prime] {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G]
  {B : Base p} {L : LimitField p} {π : ℕ → Form} {S : Set (Place p)} {star : Bool}
  {η : L.toSubgroup →ₜ* ℤ_[p]ˣ} {γ : L.toSubgroup →ₜ* G} {X : Family B L A}

theorem Seq.exists_isMeas [IsTopologicalGroup G] [CompactSpace G] (h : Seq B L π S) (star) {η : L.toSubgroup → Ultra ℂ_[p]}
    (hη : IsLimFn S η) (h1 : ∀ g, ‖η g‖ ≤ 1) (hγ : UnrOut S γ) :
    ∃ Θ, B.IsMeas star π S (ultrametricIntegerRing (Ultra ℂ_[p])).subtype η γ Θ := by
  refine (Z.exists_isMeas (P := (· = (ultrametricIntegerRing (Ultra ℂ_[p])).subtype)) (π := fun _ => π) (fun a k => Subtype.ext (k _ rfl))
    (fun _ _ => h) hη hγ fun U c => ?_).imp fun _ k => k _ rfl
  exact ⟨⟨_, h.norm_le (star := star) (hη.ite hγ U c) (r := 1) fun g => by split_ifs <;> simp [h1]⟩, by rintro _ rfl; rfl⟩

theorem norm_ofPadicInt_le_one (a : ℤ_[p]) : ‖ofZp p a‖ ≤ 1 :=
  ((norm_const _).trans (norm_algebraMap' ℂ_[p] (a : ℚ_[p]))).trans_le a.2

variable [IsLocalRing A] [PComplete p A]

theorem Family.dvd_of_pts [IsFiniteZpModule p G] (X : Family B L A) {E Θ : Iwasawa A G} (hE : IsPrimitive E)
    (h : ∀ x ∈ X.pts, ∃ Θ' : Iwasawa (ultrametricIntegerRing (Ultra ℂ_[p])) G, ∀ ψ : FiniteOrderCharacter p G,
      ψ.ev x Θ = ψ.ev x E * ψ.ev (ultrametricIntegerRing _).subtype Θ') : E ∣ Θ := by
  have := X.complete
  have := X.isNoetherianRing
  obtain ⟨r, hr, k⟩ := hE.exists_remainder Θ
  suffices r = 0 by simpa [this] using hr
  obtain ⟨J, _, hJ⟩ := ultrametricIntegerRing.exists_ideal (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (norm_p_lt_one' (p := p))
  refine ext_of_ev X.dense fun x hx ψ => ?_
  obtain ⟨Θ', e⟩ := h x hx
  let y : A →+* ultrametricIntegerRing (Ultra ℂ_[p]) := x.codRestrict _ (X.norm_le hx)
  have := k _ y J (fun a ha => hJ _ (X.norm_lt x hx a ha)) ⟨Θ', ext_of_ev (P := (· = (ultrametricIntegerRing (Ultra ℂ_[p])).subtype))
    (fun a k => Subtype.ext (k _ rfl)) (by rintro _ rfl ψ; rw [map_mul, ψ.ev_mapCoeff, ψ.ev_mapCoeff]; exact e ψ)⟩
  exact (ψ.ev_mapCoeff (ultrametricIntegerRing _).subtype y r).symm.trans (by rw [this, map_zero, map_zero])

variable [Algebra ℤ_[p] A]

theorem Family.EulerDvd.dvd {w : Place p} {τ φ : L.toSubgroup} {δ : A} {P : Polynomial A} (hP : X.EulerDvd w τ φ δ P)
    (h : X.At S) {T} (hT : IsLevel L T) (hw : w ∉ T) (eS : S = T ∪ w.prime L) (hφ : w.IsFrob L φ)
    (hinf : ¬ IsOfFinOrder (toCl _ T φ)) (h0 : P.coeff 0 = 1) (hη : UnrOut T η) {χ : Cl L.toSubgroup S →* Aˣ}
    (hχ : AdicCont ⊥ χ) (hτ : δ * χ (toCl _ S τ) = 1) (h1 : χ (toCl _ S φ) = 1)
    (e : Iwasawa A (Cl L.toSubgroup S) →ₐ[A] Iwasawa A (Cl L.toSubgroup S))
    (he : ∀ g, e (of A g) = algebraMap A _ (χ g) * of A g) (k : T ⊆ S) :
    Polynomial.aeval (of A (toCl _ T φ)) (P.comp (.C (algebraMap ℤ_[p] A (η φ)) * .X)) ∣
      System.lower _ A k (e (X.meas star S η (toCl _ S))) := by
  have := System.zpFinite hT
  have := System.zpFinite h.level
  refine X.dvd_of_pts (isPrimitive_aeval hinf fun e => ?_) fun x hx => ?_
  · simpa [h0] using congrArg (Polynomial.coeff · 0) e
  let κ : L.toSubgroup →* Ultra ℂ_[p] := x.toMonoidHom.comp ((Units.coeHom A).comp (χ.comp (toCl _ S).toMonoidHom))
  have eκ : ∀ g, κ g = x (χ (toCl _ S g)) := fun _ => rfl
  have lc : IsLocallyConstant κ :=
    ((isLocallyConstant_of_ker (adicCont_bot.1 hχ)).comp fun a => x a.val).comp_continuous (toCl _ S).continuous
  obtain ⟨S', κ', π', v, Q, hS, eκ', tw, hv, hQ, hH⟩ := hP x hx S κ h.level lc
    (fun w hw g hg => by simp [eκ, unrOut_toCl w hw g hg]) (by rw [eκ, ← map_mul, hτ, map_one])
  have s := h.seq hx
  have s' := (s.of_field (tw.mono fun _ h => h.2.1.field)).of_level hT
  obtain ⟨Θ', hΘ⟩ := s'.exists_isMeas star hη.isLimFn_padicInt_char (fun _ => norm_ofPadicInt_le_one _) unrOut_toCl
  obtain ⟨Q, rfl⟩ := (Polynomial.mem_lifts _).1
    ((Polynomial.lifts_iff_coeff_lifts (f := (ultrametricIntegerRing (Ultra ℂ_[p])).subtype) Q).2 fun i => ⟨⟨_, hQ i⟩, rfl⟩)
  obtain ⟨c, ec⟩ : ∃ c : ultrametricIntegerRing (Ultra ℂ_[p]), c.1 = ofZp p (η φ) := ⟨⟨_, norm_ofPadicInt_le_one _⟩, rfl⟩
  refine ⟨Polynomial.aeval (of _ (toCl _ T φ)) (Q.comp (.C c * .X)) * Θ', fun ψ => ?_⟩
  let ψ' := ψ.comp (Cl.map (le_refl L.toSubgroup) k)
  have hc := (hχ.map x Ideal.map_bot.le).mul ψ'.adicCont
  have e1 : eval x ⊥ _ hc = (ψ'.ev x).comp e.toRingHom :=
    ringHom_ext ⊥ (by convert hc; ext g; exact eval_of _ _ _ hc g) (by simp) (by simp [he])
  have e2 := s.twist (star := star) hS lc.continuous eκ' (tw.mono fun _ h => h.1) (tw.mono fun _ h => h.2.1)
    (f := fun g => ofZp p (η g) * ψ.u (toCl _ T g)) ((hη.isLimFn_padicInt_char.mul (unrOut_toCl.isLimFn.comp
      ((isLocallyConstant_of_ker (adicCont_bot.1 ψ.adicCont)).comp Units.val).continuous)).mono k)
  have e3 := s'.norm_eval (star := star) (tw.mono fun _ h => h.2.2) hw hv hH hφ hη unrOut_toCl ψ
  rw [← eS, e2, ← (s'.isMeas_iff hη.isLimFn_padicInt_char unrOut_toCl).1 hΘ] at e3
  rw [System.lower, ψ.ev_push, map_mul, ψ.ev_aeval, ψ.ev_aeval]
  refine (DFunLike.congr_fun e1 _).symm.trans <|
    (s.eval_eq (hη.mono k).isLimFn_padicInt_char unrOut_toCl (h.isMeas (hη.mono k) unrOut_toCl x hx) _ _).trans <|
    (congrArg _ (funext fun g => ?_)).trans (e3.trans ?_)
  · simp [eκ, ψ', show Cl.map le_rfl k (toCl _ S g) = toCl _ T g from DFunLike.congr_fun (map_comp_toCl le_rfl k) g,
      mul_left_comm]
  · simp [eκ, ec, h1, Polynomial.map_comp, X.map_algebraMap_padicInt₂ hx, mul_assoc]

theorem Family.EulerDvd.mem_span {q : Marked p} (hq : q.IsDeep L) {δ : A} {P : Polynomial A}
    (hP : X.EulerDvd q.w ⟨q.τ, hq.isTau.1.2⟩ ⟨q.φ, hq.isFrob.1⟩ δ P) (h : X.At S) (hw : q.w ∈ S)
    (free : IsFreeFamily p ![cl L S q.τ, cl L S q.φ]) {n : ℕ} (hδ : δ ^ p ^ n = 1) (h0 : P.coeff 0 = 1)
    (hη : UnrOut (pPlaces p) η) : X.meas star S η (toCl _ S) ∈ Ideal.span {algebraMap A _ δ * of A (cl L S q.τ) - 1,
      Polynomial.aeval (of A (cl L S q.φ)) (P.comp (.C (algebraMap ℤ_[p] A (η ⟨q.φ, hq.isFrob.1⟩)) * .X))} := by
  have := X.complete
  let T := S \ ⋃ i ∈ ({()} : Finset Unit), q.w.prime L
  have eT : T = S \ q.w.prime L := by simp [T, Set.iUnion_const]
  have hT : IsLevel L T := eT ▸ ⟨h.level.diff (q.w.isPrimeSet_prime _).stable, Set.subset_diff.2 ⟨h.level.pPlaces_subset,
    System.disjoint_prime (isLevel_pPlaces _).stable hq.moving.not_mem_pPlaces⟩⟩
  have k : T ⊆ S := Set.diff_subset
  have := System.zpFinite hT
  have := System.zpFinite h.level
  have ker : ∀ r, System.lower L.toSubgroup A k r = 0 → of A (cl L S q.τ) - 1 ∣ r := fun r hr => by
    simpa [augIdeal, Ideal.mem_span_singleton] using System.ker_lower_le (Q := fun _ : Unit => q) h.level (fun _ => hq) {()} hT hr
  obtain ⟨a, a1, a2⟩ := free 0
  obtain ⟨b, b1, b2⟩ := free 1
  replace a1 : a (cl L S q.τ) = _ := a1
  replace a2 : a (cl L S q.φ) = 1 := a2 1 (by simp)
  replace b1 : b (cl L S q.φ) = _ := b1
  replace b2 : b (cl L S q.τ) = 1 := b2 0 (by simp)
  let md (n : ℕ) : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ n)) := (PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative
  have op : ∀ n (a : Cl L.toSubgroup S →ₜ* Multiplicative ℤ_[p]), IsOpen (((md n).comp a.toMonoidHom).ker : Set (Cl L.toSubgroup S)) :=
    fun n a => by
      convert (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := (p : ℝ) ^ (-n : ℤ))
        (zpow_ne_zero _ (NeZero.ne _))).preimage (continuous_toAdd.comp a.continuous)
      ext g
      rw [Set.mem_preimage, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]; rfl
  have hinf : ¬ IsOfFinOrder (cl L T q.φ) := fun hf => by
    obtain ⟨m, hm, e⟩ := hf.exists_pow_eq_one
    have := map_dvd (toGroupRing A _ (op m b)) (ker (of A (cl L S q.φ ^ m) - 1)
      (by rw [map_sub, push_of, map_pow, System.map_cl, e]; simp))
    rw [map_sub, map_sub, toGroupRing_of, toGroupRing_of, map_one, MonoidAlgebra.one_def,
      show (md m).comp b.toMonoidHom (cl L S q.τ) = 1 by simp [b2], sub_self, zero_dvd_iff, sub_eq_zero] at this
    have := congrArg Multiplicative.toAdd (MonoidAlgebra.of_injective (R := A) this)
    have : (m : ZMod (p ^ m)) = 0 := by simpa [b1, md] using this
    exact (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).not_ge (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff _ _).1 this))
  let χ₀ := (AddChar.zmodChar _ hδ).toMonoidHom.toHomUnits.comp ((md n).comp a.toMonoidHom)
  have hχ : ∀ J, AdicCont J χ₀⁻¹ := fun J => (AdicCont.of_isOpen_ker J
    (Subgroup.isOpen_mono (H₁ := ((md n).comp a.toMonoidHom).ker) (H₂ := χ₀.ker)
      (fun g hg => by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hg, map_one]) (op n a))).inv
  have hτ : δ * χ₀⁻¹ (cl L S q.τ) = 1 := Units.mul_inv_eq_one.2 <| by
    simpa [χ₀, a1, md] using (AddChar.zmodChar_apply' hδ 1).symm
  have hφ : χ₀⁻¹ (cl L S q.φ) = 1 := by simp [χ₀, a2]
  obtain ⟨e, he⟩ := exists_twist _ (PComplete.mem_maximalIdeal p A) _ (hχ _)
  obtain ⟨r, hr⟩ := hP.dvd (star := star) h hT (by simp [eT, q.w.mem_prime_self])
    (by rw [eT, Set.diff_union_of_subset (System.prime_subset h.level.stable hw)]) hq.isFrob (by rwa [← cl_of_mem]) h0
    (hη.mono hT.pPlaces_subset) (hχ ⊥) (by rwa [← cl_of_mem]) (by rwa [← cl_of_mem]) e.toAlgHom he k
  obtain ⟨r, rfl⟩ := push_surjective (Cl.map_surjective _ k) r
  generalize P.comp _ = P' at hr ⊢
  obtain ⟨t, ht⟩ := ker (e (X.meas star S η (toCl _ S)) - Polynomial.aeval (of A (cl L S q.φ)) P' * r) <| by
    rw [map_sub, map_mul, ← Polynomial.aeval_algHom_apply, System.lower_of, cl_of_mem hq.isFrob.1]
    exact sub_eq_zero.2 hr
  refine Ideal.mem_span_pair.2 ⟨e.symm t, e.symm r, e.injective ?_⟩
  have := congrArg (algebraMap A (Iwasawa A (Cl L.toSubgroup S))) hτ
  simp only [map_add, map_mul, map_sub, map_one, e.apply_symm_apply, e.commutes, ← Polynomial.aeval_algHom_apply, he, hφ,
    Units.val_one, one_mul] at this ⊢
  linear_combination -ht + t * of A (cl L S q.τ) * this

end ArtinSoluble.Z
