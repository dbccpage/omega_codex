import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.SpecialPoint
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFields.CyclicPatchedModules.S1
open ArtinSoluble ArtinAllFields ArtinAllFields.Fld ArtinAllFields.Fld.Lev Iwasawa IsLocalRing ArtinAllFields.EisensteinContinuation₃ ArtinAllFields.EisensteinContinuation₃.Sh ArtinAllFields.PointAux ArtinAllFields.Sheet
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n k N : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {g : R →+* R'} {D : R → R'} {x : Pt O (S.Tor N) R} [PComplete p R']
  {f : S.LevelClassGroup →* Multiplicative ℤ_[p]}

open MonoidAlgebra (single single_mul_single single_add one_def) in
theorem exists_dual {Q : Type} [CommGroup Q] (h : IsDer g D) (κ : Q → R') (add : ∀ a b, κ (a * b) = κ a + κ b) :
    ∃ Φ : MonoidAlgebra R Q →+* DualNumber (MonoidAlgebra R' Q), (∀ q r, (Φ (single q r)).fst = single q (g r)) ∧
      ∀ q r, (Φ (single q r)).snd = single q (D r - g r * κ q) := by
  have one : κ 1 = 0 := by simpa using add 1 1
  have k {L : Type} [CommRing L] (i : R' →+* L) (o : Q →* L) : ∃ Φ : MonoidAlgebra R Q →+* DualNumber L, (∀ q r, (Φ (single q r)).fst = i (g r) * o q) ∧
      ∀ q r, (Φ (single q r)).snd = i (D r - g r * κ q) * o q := by
    let ρ : R →+* DualNumber L := .mk' ⟨⟨fun r => .inl (i (g r)) + .inr (i (D r)), by ext <;> simp [h.one]⟩, fun _ _ => by ext <;> simp [h.mul] <;> ring⟩
      fun _ _ => by ext <;> simp [h.add]
    let χ : Q →* DualNumber L := ⟨⟨fun q => .inl (o q) - .inr (i (κ q) * o q), by simp [one]⟩, fun _ _ => by ext <;> simp [add] <;> ring⟩
    exact ⟨MonoidAlgebra.liftNCRingHom ρ χ fun _ _ => .all _ _, by simp [ρ, χ, RingHom.mk'], fun _ _ => by simp [ρ, χ, RingHom.mk']; ring⟩
  simpa only [← MonoidAlgebra.single_eq_algebraMap_mul_of] using k (algebraMap R' _) (MonoidAlgebra.of R' Q)

set_option maxHeartbeats 600000 in
theorem int_twist [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R'] [CharP R' p] (h : IsTwistingDerivation k g D f x) (hU : S.HasSplitArtinAndInjectiveUnits) (lt : k + 1 ≤ N)
    (near : S.Near (x.pull (head S k N))) (near' : S.Near ((x.pull (head S k N)).map g)) (θ : S.BoundedMeasures (x.pull (head S k N)).centre)
    {φ : F.G → ℤ_[p]} (fn : S.IsFn φ) :
    D (S.int (θ.L (x.pull (head S (k + 1) N))) φ) = g (S.int (θ.L (x.pull (head S (k + 1) N))) fun t => φ t * cls f t) := by
  have := near.pComplete
  obtain ⟨⟨a, ha⟩, rfl⟩ := fn
  rw [ContinuousMap.coe_mk, show (fun t => (a ∘ S.toCl) t * cls f t) = (fun s => a s * (f s).toAdd) ∘ S.toCl from rfl, int_comp, int_comp]
  change D (measureIntegral _ a) = _
  have hb : Continuous fun s => (f s).toAdd := continuous_hom f
  obtain ⟨U, ⟨c, hc⟩, c', hc'⟩ := ((eventually_exists_approximatesModPow ha 1).and (eventually_exists_approximatesModPow hb 1)).exists
  have hcc : ApproximatesModPow (fun s => a s * (f s).toAdd) 1 U fun s => c s * c' s := fun s => by
    have e : a s * (f s).toAdd - ((c s * c' s : ℤ) : ℤ_[p]) = (a s - c s) * (f s).toAdd + c s * ((f s).toAdd - c' s) := by push_cast; ring
    rw [e]; exact dvd_add ((hc s).mul_right _) ((hc' s).mul_left _)
  have hp : (p : R') ^ 1 = 0 := by rw [pow_one, CharP.cast_eq_zero]
  have int0 (m : ℤ) : D m = 0 := by
    change AddMonoidHom.mk' D h.der.add m = 0
    rw [← zsmul_one, map_zsmul]; simp [h.der.one]
  have hD (μ : Iwasawa R S.LevelClassGroup) : D (measureIntegral μ a) = D (riemannSum₂ c (Iwasawa.proj U μ)) := by
    obtain ⟨r, e⟩ := spec ha μ 1 U c hc
    rw [eq_add_of_sub_eq e, h.der.add, h.der.mul, pow_one, show (p : R) = ((p : ℤ) : R) by simp, int0]
    simp [CharP.cast_eq_zero R' p]
  rw [hD, hcc.map_measureIntegral_eq_riemannSum (ha.mul hb) g hp]
  let κ (q : (S.LevelClassGroup ⧸ U.toSubgroup)) : R' := c' q
  have hκ (s : S.LevelClassGroup) : padicIntHom p R' (f s).toAdd = κ s := hc'.val (padicIntHom p R') (.id _) hp s
  have add (q q' : (S.LevelClassGroup ⧸ U.toSubgroup)) : κ (q * q') = κ q + κ q' := by
    induction q using QuotientGroup.induction_on with | H s => induction q' using QuotientGroup.induction_on with | H s' =>
    rw [← QuotientGroup.mk_mul, ← hκ, ← hκ, ← hκ, map_mul, toAdd_mul, map_add]
  have one : κ 1 = 0 := by simpa using add 1 1
  obtain ⟨Φ, fΦ, hΦ⟩ := exists_dual h.der κ add
  have key (y : MonoidAlgebra R (S.LevelClassGroup ⧸ U.toSubgroup)) : riemannSum₂ c (Φ y).snd = D (riemannSum₂ c y) - g (riemannSum₂ (fun s => c s * c' s) y) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [h.der.zero]
    | add y y' hy hy' => simp only [map_add, TrivSqZeroExt.snd_add, h.der.add, hy, hy']; ring
    | single q r =>
      rw [hΦ, riemannSum_single, riemannSum_single, riemannSum_single, h.der.mul, int0]
      simp only [κ, map_mul, map_intCast, Int.cast_mul]; ring
  let P : Iwasawa R S.LevelClassGroup →+* DualNumber (MonoidAlgebra R' (S.LevelClassGroup ⧸ U.toSubgroup)) := Φ.comp (Iwasawa.proj U).toRingHom
  let G : Iwasawa R S.LevelClassGroup →+* (MonoidAlgebra R' (S.LevelClassGroup ⧸ U.toSubgroup)) := (TrivSqZeroExt.fstHom (MonoidAlgebra R' (S.LevelClassGroup ⧸ U.toSubgroup)) (MonoidAlgebra R' (S.LevelClassGroup ⧸ U.toSubgroup)) (MonoidAlgebra R' (S.LevelClassGroup ⧸ U.toSubgroup))).toRingHom.comp P
  have hP : IsDer G fun μ => (P μ).snd := ⟨fun μ ν => by simp, fun μ ν => by simp [G]; ring⟩
  have hG : G.comp (algebraMap R _) = (algebraMap R' (MonoidAlgebra R' (S.LevelClassGroup ⧸ U.toSubgroup))).comp g := RingHom.ext fun r => by
    simp [G, P, fΦ]
  have : PComplete p (MonoidAlgebra R' (S.LevelClassGroup ⧸ U.toSubgroup)) := .of_isNilpotent ⟨1, by rw [← map_natCast (algebraMap R' (MonoidAlgebra R' (S.LevelClassGroup ⧸ U.toSubgroup))), ← map_pow, hp, map_zero]⟩
  suffices z : (P (θ.L (x.pull (head S (k + 1) N)))).snd = 0 by
    have := key (Iwasawa.proj U (θ.L (x.pull (head S (k + 1) N))))
    rw [show (Φ (Iwasawa.proj U (θ.L (x.pull (head S (k + 1) N))))).snd = 0 from z, map_zero] at this
    exact sub_eq_zero.1 this.symm
  refine der_val hP θ ?_ ?_ fun ⟨t, s⟩ => ?_
  · rw [divTw_fst, head_trunc]; exact BoundedMeasures.over_iwasawa (near.over le_rfl) _
  · rw [divTw_fst, head_trunc, Pt.map_map, hG, ← Pt.map_map]
    have c := complete_of_finite near'.complete (show (algebraMap R' (MonoidAlgebra R' (S.LevelClassGroup ⧸ U.toSubgroup))).Finite from RingHom.finite_algebraMap.2 inferInstance)
    rwa [Ideal.map_map] at c
  have a₁ : head S (k + 1) N (S.trunc k t) = head S k N t := by
    funext i
    simp only [head_apply, Sd.trunc_apply, Fin.snoc]
    split_ifs <;> first | rfl | omega
  have e : tw k N f (head S (k + 1) N (S.trunc k t * (S.glob (Fin.last k) s)⁻¹)) = f s := by
    rw [show S.glob (Fin.last k) s = S.emb _ (S.sec s) from rfl]
    simp only [map_mul, map_inv, a₁, tw_head, head_emb lt, tw_emb, Fin.val_castLE, Fin.val_last, le_refl, if_true, one_mul, inv_inv, hU.artin_section]
  rw [← Pt.coe_chr, Pt.chr_pull, Pt.coe_chr, Pt.germ_of, divTw_apply]
  generalize S.trunc k t * (S.glob (Fin.last k) s)⁻¹ = u at e
  simp [mul_comm, P, hΦ, MonoidAlgebra.coe_algebraMap, MonoidAlgebra.single_mul_single, Pt.chr_pull, h.chr, e, hκ]

theorem spot_int {j : Fin (n + 1)} (σ : Spot Th S j) (hU : S.HasSplitArtinAndInjectiveUnits) (b : S.U₀) {φ : F.G → ℤ_[p]} (fn : S.IsFn φ) :
    (p : σ.Λ) ∣ σ.eis.der b (σ.π (S.int (σ.θ.L (σ.δ.pull (head S (j + 1 + 1) _))) φ)) -
      σ.π (S.int (σ.θ.L (σ.δ.pull (head S (j + 1 + 1) _))) fun x => φ x * (S.kummerClass b x).val) := by
  have := (spot_near σ).pComplete
  have := ((spot_near σ).map_finite (.of_surjective σ.π σ.onto)).pComplete
  obtain ⟨R, _, _, _, q, _, su, k⟩ := AdicCompletionLimits.exists_quot ((Ideal.span_singleton_le_iff_mem _).2 (PComplete.mem_maximalIdeal p σ.Λ))
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast q p).symm.trans (k.ge (Ideal.mem_span_singleton_self _)))
  obtain ⟨f, hf⟩ := exists_hom hU b
  have fk : S.IsFn fun t => ((S.kummerClass b t).val : ℤ_[p]) := by
    rw [hf]; exact isFn_val ⟨fun u v => by simp [(cls_mem f).1], fun u hu => by simp [(cls_mem f).2 u hu]⟩
  have e := map_dvd (q.comp σ.π) ((fn.mul fk).p_dvd_int_sub (σ.θ.L (σ.δ.pull (head S (j + 1 + 1) _))) (fn.mul (isFn_of_mem (cls_mem f)))
    fun t => by simp [hf, -ZMod.natCast_val]; exact .inl rfl)
  rw [map_natCast, CharP.cast_eq_zero, zero_dvd_iff, RingHom.map_sub, sub_eq_zero] at e
  rw [← Ideal.mem_span_singleton, ← k, RingHom.sub_mem_ker_iff]
  exact (int_twist (spot_tw σ q hf) hU (by omega) (spot_near σ) ((spot_near σ).map_finite (.of_surjective (q.comp σ.π) (su.comp σ.onto))) σ.θ fn).trans e.symm

end ArtinAllFields.CyclicPatchedModules.S1
