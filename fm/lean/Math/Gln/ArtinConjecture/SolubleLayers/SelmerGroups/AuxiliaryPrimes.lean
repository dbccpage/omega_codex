import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes.ExtendLocalCharacters
namespace ArtinSoluble.Aux
open DiscreteCohomology Dual AuxiliaryPrimeExistence₃

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {T : Set (Place p)} {𝒜 : Set (𝔾 p)}

theorem AuxiliaryPrimeExistence₃.exists_tau_char {q : Marked p} (hq : q.IsDeep K) :
    ∃ f : ↥(q.w.D ⊓ K) →ₜ* Multiplicative ℤ_[p], ∀ h, f ⟨q.τ, h⟩ = .ofAdd 1 := by
  obtain ⟨f, hf, -⟩ := hq.exists_coords
  exact ⟨(mulHom (AddMonoidHom.fst _ _) continuous_fst).comp f, fun h => by
    rw [ContinuousMonoidHom.comp_toFun, hf _ rfl]; rfl⟩

theorem AuxiliaryPrimeExistence₃.unram_of_orth (hp : p ≠ 2) {q : Marked p} (hq : q.IsDeep K) {n : ℕ} {h}
    (hh : h ∈ Z1 (mu K n) q.w.D) (ho : Orth q.w q.w.I h) : ∀ g : K.toSubgroup, ↑g ∈ q.w.I → h g = 0 := by
  have act (g : K.toSubgroup) (hg : ↑g ∈ q.w.D) (x) : mu K n g x = x := by
    simp [epsMod_apply, mem_epsKer.1 (hq.deep.2 ⟨hg, g.2⟩)]
  let Z := Z1 (triv K n) q.w.D
  have dual (x : Z) : x.1 ∈ Z1 (mu K n) q.w.D := ⟨x.2.1, fun a b ha hb => by rw [act a ha]; exact x.2.2 a b ha hb⟩
  obtain ⟨h, rfl⟩ : ∃ k : Z, k.1 = h := ⟨⟨h, hh.1, fun a b ha hb => by rw [hh.2 a b ha hb, act a ha]; rfl⟩, rfl⟩
  let P : Z →+ Z →+ ZMod (p ^ n) := .mk' (fun x => .mk' (fun y => pair q.w AddMonoidHom.mul x.1 y.1)
    fun a b => pair_add_right AuxiliaryPrimeExistence₃.isPairing x.2 (dual a) (dual b))
    fun a b => AddMonoidHom.ext fun y => pair_add_left AuxiliaryPrimeExistence₃.isPairing a.2 b.2 (dual y)
  have skew (x y : Z) : P y x = - P x y := by
    have := pair_flip AuxiliaryPrimeExistence₃.isPairing x.2 (dual y)
    rwa [show (AddMonoidHom.mul (R := ZMod (p ^ n))).flip = AddMonoidHom.mul by ext a b; exact mul_comm b a] at this
  let τ : K.toSubgroup := ⟨q.τ, hq.isTau.1.2⟩
  have hτ : ↑τ ∈ q.w.D := q.w.I_le_D hq.isTau.1.1
  have un (x : Z) (hx : x.1 τ = 0) (g : K.toSubgroup) (hg : ↑g ∈ q.w.I) : x.1 g = 0 := by
    obtain ⟨N, hc, hN⟩ := exists_zeros x.2
    exact (hN g (q.w.I_le_D hg)).1 (hq.isTau.I_le hq.moving hc ((hN τ hτ).2 hx) ⟨hg, g.2⟩)
  obtain ⟨t, ht⟩ : ∃ t : Z, t.1 τ = 1 := by
    obtain ⟨f, hf⟩ := exists_tau_char hq
    refine ⟨⟨_, coc_mem_Z1_triv ((red p n).comp f)⟩, (coc_apply_eq_toAdd _ hτ).trans ?_⟩
    exact (congrArg (fun x => (red p n x).toAdd) (hf _)).trans (map_one (PadicInt.toZModPow n))
  have tt : P t t = 0 := ((ZMod.isUnit_iff_coprime 2 (p ^ n)).2
    (((Nat.coprime_primes Nat.prime_two Fact.out).2 hp.symm).pow_right n)).mul_right_eq_zero.1
    (by push_cast; linear_combination skew t t)
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (h.1 τ)
  have key (y : Z) : P (a • t) y = 0 := by
    obtain ⟨b, hb⟩ := ZMod.intCast_surjective (y.1 τ)
    have u := un (y - b • t) (by simp [ht, hb])
    have e1 : P (y - b • t) h = 0 := ho _ (y - b • t).2 u
    have e2 : P (y - b • t) (h - a • t) = 0 := pair_eq_zero_of_unram AuxiliaryPrimeExistence₃.isPairing hq.moving.not_mem_pPlaces
      (y - b • t).2 (dual (h - a • t)) u (un (h - a • t) (by simp [ht, ha]))
    rw [map_sub (P _), e1, zero_sub, ← skew, map_sub, sub_eq_zero] at e2
    rw [e2, map_zsmul, map_zsmul, AddMonoidHom.smul_apply, tt, smul_zero, smul_zero]
  obtain ⟨m, hm⟩ := mem_B1_of_pair AuxiliaryPrimeExistence₃.isDual (a • t).2 fun y hy =>
    key ⟨y, hy.1, fun a b ha hb => by rw [hy.2 a b ha hb, act a ha]; rfl⟩
  exact un h (by simpa [ht, ha] using hm τ hτ)

theorem exists_onto (hp : p ≠ 2) (hK : TotallyComplex K.toSubgroup) (hT : IsLevel K T) (h𝒜 : Rich K 𝒜) :
    ∃ Q, IsAux K T 𝒜 Q ∧ (∀ w ∈ Q, w.IsDeep K) ∧ Onto K ℤ_[p] T Q := by
  obtain ⟨Q, hQ, hd, hk⟩ := exists_kills hT h𝒜
  refine ⟨Q, hQ, hd, .of_reps hT.toIsPrimeSet fun ι _ v hv f => ?_⟩
  obtain ⟨F, h1, h2⟩ := extend_padic hp hK hT hQ.primeSet hQ.disjoint hv (fun _ => .univ) 1
    (fun n h hh hB _ => hk n h hh hB) f
  exact ⟨F, fun i x hx => (h1 i x hx trivial).trans (pow_one _), h2⟩

theorem exists_uniform (hp : p ≠ 2) (hK : TotallyComplex K.toSubgroup) (hT : IsLevel K T) (h𝒜 : Rich K 𝒜) :
    ∃ Q, IsAux K T 𝒜 Q ∧ (∀ w ∈ Q, w.IsDeep K) ∧ ∀ q : Marked p, q.IsDeep K → q.w ∉ Q →
      ∃ F : Cl K (Q ∪ q.w.prime K) →ₜ* Multiplicative ℤ_[p], F (cl K _ q.τ) = .ofAdd 1 := by
  obtain ⟨Q, hQ, hd, hk⟩ := exists_kills hT h𝒜
  refine ⟨Q, hQ, hd, fun q hq hqQ => ?_⟩
  have hP := isLevel_pPlaces K.toSubgroup
  obtain ⟨k, v, hv⟩ := hP.toIsPrimeSet.exists_reps
  have hu : IsReps K (q.w.prime K) fun _ : Unit => q.w :=
    ⟨fun _ => Place.mem_prime_self _ _, fun w hw => ⟨(), hw⟩, fun _ _ _ _ _ => rfl⟩
  obtain ⟨f, hf⟩ := exists_tau_char hq
  obtain ⟨F, h1, h2⟩ := extend_padic hp hK (hP.union (q.w.isPrimeSet_prime _)) hQ.primeSet
    (.union_left (hQ.disjoint.mono_left hT.pPlaces_subset) (Set.disjoint_left.2 (by
      rintro _ ⟨g, hg, rfl⟩; rwa [hQ.primeSet.stable.smul_mem_iff hg])))
    (reps_sum hv hu hP.stable (Set.disjoint_right.2 (by
      rintro _ ⟨g, hg, rfl⟩; simpa using hq.moving.not_mem_pPlaces)))
    (Sum.elim (fun _ => .univ) fun _ => q.w.I) 1 (fun n h hh hB ho => hk n h ⟨hh.1, fun w hw x hx => by
      have hwp : w ∉ pPlaces p := fun e => hw (hT.pPlaces_subset e)
      by_cases hwq : w ∈ q.w.prime K
      · obtain ⟨g, hg, rfl⟩ := hwq
        lift g to K.toSubgroup using hg
        have e := mu_cocycle hh.1 g (g⁻¹ * x * g)
        rw [unram_of_orth hp hq (Z1_anti le_top hh.1) (ho (.inr ())) (g⁻¹ * x * g) (Place.mem_I_smul.1 hx),
          show g * (g⁻¹ * x * g) = x * g by group, mu_cocycle hh.1] at e
        simpa [epsMod_apply, Place.eps_eq_one_of_mem_I hwp hx] using e
      · exact hh.2 w (not_or_intro hwp hwq) x hx⟩ hB) (Sum.rec (fun _ => 1) fun _ => f)
  simp only [pow_one] at h1
  obtain ⟨E, hE⟩ := exists_cl (S := Q ∪ q.w.prime K) F fun w hw => by
    by_cases hwp : w ∈ pPlaces p
    · obtain ⟨i, hi⟩ := hv.surj w hwp
      exact unram_of_mem_prime F hi fun x hx => h1 (.inl i) x ((v i).I_le_D hx) trivial
    · exact h2 w (by simp only [Set.mem_union] at hw ⊢; tauto)
  have hτ := hq.isTau.1
  exact ⟨E, (hE _ hτ.2).trans ((h1 (.inr ()) ⟨q.τ, hτ.2⟩ (q.w.I_le_D hτ.1) hτ.1).trans (hf _))⟩

theorem exists_onto_rat (hp : p ≠ 2) (hK : TotallyComplex K.toSubgroup) (hT : IsLevel K T)
    (h𝒜 : IsOpen 𝒜) (hne : ∃ a ∈ 𝒜, a ∈ K ∧ eps p a = 1) :
    ∃ Q, IsAux K T 𝒜 Q ∧ (∀ w ∈ Q, w.IsDeep K) ∧ Onto K ℚ_[p] T Q := by
  obtain ⟨a, ha, haK, he⟩ := hne
  obtain ⟨Q, hQ, hd, c, hc, hk⟩ := exists_kills_open hT h𝒜 ⟨a, haK⟩ ha he
  refine ⟨Q, hQ, hd, .of_reps hT.toIsPrimeSet fun ι _ v hv f => ?_⟩
  have _ (i) : CompactSpace ↥((v i).D ⊓ K) :=
    isCompact_iff_compactSpace.1 ((v i).isClosed_D.inter K.isClosed).isCompact
  have cf (i) : Continuous fun x => (f i x).toAdd := (f i).continuous
  obtain ⟨r, hr, hb⟩ := (isCompact_iUnion fun i => isCompact_range (cf i)).isBounded.exists_pos_norm_le
  obtain ⟨d, hd⟩ := NormedField.exists_lt_norm ℚ_[p] r
  have d0 : d ≠ 0 := norm_pos_iff.1 (hr.trans hd)
  let g (i x) : ℤ_[p] := ⟨(f i x).toAdd / d, by
    rw [norm_div, div_le_one (hr.trans hd)]; exact (hb _ (Set.mem_iUnion.2 ⟨i, x, rfl⟩)).trans hd.le⟩
  have hg (i x) : (g i x : ℚ_[p]) = (f i x).toAdd / d := rfl
  have cg (i) : Continuous (g i) := ((cf i).div_const d).subtype_mk _
  have ag (i x y) : g i (x * y) = g i x + g i y := PadicInt.ext (by simp [hg, add_div])
  obtain ⟨F, h1, h2⟩ := extend_padic hp hK hT hQ.primeSet hQ.disjoint hv (fun _ => .univ) c
    (fun n h hh hB _ => hk n h hh hB) fun i => ⟨MonoidHom.mk' (fun x => .ofAdd (g i x)) (ag i), cg i⟩
  refine ⟨(mulHom ((AddMonoidHom.mulLeft (d / c)).comp (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom)
    (by exact continuous_const.mul continuous_subtype_val)).comp F, fun i x hx => ?_, fun w hw x hx => ?_⟩
  · rw [ContinuousMonoidHom.comp_toFun, h1 i x hx trivial]
    change d / c * ((c • g i _ : ℤ_[p]) : ℚ_[p]) = (f i _).toAdd
    rw [nsmul_eq_mul, PadicInt.coe_mul, hg, PadicInt.coe_natCast]
    have : (c : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hc
    field_simp
  · rw [ContinuousMonoidHom.comp_toFun, h2 w hw x hx, map_one]

theorem grunwald_wang (hp : p ≠ 2) (hK : TotallyComplex K.toSubgroup) (hT : IsLevel K T) (n : ℕ)
    (h𝒜 : Generates (K.toSubgroup ⊓ (epsMod p n).ker) 𝒜) :
    ∃ Q, IsAux K T 𝒜 Q ∧ Onto K (ZMod (p ^ n)) T Q := by
  obtain ⟨s, hs, hA, hdet⟩ := finite_detect (isFin_mu (n := n)) hT.toIsPrimeSet h𝒜
  obtain ⟨Q, hQ, -, h0⟩ := exists_primes hT hs fun a ha => (hA a ha).1
  refine ⟨Q, hQ, .of_reps hT.toIsPrimeSet fun ι _ v hv f => ?_⟩
  obtain ⟨F, hF, e⟩ := extend_mod hK hT hQ.primeSet hQ.disjoint hv (fun _ => .univ) f fun h hh hB _ i => by
    obtain ⟨m, hm⟩ := coboundary_of_vanish hp ((epsMod p n).comp K.toSubgroup.subtype) (mu_cocycle hh.1)
      (hdet h hh fun a ha => h0 n h hh hB a ha (hA a ha).2)
    exact pair_eq_zero_right AuxiliaryPrimeExistence₃.isPairing (coc_mem_Z1_triv _) ⟨m, fun g _ => by rw [mu_apply]; exact hm g⟩
  exact ⟨⟨MonoidHom.mk' (fun g => .ofAdd (F g)) fun a b => hF.1.2 a b trivial trivial,
    ((locConst hF.1.1).comp Multiplicative.ofAdd).continuous⟩, fun i x hx => e i x hx trivial, hF.2⟩

end ArtinSoluble.Aux
