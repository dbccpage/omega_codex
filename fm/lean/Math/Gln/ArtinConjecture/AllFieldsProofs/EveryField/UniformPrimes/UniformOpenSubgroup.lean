import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.OpenSubgroupSplitting
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniformLevel
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

def OpenSubgroupSplitting.psi (p a N : ℕ) (x : ZMod (p ^ a)) : ZMod (p ^ N) := ((x.val * p ^ N / p ^ a : ℕ) : ZMod (p ^ N))

omit [Fact p.Prime] in
theorem OpenSubgroupSplitting.tors_dvd {a N : ℕ} (hp0 : 0 < p) {x : ZMod (p ^ a)} (hx : p ^ N • x = 0) : p ^ a ∣ x.val * p ^ N := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp0.ne'⟩
  have h : ((x.val * p ^ N : ℕ) : ZMod (p ^ a)) = 0 := by
    rw [nsmul_eq_mul, Nat.cast_pow] at hx
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_pow, mul_comm]
    exact hx
  exact (CharP.cast_eq_zero_iff (ZMod (p ^ a)) (p ^ a) _).1 h

omit [Fact p.Prime] in
theorem OpenSubgroupSplitting.psi_zero (a N : ℕ) : OpenSubgroupSplitting.psi p a N 0 = 0 := by simp [OpenSubgroupSplitting.psi]

omit [Fact p.Prime] in
theorem OpenSubgroupSplitting.psi_add {a N : ℕ} (hp0 : 0 < p) {x y : ZMod (p ^ a)} (hx : p ^ N • x = 0) (hy : p ^ N • y = 0) :
    OpenSubgroupSplitting.psi p a N (x + y) = OpenSubgroupSplitting.psi p a N x + OpenSubgroupSplitting.psi p a N y := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp0.ne'⟩
  have hpa : 0 < p ^ a := pow_pos hp0 a
  have hxy : p ^ N • (x + y) = 0 := by rw [smul_add, hx, hy, add_zero]
  obtain ⟨qx, hqx⟩ := OpenSubgroupSplitting.tors_dvd hp0 hx
  obtain ⟨qy, hqy⟩ := OpenSubgroupSplitting.tors_dvd hp0 hy
  obtain ⟨qz, hqz⟩ := OpenSubgroupSplitting.tors_dvd hp0 hxy
  have ex : x.val * p ^ N / p ^ a = qx := by rw [hqx, Nat.mul_div_cancel_left _ hpa]
  have ey : y.val * p ^ N / p ^ a = qy := by rw [hqy, Nat.mul_div_cancel_left _ hpa]
  have ez : (x + y).val * p ^ N / p ^ a = qz := by rw [hqz, Nat.mul_div_cancel_left _ hpa]
  simp only [OpenSubgroupSplitting.psi, ex, ey, ez]
  have hv : (x + y).val + p ^ a * ((x.val + y.val) / p ^ a) = x.val + y.val := by
    rw [ZMod.val_add, add_comm]; exact Nat.div_add_mod _ _
  have h2 : p ^ a * (qz + (x.val + y.val) / p ^ a * p ^ N) = p ^ a * (qx + qy) := by
    calc p ^ a * (qz + (x.val + y.val) / p ^ a * p ^ N)
        = (x + y).val * p ^ N + p ^ a * ((x.val + y.val) / p ^ a) * p ^ N := by rw [hqz]; ring
      _ = ((x + y).val + p ^ a * ((x.val + y.val) / p ^ a)) * p ^ N := by ring
      _ = x.val * p ^ N + y.val * p ^ N := by rw [hv, add_mul]
      _ = p ^ a * (qx + qy) := by rw [hqx, hqy]; ring
  have h3 := Nat.eq_of_mul_eq_mul_left hpa h2
  have h4 : ((qz + (x.val + y.val) / p ^ a * p ^ N : ℕ) : ZMod (p ^ N)) = ((qx + qy : ℕ) : ZMod (p ^ N)) := by rw [h3]
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, Nat.cast_add] at h4
  exact h4

omit [Fact p.Prime] in
theorem OpenSubgroupSplitting.psi_inj {a N : ℕ} (hp0 : 0 < p) {x : ZMod (p ^ a)} (hx : p ^ N • x = 0) (h0 : OpenSubgroupSplitting.psi p a N x = 0) :
    x = 0 := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp0.ne'⟩
  have hpa : 0 < p ^ a := pow_pos hp0 a
  have hpN : 0 < p ^ N := pow_pos hp0 N
  obtain ⟨q, hq⟩ := OpenSubgroupSplitting.tors_dvd hp0 hx
  have e : x.val * p ^ N / p ^ a = q := by rw [hq, Nat.mul_div_cancel_left _ hpa]
  simp only [OpenSubgroupSplitting.psi, e] at h0
  obtain ⟨r, hr⟩ := (CharP.cast_eq_zero_iff (ZMod (p ^ N)) (p ^ N) _).1 h0
  have h1 : x.val * p ^ N = p ^ a * r * p ^ N := by rw [hq, hr]; ring
  have h2 : x.val = p ^ a * r := Nat.eq_of_mul_eq_mul_right hpN h1
  have h3 : x.val < p ^ a := ZMod.val_lt x
  have hr0 : r = 0 := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exact h
    · exfalso; rw [h2] at h3; exact absurd h3 (not_lt.2 (Nat.le_mul_of_pos_right _ h))
  rw [hr0, mul_zero] at h2
  exact (ZMod.val_eq_zero x).1 h2

theorem OpenSubgroupSplitting.pmul_eq {a M N : ℕ} (hMN : M ≤ N) (x : ℤ_[p]) (v : ZMod (p ^ a)) (hv : p ^ M • v = 0) :
    pmul x v = (((PadicInt.toZModPow N x).val : ℕ) : ℤ) • v := by
  have hne : ({k | ∀ b : ZMod (p ^ a), p ^ k • b = 0} : Set ℕ).Nonempty :=
    ⟨a, fun b => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  have he : p ^ sInf {k | ∀ b : ZMod (p ^ a), p ^ k • b = 0} • v = 0 := Nat.sInf_mem hne v
  set e := sInf {k | ∀ b : ZMod (p ^ a), p ^ k • b = 0} with he_def
  have hpm : pmul x v = (PadicInt.toZModPow e x).val • v := rfl
  rw [hpm]
  have hd : p ^ (min e M) • v = 0 := by
    rcases min_choice e M with h | h <;> rw [h] <;> assumption
  have h1 : ((((PadicInt.toZModPow e x).val : ℕ) : ℤ) : ZMod (p ^ min e M)) =
      ((((PadicInt.toZModPow N x).val : ℕ) : ℤ) : ZMod (p ^ min e M)) := by
    have b1 := congrArg (fun f => f x) (PadicInt.zmod_cast_comp_toZModPow (p := p) (min e M) e (min_le_left _ _))
    have b2 := congrArg (fun f => f x)
      (PadicInt.zmod_cast_comp_toZModPow (p := p) (min e M) N ((min_le_right _ _).trans hMN))
    simp only [RingHom.comp_apply, ZMod.castHom_apply] at b1 b2
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_val, ZMod.natCast_val, b1, b2]
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  rw [← natCast_zsmul, ← sub_eq_zero, ← sub_smul, ← neg_sub, neg_smul, neg_eq_zero, ht, mul_comm, mul_smul,
    natCast_zsmul, hd, smul_zero]

theorem OpenSubgroupSplitting.exists_V {D : Setting p} [IsLocalRing R] (hp : ¬ IsUnit (p : R)) {I₁ 𝔟 J : Ideal R}
    {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) (cont : IsCont R ρ) (U₀ : LimitField p)
    (hU₀K : (U₀ : Subgroup (𝔾 p)) ≤ D.K.G) (N : ℕ) :
    ∃ V : LimitField p, (V : Subgroup (𝔾 p)) ≤ U₀ ∧
      ∀ M ≤ N, ∀ (a : ℕ) (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))),
        Dual.IsDual (adB hρ M) ρ' AddMonoidHom.eval → ∀ x : D.K.G, (x : 𝔾 p) ∈ V → ρ' x = 1 := by
  obtain ⟨V₁, hV₁⟩ := Aux.AuxiliaryPrimeExistence₃.exists_open (cont.eventually_mem_top N (1 : D.K.G))
  have hf1 : ∀ u : ℤ_[p]ˣ, PadicInt.toZModPow (N + 1) (u : ℤ_[p]) = 1 →
      PadicInt.toZModPow (N + 1) ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := fun u hu => by
    have h := congrArg (PadicInt.toZModPow (N + 1)) (Units.inv_mul u)
    rw [map_mul, hu, mul_one, map_one] at h
    exact h
  let V₂ : OpenSubgroup (𝔾 p) :=
    { carrier := {g | PadicInt.toZModPow (N + 1) (eps p g : ℤ_[p]) = 1}
      mul_mem' := fun {a b} ha hb => by
        show PadicInt.toZModPow (N + 1) (eps p (a * b) : ℤ_[p]) = 1
        rw [map_mul, Units.val_mul, map_mul]
        rw [show PadicInt.toZModPow (N + 1) (eps p a : ℤ_[p]) = 1 from ha,
          show PadicInt.toZModPow (N + 1) (eps p b : ℤ_[p]) = 1 from hb, one_mul]
      one_mem' := by show PadicInt.toZModPow (N + 1) (eps p 1 : ℤ_[p]) = 1; simp
      inv_mem' := fun {a} ha => by
        show PadicInt.toZModPow (N + 1) (eps p a⁻¹ : ℤ_[p]) = 1
        rw [map_inv]; exact hf1 _ ha
      isOpen' := by
        have hc : Continuous fun g : 𝔾 p => PadicInt.toZModPow (N + 1) (eps p g : ℤ_[p]) :=
          (Aux.continuous_red (N + 1)).comp (Units.continuous_val.comp (map_continuous (eps p)))
        exact (isOpen_discrete ({1} : Set (ZMod (p ^ (N + 1))))).preimage hc }
  let V : OpenSubgroup (𝔾 p) := U₀ ⊓ V₁.toOpenSubgroup ⊓ V₂
  have hVU : V ≤ U₀ := inf_le_left.trans inf_le_left
  have hV1 : V ≤ V₁.toOpenSubgroup := inf_le_left.trans inf_le_right
  have hV2 : V ≤ V₂ := inf_le_right
  refine ⟨V, fun x hx => hVU hx, ?_⟩
  intro M hM a ρ' hD x hx
  have hxinv : ((x⁻¹ : D.K.G) : 𝔾 p) ∈ (V : Subgroup (𝔾 p)) := by simpa using inv_mem hx
  have hI : ∀ u : D.K.G, (u : 𝔾 p) ∈ (V : Subgroup (𝔾 p)) → MatrixCongruent (I₁ ⊔ Ring.jacobson R ^ N) (ρ u) 1 :=
    fun u hu i k => by
      have h1 : MatrixCongruent (Ring.jacobson R ^ N) (ρ u) (ρ 1) := OpenSubgroupSplitting.of_mem_smul_top (hV₁ u (hV1 hu))
      have := add_mem (Ideal.mem_sup_right (h1 i k)) (Ideal.mem_sup_left (hρ.one i k))
      simpa [sub_add_sub_cancel] using this
  have hle : (I₁ ⊔ Ring.jacobson R ^ N) * 𝔟 ≤ lvl J M := by
    rw [Ideal.sup_mul]
    exact sup_le (hρ.le.trans le_sup_left) ((Ideal.mul_le.2 fun r hr s _ => Ideal.mul_mem_right _ _ hr).trans
      ((Ideal.pow_le_pow_right hM).trans le_sup_right))
  have had : ∀ m, adB hρ M x⁻¹ m = m := fun m => by
    apply Subtype.ext
    have hm : EntriesInIdealImage₂ 𝔟 (m : Mat n (R ⧸ lvl J M)) := m.2.1
    rw [adjointAction_apply₂, inv_inv, MCong.red_mul hle (hI _ hxinv) hm, red_one, one_mul, MCong.mul_red hle (hI _ hx) hm,
      red_one, mul_one]
  have : Fact (1 < p ^ (N + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  ext f m
  rw [OpenSubgroupSplitting.dual_apply hρ hD, had]
  have hv : p ^ M • f m = 0 := by rw [← map_nsmul, OpenSubgroupSplitting.pow_smul_eq_zero hp 𝔟 J M m, map_zero]
  have hx2 : PadicInt.toZModPow (N + 1) (eps p (x : 𝔾 p) : ℤ_[p]) = 1 := hV2 hx
  rw [OpenSubgroupSplitting.pmul_eq (hM.trans (Nat.le_succ N)) _ _ hv, hx2, ZMod.val_one, Nat.cast_one, one_smul]
  rfl

theorem OpenSubgroupSplitting.exists_W {D : Setting p} (A : D.Cls) [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)]
    (hp : ¬ IsUnit (p : R)) {I₁ 𝔟 J : Ideal R} (S : A.Level) {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ)
    (cont : IsCont R ρ) (U₀ : LimitField p) (hU₀K : (U₀ : Subgroup (𝔾 p)) ≤ D.K.G) (N : ℕ) :
    ∃ W : LimitField p, (W : Subgroup (𝔾 p)) ≤ U₀ ∧
      ∀ M ≤ N, ∀ (a : ℕ) (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))),
        Dual.IsDual (adB hρ M) ρ' AddMonoidHom.eval → ∀ y ∈ Dual.Z1S ρ' S.1.set,
          ∀ x : D.K.G, (x : 𝔾 p) ∈ W → y x = 0 ∧ ρ' x = 1 := by
  classical
  obtain ⟨V, hVU, hVρ⟩ := OpenSubgroupSplitting.exists_V hp hρ cont U₀ hU₀K N
  have hVK : (V : Subgroup (𝔾 p)) ≤ D.K.G := fun x hx => hU₀K (hVU hx)
  have hPV : IsPrimeSet (V : Subgroup (𝔾 p)) S.1.set :=
    ⟨fun g hg w hw => S.1.isLevel.stable g (hVK hg) w hw, S.1.isLevel.toIsPrimeSet.finite⟩
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ N) := ⟨pow_ne_zero _ hp0.ne'⟩
  let ρ1 : Representation ℤ (V : Subgroup (𝔾 p)) (ZMod (p ^ N)) := 1
  obtain ⟨H0, -⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := 𝔾 p) isOpen_univ (Set.mem_univ 1)
  have hfinV : DiscreteCohomology.IsFin p ρ1 := by
    refine ⟨inferInstance, fun m => ⟨H0, fun g _ => rfl⟩, ⟨N, fun m => ?_⟩⟩
    rw [nsmul_eq_mul, Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have hfin : Finite (Dual.Z1S ρ1 S.1.set) := Dual.finite_Z1S hfinV hPV
  have := Fintype.ofFinite (Dual.Z1S ρ1 S.1.set)
  choose U hU using fun χ : Dual.Z1S ρ1 S.1.set => χ.2.1.1
  let W : OpenSubgroup (𝔾 p) := (V : OpenSubgroup (𝔾 p)) ⊓ Finset.univ.inf (fun χ => (U χ).toOpenSubgroup)
  have hWV : W ≤ V := inf_le_left
  have hWU : ∀ χ, W ≤ (U χ).toOpenSubgroup := fun χ => inf_le_right.trans (Finset.inf_le (Finset.mem_univ χ))
  refine ⟨W, fun x hx => hVU (hWV hx), ?_⟩
  intro M hM a ρ' hD y hy x hx
  have hxV : (x : 𝔾 p) ∈ V := hWV hx
  refine ⟨?_, hVρ M hM a ρ' hD x hxV⟩
  have hc : ∀ u v : D.K.G, y (u * v) = y u + ρ' u (y v) :=
    fun u v => hy.1.2 u v (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hy1 : y 1 = 0 := DiscreteCohomology.Z1.map_one hy.1
  have htor : ∀ (v : D.K.G) (m : slB n 𝔟 (lvl J M)), p ^ N • (y v m) = 0 := by
    intro v m
    have hm : p ^ N • m = 0 := by
      rw [show p ^ N = p ^ (N - M) * p ^ M by rw [← pow_add]; congr 1; omega, mul_smul,
        OpenSubgroupSplitting.pow_smul_eq_zero hp 𝔟 J M m, smul_zero]
    rw [← map_nsmul, hm, map_zero]
  ext m
  let χ0 : ↥(V : Subgroup (𝔾 p)) → ZMod (p ^ N) := fun v => OpenSubgroupSplitting.psi p a N (y ⟨v, hVK v.2⟩ m)
  have hχ0 : χ0 ∈ Dual.Z1S ρ1 S.1.set := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨Uy, hUy⟩ := hy.1.1
      refine ⟨Uy, fun b u _ _ hu => ?_⟩
      have := hUy ⟨b, hVK b.2⟩ ⟨u, hVK u.2⟩ (Subgroup.mem_top _) (Subgroup.mem_top _) hu
      show OpenSubgroupSplitting.psi p a N (y (⟨b, hVK b.2⟩ * ⟨u, hVK u.2⟩) m) = OpenSubgroupSplitting.psi p a N (y ⟨b, hVK b.2⟩ m)
      rw [this]
    · intro b c _ _
      show OpenSubgroupSplitting.psi p a N (y (⟨b, hVK b.2⟩ * ⟨c, hVK c.2⟩) m) =
        OpenSubgroupSplitting.psi p a N (y ⟨b, hVK b.2⟩ m) + (1 : Representation ℤ (V : Subgroup (𝔾 p)) (ZMod (p ^ N))) b
          (OpenSubgroupSplitting.psi p a N (y ⟨c, hVK c.2⟩ m))
      rw [hc, hVρ M hM a ρ' hD _ b.2, Module.End.one_apply, AddMonoidHom.add_apply,
        OpenSubgroupSplitting.psi_add hp0 (htor _ m) (htor _ m), MonoidHom.one_apply, Module.End.one_apply]
    · intro w hw g hg
      show OpenSubgroupSplitting.psi p a N (y ⟨g, hVK g.2⟩ m) = 0
      rw [hy.2 w hw ⟨g, hVK g.2⟩ hg, AddMonoidHom.zero_apply, OpenSubgroupSplitting.psi_zero]
  have h1 := hU ⟨χ0, hχ0⟩ 1 ⟨x, hxV⟩ (Subgroup.mem_top _) (Subgroup.mem_top _) (hWU _ hx)
  have h2 : OpenSubgroupSplitting.psi p a N (y x m) = 0 := by
    have e1 : χ0 (1 * ⟨x, hxV⟩) = OpenSubgroupSplitting.psi p a N (y x m) := by
      rw [one_mul]
    have e2 : χ0 1 = 0 := by
      show OpenSubgroupSplitting.psi p a N (y 1 m) = 0
      rw [hy1, AddMonoidHom.zero_apply, OpenSubgroupSplitting.psi_zero]
    rw [← e1]
    exact h1.trans e2
  exact OpenSubgroupSplitting.psi_inj hp0 (htor x m) h2

theorem OpenSubgroupSplitting.key {D : Setting p} (A : D.Cls) [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)]
    (hp : ¬ IsUnit (p : R)) {I₁ 𝔟 J : Ideal R} (S : A.Level) {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ)
    (cont : IsCont R ρ) (unr : ∀ g ∈ inertiaOff D.K.G S.1.set, MatrixCongruent I₁ (ρ g) 1) :
    ∃ K₁ : LimitField p, (K₁ : Subgroup (𝔾 p)) ≤ D.K.G ∧ IsPrimeSet (K₁ : Subgroup (𝔾 p)) S.1.set ∧
      ∀ N : ℕ, ∃ L : LimitField p, IsGalPExt p (K₁ : Subgroup (𝔾 p)) (L : Subgroup (𝔾 p)) ∧
        UnramOutside (K₁ : Subgroup (𝔾 p)) (L : Subgroup (𝔾 p)) S.1.set ∧
        ∀ M ≤ N, ∀ (a : ℕ) (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))),
          Dual.IsDual (adB hρ M) ρ' AddMonoidHom.eval → ∀ y ∈ Dual.Z1S ρ' S.1.set,
            ∀ l : D.K.G, (l : 𝔾 p) ∈ (L : Subgroup (𝔾 p)) → y l = 0 := by
  obtain ⟨U₀, hU₀K, hU₀⟩ := OpenSubgroupSplitting.exists_U0 (D := D) (ρ := ρ) cont
  have hPS : IsPrimeSet (U₀ : Subgroup (𝔾 p)) S.1.set :=
    ⟨fun g hg w hw => S.1.isLevel.stable g (hU₀K hg) w hw, S.1.isLevel.toIsPrimeSet.finite⟩
  refine ⟨U₀, hU₀K, hPS, fun N => ?_⟩
  obtain ⟨W, hWU, hW⟩ := OpenSubgroupSplitting.exists_W A hp S hρ cont U₀ hU₀K N
  obtain ⟨k, hk⟩ := OpenSubgroupSplitting.exists_pow A hp S hρ U₀ hU₀K hU₀ N
  have hcoc : ∀ {M a : ℕ} {ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))}
      {y : D.K.G → (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))}, y ∈ Dual.Z1S ρ' S.1.set →
      ∀ u v : D.K.G, y (u * v) = y u + ρ' u (y v) :=
    fun hy u v => hy.1.2 u v (Subgroup.mem_top _) (Subgroup.mem_top _)
  let Q : D.K.G → Prop := fun x => ∀ M ≤ N, ∀ (a : ℕ)
    (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))),
    Dual.IsDual (adB hρ M) ρ' AddMonoidHom.eval → ∀ y ∈ Dual.Z1S ρ' S.1.set, y x = 0 ∧ ρ' x = 1
  let L : Subgroup (𝔾 p) :=
    { carrier := {x | ∃ hx : x ∈ D.K.G, x ∈ U₀ ∧ Q ⟨x, hx⟩}
      mul_mem' := by
        rintro u v ⟨hu, huU, huQ⟩ ⟨hv, hvU, hvQ⟩
        exact ⟨mul_mem hu hv, mul_mem huU hvU, fun M hM a ρ' hD y hy =>
          OpenSubgroupSplitting.pair_mul ρ' y (hcoc hy) (huQ M hM a ρ' hD y hy) (hvQ M hM a ρ' hD y hy)⟩
      one_mem' := ⟨one_mem _, one_mem _, fun M hM a ρ' hD y hy => OpenSubgroupSplitting.pair_one ρ' y (hcoc hy)⟩
      inv_mem' := by
        rintro u ⟨hu, huU, huQ⟩
        exact ⟨inv_mem hu, inv_mem huU, fun M hM a ρ' hD y hy =>
          OpenSubgroupSplitting.pair_inv ρ' y (hcoc hy) (huQ M hM a ρ' hD y hy)⟩ }
  have hLopen : IsOpen (L : Set (𝔾 p)) := by
    refine Subgroup.isOpen_mono (H₁ := (W : Subgroup (𝔾 p))) ?_ (OpenSubgroup.isOpen W)
    intro x hx
    exact ⟨hU₀K (hWU hx), hWU hx, fun M hM a ρ' hD y hy => hW M hM a ρ' hD y hy ⟨x, hU₀K (hWU hx)⟩ hx⟩
  let L' : LimitField p := ⟨L, hLopen⟩
  have hgal : IsGalPExt p (U₀ : Subgroup (𝔾 p)) (L' : Subgroup (𝔾 p)) := by
    refine ⟨hLopen, fun x hx => hx.2.1, ?_, ⟨k, fun h hh => ?_⟩⟩
    · rintro h hh u ⟨hu, huU, huQ⟩
      have hhK : h ∈ D.K.G := hU₀K hh
      exact ⟨mul_mem (mul_mem hhK hu) (inv_mem hhK), mul_mem (mul_mem hh huU) (inv_mem hh),
        fun M hM a ρ' hD y hy => OpenSubgroupSplitting.pair_conj ρ' y (hcoc hy) ⟨h, hhK⟩ (huQ M hM a ρ' hD y hy)⟩
    · have hhK : h ∈ D.K.G := hU₀K hh
      refine ⟨pow_mem hhK _, pow_mem hh _, fun M hM a ρ' hD y hy => ?_⟩
      have e : (⟨h ^ p ^ k, pow_mem hhK _⟩ : D.K.G) = (⟨h, hhK⟩ : D.K.G) ^ p ^ k := Subtype.ext (by simp)
      obtain ⟨h1, h0⟩ := hk M hM a ρ' hD y hy ⟨h, hhK⟩ hh
      rw [e]
      exact ⟨h0, h1⟩
  have hun : UnramOutside (U₀ : Subgroup (𝔾 p)) (L' : Subgroup (𝔾 p)) S.1.set := by
    rintro w hw x ⟨hxI, hxU⟩
    have hxK : x ∈ D.K.G := hU₀K hxU
    have hwp : w ∉ pPlaces p := fun h => hw (S.1.isLevel.pPlaces_subset h)
    refine ⟨hxK, hxU, fun M hM a ρ' hD y hy => ⟨hy.2 w hw ⟨x, hxK⟩ hxI, ?_⟩⟩
    exact OpenSubgroupSplitting.dual_eq_one hρ hD ⟨x, hxK⟩ (Place.eps_eq_one_of_mem_I hwp hxI) (unr _ ⟨w, hw, hxI⟩)
      (unr _ ⟨w, hw, inv_mem hxI⟩)
  refine ⟨L', hgal, hun, fun M hM a ρ' hD y hy l hl => ?_⟩
  obtain ⟨hl', _, hlQ⟩ := hl
  exact (hlQ M hM a ρ' hD y hy).1


end ArtinAllFieldsProofs.UniformLevel
