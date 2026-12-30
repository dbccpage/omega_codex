import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
import Gln.ArtinConjecture.AllFields.GaloisPoints.TorusMap
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.Gal.CharacterFamilies
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {g : F.G}

theorem mem_of_open {H : Subgroup F.G} (hc : IsClosed (H : Set F.G)) (hk : clKer F.G S.set ≤ H)
    (h : ∀ U : Subgroup F.G, IsOpen (U : Set F.G) → H ≤ U → commutator F.G ≤ U →
      (∃ m : ℕ, ∀ x, x ^ p ^ m ∈ U) → g ∈ U) : g ∈ H := by
  let π : F.G →* S.LevelClassGroup := (S.toCl).toMonoidHom
  have ker : π.ker = clKer F.G S.set := QuotientGroup.ker_mk' _
  have back : (H.map π).comap π = H := by
    rw [Subgroup.comap_map_eq, ker, sup_eq_left.2 hk]
  have e : (π ⁻¹' ((H.map π : Subgroup S.LevelClassGroup) : Set S.LevelClassGroup)) = (H : Set F.G) :=
    congrArg (fun K : Subgroup F.G => (K : Set F.G)) back
  have cl : IsClosed ((H.map π : Subgroup S.LevelClassGroup) : Set S.LevelClassGroup) :=
    (QuotientGroup.isQuotientMap_mk (N := clKer F.G S.set)).isClosed_preimage.1 (e.symm ▸ hc : IsClosed (π ⁻¹' _))
  suffices π g ∈ H.map π from back ▸ Subgroup.mem_comap.2 this
  have e := ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨H.map π, cl⟩
  rw [show H.map π = _ from e]
  refine Subgroup.mem_sInf.2 fun U hU => ?_
  refine h (U.comap π) (hU.1.preimage S.toCl.continuous) ?_ ?_ ?_
  · exact le_trans back.ge (Subgroup.comap_mono hU.2)
  · refine le_trans (Abelianization.commutator_subset_ker π) ?_
    exact fun x hx => by simp [MonoidHom.mem_ker.1 hx]
  · obtain ⟨m, hm⟩ := Cl.exists_pow_mem (⟨U, hU.1⟩ : OpenSubgroup S.LevelClassGroup)
    refine ⟨m, fun x => ?_⟩
    show π (x ^ p ^ m) ∈ U
    rw [map_pow]
    exact hm (π x)

theorem comm_mem {H : Subgroup F.G} (hk : clKer F.G S.set ≤ H) (x a : F.G) : x * a * x⁻¹ * a⁻¹ ∈ H :=
  hk (commutator_le_clKer (K := F.G) (S := S.set) (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top a)))

theorem exists_char {G : Type} [CommGroup G] [Nontrivial G] (N : ℕ) (h : ∀ x : G, x ^ p ^ N = 1) :
    ∃ f : G →* Multiplicative (ZMod p), f ≠ 1 := by
  let P : Subgroup G := (powMonoidHom p : G →* G).range
  have Pne : P ≠ ⊤ := fun top => by
    have surj : ∀ (k : ℕ) (a : G), ∃ x, x ^ p ^ k = a := by
      intro k
      induction k with
      | zero => exact fun a => ⟨a, by simp⟩
      | succ k ih =>
        intro a
        obtain ⟨y, rfl⟩ := ih a
        obtain ⟨x, rfl⟩ : y ∈ P := top ▸ Subgroup.mem_top y
        exact ⟨x, by simp [← pow_mul, pow_succ']⟩
    obtain ⟨a, ha⟩ := exists_ne (1 : G)
    obtain ⟨x, rfl⟩ := surj N a
    exact ha (h x)
  obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 Pne)
  have hp : ∀ a : Additive (G ⧸ P), p • a = 0 := fun a => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
    apply Additive.toMul.injective
    rw [toMul_nsmul, ← hy, ← QuotientGroup.mk_pow, toMul_zero, QuotientGroup.eq_one_iff]
    exact ⟨y, rfl⟩
  let instM : Module (ZMod p) (Additive (G ⧸ P)) := AddCommGroup.zmodModule (n := p) (G := Additive (G ⧸ P)) hp
  have pr : Module.Projective (ZMod p) (Additive (G ⧸ P)) := Module.Projective.of_basis (Module.Basis.ofVectorSpace (ZMod p) (Additive (G ⧸ P)))
  by_contra a
  simp only [not_exists, not_not] at a
  refine hx ((QuotientGroup.eq_one_iff x).1 (congrArg Additive.toMul
    ((@Module.forall_dual_apply_eq_zero_iff (Additive (G ⧸ P)) _ (ZMod p) _ _ pr (Additive.ofMul (QuotientGroup.mk x : G ⧸ P))).1 fun φ => ?_)))
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun (a ((AddMonoidHom.toMultiplicativeRight φ.toAddMonoidHom).comp (QuotientGroup.mk' P))) x)

theorem normal_of_clKer_le {H : Subgroup F.G} (hk : clKer F.G S.set ≤ H) : H.Normal :=
  ⟨fun a ha x => by simpa using H.mul_mem (comm_mem hk x a) ha⟩

theorem quot_comm {P : Subgroup F.G} [P.Normal] (hk : clKer F.G S.set ≤ P) (a b : F.G ⧸ P) : a * b = b * a := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  refine QuotientGroup.eq.2 ?_
  simpa [mul_assoc] using comm_mem hk y⁻¹ x⁻¹

theorem inertia_mem {H : Subgroup F.G} (hk : clKer F.G T.set ≤ H)
    (hI : ∀ v ∈ T.primes, v ∉ S.primes → ∀ x : F.G, ↑x ∈ v.place.I → x ∈ H) (hg : g ∈ inertiaOff F.G S.set) : g ∈ H := by
  obtain ⟨w, hw, i⟩ := hg
  by_cases t : w ∈ T
  · have st : ∀ U : F.Lev, (F.prime w).place ∈ U ↔ w ∈ U := fun U => by
      rw [← F.mover_smul]; exact U.isLevel.stable.smul_mem_iff (F.mover_mem w)
    let m : F.G := ⟨_, F.mover_mem w⟩
    have := hI (F.prime w) (T.mem_primes.2 ((st T).2 t)) (fun a => hw ((st S).1 (S.mem_primes.1 a))) (m * g * m⁻¹)
      (by rw [← F.mover_smul]; exact Place.conj_mem_I_smul.2 i)
    have N := normal_of_clKer_le hk
    simpa [mul_assoc] using N.conj_mem _ this m⁻¹
  · exact hk (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 w t i)

theorem clKer_le {H : Subgroup F.G} (hc : IsClosed (H : Set F.G)) (hk : clKer F.G T.set ≤ H)
    (hI : ∀ v ∈ T.primes, v ∉ S.primes → ∀ x : F.G, ↑x ∈ v.place.I → x ∈ H) : clKer F.G S.set ≤ H := fun g hg => by
  refine mem_of_open hc hk fun U o le co ex => Subgroup.mem_sInf.1 hg U ⟨o, co, ex, fun w hw x hx => ?_⟩
  exact le (inertia_mem hk hI ⟨w, hw, hx⟩)

theorem deep_prime {w : Place p} (h : w.IsDeep F.G) : Deep (F.prime w) := by
  have := h.smul (F.mover_mem w)
  rwa [F.mover_smul] at this

theorem conj_mem_Dec {w : Place p} {x : F.G} (hx : ↑x ∈ w.D) :
    (⟨_, F.mover_mem w⟩ : F.G) * x * (⟨_, F.mover_mem w⟩ : F.G)⁻¹ ∈ Dec (F.prime w) := by
  show _ ∈ (F.prime w).place.D
  rw [← F.mover_smul]
  exact Place.conj_mem_D_smul.2 hx

theorem deep_of_new {v : F.Prime} (hT : T.IsDeep) (hv : v ∈ T.primes) (h : v ∉ S.primes) : Deep v :=
  (hT _ (T.mem_primes.1 hv)).resolve_left fun a => h (S.mem_primes.2 (S.isLevel.pPlaces_subset a))

theorem ε_eq_one {v : F.Prime} (hv : Deep v) (hg : g ∈ Dec v) : F.ε g = 1 := hv.2 ⟨hg, g.2⟩

theorem homs_of_new {η : F.G → ZMod p} (hη : η ∈ T.homs (ZMod p))
    (h : ∀ v ∈ T.primes, v ∉ S.primes → ∀ x : F.G, ↑x ∈ v.place.I → η x = 0) : η ∈ S.homs (ZMod p) := by
  obtain ⟨a, c, u⟩ := T.mem_homs_zmod.1 hη
  let f : F.G →* Multiplicative (ZMod p) := .mk' (fun x => .ofAdd (η x)) a
  refine S.mem_homs_zmod.2 ⟨a, c, fun w hw x hx => ?_⟩
  have : x ∈ f.ker := inertia_mem (T := T) (S := S) (fun y hy => congrArg Multiplicative.ofAdd (hη.2 y hy))
    (fun v hv hv' y hy => congrArg Multiplicative.ofAdd (h v hv hv' y hy)) ⟨w, hw, hx⟩
  exact congrArg Multiplicative.toAdd this

theorem mem_of_l1 {V : Set F.Prime}
    (h1 : ∀ η ∈ S.homs (ZMod p), (∀ w ∈ V, ∀ x ∈ Dec w, η x = 0) → ∃ c : ZMod p, η = c • F.σ)
    {H : Subgroup F.G} (hc : IsClosed (H : Set F.G)) (hk : clKer F.G S.set ≤ H) (hd : ∀ w ∈ V, Deep w)
    (hV : ∀ w ∈ V, Dec w ≤ H) (hg : F.ε g = 1) : g ∈ H := by
  obtain ⟨c, cS, csur, cσ, c0, -⟩ := F.exists_cyc
  obtain ⟨cadd, ccont, -⟩ := S.mem_homs_padic.1 (cS S)
  let C : F.G →* Multiplicative ℤ_[p] := .mk' (fun x => .ofAdd (c x)) cadd
  refine mem_of_open hc hk fun U o le co ⟨N, hN⟩ => ?_
  have opn : IsOpen ((Ideal.span {(p : ℤ_[p]) ^ N} : Ideal ℤ_[p]) : Set ℤ_[p]) := by
    have : ((Ideal.span {(p : ℤ_[p]) ^ N} : Ideal ℤ_[p]) : Set ℤ_[p]) = Metric.closedBall 0 ((p : ℝ) ^ (-(N : ℤ))) := by
      ext x
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (PadicInt.norm_le_pow_iff_mem_span_pow x N).symm
    rw [this]; exact IsUltrametricDist.isOpen_closedBall _ (by simp [NeZero.ne p])
  let L : Subgroup F.G := (Ideal.span {(p : ℤ_[p]) ^ N}).toAddSubgroup.toSubgroup.comap C
  have L_mem : ∀ x, x ∈ L ↔ (p : ℤ_[p]) ^ N ∣ c x := fun x => Ideal.mem_span_singleton
  let V' := U ⊓ L
  have oV : IsOpen (V' : Set F.G) := o.inter (opn.preimage ccont)
  have kV : clKer F.G S.set ≤ V' := le_inf (hk.trans le) fun x hx => (L_mem x).2 (by simp [(cS S).2 x hx])
  have eV : ∀ x, x ^ p ^ N ∈ V' := fun x => ⟨hN x, (L_mem _).2 ⟨c x, by
    show Multiplicative.toAdd (C (x ^ p ^ N)) = _
    rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]
    rfl⟩⟩
  have dV : ∀ w ∈ V, Dec w ≤ V' := fun w hw x hx =>
    ⟨le (hV w hw hx), (L_mem x).2 (by simp [(c0 x).2 (ε_eq_one (hd w hw) hx)])⟩
  obtain ⟨g1, hg1⟩ := csur 1
  let W := V' ⊔ Subgroup.zpowers g1
  have kW : clKer F.G S.set ≤ W := kV.trans le_sup_left
  have oW : IsOpen (W : Set F.G) := Subgroup.isOpen_mono le_sup_left oV
  have Wtop : W = ⊤ := by
    have nW : W.Normal := normal_of_clKer_le kW
    by_contra ne
    letI : CommGroup (F.G ⧸ W) := { (inferInstance : Group (F.G ⧸ W)) with mul_comm := quot_comm kW }
    have : Nontrivial (F.G ⧸ W) := by
      obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 ne)
      exact ⟨⟨QuotientGroup.mk x, 1, fun e => hx ((QuotientGroup.eq_one_iff x).1 e)⟩⟩
    obtain ⟨f, hf⟩ := exists_char (p := p) (G := F.G ⧸ W) N fun a => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_sup_left (eV y)
    let η : F.G → ZMod p := fun y => Multiplicative.toAdd (f (QuotientGroup.mk y))
    have ηW : ∀ y ∈ W, η y = 0 := fun y hy => by
      show Multiplicative.toAdd (f (QuotientGroup.mk y)) = 0
      rw [(QuotientGroup.eq_one_iff y).2 hy, map_one]
      rfl
    have ηadd : ∀ y y', η (y * y') = η y + η y' := fun y y' => by simp [η]
    obtain ⟨a, ha⟩ := h1 η ⟨ηadd, fun y hy => ηW y (kW hy)⟩
      fun w hw y hy => ηW y (Subgroup.mem_sup_left (dV w hw hy))
    have e1 : η g1 = 0 := ηW g1 (Subgroup.mem_sup_right (Subgroup.mem_zpowers g1))
    rw [ha, Pi.smul_apply, ← cσ, hg1, map_one, smul_eq_mul, mul_one] at e1
    refine hf (MonoidHom.ext fun a' => ?_)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a'
    have := congrFun ha y
    rw [e1, zero_smul] at this
    exact Multiplicative.toAdd.injective this
  have nV : V'.Normal := normal_of_clKer_le kV
  obtain ⟨v, hv, _, ⟨k, rfl⟩, e⟩ := Subgroup.mem_sup_of_normal_left.1 (Wtop ▸ Subgroup.mem_top g : g ∈ W)
  have ck : ∀ k : ℤ, c (g1 ^ k) = (k : ℤ_[p]) := fun k => by
    show Multiplicative.toAdd (C (g1 ^ k)) = _
    rw [map_zpow, toAdd_zpow]
    show k • c g1 = _
    simp [hg1]
  have : (p : ℤ_[p]) ^ N ∣ (k : ℤ_[p]) := by
    have h' := (L_mem v).1 hv.2
    have := cadd v (g1 ^ k)
    rw [e, (c0 g).2 hg, ck] at this
    rwa [eq_neg_of_add_eq_zero_left this.symm, dvd_neg] at h'
  rw [← e]
  obtain ⟨d, hd'⟩ := (PadicInt.pow_p_dvd_int_iff N k).1 this
  refine mul_mem hv.1 ?_
  show g1 ^ k ∈ U
  rw [hd', zpow_mul]
  exact zpow_mem (show g1 ^ ((p : ℤ) ^ N) ∈ U by rw [← Nat.cast_pow, zpow_natCast]; exact hN g1) d

theorem exists_smul_σ {η : F.G → ZMod p} (hη : η ∈ S.homs (ZMod p)) (h : ∀ x, F.ε x = 1 → η x = 0) :
    ∃ a : ZMod p, η = a • F.σ := by
  obtain ⟨c, cS, csur, cσ, c0, -⟩ := F.exists_cyc
  obtain ⟨g1, hg1⟩ := csur 1
  refine ⟨η g1, funext fun x => ?_⟩
  obtain ⟨y, hy⟩ : (p : ℤ_[p]) ∣ c x - (((PadicInt.toZMod (c x)).val : ℕ) : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub,
      map_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨x', hx'⟩ := csur y
  let C : F.G →* Multiplicative ℤ_[p] := .mk' (fun x => .ofAdd (c x)) (cS S).1
  let f : F.G →* Multiplicative (ZMod p) := .mk' (fun x => .ofAdd (η x)) hη.1
  obtain ⟨n, hn⟩ : ∃ n, n = (PadicInt.toZMod (c x)).val := ⟨_, rfl⟩
  rw [← hn] at hy
  have ca : C (g1 ^ n * x' ^ p) = C x := by
    apply Multiplicative.toAdd.injective
    rw [map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow]
    show n • c g1 + p • c x' = c x
    rw [hg1, hx', nsmul_eq_mul, nsmul_eq_mul, mul_one, ← hy]
    ring
  have fa : f (x * (g1 ^ n * x' ^ p)⁻¹) = 1 := congrArg Multiplicative.ofAdd (h _ ((c0 _).1
    (congrArg Multiplicative.toAdd (show C (x * (g1 ^ n * x' ^ p)⁻¹) = 1 by rw [map_mul C x, map_inv, ca, mul_inv_cancel]))))
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_pow, map_pow] at fa
  have e : η x = (n : ZMod p) * η g1 + p • η x' := by
    have := congrArg Multiplicative.toAdd fa
    rw [toAdd_mul, toAdd_pow, toAdd_pow, nsmul_eq_mul n] at this
    exact this
  rw [e, Pi.smul_apply, ← cσ, hn, ZMod.natCast_zmod_val, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_self]
  ring

theorem finite_homs (S : F.Lev) : Module.Finite (ZMod p) (S.homs (ZMod p)) := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (p := p) (G := S.LevelClassGroup)
  let ev : S.homs (ZMod p) →ₗ[ZMod p] (↥s → ZMod p) := LinearMap.pi fun a => (LinearMap.proj (S.out a.1)).comp (Submodule.subtype _)
  refine Module.Finite.of_injective ev fun η η' e => Subtype.ext (funext fun g => sub_eq_zero.1 ?_)
  obtain ⟨a, c, -⟩ := S.mem_homs_zmod.1 (η - η').2
  let f : F.G →* Multiplicative (ZMod p) := .mk' (fun x => .ofAdd ((η - η').1 x)) a
  let π : F.G →* S.LevelClassGroup := S.toCl.toMonoidHom
  have ker : π.ker = clKer F.G S.set := QuotientGroup.ker_mk' _
  have hk : clKer F.G S.set ≤ f.ker := fun y hy => congrArg Multiplicative.ofAdd ((η - η').2.2 y hy)
  have back : (f.ker.map π).comap π = f.ker := by
    rw [Subgroup.comap_map_eq, ker, sup_eq_left.2 hk]
  have e' : (π ⁻¹' ((f.ker.map π : Subgroup S.LevelClassGroup) : Set S.LevelClassGroup)) = (f.ker : Set F.G) :=
    congrArg (fun K : Subgroup F.G => (K : Set F.G)) back
  have clf : IsClosed (f.ker : Set F.G) := isClosed_singleton.preimage (continuous_ofAdd.comp c)
  have cl : IsClosed ((f.ker.map π : Subgroup S.LevelClassGroup) : Set S.LevelClassGroup) :=
    (QuotientGroup.isQuotientMap_mk (N := clKer F.G S.set)).isClosed_preimage.1 (e'.symm ▸ clf : IsClosed (π ⁻¹' _))
  have : π g ∈ f.ker.map π := by
    refine (cl.closure_subset_iff.2 ?_) (hs (π g))
    refine (Subgroup.closure_le _).2 fun y hy => ?_
    refine ⟨S.out y, ?_, Function.surjInv_eq (toCl_surjective _ _) y⟩
    exact congrArg Multiplicative.ofAdd (show (η - η').1 (S.out y) = 0 by simpa [sub_eq_zero, ev] using congrFun e ⟨y, hy⟩)
  exact congrArg Multiplicative.toAdd (show f g = 1 from (back ▸ Subgroup.mem_comap.2 this : g ∈ f.ker))

end ArtinAllFields.Gal.CharacterFamilies
