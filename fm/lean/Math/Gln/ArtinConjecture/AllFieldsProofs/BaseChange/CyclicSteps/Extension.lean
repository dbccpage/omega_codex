import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicSteps.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicSteps.LocalClasses
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicSteps.TrivialCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicSteps.Unramified
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicStepsUnramified
open ArtinSoluble ArtinAllFields ArtinAllFields.Gal DiscreteCohomology
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {w : Place p}

theorem exists_small {H : Subgroup (𝔾 p)} (f : H → ℤ_[p]) (hf : Continuous f) (h1 : f 1 = 0) (n : ℕ) :
    ∃ U : OpenNormalSubgroup (𝔾 p), ∀ x : H, ↑x ∈ U → (p : ℤ_[p]) ^ n ∣ f x := by
  refine ArtinSoluble.Aux.AuxiliaryPrimeExistence₃.exists_open (t := f ⁻¹' {z | (p : ℤ_[p]) ^ n ∣ z}) (IsOpen.mem_nhds ?_ (by simp [h1]))
  refine IsOpen.preimage hf ?_
  have e : {z : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ z} = Metric.closedBall 0 ((p : ℝ) ^ (-(n : ℤ))) := by
    ext z
    rw [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton]
  rw [e]
  exact IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))

theorem toZMod_of_dvd {z : ℤ_[p]} (h : (p : ℤ_[p]) ∣ z) : PadicInt.toZMod z = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem mem_Z1_of_padic_lift (η : 𝔾 p → ZMod p) (f : ↥(w.D ⊓ F.G) →ₜ* Multiplicative ℤ_[p])
    (hf : ∀ g : ↥(w.D ⊓ F.G), η g = PadicInt.toZMod (f g).toAdd) :
    (fun g : F.G => η g) ∈ Z1 (trivialModPRep F) w.D := by
  obtain ⟨U, hU⟩ := exists_small (fun g => (f g).toAdd) (continuous_toAdd.comp f.continuous) (by simp) 1
  have key : ∀ a b : F.G, ↑a ∈ w.D → ↑b ∈ w.D → η ((a * b : F.G) : 𝔾 p) = η a + η b := fun a b ha hb => by
    have e := hf (⟨a, ha, a.2⟩ * ⟨b, hb, b.2⟩)
    rw [map_mul, toAdd_mul, map_add] at e
    rw [hf ⟨a, ha, a.2⟩, hf ⟨b, hb, b.2⟩]
    exact e
  refine ⟨⟨U, fun a x ha hx hu => ?_⟩, fun a b ha hb => by simpa using key a b ha hb⟩
  show η ((a * x : F.G) : 𝔾 p) = η a
  rw [key a x ha hx, hf ⟨x, hx, x.2⟩, toZMod_of_dvd (by simpa using hU ⟨x, hx, x.2⟩ hu), add_zero]

theorem pair_σ (η : 𝔾 p → ZMod p) (f : ↥(w.D ⊓ F.G) →ₜ* Multiplicative ℤ_[p])
    (hf : ∀ g : ↥(w.D ⊓ F.G), η g = PadicInt.toZMod (f g).toAdd) (hσ : F.σ ∈ Z1 (trivialModPRep F) w.D) :
    ArtinSoluble.Dual.pair (K := F.K.toSubgroup) w AddMonoidHom.mul (fun g : F.G => η g) F.σ = 0 := by
  classical
  obtain ⟨k, hk, hq⟩ := F.q_spec
  let T := PadicInt.toZModPow (p := p) (k + 1)
  have hA : IsTorsionKilledByPow p (ZMod (p ^ (k + 1))) := IsTorsionKilledByPow.zmod _
  have qp : ((F.q : ℕ) : ZMod (p ^ (k + 1))) * (p : ZMod (p ^ (k + 1))) = 0 := by
    rw [← Nat.cast_mul, hq, ← pow_succ, ZMod.natCast_self]
  let j : ZMod p →+ ZMod (p ^ (k + 1)) := ZMod.lift p
    ⟨(AddMonoidHom.mulLeft ((F.q : ℕ) : ZMod (p ^ (k + 1)))).comp (Int.castAddHom _), by simpa using qp⟩
  have jn : ∀ n : ℕ, j (n : ZMod p) = (F.q : ZMod (p ^ (k + 1))) * n := fun n => by
    have := ZMod.lift_coe p ⟨(AddMonoidHom.mulLeft ((F.q : ℕ) : ZMod (p ^ (k + 1)))).comp (Int.castAddHom _), by simpa using qp⟩ (n : ℤ)
    simpa [j] using this
  have jz : ∀ z : ℤ_[p], j (PadicInt.toZMod z) = F.q * T z := fun z => by
    obtain ⟨c, hc⟩ : (p : ℤ_[p]) ∣ z - z.zmodRepr := by
      have := z.zmodRepr_spec.2
      rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
    have hz : z = (z.zmodRepr : ℤ_[p]) + p * c := by linear_combination hc
    generalize z.zmodRepr = m at hz
    rw [hz, map_add PadicInt.toZMod, map_mul PadicInt.toZMod, map_natCast PadicInt.toZMod, map_natCast PadicInt.toZMod, ZMod.natCast_self, zero_mul,
      add_zero, jn, map_add T, map_mul T, map_natCast T, map_natCast T, mul_add, ← mul_assoc, qp, zero_mul, add_zero]
  have jinj : ∀ a, j a = 0 → a = 0 := fun a ha => by
    rw [← ZMod.natCast_zmod_val a, jn, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hq, pow_succ] at ha
    rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos k)).1 ha
  have hx := mem_Z1_of_padic_lift η f hf
  have hc := ArtinSoluble.Dual.cupOneOne_mem_Z2 pairing1 hx hσ
  apply jinj
  rw [ArtinSoluble.Dual.pair, ← ArtinSoluble.Dual.inv_map (ArtinSoluble.Dual.isTwist_twist _ _) hA j hc,
    ArtinSoluble.Dual.inv_eq_zero_iff (ArtinSoluble.Dual.isTwist_twist F.K.toSubgroup hA) (show (fun a b => j (ArtinSoluble.cupOneOne AddMonoidHom.mul (fun g : F.G => η g) F.σ a b)) ∈ Z2 (ArtinSoluble.Dual.twist F.K.toSubgroup hA) w.D from
      ⟨hc.1.imp fun _ h a b u v ha hb hu hv x y => congrArg j (h a b u v ha hb hu hv x y),
        fun a b g ha hb hg => by
          have h := congrArg j (hc.2 a b g ha hb hg)
          simp only [map_add, (ArtinSoluble.Dual.isTwist_twist _ hA).apply, (ArtinSoluble.Dual.isTwist_twist _ (pTors_zmodp (p := p))).apply,
            map_pmul (pTors_zmodp (p := p)) hA j] at h ⊢
          linear_combination h⟩)]
  let f0 : F.G → ℤ_[p] := fun g => if hg : ↑g ∈ w.D then (f ⟨g, hg, g.2⟩).toAdd else 0
  have f0e : ∀ (g : F.G) (hg : ↑g ∈ w.D), f0 g = (f ⟨g, hg, g.2⟩).toAdd := fun g hg => dif_pos hg
  have f0m : ∀ a b : F.G, ↑a ∈ w.D → ↑b ∈ w.D → f0 (a * b) = f0 a + f0 b := fun a b ha hb => by
    rw [f0e a ha, f0e b hb, f0e (a * b) (w.D.mul_mem ha hb), ← toAdd_mul, ← map_mul]; rfl
  let u : F.G → ZMod (p ^ (k + 1)) := fun a => T (-((F.q : ℤ_[p]) * f0 a * F.dε a + f0 a))
  obtain ⟨U, hU⟩ := exists_small (fun g => (f g).toAdd) (continuous_toAdd.comp f.continuous) (by simp) (k + 1)
  have d1 : F.dε 1 = 0 := by
    have := F.dε_mul 1 1
    simpa using this
  obtain ⟨V, hV⟩ := exists_small F.dε F.continuous_dε d1 (k + 1)
  have Tp : ∀ z, (p : ℤ_[p]) ^ (k + 1) ∣ z → T z = 0 := fun z ⟨c, hc⟩ => by
    rw [hc, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  refine ⟨u, ⟨U ⊓ V, fun a x ha hx' hu => ?_⟩, fun a b ha hb => ?_⟩
  · have z1 : T (f0 x) = 0 := Tp _ (by rw [f0e x hx']; exact hU _ hu.1)
    have z2 : T (F.dε x) = 0 := Tp _ (hV x hu.2)
    simp only [u, f0m a x ha hx', F.dε_mul, map_neg, map_add, map_mul, map_natCast, z1, z2]
    ring
  · simp only [ArtinSoluble.cupOneOne, AddMonoidHom.mul_apply, Fld.σ, ← map_sub, F.dε_mul, add_sub_cancel_left]
    rw [hf ⟨a, ha, a.2⟩, ← map_mul, jz]
    simp only [u, (ArtinSoluble.Dual.isTwist_twist _ hA).apply, pmul_zmod]
    rw [show (eps p a : ℤ_[p]) = _ from F.ε_eq a, F.ε_eq a]
    simp only [← f0e a ha, f0m a b ha hb, F.dε_mul, F.ε_eq a, T, map_neg, map_add, map_mul, map_natCast, map_one]
    ring

theorem eq_smul_σ {c : F.G → ZMod p} (hc : ∀ g h, c (g * h) = c g + c h) (h0 : ∀ g, F.ε g = 1 → c g = 0) :
    ∃ n : ℕ, c = n • F.σ := by
  obtain ⟨cy, hS, surj, red, zero, -⟩ := F.exists_cyc
  obtain ⟨S₀⟩ : Nonempty F.Lev := ⟨wildLev F⟩
  let C : F.G →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (c g)) hc
  let Y : F.G →* Multiplicative ℤ_[p] := .mk' (fun g => .ofAdd (cy g)) (hS S₀).1
  obtain ⟨g₁, hg₁⟩ := surj 1
  refine ⟨(c g₁).val, funext fun g => ?_⟩
  obtain ⟨z, hz⟩ : (p : ℤ_[p]) ∣ cy g - (cy g).zmodRepr := by
    have := (cy g).zmodRepr_spec.2
    rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
  obtain ⟨g', hg'⟩ := surj z
  have e : Y ((g₁ ^ (cy g).zmodRepr * g' ^ p)⁻¹ * g) = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one]
    show -((cy g).zmodRepr • cy g₁ + p • cy g') + cy g = 0
    rw [hg₁, hg', nsmul_eq_mul, nsmul_eq_mul]; linear_combination hz
  have e2 : C ((g₁ ^ (cy g).zmodRepr * g' ^ p)⁻¹ * g) = 1 := congrArg Multiplicative.ofAdd (h0 _ ((zero _).1 (congrArg Multiplicative.toAdd e)))
  have e3 := congrArg Multiplicative.toAdd e2
  simp only [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one] at e3
  change -((cy g).zmodRepr • c g₁ + p • c g') + c g = 0 at e3
  rw [nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, add_zero] at e3
  rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, ← red g]
  show c g = c g₁ * ((cy g).zmodRepr : ZMod p)
  linear_combination e3

theorem kill_gen {q : Marked p} (hq : q.IsOver F.G) {c : F.G → ZMod p} (hc : ∀ g h, c (g * h) = c g + c h) (cont : Continuous c)
    {τ φ : F.G} (eτ : ↑τ = q.τ) (eφ : ↑φ = q.φ) (hτ : c τ = 0) :
    (∀ g : F.G, ↑g ∈ q.w.I → c g = 0) ∧ (c φ = 0 → ∀ g : F.G, ↑g ∈ q.w.D → c g = 0) := by
  let H : Subgroup F.G := (MonoidHom.mk' (fun g => Multiplicative.ofAdd (c g)) hc).ker
  have hH : IsClosed ((H.map F.G.subtype : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
    rw [Subgroup.coe_map]
    exact F.K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ ((isClosed_discrete {(0 : ZMod p)}).preimage cont)
  have get : ∀ g : F.G, ↑g ∈ H.map F.G.subtype → c g = 0 := fun g ⟨y, hy, e⟩ => by
    obtain rfl := Subtype.ext e
    exact hy
  have put : ∀ g : F.G, c g = 0 → ↑g ∈ H.map F.G.subtype := fun g hg => ⟨g, hg, rfl⟩
  exact ⟨fun g hg => get g (hq.isTau.I_le hq.moving hH (eτ ▸ put τ hτ) ⟨hg, g.2⟩),
    fun h g hg => get g (hq.D_le hH (eτ ▸ put τ hτ) (eφ ▸ put φ h) ⟨hg, g.2⟩)⟩

theorem exists_aux_of (S : F.Lev) (η : F.Prime → 𝔾 p → ZMod p)
    (mul : ∀ v ∈ S.primes, ∀ g ∈ v.place.D ⊓ F.G, ∀ h ∈ v.place.D ⊓ F.G, η v (g * h) = η v g + η v h)
    (tor : ∀ v ∈ S.primes, ∀ g ∈ v.place.D ⊓ F.G, IsOfFinOrder (cl (v.place.D ⊓ F.G) Set.univ g) → η v g = 0)
    (wit : ∀ v ∈ S.primes, v.place ∈ pPlaces p → ∃ g : F.G, ↑g ∈ v.place.D ∧ F.σ g ≠ 0 ∧ η v g = 0)
    {𝒮 : Set F.Prime} (h𝒮 : IsFrobeniusDense 𝒮) :
    ∃ u ∈ 𝒮, Fresh u S ∧ ∃ F' ψ, F.IsStep F' ψ ∧ ψ ∈ (S.add u.place).homs (ZMod p) ∧ ¬ u.place.Unram F.G F'.G ∧
      (∀ v ∈ S.primes, ∀ g ∈ Dec v, ψ g = η v g) ∧
      ∀ c ∈ S.homs (ZMod p), (∀ v ∈ S.primes, ∀ g ∈ Dec v, c g = 0) → ∀ g ∈ Dec u, c g = 0 := by
  classical
  choose f hf using fun (v : F.Prime) (hv : v ∈ S.primes) => exists_padic_lift F v.place (mul v hv) (tor v hv)
  have xZ : ∀ v ∈ S.primes, (fun g : F.G => η v g) ∈ Z1 (trivialModPRep F) v.place.D := fun v hv => mem_Z1_of_padic_lift _ (f v hv) (hf v hv)
  let P : F.Prime → (F.G → ZMod p) → ZMod p := fun v h =>
    ArtinSoluble.Dual.pair (K := F.K.toSubgroup) v.place AddMonoidHom.mul (fun g : F.G => η v g) h
  let L : (F.G → ZMod p) → ZMod p := fun h => ∑ v ∈ S.primes, P v h
  have Ladd : ∀ {T : Set (Place p)} {a b : F.G → ZMod p}, a ∈ ArtinSoluble.Dual.Z1S (trivialModPRep F) T → b ∈ ArtinSoluble.Dual.Z1S (trivialModPRep F) T →
      L (a + b) = L a + L b := fun ha hb => by
    simp only [L, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv => ArtinSoluble.Dual.pair_add_right pairing1 (xZ v hv) (Z1_anti le_top ha.1) (Z1_anti le_top hb.1)
  have hσ : F.σ ∈ ArtinSoluble.Dual.Z1S (trivialModPRep F) S.set := mem_homs_iff_mem_Z1S.1 (ArtinAllFields.Fld.Lev.σ_mem S)
  have Lσ : L F.σ = 0 := Finset.sum_eq_zero fun v hv => pair_σ _ (f v hv) (hf v hv) (Z1_anti le_top hσ.1)
  let X := ArtinSoluble.Dual.Z1S (trivialModPRep F) S.set
  have : Finite X := ArtinSoluble.Dual.finite_Z1S isFin1 S.isLevel.toIsPrimeSet
  have hom : ∀ {T : F.Lev} {c : F.G → ZMod p}, c ∈ ArtinSoluble.Dual.Z1S (trivialModPRep F) T.set →
      (∀ g h, c (g * h) = c g + c h) ∧ Continuous c ∧ ∀ w ∉ T, ∀ g : F.G, ↑g ∈ w.I → c g = 0 := fun hc =>
    (ArtinAllFields.Fld.Lev.mem_homs_zmod _).1 (mem_homs_iff_mem_Z1S.2 hc)
  let LX : X →+ ZMod p := AddMonoidHom.mk' (fun c => L c.1) fun a b => Ladd a.2 b.2
  let ev : F.G → (X →+ ZMod p) := fun g => AddMonoidHom.mk' (fun c => c.1 g) fun _ _ => rfl
  have ev_mul : ∀ a b, ev (a * b) = ev a + ev b := fun a b => AddMonoidHom.ext fun c => (hom c.2).1 a b
  have ev_one : ev 1 = 0 := by simpa using ev_mul 1 1
  let A : AddSubgroup (X →+ ZMod p) :=
    { carrier := {l | ∃ g : F.G, F.ε g = 1 ∧ ev g = l}
      zero_mem' := ⟨1, map_one _, ev_one⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, by rw [map_mul, ha, hb, one_mul], ev_mul a b⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, by rw [map_inv, ha, inv_one], eq_neg_of_add_eq_zero_left (by rw [← ev_mul, inv_mul_cancel, ev_one])⟩ }
  obtain ⟨γ, hγ, eγ⟩ : LX ∈ A := ArtinSoluble.Aux.AuxiliaryPrimeExistence₃.mem_of_ker_le A LX fun c h0 => by
    obtain ⟨n, e⟩ := eq_smul_σ (hom c.2).1 fun g hg => h0 (ev g) ⟨g, hg, rfl⟩
    obtain rfl : c = n • (⟨F.σ, hσ⟩ : X) := Subtype.ext e
    rw [map_nsmul, show LX ⟨F.σ, hσ⟩ = L F.σ from rfl, Lσ, smul_zero]
  have hLγ : ∀ c ∈ ArtinSoluble.Dual.Z1S (trivialModPRep F) S.set, c γ = L c := fun c hc => DFunLike.congr_fun eγ ⟨c, hc⟩
  have test : IsTest S {g : F.G | ∀ c : X, c.1 g = c.1 γ} :=
    { isOpen := by
        rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun c => (isOpen_discrete {c.1 γ}).preimage (hom c.2).2.1
      conj := fun g hg h c => by rw [conj_fix (hom c.2).1, hg c]
      level := fun g hg h ⟨w, hw, hh⟩ c => by rw [(hom c.2).1, hg c, (hom c.2).2.2 w hw h hh, add_zero]
      meets := ⟨γ, fun _ => rfl, hγ⟩ }
  obtain ⟨u, hu𝒮, fresh, huU⟩ := h𝒮 S _ test
  have hφL : ∀ c ∈ ArtinSoluble.Dual.Z1S (trivialModPRep F) S.set, c (frob u) = L c := fun c hc => (huU ⟨c, hc⟩).trans (hLγ c hc)
  have nw : ¬ Wild u := fresh.deep.not_wild
  have hq : Marked.IsDeep ⟨u.place, tau u, frob u⟩ F.G := fresh.deep.marked
  have hI : u.place.I ≤ F.G := fun x hx => fresh.split (u.place.I_le_D hx)
  have ht1 := (isTau_tau nw).2 hI
  have τI : ((tau u : F.G) : 𝔾 p) ∈ u.place.I := hq.isTau.1.1
  have uS : u.place ∉ S.set := fun h => fresh.notMem (S.mem_primes.2 h)
  refine ⟨u, hu𝒮, fresh, ?_⟩
  let T := S.add u.place
  have uT : u ∈ T.primes := T.mem_primes.2 (ArtinAllFields.Fld.Lev.mem_add_self S _)
  have TS : ∀ v, v ∈ T.primes ↔ v = u ∨ v ∈ S.primes := fun v => by
    simp [T, ArtinAllFields.Fld.Lev.primes_add, Fld.prime_place]
  have Tp : T.primes = insert u S.primes := Finset.ext fun v => by rw [TS, Finset.mem_insert]
  have sub : ArtinSoluble.Dual.Z1S (trivialModPRep F) S.set ≤ ArtinSoluble.Dual.Z1S (trivialModPRep F) T.set := fun c hc =>
    mem_homs_iff_mem_Z1S.1 (ArtinAllFields.Fld.Lev.homs_mono _ (ArtinAllFields.Fld.Lev.le_add S _) (mem_homs_iff_mem_Z1S.2 hc))
  have orbit : ∀ w ∈ T.set, ∃ v ∈ T.primes, ∃ g ∈ F.G, g • v.place = w := fun w hw =>
    ⟨F.prime w, (ArtinAllFields.Fld.Lev.prime_mem_primes _).2 hw, F.prime_eq_iff.1 (F.prime_place (F.prime w)).symm⟩
  have drop : ∀ c ∈ ArtinSoluble.Dual.Z1S (trivialModPRep F) T.set, c (tau u) = 0 → c ∈ ArtinSoluble.Dual.Z1S (trivialModPRep F) S.set := fun c hc h0 =>
    ⟨hc.1, fun w hw g hg => by
      by_cases hT : w ∈ T.set
      · obtain ⟨v, hv, m, hm, rfl⟩ := orbit w hT
        rcases (TS v).1 hv with rfl | hv'
        · have k := (kill_gen hq.toIsOver (hom hc).1 (hom hc).2.1 rfl rfl h0).1 ((⟨m, hm⟩ : F.G)⁻¹ * g * ⟨m, hm⟩)
            (by simpa [Place.Aux.mem_I_smul, mul_assoc] using hg)
          have := conj_fix (hom hc).1 (⟨m, hm⟩ : F.G) ((⟨m, hm⟩ : F.G)⁻¹ * g * ⟨m, hm⟩)
          rw [k] at this
          simpa [mul_assoc] using this
        · exact absurd ((S.isLevel.toIsPrimeSet.stable.smul_mem_iff hm).2 (S.mem_primes.1 hv')) hw
      · exact hc.2 w hT g hg⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ h ∈ ArtinSoluble.Dual.Z1S (trivialModPRep F) T.set, L h - h (frob u) = B * h (tau u) := by
    let G : ArtinSoluble.Dual.Z1S (trivialModPRep F) T.set →+ ZMod p := AddMonoidHom.mk' (fun h => L h.1 - h.1 (frob u)) fun a b => by
      show L (a.1 + b.1) - (a.1 + b.1) (frob u) = _
      rw [Ladd a.2 b.2, Pi.add_apply]; ring
    by_cases hex : ∃ c : ArtinSoluble.Dual.Z1S (trivialModPRep F) T.set, c.1 (tau u) ≠ 0
    · obtain ⟨c, hc⟩ := hex
      refine ⟨(G c * (c.1 (tau u))⁻¹).val, fun h hh => ?_⟩
      let d : ArtinSoluble.Dual.Z1S (trivialModPRep F) T.set := ⟨h, hh⟩ - (h (tau u) * (c.1 (tau u))⁻¹).val • c
      have hd : d.1 (tau u) = 0 := by
        show h (tau u) - ((h (tau u) * (c.1 (tau u))⁻¹).val • c.1) (tau u) = 0
        rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hc, mul_one, sub_self]
      have hd0 : G d = 0 := sub_eq_zero.2 (hφL _ (drop _ d.2 hd)).symm
      simp only [d, map_sub, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, sub_eq_zero] at hd0
      rw [ZMod.natCast_zmod_val, show L h - h (frob u) = G ⟨h, hh⟩ from rfl, hd0]; ring
    · push Not at hex
      exact ⟨0, fun h hh => by rw [Nat.cast_zero, zero_mul, sub_eq_zero, hφL _ (drop h hh (hex ⟨h, hh⟩))]⟩
  obtain ⟨co, coτ, coφ, -⟩ := hq.exists_coords
  let fu : ↥(u.place.D ⊓ F.G) →ₜ* Multiplicative ℤ_[p] :=
    { toFun := fun x => .ofAdd (-(co x).toAdd.1 + (B : ℤ_[p]) * (co x).toAdd.2)
      map_one' := by simp
      map_mul' := fun a b => by simp only [map_mul, toAdd_mul, Prod.fst_add, Prod.snd_add, ← ofAdd_add]; congr 1; ring
      continuous_toFun := by
        have := co.continuous
        fun_prop }
  obtain ⟨ηu, -, -, hηu⟩ := exists_class fu
  have xuZ : (fun g : F.G => ηu g) ∈ Z1 (trivialModPRep F) u.place.D := mem_Z1_of_padic_lift _ fu hηu
  have τD : ((tau u : F.G) : 𝔾 p) ∈ u.place.D := u.place.I_le_D τI
  have φD : ((frob u : F.G) : 𝔾 p) ∈ u.place.D := hq.isFrob.mem_D
  have eτ : ηu (tau u) = -1 := by
    have := hηu ⟨_, τD, (tau u).2⟩
    rw [this, show (fu ⟨_, τD, (tau u).2⟩).toAdd = -(co ⟨_, τD, (tau u).2⟩).toAdd.1 + (B : ℤ_[p]) * (co ⟨_, τD, (tau u).2⟩).toAdd.2 from rfl,
      coτ ⟨_, τD, (tau u).2⟩ rfl]
    simp
  have eφ : ηu (frob u) = (B : ZMod p) := by
    have := hηu ⟨_, φD, (frob u).2⟩
    rw [this, show (fu ⟨_, φD, (frob u).2⟩).toAdd = -(co ⟨_, φD, (frob u).2⟩).toAdd.1 + (B : ℤ_[p]) * (co ⟨_, φD, (frob u).2⟩).toAdd.2 from rfl,
      coφ ⟨_, φD, (frob u).2⟩ rfl]
    simp
  let x : F.Prime → F.G → ZMod p := fun v => if v = u then fun g => ηu g else fun g => η v g
  have xu : x u = fun g : F.G => ηu g := if_pos rfl
  have xS : ∀ v ∈ S.primes, x v = fun g : F.G => η v g := fun v hv => if_neg fun (e : v = u) => fresh.notMem (e ▸ hv)
  obtain ⟨ψ, hψ, hloc⟩ := ArtinSoluble.Dual.exists_global (E.complex.mono F.le) T.isLevel (ArtinAllFields.Gal.isReps T) isDual_trivialModPRep
    (fun _ _ _ _ _ => rfl) (fun v : T.primes => x v.1) (fun v => by
      rcases (TS v.1).1 v.2 with e | e
      · rw [e, xu]; exact xuZ
      · rw [xS _ e]; exact xZ _ e)
    fun h hh => by
      rw [Finset.sum_coe_sort T.primes (fun v => ArtinSoluble.Dual.pair (K := F.K.toSubgroup) v.place AddMonoidHom.mul (x v) h), Tp,
        Finset.sum_insert fresh.notMem, Finset.sum_congr rfl (fun v hv => by rw [xS v hv])]
      have := ArtinSoluble.Dual.pair_deep (h := x u) (h' := h) pairing1 hq hI (by rw [xu]; exact xuZ) (Z1_anti le_top hh.1)
        (τ := tau u) (φ := frob u) rfl rfl
      rw [ht1, pmul_one pTors_zmodp] at this
      rw [this, xu]
      simp only [AddMonoidHom.mul_apply, Representation.trivial_apply, eτ, eφ]
      have := hB h hh
      simp only [L, P] at this
      linear_combination this
  have loc : ∀ v (hv : v ∈ T.primes) (g : F.G), ↑g ∈ v.place.D → ψ g = x v g := fun v hv g hg =>
    sub_eq_zero.1 (b1_iff.1 (hloc ⟨v, hv⟩) g hg)
  have ψS : ∀ v ∈ S.primes, ∀ g : F.G, ↑g ∈ v.place.D → ψ g = η v g := fun v hv g hg => by
    rw [loc v ((TS v).2 (.inr hv)) g hg, xS v hv]
  have ψτ : ψ (tau u) ≠ 0 := by
    rw [loc u uT _ τD, xu]
    simp [eτ]
  have ram : ∀ w ∈ T, w ∈ pPlaces p ∨ w.IsDeep F.G ∨ ∀ g : F.G, ↑g ∈ w.I → ψ g = 0 := fun w hw => by
    by_cases hwp : w ∈ pPlaces p
    · exact .inl hwp
    by_cases hwd : w.IsDeep F.G
    · exact .inr (.inl hwd)
    obtain ⟨v, hv, m, hm, rfl⟩ := orbit w hw
    rcases (TS v).1 hv with rfl | hv'
    · exact absurd (fresh.deep.smul hm) hwd
    refine .inr (.inr fun g hg => ?_)
    let a : F.G := (⟨m, hm⟩ : F.G)⁻¹ * g * ⟨m, hm⟩
    have ha : (a : 𝔾 p) ∈ v.place.I := by simpa [a, Place.Aux.mem_I_smul, mul_assoc] using hg
    have h1 := local_unram (K := F.K) (f v hv') (fun h => hwp (Place.smul_mem_pPlaces.2 h)) (fun h => hwd (h.smul hm))
      ⟨a, v.place.I_le_D ha, a.2⟩ ha
    have h2 : ψ a = 0 := by
      rw [ψS v hv' a (v.place.I_le_D ha), hf v hv' ⟨a, v.place.I_le_D ha, a.2⟩, h1, toAdd_one, map_zero]
    have := conj_fix (hom hψ).1 (⟨m, hm⟩ : F.G) a
    rw [h2] at this
    simpa [a, mul_assoc] using this
  obtain ⟨F', step⟩ := exists_step_of (mem_homs_iff_mem_Z1S.2 hψ) (fun e => ψτ (congrFun e _)) ram fun v hv =>
    ⟨η v, tor v (Wild.mem hv S), wit v (Wild.mem hv S) hv, fun g hg => ψS v (Wild.mem hv S) g hg⟩
  refine ⟨F', ψ, step, mem_homs_iff_mem_Z1S.2 hψ, fun h => ψτ ((step.ker _).1 (h ⟨τI, (tau u).2⟩)), fun v hv g hg => ψS v hv g hg,
    fun c hc h0 g hg => ?_⟩
  have hc' := mem_homs_iff_mem_Z1S.1 hc
  have hL : L c = 0 := Finset.sum_eq_zero fun v hv =>
    ArtinSoluble.Dual.pair_eq_zero_right pairing1 (xZ v hv) (b1_iff.2 fun g hg => h0 v hv g hg)
  exact (kill_gen hq.toIsOver (hom hc').1 (hom hc').2.1 rfl rfl (hc'.2 _ uS _ τI)).2 ((hφL c hc').trans hL) g hg

end ArtinAllFieldsProofs.CyclicStepsUnramified
