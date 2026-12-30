import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.MarkingLevels
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime]

theorem F_one {G : Type} [Group G] {H : Subgroup GQ} {F : GQ → G} (mul : ∀ x ∈ H, ∀ y ∈ H, F (x * y) = F x * F y) : F 1 = 1 := by
  have := mul 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem F_pow {G : Type} [Group G] {H : Subgroup GQ} {F : GQ → G} (mul : ∀ x ∈ H, ∀ y ∈ H, F (x * y) = F x * F y)
    {x : GQ} (hx : x ∈ H) (n : ℕ) : F (x ^ n) = F x ^ n := by
  induction n with
  | zero => simpa using F_one mul
  | succ n ih => rw [pow_succ, mul _ (H.pow_mem hx n) _ hx, ih, pow_succ]

theorem exists_open_ker {G : Type} [Group G] {H : Subgroup GQ} {F : GQ → G} (mul : ∀ x ∈ H, ∀ y ∈ H, F (x * y) = F x * F y)
    (lc : IsLocallyConstant fun x : H => F x) : ∃ N : OpenNormalSubgroup GQ, ∀ y ∈ H, y ∈ N → F y = 1 := by
  have ho : IsOpen {y : H | F y = 1} := lc.isOpen_fiber 1
  obtain ⟨t, ht, e⟩ := isOpen_induced_iff.1 ho
  have h1 : (1 : GQ) ∈ t := by
    have : (⟨1, H.one_mem⟩ : H) ∈ Subtype.val ⁻¹' t := by rw [e]; exact F_one mul
    exact this
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ht h1
  refine ⟨N, fun y hy hyN => ?_⟩
  have : (⟨y, hy⟩ : H) ∈ Subtype.val ⁻¹' t := hN hyN
  rw [e] at this
  exact this

theorem coprime_eq_one {G : Type} [Group G] [Finite G] (hG : IsPGroup p G) {ℓ b : ℕ} (hℓ : ℓ.Prime) (hne : ℓ ≠ p)
    {g : G} (h : g ^ ℓ ^ b = 1) : g = 1 := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 hG g
  have d1 : orderOf g ∣ ℓ ^ b := orderOf_dvd_of_pow_eq_one h
  have cop : (ℓ ^ b).Coprime (p ^ k) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hℓ (Fact.out)).2 hne)
  have : orderOf g = 1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left d1 cop) (hk ▸ dvd_rfl)
  exact orderOf_eq_one_iff.1 this

theorem inertia_gen {v : QPlace} {τ : GQ} (hv : v.char ≠ p) (ht : v.IsTameGen τ) {G : Type} [Group G] [Finite G]
    (hG : IsPGroup p G) {F : GQ → G} (mul : ∀ x ∈ v.I, ∀ y ∈ v.I, F (x * y) = F x * F y)
    (lc : IsLocallyConstant fun x : v.I => F x) {x : GQ} (hx : x ∈ v.I) : ∃ k : ℕ, F x = F τ ^ k := by
  obtain ⟨N, hN⟩ := exists_open_ker mul lc
  obtain ⟨L, hL, eL⟩ := GQ.exists_field N.isOpen
  obtain ⟨e, he, H⟩ := FrobeniusInertiaGalois₂.wild v.isMaximal v.char_prime v.char_mem L
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (v.char : Qb) (FrobeniusInertiaGalois₂.cop_pos v.char_prime he)
  have z0 := FrobeniusInertiaGalois₂.root_ne v.char_prime (FrobeniusInertiaGalois₂.cop_pos v.char_prime he) hz
  have hprim := ht.2 e he z hz
  have : NeZero e := ⟨(FrobeniusInertiaGalois₂.cop_pos v.char_prime he).ne'⟩
  obtain ⟨k, -, hk⟩ := hprim.eq_pow_of_pow_eq_one (FrobeniusInertiaGalois₂.ratio_pow (g := x) v.char_prime hz)
  have hτk : (τ ^ k) z = x z := by
    rw [QPlace.pow_apply_of_mem_I ht.1 he hz, hk]; field_simp
  have hy : (τ ^ k)⁻¹ * x ∈ v.I := mul_mem (inv_mem (pow_mem ht.1 k)) hx
  have hyz : ((τ ^ k)⁻¹ * x) z = z := by
    rw [AlgEquiv.mul_apply, ← hτk]; exact (τ ^ k).symm_apply_apply z
  obtain ⟨b, hb⟩ := H z hz _ hy hyz
  have h1 : F ((τ ^ k)⁻¹ * x) ^ v.char ^ b = 1 := by
    rw [← F_pow mul hy]; exact hN _ (pow_mem hy _) (by have := hb; rw [eL] at this; exact this)
  have h2 := coprime_eq_one hG v.char_prime hv h1
  refine ⟨k, ?_⟩
  have := mul _ (pow_mem ht.1 k) _ hy
  rw [mul_inv_cancel_left, h2, mul_one, F_pow mul ht.1] at this
  exact this

theorem decomp_gen {v : QPlace} {τ φ : GQ} (hv : v.char ≠ p) (ht : v.IsTameGen τ) (hφ : v.IsFrob φ) {G : Type} [Group G] [Finite G]
    (hG : IsPGroup p G) {F : GQ → G} (mul : ∀ x ∈ v.D, ∀ y ∈ v.D, F (x * y) = F x * F y)
    (lc : IsLocallyConstant fun x : v.D => F x) {x : GQ} (hx : x ∈ v.D) : F x ∈ Submonoid.closure {F τ, F φ} := by
  obtain ⟨N, hN⟩ := exists_open_ker mul lc
  have hmulI : ∀ x ∈ v.I, ∀ y ∈ v.I, F (x * y) = F x * F y := fun x hx y hy => mul x (v.I_le_D hx) y (v.I_le_D hy)
  have lcI : IsLocallyConstant fun x : v.I => F x :=
    lc.comp_continuous (f := fun x : v.I => (⟨x.1, v.I_le_D x.2⟩ : v.D)) (by fun_prop)
  obtain ⟨j, i, hi, e⟩ := hφ.generates (U := N.toSubgroup) N.isOpen hx
  have hu : (φ ^ j * i)⁻¹ * x ∈ N := by
    have e' : ((φ ^ j * i : GQ) : GQ ⧸ N.toSubgroup) = (x : GQ ⧸ N.toSubgroup) := by rw [e]; simp
    exact QuotientGroup.eq.1 e'
  have hφD := hφ.mem_D
  have hiD := v.I_le_D hi
  have hyD : (φ ^ j * i)⁻¹ * x ∈ v.D := mul_mem (inv_mem (mul_mem (pow_mem hφD j) hiD)) hx
  obtain ⟨k, hk⟩ := inertia_gen hv ht hG hmulI lcI hi
  have : F x = F φ ^ j * F τ ^ k := by
    have h1 := mul _ (mul_mem (pow_mem hφD j) hiD) _ hyD
    rw [mul_inv_cancel_left, hN _ hyD hu, mul_one, mul _ (pow_mem hφD j) _ hiD, F_pow mul hφD, hk] at h1
    exact h1
  rw [this]
  exact mul_mem (pow_mem (Submonoid.subset_closure (by simp)) _) (pow_mem (Submonoid.subset_closure (by simp)) _)

def epsMod (p : ℕ) [Fact p.Prime] (e : ℕ) : GQ →* (ZMod (p ^ e))ˣ :=
  (Units.map (PadicInt.toZModPow (p := p) e).toMonoidHom).comp (Cheb.padicCyclotomicCharacter₂ p : GQ →* ℤ_[p]ˣ)

theorem epsMod_val (e : ℕ) (g : GQ) : (epsMod p e g : ZMod (p ^ e)) = PadicInt.toZModPow e (Cheb.padicCyclotomicCharacter₂ p g : ℤ_[p]) := rfl

theorem isOpen_ker_epsMod (e : ℕ) : IsOpen ((epsMod p e).ker : Set GQ) := by
  have : ((epsMod p e).ker : Set GQ) = (fun g : GQ => (Cheb.padicCyclotomicCharacter₂ p g : ℤ_[p]) - 1) ⁻¹' {a | (p : ℤ_[p]) ^ e ∣ a} := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, ← Units.val_inj, epsMod_val, Units.val_one]
    change _ ↔ (p : ℤ_[p]) ^ e ∣ _
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  rw [this]
  exact (Cheb.isOpen_dvd e).preimage ((Units.continuous_val.comp (Cheb.padicCyclotomicCharacter₂ p).continuous).sub continuous_const)

theorem epsMod_D {v : QPlace} {φ : GQ} (hv : v.char ≠ p) (hφ : v.IsFrob φ) {e : ℕ} (hℓ : ((v.char : ℕ) : ZMod (p ^ e)) = 1)
    {x : GQ} (hx : x ∈ v.D) : epsMod p e x = 1 := by
  obtain ⟨j, i, hi, eq⟩ := hφ.generates (U := (epsMod p e).ker) (isOpen_ker_epsMod e) hx
  have h1 : epsMod p e ((φ ^ j * i)⁻¹ * x) = 1 := by
    have e' : ((φ ^ j * i : GQ) : GQ ⧸ (epsMod p e).ker) = (x : GQ ⧸ (epsMod p e).ker) := by rw [eq]; simp
    exact QuotientGroup.eq.1 e'
  have hi1 : epsMod p e i = 1 := Units.ext (by rw [epsMod_val, Cheb.padicCyclotomicCharacter_inertia hv hi]; simp)
  have hφ1 : epsMod p e φ = 1 := by
    have := congrArg (PadicInt.toZModPow e) (Cheb.padicCyclotomicCharacter_frobenius hv hφ)
    rw [map_mul, map_one, map_natCast, hℓ, mul_one] at this
    exact Units.ext (by rw [epsMod_val, this]; rfl)
  rw [map_mul, map_inv, map_mul, map_pow, hi1, hφ1] at h1
  simpa using h1

theorem lc_ofAbsGaloisRat {A : Subgroup (𝔾 p)} {B : Subgroup GQ} (hA : IsClosed (A : Set (𝔾 p))) (hbij : Set.BijOn (toAbsoluteGalois p) A B)
    (hinv : ∀ y ∈ A, ofAbsGaloisRat p (toAbsoluteGalois p y) = y) {X : Type} {f : 𝔾 p → X} (lc : IsLocallyConstant fun g : A => f g) :
    IsLocallyConstant fun x : B => f (ofAbsGaloisRat p x) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  let e : (A : Set (𝔾 p)) ≃ (B : Set GQ) := hbij.equiv _
  have ec : Continuous e := ((toAbsoluteGalois p).continuous.comp continuous_subtype_val).subtype_mk _
  let h := ec.homeoOfEquivCompactToT2 (f := e)
  have key : (fun x : B => f (ofAbsGaloisRat p x)) = (fun g : A => f g) ∘ h.symm := by
    funext x
    simp only [Function.comp_apply]
    have h1 : toAbsoluteGalois p (h.symm x).1 = x.1 := congrArg Subtype.val (h.apply_symm_apply x)
    rw [← h1, hinv _ (h.symm x).2]
  rw [key]
  exact lc.comp_continuous h.symm.continuous

theorem pow_val_add {G : Type} [Monoid G] {n : ℕ} [NeZero n] {a : G} (ha : a ^ n = 1) (x y : ZMod n) :
    a ^ (x + y).val = a ^ x.val * a ^ y.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ ha, pow_add]

theorem pow_val_one {G : Type} [Monoid G] {n : ℕ} {a : G} (ha : a ^ n = 1) : a ^ (1 : ZMod n).val = a := by
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ ha, pow_one]

theorem resDeg_eq_one {K : Subgroup (𝔾 p)} {w : Place p} (hD : w.D ≤ K) : w.resDeg K = 1 := by
  rw [Place.resDeg, inf_eq_left.2 hD, sup_eq_left.2 w.I_le_D, Subgroup.relIndex_self]

theorem isFrob_ofQ {K : Subgroup (𝔾 p)} {v : QPlace} {φ : GQ} (hD : (Place.ofQ p v).D ≤ K) (hφ : v.IsFrob φ) :
    (Place.ofQ p v).IsFrob K (ofAbsGaloisRat p φ) :=
  ⟨hD (Place.ofAbsGaloisRat_mem_D_ofQ.2 hφ.mem_D), ofAbsGaloisRat p φ, Place.isFrobQ_ofSeq (v := fun _ => v) (s := fun _ => φ) fun _ => hφ,
    by rw [resDeg_eq_one hD, pow_one, inv_mul_cancel]; exact one_mem _⟩

theorem isPair_stage {K : LimitField p} {v : QPlace} {τ φ : GQ} {e : ℕ} (hv : v.char ≠ p)
    (hD : (Place.ofQ p v).D ≤ K) (ht : v.IsTameGen τ) (hφ : v.IsFrob φ) (h0 : (Place.ofQ p v).tame (ofAbsGaloisRat p φ) = 0)
    (hℓ : ((v.char : ℕ) : ZMod (p ^ e)) = 1) : IsPair (K : Subgroup (𝔾 p)) (Place.ofQ p v) (p ^ e) (ofAbsGaloisRat p τ) (ofAbsGaloisRat p φ) := by
  set w := Place.ofQ p v with hw
  have hbD := (Place.bijOn_ofQ (p := p) v).1
  have hbI := (Place.bijOn_ofQ (p := p) v).2
  have hτI : ofAbsGaloisRat p τ ∈ w.I := Place.ofAbsGaloisRat_mem_I_ofQ.2 ht.1
  have hτD : ofAbsGaloisRat p τ ∈ w.D := w.I_le_D hτI
  have hφD : ofAbsGaloisRat p φ ∈ w.D := Place.ofAbsGaloisRat_mem_D_ofQ.2 hφ.mem_D
  have invD : ∀ y ∈ w.D, ofAbsGaloisRat p (toAbsoluteGalois p y) = y := fun y hy => Place.ofAbsGaloisRat_toGQ_of_mem_decomposition hy
  have invDK : ∀ y ∈ w.D ⊓ (K : Subgroup (𝔾 p)), ofAbsGaloisRat p (toAbsoluteGalois p y) = y := fun y hy => invD y hy.1
  have invIK : ∀ y ∈ w.I ⊓ (K : Subgroup (𝔾 p)), ofAbsGaloisRat p (toAbsoluteGalois p y) = y := fun y hy => invD y (w.I_le_D hy.1)
  have eDK : w.D ⊓ (K : Subgroup (𝔾 p)) = w.D := inf_eq_left.2 hD
  have eIK : w.I ⊓ (K : Subgroup (𝔾 p)) = w.I := inf_eq_left.2 (w.I_le_D.trans hD)
  have bDK : Set.BijOn (toAbsoluteGalois p) ((w.D ⊓ (K : Subgroup (𝔾 p)) : Subgroup (𝔾 p)) : Set (𝔾 p)) v.D := by rw [eDK]; exact hbD
  have bIK : Set.BijOn (toAbsoluteGalois p) ((w.I ⊓ (K : Subgroup (𝔾 p)) : Subgroup (𝔾 p)) : Set (𝔾 p)) v.I := by rw [eIK]; exact hbI
  have cDK : IsClosed ((w.D ⊓ (K : Subgroup (𝔾 p)) : Subgroup (𝔾 p)) : Set (𝔾 p)) := by rw [eDK]; exact w.isClosed_D
  have cIK : IsClosed ((w.I ⊓ (K : Subgroup (𝔾 p)) : Subgroup (𝔾 p)) : Set (𝔾 p)) := by rw [eIK]; exact w.isClosed_I
  have memDK : ∀ x ∈ v.D, ofAbsGaloisRat p x ∈ w.D ⊓ (K : Subgroup (𝔾 p)) := fun x hx => ⟨Place.ofAbsGaloisRat_mem_D_ofQ.2 hx, hD (Place.ofAbsGaloisRat_mem_D_ofQ.2 hx)⟩
  have memIK : ∀ x ∈ v.I, ofAbsGaloisRat p x ∈ w.I ⊓ (K : Subgroup (𝔾 p)) := fun x hx =>
    ⟨Place.ofAbsGaloisRat_mem_I_ofQ.2 hx, hD (w.I_le_D (Place.ofAbsGaloisRat_mem_I_ofQ.2 hx))⟩
  refine ⟨⟨by simpa using memIK τ ht.1, fun G _ _ f hG hf g hg => ?_⟩, ⟨?_, fun G _ _ f hG hf g hg => ?_⟩, ?_⟩
  ·
    have mul : ∀ x ∈ v.I, ∀ y ∈ v.I, f (ofAbsGaloisRat p (x * y)) = f (ofAbsGaloisRat p x) * f (ofAbsGaloisRat p y) := fun x hx y hy => by
      rw [map_mul]; exact hf.mul _ (memIK x hx) _ (memIK y hy)
    have lc := lc_ofAbsGaloisRat cIK bIK invIK hf.lc
    obtain ⟨k, hk⟩ := inertia_gen (F := fun x => f (ofAbsGaloisRat p x)) hv ht hG mul lc (hbI.mapsTo hg.1)
    have hk' : f (ofAbsGaloisRat p (toAbsoluteGalois p g)) = f (ofAbsGaloisRat p τ) ^ k := hk
    rw [← invIK g hg, hk', Set.image_singleton]
    exact pow_mem (Submonoid.subset_closure (Set.mem_singleton _)) _
  · intro x hx
    rcases hx with rfl | rfl
    exacts [memDK τ (v.I_le_D ht.1), memDK φ hφ.mem_D]
  ·
    have mul : ∀ x ∈ v.D, ∀ y ∈ v.D, f (ofAbsGaloisRat p (x * y)) = f (ofAbsGaloisRat p x) * f (ofAbsGaloisRat p y) := fun x hx y hy => by
      rw [map_mul]; exact hf.mul _ (memDK x hx) _ (memDK y hy)
    have lc := lc_ofAbsGaloisRat cDK bDK invDK hf.lc
    have := decomp_gen (F := fun x => f (ofAbsGaloisRat p x)) hv ht hφ hG mul lc (hbD.mapsTo hg.1)
    rw [← invDK g hg, Set.image_pair]
    exact this
  ·
    intro G _ _ a b hG hab ha
    classical
    obtain ⟨u, hu1, hu2⟩ := Cheb.exists_unramChar K w
    obtain ⟨N, hN⟩ := IsPGroup.iff_orderOf.1 hG b
    have hb : b ^ p ^ N = 1 := hN ▸ pow_orderOf_eq_one b
    have hunit : IsUnit (w.tame (ofAbsGaloisRat p τ)) :=
      PadicInt.isUnit_iff.2 (Cheb.norm_tame (v := fun _ => v) (.of_forall fun _ => hv) (t := fun _ => τ) fun _ => ht)
    obtain ⟨c, hc⟩ : ∃ c : ℤ_[p], w.tame (ofAbsGaloisRat p τ) * c = 1 := ⟨↑hunit.unit⁻¹, by simp⟩
    have hNe : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    have hNN : NeZero (p ^ N) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let A : 𝔾 p → ZMod (p ^ e) := fun g => PadicInt.toZModPow e (w.tame g * c)
    let Bf : ↥(w.D ⊓ (K : Subgroup (𝔾 p))) → ZMod (p ^ N) := fun g => PadicInt.toZModPow N (u g).toAdd
    obtain ⟨f, fapp⟩ : ∃ f : 𝔾 p → G, ∀ (g : 𝔾 p) (h : g ∈ w.D ⊓ (K : Subgroup (𝔾 p))),
        f g = a ^ (A g).val * b ^ (Bf ⟨g, h⟩).val :=
      ⟨fun g => if h : g ∈ w.D ⊓ (K : Subgroup (𝔾 p)) then a ^ (A g).val * b ^ (Bf ⟨g, h⟩).val else 1, fun g h => dif_pos h⟩
    have epsg : ∀ g ∈ w.D, PadicInt.toZModPow e (eps p g : ℤ_[p]) = 1 := fun g hg => by
      have := epsMod_D hv hφ hℓ (hbD.mapsTo hg)
      rw [Cheb.eps_apply]
      exact congrArg Units.val this
    have Aadd : ∀ g ∈ w.D, ∀ h, A (g * h) = A g + A h := fun g hg h => by
      simp only [A, Place.tame_mul, add_mul, map_add, map_mul, epsg g hg, one_mul]
    refine ⟨f, ⟨fun g hg h hh => ?_, ?_, fun w' hw' => absurd trivial hw'⟩, ?_, ?_⟩
    · rw [fapp g hg, fapp h hh, fapp _ (mul_mem hg hh), Aadd g hg.1 h]
      have hB : Bf ⟨g * h, mul_mem hg hh⟩ = Bf ⟨g, hg⟩ + Bf ⟨h, hh⟩ := by
        simp only [Bf]
        rw [show (⟨g * h, mul_mem hg hh⟩ : ↥(w.D ⊓ (K : Subgroup (𝔾 p)))) = ⟨g, hg⟩ * ⟨h, hh⟩ from rfl, map_mul, toAdd_mul,
          map_add]
      rw [hB, pow_val_add ha, pow_val_add hb]
      have hc1 := (Commute.pow_pow hab.symm (Bf ⟨g, hg⟩).val (A h).val).eq
      calc a ^ (A g).val * a ^ (A h).val * (b ^ (Bf ⟨g, hg⟩).val * b ^ (Bf ⟨h, hh⟩).val)
          = a ^ (A g).val * (a ^ (A h).val * b ^ (Bf ⟨g, hg⟩).val) * b ^ (Bf ⟨h, hh⟩).val := by group
        _ = a ^ (A g).val * (b ^ (Bf ⟨g, hg⟩).val * a ^ (A h).val) * b ^ (Bf ⟨h, hh⟩).val := by rw [hc1]
        _ = _ := by group
    · have lcA : IsLocallyConstant fun g : ↥(w.D ⊓ (K : Subgroup (𝔾 p))) => A g :=
        (Qb.isLocallyConstant_toZModPow e).comp_continuous ((w.continuous_tame.comp continuous_subtype_val).mul continuous_const)
      have lcB : IsLocallyConstant Bf :=
        (Qb.isLocallyConstant_toZModPow N).comp_continuous (continuous_toAdd.comp u.continuous)
      have := (lcA.prodMk lcB).comp (fun z : ZMod (p ^ e) × ZMod (p ^ N) => a ^ z.1.val * b ^ z.2.val)
      convert this using 1
      funext g
      exact fapp g g.2
    · rw [fapp _ (memDK τ (v.I_le_D ht.1))]
      have h1 : A (ofAbsGaloisRat p τ) = 1 := by simp only [A, hc, map_one]
      have h2 : Bf ⟨ofAbsGaloisRat p τ, memDK τ (v.I_le_D ht.1)⟩ = 0 := by
        simp only [Bf, hu1 ⟨ofAbsGaloisRat p τ, memDK τ (v.I_le_D ht.1)⟩ hτI, toAdd_one, map_zero]
      rw [h1, h2, pow_val_one ha, ZMod.val_zero, pow_zero, mul_one]
    · rw [fapp _ (memDK φ hφ.mem_D)]
      have h1 : A (ofAbsGaloisRat p φ) = 0 := by simp only [A, h0, zero_mul, map_zero]
      have h2 : Bf ⟨ofAbsGaloisRat p φ, memDK φ hφ.mem_D⟩ = 1 := by
        simp only [Bf, hu2 ⟨ofAbsGaloisRat p φ, memDK φ hφ.mem_D⟩ (isFrob_ofQ hD hφ), toAdd_ofAdd, map_one]
      rw [h1, h2, pow_val_one hb, ZMod.val_zero, pow_zero, one_mul]

theorem ofQ_not_mem_pPlaces {v : QPlace} (hv : v.char ≠ p) : Place.ofQ p v ∉ pPlaces p := fun h => by
  have := Cheb.char_eq_const.1 (show (Place.ofSeq p fun _ => v).char = Filter.Germ.const p from h)
  exact hv this.exists.choose_spec

theorem exists_frobenius_tame_eq_zero {v : QPlace} (hv : v.char ≠ p) : ∃ φ, v.IsFrob φ ∧ (Place.ofQ p v).tame (ofAbsGaloisRat p φ) = 0 := by
  obtain ⟨φ₀, h₀⟩ := v.exists_isFrob
  set w := Place.ofQ p v
  obtain ⟨σ, hσI, hσ⟩ := Cheb.tame_surjOn (ofQ_not_mem_pPlaces hv)
    (-(↑(eps p (ofAbsGaloisRat p φ₀))⁻¹ * w.tame (ofAbsGaloisRat p φ₀)))
  have hD : ofAbsGaloisRat p φ₀ * σ ∈ w.D := mul_mem (Place.ofAbsGaloisRat_mem_D_ofQ.2 h₀.mem_D) (w.I_le_D hσI)
  have e1 : ofAbsGaloisRat p (toAbsoluteGalois p (ofAbsGaloisRat p φ₀ * σ)) = ofAbsGaloisRat p φ₀ * σ := Place.ofAbsGaloisRat_toGQ_of_mem_decomposition hD
  refine ⟨toAbsoluteGalois p (ofAbsGaloisRat p φ₀ * σ), h₀.isFrob_iff.2 ?_, ?_⟩
  · rw [map_mul, toAbsGaloisRat_ofAbsGaloisRat, inv_mul_cancel_left]
    exact (Place.bijOn_ofQ (p := p) v).2.mapsTo hσI
  · rw [e1, Place.tame_mul, hσ, mul_neg, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, add_neg_cancel]

end ArtinAllFields.EF.MC.ParallelDensity.MarkingLevels
