import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProductDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YCorner
open ArtinSoluble ArtinSoluble.CA ArtinSoluble.DiscreteCohomology ArtinAllFields ArtinAllFields.Gal IsLocalRing

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev}

theorem hom_clKer {Y : Type} [AddCommGroup Y] {d : F.G → Y} (hd : ∀ a b, d (a * b) = d a + d b)
    (hlc : IsLocallyConstant d) {N : ℕ} (hN : ∀ y : Y, p ^ N • y = 0) (hu : ∀ g ∈ inertiaOff F.G S.set, d g = 0) :
    ∀ g ∈ clKer F.G S.set, d g = 0 := by
  intro g hg
  let φ : F.G →* Multiplicative Y := MonoidHom.mk' (fun g => Multiplicative.ofAdd (d g))
    fun a b => by rw [hd]; rfl
  have h : clKer F.G S.set ≤ φ.ker := by
    refine sInf_le ⟨hlc.isOpen_fiber 0, ?_, ⟨N, fun x => ?_⟩, fun w hw x hx => hu x ⟨w, hw, hx⟩⟩
    · exact Abelianization.commutator_subset_ker φ
    · rw [MonoidHom.mem_ker, map_pow]
      exact hN (d x)
  exact h hg

theorem inertia_conj {j : F.G} (hj : j ∈ inertiaOff F.G S.set) (b : F.G) :
    b * j * b⁻¹ ∈ inertiaOff F.G S.set := by
  obtain ⟨w, hw, hI⟩ := hj
  refine ⟨(b : 𝔾 p) • w, fun h => hw ?_, ?_⟩
  · simpa using S.isLevel.stable _ (inv_mem b.2) _ h
  · simpa [Subgroup.coe_mul] using (Place.conj_mem_I_smul (g := (b : 𝔾 p)) (w := w)).2 hI

theorem smul_eq_val {M : Type} [AddCommGroup M] [Module ℤ_[p] M] {N : ℕ} (hN : ∀ m : M, p ^ N • m = 0)
    (u : ℤ_[p]) (m : M) : u • m = (PadicInt.toZModPow N u).val • m := by
  rw [← pmul_eq_smul ⟨N, hN⟩, pmul_eq hN]

theorem exists_ptors {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [Finite M] : ∃ N : ℕ, ∀ m : M, p ^ N • m = 0 := by
  obtain ⟨e, c, hc, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := M)).ne' p (Fact.out : p.Prime).ne_one
  refine ⟨e, fun m => ?_⟩
  have hu : IsUnit (c : ℤ_[p]) := IsLocalRing.notMem_maximalIdeal.1 fun h => hc <| by
    rwa [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff] at h
  have h0 : Nat.card M • m = 0 := card_nsmul_eq_zero'
  rw [he, mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul ℤ_[p] c] at h0
  exact hu.smul_eq_zero.1 h0

theorem eps_sub_one (g : F.G) : (eps p g : ℤ_[p]) - 1 = F.q * F.dε g := by
  have := F.ε_eq g
  change (eps p g : ℤ_[p]) = _ at this
  rw [this, add_sub_cancel_left]

omit [Fact p.Prime] in
theorem exists_pPlace (E : ImagQuad p) : ∃ w, w ∈ pPlaces p := by
  obtain ⟨w, hw⟩ := E.nonempty_Pbar
  exact ⟨w, E.Pbar_subset_pPlaces hw⟩

theorem hom_sigma {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y] (hS : S.L1) {d : F.G → Y}
    (hd : ∀ a b, d (a * b) = d a + d b) (hlc : IsLocallyConstant d) (hu : ∀ g ∈ inertiaOff F.G S.set, d g = 0)
    (hD : ∀ w ∈ S.set, Place.IsDeep F.G w → ∀ g : F.G, ↑g ∈ w.D → d g = 0) {g0 : F.G} (hσ : F.σ g0 ≠ 0) :
    ∀ g, d g = (F.σ g * (F.σ g0)⁻¹) • d g0 := by
  intro g
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun l => ?_
  obtain ⟨c, hc⟩ := hS (fun g => l (d g)) ⟨fun a b => by simp [hd],
    hom_clKer (N := 1) (fun a b => by rw [hd, map_add]) (hlc.comp l) (fun y => by simp)
      fun g hg => by rw [hu g hg, map_zero]⟩ fun w hw hd' g hg => by rw [hD w hw hd' g hg, map_zero]
  have c1 : l (d g) = c * F.σ g := congrFun hc g
  have c0 : l (d g0) = c * F.σ g0 := congrFun hc g0
  rw [map_sub, map_smul, c1, c0, smul_eq_mul]
  field_simp
  ring

theorem sha (hF : F.F1) (hS : S.L1) :
    ∀ {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [Finite M] (h : F.G → M), IsLocallyConstant h →
      (∀ a b, h (a * b) = h a + (eps p a : ℤ_[p]) • h b) → (∀ g ∈ inertiaOff F.G S.set, h g = 0) →
      (∀ w ∈ S.set, ∃ m, ∀ g : F.G, ↑g ∈ w.D → h g = (eps p g : ℤ_[p]) • m - m) →
      ∃ m, ∀ g, h g = (eps p g : ℤ_[p]) • m - m := by
  intro M
  induction hn : Nat.card M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
  subst hn
  intro _ _ _ h hlc hm hu hl
  obtain ⟨N, hN⟩ := exists_ptors (p := p) (M := M)
  let T : Submodule ℤ_[p] M := LinearMap.ker ((p : ℤ_[p]) • (LinearMap.id : M →ₗ[ℤ_[p]] M))
  have hT : ∀ x : T, (p : ℤ_[p]) • (x : M) = 0 := fun x => x.2
  rcases subsingleton_or_nontrivial M with _ | _
  · exact ⟨0, fun g => Subsingleton.elim _ _⟩
  have hne : T ≠ ⊥ := by
    intro e
    have inj : Function.Injective ((p : ℤ_[p]) • (LinearMap.id : M →ₗ[ℤ_[p]] M)) := LinearMap.ker_eq_bot.1 e
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    have := inj.iterate N
    refine hx (this ?_)
    have it : ∀ (k : ℕ) (y : M), (⇑((p : ℤ_[p]) • (LinearMap.id : M →ₗ[ℤ_[p]] M)))^[k] y = (p : ℤ_[p]) ^ k • y := by
      intro k y
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ih, LinearMap.smul_apply, LinearMap.id_apply, ← mul_smul, pow_succ']
    rw [it, it, smul_zero, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hN]
  have : Finite (M ⧸ T) := Finite.of_surjective _ T.mkQ_surjective
  have hcard : Nat.card (M ⧸ T) < Nat.card M := by
    rw [Submodule.card_eq_card_quotient_mul_card T]
    have : Nontrivial T := Submodule.nontrivial_iff_ne_bot.2 hne
    have h1 : 1 < Nat.card T := Finite.one_lt_card
    have h2 : 0 < Nat.card (M ⧸ T) := Nat.card_pos
    nlinarith
  obtain ⟨mb, hmb⟩ := ih _ hcard rfl (fun g => T.mkQ (h g)) (hlc.comp _)
    (fun a b => by simp only [hm, map_add, map_smul]) (fun g hg => by simp [hu g hg])
    (fun w hw => (hl w hw).elim fun m hm => ⟨T.mkQ m, fun g hg => by simp only [hm g hg, map_sub, map_smul]⟩)
  obtain ⟨m, rfl⟩ := T.mkQ_surjective mb
  have ht : ∀ g, h g - ((eps p g : ℤ_[p]) • m - m) ∈ T := fun g =>
    (Submodule.Quotient.mk_eq_zero T).1 (by
      have := hmb g
      rw [← map_smul, ← map_sub] at this
      change T.mkQ _ = 0
      rw [map_sub, this, sub_self])
  let t : F.G → T := fun g => ⟨_, ht g⟩
  have kill : ∀ (g : F.G) (x : T), ((eps p g : ℤ_[p]) - 1) • (x : M) = 0 := by
    intro g x
    obtain ⟨c, hc⟩ := F.mu g g.2
    rw [hc, mul_comm, mul_smul, hT, smul_zero]
  have tmul : ∀ a b, t (a * b) = t a + t b := by
    intro a b
    apply Subtype.ext
    have := kill a (t b)
    simp only [t, sub_smul, one_smul, smul_sub] at this
    rw [sub_eq_zero] at this
    simp only [t, Submodule.coe_add, hm a b, Subgroup.coe_mul, map_mul, Units.val_mul, mul_smul]
    linear_combination (norm := module) this
  have tlc : IsLocallyConstant t := by
    have e : IsLocallyConstant fun g : F.G => PadicInt.toZModPow N (eps p g : ℤ_[p]) :=
      (Qb.isLocallyConstant_toZModPow N).comp_continuous
        (Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val))
    have e' : IsLocallyConstant fun g : F.G => h g - ((eps p g : ℤ_[p]) • m - m) := by
      simp only [smul_eq_val hN]
      exact hlc.comp₂ e fun x z => x - (z.val • m - m)
    exact e'.desc _ Subtype.val Subtype.coe_injective
  have tu : ∀ g ∈ inertiaOff F.G S.set, t g = 0 := by
    rintro g ⟨w, hw, hI⟩
    apply Subtype.ext
    have := hu g ⟨w, hw, hI⟩
    have e := Place.eps_eq_one_of_mem_I (fun a => hw (S.isLevel.pPlaces_subset a)) hI
    simp [t, this, e]
  obtain ⟨w0, hw0⟩ := exists_pPlace E
  obtain ⟨g0, hg0, hσ⟩ := hF w0 hw0
  let _ : Module (ZMod p) T := AddCommGroup.zmodModule fun x : T => Subtype.ext (by
    rw [Submodule.coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul ℤ_[p]]; exact hT x)
  have tσ : ∀ g, t g = (F.σ g * (F.σ g0)⁻¹) • t g0 :=
    hom_sigma hS tmul tlc tu (fun w hw hd g hg => by
      obtain ⟨mw, hmw⟩ := hl w hw
      have e : eps p (g : 𝔾 p) = 1 := mem_epsKer.1 (hd.2 ⟨hg, g.2⟩)
      exact Subtype.ext (by simp [t, hmw g hg, e])) hσ
  have hd0 : IsUnit (F.dε g0) := by
    refine IsLocalRing.notMem_maximalIdeal.1 fun e => hσ ?_
    rwa [← PadicInt.ker_toZMod, RingHom.mem_ker] at e
  obtain ⟨mw, hmw⟩ := hl w0 (S.isLevel.pPlaces_subset hw0)
  refine ⟨mw, fun g => ?_⟩
  let u : ℤ_[p] := F.dε g * ↑hd0.unit⁻¹
  have hu' : F.σ g * (F.σ g0)⁻¹ = PadicInt.toZMod u := by
    have e : PadicInt.toZMod (↑hd0.unit⁻¹ : ℤ_[p]) * F.σ g0 = 1 := by
      rw [Fld.σ, ← map_mul, hd0.val_inv_mul, map_one]
    simp only [u, map_mul]
    rw [show PadicInt.toZMod (F.dε g) = F.σ g from rfl, ← eq_inv_of_mul_eq_one_left e]
  have hsm : (t g : M) = u • (t g0 : M) := by
    rw [tσ g, hu', ← ZMod.natCast_zmod_val (PadicInt.toZMod u), Nat.cast_smul_eq_nsmul, Submodule.coe_smul_of_tower,
      ← Nat.cast_smul_eq_nsmul ℤ_[p], eq_comm, ← sub_eq_zero, ← sub_smul]
    have : u - ((PadicInt.toZMod u).val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p])} := by
      rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast,
        ZMod.natCast_zmod_val, sub_self]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 this
    rw [← hc, mul_smul, hT, smul_zero]
  have key : (t g0 : M) = ((F.q : ℤ_[p]) * F.dε g0) • (mw - m) := by
    simp only [t, hmw g0 hg0, ← eps_sub_one]
    module
  have e : u * ((F.q : ℤ_[p]) * F.dε g0) = (eps p g : ℤ_[p]) - 1 := by
    rw [eps_sub_one, show u * ((F.q : ℤ_[p]) * F.dε g0) = (F.q : ℤ_[p]) * F.dε g * (↑hd0.unit⁻¹ * F.dε g0) by ring,
      hd0.val_inv_mul, mul_one]
  rw [key, ← mul_smul, e] at hsm
  simp only [t] at hsm
  rw [sub_eq_iff_eq_add] at hsm
  rw [hsm]
  module

theorem finite_cochain (hF : F.F1) (hS : S.L1) {M : Type} [AddCommGroup M] [Finite M] {n : ℕ}
    (hn : ∀ m : M, p ^ n • m = 0) (f : F.G → F.G → M) (hc : IsLocallyConstant (Function.uncurry f))
    (h2 : ∀ g h l, f g h + f (g * h) l = f h l + f g (h * l))
    (hu : ∀ g, ∀ h ∈ inertiaOff F.G S.set, f g h = 0 ∧ f h g = 0)
    (hl : ∀ w ∈ S.set, ∃ e : F.G → M, SmoothOn w.D e ∧
      ∀ a b : F.G, ↑a ∈ w.D → ↑b ∈ w.D → e (a * b) = e a + e b + f a b) :
    ∃ e : F.G → M, IsLocallyConstant e ∧ (∀ g ∈ inertiaOff F.G S.set, e g = 0) ∧
      ∀ g h, e (g * h) = e g + e h + f g h := by
  let ρ : Representation ℤ F.G M := Representation.trivial ℤ F.G M
  have hρ : IsFin p ρ := ⟨inferInstance, fun _ => ⟨default, fun _ _ => rfl⟩, n, hn⟩
  obtain ⟨ρ', hB⟩ := Dual.exists_dual hρ hn
  have hn' : ∀ y : M →+ ZMod (p ^ n), p ^ n • y = 0 := fun y => AddMonoidHom.ext fun x => by
    rw [AddMonoidHom.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl
  let _ : Module (ZMod (p ^ n)) (M →+ ZMod (p ^ n)) := AddCommGroup.zmodModule hn'
  let _ : Module ℤ_[p] (M →+ ZMod (p ^ n)) := Module.compHom _ (PadicInt.toZModPow (p := p) n)
  have act : ∀ (g : F.G) (y : M →+ ZMod (p ^ n)), ρ' g y = (eps p g : ℤ_[p]) • y := by
    intro g y
    rw [← pmul_eq_smul ⟨n, hn'⟩]
    refine AddMonoidHom.ext fun x => ?_
    have e := hB.equiv g x y
    have e' := map_pmul ⟨n, hn'⟩ (IsTorsionKilledByPow.zmod (p := p) n) (AddMonoidHom.eval x) (eps p g : ℤ_[p]) y
    simp [ρ] at e e'
    rw [e', ← e]
  have h1 : ∀ h' ∈ Dual.Z1S ρ' S.set, (∀ w ∈ S.set, h' ∈ B1 ρ' w.D) → h' ∈ B1 ρ' ⊤ := by
    intro h' hh hloc
    have : Finite (M →+ ZMod (p ^ n)) := hB.right.finite
    obtain ⟨U, hU⟩ := hh.1.1
    have lc : IsLocallyConstant h' := by
      refine (IsLocallyConstant.iff_exists_open _).2 fun a =>
        ⟨(fun b : F.G => (a : 𝔾 p)⁻¹ * b) ⁻¹' U, U.isOpen.preimage (by fun_prop), by simp, fun b hb => ?_⟩
      simpa using hU a (a⁻¹ * b) trivial trivial hb
    obtain ⟨m, hm⟩ := sha hF hS h' lc (fun a b => by rw [hh.1.2 a b trivial trivial, act])
      (fun g ⟨w, hw, hg⟩ => hh.2 w hw g hg)
      (fun w hw => (hloc w hw).elim fun m hm => ⟨m, fun g hg => by rw [hm g hg, act]⟩)
    exact ⟨m, fun g _ => by rw [hm g, act]⟩
  obtain ⟨u, su, uI, hu'⟩ := Dual.hasse_level (E.complex.mono F.le) S.isLevel hB (fun _ _ _ _ _ => rfl) h1
    (c := f) ⟨Selmer.smoothOn₂_of hc _, fun a b c _ _ _ => by
      change f (a * b) c + f a b = f b c + f a (b * c)
      rw [← h2, add_comm]⟩
    (fun w hw a b j _ _ hj => by
      have ij : j ∈ inertiaOff F.G S.set := ⟨w, hw, hj⟩
      have right : ∀ a b, ∀ j ∈ inertiaOff F.G S.set, f a (b * j) = f a b := fun a b j hj => by
        have := h2 a b j
        rw [(hu (a * b) j hj).1, (hu b j hj).1, add_zero, zero_add] at this
        exact this.symm
      refine ⟨?_, right a b j ij⟩
      have ij' := inertia_conj ij b⁻¹
      have := h2 a j b
      rw [(hu a j ij).1, (hu b j ij).2, zero_add, zero_add, show j * b = b * (b⁻¹ * j * b⁻¹⁻¹) by group,
        right a b _ ij'] at this
      exact this)
    (fun w hw => by
      obtain ⟨e, se, he⟩ := hl w hw
      refine ⟨-e, se.comp₂ se fun x _ => -x, fun a b ha hb => ?_⟩
      change f a b = -e b - -e (a * b) + -e a
      rw [he a b ha hb]; abel)
  refine ⟨fun g => -u g, ?_, fun g ⟨w, hw, hI⟩ => ?_, fun g h => ?_⟩
  · obtain ⟨U, hU⟩ := su
    refine (IsLocallyConstant.iff_exists_open _).2 fun a =>
      ⟨(fun b : F.G => (a : 𝔾 p)⁻¹ * b) ⁻¹' U, U.isOpen.preimage (by fun_prop), by simp, fun b hb => ?_⟩
    simpa using hU a (a⁻¹ * b) trivial trivial hb
  · have a := uI w hw 1 g hI
    rw [one_mul] at a
    have b := hu' 1 1
    have c := (hu 1 g ⟨w, hw, hI⟩).1
    have d := h2 1 1 g
    rw [(hu (1 * 1) g ⟨w, hw, hI⟩).1, c, one_mul, c, add_zero, zero_add] at d
    rw [d, mul_one] at b
    simp [ρ] at b
    simp [a, ← b]
  · have := hu' g h
    simp [ρ] at this
    rw [this]; module

end ArtinAllFieldsProofs.YCorner
