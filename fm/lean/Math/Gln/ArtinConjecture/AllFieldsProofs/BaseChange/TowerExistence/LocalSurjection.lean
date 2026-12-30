import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerExistence.IndependentHomomorphism
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TowerMarkedPrimes
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem eq_one_of_clKer {D : Subgroup (𝔾 p)} {A : Type} [CommGroup A] [TopologicalSpace A] [IsFiniteZpModule p A]
    (f : D →ₜ* A) {x : D} (hx : x ∈ clKer D Set.univ) : f x = 1 :=
  IsFiniteZpModule.eq_one fun U => clKer_le_comap_open f U (IsFiniteZpModule.exists_pow_mem U) (fun w hw => absurd (Set.mem_univ w) hw) hx

omit hp in
theorem exists_descend {D : Subgroup (𝔾 p)} {A : Type} [CommGroup A] [TopologicalSpace A] [IsFiniteZpModule p A]
    (f : D →ₜ* A) : ∃ f' : Cl D Set.univ →ₜ* A, ∀ x, f' (toCl D Set.univ x) = f x :=
  ⟨⟨QuotientGroup.lift (clKer D Set.univ) f.toMonoidHom fun _ hx => eq_one_of_clKer f hx,
    (map_continuous f).quotient_lift _⟩, fun _ => rfl⟩

theorem zpFinite_zmod' (n : ℕ) : IsFiniteZpModule p (Multiplicative (ZMod (p ^ n))) :=
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  .of_isPGroup (IsPGroup.of_card (n := n) (by simp))

variable {E : ImagQuad p} {F : Fld E} {S : F.Lev}

theorem two_le_locDeg {w : Place p} (hw : w ∈ pPlaces p) : 2 ≤ w.locDeg F.G := by
  obtain ⟨g, hg, he⟩ := exists_mem_I_eps_eq hw (-1)
  have h : ¬ w.D ≤ F.G := fun le => by
    have h2 := map_dvd PadicInt.toZMod (F.mu g (le (w.I_le_D hg)))
    rw [he, map_natCast, ZMod.natCast_self, zero_dvd_iff] at h2
    simp only [Units.val_neg, Units.val_one, map_sub, map_neg, map_one] at h2
    have : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h2
    exact F.odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 this))
  have h0 : F.G.relIndex w.D ≠ 0 := (inferInstance : (F.G.subgroupOf w.D).FiniteIndex).index_ne_zero
  have h1 : F.G.relIndex w.D ≠ 1 := fun e => h (Subgroup.relIndex_eq_one.1 e)
  rw [Place.locDeg]
  omega

theorem card_wild (v : F.Prime) (hw : v.place ∈ pPlaces p) (n : ℕ) [Finite (v.H →ₜ* Multiplicative (ZMod (p ^ n)))] :
    p ^ (n * 3) ≤ Nat.card (v.H →ₜ* Multiplicative (ZMod (p ^ n))) := by
  classical
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have := zpFinite_zmod' (p := p) n
  obtain ⟨ρ', d⟩ := Dual.exists_dual (K := F.K) (ρ := Representation.trivial ℤ F.K.toSubgroup (ZMod (p ^ n)))
    ⟨inferInstance, fun _ => ⟨default, fun _ _ => rfl⟩, n, fun m => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
    (n := n) (fun m => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  have c := Dual.card_Z1_local_euler_characteristic d v.place
  have := d.right.finite
  rw [Dual.pDeg, if_pos hw, Nat.card_zmod] at c
  refine le_trans ?_ (le_trans c.ge (Nat.card_le_card_of_injective (fun h => ?_) ?inj))
  · refine le_trans ?_ (Nat.le_mul_of_pos_right _ Nat.card_pos)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp.out.pos (Nat.mul_le_mul_left _ (Nat.add_le_add_left (two_le_locDeg (F := F) hw) 1))
  · let f : ↥(v.place.D ⊓ F.G) →ₜ* Multiplicative (ZMod (p ^ n)) :=
      ⟨MonoidHom.mk' (fun x => Multiplicative.ofAdd (h.1 ⟨x, x.2.2⟩)) fun x y => by
        rw [← ofAdd_add]
        exact congrArg Multiplicative.ofAdd (h.2.1.2 ⟨x, x.2.2⟩ ⟨y, y.2.2⟩ x.2.1 y.2.1),
      (IsLocallyConstant.iff_eventually_eq _).2 (fun x => by
        obtain ⟨U, hU⟩ := h.2.1.1
        have hx : {y : ↥(v.place.D ⊓ F.G) | ((x⁻¹ * y : ↥(v.place.D ⊓ F.G)) : 𝔾 p) ∈ U} ∈ nhds x :=
          (U.isOpen.preimage (continuous_subtype_val.comp (continuous_const_mul x⁻¹))).mem_nhds (show ((x⁻¹ * x : ↥(v.place.D ⊓ F.G)) : 𝔾 p) ∈ U by rw [inv_mul_cancel]; exact one_mem U)
        filter_upwards [hx] with y hy
        refine congrArg Multiplicative.ofAdd ?_
        have := hU ⟨x, x.2.2⟩ ⟨_, (x⁻¹ * y).2.2⟩ x.2.1 (x⁻¹ * y).2.1 hy
        refine Eq.trans ?_ this
        exact congrArg h.1 (Subtype.ext (mul_inv_cancel_left (x : 𝔾 p) (y : 𝔾 p)).symm)) |>.continuous⟩
    exact (exists_descend f).choose
  case inj =>
    intro h h' e
    ext g
    by_cases hg : ↑g ∈ v.place.D
    · have e' := DFunLike.congr_fun e (toCl (v.place.D ⊓ F.G) Set.univ ⟨g, hg, g.2⟩)
      rw [(exists_descend _).choose_spec, (exists_descend _).choose_spec] at e'
      exact Multiplicative.ofAdd.injective e'
    · rw [h.2.2 g hg, h'.2.2 g hg]

theorem card_deep (v : F.Prime) (hw : v.place.IsDeep F.G) (n : ℕ) [Finite (v.H →ₜ* Multiplicative (ZMod (p ^ n)))] :
    p ^ (n * 2) ≤ Nat.card (v.H →ₜ* Multiplicative (ZMod (p ^ n))) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have := zpFinite_zmod' (p := p) n
  obtain ⟨q, hq, ho⟩ := hw.1.exists_marked F.K
  have hd : q.IsDeep F.G := ⟨ho, hq ▸ hw⟩
  obtain ⟨c, hτ, hφ, -⟩ := hd.exists_coords
  have le : v.place.D ⊓ F.G = q.w.D ⊓ F.G := by rw [hq]
  let ι : ↥(v.place.D ⊓ F.G) →ₜ* ↥(q.w.D ⊓ F.G) := ⟨Subgroup.inclusion le.le, continuous_inclusion le.le⟩
  let L (a : Fin 2 → ZMod (p ^ n)) : ↥(v.place.D ⊓ F.G) →ₜ* Multiplicative (ZMod (p ^ n)) :=
    ContinuousMonoidHom.comp
      ⟨MonoidHom.mk' (fun x : Multiplicative (ℤ_[p] × ℤ_[p]) => Multiplicative.ofAdd
          (a 0 * PadicInt.toZModPow n x.toAdd.1 + a 1 * PadicInt.toZModPow n x.toAdd.2)) fun x y => by
        rw [← ofAdd_add]; simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, map_add]; ring_nf,
        continuous_ofAdd.comp (((continuous_of_discreteTopology (f := fun z => a 0 * z)).comp
            ((Aux.continuous_red n).comp (continuous_fst.comp continuous_toAdd))).add
          ((continuous_of_discreteTopology (f := fun z => a 1 * z)).comp
            ((Aux.continuous_red n).comp (continuous_snd.comp continuous_toAdd))))⟩ (c.comp ι)
  have key : Function.Injective fun a => (exists_descend (L a)).choose := fun a a' e => by
    have hτm : q.τ ∈ v.place.D ⊓ F.G := le ▸ ⟨q.w.I_le_D ho.isTau.1.1, ho.isTau.1.2⟩
    have hφm : q.φ ∈ v.place.D ⊓ F.G := le ▸ ⟨ho.isFrob.mem_D, ho.isFrob.1⟩
    have h1 := DFunLike.congr_fun e (toCl _ Set.univ ⟨_, hτm⟩)
    have h2 := DFunLike.congr_fun e (toCl _ Set.univ ⟨_, hφm⟩)
    simp only [(exists_descend (L _)).choose_spec] at h1 h2
    have c1 : c (ι ⟨_, hτm⟩) = .ofAdd (1, 0) := hτ _ rfl
    have c2 : c (ι ⟨_, hφm⟩) = .ofAdd (0, 1) := hφ _ rfl
    have v1 : ∀ a, L a ⟨_, hτm⟩ = Multiplicative.ofAdd (a 0) := fun a => by
      change Multiplicative.ofAdd (a 0 * PadicInt.toZModPow n (c (ι ⟨_, hτm⟩)).toAdd.1 +
        a 1 * PadicInt.toZModPow n (c (ι ⟨_, hτm⟩)).toAdd.2) = _
      rw [c1]; simp
    have v2 : ∀ a, L a ⟨_, hφm⟩ = Multiplicative.ofAdd (a 1) := fun a => by
      change Multiplicative.ofAdd (a 0 * PadicInt.toZModPow n (c (ι ⟨_, hφm⟩)).toAdd.1 +
        a 1 * PadicInt.toZModPow n (c (ι ⟨_, hφm⟩)).toAdd.2) = _
      rw [c2]; simp
    rw [v1, v1] at h1
    rw [v2, v2] at h2
    funext i
    fin_cases i
    exacts [Multiplicative.ofAdd.injective h1, Multiplicative.ofAdd.injective h2]
  calc p ^ (n * 2) = Nat.card (Fin 2 → ZMod (p ^ n)) := by simp [pow_mul]
    _ ≤ _ := Nat.card_le_card_of_injective _ key

theorem exists_local (v : F.Prime) {ψ : F.G → ℤ_[p]} (hψ : ψ ∈ S.homs ℤ_[p])
    (hv : v.place ∈ pPlaces p ∨ v.place.IsDeep F.G) (hn : ¬ Van (bar ψ) v.place)
    (hw : v.place ∈ pPlaces p → ∃ g : F.G, ↑g ∈ v.place.D ∧ F.σ g ≠ 0 ∧ bar ψ g = 0) :
    ∃ f : v.H →ₜ* Multiplicative ℤ_[p],
      (∀ a b, ∃ (g : F.G) (hg : (g : 𝔾 p) ∈ v.place.D), ψ g = a ∧ (f (toCl v.D Set.univ ⟨g, hg, g.2⟩)).toAdd = b) ∧
      (v.place ∈ pPlaces p → ∃ (g : F.G) (hg : (g : 𝔾 p) ∈ v.place.D),
        F.σ g ≠ 0 ∧ ψ g = 0 ∧ (f (toCl v.D Set.univ ⟨g, hg, g.2⟩)).toAdd = 0) := by
  have : IsFiniteZpModule p v.H := LocalFinite.zpFinite F.K v.place _
  have res : ∀ η ∈ S.homs ℤ_[p], ∃ f : v.H →ₜ* Multiplicative ℤ_[p],
      ∀ (g : F.G) (hg : (g : 𝔾 p) ∈ v.place.D), (f (toCl v.D Set.univ ⟨g, hg, g.2⟩)).toAdd = η g := fun η h => by
    obtain ⟨f, hf⟩ := exists_descend (D := v.D) (A := Multiplicative ℤ_[p])
      ⟨MonoidHom.mk' (fun x : v.D => Multiplicative.ofAdd (η ⟨x, x.2.2⟩)) fun x y => by
          rw [← ofAdd_add, ← h.1]; rfl,
        continuous_ofAdd.comp ((S.mem_homs_padic.1 h).2.1.comp
          ((continuous_subtype_val).subtype_mk _))⟩
    exact ⟨f, fun g hg => congrArg Multiplicative.toAdd (hf ⟨g, hg, g.2⟩)⟩
  obtain ⟨Ψ, hΨ⟩ := res ψ hψ
  have sur : ∀ z : v.H, ∃ (g : F.G) (hg : (g : 𝔾 p) ∈ v.place.D), toCl v.D Set.univ ⟨g, hg, g.2⟩ = z :=
    (toCl_surjective _ _).forall.2 fun x => ⟨⟨x, x.2.2⟩, x.2.1, rfl⟩
  obtain ⟨g₁, hg₁, hne⟩ : ∃ g : F.G, ↑g ∈ v.place.D ∧ bar ψ g ≠ 0 := by simpa [Van] using hn
  by_cases hp' : v.place ∈ pPlaces p
  · obtain ⟨c, hc, -, hcσ, -⟩ := F.exists_cyc
    obtain ⟨C, hC⟩ := res c (hc S)
    obtain ⟨g₀, hg₀, hσ, h0⟩ := hw hp'
    obtain ⟨f, hf⟩ := exists_extra ![Ψ, C] (fun n _ => card_wild v hp' n) fun a ha => by
      have e0 := ha (toCl v.D Set.univ ⟨g₀, hg₀, g₀.2⟩)
      have e1 := ha (toCl v.D Set.univ ⟨g₁, hg₁, g₁.2⟩)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      rw [hΨ g₀ hg₀, hC g₀ hg₀, hcσ, show PadicInt.toZMod (ψ g₀) = 0 from h0, mul_zero, zero_add, mul_eq_zero, or_iff_left hσ] at e0
      rw [e0, zero_mul, add_zero, hΨ g₁ hg₁, mul_eq_zero] at e1
      replace e1 := e1.resolve_right hne
      funext i
      fin_cases i
      exacts [e1, e0]
    refine ⟨f, fun a b => ?_, fun _ => ?_⟩
    · obtain ⟨z, hz, hz'⟩ := hf ![a, 0] b
      obtain ⟨g, hg, rfl⟩ := sur z
      exact ⟨g, hg, (hΨ g hg).symm.trans (hz 0), hz'⟩
    · obtain ⟨z, hz, hz'⟩ := hf ![0, 1] 0
      obtain ⟨g, hg, rfl⟩ := sur z
      refine ⟨g, hg, ?_, (hΨ g hg).symm.trans (hz 0), hz'⟩
      rw [← hcσ, show c g = 1 from (hC g hg).symm.trans (hz 1), map_one]
      exact one_ne_zero
  · obtain ⟨f, hf⟩ := exists_extra ![Ψ] (fun n _ => card_deep v (hv.resolve_left hp') n) fun a ha => by
      have e1 := ha (toCl v.D Set.univ ⟨g₁, hg₁, g₁.2⟩)
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at e1
      rw [hΨ g₁ hg₁, mul_eq_zero] at e1
      replace e1 := e1.resolve_right hne
      funext i
      fin_cases i
      exact e1
    refine ⟨f, fun a b => ?_, fun h => absurd h hp'⟩
    obtain ⟨z, hz, hz'⟩ := hf ![a] b
    obtain ⟨g, hg, rfl⟩ := sur z
    exact ⟨g, hg, (hΨ g hg).symm.trans (hz 0), hz'⟩

end ArtinAllFieldsProofs.TowerMarkedPrimes
