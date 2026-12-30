import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.GenericComponentSpan
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.ConditionIdeals
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Descent.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockRegularity.ObstructionClass
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DecompositionCharacterLifts
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter Function ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂
open scoped Topology
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime} {A : Type} [CommRing A]

theorem isCont_of_lc {T : Type} [TopologicalSpace T] [IsNoetherianRing A] {f : T → A} (h : IsLocallyConstant f) : IsCont A f :=
  ⟨⊤, IsNoetherian.noetherian _, fun _ => trivial, fun _ t => (h.eventually_eq t).mono fun s e => by rw [e, sub_self]; exact zero_mem _⟩

theorem pow_sub_one_mem {I : Ideal A} (hp : (p : A) ∈ I) {z : A} {n : ℕ} (h : z - 1 ∈ I ^ (n + 1)) : z ^ p - 1 ∈ I ^ (n + 2) := by
  rw [← geom_sum_mul, pow_succ' I (n + 1)]
  refine Ideal.mul_mem_mul ((Ideal.Quotient.eq_zero_iff_mem).1 ?_) h
  have e : Ideal.Quotient.mk I z = 1 := by
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]; exact Ideal.pow_le_self (Nat.succ_ne_zero n) h
  simp [map_sum, e, (Ideal.Quotient.eq_zero_iff_mem).2 hp, ← map_natCast (Ideal.Quotient.mk I) p]

theorem exists_pow_eq_one [IsLocalRing A] [IsArtinianRing A] (hp : (p : A) ∈ maximalIdeal A) {z : A} (h : z - 1 ∈ maximalIdeal A) :
    ∃ k : ℕ, z ^ p ^ k = 1 := by
  obtain ⟨n, hn⟩ : IsNilpotent (maximalIdeal A) := IsLocalRing.jacobson_eq_maximalIdeal (R := A) ⊥ bot_ne_top ▸ IsArtinianRing.isNilpotent_jacobson_bot
  have : ∀ k, z ^ p ^ k - 1 ∈ maximalIdeal A ^ (k + 1) := fun k => by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [pow_succ p, pow_mul]; exact pow_sub_one_mem hp ih
  refine ⟨n, sub_eq_zero.1 ?_⟩
  have h' := Ideal.pow_le_pow_right n.le_succ (this n)
  rwa [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at h'

theorem lc_toZModPow (n : ℕ) : IsLocallyConstant (PadicInt.toZModPow (p := p) n) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.closedBall_mem_nhds x (show (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) from zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)] with y hy
  rw [Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow] at hy
  exact sub_eq_zero.1 (by rw [← map_sub]; exact hy)

theorem exists_powHom [IsLocalRing A] [IsArtinianRing A] (hp : (p : A) ∈ maximalIdeal A) {z : A} (h : z - 1 ∈ maximalIdeal A) :
    ∃ f : Multiplicative ℤ_[p] →* A, IsLocallyConstant f ∧ f (.ofAdd 1) = z := by
  obtain ⟨k, hk⟩ := exists_pow_eq_one hp h
  have e : ∀ a : ℕ, z ^ a = z ^ (a % p ^ k) := fun a => pow_eq_pow_mod a hk
  refine ⟨{ toFun := fun a => z ^ (PadicInt.toZModPow k a.toAdd).val
            map_one' := by simp
            map_mul' := fun a b => by
              rw [toAdd_mul, map_add, ZMod.val_add, ← e, pow_add] }, ?_, ?_⟩
  · refine IsLocallyConstant.comp ?_ fun a : ZMod (p ^ k) => z ^ a.val
    exact (lc_toZModPow k).comp_continuous continuous_toAdd
  · have : (PadicInt.toZModPow k (Multiplicative.ofAdd (1 : ℤ_[p])).toAdd) = ((1 : ℕ) : ZMod (p ^ k)) := by simp
    change z ^ _ = z
    rw [this, ZMod.val_natCast, ← e, pow_one]

theorem ext_of_inertia {f f' : Dec v →* A} (hf : IsLocallyConstant f) (hf' : IsLocallyConstant f')
    (hI : ∀ g : Dec v, g.1.1 ∈ v.place.I → f g = f' g) (hF : f ⟨frob v, frob_mem v⟩ = f' ⟨frob v, frob_mem v⟩) : f = f' := by
  have := compactSpace_dec v
  obtain ⟨U, -, hU'⟩ := exists_normal v ((eventually_invariant hf).and (eventually_invariant hf'))
  obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset (U.isOpen'.mem_nhds U.one_mem)
  refine MonoidHom.ext fun g => ?_
  obtain ⟨j, y, hy, hy'⟩ := Place.Aux.approxK (isFrob_frob v) (x := g.1.1) ⟨g.2, g.1.2⟩ M.field
  obtain ⟨hy1, hy2⟩ := hy
  let i : Dec v := ⟨⟨_, hy2⟩, Place.I_le_D _ hy1⟩
  let φ : Dec v := ⟨frob v, frob_mem v⟩
  have hu : (g⁻¹ * (φ ^ j * i)).1.1 ∈ U := hM (by simpa [φ, i] using hy')
  obtain ⟨a, a'⟩ := hU' _ hu
  have a := a g
  have a' := a' g
  rw [mul_inv_cancel_left] at a a'
  rw [← a, ← a']
  simp only [map_mul, map_pow, hI i hy1, φ, hF]

theorem eps_eq_one_of_tors (g : Dec v) (h : ↑g ∈ Tors v) : F.ε g.1 = 1 :=
  EF.EveryFieldAutomorphy.FixedFieldDescent.eps_tors F.odd (H := v.D) (fun x => F.mu _ x.2.2) (g := ⟨g.1.1, g.2, g.1.2⟩) h.2

theorem hom_eq_one_of_tors (ν : Dec v →ₜ* Multiplicative ℤ_[p]) (g : Dec v) (h : ↑g ∈ Tors v) : ν g = 1 := by
  obtain ⟨e, he⟩ : ∃ e : v.D →ₜ* Dec v, ∀ x, (e x).1.1 = x.1 :=
    ⟨⟨.mk' (fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩) fun _ _ => rfl, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩, fun _ => rfl⟩
  have := EF.EveryFieldAutomorphy.FixedFieldDescent.hom_tors (H := v.D) (ν.comp e) (g := ⟨g.1.1, g.2, g.1.2⟩) h.2
  have e' : e ⟨g.1.1, g.2, g.1.2⟩ = g := Subtype.ext (Subtype.ext (he _))
  simpa [e'] using this

variable {O : Type} [CommRing O] [IsScal p O] [Algebra O A]

theorem epow_add (g g' : F.G) (h : ℤ) : (epow O (g * g') h : A) = epow O g h * epow O g' h := by
  simp [epow, mul_zpow]

theorem epow_one (h : ℤ) : (epow O (1 : F.G) h : A) = 1 := by simp [epow]

theorem p_mem [IsLocalRing A] [IsLocalHom (algebraMap O A)] : (p : A) ∈ maximalIdeal A := by
  rw [← map_natCast (algebraMap O A)]
  exact map_nonunit _ _ IsScal.p_mem

theorem lc_epow [IsLocalRing A] [IsArtinianRing A] [IsLocalHom (algebraMap O A)] (h : ℤ) :
    IsLocallyConstant fun g : Dec v => (epow O g.1 h : A) := by
  obtain ⟨n, hn⟩ : IsNilpotent (maximalIdeal A) := IsLocalRing.jacobson_eq_maximalIdeal (R := A) ⊥ bot_ne_top ▸ IsArtinianRing.isNilpotent_jacobson_bot
  have hz : ((p ^ n : ℕ) : A) = 0 := by
    have := Ideal.pow_mem_pow (p_mem (A := A) (O := O) (p := p)) n
    rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at this
    exact_mod_cast this
  have c : Continuous fun g : Dec v => ((F.ε g.1 ^ h : ℤ_[p]ˣ) : ℤ_[p]) :=
    Units.continuous_val.comp (((eps p).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).zpow h)
  have l : IsLocallyConstant fun g : Dec v => PadicInt.toZModPow n ((F.ε g.1 ^ h : ℤ_[p]ˣ) : ℤ_[p]) :=
    (lc_toZModPow n).comp_continuous c
  suffices e : (fun g : Dec v => (epow O g.1 h : A)) = (fun a => (a.val : A)) ∘ fun g : Dec v => PadicInt.toZModPow n ((F.ε g.1 ^ h : ℤ_[p]ˣ) : ℤ_[p]) by rw [e]; exact l.comp _
  ext g
  simp only [comp_apply, epow]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n ((F.ε g.1 ^ h : ℤ_[p]ˣ) : ℤ_[p]))
  rw [sub_eq_iff_eq_add'] at hy
  conv_lhs => rw [hy]
  have : PadicInt.toZModPow n ((F.ε g.1 ^ h : ℤ_[p]ˣ) : ℤ_[p]) = ((PadicInt.appr ((F.ε g.1 ^ h : ℤ_[p]ˣ) : ℤ_[p]) n : ℕ) : ZMod (p ^ n)) := rfl
  rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (PadicInt.appr_lt _ _)]
  simp only [map_add, map_mul, map_pow, map_natCast]
  rw [show (p : A) ^ n = 0 by exact_mod_cast hz, zero_mul, add_zero]

theorem exists_char_lift [IsLocalRing A] [IsArtinianRing A] [IsLocalHom (algebraMap O A)] {B : Type} [CommRing B] [IsLocalRing B] [Algebra O B]
    (π : A →ₐ[O] B) (sπ : Surjective π) {δ : Dec v → B} (hδ : IsChar δ) (hB : ∀ g, δ g - 1 ∈ maximalIdeal B) (sδ : IsLocallyConstant δ) (h : ℤ)
    (hw : ∀ g : Dec v, g.1.1 ∈ v.place.I → δ g = epow O g.1 h) :
    ∃ δ' : Dec v → A, IsChar δ' ∧ IsLocallyConstant δ' ∧ (∀ g : Dec v, g.1.1 ∈ v.place.I → δ' g = epow O g.1 h) ∧ ∀ g, π (δ' g) = δ g := by
  have : IsLocalHom π.toRingHom := .of_surjective _ sπ
  let φ : Dec v := ⟨frob v, frob_mem v⟩
  obtain ⟨z, hz⟩ := sπ (δ φ * epow O φ.1⁻¹ h)
  have e1 (g : F.G) : (epow O g h : A) - 1 ∈ maximalIdeal A := by
    rw [epow, ← map_one (algebraMap O A), ← map_sub]; exact map_nonunit _ _ (FlaggedLoci.eps_mem g h)
  have e1' (g : F.G) : (epow O g h : B) - 1 ∈ maximalIdeal B := by
    have := map_nonunit π.toRingHom _ (e1 g)
    simpa [epow] using this
  have hz1 : z - 1 ∈ maximalIdeal A := fun u => by
    have u' : IsUnit (π (z - 1)) := u.map π
    refine (mem_maximalIdeal _).1 ?_ u'
    rw [map_sub, map_one, hz, show δ φ * (epow O φ.1⁻¹ h : B) - 1 = (δ φ - 1) * epow O φ.1⁻¹ h + (epow O φ.1⁻¹ h - 1) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hB φ)) (e1' _)
  obtain ⟨f, sf, f1⟩ := exists_powHom (p_mem (O := O)) hz1
  obtain ⟨ν, νI, νF⟩ := FlaggedLoci.exists_unram v
  let χ : Dec v →* A :=
    { toFun := fun g => epow O g.1 h * f (ν g)
      map_one' := by simp [epow_one]
      map_mul' := fun a b => by simp only [Subgroup.coe_mul, map_mul, epow_add]; ring }
  have sχ : IsLocallyConstant χ := (lc_epow h).comp₂ (sf.comp_continuous ν.continuous) (· * ·)
  refine ⟨χ, ⟨χ.map_mul, isCont_of_lc sχ, fun g hg => ?_⟩, sχ, fun g hg => ?_, fun g => ?_⟩
  · simp [χ, epow, eps_eq_one_of_tors g hg, hom_eq_one_of_tors ν g hg]
  · simp [χ, νI g hg]
  · have d1 : δ 1 = 1 := by
      have u : IsUnit (δ 1) := by
        by_contra u
        exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using Ideal.sub_mem _ ((mem_maximalIdeal _).2 u) (hB 1)))
      exact u.mul_left_cancel (by rw [← hδ.mul, mul_one, mul_one])
    have := ext_of_inertia (f := π.toRingHom.toMonoidHom.comp χ) (f' := ⟨⟨δ, d1⟩, hδ.mul⟩) (sχ.comp _) sδ
      (fun x hx => by simp [χ, νI x hx, hw x hx, epow]) (by
        change π (epow O φ.1 h * f (ν φ)) = δ φ
        rw [νF, f1, map_mul, hz, show π (epow O φ.1 h) = (epow O φ.1 h : B) from π.commutes _, mul_left_comm, ← epow_add]
        simp [epow_one])
    exact DFunLike.congr_fun this g

end ArtinAllFieldsProofs.DecompositionCharacterLifts
