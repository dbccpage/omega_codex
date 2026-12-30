import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.DeformationProblems
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LocalAbelianLifts
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DecompositionCharFormalGroup
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime}

theorem exists_unram (v : F.Prime) : ∃ ν : Dec v →ₜ* Multiplicative ℤ_[p],
    (∀ g : Dec v, g.1.1 ∈ v.place.I → ν g = 1) ∧ ν ⟨frob v, frob_mem v⟩ = .ofAdd 1 := by
  obtain ⟨f, h1, h2⟩ := v.place.exists_unramChar F.K
  let i : Dec v →ₜ* ↥(v.place.D ⊓ F.K.toSubgroup) :=
    ⟨⟨⟨fun g => ⟨g.1.1, g.2, g.1.2⟩, rfl⟩, fun _ _ => rfl⟩, by dsimp; fun_prop⟩
  exact ⟨f.comp i, fun g hg => h1 (i g) hg, h2 (i ⟨frob v, frob_mem v⟩) (isFrob_frob v)⟩

theorem gens_frob (v : F.Prime) :
    Rep.Gens p ({⟨frob v, frob_mem v⟩} ∪ {g : Dec v | g.1.1 ∈ v.place.I}) := by
  intro u mul cont z g
  have cl : IsOpen {x : Dec v | u x = 0} := (isOpen_discrete {(0 : ZMod p)}).preimage cont
  have h1 : u 1 = 0 := by have := mul 1 1; simpa using this
  obtain ⟨U, hU⟩ : ∃ U : OpenNormalSubgroup (𝔾 p), ∀ x : Dec v, x.1.1 ∈ U → u x = 0 := by
    obtain ⟨V, hV, hV'⟩ := isOpen_induced_iff.1 cl
    obtain ⟨W, hW, hW'⟩ := isOpen_induced_iff.1 hV
    have m : (1 : 𝔾 p) ∈ W := by
      have : (1 : Dec v) ∈ {x : Dec v | u x = 0} := h1
      rw [← hV', Set.mem_preimage, ← hW', Set.mem_preimage] at this
      simpa using this
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW m
    refine ⟨U, fun x hx => ?_⟩
    have : x ∈ Subtype.val ⁻¹' V := by rw [← hW']; exact hU hx
    rwa [hV'] at this
  obtain ⟨n, ν, w, hν, hw, hwU, e⟩ :=
    DiscreteCohomology.frob_decomp (K := F.G) (H := v.place.D) (L := F.K) (w := v.place) (φ := frob v) (inf_comm _ _) (isFrob_frob v) U g.1 g.2
  have e' : g = ⟨frob v, frob_mem v⟩ ^ n * ⟨ν, hν.1⟩ * ⟨w, hw⟩ := Subtype.ext (by simpa using e)
  let H : Subgroup (Dec v) := (AddSubgroup.toSubgroup'
    { carrier := {x : Additive (Dec v) | u x.toMul = 0}
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq, toMul_add, mul] at *; simp [ha, hb]
      zero_mem' := h1
      neg_mem' := fun {a} ha => by
        have := mul a.toMul⁻¹ a.toMul
        simp only [Set.mem_setOf_eq, inv_mul_cancel, h1, toMul_neg] at *
        simpa [ha] using this.symm })
  show g ∈ H
  rw [e']
  exact H.mul_mem (H.mul_mem (H.zpow_mem (z _ (.inl rfl)) _) (z _ (.inr hν.2))) (hU _ hwU)

theorem gens_basis (B : LocBasis v) : Rep.Gens p (insert B.s (Set.range B.g)) := by
  intro u mul cont z g
  let f : Dec v →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (u g)) mul
  have lc : IsLocallyConstant f := (IsLocallyConstant.iff_continuous _).2 cont
  have pg : IsPGroup p f.range := (IsPGroup.of_card (n := 1) (by simp)).to_subgroup _
  have le : f.range ≤ ⊥ := by
    rw [B.gen _ f lc pg, Subgroup.closure_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact congrArg Multiplicative.ofAdd (z _ (.inl rfl))
    · exact congrArg Multiplicative.ofAdd (z _ (.inr ⟨i, rfl⟩))
  exact congrArg Multiplicative.toAdd (Subgroup.mem_bot.1 (le ⟨g, rfl⟩))

theorem eps_tors {g : Dec v} (h : ↑g ∈ Tors v) : F.ε g.1 = 1 := by
  obtain ⟨c, hc, -, -, zero, -⟩ := F.exists_cyc
  have := hc (wildLev F)
  have ct : Continuous c := by
    obtain ⟨_, a, _⟩ := ((wildLev F).mem_homs_iff_continuous (inferInstance) (η := c)).1 this
    exact a
  let l : Dec v →ₜ* Multiplicative ℤ_[p] :=
    ⟨.mk' (fun g => .ofAdd (c g.1)) fun a b => this.1 a.1 b.1, ct.comp continuous_subtype_val⟩
  exact (zero _).1 (congrArg Multiplicative.toAdd (Pres.hom_tors l h))

theorem eps_ne (B : LocBasis v) : F.ε (B.g 0).1 ≠ 1 := fun e => by
  refine B.witness ((F.σ_eq_zero_iff _).2 ?_)
  rw [show (eps p (B.g 0).1.1 : ℤ_[p]) = (F.ε (B.g 0).1 : ℤ_[p]) from rfl, e]
  simp

theorem padicIntHom_injective {O : Type} [CommRing O] [IsScal p O] : Function.Injective (padicIntHom p O) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra ne
  have u := PadicInt.unitCoeff_spec ne
  rw [u, map_mul, map_pow, map_natCast] at hx
  rw [((PadicInt.unitCoeff ne).isUnit.map (padicIntHom p O)).mul_right_eq_zero] at hx
  exact (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.1 (eq_zero_of_pow_eq_zero hx))

section
variable {B : Type} [CommRing B]

theorem isCont_of_lc {T : Type} [TopologicalSpace T] {u : T → B} (h : IsLocallyConstant u) : IsCont B u :=
  ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun n t => (h.eventually_eq t).mono fun s e => by simp [e]⟩

@[ext] structure MultiplicativeTypeFormalGroup (t : B) : Type where
  val : B

variable {t : B}
instance : CommMonoid (MultiplicativeTypeFormalGroup t) where
  mul a b := ⟨a.val + b.val - t * a.val * b.val⟩
  one := ⟨0⟩
  mul_assoc a b c := MultiplicativeTypeFormalGroup.ext (by show (a.val + b.val - t * a.val * b.val) + c.val - t * (a.val + b.val - t * a.val * b.val) * c.val = a.val + (b.val + c.val - t * b.val * c.val) - t * a.val * (b.val + c.val - t * b.val * c.val); ring)
  one_mul a := MultiplicativeTypeFormalGroup.ext (by show (0 : B) + a.val - t * 0 * a.val = a.val; ring)
  mul_one a := MultiplicativeTypeFormalGroup.ext (by show a.val + (0 : B) - t * a.val * 0 = a.val; ring)
  mul_comm a b := MultiplicativeTypeFormalGroup.ext (by show a.val + b.val - _ = b.val + a.val - _; ring)

theorem MultiplicativeTypeFormalGroup.val_mul (a b : MultiplicativeTypeFormalGroup t) : (a * b).val = a.val + b.val - t * a.val * b.val := rfl
theorem MultiplicativeTypeFormalGroup.val_one : (1 : MultiplicativeTypeFormalGroup t).val = 0 := rfl

def MultiplicativeTypeFormalGroup.sub (t : B) (I : Ideal B) : Submonoid (MultiplicativeTypeFormalGroup t) where
  carrier := {a | a.val ∈ I}
  mul_mem' {a b} ha hb := by
    show (a * b).val ∈ I
    rw [MultiplicativeTypeFormalGroup.val_mul]; exact sub_mem (add_mem ha hb) (Ideal.mul_mem_left _ _ hb)
  one_mem' := I.zero_mem

theorem MultiplicativeTypeFormalGroup.pow_congr (a : MultiplicativeTypeFormalGroup t) {I J : Ideal B} (ha : a.val ∈ I) (hI : I * I ≤ J) (m : ℕ) : (a ^ m).val - m * a.val ∈ J := by
  induction m with
  | zero => simp [MultiplicativeTypeFormalGroup.val_one]
  | succ m ih =>
    have : t * (a ^ m).val * a.val ∈ J := by
      rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (hI (Ideal.mul_mem_mul ((MultiplicativeTypeFormalGroup.sub t I).pow_mem ha m) ha))
    rw [pow_succ, MultiplicativeTypeFormalGroup.val_mul]
    convert sub_mem ih this using 1
    push_cast; ring

theorem MultiplicativeTypeFormalGroup.pow_p_pow (a : MultiplicativeTypeFormalGroup t) {𝔪 : Ideal B} (hp : (p : B) ∈ 𝔪) (ha : a.val ∈ 𝔪) (j : ℕ) : (a ^ p ^ j).val ∈ 𝔪 ^ (j + 1) := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    rw [pow_succ p, pow_mul]
    have k := MultiplicativeTypeFormalGroup.pow_congr (a ^ p ^ j) ih (J := 𝔪 ^ (j + 1 + 1)) (by rw [← pow_add]; exact Ideal.pow_le_pow_right (by omega)) p
    refine (Submodule.sub_mem_iff_left _ ?_).1 k
    rw [pow_succ' 𝔪 (j + 1)]
    exact Ideal.mul_mem_mul hp ih

theorem toZModPow_lc (m : ℕ) : IsLocallyConstant fun z : ℤ_[p] => (PadicInt.toZModPow m z) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
  have := Metric.ball_mem_nhds z (zpow_pos (a := (p : ℝ)) (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-(m : ℤ)))
  filter_upwards [this] with w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact hw.le

theorem exists_fun {D : Type} [Monoid D] [TopologicalSpace D] {ι : Type} [Fintype ι] [DecidableEq ι] (t : B) {𝔪 : Ideal B} {k : ℕ}
    (nil : 𝔪 ^ k = ⊥) (hp : (p : B) ∈ 𝔪) (l : ι → D →ₜ* Multiplicative ℤ_[p]) (a : ι → B) (ha : ∀ i, a i ∈ 𝔪) :
    ∃ u : D → B, IsLocallyConstant u ∧ (∀ g h, u (g * h) = u g + u h - t * u g * u h) ∧ (∀ g, u g ∈ 𝔪) ∧
      (∀ g, (∀ i, l i g = 1) → u g = 0) ∧ ((∀ i, a i = 0) → ∀ g, u g = 0) ∧
      ∀ g j, (∀ i, l i g = .ofAdd (if i = j then 1 else 0)) → u g = a j := by
  have key : ∀ i, (⟨a i⟩ : MultiplicativeTypeFormalGroup t) ^ p ^ k = 1 := fun i => MultiplicativeTypeFormalGroup.ext (by
    have := MultiplicativeTypeFormalGroup.pow_p_pow (p := p) (⟨a i⟩ : MultiplicativeTypeFormalGroup t) hp (ha i) k
    rw [pow_succ, nil, Ideal.bot_mul, Ideal.mem_bot] at this
    rw [this, MultiplicativeTypeFormalGroup.val_one])
  let f (i : ι) (z : Multiplicative ℤ_[p]) : MultiplicativeTypeFormalGroup t := ⟨a i⟩ ^ (PadicInt.toZModPow k z.toAdd).val
  have f1 (i) : f i 1 = 1 := by simp [f]
  have fone (i) : f i (.ofAdd 1) = ⟨a i⟩ := by
    simp only [f, toAdd_ofAdd, map_one]
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ (key i), pow_one]
  have fm (i z z') : f i (z * z') = f i z * f i z' := by
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    simp only [f, toAdd_mul, map_add, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ (key i)]
  refine ⟨fun g => (∏ i, f i (l i g)).val, ?_, fun g h => ?_, fun g => ?_, fun g hg => ?_, fun z g => ?_, fun g j hg => ?_⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
    have : ∀ᶠ h in nhds g, ∀ i, f i (l i h) = f i (l i g) := eventually_all.2 fun i =>
      ((((toZModPow_lc k).comp_continuous continuous_toAdd).comp (fun z => (⟨a i⟩ : MultiplicativeTypeFormalGroup t) ^ z.val)).comp_continuous
        (l i).continuous).eventually_eq g
    exact this.mono fun h e => by simp only [e]
  · simp only [map_mul, fm, Finset.prod_mul_distrib, MultiplicativeTypeFormalGroup.val_mul]
  · exact (MultiplicativeTypeFormalGroup.sub t 𝔪).prod_mem fun i _ => (MultiplicativeTypeFormalGroup.sub t 𝔪).pow_mem (ha i) _
  · simp [hg, f1, MultiplicativeTypeFormalGroup.val_one]
  · have : ∀ i, (⟨a i⟩ : MultiplicativeTypeFormalGroup t) = 1 := fun i => MultiplicativeTypeFormalGroup.ext (z i)
    simp [f, this, MultiplicativeTypeFormalGroup.val_one]
  · show (∏ i, f i (l i g)).val = a j
    rw [Finset.prod_eq_single j (fun i _ ne => by rw [hg, if_neg ne, ofAdd_zero, f1]) (by simp), hg, if_pos rfl, fone]

end
end ArtinAllFieldsProofs.DecompositionCharFormalGroup
