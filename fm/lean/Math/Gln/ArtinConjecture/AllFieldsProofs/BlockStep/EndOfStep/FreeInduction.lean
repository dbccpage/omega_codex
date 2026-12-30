import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiscComplexOpenFace.EndsSplit3X
open CategoryTheory Limits ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing

section Ring
variable {p : ℕ} {R : Type} [CommRing R]

theorem st_pow (h : IsSt p R) : ∃ e : ℕ, ∀ x : R, x ∈ @maximalIdeal R _ h.isLocal → (1 + x) ^ p ^ e = 1 := by
  letI := h.isLocal
  haveI := h.artinian
  have hp : (p : R) ∈ maximalIdeal R := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 h.nil.not_isUnit)
  obtain ⟨t, ht⟩ : IsNilpotent (maximalIdeal R) := by
    have := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at this
  have key : ∀ (j : ℕ) (z : R), z ∈ maximalIdeal R ^ (j + 1) → (1 + z) ^ p - 1 ∈ maximalIdeal R ^ (j + 2) := by
    intro j z hz
    have hzm : z ∈ maximalIdeal R := Ideal.pow_le_self (Nat.succ_ne_zero j) hz
    have e : (1 + z) ^ p - 1 = (∑ i ∈ Finset.range p, (1 + z) ^ i) * z := by
      have := geom_sum_mul (1 + z) p
      rw [add_sub_cancel_left] at this
      exact this.symm
    have hs : (∑ i ∈ Finset.range p, (1 + z) ^ i) ∈ maximalIdeal R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h0 : Ideal.Quotient.mk (maximalIdeal R) z = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hzm
      have hp0 : Ideal.Quotient.mk (maximalIdeal R) (p : R) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hp
      simp only [map_sum, map_pow, map_add, map_one, h0, add_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      simpa using hp0
    rw [e, pow_succ' (maximalIdeal R) (j + 1)]
    exact Ideal.mul_mem_mul hs hz
  have step : ∀ j : ℕ, ∀ x ∈ maximalIdeal R, (1 + x) ^ p ^ j - 1 ∈ maximalIdeal R ^ (j + 1) := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      have := key j _ (ih x hx)
      rwa [add_sub_cancel, ← pow_mul, ← pow_succ] at this
  refine ⟨t, fun x hx => ?_⟩
  have h0 := Ideal.pow_le_pow_right (Nat.le_succ t) (step t x hx)
  rw [ht, Ideal.zero_eq_bot, Ideal.mem_bot] at h0
  exact sub_eq_zero.1 h0

theorem st_pow_units (h : IsSt p R) : ∃ e : ℕ, ∀ u : Rˣ, ¬ IsUnit ((u : R) - 1) → u ^ p ^ e = 1 := by
  letI := h.isLocal
  obtain ⟨e, he⟩ := st_pow h
  refine ⟨e, fun u hu => Units.ext ?_⟩
  have := he ((u : R) - 1) ((mem_maximalIdeal _).2 (mem_nonunits_iff.2 hu))
  rw [add_sub_cancel] at this
  simpa using this
end Ring

section Mod
variable {N : ℕ} {K : Type} [Field K] [NumberField K] {T : Set (Pl K)}

theorem isMod_of_iso {R : Type} [CommRing R] {V V' : Rep.{0} R (GA K N)} (h : IsMod T V) (e : V ≅ V') : IsMod T V' := by
  have hi : ∀ v, e.hom.hom (e.inv.hom v) = v := fun v => by
    have := congrArg (fun f : V' ⟶ V' => f.hom v) e.inv_hom_id
    simpa using this
  have hi' : ∀ v, e.inv.hom (e.hom.hom v) = v := fun v => by
    have := congrArg (fun f : V ⟶ V => f.hom v) e.hom_inv_id
    simpa using this
  have tr : ∀ g v, V'.ρ g v = e.hom.hom (V.ρ g (e.inv.hom v)) := fun g v => by
    rw [Rep.hom_comm_apply, hi]
  refine ⟨fun v => (h.smooth (e.inv.hom v)).mono fun g hg => by rw [tr, hg, hi], ?_, fun g => LinearMap.ext fun v => by rw [tr, tr, h.at_]⟩
  haveI := h.free
  exact Module.Free.of_equiv (LinearEquiv.ofLinear e.hom.hom.toLinearMap e.inv.hom.toLinearMap (LinearMap.ext hi) (LinearMap.ext hi'))

theorem isMod_bcRep {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {V : Rep.{0} R (GA K N)} (h : IsMod T V) : IsMod T ((baseChangeRep R').obj V) := by
  haveI := h.free
  refine ⟨fun x => ?_, Module.Free.of_basis ((Module.Free.chooseBasis R V).baseChange R'), fun g => ?_⟩
  · show ∀ᶠ g in nhds 1, (LinearMap.baseChange R' (V.ρ g)) x = x
    induction x using TensorProduct.induction_on with
    | zero => exact Filter.Eventually.of_forall fun g => LinearMap.map_zero _
    | tmul a v => exact (h.smooth v).mono fun g k => by simp [k]
    | add a b ha hb => exact (ha.and hb).mono fun g k => by rw [map_add, k.1, k.2]
  · show LinearMap.baseChange R' (V.ρ (part T g)) = LinearMap.baseChange R' (V.ρ g)
    rw [h.at_]
end Mod

section Main
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [ArtinAllFields.IsCoef p W]
  {C : Ctx F W} {𝔯 : Rings p W} {𝔒 : Type} [CommRing 𝔒]

theorem chr_order {Λ : Type} [CommRing Λ] (D : Num F) {S : F.Lev} (χ : S.H →* Λˣ) (m : ℕ) {e : ℕ} (h : ∀ g, χ g ^ p ^ e = 1) :
    ∃ e' : ℕ, ∀ a, D.chr χ m a ^ p ^ e' = 1 := by
  unfold Num.chr
  split_ifs with hc
  · obtain ⟨k, hk⟩ := hc.choose_spec.order
    exact ⟨k, fun a => by simpa using DFunLike.congr_fun hk a⟩
  · exact ⟨e, fun a => h _⟩

theorem of_pow (i : StageIndex₂) (x : ClassGroupModTorsion C.S) : (𝔯.of (ClassGroupModTorsion C.S) x i) ^ p ^ (i.1 + 1) = 1 := by
  show (MonoidAlgebra.of (𝔯.R i.1) (ArtinAllFields.Pat.Qt (ClassGroupModTorsion C.S) i.1) (QuotientGroup.mk' _ x)) ^ p ^ (i.1 + 1) = 1
  rw [← map_pow, ← map_pow, show QuotientGroup.mk' _ (x ^ p ^ (i.1 + 1)) = (1 : ArtinAllFields.Pat.Qt (ClassGroupModTorsion C.S) i.1) from
    (QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.2 ⟨x, rfl⟩), map_one]

theorem datum_order (w : 𝔯.IwasawaLimitData (ClassGroupModTorsion C.S)) {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) (i : StageIndex₂) (k : Fin (n + 1)) :
    ∃ e : ℕ, ∀ g, ((w.datum y).at_ i).δ k g ^ p ^ e = 1 := by
  obtain ⟨e, he⟩ := st_pow_units (ok.ring i.1)
  have hy : ∀ k g, (y.at_ i).δ k g ^ p ^ e = 1 := fun k g => he _ ((ok.small i).δ k g)
  have hy' : ∀ k g, (Units.map (Pi.evalRingHom (fun j : StageIndex₂ => 𝔯.R j.1) i).toMonoidHom (y.δ k g)) ^ p ^ e = 1 := hy
  have key : ∀ u : (StageRingProduct 𝔯.R)ˣ, Units.map (Pi.evalRingHom (fun j : StageIndex₂ => 𝔯.Grp (ClassGroupModTorsion C.S) j.1) i).toMonoidHom (Units.map w.hom.sq.toMonoidHom u) =
      Units.map (w.hom.φ i).toRingHom.toMonoidHom (Units.map (Pi.evalRingHom (fun j : StageIndex₂ => 𝔯.R j.1) i).toMonoidHom u) := fun u => Units.ext rfl
  induction k using Fin.lastCases with
  | cast k =>
    refine ⟨e, fun g => ?_⟩
    simp only [Datum.at_, Datum.map, Rings.IwasawaLimitData.datum, Fin.snoc_castSucc, Fin.init, MonoidHom.comp_apply]
    rw [key, ← map_pow, hy', map_one]
  | last =>
    refine ⟨e + (i.1 + 1), fun g => ?_⟩
    simp only [Datum.at_, Datum.map, Rings.IwasawaLimitData.datum, Fin.snoc_last, MonoidHom.comp_apply, MonoidHom.div_apply, map_div]
    rw [key, div_pow]
    have ha : (Units.map (w.hom.φ i).toRingHom.toMonoidHom (Units.map (Pi.evalRingHom (fun j : StageIndex₂ => 𝔯.R j.1) i).toMonoidHom (y.δ (Fin.last n) g))) ^ p ^ (e + (i.1 + 1)) = 1 := by
      rw [pow_add, pow_mul, ← map_pow, hy', map_one, one_pow]
    have hb : (Units.map (Pi.evalRingHom (fun j : StageIndex₂ => 𝔯.Grp (ClassGroupModTorsion C.S) j.1) i).toMonoidHom ((𝔯.of (ClassGroupModTorsion C.S)).toHomUnits (((ClassGroupModTorsion.mk C.S).comp C.S.art).toMonoidHom g))) ^ p ^ (e + (i.1 + 1)) = 1 := by
      have h1 : (Units.map (Pi.evalRingHom (fun j : StageIndex₂ => 𝔯.Grp (ClassGroupModTorsion C.S) j.1) i).toMonoidHom ((𝔯.of (ClassGroupModTorsion C.S)).toHomUnits (((ClassGroupModTorsion.mk C.S).comp C.S.art).toMonoidHom g))) ^ p ^ (i.1 + 1) = 1 :=
        Units.ext (by simpa using of_pow i _)
      rw [pow_add, mul_comm (p ^ e), pow_mul, h1, one_pow]
    rw [ha, hb, div_one]

theorem free_test_ind (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) (i : StageIndex₂) (a : ℤ) :
    Module.Free (𝔡.w.rings.R i.1) (indSub (parRel C.D.X (C.D.lev C.S i.2) (C.D.stageCharacter₂ (𝔡.w.datum P.y) i) (up P.B)) ((𝔡.test P.π i).X a)) := by
  have lev := C.D.isLev C.S i.2
  have st : IsSt p (𝔡.w.rings.R i.1) := 𝔡.w.st i.1
  have sm : ∀ k, IsLocallyConstant (C.D.stageCharacter₂ (𝔡.w.datum P.y) i k ∘ part (C.D.lev C.S i.2)) := fun k => by
    obtain ⟨e₀, h₀⟩ := datum_order 𝔡.w P.ok i k
    obtain ⟨e, he⟩ := chr_order C.D _ i.2 h₀
    haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    exact FixedFieldPlaces.smooth_part lev.finite he
  have le : (up P.B).V ⊆ C.D.lev C.S i.2 := P.wild.trans lev.wild
  have md : IsMod (up P.B).V ((𝔡.test P.π i).X a) := by
    obtain ⟨J, J₀, hJ, -, hW⟩ := P.test.induced
    obtain ⟨V, hs, hf, -, ⟨e⟩⟩ := hW i a
    haveI := hf
    exact isMod_bcRep (isMod_of_iso (hJ.isMod hs) e.symm)
  exact (isMod_par C.D.X lev.finite st.nil sm le md).free
end Main

end ArtinAllFieldsProofs.DiscComplexOpenFace.EndsSplit3X
