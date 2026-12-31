import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FlippedFunctions
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.TrivialSequence
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsLemmas.FixedFieldMeasureExistence

open ArtinSoluble ArtinSoluble.Z Filter Topology Ultra
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)}

theorem fieldSeq {M : OpenSubgroup GQ} (e : ∀ g, toAbsoluteGalois p g ∈ M ↔ g ∈ K) :
    IsFieldSeq K.toSubgroup fun _ => M.toSubgroup :=
  fun s => (e _).symm.trans (toGQ_ofSeq_mem_iff_eventually M s)

theorem orbit_const (M : OpenSubgroup GQ) {v : ℕ → QPlace} {l : ℕ} (h : ∀ᶠ m in NatHyperfilter, (v m).char = l) :
    ∃ u, ∀ᶠ m in NatHyperfilter, ∃ g ∈ M, g • u = v m := by
  obtain ⟨m₀, h₀⟩ := h.exists
  have : Finite (GQ ⧸ M.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ M.isOpen
  have hq : ∀ᶠ m in NatHyperfilter, ∃ q : GQ ⧸ M.toSubgroup, ∃ g ∈ M, g • (q.out⁻¹ • v m₀) = v m := by
    filter_upwards [h] with m hm
    obtain ⟨s, hs⟩ := QPlace.exists_smul_eq (h₀.trans hm.symm)
    refine ⟨((s⁻¹ : GQ) : GQ ⧸ M.toSubgroup), s * Quotient.out ((s⁻¹ : GQ) : GQ ⧸ M.toSubgroup), ?_, ?_⟩
    · obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul M.toSubgroup s⁻¹
      rw [ha, mul_inv_cancel_left]; exact a.2
    · rw [smul_smul, mul_inv_cancel_right, hs]
  obtain ⟨q, hq⟩ := Ultrafilter.eventually_exists_iff.1 hq
  exact ⟨_, hq⟩

theorem setSeq {M : OpenSubgroup GQ} (e : ∀ g, toAbsoluteGalois p g ∈ M ↔ g ∈ K) (hS : IsLevel K S)
    (hf : ∀ w ∈ S, w.IsFixed) : IsSetSeq S fun _ => Place.ofQ p ⁻¹' S := by
  intro v
  have key : ∀ l, (∀ᶠ m in NatHyperfilter, (v m).char = l) →
      (Place.ofSeq p v ∈ S ↔ ∀ᶠ m in NatHyperfilter, v m ∈ Place.ofQ p ⁻¹' S) := fun l hl => by
    obtain ⟨u, hu⟩ := orbit_const M hl
    obtain ⟨g, hg⟩ := hu.choice
    have hgK : ofSeq p g ∈ K.toSubgroup := (fieldSeq e g).2 (hg.mono fun _ k => k.1)
    have ev : Place.ofSeq p v = ofSeq p g • Place.ofQ p u := by
      rw [Place.ofQ, Place.ofSeq_smul]; exact Place.ofSeq_congr (hg.mono fun _ k => k.2.symm)
    have mem : ∀ m, g m ∈ M → ofAbsGaloisRat p (g m) ∈ K.toSubgroup := fun m k => (e _).1 (by simpa using k)
    constructor
    · intro h
      have hu' : Place.ofQ p u ∈ S := by
        have := hS.stable _ (inv_mem hgK) _ h
        rwa [ev, inv_smul_smul] at this
      filter_upwards [hg] with m k
      rw [Set.mem_preimage, ← k.2, ← Place.ofAbsGaloisRat_smul_ofQ]
      exact hS.stable _ (mem m k.1) _ hu'
    · intro h
      obtain ⟨m, hm, k⟩ := (h.and hg).exists
      rw [ev]
      refine hS.stable _ hgK _ ?_
      rw [Set.mem_preimage, ← k.2, ← Place.ofAbsGaloisRat_smul_ofQ] at hm
      have := hS.stable _ (inv_mem (mem m k.1)) _ hm
      rwa [inv_smul_smul] at this
  constructor
  · intro h
    obtain ⟨l, hl⟩ := hf _ h
    exact (key l (Cheb.char_eq_const.1 hl)).1 h
  · intro h
    have fin : {l : ℕ | Germ.const l ∈ Place.char '' S}.Finite :=
      hS.finite.preimage fun _ _ _ _ k => Germ.const_inj.1 k
    have : ∀ᶠ m in NatHyperfilter, ∃ l ∈ {l : ℕ | Germ.const l ∈ Place.char '' S}, (v m).char = l :=
      h.mono fun m hm => ⟨_, ⟨_, hm, Place.char_ofSeq _⟩, rfl⟩
    obtain ⟨l, -, hl⟩ := (Ultrafilter.eventually_exists_mem_iff fin).1 this
    exact (key l hl).2 h

theorem hom_factor {A : Type} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (hA : ∀ a : A, a ≠ 1 → ∃ V : OpenSubgroup A, a ∉ V) (hK : IsFixedField K.toSubgroup) (hS : IsLevel K S)
    (hf : ∀ w ∈ S, w.IsFixed) {φ : K.toSubgroup →ₜ* A} (hφ : UnrOut S φ) {a b : K.toSubgroup}
    (h : toAbsoluteGalois p a = toAbsoluteGalois p b) : φ a = φ b := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
  by_contra ne
  obtain ⟨V, hV⟩ := hA _ ne
  let L : LimitField p := ⟨(V.toSubgroup.comap φ.toMonoidHom).map K.toSubgroup.subtype,
    K.isOpen.isOpenMap_subtype_val _ (V.isOpen.preimage (map_continuous φ))⟩
  have un : UnramOutside K L S := fun w hw x hx =>
    ⟨⟨x, hx.2⟩, show φ ⟨x, hx.2⟩ ∈ V by rw [hφ w hw _ hx.1]; exact one_mem _, rfl⟩
  obtain ⟨y, hy, ey⟩ := Cheb.isFixedField_of_unramOutside hK hS.toIsPrimeSet hf un
    ((a⁻¹ * b : K.toSubgroup) : 𝔾 p) (by simp [h])
  exact hV (Subtype.ext ey ▸ hy)

theorem sep_units : ∀ a : ℤ_[p]ˣ, a ≠ 1 → ∃ V : OpenSubgroup ℤ_[p]ˣ, a ∉ V := fun a ha => by
  have : TotallyDisconnectedSpace ℤ_[p]ˣ := ⟨fun s _ hs =>
    Set.subsingleton_of_image Units.val_injective s
      (hs.image _ Units.continuous_val.continuousOn).subsingleton⟩
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := a)) (Ne.symm ha)
  exact ⟨V.toOpenSubgroup, fun h => hV h rfl⟩

theorem fnSeq_const {M : OpenSubgroup GQ} (e : ∀ g, toAbsoluteGalois p g ∈ M ↔ g ∈ K)
    {a : K.toSubgroup → ℤ_[p]} (hc : Continuous a) (hinv : ∀ g h : K.toSubgroup, toAbsoluteGalois p g = toAbsoluteGalois p h → a g = a h)
    (hab : IsAb S a) :
    ∃ f₀ : GQ → ℂ_[p], IsFnSeq (fun g => ofZp p (a g)) (fun _ => f₀) ∧
      IsFn M.toSubgroup (Place.ofQ p ⁻¹' S) f₀ ∧ ∀ g, f₀ g ∈ WittSubring p := by
  let a₀ : GQ → ℤ_[p] := fun s => if h : ofAbsGaloisRat p s ∈ K.toSubgroup then a ⟨_, h⟩ else 0
  have memK : ∀ {s}, s ∈ M → ofAbsGaloisRat p s ∈ K.toSubgroup := fun {s} h => (e _).1 (by simpa using h)
  have ha₀ : ∀ g : K.toSubgroup, a₀ (toAbsoluteGalois p g) = a g := fun g => by
    have h := memK ((e _).2 g.2)
    exact (dif_pos h).trans (hinv _ _ (by simp))
  have q : IsQuotientMap (toAbsoluteGalois p) := .of_surjective_continuous toAbsGaloisRat_surjective (toAbsoluteGalois p).continuous
  have c₀ : Continuous fun s : M.toSubgroup => a₀ s := by
    refine (q.restrictPreimage_isOpen M.isOpen).continuous_iff.2 ?_
    refine (hc.comp (continuous_subtype_val.subtype_mk (p := fun g => g ∈ K.toSubgroup) fun (g : toAbsoluteGalois p ⁻¹' (M.toSubgroup : Set GQ)) => (e g.1).1 g.2)).congr ?_
    intro g
    exact (ha₀ ⟨g.1, _⟩).symm
  have cC : Continuous fun z : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] z :=
    (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  refine ⟨fun s => algebraMap ℚ_[p] ℂ_[p] (a₀ s), fun s hs => ?_, ⟨?_, ?_, ?_⟩, fun g => algebraMap_mem_wittSubring _⟩
  · have sM : toAbsoluteGalois p (ofSeq p s) ∈ M := (e _).2 hs
    have t : Tendsto (fun m => a₀ (s m)) NatHyperfilter (𝓝 (a ⟨_, hs⟩)) := by
      rw [← ha₀ ⟨_, hs⟩]
      refine Tendsto.comp ((continuousOn_iff_continuous_restrict.2 c₀).continuousAt (M.isOpen.mem_nhds sM)) ?_
      simp only [toAbsGaloisRat_ofSeq]; exact tendsto_ultralimit s
    exact (Ultra.HasLim.const _).of_sub (tendsto_sub_nhds_zero_iff.2 ((cC.tendsto _).comp t))
  · exact cC.comp_continuousOn (continuousOn_iff_continuous_restrict.2 c₀)
  · intro g hg x hx y hy
    have k : ∀ {s} (h : s ∈ M), a₀ s = a ⟨_, memK h⟩ := fun {s} h => dif_pos (memK h)
    refine congrArg (fun z : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] z) ?_
    rw [k (mul_mem hg (mul_mem hx hy)), k (mul_mem hg (mul_mem hy hx))]
    have := hab.comm ⟨_, memK hg⟩ ⟨_, memK hx⟩ ⟨_, memK hy⟩
    exact (congrArg a (Subtype.ext (by simp))).trans (this.trans (congrArg a (Subtype.ext (by simp))))
  · intro v hv g hg i hi hI
    have k : ∀ {s} (h : s ∈ M), a₀ s = a ⟨_, memK h⟩ := fun {s} h => dif_pos (memK h)
    refine congrArg (fun z : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] z) ?_
    rw [k (mul_mem hg hi), k hg]
    exact (congrArg a (Subtype.ext (by simp))).trans
      (hab.unr _ hv ⟨_, memK hg⟩ ⟨_, memK hi⟩ (Place.ofAbsGaloisRat_mem_I_ofQ.2 hI))

end ArtinAllFieldsLemmas.FixedFieldMeasureExistence
