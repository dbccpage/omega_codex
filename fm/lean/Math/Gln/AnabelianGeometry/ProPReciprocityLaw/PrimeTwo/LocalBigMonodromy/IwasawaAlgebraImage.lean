import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LaplaceTransform
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.RationalCohomologyFrame
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.HodgeTateEvaluation.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Filter Topology PowerSeries Laplace Descent
open scoped PowerSeries.WithPiTopology

variable {p r : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {Y : Curve p (PadicAlgCl p) P}
  {ψ θ : Character p P}

namespace Rational
open Rows (ω_mul continuous_ω character_mem)

theorem span_characters (A : Type) [CommGroup A] [Finite A] {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K]
    (j : k →+* K) : Submodule.span K (Set.range fun (θ : A →* kˣ) a => j (θ a)) = ⊤ := by
  have : NeZero (Monoid.exponent A) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have := Fintype.ofFinite A
  have := Fintype.ofFinite (A →* kˣ)
  refine ((linearIndependent_monoidHom A K).comp (fun θ : A →* kˣ => (j.toMonoidHom.comp (Units.coeHom k)).comp θ)
    fun _ _ h => MonoidHom.ext fun a => Units.ext (j.injective (DFunLike.congr_fun h a))).span_eq_top_of_card_eq_finrank ?_
  simpa using CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A k

variable (L : Leaf Y r) {ε B : ℝ} {f : L.K⟦X⟧}

theorem norm_const (c : PadicAlgCl p) : ‖L.const c‖ = ‖c‖ :=
  (norm_algebraMap' L.K (algebraMap _ ℂ_[p] c)).trans (PadicComplex.norm_extends p c)

theorem isometry_const : Isometry L.const := AddMonoidHomClass.isometry_of_norm _ (norm_const L)

theorem isClosed_rational : IsClosed (L.rational ψ : Set L.K⟦X⟧) := Subring.isClosed_topologicalClosure _

theorem rational_subset {S : Set L.K⟦X⟧} (closed : IsClosed S) (mem : ∀ y, L.character ψ y ∈ S)
    (sub : ∀ f ∈ S, ∀ g ∈ S, f - g ∈ S) : (L.rational ψ : Set L.K⟦X⟧) ⊆ S := by
  refine closure_minimal (fun f hf => ?_) closed
  refine (AddSubgroup.closure_le (.ofSub S ⟨_, mem 1⟩ (by simpa only [sub_eq_add_neg] using sub))).2 (fun g hg => ?_)
    (Subring.mem_closure_iff.1 hf)
  obtain ⟨y, rfl⟩ := (Submonoid.closure_le (S := MonoidHom.mrange (FoxCalculus₂.universalCharacterHom ψ L))).2 subset_rfl hg
  exact mem y

theorem eventually_norm_sub_le (hε : 0 < ε) (x : P) : ∀ᶠ y in 𝓝 x, ‖L.ω y - L.ω x‖ ≤ ε :=
  (tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_ω L).tendsto x)).eventually_le_const hε

theorem exists_isSmooth (hθ : L.Contains θ) : ∃ ε > 0, IsSmooth L.ω ε fun y => L.const (θ y) :=
  hθ.imp fun ε h => ⟨h.1, fun x y hxy => by
    have := h.2 (x / y) (by rwa [apply_div (ω_mul L)])
    rw [map_div, div_eq_one] at this
    simp only [this]⟩

theorem value_character (hθ : L.Contains θ) (y : P) : L.value θ (L.character ψ y) = L.const ((ψ * θ) y) := by
  obtain ⟨ε, hε, h⟩ := exists_isSmooth L hθ
  rw [Leaf.value, Leaf.character, mul_comm, (momentBound_C hε.le _).integral_expSeries_mul hε h, mul_comm]
  simp

theorem continuous_series (g : L.G) : Continuous (L.series g) :=
  continuous_iff_continuousAt.2 fun f => (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).2 fun n => by
    simp only [Rows.coeff_series]
    exact (((AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom _ L.K g) (L.norm_smul g)).continuous.comp
      (WithPiTopology.continuous_coeff _ n)).tendsto f).const_smul _

variable [CompactSpace P]

theorem mem_span {φ : P → L.K} (hε : 0 < ε) (hφ : IsSmooth L.ω ε φ) :
    φ ∈ Submodule.span L.K ((fun θ y => L.const (θ y).val) '' {θ | L.Contains θ}) := by
  let π : P →* Multiplicative (L.K ⧸ (IsUltrametricDist.closedBall_openAddSubgroup L.K hε).toAddSubgroup) :=
    .mk' (fun y => .ofAdd (QuotientAddGroup.mk (L.ω y))) fun x y => by rw [ω_mul]; rfl
  have eq (x y : P) : π x = π y ↔ ‖L.ω x - L.ω y‖ ≤ ε :=
    QuotientAddGroup.eq_iff_sub_mem.trans mem_closedBall_zero_iff
  have : Finite π.range := ((IsLocallyConstant.iff_eventually_eq π).2 fun x =>
    (eventually_norm_sub_le L hε x).mono fun y => (eq y x).2).range_finite.to_subtype
  obtain ⟨φ, rfl⟩ : ∃ φ' : π.range → L.K, φ = φ' ∘ π.rangeRestrict :=
    (Function.factorsThrough_iff φ).1 fun x y h => hφ x y ((eq x y).1 (congrArg Subtype.val h))
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft L.K L.K π.rangeRestrict)
    (Submodule.eq_top_iff'.1 (span_characters π.range L.const) φ))
  rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩
  refine ⟨θ.comp π.rangeRestrict, ⟨ε, hε, fun y hy => ?_⟩, rfl⟩
  have h : π.rangeRestrict y = π.rangeRestrict 1 :=
    Subtype.ext ((eq y 1).2 (by rwa [apply_one_eq_zero (ω_mul L), sub_zero]))
  rw [MonoidHom.comp_apply, h, map_one, map_one]

theorem eq_zero (hf : ∀ ε > 0, HasBound L.ω ε B f) (h : ∀ θ, L.Contains θ → L.value θ f = 0) : f = 0 := by
  refine eq_zero_of_integral_indicator (continuous_ω L) hf fun ε hε t => ?_
  obtain ⟨n, c, φ, sum⟩ := Submodule.mem_span_set'.1 (mem_span L hε (isSmooth_indicator L.ω ε (L.ω t)))
  choose θ hθ eq using fun i => (φ i).2
  have smooth (i) : ∀ᶠ δ in 𝓝[>] 0, IsSmooth L.ω δ fun y => L.const (θ i y) := by
    obtain ⟨η, hη, h⟩ := exists_isSmooth L (hθ i)
    exact eventually_of_mem (Ioc_mem_nhdsGT hη) fun δ hδ => h.mono hδ.2
  obtain ⟨δ, smooth, hδ⟩ := ((eventually_all.2 smooth).and self_mem_nhdsWithin).exists
  rw [← sum, Finset.sum_fn]
  simp only [← eq, Pi.smul_apply, smul_eq_mul]
  rw [(hf δ hδ).integral_sum_left hδ _ c fun i _ => smooth i]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (h _ (hθ i))

def bounded (hε : 0 < ε) (hB : 0 < B) : AddSubgroup L.K⟦X⟧ where
  carrier := {f | HasBound L.ω ε B f}
  zero_mem' := hasBound_zero hε.le hB.le
  add_mem' := HasBound.add
  neg_mem' := HasBound.neg

local instance instIsClosedPowerSeriesKCoeAddSubgroupBounded (hε : 0 < ε) (hB : 0 < B) : IsClosed (bounded L hε hB : Set L.K⟦X⟧) :=
  isClosed_hasBound (continuous_ω L) hε B

variable [IsTopologicalGroup P] (hψ : IsOpen (ψ.ker : Set P))
include hψ

theorem hasBound_character (hε : 0 < ε) (y : P) : HasBound L.ω ε 1 (L.character ψ y) := by
  have : Finite ψ.range := (Character.isLocallyConstant hψ).range_finite.to_subtype
  have h : ‖(ψ y).val‖ = 1 :=
    (((Units.coeHom _).comp ψ.range.subtype).isOfFinOrder (isOfFinOrder_of_finite (ψ.rangeRestrict y))).norm_eq_one
  exact ((hasBound_expSeries hε.le y).C_mul _).mono hε.le le_rfl (by rw [norm_const, h, mul_one])

theorem hasBound (hf : f ∈ L.rational ψ) (hε : 0 < ε) : HasBound L.ω ε 1 f :=
  rational_subset L (isClosed_hasBound (continuous_ω L) hε 1) (hasBound_character L hψ hε)
    (fun _ hf _ hg => HasBound.sub hf hg) hf

theorem finite_image (hε : 0 < ε) (hB : 0 < B) :
    (QuotientAddGroup.mk (s := bounded L hε hB) '' (L.rational ψ : Set L.K⟦X⟧)).Finite := by
  let χ (y : P) : L.K⟦X⟧ ⧸ bounded L hε hB := QuotientAddGroup.mk (L.character ψ y)
  have const : IsLocallyConstant χ := (IsLocallyConstant.iff_eventually_eq χ).2 fun x => by
    filter_upwards [(Character.isLocallyConstant hψ).eventually_eq x, eventually_norm_sub_le L hε x,
      eventually_norm_sub_le L (mul_pos hB hε) x] with y eq h h'
    have := ((hasBound_character L hψ hε x).mul (ω_mul L) (hasBound_expSeries_sub_one (ω_mul L) hε h)).mono (B' := B)
      hε.le le_rfl (by rwa [one_mul, div_le_iff₀ hε])
    refine QuotientAddGroup.eq_iff_sub_mem.2 (show HasBound _ _ _ _ from ?_)
    simpa only [Leaf.character, eq, mul_sub, mul_one, mul_assoc, ← expSeries_add_eq_mul, add_sub_cancel] using this
  have small : ‖(p : L.K)‖ < 1 := by
    rw [← map_natCast L.const, norm_const, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hB small
  have torsion : AddSubgroup.closure (Set.range χ) ≤ AddCommGroup.torsion _ :=
    (AddSubgroup.closure_le _).2 <| Set.range_subset_iff.2 fun y => isOfFinAddOrder_iff_nsmul_eq_zero.2
      ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos n, (QuotientAddGroup.eq_zero_iff (p ^ n • L.character ψ y)).2 <| by
        rw [← Nat.cast_smul_eq_nsmul L.K]
        exact ((hasBound_character L hψ hε y).smul _).mono hε.le le_rfl (by simpa using hn.le)⟩
  have := const.range_finite.to_subtype
  have : Finite (AddSubgroup.closure (Set.range χ)) := AddCommGroup.finite_of_fg_isAddTorsion _ fun x =>
    (AddSubgroup.subtype_injective _).isOfFinAddOrder_iff.1 (torsion x.2)
  have fin := Set.toFinite (AddSubgroup.closure (Set.range χ) : Set (L.K⟦X⟧ ⧸ bounded L hε hB))
  exact fin.subset (Set.image_subset_iff.2 (rational_subset L (fin.isClosed.preimage QuotientAddGroup.continuous_mk)
    (fun y => AddSubgroup.subset_closure ⟨y, rfl⟩) fun _ hf _ hg => AddSubgroup.sub_mem (.closure (Set.range χ)) hf hg))

theorem eventually_hasBound (hε : 0 < ε) (hB : 0 < B) : ∀ᶠ f in 𝓝[L.rational ψ] 0, HasBound L.ω ε B f := by
  have h := (QuotientAddGroup.continuous_mk.tendsto 0).eventually_mem
    (((finite_image L hψ hε hB).inter_of_left {0}ᶜ).isClosed.compl_mem_nhds fun h => h.2 rfl)
  exact eventually_nhdsWithin_iff.2 (h.mono fun f h hf =>
    (QuotientAddGroup.eq_zero_iff (N := bounded L hε hB) f).1 (by_contra fun ne => h ⟨⟨f, hf, rfl⟩, ne⟩))

theorem isCompact : IsCompact (L.rational ψ : Set L.K⟦X⟧) := by
  refine isCompact_iff_ultrafilter_le_nhds'.2 fun U hU => ?_
  obtain ⟨R, pos, hR⟩ := (isCompact_range (continuous_ω L)).isBounded.exists_pos_norm_le
  have lim (n : ℕ) : ∃ x, Tendsto (moment n) (U : Filter L.K⟦X⟧) (𝓝 x) := exists_tendsto_of_forall_near fun δ hδ => by
    have hB := div_pos hδ (pow_pos pos n)
    obtain ⟨_, ⟨g, -, rfl⟩, h⟩ := (U.eventually_exists_mem_iff (P := fun q f => q = QuotientAddGroup.mk f)
      (finite_image L hψ pos hB)).1 (eventually_of_mem hU fun f hf => ⟨_, ⟨f, hf, rfl⟩, rfl⟩)
    refine ⟨_, moment n g, tendsto_const_nhds, h.mono fun f h => ?_⟩
    have h : HasBound L.ω R _ (g - f) := QuotientAddGroup.eq_iff_sub_mem.1 h
    simpa [moment_sub, pos.ne'] using h.momentBound pos.le le_rfl (fun y => hR _ ⟨y, rfl⟩) n
  choose m hm using lim
  obtain ⟨f, hf⟩ := exists_moment_eq m
  have lim : Tendsto id (U : Filter L.K⟦X⟧) (𝓝 f) := tendsto_iff_moment.2 fun n => hf n ▸ hm n
  exact ⟨f, (isClosed_rational L).mem_of_tendsto lim hU, tendsto_id'.1 lim⟩

theorem exists_value (hθ : L.Contains θ) :
    ∃ v : L.rational ψ →+* PadicAlgCl p, Continuous v ∧ ∀ f, L.const (v f) = L.value θ f := by
  obtain ⟨ε, hε, smooth⟩ := exists_isSmooth L hθ
  have cont : ContinuousOn (L.value θ) (L.rational ψ) :=
    (continuousOn_integral (continuous_ω L) hε smooth 1).mono fun f hf => hasBound L hψ hf hε
  let V := Submodule.span ℚ_[p] (Set.range fun y => ((ψ * θ) y).val)
  have : FiniteDimensional ℚ_[p] V := .span_of_finite _
    (((Character.isLocallyConstant hψ).mul (Character.isLocallyConstant hθ.isOpen_ker)).comp Units.val).range_finite
  have closed := ((isComplete_image_iff (isometry_const L).isUniformInducing).2 V.complete_of_finiteDimensional).isClosed
  have sub := rational_subset (ψ := ψ) L (cont.preimage_isClosed_of_isClosed (isClosed_rational L) closed)
    (fun y => ⟨character_mem L y, _, Submodule.subset_span ⟨y, rfl⟩, (value_character L hθ y).symm⟩) (by
      rintro f ⟨hf, a, ha, ea⟩ g ⟨hg, b, hb, eb⟩
      refine ⟨sub_mem hf hg, a - b, V.sub_mem ha hb, ?_⟩
      rw [map_sub, ea, eb]
      exact ((hasBound L hψ hf hε).integral_sub (hasBound L hψ hg hε) hε smooth).symm)
  let w : L.rational ψ →+* L.K :=
    (integralHom (ω_mul L) ((L.const.toMonoidHom.comp (Units.coeHom _)).comp θ) ⟨ε, hε, smooth⟩).toRingHom.comp
      ((L.rational ψ).subtype.codRestrict (amiceRing (ω_mul L)) fun f _ hε => ⟨1, hasBound L hψ f.2 hε⟩)
  choose v hv using fun f : L.rational ψ => show ∃ a, L.const a = w f from (sub f.2).2.imp fun _ h => h.2
  refine ⟨⟨⟨⟨v, ?_⟩, fun _ _ => ?_⟩, ?_, fun _ _ => ?_⟩,
    (isometry_const L).comp_continuous_iff.1 ((cont.comp_continuous continuous_subtype_val Subtype.prop).congr
      fun f => (hv f).symm), hv⟩
  all_goals exact L.const.injective (by simp [hv])

theorem series_character : ∀ᶠ g in 𝓝 1, ∀ y, L.series g (L.character ψ y) = L.character ψ (localAut Y (L.res g) y) := by
  have res : Tendsto L.res (𝓝 1) (𝓝 1) := L.map_nhds.le
  have fixed : ∀ᶠ σ : AnabelianReciprocityLaw.DeRham.LocalGroup p in 𝓝 1, ∀ u ∈ Set.range ψ, σ u.val = u.val :=
    (Character.isLocallyConstant hψ).range_finite.eventually_all.2 fun u _ =>
      (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) u.val).mem_nhds (one_mem _)
  have small : ∀ᶠ σ in 𝓝 1, ∀ y, y⁻¹ * localAut Y σ y ∈ ψ.ker :=
    localGalois_le_globalGalois (Y.eventually_inv_mul_aut_mem ⟨ψ.ker, hψ⟩)
  filter_upwards [Rows.eventually_smul_ω L, res.eventually fixed, res.eventually small] with g hω fixed small y
  have const : g • L.const (ψ y) = L.const (ψ y) := (L.smul_algebraMap g _).trans
    (congrArg _ ((AnabelianReciprocityLaw.DeRham.act_coe _ _).trans (congrArg _ (fixed _ ⟨y, rfl⟩))))
  rw [Leaf.character, Leaf.character, map_mul, Rows.series_expSeries, hω, ψ.eq_iff.2 (small y)]
  congr 1
  ext (_ | n) <;> rw [Rows.coeff_series] <;> simp [const]

theorem conj [TotallyDisconnectedSpace P] : ∀ᶠ g in 𝓝 1, ∀ c, (L.IsCocycle ψ c → L.IsCocycle ψ (L.conj g c)) ∧
    (L.IsRationalCocycle ψ c → L.IsRationalCocycle ψ (L.conj g c)) := by
  filter_upwards [series_character L hψ] with g hg c
  have cocycle (h : L.IsCocycle ψ c) : L.IsCocycle ψ (L.conj g c) :=
    ⟨(continuous_series L g).comp (h.continuous.comp (continuousAut _ (Y.continuous_aut _)).symm.continuous),
      fun x y => by simp only [Leaf.conj, map_mul, h.map_mul, map_add, hg, MulAut.apply_inv_self]⟩
  refine ⟨cocycle, fun h => ⟨cocycle h.1, fun y => ?_⟩⟩
  exact rational_subset L (S := (L.rational ψ).comap (L.series g)) ((isClosed_rational L).preimage (continuous_series L g))
    (fun y => Subring.mem_comap.2 (hg y ▸ character_mem L _)) (fun _ hf _ hg => sub_mem hf hg) (h.mem _)

end Rational

theorem Leaf.iwasawaImageIsCompactMeasureRing [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (L : Leaf Y r)
    (hψ : IsOpen (ψ.ker : Set P)) : L.IwasawaImageIsCompactMeasureRing₂ ψ where
  isCompact := Rational.isCompact L hψ
  hasBound := Rational.hasBound L hψ
  eventually_hasBound := Rational.eventually_hasBound L hψ
  exists_value := Rational.exists_value L hψ
  value_character y hθ := Rational.value_character L hθ y
  mem_span := Rational.mem_span L
  eq_zero hf := Rational.eq_zero L fun _ => Rational.hasBound L hψ hf
  series_character := Rational.series_character L hψ
  conj := Rational.conj L hψ

end MainClauses.AnabelianReciprocity.ProP.Two
