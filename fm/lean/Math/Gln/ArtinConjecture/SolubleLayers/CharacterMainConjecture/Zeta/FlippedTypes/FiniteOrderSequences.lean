import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.DualExponentialContinuity
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HodgeTateWeights
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.FiniteOrderArtin
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Points
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures
noncomputable section
namespace ArtinSoluble.C.Mix.AtZero
open Filter Topology Lines
open PadicHodge (Qp Γ σC)
open P (toPadicComplex₂)
open scoped Nat
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {T : Set (Place p)} (fixed : IsFixedField K.toSubgroup)
  (fr : Frame t K) (i : Fin fr.n) (z : P.Roots p) {χ η : Z.Twist K}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [Coef p W] [CA.IsCNL W] [PComplete p W]

theorem iso : Isometry (toPadicComplex₂ : Qp p → ℂ_[p]) := AddMonoidHomClass.isometry_of_norm _ P.AtZero.nC
def dc : Γ p →* 𝔾 p := .mk' (decAt B (fr.base i)) fun _ _ => by simp [decAt, mul_assoc]
theorem continuous_dc : Continuous (dc fr i) := (continuous_const.mul (B.dec 1).continuous).mul continuous_const
def back : 𝔾 p → Γ p := Function.invFun (dc fr i)
theorem leftInverse_back (s) : back fr i (dc fr i s) = s :=
  Function.leftInverse_invFun (f := dc fr i) (fun _ _ e => B.dec_injective 1 (by simpa [dc, decAt] using e)) s
theorem mem_D {g} : g ∈ (fr.place i).D ↔ ∃ s, dc fr i s = g := by
  rw [Frame.place, Place.mem_D_smul]
  exact ⟨fun h => (B.exists_dec 1 h).imp fun s e => by simp [dc, decAt, e, mul_assoc], by rintro ⟨s, rfl⟩; simpa [dc, decAt, mul_assoc] using B.dec_mem_D 1 s⟩
theorem H_eq : fr.H i = K.toSubgroup.comap (dc fr i) := (K.toSubgroup.comap (dc fr i)).closure_eq
theorem H_open : IsOpen (fr.H i : Set (Γ p)) := H_eq fr i ▸ K.isOpen.preimage (continuous_dc fr i)
theorem loc_eq (χ) (s : fr.H i) : fr.loc χ i s = χ ⟨dc fr i s, (H_eq fr i).le s.2⟩ := congrArg χ (inK_of_mem _)
theorem loc_char (χ) : P.IsChar (fr.H i) (fr.loc χ i) :=
  ⟨fun a x b y => by rw [loc_eq fr i χ ⟨_, mul_mem x y⟩, loc_eq fr i χ ⟨a, x⟩, loc_eq fr i χ ⟨b, y⟩, ← map_mul]; exact congrArg χ (Subtype.ext (map_mul _ a b)),
    continuousOn_iff_continuous_restrict.2 (Units.continuous_val.comp
      ((χ.continuous.comp (((continuous_dc fr i).comp continuous_subtype_val).subtype_mk _)).congr fun s => (loc_eq fr i χ s).symm))⟩
theorem off (ht : t.Good) (hK : t.Over K) : toAbsoluteGalois p (B.dec 1 (fr.s i) * fr.base i) ∉ t.Φ := by
  obtain ⟨e, k⟩ := fr.bij
  obtain ⟨g, o⟩ := QuotientGroup.mk_out_eq_mul K.toSubgroup (B.dec 1 (fr.s i) * fr.base i)
  have := (e i).2.1
  rwa [k, o, map_mul, ht.mul_mem _ _ (hK g g.2)] at this

def Row (χ : Z.Twist K) (c : 𝔾 p →₀ 𝕌 p) : Prop := (∀ g ∈ c.support, g ∈ (fr.place i).D ⊓ K.toSubgroup) ∧
  ∀ h : 𝔾 p → Qp p, h ∘ dc fr i ∈ P.Z1 (fr.H i) (P.ofChar (fr.loc χ i)) → Gal.val c (emb ∘ h) = algebraMap ℂ_[p] _ (expStar z (fr.loc χ i) (fr.s i) (h ∘ dc fr i))
def err (χ : Z.Twist K) (c : 𝔾 p →₀ 𝕌 p) (h : Γ p → Qp p) : 𝕌 p :=
  algebraMap ℂ_[p] _ (expStar z (fr.loc χ i) (fr.s i) h) - ∑ g ∈ c.support, c g * emb (h (back fr i g))
def ball (χ : Z.Twist K) (E : IntermediateField ℚ_[p] (Qp p)) : Set (Γ p → Qp p) :=
  {h | h ∈ P.Z1 (fr.H i) (P.ofChar (fr.loc χ i)) ∧ ∀ g ∈ fr.H i, ‖h g‖ ≤ 1 ∧ h g ∈ E}

theorem adjust {j : ℕ} (w : P.wt (fr.loc χ i) (fr.s i) = -j) (E : IntermediateField ℚ_[p] (Qp p)) (hE : ∀ g ∈ fr.H i, (fr.loc χ i g).1 ∈ E)
    (c : 𝔾 p →₀ 𝕌 p) (hc : ∀ g ∈ c.support, g ∈ (fr.place i).D ⊓ K.toSubgroup) :
    ∃ c', Row fr i z χ c' ∧ ∀ δ ≥ 0, (∀ h ∈ ball fr i χ E, ‖err fr i z χ c h‖ ≤ δ) → ∀ g, ‖c' g - c g‖ ≤ δ := by
  classical
  obtain ⟨S, b, mem, hb, sum⟩ := P.AtZero.exists_basis (H_open fr i) B.odd E (loc_char fr i χ) hE
  obtain ⟨L, Ω, -, -, lin⟩ := expStar_linear z B.odd (H_open fr i) (loc_char fr i χ) w
  refine ⟨c + ∑ a : S, .single (dc fr i a) (err fr i z χ c (b a)), ⟨?_, fun h m => ?_⟩, fun δ δ0 k g => ?_⟩
  · exact (Finsupp.supported (𝕌 p) (𝕌 p) {g | g ∈ (fr.place i).D ⊓ K.toSubgroup}).add_mem hc
      (sum_mem fun a _ => Finsupp.single_mem_supported _ _ ⟨(mem_D fr i).2 ⟨_, rfl⟩, (H_eq fr i).le (mem a a.2)⟩)
  · have : Gal.val c (emb ∘ h) = ∑ a : S, (∑ g ∈ c.support, c g * emb (b a (back fr i g))) * emb (h (dc fr i a)) := by
      simp only [Finset.sum_mul]; rw [Finset.sum_comm, Gal.val, Finsupp.linearCombination_apply]
      refine Finset.sum_congr rfl fun g hg => ?_
      obtain ⟨s, rfl⟩ := (mem_D fr i).1 (hc g hg).1
      refine (congrArg (c _ * emb ·) (sum _ m s ((H_eq fr i).ge (hc _ hg).2))).trans ?_
      simp [leftInverse_back, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    rw [expStar_congr z .rfl (mem_of_superset ((H_open fr i).mem_nhds (Subgroup.one_mem _)) (sum _ m)), lin _ (sum_mem fun a _ => Submodule.smul_mem _ _ (hb a).1)]
    unfold Gal.val at this ⊢
    simp only [map_add, this, map_sum, Finsupp.linearCombination_single, smul_eq_mul, Function.comp_apply, ← Finset.sum_add_distrib, ← add_mul, err, add_sub_cancel,
      lin _ (hb _).1, PadicComplex.coe_eq, Finset.sum_div, map_smul, map_div₀, map_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_comm, mul_div_assoc]; rfl
  rw [Finsupp.add_apply, add_sub_cancel_left, Finsupp.finset_sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg δ0 fun a _ => by rw [Finsupp.single_apply]; split_ifs; exacts [k _ (hb a), by simpa]

theorem uniform (hT : IsLevel K T) (h : IsPt T η) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ j in atTop, ∀ g, ‖(η g ^ j !).1 - 1‖ < ε := by
  have := System.zpFinite hT
  obtain ⟨F, e⟩ := PointsOnArcs.descend h
  obtain ⟨U, le⟩ := IsFiniteZpModule.exists_openSubgroup ((isOpen_lt (f := fun g => ‖(F g).1 - 1‖) (g := fun _ => ε) (by fun_prop) continuous_const).mem_nhds (by simpa))
  obtain ⟨n, m⟩ := IsFiniteZpModule.exists_pow_mem U
  refine (eventually_ge_atTop (p ^ n)).mono fun j l g => ?_
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (pow_pos (Fact.out : p.Prime).pos n) l
  rw [← e, ← map_pow, hk, pow_mul']; exact le (m _)
theorem isPt_mul (h : IsPt T χ) (k : IsPt T η) (n : ℕ) : IsPt T (χ * η ^ n) := by
  induction n with
  | zero => rwa [pow_zero, mul_one]
  | succ n h => rw [pow_succ, ← mul_assoc]; exact ⟨fun w n g m => (congrArg₂ (· * ·) (h.1 w n g m) (k.1 w n g m)).trans (one_mul 1), fun g => PointsOnArcs.near_mul le_rfl (h.2 g) (k.2 g)⟩

theorem unit_period {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) {μ s} (h : P.IsChar H μ) (w : P.wt μ s = 0) :
    ∃ x, ‖x‖ = 1 ∧ ∀ᶠ g in 𝓝 1, σC g x = toPadicComplex₂ (s⁻¹ (μ g).1) * x := by
  obtain ⟨x, x0, k⟩ := (P.DeRhamPeriods₂.per_iff o ((P.DeRhamPeriods₂.ch_of_isChar h).gal s⁻¹)).2 ((P.PadicPeriodWeights.hasWt_iff.1 (h.hasWt o s)).congr
    ((ClassFieldsTheory.LA.ev_open o).mono fun g m => by simp [w, P.padicLogarithm_galois (P.PadicPeriodWeights.norm_eq h o m)]))
  obtain ⟨a, l : ‖x - toPadicComplex₂ a‖ < _⟩ := ClassFieldsTheory.LA.approx x (norm_pos_iff.2 x0)
  rw [sub_eq_add_neg] at l
  have e := (IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_left l)).trans (norm_neg _)
  exact ⟨x / toPadicComplex₂ a, by rw [norm_div, ← e]; simp [x0], (k.and (ClassFieldsTheory.LA.ev_fix a)).mono fun g k => by rw [map_div₀, P.galois_toCp_comm, k.1, k.2, mul_div_assoc]⟩

theorem near_row (hT : IsLevel K T) (ch : IsCh T (up χ)) (hη : IsPt T η) (w : P.wt (fr.loc η i) (fr.s i) = 0) {c} (hc : fr.IsSen (up χ) c)
    {δ : ℝ} (δ0 : 0 < δ) : ∀ᶠ j in atTop, ∃ c', Row fr i z (χ * η ^ j !) c' ∧ ∀ g, ‖c' g - c i g‖ ≤ δ := by
  have o := H_open fr i
  have lc := loc_char fr i
  have mul : ∀ (n : ℕ) g, fr.loc (χ * η ^ n) i g = fr.loc χ i g * fr.loc η i g ^ n := by simp [Frame.loc]
  obtain ⟨E, _, k⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qp p) _).1 ((P.DeRhamPeriods₂.continuousOnInFiniteExtension_char o (lc χ)).fix.and (P.DeRhamPeriods₂.continuousOnInFiniteExtension_char o (lc η)).fix)
  let U := ((up χ).ker.map K.toSubgroup.subtype).comap (dc fr i)
  have oU : IsOpen (U : Set (Γ p)) := (K.isOpen.isOpenMap_subtype_val _ ch.isOpen).preimage (continuous_dc fr i)
  have le : U ≤ fr.H i := (Subgroup.comap_mono (Subgroup.map_subtype_le _)).trans (H_eq fr i).ge
  have eq : ∀ n : ℕ, Set.EqOn (fr.loc (χ * η ^ n) i) (fr.loc η i ^ (n : ℤ)) U := fun n s ⟨g, (m : up χ g = 1), (e : g.1 = decAt B _ s)⟩ => by
    rw [mul, Frame.loc, ← e, inK_coe, show χ g = 1 from Units.ext (emb.injective ((congrArg Units.val m).trans emb.map_one.symm))]; simp
  have w' : ∀ n : ℤ, P.wt (fr.loc η i ^ n) (fr.s i) = 0 := fun n => by rw [P.wt_zpow o (lc η), w, mul_zero]
  suffices ∀ᶠ j in atTop, ∀ h ∈ ball fr i (χ * η ^ j !) E, ‖err fr i z (χ * η ^ j !) (c i) h‖ ≤ δ from this.mono fun j l =>
    (adjust fr i z (χ := χ * η ^ j !) (j := 0) (by rw [P.wt_congr oU (eq _), w']; simp) E
      (fun g m => (InfiniteGalois.fixedField_fixingSubgroup E).le fun u => show u.1 _ = _ by simp [mul, (k u.2).1 g m, (k u.2).2 g m]) (c i)
      fun g m => ⟨(hc.mem i g m).1, Subgroup.map_subtype_le _ (hc.mem i g m).2⟩).imp fun _ h => ⟨h.1, h.2 δ δ0.le l⟩
  have : ∀ ψ, ∃ h ∈ ball fr i ψ E, ‖err fr i z ψ (c i) h‖ ≤ δ → ∀ h ∈ ball fr i ψ E, ‖err fr i z ψ (c i) h‖ ≤ δ := fun ψ => by
    by_contra! n
    obtain ⟨h, m, l⟩ := (n 0 ⟨zero_mem _, by simp⟩).2
    exact (n h m).1.not_gt l
  choose h hb worst using fun j => this (χ * η ^ j !)
  refine Eventually.mono (Tendsto.eventually_le_const δ0 ((tendsto_iff_ultrafilter _ _ _).2 fun 𝓕 top => tendsto_zero_iff_norm_tendsto_zero.1 ?_)) worst
  obtain ⟨x, x1, per⟩ := unit_period o (lc η) w
  obtain ⟨l, hom, lim, star⟩ := P.AtZero.exists_lim (s := fr.s i) oU B.odd E z 𝓕 (μ := fun j => fr.loc η i ^ (j ! : ℤ)) (h := h)
    (fun _ => P.DeRhamPeriods₂.char_mono (P.DeRhamPeriods₂.char_zpow (lc η) _) le) (fun _ => w' _)
    (fun ε ε0 => ((uniform hT hη ε0).filter_mono top).mono fun j k g _ => by rw [zpow_natCast]; exact k _) ((Rec.tendsto_pow_factorial x1).mono_left top)
    (per.mono fun g e j => by simp [e, mul_pow]) (fun j => have k := P.DeRhamPeriods₂.mem_cocycles_ofChar_iff.1 (hb j).1
      P.DeRhamPeriods₂.mem_cocycles_ofChar_iff.2 ⟨fun a x b y => by rw [k.1 a (le x) b (le y), eq _ x], k.2.mono le⟩) fun j g m => (hb j).2 g (le m)
  have e := hc.wt i (l ∘ back fr i)
  rw [show (l ∘ back fr i) ∘ decAt B (fr.base i) = l from funext fun s => congrArg l (leftInverse_back fr i s)] at e
  rw [← U.closure_eq] at hom
  rw [← sub_eq_zero.2 (e hom).symm, Gal.val, Finsupp.linearCombination_apply]
  refine Tendsto.sub (((continuous_algebraMap ℂ_[p] (𝕌 p)).tendsto _).comp (star.congr fun j =>
    (expStar_congr z ((eq _).eventuallyEq_of_mem (oU.mem_nhds U.one_mem)) .rfl).symm)) (tendsto_finset_sum _ fun g m => ?_)
  obtain ⟨s, rfl⟩ := (mem_D fr i).1 (hc.mem i g m).1
  simp only [Function.comp_apply, leftInverse_back]
  exact (((AddMonoidHomClass.isometry_of_norm _ PointsOnArcs.norm_emb).continuous.tendsto _).comp (lim s (hc.mem i _ m).2)).const_mul _

theorem app_near (c : fr.Vec (𝕌 p)) {ε : ℝ} (ε0 : 0 < ε) : ∃ δ > 0, ∀ c' : fr.Vec (𝕌 p), (∀ i g, ‖c' i g - c i g‖ ≤ δ) →
    ∀ Δ, (∀ g, ‖Δ g‖ ≤ 1) → ‖Gal.app Δ c' - Gal.app Δ c‖ ≤ ε := by
  classical
  obtain ⟨δ, δ0, k⟩ := Metric.uniformity_basis_dist_le.mem_iff.1 ((Set.Finite.pi fun i => (c i).finite_range).isCompact.uniformContinuousAt_of_continuousAt
    (fun x => ∏ i, x i) (fun _ _ => Continuous.continuousAt (by fun_prop)) (Metric.dist_mem_uniformity ε0))
  refine ⟨δ, δ0, fun c' l Δ b => ?_⟩
  have : ∀ (c : fr.Vec (𝕌 p)) S, (Fintype.piFinset fun i => (c i).support) ⊆ S → Gal.app Δ c = ∑ g ∈ S, (∏ i, c i (g i)) * Δ g := fun c S h =>
    Finset.sum_subset h fun g _ n => mul_eq_zero_of_left (by simpa [Finset.prod_eq_zero_iff] using n) _
  obtain ⟨S, x, y⟩ := exists_ge_ge (Fintype.piFinset fun i => (c i).support) (Fintype.piFinset fun i => (c' i).support)
  rw [this c S x, this c' S y, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ε0.le fun g _ => ?_
  rw [← sub_mul, ← mul_one ε]
  exact norm_mul_le_of_le ((dist_eq_norm' _ _).ge.trans (le_of_lt (@k (fun i => c i (g i), fun i => c' i (g i))
    ((dist_pi_le_iff δ0.le).2 fun i => (dist_eq_norm' _ _).trans_le (l i _)) fun i _ => ⟨_, rfl⟩))) (b g)

theorem exists_seq (hT : IsLevel K T) (hχ : IsPt T χ) (fin : IsOfFinOrder χ) (hη : IsPt T η) (w : ∀ i, P.wt (fr.loc η i) (fr.s i) = 0) {c}
    (hc : fr.IsSen (up χ) c) (F : fr.Form T W) : ∃ (J : ℕ → ℕ) (c' : ℕ → fr.Vec (𝕌 p)), Tendsto J atTop atTop ∧ (∀ n, fr.IsStar z (χ * η ^ (J n)!) (c' n)) ∧
    Tendsto (fun n => val F (χ * η ^ (J n)!) (c' n)) atTop (𝓝 (val F χ c)) ∧ ∀ x, Tendsto (fun n => ev T W (χ * η ^ (J n)!) x) atTop (𝓝 (ev T W χ x)) := by
  have := System.zpFinite hT
  have pt := isPt_mul hχ hη
  have l0 : ∀ g, Tendsto (fun j => ev T W (χ * η ^ j !) (Iwasawa.of W g)) atTop (𝓝 (ev T W χ (Iwasawa.of W g))) := (toCl_surjective _ _).forall.2 fun g => by
    have : Tendsto (fun j => emb (η g ^ j !).1) atTop (𝓝 1) := Metric.tendsto_nhds.2 fun ε ε0 => (uniform hT hη ε0).mono fun j k => by
      rw [dist_eq_norm, PointsOnArcs.emb_sub]; exact k g
    simpa [(pt _).ev_of hT, hχ.ev_of hT, up] using this.const_mul (emb (χ g).1)
  have lim : ∀ x, Tendsto (fun j => ev T W (χ * η ^ j !) x) atTop (𝓝 (ev T W χ x)) := by
    obtain ⟨n, pw⟩ := (hχ.isCh hT fin).pow_eq
    refine measure_induction ⟨_, IsFiniteZpModule.isOpen_range_pow _ n⟩ (fun _ _ a b => by simpa using a.add b) (fun a g => by simpa using (l0 g).const_mul _) ?_
    rintro r _ ⟨g, rfl⟩
    obtain ⟨g, rfl⟩ := toCl_surjective _ _ g
    have e : ev T W χ (Iwasawa.of W (toCl _ T g ^ p ^ n)) = 1 := by rw [map_pow, map_pow, hχ.ev_of hT]; exact congrArg Units.val (DFunLike.congr_fun pw g)
    simp only [powMonoidHom_apply, map_mul, map_sub, map_one, e, sub_self, mul_zero]
    exact isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of ⟨1, fun j => (pt _).norm_le hT r⟩) (tendsto_sub_nhds_zero_iff.2 (e ▸ l0 _))
  have : ∀ n : ℕ, ∃ j ≥ n, ∃ c', fr.IsStar z (χ * η ^ j !) c' ∧ ‖val F (χ * η ^ j !) c' - val F (χ * η ^ j !) c‖ ≤ 1 / (n + 1) := fun n => by
    obtain ⟨δ, δ0, k⟩ := app_near fr c (Nat.one_div_pos_of_nat (n := n))
    obtain ⟨j, ge, h⟩ := ((eventually_ge_atTop n).and (eventually_all.2 fun i => near_row fr i z hT (hχ.isCh hT fin) hη (w i) hc δ0)).exists
    choose c' r l using h
    exact ⟨j, ge, c', ⟨fun i => (r i).1, fun i => (r i).2⟩, k c' l _ fun _ => (pt _).norm_le hT _⟩
  choose J ge c' star l using this
  have top := tendsto_atTop_mono ge tendsto_id
  have : Tendsto (fun j => val F (χ * η ^ j !) c) atTop (𝓝 (val F χ c)) := tendsto_finset_sum _ fun g _ => (lim (F g)).const_mul _
  exact ⟨J, c', top, star, by simpa using (squeeze_zero_norm l tendsto_one_div_add_atTop_nhds_zero_nat).add (this.comp top), fun x => (lim x).comp top⟩

variable {χ₀ : GQ → ℂ_[p]} {k : GQ → ℤ}
theorem isChar {G} (a : IsAlg B G χ₀ k) : Z.IsChar G .univ χ₀ := let ⟨_, e, h, _⟩ := a; e ▸ h.char
theorem root_eq {X : Type} {l : Filter X} {f : X → ℂ_[p]} {n a} (n0 : 0 < n) (h : ∀ᶠ x in l, f x ^ n = 1) (k : Tendsto f l (𝓝 a)) : ∀ᶠ x in l, f x = a := by
  filter_upwards [h, k (((Polynomial.nthRoots n (1 : ℂ_[p])).finite_toSet.diff (t := {a})).isClosed.compl_mem_nhds (by simp))] with x h k
  simpa [n0, h] using k

include fixed
theorem mem_fixed (g : K.toSubgroup) : toAbsoluteGalois p g ∈ fixedGrp K := (FixedSeq.ofAbsGaloisRat_mem fixed).2 g.2
theorem fieldSeq : Z.IsFieldSeq K.toSubgroup fun _ => fixedGrp K := fun s =>
  (FixedSeq.ofAbsGaloisRat_mem fixed).symm.trans (Z.toGQ_ofSeq_mem_iff_eventually ⟨fixedGrp K, FixedSeq.isOpen_comap fixed⟩ s)
theorem exists_hom (h : Z.IsChar (fixedGrp K) .univ χ₀) : ∃ f : K.toSubgroup →* ℂ_[p], Continuous f ∧ ∀ g, f g = χ₀ (toAbsoluteGalois p g) :=
  ⟨⟨⟨fun g => χ₀ (toAbsoluteGalois p g), by simpa using h.one⟩, fun a b => by simpa using h.mul _ (mem_fixed fixed a) _ (mem_fixed fixed b)⟩,
    h.cont.comp_continuous ((toAbsoluteGalois p).continuous.comp continuous_subtype_val) (mem_fixed fixed), fun _ => rfl⟩
theorem lim_seq (h : Z.IsChar (fixedGrp K) .univ χ₀) {s} (m : ofSeq p s ∈ K) : Tendsto (fun m => χ₀ (s m)) NatHyperfilter (𝓝 (χ₀ (toAbsoluteGalois p (ofSeq p s)))) :=
  (h.cont.continuousAt ((FixedSeq.isOpen_comap fixed).mem_nhds (mem_fixed fixed ⟨_, m⟩))).tendsto.comp (by simpa only [toAbsGaloisRat_ofSeq] using tendsto_ultralimit s)

theorem algSeq (hT : IsLevel K T) {S} (hS : Z.IsSetSeq T S) (hχ : IsPt T χ) (a : IsAlg B (fixedGrp K) χ₀ k) {ξ : K.toSubgroup → ℂ_[p]} {ξ' : ℕ → GQ → ℂ_[p]}
    {n : ℕ} (n0 : 0 < n) (pw : ∀ g, ξ g ^ n = 1) (ch : ∀ᶠ m in NatHyperfilter, Z.IsChar (fixedGrp K) .univ (ξ' m))
    (q : ∀ s (g : K.toSubgroup), ofSeq p s = g → ∀ᶠ m in NatHyperfilter, ξ' m (s m) = ξ g) (e : ∀ g, ξ g * χ₀ (toAbsoluteGalois p g) = toPadicComplex₂ (χ g).1) :
    IsAlgSeq B T χ k S fun m => ξ' m * χ₀ := by
  have hG := fieldSeq fixed
  have op := FixedSeq.isOpen_comap fixed
  have pw' : ∀ᶠ m in NatHyperfilter, ∀ g ∈ fixedGrp K, ξ' m g ^ n = 1 := Z.los_eventually_forall fun s h => (q s ⟨_, (hG s).2 h⟩ rfl).mono fun m e => by rw [e, pw]
  have lim : ∀ s h, Tendsto (fun m => ξ' m (s m) * χ₀ (s m)) NatHyperfilter (𝓝 (toPadicComplex₂ (χ ⟨ofSeq p s, h⟩).1)) := fun s h => by
    rw [← e]; exact (tendsto_nhds_of_eventually_eq (q s _ rfl)).mul (lim_seq fixed (isChar a) h)
  have cst : ∀ᶠ m in NatHyperfilter, ∀ v, Place.ofQ p v ∈ T → v ∈ S m := by
    obtain ⟨r, v, mem, all⟩ := Zeta.Dist.exists_list op (S := {v | Place.ofQ p v ∈ T})
      ((hT.finite.preimage (f := Germ.const) fun _ _ _ _ => Germ.const_inj.1).subset (Set.image_subset_iff.2 fun v m => ⟨_, m, Place.char_ofSeq _⟩)) ⟨_, hT.2 (B.place_mem 1)⟩
    filter_upwards [hS.isFinPl hG hT.1, eventually_all.2 fun i => (hS fun _ => v i).1 (mem i)] with m f k w h
    obtain ⟨i, ⟨g, hg, rfl⟩, -⟩ := all w h
    exact f.1 g hg _ (k i)
  have unr : ∀ᶠ m in NatHyperfilter, ∀ v ∉ S m, ∀ g, g ∈ fixedGrp K ∧ g ∈ v.I → ξ' m g * χ₀ g = 1 := Z.los_eventually_forall fun v hv => Z.los_eventually_forall fun s hs => by
    have := lim s ((hG s).2 (hs.mono fun _ h => h.1))
    rw [hχ.unr _ ((hS.not_mem v).2 hv) _ (Z.ofSeq_mem_I (hs.mono fun _ h => h.2)), Units.val_one, map_one] at this
    refine root_eq n0 ?_ this
    filter_upwards [pw', cst, hv, hs] with m x y hv hs
    have := congrArg (· ^ n) (e ⟨ofAbsGaloisRat p (s m), hs.1⟩)
    rw [hχ.unr _ (mt (y _) hv) _ (Place.ofAbsGaloisRat_mem_I_ofQ.2 hs.2)] at this
    simpa [mul_pow, pw, x _ hs.1] using this
  refine ⟨hS, fun s h => (Ultra.HasLim.const _).of_sub (tendsto_sub_nhds_zero_iff.2 (lim s h)), ?_, n, n0, χ₀ ^ n, pw'.mono fun m k g h => by simp [mul_pow, k g h]⟩
  filter_upwards [ch, pw', unr] with m ch pw unr
  have b := (IsAlg.of_finite op ch n0 pw).mul a
  exact ⟨{ isChar b with unr := fun v n g x y => unr v n g ⟨x, y⟩ }, by rwa [zero_add] at b⟩

theorem exists_eta (ht : t.Good) (hK : t.Over K) (hT : IsLevel K T) :
    ∃ η, IsPt T η ∧ (∀ g, toPadicComplex₂ (η g).1 = t.eta (toAbsoluteGalois p g)) ∧ ∀ i, P.wt (fr.loc η i) (fr.s i) = 0 := by
  have le : fixedGrp K ≤ t.k := fun g m => by simpa using hK _ m
  have a := ht.isEta.alg.res le (FixedSeq.isOpen_comap fixed)
  obtain ⟨μ, e, w⟩ := a.wt
  obtain ⟨f, cf, ef⟩ := exists_hom fixed (isChar a)
  replace e : ∀ g : K.toSubgroup, toPadicComplex₂ (μ (toAbsoluteGalois p g)).1 = f g := fun g => (e _ (mem_fixed fixed g)).trans (ef g).symm
  obtain ⟨η, k⟩ : ∃ η : Z.Twist K, ∀ g, η g = μ (toAbsoluteGalois p g) :=
    let η : K.toSubgroup →* (Qp p)ˣ := .mk' (fun g => μ (toAbsoluteGalois p g)) fun x y => Units.ext (toPadicComplex₂.injective (by rw [Units.val_mul, toPadicComplex₂.map_mul, e, e, e, map_mul]))
    ⟨⟨η, Continuous.of_coeHom_comp (f := η) (iso.comp_continuous_iff.1 (cf.congr fun g => (e g).symm))⟩, fun _ => rfl⟩
  simp only [← k, ef] at e
  refine ⟨η, ⟨fun w n g m => ?_, fun g => ?_⟩, e, fun i => ?_⟩
  · obtain ⟨v, x, hx, ev⟩ := Z.exists_ofSeq_mem_prime K w
    replace n : Place.ofSeq p v ∉ T := fun h => n (by simpa [← ev] using hT.stable _ (inv_mem hx) _ h)
    by_contra ne
    refine limSub_subset (U := fun m => (v m).I) (K.isOpen.isOpenMap_subtype_val _ (isOpen_ne_fun (map_continuous η) (continuous_const (y := 1)))).isClosed_compl ?_
      (show x * g * x⁻¹ ∈ limSub p _ by rw [← Place.I_ofSeq, ← ev, Place.mem_I_smul]; simpa [mul_assoc] using m)
      ⟨(⟨x, hx⟩ * g * ⟨x, hx⟩⁻¹ : K.toSubgroup), show η _ ≠ 1 by rwa [map_mul, map_mul, map_inv, mul_inv_cancel_comm], rfl⟩
    rintro s m ⟨⟨y, hg⟩, ne, rfl : y = ofSeq p s⟩
    refine ne (Units.ext (toPadicComplex₂.injective ((e _).trans ?_)))
    rw [Units.val_one, map_one]
    refine tendsto_nhds_unique (lim_seq fixed (isChar a) hg) (tendsto_nhds_of_eventually_eq ?_)
    have : ∀ᶠ m in NatHyperfilter, (v m).char ≠ p := Ultrafilter.eventually_not.2 fun h => n (hT.2 ((Place.char_ofSeq v).trans (Germ.coe_eq.2 h)))
    filter_upwards [this, (fieldSeq fixed s).1 hg] with j x y
    exact ht.isEta.char.unr _ x _ (le y) (m j)
  · rw [← P.AtZero.nC, map_sub, map_one, e]; exact ht.isEta.pro _ (hK g g.2)
  have l := B.loc_mul_left 1 (toAbsoluteGalois p (fr.base i))
  rw [one_mul] at l
  rw [P.wt_congr (ν := μ ∘ B.loc (toAbsoluteGalois p (fr.base i))) (H_open fr i) fun s m => (loc_eq fr i η ⟨s, m⟩).trans (by simp [k, l, dc, decAt]), w,
    Set.indicator_of_notMem (by simpa [l, mul_assoc] using off fr i ht hK), Int.cast_zero]
end ArtinSoluble.C.Mix.AtZero
