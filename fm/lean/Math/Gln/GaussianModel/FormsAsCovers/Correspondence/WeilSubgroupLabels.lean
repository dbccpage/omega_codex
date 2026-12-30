import Gln.GaussianModel.FormsAsCovers.Correspondence.Defs
import Gln.GaussianModel.FormsAsCovers.Correspondence.CharacterMeans
import Gln.GaussianModel.FormsAsCovers.Correspondence.Irreducible
import Gln.GaussianModel.LanglandsGroup.Group.Chebotarev
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.InducedCharacters

noncomputable section
namespace FormsAsCovers.Close
open GaussianFoundations Filter Topology MeasureTheory LanglandsGroupTheory
open GaussianFoundations.Ideles (Place pnorm DegOne)
open Automorphic (IsChar ind)
open Maass.Legs (primesAbove mem_primesAbove_of_eq)
variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {Θ : Integers.Theta L} {Y Z : Flow} {N : Integers.Cover Θ Z} {d : ℕ} {u : ℝ → ℂ}

theorem mean_map (π : Z.Hom Y) (Fr : DegOne F → Z) (b) {ψ : Y → ℝ} (c : Continuous ψ) : mean (π ∘ Fr) b ψ = mean Fr b (ψ ∘ π) := by
  refine tsum_congr fun v => congrArg _ ?_
  rw [classMean, ← π.measurePreserving.map_eq, setIntegral_map (Y.measurable_pos measurableSet_Icc) (by fun_prop) π.measurePreserving.aemeasurable]
  simp [classMean, Set.preimage_preimage]

theorem IsChebotarev.map {Fr : DegOne F → Z} (h : IsChebotarev Fr) (π : Z.Hom Y) : IsChebotarev (π ∘ Fr) where
  pos := by simp [h.pos]
  spreads φ c k := by
    rw [← π.measurePreserving.map_eq, integral_map π.measurePreserving.aemeasurable (by fun_prop)]
    refine (h.spreads (c.comp (map_continuous π)) (.intro (π.isProperMap.isCompact_preimage k) fun _ => image_eq_zero_of_notMem_tsupport (f := φ))).congr fun x => ?_
    rw [mean_map π _ _ (by fun_prop)]
    congr 1; ext; simp [Flow.shift]

theorem Belongs.map {Fr : DegOne F → Z} (h : Belongs Θ Fr) (π : Z.Hom Y) : Belongs Θ (π ∘ Fr) :=
  ⟨by simp [h.pos], fun c => h.char (c.comp π.1.1 π.1.2)⟩

def flow (Λ : Labels N F) : Flow where
  carrier := Λ.group
  proper := .of_isClosed (Λ.group.isClosed_of_isOpen Λ.isOpen)
  left := ⟨fun c => .of_dist_eq fun a b => dist_mul_left c.1 a.1 b.1⟩
  right := ⟨fun c => .of_dist_eq fun a b => dist_mul_right a.1 b.1 c.unop.1⟩
  pos z := Z.pos z
  pos_mul _ _ := Z.pos_mul _ _
  abs_pos_sub_le _ _ := Z.abs_pos_sub_le _ _
  isCompact_ker := (Λ.group.isClosed_of_isOpen Λ.isOpen).isClosedEmbedding_subtypeVal.isCompact_preimage Z.isCompact_ker
  real t := ⟨_, RayClassTheory.real_mem Λ.isOpen t⟩
  real_add _ _ := Subtype.ext (Z.real_add _ _)
  pos_real := Z.pos_real
  real_comm _ _ := Subtype.ext (Z.real_comm _ _)
  dist_real := Z.dist_real

def flowEquiv (Λ : Labels N F) : flow Λ ≃ₜ* Λ.group := .refl _

theorem lie_flow (Λ : Labels N F) : Z.Lie → (flow Λ).Lie := fun ⟨_, n, small⟩ => show Galois.NoSmallSubgroups Λ.group from
  ⟨_, continuous_subtype_val.tendsto (1 : Λ.group) n, fun T sub => (T.map_eq_bot_iff_of_injective Λ.group.subtype_injective).1 (small _ (Set.image_subset_iff.2 sub))⟩

theorem integral_extend (Λ : Labels N F) {e : Z → ℂ} (off : ∀ z ∉ Λ.group, e z = 0) {f : flow Λ → ℂ} (on : ∀ z, e (flowEquiv Λ z) = f z)
    (i : Integrable f) (zero : ∫ z, f z = 0) : Integrable e ∧ ∫ z, e z = 0 := by
  let q : flow Λ →* Z := Λ.group.subtype
  have o : IsOpenEmbedding q := Λ.isOpen.isOpenEmbedding_subtypeVal
  have m := o.measurableEmbedding
  have := Measure.IsHaarMeasure.comap (mH := inferInstance) volume o
  have eq := (flow Λ).eq_smul_volume (volume.comap q)
  obtain rfl : (fun z => e (q z)) = f := funext on
  replace off z (n : z ∉ Set.range q) := off z fun m => n ⟨⟨z, m⟩, rfl⟩
  refine ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero (m.integrableOn_range_iff_comap.2 (eq ▸ i.smul_measure ((flow Λ).isCompact_setOf_pos_mem_Icc 0 1).measure_ne_top)) off, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off, ← m.map_comap, m.integral_map, eq, integral_smul_measure, zero, smul_zero]

structure AreFrobenius (Λ : Labels N F) (Fr : DegOne F → flow Λ) : Prop where
  pos (v) : (flow Λ).pos (Fr v) = Real.log (pnorm v.1)
  large : ∀ᶠ v : DegOne F in cofinite, Λ.IsFrob v (flowEquiv Λ (Fr v))

def below (v : DegOne F) : Nat.Primes := ⟨_, v.2⟩

variable {Λ : Labels N F} {Fr : DegOne F → flow Λ} [Integers.Large L]

variable (Λ) in
theorem exists_frobenius : ∃ Fr, AreFrobenius Λ Fr := by
  classical
  refine ⟨fun v => if h : ∃ u, Λ.IsFrob v u then (flowEquiv Λ).symm h.choose else (flow Λ).real (Real.log (pnorm v.1)), fun v => ?_,
    (Subtype.val_injective.tendsto_cofinite.eventually Λ.eventually_exists).mono fun v h => by simpa [h, -Subtype.exists] using h.choose_spec⟩
  split_ifs with h
  exacts [h.choose_spec.pos, Z.pos_real _]

variable (N) in
theorem chebotarev_char {f : Z → ℂ} (h : IsChar d f) (c : Continuous u) (k : HasCompactSupport u) :
    Tendsto (fun x => ∑' p : Nat.Primes, Real.log p / p * (u (Real.log p - x) * f (frob N p * Z.real (-x))).re) atTop (𝓝 (∫ z, (u (Z.pos z) * f z).re)) := by
  obtain ⟨ρ, cont, unit, e⟩ := h
  obtain ⟨Y, M, q, σ, lie, r, same⟩ := exists_factor N (⟨ρ.codRestrict _ unit, cont.subtype_mk _⟩ : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ) Motives.Local.noSmall_unitary
  replace same z : (σ (q z)).1.trace = f z := (congrArg (·.1.trace) (same z)).trans (e z)
  obtain ⟨θ, t⟩ : ∃ θ : ℕ → Y, ∀ p : Nat.Primes, θ p = q (frob N p) := ⟨_, Nat.Primes.coe_nat_injective.extend_apply (q <| frob N ·) 1⟩
  obtain ⟨_, euler⟩ := (eventually_euler (N := M) lie (Fr := θ) (.of_forall fun p => t p ▸ (isFrobenius_frob N p).restrict r)).exists
  have cont : Continuous fun y => (u (Y.pos y) * (σ y).1.trace).re := by have := map_continuous σ; fun_prop
  have := euler.chebotarev _ cont (((Zeros.hasCompactSupport_comp_pos (Z := Y) k).mul_right (f' := fun y => (σ y).1.trace)).comp_left (g := Complex.re) rfl)
    fun x y => by simp only [Y.pos_mul, add_comm, map_mul, Submonoid.coe_mul, Matrix.trace_mul_comm (σ x).1]
  rw [← q.measurePreserving.map_eq, integral_map q.measurePreserving.aemeasurable cont.aestronglyMeasurable] at this
  simpa only [t, ← q.map_real, ← map_mul q, same, q.pos_map, Z.pos_mul, Z.pos_real, (isFrobenius_frob N _).pos, ← sub_eq_add_neg] using this

namespace AreFrobenius
variable (h : AreFrobenius Λ Fr)
include h

theorem belongs : Belongs Θ Fr := ⟨h.pos, fun c => (exists_represents Λ c).imp fun _ => .imp_right fun e =>
  (h.large.and (Subtype.val_injective.tendsto_cofinite.eventually e)).mono fun v e => by simpa [Forms.powerSum] using! e.2 _ e.1 1⟩

theorem hasSum_ind {χ : Λ.group → ℂ} (c : IsChar d χ) :
    ∀ᶠ p in cofinite, HasSum (fun v : below (F := F) ⁻¹' {p} => χ (flowEquiv Λ (Fr v))) (ind χ (frob N p)) := by
  obtain ⟨α, -, e⟩ := exists_represents Λ c
  have : Λ.group.FiniteIndex := ⟨Λ.index ▸ Module.finrank_pos.ne'⟩
  filter_upwards [Λ.cycles, Maass.Legs.eventually_primesAbove.2 e, RayClassTheory.eventually_degOne.2 h.large] with p cycles e large
  have fr := isFrobenius_frob N p
  obtain ⟨g, bij, u⟩ := cycles _ fr
  choose u val cls using u
  have pow v : ((g v)⁻¹ * frob N p * g v) ^ primeDegree v.1 = u v := by simpa [val] using conj_pow (a := (g v)⁻¹) (b := frob N p)
  have one (v : primesAbove F p) : primeDegree v.1 = 1 ↔ pnorm v.1 = p := by rw [pnorm_eq_pow v.2, p.2.pow_eq_iff]; simp
  rw [Automorphic.Tower.Cycles.ind_eq (π := .id Z) ⟨g, fun _ => rfl, bij⟩ Function.surjective_id (fun _ => primeDegree_pos _) pow
    (by rintro w _ rfl; exact ⟨w.2, rfl⟩) c.map_conj (j := 1) (u := frob N p) (by rw [pow_one])]
  have norm (v : below (F := F) ⁻¹' {p}) : pnorm v.1.1 = p := congrArg Subtype.val v.2
  let i (v : below (F := F) ⁻¹' {p}) : primesAbove F p := ⟨_, mem_primesAbove_of_eq (norm v)⟩
  have inj : i.Injective := fun v w e => Subtype.ext (Subtype.ext congr(($e).1))
  refine ((inj.hasSum_iff fun v n => ite_eq_right fun d => n ?_).2 (hasSum_fintype _)).congr_fun fun v => ?_
  · have := (one v).1 (Nat.dvd_one.1 d)
    exact ⟨⟨⟨v, this ▸ p.2⟩, Subtype.ext this⟩, rfl⟩
  simpa [(one (i v)).2 (norm v)] using (e _ (i v).2 _ (large _ (norm v)) 1).trans
    (e _ (i v).2 _ ⟨cls (i v), p, _, (i v).2, by simpa using fr.conj (g (i v))⁻¹, (pow _).symm⟩ 1).symm

theorem tendsto_re {χ : flow Λ → ℂ} (irr : χ ∈ Zeros.Irr _) (ne : χ ≠ 1) (c : Continuous u) (k : HasCompactSupport u) :
    Tendsto (fun x => (window (χ <| Fr ·) u x).re) atTop (𝓝 0) := by
  classical
  let η (z : Λ.group) := χ ((flowEquiv Λ).symm z)
  obtain ⟨d, char⟩ : ∃ d, IsChar d η := by
    obtain ⟨σ, -, rfl⟩ := irr; exact ⟨_, Automorphic.isChar_trace σ.hom σ.continuous σ.mem_unitary⟩
  have : Λ.group.FiniteIndex := ⟨Λ.index ▸ Module.finrank_pos.ne'⟩
  have := Fintype.ofFinite (Z ⧸ Λ.group)
  let e z := if m : z ∈ Λ.group then η ⟨z, m⟩ else 0
  have sum z : ind η z = ∑ g : Z ⧸ Λ.group, e (g.out⁻¹ * z * g.out) := finsum_eq_sum_of_fintype _
  have real t z : e (Z.real t * z) = e z := by
    simp only [e, Λ.group.mul_mem_cancel_left (RayClassTheory.real_mem Λ.isOpen t)]
    split_ifs with m
    exacts [Zeros.Irr.real_mul irr t ⟨z, m⟩, rfl]
  replace real t z : ind η (z * Z.real t) = ind η z := by
    simp only [sum, ← mul_assoc _ z, ← Z.real_comm t (_ * z), mul_assoc (Z.real t), real]
  obtain ⟨i, zero⟩ := integral_extend Λ (e := fun z => u (Z.pos z) * e z) (by simp +contextual [e]) (f := fun z => u ((flow Λ).pos z) * χ z)
    (fun z => congrArg _ (dite_eq_left (flowEquiv Λ z).2))
    (((c.comp (flow Λ).continuous_pos).mul (Zeros.Irr.continuous irr)).integrable_of_hasCompactSupport (Zeros.hasCompactSupport_comp_pos k).mul_right)
    (by rw [Zeros.integral_pos_mul u (Zeros.Irr.real_mul irr), Zeros.Irr.integral_eq_zero irr ne, mul_zero])
  have term (g : Z) : Integrable (fun z => u (Z.pos z) * e (g⁻¹ * z * g)) ∧ ∫ z, u (Z.pos z) * e (g⁻¹ * z * g) = 0 := by
    rw [← integral_mul_right_eq_self _ g, ← integral_mul_left_eq_self _ g⁻¹] at zero
    exact ⟨by simpa using (i.comp_mul_right g).comp_mul_left g⁻¹, by simpa using zero⟩
  have total : ∫ z, (u (Z.pos z) * ind η z).re = 0 := by
    simp only [sum, Finset.mul_sum]
    refine (integral_re (integrable_finsetSum _ fun g _ => (term _).1)).trans ?_
    rw [integral_finsetSum _ fun g _ => (term _).1]; simp only [term, Finset.sum_const_zero, map_zero]
  refine (total ▸ chebotarev_char N (SteinbergRankThree.Full.isChar_induced Λ.isOpen char) c k).congr' ?_
  filter_upwards [eventually_window k (fun p : Nat.Primes => Real.log p) (h.hasSum_ind char)] with x s
  refine ((Complex.hasSum_re ((summable_window k (fun v => weight v * χ (Fr v)) x).hasSum.tsum_fiberwise below)).congr_fun fun p => ?_).tsum_eq
  have norm (v : below (F := F) ⁻¹' {p}) : pnorm v.1.1 = p := congrArg Subtype.val v.2
  simp only [weight, norm, tsum_mul_right, tsum_mul_left, real]
  obtain s | z := s p
  · rw [← s.tsum_eq, mul_assoc, Complex.re_ofReal_mul, mul_comm (u _)]; rfl
  · simp [z]

theorem isChebotarev : IsChebotarev Fr := ⟨h.pos, spreads_of_windows h.pos (B := 1) (by simp) fun χ irr => by
  obtain rfl | ne := eq_or_ne χ 1
  · simpa using windows_of_mean (F := F) Automorphic.Primes.mean_one (C := 1) (by simp)
  refine Windows.congr (g := (χ <| Fr ·)) (r := 0) (fun u c k => ?_) (by simp) (by simp [Zeros.Irr.integral_eq_zero irr ne])
  rw [zero_mul]
  refine Complex.equivRealProdCLM.toHomeomorph.isInducing.tendsto_nhds_iff.2 ((h.tendsto_re irr ne c k).prodMk_nhds ?_)
  have k : HasCompactSupport (u · * .I) := k.mono (Function.support_mul_subset_left _ _)
  simpa [window, ← mul_assoc, tsum_mul_right] using (h.tendsto_re irr ne (by fun_prop) k).neg⟩

end AreFrobenius
end FormsAsCovers.Close
