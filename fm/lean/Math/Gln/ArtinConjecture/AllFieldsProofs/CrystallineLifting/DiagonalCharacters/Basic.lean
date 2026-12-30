import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalFamilyCharacters
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
open Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem exists_degMap (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] :
    ∃ ν : 𝒦.fixingSubgroup → ℤ_[p], Continuous ν ∧ (∀ g h, ν (g * h) = ν g + ν h) ∧
      (∀ s, HasDeg s.1 0 → ν s = 0) ∧ (∀ s, HasDeg s.1 (resDeg 𝒦) → ν s = 1) ∧
      ∀ H : Subgroup 𝒦.fixingSubgroup, (∀ s, HasDeg s.1 0 → s ∈ H) → (∀ s, HasDeg s.1 (resDeg 𝒦) → s ∈ H) →
        Dense (H : Set 𝒦.fixingSubgroup) := by
  obtain ⟨Φ, pos, dvd⟩ := exists_isFrob 𝒦
  have hf : (resDeg 𝒦 : ℤ) = deg Φ.1 := by
    obtain ⟨F, hF⟩ := Int.eq_ofNat_of_zero_le pos.le
    suffices resDeg 𝒦 = F by rw [this, hF]
    rw [resDeg]
    refine IsLeast.csInf_eq ⟨⟨by omega, (gal Φ.1), Φ.2, (exists_weil_iff _ _).1 ⟨Φ.1, rfl, hF⟩⟩, ?_⟩
    rintro n ⟨hn, s, hs, hd⟩
    obtain ⟨w, rfl, hw⟩ := (exists_weil_iff _ _).2 hd
    have := Int.le_of_dvd (show 0 < deg w by omega) (dvd ⟨w, hs⟩)
    rw [hF, hw] at this
    exact_mod_cast this
  let n₀ : weil 𝒦 → ℤ := fun w => deg w.1 / deg Φ.1
  have hn₀ (w : weil 𝒦) : deg Φ.1 * n₀ w = deg w.1 := Int.mul_ediv_cancel' (dvd w)
  have n₀_sub (v w : weil 𝒦) : n₀ (v⁻¹ * w) = n₀ w - n₀ v := by
    refine mul_left_cancel₀ pos.ne' ?_
    rw [hn₀, mul_sub, hn₀, hn₀]
    show deg (v.1⁻¹ * w.1) = _
    rw [deg_mul, deg_inv]; ring
  let C := closure (Set.range fun w : weil 𝒦 => ((weilToGalois w : 𝒦.fixingSubgroup), (n₀ w : ℤ_[p])))
  have hsub : ∀ a ∈ C, ∀ b ∈ C, (a.1⁻¹ * b.1, b.2 - a.2) ∈ C := fun a ha b hb =>
    map_mem_closure₂ (f := fun a b : 𝒦.fixingSubgroup × ℤ_[p] => (a.1⁻¹ * b.1, b.2 - a.2))
      (by fun_prop) ha hb fun _ hv _ hw => by
        obtain ⟨v, rfl⟩ := hv; obtain ⟨w, rfl⟩ := hw
        exact ⟨v⁻¹ * w, Prod.ext (by simp) (by simp [n₀_sub])⟩
  have tot (s : 𝒦.fixingSubgroup) : ∃ t, (s, t) ∈ C := by
    have cl : IsClosed (Prod.fst '' C) := isClosedMap_fst_of_compactSpace C isClosed_closure
    have : s ∈ Prod.fst '' C := by
      refine cl.closure_subset (closure_mono ?_ (denseRange_weilToGalois s))
      rintro _ ⟨w, rfl⟩
      exact ⟨_, subset_closure ⟨w, rfl⟩, rfl⟩
    obtain ⟨⟨a, t⟩, h, rfl⟩ := this
    exact ⟨t, h⟩
  have one (t : ℤ_[p]) (ht : ((1 : 𝒦.fixingSubgroup), t) ∈ C) : t = 0 := by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨F, hF⟩ := Int.eq_ofNat_of_zero_le pos.le
    let M := F * p ^ k
    have hM : 0 < M := Nat.mul_pos (by omega) (pow_pos (Fact.out (p := p.Prime)).pos _)
    have hp2 : 2 ≤ p := (Fact.out (p := p.Prime)).two_le
    have hpM : 1 < p ^ M := Nat.one_lt_pow hM.ne' hp2
    have : NeZero (p ^ M - 1) := ⟨by omega⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ M - 1)
    have hdig : ζ ∈ digits p := ⟨M, hM, by
      rw [show p ^ M = p ^ M - 1 + 1 by omega, pow_succ, hζ.pow_eq_one, one_mul]⟩
    let U : Set 𝒦.fixingSubgroup := {s | s.1 ζ = ζ}
    have hU : IsOpen U := (stabilizer_isOpen_of_isIntegral ζ).preimage continuous_subtype_val
    have key : C ⊆ {x | x.1 ∈ U → ‖x.2‖ ≤ (p : ℝ) ^ (-(k : ℤ))} := by
      refine closure_minimal ?_ ?_
      · rintro _ ⟨w, rfl⟩ hw
        obtain ⟨a, b, hab, h⟩ := WeilDegreesDigits.weil_spec w.1
        have e := h ζ hdig
        rw [show gal w.1 ζ = ζ from hw] at e
        have md : ∀ c, ζ ^ p ^ c = ζ ^ p ^ (c % M) := fun c => by
          conv_lhs => rw [← Nat.mod_add_div c M, pow_add, pow_mul]
          have hd : ζ ^ p ^ M = ζ := by
            rw [show p ^ M = p ^ M - 1 + 1 by omega, pow_succ, hζ.pow_eq_one, one_mul]
          rw [pow_right_comm, WeilDegreesDigits.pow_fix hd]
        rw [md a, md b] at e
        have hdvd : (M : ℤ) ∣ deg w.1 := by
          rw [hab]
          rcases Nat.lt_or_ge M 2 with h2 | h2
          · rw [show M = 1 by omega]; simp
          · have hlt : ∀ c, p ^ (c % M) < p ^ M - 1 := fun c => by
              have h1 : p ^ (c % M) ≤ p ^ (M - 1) :=
                Nat.pow_le_pow_right (by omega) (by have := Nat.mod_lt c hM; omega)
              have h3 : p ^ M = p ^ (M - 1) * p := by rw [← pow_succ]; congr 1; omega
              have h4 : 2 ≤ p ^ (M - 1) := hp2.trans (Nat.le_self_pow (by omega) _)
              have h5 : p ^ (M - 1) * 2 ≤ p ^ (M - 1) * p := Nat.mul_le_mul_left _ hp2
              omega
            have := Nat.pow_right_injective hp2 (hζ.pow_inj (hlt a) (hlt b) e)
            exact Nat.modEq_iff_dvd.1 (Nat.ModEq.symm this)
        have : ((p : ℤ) ^ k) ∣ n₀ w := by
          refine Int.dvd_of_mul_dvd_mul_left pos.ne' ?_
          rw [hn₀, hF]; simpa [M] using hdvd
        exact PadicInt.norm_int_le_pow_iff_dvd.2 (by exact_mod_cast this)
      · refine isClosed_imp (hU.preimage continuous_fst) ?_
        exact isClosed_le (continuous_norm.comp continuous_snd) continuous_const
    calc ‖t‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := key ht (by simp [U])
      _ ≤ 0 + ε := by linarith
  have uniq {s : 𝒦.fixingSubgroup} {t t' : ℤ_[p]} (h : (s, t) ∈ C) (h' : (s, t') ∈ C) : t' = t := by
    have := hsub _ h _ h'
    rw [inv_mul_cancel] at this
    exact sub_eq_zero.1 (one _ this)
  choose ν hν using tot
  have hw (w : weil 𝒦) : ν (weilToGalois w) = (n₀ w : ℤ_[p]) := uniq (subset_closure ⟨w, rfl⟩) (hν _)
  have deg_of (s : 𝒦.fixingSubgroup) (n : ℕ) (h : HasDeg s.1 n) : ∃ w : weil 𝒦, weilToGalois w = s ∧ deg w.1 = n := by
    obtain ⟨w, a, b⟩ := (exists_weil_iff _ _).2 h
    exact ⟨⟨w, show gal w ∈ _ by rw [a]; exact s.2⟩, Subtype.ext a, b⟩
  refine ⟨ν, ?_, fun g h => ?_, fun s h => ?_, fun s h => ?_, fun H h0 hf' => ?_⟩
  · refine continuous_iff_isClosed.2 fun A hA => ?_
    have : ν ⁻¹' A = Prod.fst '' (C ∩ Prod.snd ⁻¹' A) := by
      ext s
      exact ⟨fun h => ⟨(s, ν s), ⟨hν s, h⟩, rfl⟩, fun ⟨⟨a, t⟩, ⟨h, ht⟩, e⟩ => by
        subst e; show ν a ∈ A; rw [uniq h (hν a)]; exact ht⟩
    rw [this]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_closure.inter (hA.preimage continuous_snd))
  · have := hsub _ (hν g) _ (hν (g * h))
    rw [inv_mul_cancel_left] at this
    rw [uniq this (hν h)]; ring
  · obtain ⟨w, rfl, e⟩ := deg_of s 0 h
    have : n₀ w = 0 := by simp [n₀, e]
    simp [hw, this]
  · obtain ⟨w, rfl, e⟩ := deg_of s _ h
    have : n₀ w = 1 := by simp [n₀, e, hf, Int.ediv_self pos.ne']
    simp [hw, this]
  · refine denseRange_weilToGalois.mono ?_
    rintro _ ⟨w, rfl⟩
    have a : weilToGalois Φ ∈ H := hf' _ ((exists_weil_iff _ _).1 ⟨Φ.1, rfl, hf.symm⟩)
    have b : weilToGalois ((Φ ^ n₀ w)⁻¹ * w) ∈ H := h0 _ ((exists_weil_iff _ _).1 ⟨_, rfl, by
      show deg ((Φ.1 ^ n₀ w)⁻¹ * w.1) = _
      rw [deg_mul, deg_inv, deg_zpow, ← hn₀ w]; push_cast; ring⟩)
    have : weilToGalois w = weilToGalois Φ ^ n₀ w * weilToGalois ((Φ ^ n₀ w)⁻¹ * w) := by rw [← map_zpow, ← map_mul, mul_inv_cancel_left]
    rw [this]
    exact mul_mem (zpow_mem a _) b

variable {E : PField p}

def phi (E : PField p) : ℤ_[p] →+* IntegerSubring₂ E :=
  RingHom.codRestrict ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom) (IntegerSubring₂ E) fun x =>
    ⟨IntermediateField.algebraMap_mem E _, (norm_algebraMap' (PadicAlgCl p) (x : ℚ_[p])).trans_le x.2⟩

theorem phi_val (x : ℤ_[p]) : (phi E x : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) x := rfl

section Unif
variable {ϖ : IntegerSubring₂ E}

theorem unif_ne_zero (h : IsUniformiserCubeDvd ϖ) : ϖ ≠ 0 := by
  rintro rfl
  have := h.2.2
  rw [zero_pow three_ne_zero, zero_dvd_iff] at this
  have := congrArg (fun x : IntegerSubring₂ E => (x : PadicAlgCl p)) this
  simp [(Fact.out (p := p.Prime)).ne_zero] at this

theorem unif_not_dvd_one (h : IsUniformiserCubeDvd ϖ) : ¬ ϖ ∣ 1 := by
  rintro ⟨a, e⟩
  have := congrArg (fun x : IntegerSubring₂ E => ‖(x : PadicAlgCl p)‖) e
  simp only [OneMemClass.coe_one, norm_one, MulMemClass.coe_mul, norm_mul] at this
  have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h.1 a.2.2
  linarith

theorem isUnit_of_not_dvd (h : IsUniformiserCubeDvd ϖ) {a : IntegerSubring₂ E} (ha : ¬ ϖ ∣ a) : IsUnit a := by
  have n1 : ‖(a : PadicAlgCl p)‖ = 1 := le_antisymm a.2.2 (not_lt.1 fun l => ha (h.2.1 a l))
  have ne : (a : PadicAlgCl p) ≠ 0 := fun e => by simp [e] at n1
  exact IsUnit.of_mul_eq_one ⟨(a : PadicAlgCl p)⁻¹, E.inv_mem a.2.1, by simp [n1]⟩
    (Subtype.ext (mul_inv_cancel₀ ne))

theorem isUnit_of_dvd_sub_one (h : IsUniformiserCubeDvd ϖ) {a : IntegerSubring₂ E} (ha : ϖ ∣ a - 1) : IsUnit a :=
  isUnit_of_not_dvd h fun d => unif_not_dvd_one h (by simpa using dvd_sub d ha)

theorem jacobson_le (h : IsUniformiserCubeDvd ϖ) : Ring.jacobson (IntegerSubring₂ E) ≤ Ideal.span {ϖ} := fun a ha => by
  refine Ideal.mem_span_singleton.2 (by_contra fun d => ?_)
  obtain ⟨u, rfl⟩ := isUnit_of_not_dvd h d
  have := Ideal.eq_top_of_isUnit_mem _ ha u.isUnit
  rw [← Ideal.jacobson_bot, Ideal.jacobson_eq_top_iff] at this
  exact unif_not_dvd_one h ((Ideal.eq_top_iff_one _).1 this |> fun e => by
    rw [Ideal.mem_bot] at e; exact absurd e one_ne_zero)

variable {T : Type} [TopologicalSpace T]

def LC (ϖ : IntegerSubring₂ E) (f : T → IntegerSubring₂ E) : Prop := ∀ (n : ℕ) (t : T), ∀ᶠ t' in 𝓝 t, ϖ ^ n ∣ f t' - f t

theorem lc_const (a : IntegerSubring₂ E) : LC ϖ fun _ : T => a := fun n t => .of_forall fun _ => by simp

theorem LC.mul {f g : T → IntegerSubring₂ E} (hf : LC ϖ f) (hg : LC ϖ g) : LC ϖ fun t => f t * g t := fun n t => by
  filter_upwards [hf n t, hg n t] with t' a b
  rw [show f t' * g t' - f t * g t = (f t' - f t) * g t' + f t * (g t' - g t) by ring]
  exact dvd_add (a.mul_right _) (b.mul_left _)

theorem LC.sub {f g : T → IntegerSubring₂ E} (hf : LC ϖ f) (hg : LC ϖ g) : LC ϖ fun t => f t - g t := fun n t => by
  filter_upwards [hf n t, hg n t] with t' a b
  rw [show f t' - g t' - (f t - g t) = (f t' - f t) - (g t' - g t) by ring]
  exact dvd_sub a b

theorem LC.sum {ι : Type} (s : Finset ι) {f : ι → T → IntegerSubring₂ E} (hf : ∀ i ∈ s, LC ϖ (f i)) :
    LC ϖ fun t => ∑ i ∈ s, f i t := fun n t => by
  filter_upwards [s.eventually_all.2 fun i hi => hf i hi n t] with t' a
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum a

theorem LC.isClosed {f : T → IntegerSubring₂ E} (hf : LC ϖ f) (n : ℕ) : IsClosed {t | ϖ ^ n ∣ f t} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht => ?_)
  filter_upwards [hf n t] with t' a d
  exact ht (by simpa using dvd_sub d a)

theorem lc_phi (h : IsUniformiserCubeDvd ϖ) {f : T → ℤ_[p]} (hf : Continuous f) : LC ϖ fun t => phi E (f t) := fun n t => by
  have pos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (mod_cast (Fact.out (p := p.Prime)).pos) _
  filter_upwards [hf.continuousAt.eventually (Metric.ball_mem_nhds (f t) pos)] with t' ht
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (le_of_lt (show ‖f t' - f t‖ < _ by
    simpa [dist_eq_norm] using ht))
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 this
  rw [← map_sub, ha, map_mul, map_pow, map_natCast]
  exact (pow_dvd_pow_of_dvd ((dvd_pow_self ϖ three_ne_zero).trans h.2.2) n).mul_right _

theorem lc_entry (h : IsUniformiserCubeDvd ϖ) {m : ℕ} {v : T → Mat m (IntegerSubring₂ E)} (hv : IsCont (IntegerSubring₂ E) v) (i j : Fin (m + 1)) :
    LC ϖ fun t => v t i j := fun n t => by
  obtain ⟨N, -, -, hc⟩ := hv
  filter_upwards [hc n t] with t' ht
  refine Ideal.mem_span_singleton.1 ?_
  rw [← Ideal.span_singleton_pow]
  refine Submodule.smul_induction_on (p := fun x : Mat m (IntegerSubring₂ E) => x i j ∈ Ideal.span {ϖ} ^ n) ht ?_ ?_
  · intro a ha x _
    exact Ideal.mul_mem_right _ _ (Ideal.pow_right_mono (jacobson_le h) n ha)
  · intro x y hx hy
    exact add_mem hx hy

theorem C_dvd {a : IntegerSubring₂ E} {f : IntegralPowerSeries₄ E} (h : ∀ n, a ∣ PowerSeries.coeff n f) : cX a ∣ f := by
  choose q hq using h
  exact ⟨PowerSeries.mk q, PowerSeries.ext fun n => by
    rw [cX, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hq]⟩

theorem mem_jac (h : IsUniformiserCubeDvd ϖ) {f : IntegralPowerSeries₄ E} (hf : ϖ ∣ PowerSeries.constantCoeff f) : f ∈ Ring.jacobson (IntegralPowerSeries₄ E) := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]
  refine fun y => PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_of_dvd_sub_one h ?_)
  simpa using hf.mul_right _

theorem isCont_powerSeries_of_coeff (h : IsUniformiserCubeDvd ϖ) {f : T → IntegralPowerSeries₄ E} (hf : ∀ m, LC ϖ fun t => PowerSeries.coeff m (f t)) :
    IsCont (IntegralPowerSeries₄ E) f := by
  refine ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun n t => ?_⟩
  filter_upwards [(Finset.range n).eventually_all.2 fun m _ => hf m n t] with t' ha
  let d := f t' - f t
  let D : IntegralPowerSeries₄ E := PowerSeries.mk fun m => if m < n then PowerSeries.coeff m d else 0
  have h1 : cX (ϖ ^ n) ∣ D := C_dvd fun m => by
    rw [PowerSeries.coeff_mk]
    split_ifs with hm
    · simpa [d] using ha m (Finset.mem_range.2 hm)
    · exact dvd_zero _
  have h2 : xX ^ n ∣ d - D := PowerSeries.X_pow_dvd_iff.2 fun m hm => by simp [D, hm]
  have mem : d ∈ Ring.jacobson (IntegralPowerSeries₄ E) ^ n := by
    obtain ⟨a, ha'⟩ := h1; obtain ⟨b, hb⟩ := h2
    rw [← sub_add_cancel d D, hb, ha', cX, map_pow]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (mem_jac h ?_) n))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (mem_jac h ?_) n))
    · simp [xX]
    · simp
  simpa using Submodule.smul_mem_smul mem (Submodule.mem_top : (1 : IntegralPowerSeries₄ E) ∈ (⊤ : Submodule (IntegralPowerSeries₄ E) (IntegralPowerSeries₄ E)))

theorem isCont_div {G : Type} [Group G] [TopologicalSpace G] {a b : G →* (IntegralPowerSeries₄ E)ˣ}
    (ha : IsCont (IntegralPowerSeries₄ E) fun s => (a s : IntegralPowerSeries₄ E)) (hb : IsCont (IntegralPowerSeries₄ E) fun s => (b s : IntegralPowerSeries₄ E)) :
    IsCont (IntegralPowerSeries₄ E) fun s => ((a / b) s : IntegralPowerSeries₄ E) := by
  obtain ⟨N, -, -, ha⟩ := ha; obtain ⟨M, -, -, hb⟩ := hb
  refine ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun n t => ?_⟩
  filter_upwards [ha n t, hb n t] with t' x y
  have x : (a t' : IntegralPowerSeries₄ E) - a t ∈ Ring.jacobson (IntegralPowerSeries₄ E) ^ n :=
    Submodule.smul_induction_on x (fun r hr _ _ => Ideal.mul_mem_right _ _ hr) fun _ _ => add_mem
  have y : (b t' : IntegralPowerSeries₄ E) - b t ∈ Ring.jacobson (IntegralPowerSeries₄ E) ^ n :=
    Submodule.smul_induction_on y (fun r hr _ _ => Ideal.mul_mem_right _ _ hr) fun _ _ => add_mem
  refine Eq.subst (motive := (· ∈ (Ring.jacobson (IntegralPowerSeries₄ E) ^ n) • (⊤ : Submodule (IntegralPowerSeries₄ E) (IntegralPowerSeries₄ E)))) ?_
    (Submodule.smul_mem_smul (show ((a t' : IntegralPowerSeries₄ E) - a t) * ↑(b t')⁻¹
      - (a t : IntegralPowerSeries₄ E) * ↑(b t')⁻¹ * ↑(b t)⁻¹ * ((b t' : IntegralPowerSeries₄ E) - b t) ∈ Ring.jacobson (IntegralPowerSeries₄ E) ^ n from
      sub_mem (Ideal.mul_mem_right _ _ x) (Ideal.mul_mem_left _ _ y)) (Submodule.mem_top (x := (1 : IntegralPowerSeries₄ E))))
  have hd : ∀ s, (((a / b) s : (IntegralPowerSeries₄ E)ˣ) : IntegralPowerSeries₄ E) = (a s : IntegralPowerSeries₄ E) * ↑(b s)⁻¹ := fun s => by
    show ((a s * (b s)⁻¹ : (IntegralPowerSeries₄ E)ˣ) : IntegralPowerSeries₄ E) = _
    rw [Units.val_mul]
  simp only [hd, smul_eq_mul, mul_one]
  linear_combination -(↑(b t)⁻¹ * (a t : IntegralPowerSeries₄ E)) * Units.inv_mul (b t') + (↑(b t')⁻¹ * (a t : IntegralPowerSeries₄ E)) * Units.inv_mul (b t)

def psum (c : IntegerSubring₂ E) (k : ℕ) (g : IntegralPowerSeries₄ E) : IntegerSubring₂ E := ∑ m ∈ Finset.range (k + 1), PowerSeries.coeff m g * c ^ m

theorem psum_mul (c : IntegerSubring₂ E) (q : IntegralPowerSeries₄ E) (k : ℕ) :
    psum c k ((xX - cX c) * q) = -(c ^ (k + 1) * PowerSeries.coeff k q) := by
  induction k with
  | zero => simp [psum, xX, cX, mul_comm]
  | succ k ih =>
    rw [psum, Finset.sum_range_succ, ← psum, ih, sub_mul, map_sub, xX, cX, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul]
    ring

theorem mem_span_iff {c : IntegerSubring₂ E} (hc : c ≠ 0) (g : IntegralPowerSeries₄ E) :
    g ∈ Ideal.span {xX - cX c} ↔ ∀ k, c ^ (k + 1) ∣ psum c k g := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨q, e⟩ k => ⟨-PowerSeries.coeff k q, by rw [e, psum_mul, mul_neg]⟩, fun h => ?_⟩
  choose q hq using h
  refine ⟨-PowerSeries.mk q, PowerSeries.ext fun k => ?_⟩
  rw [mul_neg, map_neg, sub_mul, map_sub, xX, cX, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  cases k with
  | zero =>
    have := hq 0
    simp [psum] at this ⊢
    simpa [mul_comm] using this
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    refine mul_left_cancel₀ (pow_ne_zero (k + 1) hc) ?_
    have := hq (k + 1)
    rw [psum, Finset.sum_range_succ, ← psum, hq k] at this
    linear_combination this

def bin (r : IntegerSubring₂ E) (t : ℤ_[p]) : IntegralPowerSeries₄ E :=
  PowerSeries.rescale r (PowerSeries.map (phi E) (PowerSeries.binomialSeries ℤ_[p] t))

theorem coeff_bin (r : IntegerSubring₂ E) (t : ℤ_[p]) (m : ℕ) :
    PowerSeries.coeff m (bin r t) = r ^ m * phi E (Ring.choose t m) := by
  rw [bin, PowerSeries.coeff_rescale, PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]

theorem bin_add (r : IntegerSubring₂ E) (t u : ℤ_[p]) : bin r (t + u) = bin r t * bin r u := by
  simp [bin, PowerSeries.binomialSeries_add]

theorem bin_zero (r : IntegerSubring₂ E) : bin r 0 = 1 := by
  have := PowerSeries.binomialSeries_nat (R := ℤ_[p]) (A := ℤ_[p]) 0
  simp at this
  simp [bin]

theorem bin_one (r : IntegerSubring₂ E) : bin r 1 = 1 + cX r * xX := by
  have := PowerSeries.binomialSeries_nat (R := ℤ_[p]) (A := ℤ_[p]) 1
  simp at this
  simp [bin, this, cX, xX, PowerSeries.rescale_X]

end Unif
end ArtinAllFieldsProofs.DiagonalFamilyCharacters
