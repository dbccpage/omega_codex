import Gln.GaussianModel.AbcAndZeta.Zeta.FixedPrime.IndependentVariables
import Gln.GaussianModel.AbcAndZeta.Zeta.FixedPrime.PairingMonotone
later_mathlib

open NumberField Function Discrete CatZeroCone EuclideanCone ModP Module LatticeBox Filter Topology
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F R κ : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ] [DecidableEq κ]
  {A : FiltrationCone F} {Φ : LocalFrame A R κ κ}

omit [Fintype κ] [DecidableEq κ] in
theorem Frobenius.isWindowSum_periodDigits {p : ℕ} [Fact p.Prime] (φ : Frobenius κ p) {t : ℝ}
    (ht : 0 < t) (M) : IsWindowSum p (p ^ M.card) (φ.periodDigits ht M) :=
  .mk Fact.out (φ.isIndicatorSum_periodCount ht)

omit [DecidableEq κ] in
theorem Frobenius.eqOneOnSupport_weightedDigits {p : ℕ} (φ : Frobenius κ p) {t : ℝ} (ht : 0 < t)
    {K M} (le : K ≤ M) (γ) : EqOneOnSupport (φ.periodDigits ht M) (φ.weightedDigits ht K γ) :=
  fun k j μ ne => by
    have larger := ne_bot_of_le_ne_bot (right_ne_zero_of_mul ne) (φ.periodDigits_mono ht le j μ)
    simpa [periodDigits, DigitProfile.ofCount_apply] using larger

omit [DecidableEq κ] in
theorem Frobenius.weightedDigits_add {p : ℕ} (φ : Frobenius κ p) {t : ℝ} (ht : 0 < t) {M γ δ}
    {s : ℝ≥0} (sum : γ + δ = s • 1) :
    φ.weightedDigits ht M γ + φ.weightedDigits ht M δ = s • fun _ => φ.periodDigits ht M := by
  rw [← map_add, sum, map_smul, weightedDigits_one]

namespace LocalFrame

variable {φ : Frobenius κ Φ.p} {t : ℝ≥0} {ht : (0 : ℝ) < t} {g g' γ : κ → Profile} {i : ℕ}
  {K M : Multiset ℕ} {V : SampleSpace → R}

local notation "ζ" => SplittingHoms.digitPoint (toSplittingHoms Φ) A
local notation "red" => ResiduePoint.red (place Φ)

local notation "θ" => Frobenius.periodDigits φ ht
local notation "𝐍" => Frobenius.weightedDigits φ ht
local notation "𝐮" M:max => Frobenius.weightedDigits φ ht M g
local notation "𝐯" M:max => Frobenius.weightedDigits φ ht M g'

variable (Φ φ ht g g') in
structure HasDigitExchange : Prop where
  add_eq : g + g' = t • 1
  inner_le : ∀ {m M K i i' w w' V U V' U'},
    HasWindowModulus Φ.p m (𝐮 (i ::ₘ M) + w + (𝐯 (i' ::ₘ K) + w')) →
    UniformMod (Φ.basis.prod Φ.basis) m (pair V U) →
    UniformMod (Φ.basis.prod Φ.basis) m (pair V' U') →
    letI x (V U) := red (ζ (𝐮 (i ::ₘ M) + w) V ∔ ζ (𝐮 M + w) U)
    letI y (V U) := red (ζ (𝐯 (i' ::ₘ K) + w') V ∔ ζ (𝐯 K + w') U)
    ⟪x V U, y V U⟫ ≤ ⟪x V' U', y U' V'⟫

theorem IsFrobenius.hasDigitExchange (hφ : Φ.IsFrobenius φ) {k₀ β} (sum : g + g' = t • 1)
    (above : ∀ k μ, g k μ ≠ 0 → k = k₀ ∧ β < μ) (below : ∀ μ, g' k₀ μ ≠ 0 → μ ≤ β) :
    Φ.HasDigitExchange φ ht g g' := by
  refine ⟨sum, fun {m M K i i' w w' V U V' U'} h uniform uniform' => ?_⟩
  have total (k μ) : g k μ + g' k μ = t := by simpa using congr($sum k μ)
  have step : AddsDigitOn (𝐮 (i ::ₘ M) + w) (𝐮 M + w) (period Φ.p t i) :=
    φ.addsDigitOn_weightedDigits
      (φ.weightedDigits_le fun k μ lt => lt.le.trans' (by simp [← total k μ])) w
  have step' : AddsDigitOn (𝐯 (i' ::ₘ K) + w') (𝐯 K + w') (period Φ.p t i') :=
    φ.addsDigitOn_weightedDigits
      (φ.weightedDigits_le fun k μ lt => lt.le.trans' (by simp [← total k μ])) w'
  have gap {γ M i} {w : κ → DigitProfile} {k j μ} (mem : μ ∈ period Φ.p t i)
      (ne : (𝐍 (i ::ₘ M) γ + w) k j μ ≠ (𝐍 M γ + w) k j μ) :
      γ ((φ.c ^ i) k) (μ / Φ.p ^ i) ≠ 0 := fun zero =>
    ne (by simp [Frobenius.weightedDigits_apply_of_mem mem, zero])
  set a := 𝐮 (i ::ₘ M) + w
  set c := 𝐮 M + w
  set a' := 𝐯 (i' ::ₘ K) + w'
  set c' := 𝐯 K + w'
  obtain ⟨k₁, rfl⟩ := (φ.c ^ (i + i')).surjective k₀
  obtain ⟨r, injOn, alone⟩ := hφ.exists_injOn ((φ.c ^ i) k₁)
  let β' := max t β.toNNReal
  have high (k j μ) (ne : a k j μ ≠ c k j μ) :
      Φ.hom r k = Φ.hom r ((φ.c ^ i') k₁) ∧ Φ.p ^ i * β' < μ := by
    obtain ⟨sheet, lt⟩ := above _ _ (gap (step.mem ne) ne)
    obtain rfl : k = (φ.c ^ i') k₁ := by simpa [pow_add] using sheet
    have start := (lt_div_iff₀' (φ.pow_pos i)).2 (step.mem ne).1
    exact ⟨rfl, (lt_div_iff₀' (φ.pow_pos i)).1 (by simp [β', start, lt, ht.trans start])⟩
  have low (k j μ) (ne : a' k j μ ≠ c' k j μ) (same : Φ.hom r k = Φ.hom r ((φ.c ^ i) k₁)) :
      μ ≤ Φ.p ^ i' * β' := by
    obtain rfl : k = (φ.c ^ i) k₁ := alone k same
    have le := below (μ / Φ.p ^ i') (by simpa [add_comm i, pow_add] using gap (step'.mem ne) ne)
    exact (div_le_iff₀' (φ.pow_pos i')).1 (by simp [β', le])
  have root (n : ℕ) : Φ.residueMap k₁ r ^ Φ.p ^ n = Φ.residueMap ((φ.c ^ n) k₁) r :=
    (hφ.residueMap_pow_apply n k₁ r).symm
  let T := V + r • U
  have sheared : UniformMod _ m (pair T U) := uniform.pair_add_smul r
  have all : HasWindowModulus Φ.p m (a + c + (c' + a')) :=
    (h.smul 2).of_le (by grw [step.le, step'.le, two_smul, add_add_add_comm])
  calc ⟪red (ζ a V ∔ ζ c U), red (ζ a' V ∔ ζ c' U)⟫
    _ ≤ ⟪red (ζ a T ∔ ζ c U), red (ζ a' U ∔ ζ c' T)⟫ :=
        h.inner_red_coneAdd_le_swap uniform step step' injOn (root i') (root i) (β := β')
          (le_max_left ..) high low
    _ = ⟪red (ζ a V' ∔ ζ c U'), red (ζ a' U' ∔ ζ c' V')⟫ := by
        rw [coneAdd_comm (ζ a' U), inner_red_coneAdd_congr all sheared uniform',
          coneAdd_comm (ζ c' V')]

namespace HasDigitExchange

variable (h : Φ.HasDigitExchange φ ht g g')
include h

omit [DecidableEq κ] in
theorem symm : Φ.HasDigitExchange φ ht g' g where
  add_eq := by rw [add_comm, h.add_eq]
  inner_le covers joint joint' := by
    grw [inner_comm, h.inner_le (by rwa [add_comm]) joint joint'.swap, inner_comm]

variable (hV : UniformMod Φ.basis (Φ.p ^ (i ::ₘ M).card) V)
include hV

theorem preservesInner_of_isCentral (hu : Φ.IsCentral (Φ.p ^ M.card) (θ M) (𝐮 M))
    (hv : ∀ K ≤ M, Φ.IsCentral (Φ.p ^ K.card) (θ K) (𝐯 K)) :
    Φ.PreservesInner (ζ (𝐮 (i ::ₘ M)) V) (ζ (𝐯 M) V) := by
  obtain ⟨U, hU, -⟩ := hV.exists_independent hV.isLocal
  have joint := hV.prodMk hU .rfl
  set x := ζ (𝐮 (i ::ₘ M)) V
  have le_cons := M.le_cons_self i
  have given {K} (le : K ≤ M) : UniformMod Φ.basis (Φ.p ^ K.card) U V :=
    hU.mono (pow_dvd_pow _ (Multiset.card_le_card (le.trans le_cons))) .rfl
  have on_V {e} : DependsOnVar (ζ e V) V := Φ.dependsOnVar_digitPoint
  let w := red (x ∔ ζ (𝐮 M) U)
  have drop {K} (le : K ≤ M) (e) : ⟪w, red (ζ e V ∔ ζ (𝐯 K) U)⟫ =
      ⟪red x, red (ζ e V)⟫ + profileInner (𝐯 K) (𝐮 M) := by
    rw [inner_comm, hu.inner_red_coneAdd (given le_rfl) on_V on_V
      (φ.eqOneOnSupport_weightedDigits ht le g'), inner_comm,
      (hv K le).inner_red_coneAdd_eq (given le) on_V on_V]
  have covers {K} (le : K ≤ M) : HasWindowModulus Φ.p _ (𝐮 (i ::ₘ M) + 𝐯 K) :=
    ⟨_, φ.isWindowSum_periodDigits ht _, (φ.eqOneOnSupport_weightedDigits ht le_rfl g).add
      (φ.eqOneOnSupport_weightedDigits ht (le.trans le_cons) g')⟩
  have bound (K) (le : K ≤ M) : ⟪red x, red (ζ (𝐯 K) V)⟫ ≤ profileInner (𝐯 K) (𝐮 M) := by
    induction K using Multiset.induction with
    | empty => simp [Φ.digitPoint_zero, profileInner, logInner]
    | cons j K ih =>
      have le' : K ≤ M := (K.le_cons_self j).trans le
      have exchange : ⟪w, red (ζ (𝐯 (j ::ₘ K)) V ∔ ζ (𝐯 K) U)⟫ ≤
          ⟪w, red (ζ (𝐯 K) V ∔ ζ (𝐯 (j ::ₘ K)) U)⟫ := by
        simpa [coneAdd_comm (ζ _ U)] using
          h.inner_le (w := 0) (w' := 0) (by simpa using covers le) joint joint
      rw [drop le', drop le] at exchange
      linarith [ih le']
  calc _ ≤ profileInner (𝐯 M) (𝐮 M) := bound M le_rfl
    _ ≤ profileInner (𝐯 M) (𝐮 (i ::ₘ M)) := profileInner_mono
        (covers le_rfl).right.isCompactlySupported le_rfl (φ.weightedDigits_mono ht le_cons le_rfl)
    _ = ⟪x, ζ (𝐯 M) V⟫ := by
        rw [profileInner_comm, (covers le_rfl).inner_digitPoint_eq_profileInner hV]

omit h in
theorem inner_red_nonpos_of_invariant {η} (invariant : DependsOnVar η fun _ => ()) :
    ⟪red (ζ (t • (fun _ => θ M) + t • fun _ => θ (i ::ₘ M)) V), η⟫ ≤ 0 := by
  have fills := φ.isWindowSum_periodDigits ht
  have central : Φ.IsCentral _ _ _ := (fills (i ::ₘ M)).isCentral
  have under : EqOneOnSupport _ fun _ : κ => θ M :=
    central.eqOneOnSupport.of_le fun _ => φ.periodDigits_mono ht (M.le_cons_self i)
  have lower := hV.mono (pow_dvd_pow _ (Multiset.card_le_card (M.le_cons_self i))) .rfl
  calc _ = t * ⟪red (ζ (fun _ => θ M) V) ∔ red (ζ (fun _ => θ (i ::ₘ M)) V), η⟫ := by
        rw [← smul_add, Φ.digitPoint_smul, Φ.red_smul, EuclideanCone.inner_smul_left,
          HasWindowModulus.digitPoint_add ⟨_, fills _, under.add central.eqOneOnSupport⟩ hV,
          (central.preservesInner hV under).red_coneAdd]
    _ ≤ t * 0 := by
        gcongr
        simpa only [← (fills _).reducedDigitPoint_digitPoint hV,
          ← (fills _).reducedDigitPoint_digitPoint lower] using!
          Φ.inner_red_info_coneAdd_nonpos lower.uniform hV.uniform invariant
    _ = 0 := mul_zero _

theorem preservesInner_add_cons :
    Φ.PreservesInner (ζ (𝐯 M + 𝐮 (i ::ₘ M)) V) (ζ (𝐮 M + 𝐯 (i ::ₘ M)) V) := by
  set k := 𝐯 M + 𝐮 (i ::ₘ M)
  set k' := 𝐮 M + 𝐯 (i ::ₘ M)
  let f := t • fun _ : κ => θ (i ::ₘ M)
  have central : Φ.IsCentral _ _ f := (φ.isWindowSum_periodDigits ht _).isCentral.smul t
  have top : 𝐮 (i ::ₘ M) + 𝐯 (i ::ₘ M) = f := φ.weightedDigits_add ht h.add_eq
  have top' : 𝐯 (i ::ₘ M) + 𝐮 (i ::ₘ M) = f := φ.weightedDigits_add ht h.symm.add_eq
  have grows {γ} := φ.weightedDigits_mono ht (M.le_cons_self i) (le_refl γ)
  have le : k ≤ f := top' ▸ add_le_add_left grows _
  have le' : k' ≤ f := top ▸ add_le_add_left grows _
  have under {e} (le : e ≤ f) := central.eqOneOnSupport.of_le le
  have covers {e e'} (le : e ≤ f) (le' : e' ≤ f) : HasWindowModulus Φ.p _ (e + e') :=
    ⟨_, central.isWindowSum, (under le).add (under le')⟩
  have null (η) (invariant : DependsOnVar η fun _ => ()) : ⟪red (ζ k V ∔ ζ k' V), η⟫ ≤ 0 := by
    rw [← (covers le le').digitPoint_add hV, add_add_add_comm, top,
      φ.weightedDigits_add ht h.symm.add_eq]
    exact inner_red_nonpos_of_invariant hV invariant
  obtain ⟨σ, -, fresh⟩ := hV.isLocal.independent_unit.exists_fixing_smul_left hV.isLocal
  replace fresh := fresh.of_pair_right
  set T := σ • V
  have hT : UniformMod Φ.basis _ T V := ⟨fresh.left, hV.uniform.smul σ, fresh.comp_left _⟩
  let w := red (ζ k' V ∔ ζ f T)
  have exchange : ⟪w, red (ζ k V ∔ ζ f T)⟫ ≤ ⟪w, red (ζ k T ∔ ζ f V)⟫ := by
    have joint := (hV.prodMk hT .rfl).swap
    simpa only [top, top', coneAdd_comm (ζ f _)] using h.inner_le (w := 𝐯 (i ::ₘ M))
      (w' := 𝐮 (i ::ₘ M)) (covers top.le top'.le) joint joint
  have known {e W} : DependsOnVar (ζ e W) W := Φ.dependsOnVar_digitPoint
  have left : ⟪w, red (ζ k V ∔ ζ f T)⟫ = ⟪red (ζ k V), red (ζ k' V)⟫ + profileInner f f := by
    rw [central.inner_red_coneAdd hT known known (under le_rfl), inner_comm,
      central.inner_red_coneAdd_eq hT known known]
  have right : ⟪w, red (ζ k T ∔ ζ f V)⟫ = ⟪w, red (ζ k T)⟫ + profileInner k' f := by
    simp only [w, coneAdd_comm _ (ζ f T)]
    exact central.inner_red_coneAdd (hV.of_independent fresh.symm) known known (under le')
  have right' : ⟪w, red (ζ k T)⟫ = ⟪red (ζ k T), red (ζ k' V)⟫ + profileInner k f := by
    rw [inner_comm]
    simpa using central.inner_red_coneAdd hT known (.zero _) (under le)
  have rearranged : profileInner k' f + profileInner k f ≤ profileInner f f + ⟪ζ k V, ζ k' V⟫ := by
    rw [(covers le le').inner_digitPoint_eq_profileInner hV, profileInner_comm k']
    exact profileInner_add_profileInner_le (covers le le_rfl).right.isCompactlySupported le le'
  have copy : σ • ζ k V = ζ k T := A.smul_digitPoint ..
  have excess : ⟪red (ζ k V), red (ζ k' V)⟫ - ⟪ζ k V, ζ k' V⟫ ≤ ⟪red (ζ k T), red (ζ k' V)⟫ := by
    linarith only [exchange, left, right, right', rearranged]
  exact Φ.preservesInner_of_le_inner_smul known known fresh (by rwa [copy]) null

omit hV in
theorem isCentral : Φ.IsCentral (Φ.p ^ M.card) (θ M) (𝐮 M) := by
  induction M using Multiset.strongInductionOn generalizing g g' with | _ M ih =>
  refine ⟨φ.isWindowSum_periodDigits ht M, _, t, φ.weightedDigits_add ht h.add_eq, fun {V} hV => ?_⟩
  obtain rfl | ⟨i, M, rfl⟩ : M = 0 ∨ ∃ i M', M = i ::ₘ M' := M.empty_or_exists_mem.imp_right
    fun ⟨i, mem⟩ => ⟨i, Multiset.exists_cons_of_mem mem⟩
  · simp [ResiduePoint.PreservesInner, Φ.digitPoint_zero]
  have lt {K} (le : K ≤ M) : K < i ::ₘ M := le.trans_lt (M.lt_cons_self i)
  let u := 𝐍 M g
  let v := 𝐍 M g'
  set u' := 𝐍 (i ::ₘ M) g
  set v' := 𝐍 (i ::ₘ M) g'
  have left : Φ.PreservesInner (ζ u' V) (ζ v V) :=
    h.preservesInner_of_isCentral hV (ih M (lt le_rfl) h) fun K le => ih K (lt le) h.symm
  have right : Φ.PreservesInner (ζ v' V) (ζ u V) :=
    h.symm.preservesInner_of_isCentral hV (ih M (lt le_rfl) h.symm) fun K le => ih K (lt le) h
  have both : Φ.PreservesInner (ζ (v + u') V) (ζ (u + v') V) := h.preservesInner_add_cons hV
  have old := φ.eqOneOnSupport_weightedDigits ht (M.le_cons_self i)
  have new := φ.eqOneOnSupport_weightedDigits ht (le_refl (i ::ₘ M))
  have covers : HasWindowModulus Φ.p _ (v + u' + (u + v')) :=
    ⟨_, φ.isWindowSum_periodDigits ht _, ((old g').add (new g)).add ((old g).add (new g'))⟩
  have product {e e'} (le : e ≤ v + u') (le' : e' ≤ u + v') : ⟪ζ e V, ζ e' V⟫ = profileInner e e' :=
    (covers.of_le (add_le_add le le')).inner_digitPoint_eq_profileInner hV
  let rest := ⟪ζ v V, ζ u V⟫ + ⟪ζ v V, ζ v' V⟫ + ⟪ζ u' V, ζ u V⟫
  refine le_of_add_le_add_left (a := rest) ?_
  calc rest + ⟪red (ζ u' V), red (ζ v' V)⟫
    _ ≤ ⟪red (ζ v V) ∔ red (ζ u' V), red (ζ u V) ∔ red (ζ v' V)⟫ := by
        grw [← le_inner_coneAdd_coneAdd, ← Φ.inner_le_inner_red (ζ v V),
          ← Φ.inner_le_inner_red (ζ v V), ← Φ.inner_le_inner_red _ (ζ u V), add_assoc]
    _ = profileInner (v + u') (u + v') := by
        rw [← left.symm.red_coneAdd, ← right.symm.red_coneAdd,
          ← covers.left_of_add.digitPoint_add hV, ← covers.right.digitPoint_add hV,
          both.inner_red_eq, product le_rfl le_rfl]
    _ = rest + ⟪ζ u' V, ζ v' V⟫ := by
        have compact := covers.left_of_add
        simp [rest, product, profileInner_add_left compact.isCompactlySupported, add_assoc,
          profileInner_add_right compact.left_of_add.isCompactlySupported,
          profileInner_add_right compact.right.isCompactlySupported]

end HasDigitExchange

local notation "Central" γ:max =>
  IsCentral Φ (Φ.p ^ M.card) (Frobenius.periodDigits φ ht M) (Frobenius.weightedDigits φ ht M γ)

theorem IsCentral.of_add_eq {s : ℝ≥0} (h : Central g) (sum : g + g' = s • 1) : Central g' :=
  ⟨h.isWindowSum, 𝐮 M, s, φ.weightedDigits_add ht ((add_comm ..).trans sum),
    fun hV => h.preservesInner hV (φ.eqOneOnSupport_weightedDigits ht le_rfl g')⟩

open MeasureTheory in
theorem IsCentral.of_tendsto {δ : ℕ → κ → Profile} {s : ℝ≥0} (h : ∀ n, Central (δ n))
    (le : ∀ n, δ n ≤ s • 1) (le' : γ ≤ s • 1)
    (lim : ∀ᵐ μ, ∀ k, Tendsto (δ · k μ) atTop (𝓝 (γ k μ))) : Central γ := by
  let rest (k) := s • 1 - γ k
  have sum : γ + rest = s • 1 :=
    funext fun k => Profile.ext fun μ => add_tsub_cancel_of_le (le' k μ)
  have fills := φ.isWindowSum_periodDigits ht M
  refine ⟨fills, 𝐍 M rest, s, φ.weightedDigits_add ht sum, fun {V} hV => ?_⟩
  have kroneckerWithIdentity (i : ℕ) :
      ∀ᵐ μ, ∀ k, Tendsto (δ · k (μ / Φ.p ^ i)) atTop (𝓝 (γ k (μ / Φ.p ^ i))) := by
    have scaling :=
      Measure.quasiMeasurePreserving_smul (volume (α := ℝ)) (inv_ne_zero (φ.pow_pos i).ne')
    simpa only [smul_eq_mul, inv_mul_eq_div] using scaling.ae lim
  have covers : HasWindowModulus Φ.p _ (𝐍 M (s • 1)) :=
    ⟨_, fills, φ.eqOneOnSupport_weightedDigits ht le_rfl _⟩
  have limit : Tendsto (fun n => ζ (𝐍 M (δ n)) V) atTop (𝓝 (ζ (𝐍 M γ) V)) :=
    A.tendsto_digitPoint covers.isCompactlySupported
      (φ.weightedDigits_mono ht le_rfl <| le ·) (φ.weightedDigits_mono ht le_rfl le')
      ((ae_all_iff.2 kroneckerWithIdentity).mono fun μ lim k j => (lim ..).mul_const _)
  have continuous : Continuous (Φ.red (X := A)) :=
    (LipschitzWith.mk_one Φ.isNormPreservingContraction.dist_le).continuous
  exact le_of_tendsto_of_tendsto' (((continuous.tendsto _).comp limit).coneInner tendsto_const_nhds)
    (limit.coneInner tendsto_const_nhds) fun n =>
      ((h n).preservesInner hV (φ.eqOneOnSupport_weightedDigits ht le_rfl rest)).symm

theorem IsFrobenius.isCentral_onArc (hφ : Φ.IsFrobenius φ) (k₀ : κ) (l l' : ℝ) :
    Central (Pi.single k₀ (.onArc 1 l l')) := by
  have measurable (β k) :
      MeasurableSet {μ : ℝ | k = k₀ ∧ β < μ} := .inter (.const _) measurableSet_Ioi
  let ray (β k) := Profile.indicator (.const t) _ (measurable β k)
  let rest (β k) := Profile.indicator (.const t) _ (measurable β k).compl
  have transversal (β) : Φ.HasDigitExchange φ ht (ray β) (rest β) :=
    hφ.hasDigitExchange (k₀ := k₀) (β := β)
      (by ext; simp [ray, rest, Set.indicator_self_add_compl_apply])
      (fun _ _ => Set.mem_of_indicator_ne_zero) (by simp +contextual [rest])
  have sum : ray (max l l') + rest l + t • Pi.single k₀ (.onArc 1 l l') = t • 1 := by
    ext k μ
    by_cases sheet : k = k₀ <;> by_cases lower : l < μ <;> by_cases upper : l' < μ <;>
      simp [ray, rest, ← not_lt, sheet, lower, upper]
  have outside : Central (ray (max l l') + rest l) := by
    simpa only [map_add] using (transversal _).isCentral.add (transversal _).symm.isCentral
  simpa [NNReal.coe_ne_zero.1 ht.ne'] using (outside.of_add_eq sum).smul t⁻¹

omit ht t in
theorem IsFrobenius.isCentral_weightedDigits (hφ : Φ.IsFrobenius φ) {t : ℝ} (ht : 0 < t) (M γ) :
    Φ.IsCentral (Φ.p ^ M.card) (φ.periodDigits ht M) (φ.weightedDigits ht M γ) := by
  lift t to ℝ≥0 using ht.le
  rw [← Finset.univ_sum_single γ, map_sum]
  refine Finset.sum_induction _ _ (fun _ _ h h' => h.add h')
    (by simpa using (φ.isWindowSum_periodDigits ht M).isCentral.smul 0) fun k₀ _ => ?_
  obtain ⟨s, bounded⟩ := (γ k₀).exists_upper_bound
  refine Profile.induction_on_Ioc
    (P := fun δ => Φ.IsCentral _ (φ.periodDigits ht M) (φ.weightedDigits ht M (Pi.single k₀ δ)))
    (fun _ _ h h' => ?add) (fun c _ h => ?smul) (hφ.isCentral_onArc k₀) bounded
    fun δ h le lim => ?limit
  case add => simpa [Pi.single_add] using h.add h'
  case smul => simpa [Pi.single_smul] using h.smul c
  have below {δ : Profile} (le : ∀ μ, δ μ ≤ s) : Pi.single k₀ δ ≤ s • (1 : κ → Profile) :=
    fun k μ => by by_cases sheet : k = k₀ <;> simp [sheet, le]
  refine .of_tendsto h (below <| le ·) (below bounded) (lim.mono fun μ lim k => ?_)
  by_cases sheet : k = k₀ <;> simp [sheet, lim]

end LocalFrame

end FiltrationCone
