import Gln.GaussianModel.AbcAndZeta.Zeta.FixedPrime.Orbits
later_mathlib

open Function Discrete CatZeroCone EuclideanCone NumberField ModP DigitProfile Module LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone.LocalFrame

open ResiduePoint

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Λ κ : Type} [CommRing Λ]
  [Fintype κ] [DecidableEq κ] {Φ : LocalFrame X Λ κ κ} {n r : ℕ} {s : ℝ≥0} {t : ℝ}
  {a b : κ → DigitProfile} {V : SampleSpace → Λ}

local notation "ζ" => SplittingHoms.digitPoint (toSplittingHoms Φ) X

local notation "β(" y ", " x ")" => Φ.pairing.pair y x

local infix:50 " ∼ " => Φ.pairing.SamePairing

variable {φ : Frobenius κ Φ.p} (ht : 0 < t) {K K' M : Multiset ℕ} {γ δ : κ → Profile}

local notation "𝐍" => φ.weightedDigits ht

omit [Fintype κ] [DecidableEq κ] in
theorem hasWindowModulus_of_periodDigits (le : M.card ≤ n)
    (under : EqOneOnSupport (φ.periodDigits ht M) a) : HasWindowModulus Φ.p (Φ.p ^ n) a :=
  let ⟨θ, fills, above⟩ :=
    (φ.isIndicatorSum_periodCount ht).hasWindowModulus Φ.prime.out le
  ⟨θ, fills, fun k j μ ne => above k j μ ((under k j μ ne).trans_ne one_ne_zero)⟩

theorem digitPoint_weightedDigits_boxRep (card_eq : K.card = r)
    {E : SampleSpace → κ → ZMod (Φ.p ^ r)}
    (hE : Uniform E) : ζ (𝐍 K (s • 1)) (boxRep Φ.basis ∘ E) = s • info X E := by
  subst card_eq
  rw [map_smul, φ.weightedDigits_one, Φ.digitPoint_smul,
    (φ.isWindowSum_periodDigits ht K).digitPoint_eq_info _ hE]

namespace IsFrobenius

variable (h : Φ.IsFrobenius φ)
include h

theorem isDroppable_add (hb : Φ.IsPairingNonincreasing (Φ.p ^ n) b) (le : M.card ≤ n)
    (under : EqOneOnSupport (φ.periodDigits ht M) b) : Φ.IsPairingNonincreasing (Φ.p ^ n) (b + 𝐍 M γ) :=
  have central := h.isCentral_weightedDigits ht M γ
  hb.add central (pow_dvd_pow _ le) under
    (hasWindowModulus_of_periodDigits ht le (under.add central.eqOneOnSupport))

theorem isDroppable (le : M.card ≤ n) : Φ.IsPairingNonincreasing (Φ.p ^ n) (𝐍 M γ) := by
  have under : EqOneOnSupport (φ.periodDigits ht M) (0 : κ → _) := by simp [EqOneOnSupport]
  simpa using h.isDroppable_add ht (.zero (hasWindowModulus_of_periodDigits ht le under)) le under

theorem samePairing_add_smul_cons {i T} (small : ∀ k j, ∀ μ > 0, 𝐍 (i ::ₘ M) γ k j μ ≤ μ)
    (hV : UniformMod Φ.basis (Φ.p ^ (i ::ₘ M).card) V) (hT : IsLocal T)
    (periodic : ∀ {Y}, UniformMod Φ.basis (Φ.p ^ M.card) Y →
      ζ (𝐍 M γ) Y ∼ ζ (𝐍 M γ) (Y + Φ.p ^ M.card • T)) :
    ζ (𝐍 (i ::ₘ M) γ) V ∼ ζ (𝐍 (i ::ₘ M) γ) (V + Φ.p ^ (i ::ₘ M).card • T) := by
  set a := 𝐍 (i ::ₘ M) γ
  set b := 𝐍 M γ
  set V' := V + Φ.p ^ (i ::ₘ M).card • T
  have step : AddsDigitOn a b (period Φ.p t i) := by
    simpa using φ.addsDigitOn_weightedDigits small 0
  have covers : HasWindowModulus Φ.p _ a := (h.isDroppable ht le_rfl).hasWindowModulus
  obtain ⟨Y, hY, fresh⟩ := hV.exists_independent (hV.isLocal.prodMk hT)
  let Y' := Y + Φ.p ^ M.card • T
  let G := V - Φ.p • Y
  have G_eq : V' - Φ.p • Y' = G := by
    simp only [V', Y', G, Multiset.card_cons, pow_succ]
    module
  have on_V := factorsThrough_pair_left V T
  have on_T := factorsThrough_pair_right V T
  have on_V' : V'.FactorsThrough (pair V T) := fun _ _ eq => by simp [V', on_V eq, on_T eq]
  have hY' : UniformMod Φ.basis _ Y' (pair V T) := hY.add (on_T.comp_left _)
  have dvd : Φ.p ^ M.card ∣ Φ.p ^ (i ::ₘ M).card := pow_dvd_pow _ (by simp)
  have same : ζ b Y ∼ ζ b Y' := periodic (hY.unconditional.mono dvd .rfl)
  have hG : UniformMod Φ.basis _ G Y :=
    (hV.of_independent fresh.of_pair_left.symm).sub (.comp_left .rfl _)
  have apart : ⟪Φ.red (ζ a G), Φ.red (ζ b Y)⟫ = 0 := by
    simpa [inner_comm] using (h.isCentral_weightedDigits ht _ γ).inner_red_coneAdd_eq hG (.zero _)
      Φ.dependsOnVar_digitPoint
  have kept {U} (hU : IsLocal U) (same : ζ b Y ∼ ζ b U) : Φ.PreservesInner (ζ a G) (ζ b U) := by
    grw [PreservesInner, ← same.red_eq, apart]
    exact covers.inner_digitPoint_nonneg hG (Φ.isFinitelySupported_digitPoint hU)
  have exchange : ζ a G ∔ ζ b Y ∼ ζ a G ∔ ζ b Y' := by
    simpa only [coneAdd_comm (ζ a G)] using
      same.coneAdd (kept hY.isLocal fun _ => rfl).symm (kept hY'.isLocal same).symm
  have shear {W U y} [IsCentered y] (hW : UniformMod Φ.basis _ W)
      (on_W : W.FactorsThrough (pair V T))
      (hU : UniformMod Φ.basis _ U (pair V T)) (hy : DependsOnVar y (pair V T)) :=
    calc β(y, ζ a W) = β(y, ζ a W ∔ ζ b U) := ((h.isCentral_weightedDigits ht M γ).pairing_coneAdd
          (hU.mono dvd .rfl) _ (Φ.dependsOnVar_digitPoint.mono on_W) hy).symm
      _ = β(y, ζ a (W - Φ.p • U) ∔ ζ b U) :=
        (covers.samePairing_shear (mul_pos (φ.pow_pos i) ht) step (hW.prodMk hU on_W) y).symm
  have equal {W} (on_W : W.FactorsThrough (pair V T)) : β(ζ a W, ζ a V) = β(ζ a W, ζ a V') := by
    have hy : DependsOnVar (ζ a W) (pair V T) := Φ.dependsOnVar_digitPoint.mono on_W
    rw [shear hV on_V hY hy, shear (hV.add_smul_self hT) on_V' hY' hy, G_eq, exchange]
  have full (x : X) : ‖x‖ ^ 2 ≤ β(x, x) := by grw [← Φ.pairing.inner_le_pairing, inner_self]
  exact Φ.pairing.samePairing_of_norm_sq_le ((full _).trans_eq (equal on_V))
    ((full _).trans_eq (equal on_V').symm)

theorem samePairing_add_smul (small : ∀ k j, ∀ μ > 0, 𝐍 M γ k j μ ≤ μ)
    (hV : UniformMod Φ.basis (Φ.p ^ M.card) V) {T} (hT : IsLocal T) :
    ζ (𝐍 M γ) V ∼ ζ (𝐍 M γ) (V + Φ.p ^ M.card • T) := by
  induction M using Multiset.induction generalizing V with
  | empty => simp [LocalPairing.SamePairing, Φ.digitPoint_zero]
  | cons i M ih =>
    exact h.samePairing_add_smul_cons ht small hV hT <| ih fun k j μ pos => (small k j μ pos).trans'
      (φ.weightedDigits_mono ht (M.le_cons_self i) le_rfl k j μ)

theorem samePairing_boxRep (small : ∀ k j, ∀ μ > 0, 𝐍 M γ k j μ ≤ μ)
    (card_eq : M.card = r) (hV : UniformMod Φ.basis (Φ.p ^ r) V) :
    ζ (𝐍 M γ) V ∼ ζ (𝐍 M γ) (boxRep Φ.basis ∘ coordMod Φ.basis (Φ.p ^ r) ∘ V) := fun y => by
  subst card_eq
  rw [h.samePairing_add_smul ht small (uniformMod_boxRep _ hV.uniform hV.independent)
    (hV.isLocal.comp (boxDiv Φ.basis _)) y, boxRep_add_smul_boxDiv_comp]

local notation "𝐳" K:max γ:max => ζ (𝐍 K γ) V

theorem samePairing_add_const (hK : K.card = r) (hK' : K'.card = r)
    (hV : UniformMod Φ.basis (Φ.p ^ r) V) (small : ∀ k, ∀ μ > t, (γ + s • 1) k μ ≤ μ)
    (same : 𝐳 K γ ∼ 𝐳 K' γ) : 𝐳 K (γ + s • 1) ∼ 𝐳 K' (γ + s • 1) := by
  let A := boxRep Φ.basis ∘ coordMod Φ.basis (Φ.p ^ r) ∘ V
  let z := s • info X (coordMod Φ.basis (Φ.p ^ r) ∘ V)
  have hA : UniformMod Φ.basis _ A _ := uniformMod_boxRep _ hV.uniform hV.independent
  have box {K δ} (hK : K.card = r) (small : ∀ k, ∀ μ > t, δ k μ ≤ μ) : 𝐳 K δ ∼ ζ (𝐍 K δ) A :=
    h.samePairing_boxRep ht (φ.weightedDigits_le small) hK hV
  have constant {K} (hK : K.card = r) : ζ (𝐍 K (s • 1)) A = z :=
    digitPoint_weightedDigits_boxRep ht hK hV.uniform
  have kept {K} (hK : K.card = r) : Φ.PreservesInner (ζ (𝐍 K γ) A) z := by
    rw [← constant hK]
    exact (h.isCentral_weightedDigits ht K _).preservesInner (by rwa [hK])
      (φ.eqOneOnSupport_weightedDigits ht le_rfl γ)
  have sum {K} (hK : K.card = r) : ζ (𝐍 K (γ + s • 1)) A = ζ (𝐍 K γ) A ∔ z := by
    have covers := (h.isDroppable ht (γ := γ + s • 1) hK.le).hasWindowModulus
    rw [map_add] at covers ⊢
    rw [covers.digitPoint_add hA, constant hK]
  have lower (k μ) (lt : μ > t) : γ k μ ≤ μ := (small k μ lt).trans' (by simp)
  have before : ζ (𝐍 K γ) A ∼ ζ (𝐍 K' γ) A := fun y => by
    rw [← box hK lower y, same y, box hK' lower y]
  intro y
  calc β(y, 𝐳 K (γ + s • 1)) = β(y, ζ (𝐍 K γ) A ∔ z) := by rw [box hK small, sum hK]
    _ = β(y, ζ (𝐍 K' γ) A ∔ z) := before.coneAdd (kept hK) (kept hK') y
    _ = _ := by rw [box hK' small, sum hK']

variable (le : K ≤ M) (le' : K' ≤ M) (hV : UniformMod Φ.basis (Φ.p ^ M.card) V)
include le le' hV

theorem norm_sq_le_pairing_of_add (same : 𝐳 K (γ + δ) ∼ 𝐳 K' (γ + δ)) :
    ‖𝐳 K γ‖ ^ 2 ≤ β(𝐳 K γ, 𝐳 K' γ) := by
  set a := 𝐍 K γ
  let u := 𝐍 M δ
  let pairs (e) := β(ζ a V, ζ e V)
  have central : Φ.IsCentral _ _ u := h.isCentral_weightedDigits ht M δ
  have under {K M} (le : K ≤ M) (e) := φ.eqOneOnSupport_weightedDigits ht le e
  have covers : HasWindowModulus Φ.p _ (a + 𝐍 K (γ + δ)) :=
    ⟨_, central.isWindowSum, (under le _).add (under le _)⟩
  have compact := covers.left_of_add.isCompactlySupported
  have seen : profileInner a u ≤ profileInner a (𝐍 K δ) :=
    profileInner_le_profileInner_of_le_on_support compact fun k j μ ne => by
      simp [u, φ.weightedDigits_apply, under le γ k j μ ne, under le_rfl γ k j μ ne]
  have raised : 𝐍 K' (γ + δ) ≤ 𝐍 K' γ + u := by
    grw [map_add, φ.weightedDigits_mono ht le' (le_refl δ)]
  refine le_of_add_le_add_right (a := profileInner a u) ?_
  calc ‖ζ a V‖ ^ 2 + profileInner a u ≤ profileInner a (𝐍 K (γ + δ)) := by
        grw [SplittingHoms.digitPoint, (covers.left_of_add.hasFullNorm_hom hV).norm_sq_eq, seen,
          map_add, profileInner_add_right compact]
    _ ≤ pairs (𝐍 K (γ + δ)) := by
        grw [← covers.inner_digitPoint_eq_profileInner (X := X) hV, Φ.pairing.inner_le_pairing]
    _ = pairs (𝐍 K' (γ + δ)) := same _
    _ ≤ pairs (𝐍 K' γ + u) := (h.isDroppable ht (Multiset.card_le_card le')).pairing_mono _
        ⟨_, central.isWindowSum, (under le' _).add central.eqOneOnSupport⟩ raised hV
        (Φ.isFinitelySupported_digitPoint hV.isLocal)
    _ = pairs (𝐍 K' γ) + profileInner a u := by
        simpa using central.pairing_add hV Φ.pairing (.zero _) (.zero _) (under le' γ) (under le γ)

theorem samePairing_of_add (same : 𝐳 K (γ + δ) ∼ 𝐳 K' (γ + δ)) : 𝐳 K γ ∼ 𝐳 K' γ :=
  Φ.pairing.samePairing_of_norm_sq_le (h.norm_sq_le_pairing_of_add ht le le' hV same)
    (h.norm_sq_le_pairing_of_add ht le' le hV same.symm)

theorem samePairing_weightedDigits (card_eq : K'.card = K.card) (small : ∀ k, ∀ μ > t, γ k μ ≤ μ) :
    𝐳 K γ ∼ 𝐳 K' γ := by
  let c : ℝ≥0 := ⟨t, ht.le⟩
  obtain ⟨d, bounded⟩ : ∃ d : ℕ, ∀ k μ, γ k μ ≤ d • c := by
    obtain ⟨C, bounded⟩ := Profile.exists_uniform_bound_of_finite γ
    exact (Archimedean.arch C (y := c) ht).imp fun _ le k μ => (bounded k μ).trans le
  induction d generalizing γ with
  | zero =>
    obtain rfl : γ = 0 := by ext; simp_all
    simp [LocalPairing.SamePairing]
  | succ d ih =>
    have lower : 𝐳 K (γ - c • 1) ∼ 𝐳 K' (γ - c • 1) :=
      ih (fun k μ lt => (small k μ lt).trans' (by simp)) (by simpa [add_one_mul] using bounded)
    have max_le (k μ) (lt : μ > t) : (γ - c • 1 + c • 1) k μ ≤ μ := by
      simpa [tsub_add_eq_max] using ⟨small k μ lt, lt.le⟩
    have upper : 𝐳 K (γ - c • 1 + c • 1) ∼ 𝐳 K' (γ - c • 1 + c • 1) :=
      h.samePairing_add_const ht rfl
      card_eq (hV.mono (pow_dvd_pow _ (Multiset.card_le_card le)) .rfl) max_le lower
    have max_eq : γ - c • 1 + c • 1 = γ + (c • 1 - γ) := by
      ext k μ : 2
      simp [tsub_add_eq_max, add_tsub_eq_max]
    exact h.samePairing_of_add ht le le' hV (by rwa [← max_eq])

end IsFrobenius

end FiltrationCone.LocalFrame
