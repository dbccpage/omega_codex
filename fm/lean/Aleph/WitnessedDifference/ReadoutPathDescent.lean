import WitnessedDifference.WitnessedIdentityGroupoid
import Aleph.«1.2.0.0.41.ReportDescent»

/-!
# ReadoutPathDescent: heterogeneous carrier-crossing transport, quotient descent, and finite orbit-report descent (DER-14301, OWE-29)

Layer: formal distinction with a bridge to the finite report-descent criterion of `DER-13002`.
Nothing here is a physical claim or performed witnessing.

Context (`OWE-29` and `DER-13002`). `DER-130` and `DER-131` embed flat single-carrier families into
`HFamily`, leaving readout transport across genuinely distinct carrier types (`OWE-29`,
`heterogeneous_crossing_carrier_terms`) as a separate obligation. Separately, `DER-13002`
(`OmegaCodex.Reasoning.ReportDescent`) characterizes when a finite readout `a : Fin n → Int`
descends through a report `q : Fin n → K` (`[DecidableEq K]`) via `Descends q a ↔ FibreConstant q a`.

Main results in this module:
1. **Heterogeneous readout and `NonZeroPair` transport (`OWE-29`):** Along any `K : WPath A B`
   between presentations `A, B : Pres` with arbitrary carrier types `A.X, B.X` and readout types
   `A.R, B.R`, carrier readouts (`transportCarrierReadout`), difference-symbol readouts
   (`transportResReadout`), and admissible-pair readouts (`transportPairReadout`) transport
   functorially over `idPath`, `compPath`, and `invPath` and are invariant across `WPath2`.
   An explicit `Bool`-to-`Fin 2` crossing path `boolToFin2Path` transports readouts and admissible
   pairs across distinct carrier types without host type-equality casts.
2. **Presentation-level descent to `PresClass`:** A valuation `F : Pres → Val` factors uniquely
   through `PresClass` (`FactorsThroughPresClass F`) if and only if `F` is invariant along every
   witnessed 1-path `WPath A B` (`factorsThroughPresClass_iff_pathInvariant`).
3. **Finite self-path invariance iff `ReportDescent.Descends` (`DER-13002` bridge):** For any
   finite presentation `P : DiffObs (Fin n) R`, integer carrier readout `a : Fin n → Int`, and
   orbit report `q : Fin n → K` (`[DecidableEq K]`) satisfying
   `q x = q y ↔ ∃ G : PresIso P P, G.car.fwd x = y`, invariance of `a` along all self-paths of
   `P` holds if and only if `OmegaCodex.Reasoning.ReportDescent.Descends q a`
   (`selfPathInvariant_iff_reportDescends`, citing `descends_iff_fibre_constant`), illustrated by
   concrete descending and non-descending readouts on two-element `xor`.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.ReadoutPathDescent

open WitnessedDifference.FamilyClosureNaturality
  (DiffObs ZeroRel NonZeroPair Bij PresIso mapPair_refl mapPair_trans
   mapPair_symm_left mapPair_symm_right)
open WitnessedDifference.PresentationIdentity
  (Pres Iso PresClass identify_iff_iso readingOn reading_factors reading_factor_unique xorObs)
open WitnessedDifference.WitnessedIdentityGroupoid
  (WPath idPath invPath compPath WPath2 bwd_car_htpy bwd_res_htpy eq_of_wpath2
   xorPres xorNegPath)
open OmegaCodex.Reasoning.ReportDescent
  (Descends FibreConstant descends_iff_fibre_constant)

/-! ## 1. Heterogeneous readout and `NonZeroPair` transport across `WPath A B` (`OWE-29`) -/

/-- Pushforward of a carrier readout `a : A.X → Val` along `K : WPath A B` across potentially
distinct carrier types `A.X` and `B.X`. -/
def transportCarrierReadout {A B : Pres} {Val : Type}
    (K : WPath A B) (a : A.X → Val) : B.X → Val :=
  fun y => a (K.car.bwd y)

/-- Pullback of a target carrier readout `b : B.X → Val` along `K : WPath A B`. -/
def pullbackCarrierReadout {A B : Pres} {Val : Type}
    (K : WPath A B) (b : B.X → Val) : A.X → Val :=
  fun x => b (K.car.fwd x)

/-- Pushforward of a difference-symbol readout `f : A.R → Val` along `K : WPath A B`. -/
def transportResReadout {A B : Pres} {Val : Type}
    (K : WPath A B) (f : A.R → Val) : B.R → Val :=
  fun s => f (K.res.bwd s)

/-- Pushforward of an admissible-pair readout `g : NonZeroPair A.obs → Val` along `K : WPath A B`. -/
def transportPairReadout {A B : Pres} {Val : Type}
    (K : WPath A B) (g : NonZeroPair A.obs → Val) : NonZeroPair B.obs → Val :=
  fun v => g ((invPath K).mapPair v)

theorem transportCarrier_id {A : Pres} {Val : Type} (a : A.X → Val) :
    transportCarrierReadout (idPath A) a = a :=
  rfl

theorem transportCarrier_comp {A B C : Pres} {Val : Type}
    (K : WPath A B) (L : WPath B C) (a : A.X → Val) :
    transportCarrierReadout (compPath K L) a =
      transportCarrierReadout L (transportCarrierReadout K a) :=
  rfl

theorem transportCarrier_inv_left {A B : Pres} {Val : Type}
    (K : WPath A B) (a : A.X → Val) :
    transportCarrierReadout (invPath K) (transportCarrierReadout K a) = a := by
  funext x
  exact congrArg a (K.car.bwd_fwd x)

theorem transportCarrier_inv_right {A B : Pres} {Val : Type}
    (K : WPath A B) (b : B.X → Val) :
    transportCarrierReadout K (transportCarrierReadout (invPath K) b) = b := by
  funext y
  exact congrArg b (K.car.fwd_bwd y)

theorem transportCarrier_apply_fwd {A B : Pres} {Val : Type}
    (K : WPath A B) (a : A.X → Val) (x : A.X) :
    transportCarrierReadout K a (K.car.fwd x) = a x :=
  congrArg a (K.car.bwd_fwd x)

theorem pullbackCarrier_eq_transport_inv {A B : Pres} {Val : Type}
    (K : WPath A B) (b : B.X → Val) :
    pullbackCarrierReadout K b = transportCarrierReadout (invPath K) b :=
  rfl

theorem transportCarrier_wpath2 {A B : Pres} {Val : Type}
    {K L : WPath A B} (α : WPath2 K L) (a : A.X → Val) :
    transportCarrierReadout K a = transportCarrierReadout L a := by
  funext y
  exact congrArg a (bwd_car_htpy α y)

theorem transportRes_id {A : Pres} {Val : Type} (f : A.R → Val) :
    transportResReadout (idPath A) f = f :=
  rfl

theorem transportRes_comp {A B C : Pres} {Val : Type}
    (K : WPath A B) (L : WPath B C) (f : A.R → Val) :
    transportResReadout (compPath K L) f =
      transportResReadout L (transportResReadout K f) :=
  rfl

theorem transportRes_inv_left {A B : Pres} {Val : Type}
    (K : WPath A B) (f : A.R → Val) :
    transportResReadout (invPath K) (transportResReadout K f) = f := by
  funext r
  exact congrArg f (K.res.bwd_fwd r)

theorem transportRes_wpath2 {A B : Pres} {Val : Type}
    {K L : WPath A B} (α : WPath2 K L) (f : A.R → Val) :
    transportResReadout K f = transportResReadout L f := by
  funext s
  exact congrArg f (bwd_res_htpy α s)

theorem transportPair_id {A : Pres} {Val : Type} (g : NonZeroPair A.obs → Val) :
    transportPairReadout (idPath A) g = g := by
  funext u
  exact congrArg g (mapPair_refl A.obs u)

theorem transportPair_comp {A B C : Pres} {Val : Type}
    (K : WPath A B) (L : WPath B C) (g : NonZeroPair A.obs → Val) :
    transportPairReadout (compPath K L) g =
      transportPairReadout L (transportPairReadout K g) := by
  funext w
  show g (((K.trans L).symm).mapPair w) = g (K.symm.mapPair (L.symm.mapPair w))
  have hsymm : (K.trans L).symm = L.symm.trans K.symm :=
    WitnessedDifference.PresentationIdentity.PresIso.ext rfl rfl
  rw [hsymm, mapPair_trans]

theorem transportPair_inv_left {A B : Pres} {Val : Type}
    (K : WPath A B) (g : NonZeroPair A.obs → Val) :
    transportPairReadout (invPath K) (transportPairReadout K g) = g := by
  funext u
  show g (K.symm.mapPair (K.symm.symm.mapPair u)) = g u
  rw [WitnessedDifference.PresentationIdentity.PresIso.symm_symm, mapPair_symm_left]

theorem transportPair_inv_right {A B : Pres} {Val : Type}
    (K : WPath A B) (h : NonZeroPair B.obs → Val) :
    transportPairReadout K (transportPairReadout (invPath K) h) = h := by
  funext v
  show h (K.symm.symm.mapPair (K.symm.mapPair v)) = h v
  rw [WitnessedDifference.PresentationIdentity.PresIso.symm_symm, mapPair_symm_right]

theorem transportPair_apply_mapPair {A B : Pres} {Val : Type}
    (K : WPath A B) (g : NonZeroPair A.obs → Val) (u : NonZeroPair A.obs) :
    transportPairReadout K g (K.mapPair u) = g u :=
  congrArg g (mapPair_symm_left K u)

theorem transportPair_wpath2 {A B : Pres} {Val : Type}
    {K L : WPath A B} (α : WPath2 K L) (g : NonZeroPair A.obs → Val) :
    transportPairReadout K g = transportPairReadout L g := by
  rw [eq_of_wpath2 α]

/-! ## 2. Concrete heterogeneous `Bool`-to-`Fin 2` crossing witness (`OWE-29`) -/

/-- Two-element difference observer on `Fin 2` with readout `0` on the diagonal and `1` off it. -/
def fin2XorObs : DiffObs (Fin 2) (Fin 2) where
  delta i j := if i = j then 0 else 1
  Zero r := r = 0
  zero_refl i := if_pos rfl
  zero_symm {i j} h := by
    by_cases hij : i = j
    · subst hij; exact h
    · rw [if_neg hij] at h; exact absurd h (by decide)
  zero_trans {i j k} h1 h2 := by
    by_cases hij : i = j
    · subst hij; exact h2
    · rw [if_neg hij] at h1; exact absurd h1 (by decide)

/-- Bundled `Fin 2` presentation distinct in carrier and readout types from `xorPres` (`Bool`). -/
def fin2XorPres : Pres := ⟨Fin 2, Fin 2, fin2XorObs⟩

/-- Explicit two-sided bijection between `Bool` and `Fin 2`. -/
def boolFin2Bij : Bij Bool (Fin 2) where
  fwd := fun b => if b then 1 else 0
  bwd := fun i => decide (i.val = 1)
  fwd_bwd := by decide
  bwd_fwd := by decide

/-- Heterogeneous 1-path crossing from `xorPres` (`Bool`) to `fin2XorPres` (`Fin 2`). -/
def boolToFin2Path : WPath xorPres fin2XorPres :=
  show PresIso xorObs fin2XorObs from
  { car := boolFin2Bij
    res := boolFin2Bij
    delta_transport := fun t k => by cases t <;> cases k <;> rfl
    zero_transport := fun w => by
      cases w
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
      · exact ⟨fun h => Bool.noConfusion h, fun (h : (1 : Fin 2) = 0) => absurd h (by decide)⟩ }

/-- Parallel heterogeneous crossing obtained by precomposing carrier negation on `xorPres`. -/
def boolFlipToFin2Path : WPath xorPres fin2XorPres :=
  compPath xorNegPath boolToFin2Path

/-- Heterogeneous crossing transports readouts and `NonZeroPair` witnesses across `Bool` and
`Fin 2`: constant readouts agree along both parallel crossings while asymmetric readouts separate
them (`OWE-29`). -/
theorem heterogeneous_bool_fin2_crossing :
    transportCarrierReadout boolToFin2Path (fun _ : Bool => (7 : Int)) =
      transportCarrierReadout boolFlipToFin2Path (fun _ : Bool => (7 : Int)) ∧
    transportCarrierReadout boolToFin2Path (fun b : Bool => if b then (1 : Int) else 0) ⟨0, by decide⟩ ≠
      transportCarrierReadout boolFlipToFin2Path (fun b : Bool => if b then (1 : Int) else 0) ⟨0, by decide⟩ ∧
    (∀ u : NonZeroPair xorPres.obs,
      (invPath boolToFin2Path).mapPair (boolToFin2Path.mapPair u) = u) := by
  refine ⟨rfl, ?_, fun u => mapPair_symm_left boolToFin2Path u⟩
  decide

/-! ## 3. Presentation-level invariant descent to `PresClass` -/

/-- A valuation on bundled presentations is path-invariant when every `WPath A B` preserves it. -/
def PathInvariant {Val : Sort _} (F : Pres → Val) : Prop :=
  ∀ (A B : Pres) (_ : WPath A B), F A = F B

/-- Unique factorization of `F : Pres → Val` through the isomorphism quotient `PresClass`. -/
def FactorsThroughPresClass {Val : Sort _} (F : Pres → Val) : Prop :=
  ∃ Fbar : PresClass → Val,
    (∀ A : Pres, Fbar (PresClass.mk A) = F A) ∧
    (∀ G : PresClass → Val, (∀ A : Pres, G (PresClass.mk A) = F A) → G = Fbar)

/-- A presentation valuation factors uniquely through `PresClass` iff it is invariant along every
witnessed 1-path `WPath A B`. -/
theorem factorsThroughPresClass_iff_pathInvariant {Val : Sort _} (F : Pres → Val) :
    FactorsThroughPresClass F ↔ PathInvariant F := by
  constructor
  · rintro ⟨Fbar, hfac, _⟩ A B K
    have hIso : Iso A B := ⟨K⟩
    have hmk : PresClass.mk A = PresClass.mk B := (identify_iff_iso A B).mpr hIso
    rw [← hfac A, ← hfac B, hmk]
  · intro hinv
    have hf : ∀ A B : Pres, Iso A B → F A = F B := fun A B ⟨K⟩ => hinv A B K
    refine ⟨readingOn F hf, reading_factors F hf, ?_⟩
    intro G hG
    exact reading_factor_unique F hf G hG

/-! ## 4. Finite self-path invariance iff `ReportDescent.Descends` (`DER-13002`) -/

/-- A carrier readout `a : Fin n → Int` on `P : DiffObs (Fin n) R` is invariant along all
self-paths (automorphisms) of `P`. -/
def SelfPathInvariant {n : Nat} {R : Type} (P : DiffObs (Fin n) R) (a : Fin n → Int) : Prop :=
  ∀ (G : PresIso P P) (x : Fin n), a (G.car.fwd x) = a x

/-- `SelfPathInvariant P a` matches fixed-point invariance of `a` under `transportCarrierReadout`
along every loop in `WPath ⟨Fin n, R, P⟩ ⟨Fin n, R, P⟩`. -/
theorem selfPathInvariant_iff_transport_fixed {n : Nat} {R : Type}
    (P : DiffObs (Fin n) R) (a : Fin n → Int) :
    SelfPathInvariant P a ↔
      ∀ G : WPath ⟨Fin n, R, P⟩ ⟨Fin n, R, P⟩, transportCarrierReadout G a = a := by
  constructor
  · intro h G
    funext y
    exact h G.symm y
  · intro h G x
    have hsymm := congrFun (h G.symm) x
    exact hsymm

/-- A report `q : Fin n → K` is an orbit report for `P` when its fibres are the carrier orbits of
`PresIso P P`. -/
def IsOrbitReport {n : Nat} {R K : Type} (P : DiffObs (Fin n) R) (q : Fin n → K) : Prop :=
  ∀ x y : Fin n, q x = q y ↔ ∃ G : PresIso P P, G.car.fwd x = y

/-- Self-path invariance on `P` coincides with `FibreConstant q a` on any orbit report `q`. -/
theorem selfPathInvariant_iff_fibreConstant {n : Nat} {R K : Type}
    (P : DiffObs (Fin n) R) (q : Fin n → K) (hq : IsOrbitReport P q) (a : Fin n → Int) :
    SelfPathInvariant P a ↔ FibreConstant q a := by
  constructor
  · intro hinv x y hqxy
    obtain ⟨G, rfl⟩ := (hq x y).mp hqxy
    exact (hinv G x).symm
  · intro hfib G x
    have hsame : q x = q (G.car.fwd x) := (hq x (G.car.fwd x)).mpr ⟨G, rfl⟩
    exact (hfib x (G.car.fwd x) hsame).symm

/-- Bridge to `DER-13002`: for a finite presentation `P : DiffObs (Fin n) R` and orbit report
`q : Fin n → K` (`[DecidableEq K]`), self-path invariance of `a : Fin n → Int` holds iff
`OmegaCodex.Reasoning.ReportDescent.Descends q a`. -/
theorem selfPathInvariant_iff_reportDescends {n : Nat} {R K : Type} [DecidableEq K]
    (P : DiffObs (Fin n) R) (q : Fin n → K) (hq : IsOrbitReport P q) (a : Fin n → Int) :
    SelfPathInvariant P a ↔ Descends q a :=
  (selfPathInvariant_iff_fibreConstant P q hq a).trans (descends_iff_fibre_constant q a).symm

/-- Carrier-swapping automorphism on `fin2XorObs`. -/
def fin2NegIso : PresIso fin2XorObs fin2XorObs where
  car :=
    { fwd := fun i => if i.val = 0 then 1 else 0
      bwd := fun i => if i.val = 0 then 1 else 0
      fwd_bwd := by decide
      bwd_fwd := by decide }
  res := Bij.rfl' (Fin 2)
  delta_transport := by decide
  zero_transport _ := Iff.rfl

/-- Single-orbit report on `fin2XorObs` (`0` and `1` lie in one `Aut`-orbit via `fin2NegIso`). -/
def fin2XorOrbitReport : Fin 2 → Fin 1 := fun _ => 0

theorem fin2XorOrbitReport_isOrbitReport :
    IsOrbitReport fin2XorObs fin2XorOrbitReport := by
  intro x y
  constructor
  · intro _
    by_cases hxy : x = y
    · exact ⟨PresIso.refl fin2XorObs, hxy⟩
    · refine ⟨fin2NegIso, ?_⟩
      revert x y hxy
      decide
  · intro _
    exact Subsingleton.elim _ _

/-- Constant integer readout on `Fin 2`. -/
def fin2ConstReadout : Fin 2 → Int := fun _ => 5

/-- Asymmetric integer readout separating `0` and `1` on `Fin 2`. -/
def fin2AsymReadout : Fin 2 → Int := fun i => if i.val = 0 then 0 else 1

/-- Constant readout on `fin2XorObs` is self-path invariant and descends through the orbit report. -/
theorem fin2ConstReadout_invariant_and_descends :
    SelfPathInvariant fin2XorObs fin2ConstReadout ∧
    Descends fin2XorOrbitReport fin2ConstReadout := by
  have hinv : SelfPathInvariant fin2XorObs fin2ConstReadout := fun _ _ => rfl
  exact ⟨hinv,
    (selfPathInvariant_iff_reportDescends fin2XorObs fin2XorOrbitReport
      fin2XorOrbitReport_isOrbitReport fin2ConstReadout).mp hinv⟩

/-- Asymmetric readout on `fin2XorObs` is moved by `fin2NegIso` and fails `Descends`. -/
theorem fin2AsymReadout_not_invariant_and_not_descends :
    ¬ SelfPathInvariant fin2XorObs fin2AsymReadout ∧
    ¬ Descends fin2XorOrbitReport fin2AsymReadout := by
  have hnot : ¬ SelfPathInvariant fin2XorObs fin2AsymReadout := by
    intro hinv
    have h0 := hinv fin2NegIso ⟨0, by decide⟩
    exact absurd h0 (by decide)
  exact ⟨hnot,
    fun hd => hnot ((selfPathInvariant_iff_reportDescends fin2XorObs fin2XorOrbitReport
      fin2XorOrbitReport_isOrbitReport fin2AsymReadout).mpr hd)⟩

end WitnessedDifference.ReadoutPathDescent
