import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.PoincareSeries.OpenCellKirillov

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Pointwise

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction off)
open GeneralLinearForms.Steinberg.Base
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi wl)
open GeneralLinearForms.Arcs (intAt muAt)
namespace SeedP
variable {n r : ℕ}
variable {v v₀ v₁ : Pl ℚ}

instance instR1SpaceGvRat : R1Space (AdicGeneralLinear v n) := T2Space.r1Space
theorem cmp (n : ℕ) : AdelicAnalysis.AdelicGLComponentProperties ℚ n := adelicAnalysis_aux_three_holds ℚ n
theorem localComponent_continuous (v : Pl ℚ) : Continuous (gv v : G ℚ n → AdicGeneralLinear v n) := (cmp n).cont.2.2 v
@[simp] theorem infiniteComponent_finiteInclusion (x : AdicGeneralLinear v n) : glInfiniteComponent (finitePlaceEmbedding v x) = 1 := ((cmp n).jF v x).1
@[simp] theorem localComponent_finiteInclusion (x : AdicGeneralLinear v n) : gv v (finitePlaceEmbedding v x) = x := ((cmp n).jF v x).2.1
theorem localComponent_finiteInclusion_of_ne (h : v₀ ≠ v) (x : AdicGeneralLinear v n) : gv v₀ (finitePlaceEmbedding v x) = 1 := ((cmp n).jF v x).2.2 v₀ h
theorem off_j {T : Finset (Pl ℚ)} (h : v ∈ T) (x : AdicGeneralLinear v n) : off T (finitePlaceEmbedding v x) = 1 := off_on T subset_rfl (on_jFin T h x)
theorem off_one (v : Pl ℚ) (g : G ℚ n) : off {v} g * finitePlaceEmbedding v (gv v g) = g := (cmp n).ext _ _ (by simp [infiniteComponent_off]) fun w => by
  by_cases e : w = v
  · subst e; simp [localComponent_off]
  · simp [localComponent_off, e, localComponent_finiteInclusion_of_ne e]
theorem off_two (g : G ℚ n) : off {v₀} (off {v₁} g) = off {v₀, v₁} g := (cmp n).ext _ _ (by simp [infiniteComponent_off]) fun w => by
  by_cases e : w = v₀ <;> simp [localComponent_off, e]
theorem j_mul (x : AdicGeneralLinear v n) (y : G ℚ n) : finitePlaceEmbedding v x * y = y * finitePlaceEmbedding v ((gv v y)⁻¹ * x * gv v y) := (cmp n).ext _ _ (by simp) fun w => by
  by_cases e : w = v
  · subst e; simp [mul_assoc]
  · simp [localComponent_finiteInclusion_of_ne e]
theorem maximalCompact_isCompact_isOpen (v : Pl ℚ) (n : ℕ) : IsCompact (KO v n : Set (AdicGeneralLinear v n)) ∧ IsOpen (KO v n : Set (AdicGeneralLinear v n)) :=
  ⟨RamanujanBound.Cusp.Bounded.isCompact_maximalCompact, RamanujanBound.Cusp.Bounded.isOpen_maximalCompact⟩
def ind (U : Set (AdicGeneralLinear v n)) (x : AdicGeneralLinear v n) : ℂ := if x ∈ U then 1 else 0
theorem step_ind {U : Set (AdicGeneralLinear v n)} (c : IsCompact U) (o : IsOpen U) : Step (ind U) := ⟨lc_ind ⟨c.isClosed, o⟩, .intro c fun _ h => ite_eq_right h⟩
def maximalCompactIndicator₃ (v : Pl ℚ) (n : ℕ) : AdicGeneralLinear v n → ℂ := ind (KO v n)
theorem step_maximalCompactIndicator : Step (maximalCompactIndicator₃ v n) := step_ind (maximalCompact_isCompact_isOpen v n).1 (maximalCompact_isCompact_isOpen v n).2
theorem ind_iff {U : Set (AdicGeneralLinear v n)} {x y : AdicGeneralLinear v n} (h : ind U x = ind U y) : x ∈ U ↔ y ∈ U := by
  by_cases a : x ∈ U <;> by_cases b : y ∈ U <;> simp_all [ind]
theorem step_conj {A : AdicGeneralLinear v n → ℂ} (h : Step A) : Step fun x => conj (A x) := ⟨h.1.comp _, h.2.comp_left (map_zero _)⟩
theorem step_right {A : AdicGeneralLinear v n → ℂ} (h : Step A) : ∀ᶠ z in 𝓝 1, ∀ x, A (x * z) = A x := by
  have := Arcs.CuspClassStability.step_left (y := fun x => A x⁻¹) ⟨h.1.comp_continuous continuous_inv, h.2.comp_homeomorph (.inv _)⟩
  refine ((continuous_inv.tendsto' 1 1 inv_one).eventually this).mono fun z hz x => ?_
  simpa using hz x⁻¹

theorem split {A : AdicGeneralLinear v n → ℂ} {H W : Fn n} (hH : ∀ x g, H (g * finitePlaceEmbedding v x) = H g) (hi : Integrable (fun g => A (gv v g) * H g * W g) Measure.haar) :
    ∫ g, A (gv v g) * H g * W g ∂Measure.haar = ∫ g, maximalCompactIndicator₃ v n (gv v g) * H g * convolutionAt v A W (off {v} g) ∂Measure.haar := by
  have mp : MeasurePreserving (fun p : G ℚ n × AdicGeneralLinear v n => p.1 * finitePlaceEmbedding v p.2) ((Measure.haar.restrict (gv v ⁻¹' KO v n)).prod (muAt n v)) .haar := Arcs.LocalHaarMeasure.split
  have h := integral_map mp.measurable.aemeasurable (mp.map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [mp.map_eq] at h
  refine h.trans ((integral_prod _ (mp.integrable_comp_of_integrable hi)).trans ?_)
  rw [← integral_indicator ((maximalCompact_isCompact_isOpen v n).2.preimage (localComponent_continuous v)).measurableSet]
  refine integral_congr_ae (.of_forall fun g => ?_)
  beta_reduce
  by_cases e : gv v g ∈ (KO v n : Set (AdicGeneralLinear v n))
  · rw [Set.indicator_of_mem (show g ∈ gv v ⁻¹' (KO v n : Set (AdicGeneralLinear v n)) from e)]
    simp only [maximalCompactIndicator₃, ind, ite_eq_left e, one_mul, convolutionAt, Arcs.LocalHaarMeasure.int, Function.comp]
    rw [← integral_mul_left_eq_self (fun x => A x * W (off {v} g * finitePlaceEmbedding v x)) (gv v g), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [map_mul, localComponent_finiteInclusion, hH, ← mul_assoc (off {v} g), off_one]
    ring
  · rw [Set.indicator_of_notMem (show g ∉ gv v ⁻¹' (KO v n : Set (AdicGeneralLinear v n)) from e)]
    simp only [maximalCompactIndicator₃, ind, ite_eq_right e, zero_mul]

def ext2 (A₀ : AdicGeneralLinear v₀ n → ℂ) (A₁ : AdicGeneralLinear v₁ n → ℂ) (ρ : Fn n) : Fn n := fun g => A₀ (gv v₀ g) * A₁ (gv v₁ g) * ρ (off {v₀, v₁} g)
variable {A₀ : AdicGeneralLinear v₀ n → ℂ} {A₁ : AdicGeneralLinear v₁ n → ℂ} {ρ : Fn n}

theorem isContinuousCompactSupport_extendTwoPlaces (ne : v₀ ≠ v₁) (h₀ : Step A₀) (h₁ : Step A₁) (h : IsContinuousCompactSupport₆ ρ) : IsContinuousCompactSupport₆ (ext2 A₀ A₁ ρ) := by
  refine ⟨((h₀.1.continuous.comp (localComponent_continuous _)).mul (h₁.1.continuous.comp (localComponent_continuous _))).mul (h.1.comp (cont_off _)),
    .intro ((h.2.isCompact.mul (h₀.2.isCompact.image (cont_jFin _))).mul (h₁.2.isCompact.image (cont_jFin _))) fun g hg => by_contra fun e => hg ?_⟩
  have e' := left_ne_zero_of_mul e
  refine ⟨_, ⟨_, subset_tsupport _ (right_ne_zero_of_mul e), _, ⟨_, subset_tsupport _ (left_ne_zero_of_mul e'), rfl⟩, rfl⟩, _,
    ⟨_, subset_tsupport _ (right_ne_zero_of_mul e'), rfl⟩, ?_⟩
  have := off_one v₀ (off {v₁} g)
  rw [off_two, localComponent_off, ite_eq_right (by simpa using ne)] at this
  simp only [this, off_one]

theorem cc_int {f W : Fn n} (h : IsContinuousCompactSupport₆ f) (c : Continuous W) : Integrable (fun g => conj (f g) * W g) Measure.haar :=
  ((continuous_conj.comp h.1).mul c).integrable_of_hasCompactSupport (h.2.comp_left (map_zero _)).mul_right

theorem pairing (ne : v₀ ≠ v₁) (h₀ : Step A₀) (h₁ : Step A₁) (h : IsContinuousCompactSupport₆ ρ) {W : Fn n} (c : Continuous W) (c₀ : Continuous (convolutionAt v₀ (fun x => conj (A₀ x)) W)) :
    ∫ g, conj (ext2 A₀ A₁ ρ g) * W g ∂Measure.haar = ∫ g, conj (ext2 (maximalCompactIndicator₃ v₀ n) (maximalCompactIndicator₃ v₁ n) ρ g) *
      convolutionAt v₁ (fun x => conj (A₁ x)) (convolutionAt v₀ (fun x => conj (A₀ x)) W) (off {v₀, v₁} g) ∂Measure.haar := by
  have ci {v : Pl ℚ} (x) : conj (maximalCompactIndicator₃ v n x) = maximalCompactIndicator₃ v n x := by simp [maximalCompactIndicator₃, ind, apply_ite conj]
  have s₀ := split (A := fun x => conj (A₀ x)) (H := fun g => conj (A₁ (gv v₁ g) * ρ (off {v₀, v₁} g))) (W := W)
    (fun x g => by simp [localComponent_finiteInclusion_of_ne ne.symm, off_j]) ((cc_int (isContinuousCompactSupport_extendTwoPlaces ne h₀ h₁ h) c).congr (.of_forall fun g => by simp only [ext2, map_mul]; ring))
  have s₁ := split (A := fun x => conj (A₁ x)) (H := fun g => conj (maximalCompactIndicator₃ v₀ n (gv v₀ g) * ρ (off {v₀, v₁} g)))
    (W := fun g => convolutionAt v₀ (fun x => conj (A₀ x)) W (off {v₀} g)) (fun x g => by simp [localComponent_finiteInclusion_of_ne ne, off_j])
    ((cc_int (isContinuousCompactSupport_extendTwoPlaces ne step_maximalCompactIndicator h₁ h) (c₀.comp (cont_off {v₀}))).congr (.of_forall fun g => by
      simp only [ext2, map_mul, Function.comp]; ring))
  refine (integral_congr_ae (.of_forall fun g => ?_)).trans (s₀.trans ((integral_congr_ae (.of_forall fun g => ?_)).trans
    (s₁.trans (integral_congr_ae (.of_forall fun g => ?_)))))
  · simp only [ext2, map_mul]; ring
  · simp only [map_mul, ci]; ring
  · have o (x : AdicGeneralLinear v₁ n) : off {v₀} (finitePlaceEmbedding v₁ x) = finitePlaceEmbedding v₁ x := off_jFin _ (by simpa using ne.symm) x
    generalize convolutionAt v₀ (fun x => conj (A₀ x)) W = W₀
    simp only [ext2, map_mul, ci, convolutionAt, off_two, o]; ring

theorem box {S : Finset (Pl ℚ)} {U : ∀ v : Pl ℚ, Set (AdicGeneralLinear v n)} (c : ∀ v, IsCompact (U v)) (o : ∀ v, IsOpen (U v)) (k : ∀ v ∉ S, U v = KO v n) :
    IsClopen {g : G ℚ n | ∀ v, gv v g ∈ U v} := by
  refine ⟨?_, ?_⟩
  · rw [Set.setOf_forall]
    exact isClosed_iInter fun v => (c v).isClosed.preimage (localComponent_continuous v)
  · have e : {g : G ℚ n | ∀ v ∉ S, gv v g ∈ KO v n} = (Grand.Cusp.unitsOff n S : Subgroup (G ℚ n)) := Set.ext fun _ => Grand.Cusp.mem_unitsOff.symm
    have o' : IsOpen {g : G ℚ n | ∀ v ∉ S, gv v g ∈ KO v n} := by rw [e]; exact Grand.Cusp.isOpen_unitsOff
    have e' : {g : G ℚ n | ∀ v, gv v g ∈ U v} = {g : G ℚ n | ∀ v ∉ S, gv v g ∈ KO v n} ∩ ⋂ v ∈ S, gv v ⁻¹' U v := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun h => ⟨fun v e => ?_, fun v _ => h v⟩, fun h v => if e : v ∈ S then h.2 v e else ?_⟩
      · have := h v
        rwa [k v e] at this
      · rw [k v e]; exact h.1 v e
    rw [e']
    exact o'.inter (isOpen_biInter_finset fun v _ => (o v).preimage (localComponent_continuous v))

theorem cpt_one : ∃ Ω : Set (G ℚ n), IsCompact Ω ∧ ∀ x, glInfiniteComponent x = 1 → (∀ v, gv v x ∈ KO v n) → x ∈ Ω := by
  have b : IsCompact ((RankinSelbergDefinitions.box (k := ℚ) 1).matrix : Set (Matrix (Fin n) (Fin n) (Ad ℚ))) := (adelic_analysis_box_statement ℚ 1).matrix
  have q (x : G ℚ n) (a : glInfiniteComponent x = 1) (a' : ∀ v, gv v x ∈ KO v n) : x.val ∈ (RankinSelbergDefinitions.box (k := ℚ) 1).matrix := Set.mem_matrix.2 fun i j => by
    refine ⟨?_, fun v => (((cmp n).ko v _).1 (a' v) i j).1⟩
    show ‖(glInfiniteComponent x).val i j‖ ≤ 1
    rw [a, Units.val_one, one_apply]
    split_ifs <;> simp
  refine ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage (b.prod (b.image MulOpposite.continuous_op)), fun x a a' => ?_⟩
  rw [Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod]
  exact ⟨q x a a', Set.mem_image_of_mem _ (q x⁻¹ (by rw [map_inv, a, inv_one]) fun v => by rw [map_inv]; exact inv_mem (a' v))⟩

theorem cpt {S : Finset (Pl ℚ)} {U : ∀ v : Pl ℚ, Set (AdicGeneralLinear v n)} (c : ∀ v, IsCompact (U v)) (k : ∀ v ∉ S, U v = KO v n) {C : Set (G ℚ n)} (hC : IsCompact C) :
    ∃ Ω, IsCompact Ω ∧ ∀ g, jE (glInfiniteComponent g) ∈ C → (∀ v, gv v g ∈ U v) → g ∈ Ω := by
  obtain ⟨σ, cσ, hσ⟩ := sec (n := n) S
  obtain ⟨Ω, cΩ, q⟩ := cpt_one (n := n)
  refine ⟨_, (hC.mul ((isCompact_univ_pi c).image cσ)).mul cΩ, fun g h1 h2 => ?_⟩
  rw [← mul_inv_cancel_left (jE (glInfiniteComponent g) * σ fun v => gv v g) g]
  refine Set.mul_mem_mul (Set.mul_mem_mul h1 (Set.mem_image_of_mem _ fun v _ => h2 v)) (q _ ?_ fun v => ?_)
  · rw [map_mul, map_inv, map_mul, (hσ _).1, ((cmp n).jE _).1, mul_one, inv_mul_cancel]
  · rw [map_mul, map_inv, map_mul, (hσ _).2, ((cmp n).jE _).2, one_mul]
    split_ifs with e
    · rw [inv_mul_cancel]; exact one_mem _
    · have := h2 v
      rw [k v e] at this
      rwa [inv_one, one_mul]

theorem whittakerFunction_mul_right (f : Fn n) (y g : G ℚ n) : whittakerFunction (fun x => f (x * y)) g = whittakerFunction f (g * y) := (s_Rw_St_co1 ℚ n 1).rt 0 f y g
theorem exists_boundedContinuous_coe_eq₂ {f : Fn n} (h : Bc f) : ∃ φ : AdelicBoundedContinuous ℚ n, ⇑φ = f := let ⟨C, hC⟩ := h.bdd; ⟨.ofNormedAddCommGroup f h.cont C hC, rfl⟩
theorem whittakerFunction_continuous_of_bounded {f : Fn n} (h : Bc f) : Continuous (whittakerFunction f) := by
  obtain ⟨F, rfl⟩ := exists_boundedContinuous_coe_eq₂ h
  obtain ⟨L, -, hL⟩ := (s_Rw_St_co1 ℚ n 1).clm 0
  rw [whittakerFunction, ← hL F]; exact (L F).continuous
theorem whittaker_mul_eq_of_equivariant {f : Fn n} (h : Bc f) {y : G ℚ n} {c : ℂ} (e : ∀ g, f (g * y) = c * f g) (g) : whittakerFunction f (g * y) = c * whittakerFunction f g := by
  obtain ⟨F, rfl⟩ := exists_boundedContinuous_coe_eq₂ h
  obtain ⟨L, -, hL⟩ := (s_Rw_St_co1 ℚ n 1).clm 0
  have : (fun x => F (x * y)) = ⇑(c • F) := funext e
  rw [← whittakerFunction_mul_right, this, whittakerFunction, whittakerFunction, ← hL, ← hL, map_smul]; rfl
theorem whittaker_convolutionAt (H : HilbertSpaceProperties n) {A : AdicGeneralLinear v n → ℂ} (h : Step A) {f : Fn n} (b : Bc f) : whittakerFunction (convolutionAt v A f) = convolutionAt v A (whittakerFunction f) :=
  (H.op _ _ _ (H.opAt v A (h.1.continuous.integrable_of_hasCompactSupport h.2))).whittakerFunctionComm f b
theorem convolutionAt_whittaker_left_translate (H : HilbertSpaceProperties n) {A : AdicGeneralLinear v n → ℂ} (h : Step A) {f : Fn n} (b : Bc f) (α : G ℚ n) :
    (convolutionAt v A fun g => whittakerFunction f (α * g)) = fun g => whittakerFunction (convolutionAt v A f) (α * g) := by
  funext g; rw [whittaker_convolutionAt H h b]; simp only [convolutionAt, mul_assoc]
theorem convolutionAt_translate_equivariant (A : AdicGeneralLinear v n → ℂ) (x₀ : AdicGeneralLinear v n) {f : Fn n} {y : G ℚ n} {c : ℂ} (h : gv v y = 1) (e : ∀ g, f (g * y) = c * f g) (g) :
    convolutionAt v A (fun g => f (g * finitePlaceEmbedding v x₀)) (g * y) = c * convolutionAt v A (fun g => f (g * finitePlaceEmbedding v x₀)) g := by
  have q (x : AdicGeneralLinear v n) : g * y * finitePlaceEmbedding v x * finitePlaceEmbedding v x₀ = g * finitePlaceEmbedding v x * finitePlaceEmbedding v x₀ * y := by
    rw [mul_assoc g, (comm_jFin h _).eq, ← mul_assoc, mul_assoc _ y, (comm_jFin h _).eq, ← mul_assoc]
  simp only [convolutionAt, Arcs.LocalHaarMeasure.int, ← integral_const_mul, q, e]
  congr 1; funext x; ring
theorem lvl_at (L : St_local) {f : Fn n} (c : Continuous f) (l : Lvl f) (v : Pl ℚ) : ∃ m, IsFixedByLocalSet v (princ v n m) f := by
  obtain ⟨S, m, s, h⟩ := (L.lvl n f c).1 l
  exact ⟨m, if e : v ∈ S then h v e else fun x hx => s v e x hx.1⟩

theorem step (L : St_local) (H : HilbertSpaceProperties (r + 1)) (Kir : St_kirillov) (hr : 1 ≤ r) {k : AdicGeneralLinear v r → ℂ} (hk : Generic k) {π : Class (r + 1)} (C : CuspidalClassProperties π) {ψ : Fn (r + 1)}
    (h : π.Has ψ) {p : G ℚ (r + 1)} (hp : gv v p = 1) (ne : whittakerFunction ψ (cyc r * p) ≠ 0) :
    ∃ y A A', Good k A A' ∧ whittakerFunction (convolutionAt v (fun x => conj (A x)) fun g => ψ (g * finitePlaceEmbedding v y)) (cyc r * p) ≠ 0 := by
  obtain ⟨m, hm⟩ := lvl_at L h.cont h.lvl v
  have e : off {v} (cyc r * p) * finitePlaceEmbedding v (cyc r) = cyc r * p := by
    have := off_one v (cyc r * p)
    rwa [map_mul (gv v), hp, mul_one, show gv v (cyc r) = cyc r from map_cyc _] at this
  obtain ⟨y, A, A', g, z⟩ := one_prime L Kir hr hk (m := m) (L.wh v r ψ (off {v} (cyc r * p)) h.toAu (by simp only [localComponent_off, Finset.mem_singleton, ite_true])).1
    (fun x hx g => by
      simp only [loc, MonoidHom.id_apply, map_mul (finitePlaceEmbedding v), ← mul_assoc]
      rw [whittaker_mul_eq_of_equivariant (c := 1) h.toBc (fun g => by rw [hm x hx, one_mul]), one_mul])
    (Function.ne_iff.2 ⟨cyc r, by rwa [loc, e]⟩)
  refine ⟨y, A, A', g, ?_⟩
  rw [whittaker_convolutionAt H (step_conj g.step) ((C.keep ψ h).1 _).toBc]
  simpa only [convolutionAt, Arcs.LocalHaarMeasure.int, whittakerFunction_mul_right, loc, map_mul (finitePlaceEmbedding v), ← mul_assoc, e] using z

theorem base (L : St_local) {π : Class n} (C : CuspidalClassProperties π) {S : Finset (Pl ℚ)} {φ : Fn n} (h0 : φ ≠ 0) (h : π.Has φ) (s : SphOff S φ) :
    ∃ g, IsTrivialOff (S : Set (Pl ℚ)) g ∧ whittakerFunction φ g ≠ 0 := by
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one ℚ
  obtain ⟨η, hη⟩ := C.cen
  obtain ⟨F, rfl⟩ := exists_boundedContinuous_coe_eq₂ h.toBc
  obtain ⟨g, a, z⟩ := (s_Rw_St_base ℚ n 1 D S one_ne_zero hD).2 η π.sat (fun _ => 1) F ⟨h.cu, (hη _ h).2, fun v e => π.sph v _ h0 h (s v e)⟩
    (fun v _ => Multiset.prod_ne_zero fun z => by simpa using (C.unit v).1 0 z) (fun e => h0 (by rw [e]; rfl))
    fun i => ⟨map_one _, fun _ _ => map_one _, fun _ v e => by simpa [rt] using (L.un S).2 D hD v e⟩
  have : (dg fun _ => 1 : G ℚ n) = 1 := Units.ext (by simp [dg])
  exact ⟨g, a, by rwa [this, one_mul] at z⟩

end SeedP
open SeedP

set_option maxHeartbeats 400000 in
theorem s_seed (L : St_local) (Hh : HilbertPeterssonConvolutionStatement) (Hc : St_class) (Kir : St_kirillov) : St_seed := by
  rintro r hr S ⟨v₀, v₁, ne, k₀, k₁, G₀, G₁⟩ π φ m₀ m₁ h0 hφ sφ ⟨v₂, m₂, n₀, n₁, δ, ϖ, lv, un, eqv⟩
  dsimp only at m₀ m₁ n₀ n₁
  have H := Hh (r + 1) r.succ_pos
  have C := (Hc (r + 1) r.succ_pos).1 π
  obtain ⟨g₁, a₁, z₁⟩ := SeedP.base L C h0 hφ sφ
  obtain ⟨g₀, rfl⟩ : ∃ g₀, g₁ = cyc r * g₀ := ⟨_, (mul_inv_cancel_left _ _).symm⟩
  have k0 (w) (e : w ∉ S) : gv w g₀ ∈ KO w (r + 1) := by
    have := a₁ w e
    rw [map_mul, show gv w (cyc r) = cyc r from map_cyc _] at this
    rw [← inv_eq_of_mul_eq_one_right this]
    exact inv_mem ⟨cyc r, map_cyc _⟩
  obtain ⟨s, hs⟩ := type_cell δ (gv v₂ g₀)
  obtain ⟨J, χ, γ, T⟩ := converseParameterLists_ty_holds ℚ (r + 1) v₂ δ ϖ (by omega) lv un
  obtain ⟨p, pi, pS, p₂, po⟩ : ∃ p : G ℚ (r + 1), glInfiniteComponent p = 1 ∧ (∀ w ∈ S, w ≠ v₂ → gv w p = 1) ∧ gv v₂ p = gv v₂ g₀ * s⁻¹ ∧ ∀ w ∉ S, gv w p = gv w g₀ :=
    ⟨(jE (glInfiniteComponent g₀))⁻¹ * off S g₀ * finitePlaceEmbedding v₂ (gv v₂ g₀ * s⁻¹), by simp [(SeedP.cmp _).jE, infiniteComponent_off], fun w e d => by simp [(SeedP.cmp _).jE, localComponent_off, e, localComponent_finiteInclusion_of_ne d],
      by simp [(SeedP.cmp _).jE, localComponent_off, m₂], fun w e => by simp [(SeedP.cmp _).jE, localComponent_off, e, localComponent_finiteInclusion_of_ne (show w ≠ v₂ from fun d => e (d ▸ m₂))]⟩
  obtain ⟨y, rfl⟩ : ∃ y, g₀ = p * y := ⟨_, (mul_inv_cancel_left _ _).symm⟩
  have y₂ : gv v₂ y = s := by
    rw [map_mul, mul_assoc, left_eq_mul, mul_inv_eq_one] at p₂; exact p₂
  have yo (w) (e : w ∉ S) : gv w y = 1 := by
    have := po w e
    rwa [map_mul, left_eq_mul] at this
  have q₀ := pS v₀ m₀ n₀.symm
  have q₁ := pS v₁ m₁ n₁.symm
  have h₀ := (C.keep φ hφ).1 y
  obtain ⟨y₀, A₀, A₀', g0, z₀⟩ := SeedP.step L H Kir hr G₀ C h₀ q₀ (by rwa [whittakerFunction_mul_right, mul_assoc])
  have h₁ := (C.keep _ ((C.keep _ h₀).1 (finitePlaceEmbedding v₀ y₀))).2.2.2 v₀ _ (step_conj g0.step)
  obtain ⟨y₁, A₁, A₁', g1, z⟩ := SeedP.step L H Kir hr G₁ C h₁ q₁ z₀
  have h₂ := (C.keep _ ((C.keep _ h₁).1 (finitePlaceEmbedding v₁ y₁))).2.2.2 v₁ _ (step_conj g1.step)
  set ψ := convolutionAt v₁ (fun x => conj (A₁ x)) fun g => convolutionAt v₀ (fun x => conj (A₀ x)) (fun g => φ (g * finitePlaceEmbedding v₀ y₀ * y)) (g * finitePlaceEmbedding v₁ y₁) with hψ
  let Φ : Fn (r + 1) := fun g => whittakerFunction ψ (cyc r * g)
  have cΦ : Continuous Φ := (whittakerFunction_continuous_of_bounded h₂.toBc).comp (continuous_const.mul continuous_id)
  have eΦ {x c} (e : ∀ g, ψ (g * x) = c * ψ g) (g) : Φ (g * x) = c * Φ g := by
    simp only [Φ, ← mul_assoc]; exact whittaker_mul_eq_of_equivariant h₂.toBc e _
  have eψ {w} (d₀ : w ≠ v₀) (d₁ : w ≠ v₁) {x : AdicGeneralLinear w (r + 1)} {c} (e : ∀ g, φ (g * finitePlaceEmbedding w ((gv w y)⁻¹ * x * gv w y)) = c * φ g) :
      ∀ g, ψ (g * finitePlaceEmbedding w x) = c * ψ g :=
    convolutionAt_translate_equivariant _ _ (localComponent_finiteInclusion_of_ne d₁.symm _) (convolutionAt_translate_equivariant (f := fun g => φ (g * y)) _ _ (localComponent_finiteInclusion_of_ne d₀.symm _) fun g => by rw [mul_assoc, j_mul, ← mul_assoc, e])
  have oJ : IsOpen (J : Set (AdicGeneralLinear v₂ (r + 1))) := J.isOpen_of_mem_nhds (mem_of_superset (T.top.2.mem_nhds T.neg) fun _ h => h.1)
  have hU (w) : ∃ U : Set (AdicGeneralLinear w (r + 1)), IsCompact U ∧ IsOpen U ∧ gv w p ∈ U ∧ (w ∉ S → U = KO w (r + 1)) ∧ (w ∈ S → U ⊆ openBruhatCell w r) ∧
      ∀ x ∈ J, ∀ g, g * gv w (finitePlaceEmbedding v₂ (s * x * s⁻¹)) ∈ U ↔ g ∈ U := by
    by_cases d : w = v₂
    · subst d
      let E : AdicGeneralLinear w (r + 1) ≃ₜ AdicGeneralLinear w (r + 1) := (Homeomorph.mulLeft (gv w (p * y))⁻¹).trans (.mulRight s)
      have m (g) : g ∈ E ⁻¹' J ↔ (gv w (p * y))⁻¹ * g * s ∈ J := .rfl
      refine ⟨E ⁻¹' J, E.isCompact_preimage.2 T.top.1, oJ.preimage E.continuous, by simp [m, y₂], fun e => absurd m₂ e, fun _ g h => ?_, fun x h g => ?_⟩
      · obtain ⟨u, hu⟩ := (T.mem _).1 (J.inv_mem ((m g).1 h))
        simpa only [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using hs u _ hu
      · rw [m, m, localComponent_finiteInclusion, ← J.mul_mem_cancel_right (x := x) (y := _ * g * s) h]
        simp only [← mul_assoc, inv_mul_cancel_right]
    simp only [localComponent_finiteInclusion_of_ne d, mul_one, implies_true, and_true]
    by_cases e : w ∈ S
    · obtain ⟨K, o, c, h⟩ := (cell (v := w) (r := r) L).smallG _ (cell_open.mem_nhds (cell L).one.1)
      exact ⟨K, c, o, pS w e d ▸ K.one_mem, fun e' => absurd e e', fun _ => h⟩
    · exact ⟨_, (maximalCompact_isCompact_isOpen w _).1, (maximalCompact_isCompact_isOpen w _).2, po w e ▸ k0 w e, fun _ => rfl, fun e' => absurd e' e⟩
  choose U cU oU pU kU dU jU using hU
  have bx := SeedP.box cU oU kU
  obtain ⟨β, β1, cβ, sβ, β0⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_singleton (x := (1 : G ℚ (r + 1))))
    (V := {g | lc (glInfiniteComponent g) (Fin.last r) ≠ 0}) (isOpen_ne_fun ((cont_lc _).comp (SeedP.cmp _).cont.1) continuous_const) (by simp [lc_one])
  have ca : Continuous fun g : G ℚ (r + 1) => jE (glInfiniteComponent g) := (SeedP.cmp _).cont.2.1.comp (SeedP.cmp _).cont.1
  let ρ : Fn (r + 1) := fun g => β (jE (glInfiniteComponent g)) * (if g ∈ {g | ∀ v, gv v g ∈ U v} then 1 else 0) * Φ g
  have sρ (g) (h : ρ g ≠ 0) : jE (glInfiniteComponent g) ∈ tsupport β ∧ ∀ v, gv v g ∈ U v :=
    ⟨subset_tsupport _ (ofReal_ne_zero.1 (left_ne_zero_of_mul (left_ne_zero_of_mul h))),
      by_contra fun e => right_ne_zero_of_mul (left_ne_zero_of_mul h) (ite_eq_right e)⟩
  have cρ : IsContinuousCompactSupport₆ ρ := by
    obtain ⟨Ω, c, h⟩ := cpt cU kU cβ
    exact ⟨((continuous_ofReal.comp (β.continuous.comp ca)).mul (lc_ind bx).continuous).mul cΦ, .intro c fun g e => by_contra fun d => e (h g (sρ g d).1 (sρ g d).2)⟩
  have ef {w} (d₀ : w ≠ v₀) (d₁ : w ≠ v₁) {x : AdicGeneralLinear w (r + 1)} {c} (e : ∀ g, ψ (g * finitePlaceEmbedding w x) = c * ψ g) (u : ∀ g, g * x ∈ U w ↔ g ∈ U w) (g) :
      ext2 A₀ A₁ ρ (g * finitePlaceEmbedding w x) = c * ext2 A₀ A₁ ρ g := by
    have o : off {v₀, v₁} (finitePlaceEmbedding w x) = finitePlaceEmbedding w x := off_jFin _ (by simp [d₀, d₁]) x
    have u' (v) (g) : g * gv v (finitePlaceEmbedding w x) ∈ U v ↔ g ∈ U v := by
      by_cases d : v = w
      · subst d; rw [localComponent_finiteInclusion, u]
      · rw [localComponent_finiteInclusion_of_ne d, mul_one]
    simp only [ext2, ρ, map_mul, o, localComponent_finiteInclusion_of_ne d₀.symm, localComponent_finiteInclusion_of_ne d₁.symm, mul_one, infiniteComponent_finiteInclusion, eΦ e, Set.mem_setOf_eq, u']
    ring
  have no {w} (e : w ∉ S) : w ≠ v₀ ∧ w ≠ v₁ := ⟨fun d => e (d ▸ m₀), fun d => e (d ▸ m₁)⟩
  have sf (g) (h : ext2 A₀ A₁ ρ g ≠ 0) (w) (d₀ : w ≠ v₀) (d₁ : w ≠ v₁) : gv w g ∈ U w := by
    simpa [localComponent_off, d₀, d₁] using (sρ _ (right_ne_zero_of_mul h)).2 w
  refine ⟨ext2 A₀ A₁ ρ, ⟨⟨m₀, m₁⟩, isContinuousCompactSupport_extendTwoPlaces ne g0.step g1.step cρ, ⟨fun w e x hx g => ?_, ?_⟩, fun g h w e => ?_, fun g h => ⟨?_, fun w e => ?_⟩,
    ⟨v₂, m₂, δ, ϖ, s⁻¹, lv, un, fun u x g j => ?_⟩, ext2 A₀' A₁' ρ, isContinuousCompactSupport_extendTwoPlaces ne g0.step' g1.step' cρ, fun g t l₀ l₁ => ?_⟩,
    fun g => φ (g * finitePlaceEmbedding v₁ y₁ * finitePlaceEmbedding v₀ y₀ * y), (C.keep _ ((C.keep _ h₀).1 (finitePlaceEmbedding v₀ y₀))).1 (finitePlaceEmbedding v₁ y₁), fun w e x hx g => ?_, ?_⟩
  · rw [ef (c := 1) (no e).1 (no e).2 (eψ (no e).1 (no e).2 fun g => by simpa [yo w e] using sφ w e x hx g)
      (fun g => by rw [kU w e]; exact (KO w _).mul_mem_cancel_right hx), one_mul]
  · have l (w) : ∃ m, IsFixedByLocalSet w (princ w (r + 1) m) (ext2 A₀ A₁ ρ) := by
      refine L.nhds w _ {x | ∀ g, ext2 A₀ A₁ ρ (g * finitePlaceEmbedding w x) = ext2 A₀ A₁ ρ g} ?_
      by_cases d₀ : w = v₀
      · subst d₀
        filter_upwards [step_right g0.step] with x hx g
        simp [ext2, hx, localComponent_finiteInclusion_of_ne ne.symm, off_j]
      by_cases d₁ : w = v₁
      · subst d₁
        filter_upwards [step_right g1.step] with x hx g
        simp [ext2, hx, localComponent_finiteInclusion_of_ne ne, off_j]
      obtain ⟨m, hm⟩ := lvl_at L h₂.cont h₂.lvl w
      filter_upwards [step_right (step_ind (cU w) (oU w)), princ_nhds L w _ m] with x hx hx' g
      rw [ef (c := 1) d₀ d₁ (fun g => by rw [hm x hx', one_mul]) (fun g => ind_iff (hx g)), one_mul]
    choose m hm using l
    refine ⟨S.sup m, fun w e x hx => hm w x ⟨hx.1, fun i j => le_trans ?_ (hx.2 i j)⟩⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_two.trans ((numberFieldPlaces_residueCard_holds ℚ).1 w)) (Finset.le_sup e)) (norm_nonneg _)
  · have := sf g h w (no e).1 (no e).2
    rwa [kU w e] at this
  · have := sβ (closure_minimal (fun g h => by simpa only [infiniteComponent_off, Set.mem_preimage] using (sρ _ (right_ne_zero_of_mul h)).1) ((isClosed_tsupport β).preimage ca) h)
    rwa [Set.mem_setOf_eq, ((SeedP.cmp _).jE _).1] at this
  · show gv w g ∈ openBruhatCell w r
    by_cases d₀ : w = v₀
    · subst d₀
      exact g0.cell _ (closure_minimal (fun g h => left_ne_zero_of_mul (left_ne_zero_of_mul h)) ((g0.step.1.isClopen_fiber 0).compl.isClosed.preimage (localComponent_continuous w)) h)
    by_cases d₁ : w = v₁
    · subst d₁
      exact g1.cell _ (closure_minimal (fun g h => right_ne_zero_of_mul (left_ne_zero_of_mul h)) ((g1.step.1.isClopen_fiber 0).compl.isClosed.preimage (localComponent_continuous w)) h)
    exact dU w e (closure_minimal (fun g h => sf g h w d₀ d₁) ((cU w).isClosed.preimage (localComponent_continuous w)) h)
  · have := ef n₀ n₁ (x := s * x * s⁻¹) (eψ n₀ n₁ fun g => by simpa [y₂, mul_assoc] using eqv u x g j)
      (fun g => by simpa only [localComponent_finiteInclusion] using jU v₂ x ((T.mem x).2 ⟨u, j⟩) g) (g * finitePlaceEmbedding v₂ s⁻¹)
    simpa [mul_assoc] using this
  · have gc (w) : gv w (RankinSelbergDefinitions.col r t : G ℚ (r + 1)) = RankinSelbergDefinitions.col r fun i => pv w (t i) := map_col _ _
    have uj (w) (x : AdicGeneralLinear w r) : up r.le_succ (finitePlaceEmbedding w x : G ℚ r) = finitePlaceEmbedding w (up r.le_succ x) := Proofs₂.RankinSelbergPairLocalFactors.up_jFin ..
    have o₀ (x : AdicGeneralLinear v₀ (r + 1)) : off {v₀, v₁} (finitePlaceEmbedding v₀ x) = 1 := off_j (by simp) x
    have o₁ (x : AdicGeneralLinear v₁ (r + 1)) : off {v₀, v₁} (finitePlaceEmbedding v₁ x) = 1 := off_j (by simp) x
    simp only [Probe.op, convolutionAt, Arcs.LocalHaarMeasure.int, ext2, map_mul, one_mul, uj, gc, localComponent_finiteInclusion, localComponent_finiteInclusion_of_ne ne, localComponent_finiteInclusion_of_ne ne.symm, mul_one, o₀, o₁]
    rw [g0.eq _ l₀, mul_assoc, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [mul_assoc (k₀ x)]
    rw [g1.eq _ l₁, ← integral_mul_const, ← integral_const_mul]
    congr 2; funext x'; ring
  · simp only [mul_assoc]
    rw [← (comm_jFin (by simp [localComponent_finiteInclusion_of_ne (no e).1, localComponent_finiteInclusion_of_ne (no e).2, yo w e]) x).eq, ← mul_assoc, sφ w e x hx]
  let φ' : Fn (r + 1) := fun g => φ (g * finitePlaceEmbedding v₁ y₁ * finitePlaceEmbedding v₀ y₀ * y)
  have h' : π.Has φ' := (C.keep _ ((C.keep _ h₀).1 (finitePlaceEmbedding v₀ y₀))).1 (finitePlaceEmbedding v₁ y₁)
  have h'' := (C.keep _ h').2.2.2 v₀ _ (step_conj g0.step)
  have e₀ : ψ = convolutionAt v₁ (fun x => conj (A₁ x)) (convolutionAt v₀ (fun x => conj (A₀ x)) φ') := by
    refine hψ.trans (congrArg _ (funext fun g => ?_))
    have q (x : AdicGeneralLinear v₀ (r + 1)) : g * finitePlaceEmbedding v₁ y₁ * finitePlaceEmbedding v₀ x = g * finitePlaceEmbedding v₀ x * finitePlaceEmbedding v₁ y₁ := by
      rw [mul_assoc, (comm_jFin (localComponent_finiteInclusion_of_ne ne y₁) x).eq, mul_assoc]
    simp only [convolutionAt, φ', q]
  show ∫ g, conj (ext2 A₀ A₁ ρ g) * whittakerFunction φ' (cyc r * g) ∂Measure.haar ≠ 0
  clear_value φ'
  have e₁ := convolutionAt_whittaker_left_translate H (step_conj g0.step) h'.toBc (cyc r)
  have e₂ : convolutionAt v₁ (fun x => conj (A₁ x)) (convolutionAt v₀ (fun x => conj (A₀ x)) fun g => whittakerFunction φ' (cyc r * g)) = Φ := by
    rw [e₁, convolutionAt_whittaker_left_translate H (step_conj g1.step) h''.toBc, ← e₀]
  have c₀ : Continuous fun g => whittakerFunction φ' (cyc r * g) := (whittakerFunction_continuous_of_bounded h'.toBc).comp (continuous_const.mul continuous_id)
  rw [SeedP.pairing ne g0.step g1.step cρ c₀ (by rw [e₁]; exact (whittakerFunction_continuous_of_bounded h''.toBc).comp (continuous_const.mul continuous_id)), e₂]
  have z' : Φ p ≠ 0 := z
  clear_value Φ
  have ci := isContinuousCompactSupport_extendTwoPlaces ne step_maximalCompactIndicator step_maximalCompactIndicator cρ
  have e₃ (g) : conj (ext2 (maximalCompactIndicator₃ v₀ (r + 1)) (maximalCompactIndicator₃ v₁ (r + 1)) ρ g) * Φ (off {v₀, v₁} g) =
      (‖ext2 (maximalCompactIndicator₃ v₀ (r + 1)) (maximalCompactIndicator₃ v₁ (r + 1)) ρ g‖ * ‖Φ (off {v₀, v₁} g)‖ : ℝ) := by
    simp only [ext2, maximalCompactIndicator₃, ind, ρ]
    split_ifs <;> simp [mul_assoc, conj_mul', abs_of_nonneg (β0 _).1, sq]
  simp only [e₃]
  rw [integral_complex_ofReal, ofReal_ne_zero]
  have op : off {v₀, v₁} p = p := off_eq _ (by simp [q₀, q₁])
  have b1 : β 1 = 1 := β1 rfl
  refine ((ci.1.norm.mul (cΦ.comp (cont_off _)).norm).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p) ci.2.norm.mul_right
    (fun g => mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_).ne'
  simp [ext2, maximalCompactIndicator₃, ind, ρ, op, q₀, q₁, pi, b1, pU, z']

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
