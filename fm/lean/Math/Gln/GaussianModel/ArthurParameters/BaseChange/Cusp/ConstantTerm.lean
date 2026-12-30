import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.ShellTruncation
import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.DeepPoints

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArthurParameters.Change.Cusp
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan Arithmetic
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open GaussianFoundations.Ideles (Place arch cube Idele)
open scoped AdeleRing Pointwise MatrixGroups ENNReal
variable {ι ι' n R S E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
variable (σ : C'.Embedding C) {v : Place E} {ℓ : Tame v} {χ : ι → ℂˣ}

instance : DiscreteTopology (rationalParabolic E G σ) := DiscreteTopology.of_subset (s := (G.rational E : Set (G.points 𝔸[E]))) (inferInstanceAs (DiscreteTopology (G.rational E))) Set.inter_subset_left

variable (E) in
abbrev Horn := G.points 𝔸[E] ⧸ rationalParabolic E G σ

variable (E) in
abbrev horn : Measure (Horn E G σ) := cover _ (Arithmetic.lift (G.measure E))

theorem isClosed_rad [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ν) : IsClosed (rad R G ν : Set (G.points R)) := by
  rw [show (rad R G ν : Set (G.points R)) = {g | G.Above ν 1 (g.1.1 - 1)} from Set.ext fun g => (G.mem_U ν).trans (and_iff_right (G.points_le_scheme g.2))]
  simp only [Above, Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (((Units.continuous_val.comp continuous_subtype_val).sub continuous_const).matrix_elem a b) continuous_const

theorem isClosed_wide : IsClosed (wide E G σ : Set (G.points 𝔸[E])) := by
  obtain ⟨Z, c, h⟩ := cocompact_rad E G σ
  refine (congrArg IsClosed ?_).mpr ((rationalParabolic E G σ).isClosed_of_discreteTopology.mul_right_of_isCompact
    ((G.isClosedEmbedding_points.isCompact_preimage c).inter_right (isClosed_rad G (face σ))))
  refine subset_antisymm (inv_surjective.forall.2 fun g m => ?_) (Set.mul_subset_iff.2 fun _ p _ q => (wide E G σ).mul_mem (Subgroup.mem_sup_right p) (Subgroup.mem_sup_left q.2))
  obtain ⟨u, hu, γ, hγ, rfl⟩ := exists_of_wide ((wide E G σ).inv_mem_iff.1 m)
  obtain ⟨δ, p, q, r⟩ := h _ (inv_mem hu)
  exact Set.mem_of_eq_of_mem (by group) (Set.mul_mem_mul (SetLike.mem_coe.2 (inv_mem (mul_mem p hγ))) (b := δ * u⁻¹) ⟨r, q⟩)

theorem place_mem_maximalCompact {j} (m : j ∈ G.integral v) : G.place v j ∈ maximalPoints E G := by
  refine (mem_maximalCompact_iff₂ G).2 ⟨by simp [coe_place], fun a b => GaussianFoundations.Ideles.mem_integral.2 fun w => ?_⟩
  obtain rfl | ne := eq_or_ne w v
  · exact (congrArg (‖·‖) congr($(ev_matrixAt j.1) a b)).trans_le (GaussianFoundations.Ideles.mem_integers.1 ((G.mem_integral_iff w).1 m a b))
  · by_cases h : a = b <;> simp [coe_place, matrixAt_apply, ne, h]

variable {G}

theorem exists_constant (h : Escapes G ℓ χ) : ∃ (i : ι) (w : Waves G ℓ χ (horn E G (node C i))),
    (∀ k g, ∀ u ∈ rad 𝔸[E] G (face (node C i)), w.f k ↑(g * u) = w.f k g) ∧ ¬TendstoZeroL2 (horn E G _) (‖w.f · ·‖ₑ) := by
  obtain ⟨w, mass⟩ := exists_waves h
  let D (i r) : Set (Horn E G (node C i)) := {x | Deep G i r x.out}
  have iff {i r g p} (m : p ∈ wide E G (node C i)) : Deep G i r (g * p) ↔ Deep G i r g := ⟨fun h => by simpa using h.mul (inv_mem m), (·.mul m)⟩
  have mem {i r} {g : G.points 𝔸[E]} : ↑g ∈ D i r ↔ Deep G i r g := by
    obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul (rationalParabolic E G (node C i)) g
    exact (congrArg (Deep G i r) e).to_iff.trans (iff (Subgroup.mem_sup_right γ.2))
  clear_value D
  have mD (i r) : MeasurableSet (D i r) := (isClosed_deep G (E := E) (i := i) (r := r)).measurableSet.congr (Set.ext fun _ => mem.symm)
  have anti (i) : Antitone (D i) := fun _ _ le => QuotientGroup.forall_mk.2 fun g h => mem.2 ((mem.1 h).mono le)
  have le (i) : rationalParabolic E G (node C i) ≤ G.rational E := inf_le_left
  have inj (i) : (D i 1).InjOn (Subgroup.quotientMapOfLE (le i)) := QuotientGroup.forall_mk.2 fun g p => QuotientGroup.forall_mk.2 fun g' q e => by
    obtain ⟨γ, m, rfl⟩ := (mem.1 p).mem (g' := g') e (by linarith [(mem.1 q).le (g' := g) zero_le_one e.symm])
    exact (QuotientGroup.mk_mul_of_mem g m).symm
  obtain ⟨δ, pos, lt⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := Fintype.card ι) (b := 4⁻¹ ^ 2) (by simp) (by simp)
  obtain ⟨i, mass⟩ : ∃ i, ∀ r, ∃ᶠ k in atTop, δ ≤ ∫⁻ x in D i r, ‖w.f k (Subgroup.quotientMapOfLE (le i) x)‖ₑ ^ 2 ∂horn E G _ := by
    by_contra! no
    choose r h using no
    obtain ⟨R, one, l⟩ := (Set.finite_range r).bddAbove.exists_ge 1
    obtain ⟨Z, c, core⟩ := exists_core E G R
    obtain ⟨k, h, big⟩ := ((eventually_all.2 h).and (mass Z c)).exists
    have m := (w.measurable k).enorm.pow_const 2
    have down (i) := lintegral_down (le i) (G.measure E) (mD i R) ((inj i).mono (anti i one)) m
    refine lt.not_ge (big.trans (le_trans ?_ ((Finset.univ.sum_le_card_nsmul _ _ fun i _ =>
      (down i).2.ge.trans ((lintegral_mono_set (anti i (l _ ⟨i, rfl⟩))).trans (h i).le)).trans (by simp [mul_comm]))))
    rw [← lintegral_finsetSum _ fun i _ => (down i).1, ← lintegral_indicator c.measurableSet.compl]
    refine lintegral_mono (Set.indicator_le fun ω no => ?_)
    obtain ⟨i, g, e, d⟩ := core ω no
    exact le_trans (Set.indicator_of_mem (by exact ⟨g, mem.2 d, e⟩) fun x => ‖w.f k x‖ₑ ^ 2).ge (Finset.single_le_sum_of_canonicallyOrdered (f := fun i =>
      (Subgroup.quotientMapOfLE (le i) '' D i R).indicator (‖w.f k ·‖ₑ ^ 2) ω) (Finset.mem_univ i))
  have cI : IsCompact (iwahori G ℓ : Set (G.points (v.adicCompletion E))) :=
    (G.isCompact_integral v).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (KatoIdentity.isOpen_iwahori G ℓ)) (KatoIdentity.iwahori_le_integral G ℓ)
  obtain ⟨s, ms, eq, inv⟩ := exists_doubleCoset_section (J := (iwahori G ℓ).map (G.place v)) (cI.image (G.continuous_place v)) (isClosed_wide (E := E) G (node C i))
  have right (g) {p} (m : p ∈ wide E G (node C i)) : s (g * p) = s g := by simpa using inv g 1 (one_mem _) p m
  obtain ⟨t, e⟩ : ∃ t : Horn E G (node C i) → Horn E G (node C i), ∀ g : G.points 𝔸[E], t g = s g := ⟨fun x => s x.out, fun g => by
    obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul (rationalParabolic E G (node C i)) g
    simp only [e, right g (Subgroup.mem_sup_right γ.2)]⟩
  refine ⟨i, (w.cut (m := horn E G (node C i)) (s := t) (measurable_down (le i)) (fun _ => QuotientGroup.forall_mk.2 fun _ => rfl) (mD i) (anti i)
    (fun f m => (lintegral_down (le i) _ (mD i 1) (inj i) m).2.trans_le (lintegral_indicator_le _ _ |>.trans (setLIntegral_le_lintegral _ _))) (fun Z c => ?_)
    (QuotientGroup.measurable_from_quotient.2 (by simpa only [Function.comp_def, e] using QuotientGroup.measurable_coe.comp ms))
    (fun j m => QuotientGroup.forall_mk.2 fun g => ?_) (fun r => QuotientGroup.forall_mk.2 fun g => ?_) (fun V hV => ?_) (mod_cast pos) mass).imp
    fun w h => ⟨fun k g u m => h.1 k _ _ (by rw [e, e, right g (Subgroup.mem_sup_left m)]), h.2⟩⟩
  · exact (deep_lipschitz c).imp fun c h z m r => QuotientGroup.forall_mk.2 fun g d => mem.2 (h.2 z m i r g (mem.1 d))
  · rw [MulAction.Quotient.smul_mk, e, e, ← inv g _ ⟨j, m, rfl⟩ 1 (one_mem _), mul_one, smul_eq_mul]
  · obtain ⟨_, ⟨j, m, rfl⟩, p, q, f⟩ := eq g
    have m := place_mem_maximalCompact G (KatoIdentity.iwahori_le_integral G ℓ m)
    rw [e, mem, mem, f, iff q]
    exact ⟨fun h => by simpa using h.deep_mul_of_mem_maximalPoints (inv_mem m), (·.deep_mul_of_mem_maximalPoints m)⟩
  refine (exists_small G i hV).imp fun r h => QuotientGroup.forall_mk.2 fun g d => ?_
  obtain ⟨_, ⟨j, m, rfl⟩, p, q, f⟩ := eq g
  obtain ⟨u, hu, γ, hγ, h⟩ := h g (mem.1 d) p q
  exact ⟨j, m, u, hu, by rw [e, f, mul_assoc, h, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ hγ]; rfl⟩

end ArthurParameters.Change.Cusp
