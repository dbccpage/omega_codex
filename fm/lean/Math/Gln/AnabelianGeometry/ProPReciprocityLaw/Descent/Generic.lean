import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Steps
import Gln.AnabelianGeometry.TeichmullerForms.Prym.OpenSubgroups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open Filter Topology Function Multiplicative
open Forms.Rigidity (IsProPGroup IsProPresentation)

variable {p g : ℕ} {P P' : Type} [Group P] [TopologicalSpace P] [Group P'] [TopologicalSpace P']

theorem IsProSurfaceGroup.exists_presentation (hP : IsProSurfaceGroup p g P) :
    ∃ a b : Fin g → P, IsProPresentation p a b :=
  let ⟨_, a, b, h₁, h₂⟩ := hP; ⟨a, b, h₁, h₂⟩

theorem IsProSurfaceGroup.of_equiv (hP : IsProSurfaceGroup p g P) (e : P ≃ₜ* P') :
    IsProSurfaceGroup p g P' := by
  obtain ⟨hP, a, b, h₁, h₂⟩ := hP
  refine ⟨IsProPGroup.of_surjective hP ⟨e.toMonoidHom, e.continuous⟩ e.surjective, e ∘ a, e ∘ b,
    Forms.Rigidity.surfaceWord_comp_eq_one h₁ e.toMonoidHom, fun Q _ _ a' b' hQ h => ?_⟩
  obtain ⟨f, ⟨hf, rfl, rfl⟩, unique⟩ := h₂ Q a' b' hQ h
  refine ⟨f.comp e.symm.toMonoidHom, ⟨hf.comp_continuous e.symm.continuous, ?_, ?_⟩, fun f' h' => ?_⟩
  · exact funext fun _ => congrArg f (e.symm_apply_apply _)
  · exact funext fun _ => congrArg f (e.symm_apply_apply _)
  rw [← unique (f'.comp e.toMonoidHom) ⟨h'.1.comp_continuous e.continuous, h'.2⟩]
  exact MonoidHom.ext fun x => congrArg f' (e.apply_symm_apply x).symm

section profinite
variable [IsTopologicalGroup P] [CompactSpace P]

theorem compactSpace_of_isOpen {V : Subgroup P} (hV : IsOpen (V : Set P)) : CompactSpace V :=
  isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact

variable [TotallyDisconnectedSpace P]

def continuousAut (α : MulAut P) (hα : Continuous α) : P ≃ₜ* P :=
  ⟨α, hα, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := α.toEquiv) hα⟩

@[simp] theorem continuousAut_apply (α : MulAut P) (hα : Continuous α) (x : P) :
    continuousAut α hα x = α x := rfl

@[simp] theorem continuousAut_symm_apply (α : MulAut P) (hα : Continuous α) (x : P) :
    (continuousAut α hα).symm x = α.symm x := rfl

theorem continuous_mulAut_inv {α : MulAut P} (hα : Continuous α) : Continuous ⇑α⁻¹ :=
  (continuousAut α hα).symm.continuous

theorem isProSurfaceGroup_iff_forms : IsProSurfaceGroup p g P ↔ Forms.IsProSurfaceGroup p g (.of P) :=
  Iff.rfl

namespace IsProSurfaceGroup

theorem toForms (hP : IsProSurfaceGroup p g P) : Forms.IsProSurfaceGroup p g (.of P) := hP

theorem exists_characteristic_le (hP : IsProSurfaceGroup p g P) (N : OpenNormalSubgroup P) :
    ∃ V ≤ N, ∀ α : MulAut P, Continuous α → ∀ x, x ∈ V ↔ α x ∈ V := by
  obtain ⟨V, le, h⟩ : ∃ V ≤ N, ∀ α : P ≃ₜ* P, ∀ γ ∈ V, α γ ∈ V := hP.toForms.exists_characteristic_le N
  exact ⟨V, le, fun α hα x => ⟨h (continuousAut α hα) x,
    fun hx => by simpa using h (continuousAut α hα).symm _ hx⟩⟩

theorem of_isOpen [Fact p.Prime] (hP : IsProSurfaceGroup p g P) (hg : 1 ≤ g) {V : Subgroup P}
    (hV : IsOpen (V : Set P)) : IsProSurfaceGroup p (V.index * (g - 1) + 1) V :=
  Forms.Prym.isProSurfaceGroup_openSubgroup hg hP.toForms ⟨V, hV⟩

end IsProSurfaceGroup
end profinite

variable [Fact p.Prime]

namespace Generic

variable (p) in
theorem tendsto_pow : Tendsto (fun n : ℕ => (p : ℤ_[p]) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl)

theorem exists_padicPow {Q : Type} [Group Q] {q : Q} {n : ℕ} (h : q ^ p ^ n = 1) :
    ∃ φ : Multiplicative ℤ_[p] →* Q, IsLocallyConstant φ ∧ φ (ofAdd 1) = q ∧
      ∀ z, φ z = q ^ (PadicInt.toZModPow n z.toAdd).val := by
  have : IsLocallyConstant (PadicInt.toZModPow (p := p) n) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    filter_upwards [Metric.closedBall_mem_nhds x
      (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-n))] with y hy
    rwa [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
      ← dist_eq_norm]
  refine ⟨.mk' (fun z => q ^ (PadicInt.toZModPow n z.toAdd).val) fun x y => ?_,
    this.comp (q ^ ·.val), ?_, fun _ => rfl⟩
  · simp [ZMod.val_add, ← pow_eq_pow_mod _ h, pow_add]
  · simp [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ h]

theorem exists_forall_ne_one (S : Finset P) (h : ∀ y ∈ S, ∃ ε : P →ₜ* Multiplicative ℤ_[p], ε y ≠ 1) :
    ∃ ε : P →ₜ* Multiplicative ℤ_[p], ∀ y ∈ S, ε y ≠ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert x S _ ih =>
    obtain ⟨ε, hε⟩ := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
    obtain ⟨η, hη⟩ := h x (Finset.mem_insert_self ..)
    have : ∀ y ∈ insert x S, ∀ᶠ n : ℕ in cofinite, ε y * η y ^ n ≠ 1 := fun y hy => by
      by_cases e : η y = 1
      · exact .of_forall fun n => by simpa [e] using hε y (by grind)
      · exact ((mul_right_injective _).comp (injective_pow_iff_not_isOfFinOrder.2
          (not_isOfFinOrder_of_isMulTorsionFree e))).tendsto_cofinite.eventually (eventually_cofinite_ne 1)
    obtain ⟨n, hn⟩ := ((eventually_all_finset _).2 this).exists
    exact ⟨ε * η ^ n, fun y hy => by simpa using hn y hy⟩

end Generic

section surface
variable [IsTopologicalGroup P]

theorem exists_padicCharacter {a b : Fin g → P} (h : IsProPresentation p a b)
    (u v : Fin g → Multiplicative ℤ_[p]) : ∃ ε : P →ₜ* Multiplicative ℤ_[p], ε ∘ a = u ∧ ε ∘ b = v := by
  have : IsProPGroup p (Multiplicative ℤ_[p]) := Forms.Rigidity.isProPGroup_of_tendsto fun x => by
    change Tendsto (fun n => p ^ n • x.toAdd) atTop (𝓝 0)
    simpa using (Generic.tendsto_pow p).mul_const x.toAdd
  exact h.exists_lift (P := .of (Multiplicative ℤ_[p])) this
    (show AnabelianReciprocityLaw.surfaceWord u v ![] = 1 by simp [AnabelianReciprocityLaw.surfaceWord])

theorem IsProSurfaceGroup.exists_padicCharacter_ne_one (hP : IsProSurfaceGroup p g P) (hg : 1 ≤ g) :
    ∃ (y : P) (ε : P →ₜ* Multiplicative ℤ_[p]), ε y ≠ 1 := by
  obtain ⟨a, b, h⟩ := hP.exists_presentation
  obtain ⟨ε, ha, -⟩ := exists_padicCharacter h (fun _ => ofAdd 1) 1
  exact ⟨a ⟨0, hg⟩, ε, (congrFun ha _).trans_ne (by simp)⟩

theorem IsProSurfaceGroup.apply_eq_one (hP : IsProSurfaceGroup p g P) {y : P}
    (hy : ∀ ε : P →ₜ* Multiplicative ℤ_[p], ε y = 1) {Q : Type} [CommGroup Q] [Finite Q]
    (hQ : IsPGroup p Q) {f : P →* Q} (hf : IsLocallyConstant f) : f y = 1 := by
  obtain ⟨a, b, h⟩ := hP.exists_presentation
  choose φ hφ one _ using fun q => Generic.exists_padicPow (hQ q).choose_spec
  choose ε hε using fun i => exists_padicCharacter h (Pi.mulSingle i (ofAdd 1)) 1
  choose η hη using fun i => exists_padicCharacter h 1 (Pi.mulSingle i (ofAdd 1))
  simp only [funext_iff, comp_apply] at hε hη
  let f' : P →* Q := .mk' (fun x => (∏ i, φ (f (a i)) (ε i x)) * ∏ i, φ (f (b i)) (η i x))
    fun x y => by simp [Finset.prod_mul_distrib, mul_mul_mul_comm]
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have (q : Q) := (hφ q).continuous
  have : Continuous f' := by simp only [f', MonoidHom.mk'_apply]; fun_prop
  rw [h.hom_ext hQ hf ((IsLocallyConstant.iff_continuous _).2 this)]
  · simp [f', hy]
  all_goals ext i; simp [f', hε, hη, Pi.mulSingle_apply, apply_ite (φ _), one]

theorem IsProSurfaceGroup.exists_ne_one_iff [CompactSpace P] [TotallyDisconnectedSpace P]
    (hP : IsProSurfaceGroup p g P) {y : P} :
    (∃ ε : P →ₜ* Multiplicative ℤ_[p], ε y ≠ 1) ↔ y ∉ (commutator P).topologicalClosure := by
  rw [← not_forall, not_iff_not]
  refine ⟨fun hy => mem_closure_iff.2 fun U hU hyU => ?_, fun hy ε =>
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker ε.toMonoidHom)
      (isClosed_eq (Y := P) (X := ℤ_[p]) (map_continuous ε) continuous_const) hy⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage (continuous_const_mul y)) (by simpa)
  have : (y : P ⧸ N.toSubgroup) ∈ commutator (P ⧸ N.toSubgroup) := (QuotientGroup.eq_one_iff _).1 <|
    hP.apply_eq_one hy (f := Abelianization.of.comp (QuotientGroup.mk' N.toSubgroup))
      ((hP.1 N).to_quotient _) ((Forms.Rigidity.isLocallyConstant_mk N).comp Abelianization.of)
  rw [commutator_def, ← QuotientGroup.range_mk', ← map_commutator_eq] at this
  obtain ⟨x, hx, e⟩ := this
  exact ⟨x, by simpa using hN (QuotientGroup.eq.1 e.symm), hx⟩

end surface

section characters
variable [IsTopologicalGroup P] {t : Character p P}

theorem Character.isLocallyConstant (ht : IsOpen (t.ker : Set P)) : IsLocallyConstant t :=
  (Forms.Rigidity.isLocallyConstant_mk ⟨⟨t.ker, ht⟩, t.normal_ker⟩).comp (QuotientGroup.kerLift t)

theorem Character.continuous_val (ht : IsOpen (t.ker : Set P)) :
    Continuous fun x => (t x : PadicAlgCl p) := ((isLocallyConstant ht).comp Units.val).continuous

theorem Character.exists_pow_eq_one [CompactSpace P] (hP : IsProPGroup p P)
    (ht : IsOpen (t.ker : Set P)) : ∃ n : ℕ, t ^ p ^ n = 1 := by
  have := t.ker.quotient_finite_of_isOpen ht
  obtain ⟨n, hn⟩ := IsPGroup.exists_card_eq (G := P ⧸ t.ker) (hP ⟨⟨t.ker, ht⟩, t.normal_ker⟩)
  exact ⟨n, MonoidHom.ext fun x => hn ▸ (map_pow t x _).symm.trans (t.ker.pow_index_mem x)⟩

end characters

theorem eventually_isOpen_ker : ∀ᶠ t in generic p P, IsOpen (t.ker : Set P) :=
  mem_inf_of_left (mem_principal_self _)

theorem eventually_apply_ne_one {y : P} (hy : ∃ ε : P →ₜ* Multiplicative ℤ_[p], ε y ≠ 1) :
    ∀ᶠ t in generic p P, t y ≠ 1 :=
  mem_inf_of_right (mem_iInf_of_mem y (mem_iInf_of_mem hy (mem_principal_self _)))

theorem eventually_apply_pow_ne_one {y : P} (hy : ∃ ε : P →ₜ* Multiplicative ℤ_[p], ε y ≠ 1) {n : ℕ}
    (hn : n ≠ 0) : ∀ᶠ t in generic p P, t y ^ n ≠ 1 := by
  simpa using eventually_apply_ne_one (y := y ^ n) (hy.imp fun ε h => by simpa [hn] using h)

theorem tendsto_generic {G : Type*} {l : Filter G} {t : G → Character p P} :
    Tendsto t l (generic p P) ↔ (∀ᶠ i in l, IsOpen ((t i).ker : Set P)) ∧
      ∀ y, (∃ ε : P →ₜ* Multiplicative ℤ_[p], ε y ≠ 1) → ∀ᶠ i in l, t i y ≠ 1 := by
  simp only [generic, tendsto_inf, tendsto_iInf, tendsto_principal]
  rfl

theorem eventually_generic {q : Character p P → Prop} : (∀ᶠ t in generic p P, q t) ↔
    ∃ S : Finset P, (∀ y ∈ S, ∃ ε : P →ₜ* Multiplicative ℤ_[p], ε y ≠ 1) ∧
      ∀ t : Character p P, IsOpen (t.ker : Set P) → (∀ y ∈ S, t y ≠ 1) → q t := by
  refine ⟨fun h => ?_, fun ⟨S, hS, h⟩ => ?_⟩
  · rw [generic, inf_comm, eventually_inf_principal] at h
    obtain ⟨S, fin, hS, h⟩ := mem_biInf_principal.1 h
    lift S to Finset P using fin
    exact ⟨S, hS, fun t ht ne => h (Set.mem_iInter₂.2 ne) ht⟩
  · filter_upwards [eventually_isOpen_ker,
      (eventually_all_finset S).2 fun y hy => eventually_apply_ne_one (hS y hy)] using h

theorem hasBasis_generic : (generic p P).HasBasis
    (fun S : Finset P => ∀ y ∈ S, ∃ ε : P →ₜ* Multiplicative ℤ_[p], ε y ≠ 1)
    fun S => {t | IsOpen (t.ker : Set P) ∧ ∀ y ∈ S, t y ≠ 1} :=
  ⟨fun s => (eventually_generic (q := (· ∈ s))).trans
    (exists_congr fun _ => and_congr_right' (forall_congr' fun _ => and_imp.symm))⟩

instance generic_neBot : (generic p P).NeBot := by
  refine hasBasis_generic.neBot_iff.2 fun {S} hS => ?_
  obtain ⟨ε, hε⟩ := Generic.exists_forall_ne_one S hS
  have : ∀ y ∈ S, ∀ᶠ n in atTop, PadicInt.toZModPow n (ε y).toAdd ≠ 0 := fun y hy => by
    filter_upwards [eventually_gt_atTop (ε y).toAdd.valuation] with n hn
    rwa [Ne, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      PadicInt.mem_span_pow_iff_le_valuation _ (toAdd_eq_zero.not.2 (hε y hy)), not_le]
  obtain ⟨n, hn⟩ := ((eventually_all_finset S).2 this).exists
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ n)
  have hζ := hζ.isUnit_unit (NeZero.ne _)
  obtain ⟨φ, hφ, -, e⟩ := Generic.exists_padicPow hζ.pow_eq_one
  exact ⟨φ.comp ε.toMonoidHom, (hφ.comp_continuous (map_continuous ε)).isOpen_fiber 1, fun y hy =>
    (e (ε y)).trans_ne (hζ.pow_ne_one_of_pos_of_lt (by simpa using hn y hy) (ZMod.val_lt _))⟩

theorem tendsto_generic_comp (e : P' ≃ₜ* P) :
    Tendsto (fun t : Character p P => t.comp e.toMonoidHom) (generic p P) (generic p P') :=
  tendsto_generic.2 ⟨eventually_isOpen_ker.mono fun _ h => h.preimage e.continuous, fun y ⟨ε, hε⟩ =>
    eventually_apply_ne_one (y := e y) ⟨ε.comp e.symm, by simpa using hε⟩⟩

theorem tendsto_generic_of_ker_eq {F : Character p P → Character p P}
    (h : ∀ t x, F t x = 1 ↔ t x = 1) : Tendsto F (generic p P) (generic p P) := by
  have (t : Character p P) : (F t).ker = t.ker := Subgroup.ext (h t)
  simpa only [tendsto_generic, this, Ne, h, id] using tendsto_id (x := generic p P)

theorem tendsto_generic_inv : Tendsto (·⁻¹) (generic p P) (generic p P) :=
  tendsto_generic_of_ker_eq fun _ _ => inv_eq_one

theorem tendsto_generic_map (σ : PadicAlgCl p ≃+* PadicAlgCl p) :
    Tendsto (Units.map (σ : PadicAlgCl p →* PadicAlgCl p)).comp (generic p P) (generic p P) :=
  tendsto_generic_of_ker_eq fun _ _ => map_eq_one_iff _ (Units.map_injective σ.injective)

variable [IsTopologicalGroup P]

theorem tendsto_generic_pow {n : ℕ} (hn : n ≠ 0) : Tendsto (· ^ n) (generic p P) (generic p P) :=
  tendsto_generic.2 ⟨eventually_isOpen_ker.mono fun _ h =>
    ((Character.isLocallyConstant h).comp (· ^ n)).isOpen_fiber 1,
    fun _ hy => eventually_apply_pow_ne_one hy hn⟩

namespace IsProSurfaceGroup

theorem eventually_pow_ne_one (hP : IsProSurfaceGroup p g P) (hg : 1 ≤ g) {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ t in generic p P, t ^ n ≠ 1 :=
  let ⟨y, hy⟩ := hP.exists_padicCharacter_ne_one hg
  (eventually_apply_pow_ne_one hy hn).mono fun _ h e => h (DFunLike.congr_fun e y)

theorem eventually_ne_one (hP : IsProSurfaceGroup p g P) (hg : 1 ≤ g) : ∀ᶠ t in generic p P, t ≠ 1 := by
  simpa using hP.eventually_pow_ne_one hg one_ne_zero

theorem tendsto_orderOf [CompactSpace P] (hP : IsProSurfaceGroup p g P) (hg : 1 ≤ g) :
    Tendsto orderOf (generic p P) atTop := tendsto_atTop.2 fun n => by
  filter_upwards [eventually_isOpen_ker, hP.eventually_pow_ne_one hg n.factorial_ne_zero] with t ht h
  obtain ⟨r, hr⟩ := Character.exists_pow_eq_one hP.1 ht
  exact le_of_not_ge fun le => h <| orderOf_dvd_iff_pow_eq_one.1 <|
    Nat.dvd_factorial (isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos _, hr⟩).orderOf_pos le

end IsProSurfaceGroup
end MainClauses.AnabelianReciprocity.ProP
