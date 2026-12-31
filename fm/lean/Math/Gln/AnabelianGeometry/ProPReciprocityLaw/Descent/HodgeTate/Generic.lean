import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.HodgeTate.Defect

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent
open Filter Topology Forms.Rigidity.MochizukiProPIsomorphism Module

theorem exists_eigenvector_mul {C B : Type} [Field C] [IsAlgClosed C] [CommRing B] [Algebra C B] {W : Submodule C B}
    [FiniteDimensional C W] (hW : W ≠ ⊥) {a b : B} (h : ∀ w ∈ W, ∃ w' ∈ W, b * w = a * w') :
    ∃ c : C, ∃ w ∈ W, w ≠ 0 ∧ (b - c • a) * w = 0 := by
  have := Submodule.nontrivial_iff_ne_bot.2 hW
  obtain ⟨θ, hθ⟩ := exists_linear_selection (LinearMap.eqLocus (.mulLeft C b ∘ₗ W.subtype ∘ₗ .fst C W W)
    (.mulLeft C a ∘ₗ W.subtype ∘ₗ .snd C W W))
  obtain ⟨c, hc⟩ := End.exists_eigenvalue θ
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  obtain ⟨w', mem, eq⟩ := h w w.2
  have : b * w = a * θ w := hθ w ⟨w', mem⟩ eq
  exact ⟨c, w, w.2, by simpa using hw.2, by simp [sub_mul, this, hw.apply_eq_smul]⟩

variable {k C P B B' : Type} [NormedField C] [Group P] [TopologicalSpace P] [NormedCommRing B]
  [NormedAlgebra C B] [MulSemiringAction P B] [SMulCommClass P C B] [NormedCommRing B'] [NormedAlgebra C B']
  [MulSemiringAction P B'] [SMulCommClass P C B'] (T : Tower C P B) (T' : Tower C P B')

def ratios (M : Subgroup P) : Submodule C B where
  carrier := {w | ∃ β, HasRatio T.α₀ M β w}
  zero_mem' := ⟨0, .zero⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩
  smul_mem' := fun c _ ⟨_, a⟩ => ⟨_, a.smul c⟩

structure HasManyForms : Prop where
  finite (M : OpenNormalSubgroup P) : FiniteDimensional C (ratios T M.toSubgroup)
  eq_zero {M : OpenNormalSubgroup P} {a b : B} : a ∈ ratios T M.toSubgroup → b ∈ ratios T M.toSubgroup → b ≠ 0 →
    a * b = 0 → a = 0
  two_lt : 2 < finrank C (ratios T ⊤)

omit [SMulCommClass P C B] in
theorem exists_ratio_top {β : P → C} (h : IsCharacter ⊤ β) : ∃ w : B, HasRatio T.α₀ ⊤ β w :=
  (T.exists_ratio ⟨⟨⊤, isOpen_univ⟩, inferInstanceAs (⊤ : Subgroup P).Normal⟩ β h).imp fun _ h => h.2.2

variable [IsTopologicalGroup P]

omit [MulSemiringAction P B'] [SMulCommClass P C B'] in
theorem eq_zero_of_eigenfunctions [CompactSpace P] [Field k] [IsAlgClosed k] [CharZero k] (ι : k →+* C) {D : B →ₗ[C] B'}
    (h : ∀ ψ : P →* kˣ, IsOpen (ψ.ker : Set P) → ∀ φ : B, (∀ g, g⁻¹ • φ = ι (ψ g) • φ) → D φ = 0) {φ : B}
    (hφ : φ ∈ abelianPart C P B) : D φ = 0 := by
  classical
  obtain ⟨M, hM⟩ := exists_stabilizer hφ
  have eq {a b : P} : (a : P ⧸ M.toSubgroup) = b ↔ a • φ = b • φ :=
    QuotientGroup.eq.trans ((hM _).trans (by rw [mul_smul, inv_smul_eq_iff, eq_comm]))
  let : CommGroup (P ⧸ M.toSubgroup) :=
    { mul_comm := by rintro ⟨a⟩ ⟨b⟩; exact eq.2 (by simp only [mul_smul, hφ.2 a b]) }
  have := Fintype.ofFinite (P ⧸ M.toSubgroup)
  have := Fintype.ofFinite (P ⧸ M.toSubgroup →* kˣ)
  have zero (ψ : P ⧸ M.toSubgroup →* kˣ) : ∑ a, ι (ψ a) • D (a.out • φ) = 0 := by
    simp only [← D.map_smul, ← map_sum]
    refine h (ψ.comp (QuotientGroup.mk' _)) (Subgroup.isOpen_mono (fun γ hγ => by
      simp [(QuotientGroup.eq_one_iff γ).2 hγ]) M.isOpen) _ fun g => ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine (Fintype.sum_equiv (.mulLeft (g : P ⧸ M.toSubgroup)) _ _ fun a => ?_).symm
    rw [smul_comm g⁻¹, smul_smul g⁻¹, (eq (a := g⁻¹ * _) (b := a.out)).1 (by simp)]
    simp [mul_smul]
  have := Finset.sum_eq_zero (s := .univ) fun ψ _ => zero ψ
  rw [Finset.sum_comm, Finset.sum_eq_single 1 (fun a _ ha => ?_) (by simp), (eq (b := 1)).1 (by simp),
    ← Finset.sum_smul, ← map_sum, one_smul] at this
  · exact (smul_eq_zero.1 this).resolve_left ((map_ne_zero ι).2 (by simp))
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ k ha
  rw [← Finset.sum_smul, ← map_sum, show ∑ ψ : P ⧸ M.toSubgroup →* kˣ, (ψ a : k) = 0 from
    sum_hom_units_eq_zero ((Units.coeHom k).comp (.eval a)) fun e => hψ (Units.ext (DFunLike.congr_fun e ψ)),
    map_zero, zero_smul]

variable {T T'} [IsAlgClosed C] [IsUltrametricDist C] [IsUltrametricDist B] [IsIsometricSMul P B]
  (unit : ∀ c : C, IsUnit ((T.t : B) - c • 1)) (forms : HasManyForms T')
include unit forms

theorem IsDefect.eq_zero {D : B →ₗ[C] B'} (hD : IsDefect T' D) {y : P} {ε : P → C} (hε : IsCharacter ⊤ ε)
    (εy : ε y = 1) (hy : ∀ φ ∈ abelianPart C P B, D (y • φ) = D φ) {φ : B} (hφ : φ ∈ abelianPart C P B)
    (fix : y • φ = φ) : D φ = 0 := by
  classical
  obtain ⟨α, s, hα, αy⟩ : ∃ (α : P → C) (s : Bˣ), HasRatio T.α₀ ⊤ α (s : B) ∧ α y = 0 := by
    by_cases h : T.α₀ y = 0
    · exact ⟨_, 1, .self T.isCharacter, h⟩
    · exact ⟨_, (unit (T.α₁ y / T.α₀ y)).unit, T.hasRatio.sub ((HasRatio.self T.isCharacter).smul _), by simp [h]⟩
  have ratio {β : P → C} (hβ : IsCharacter ⊤ β) : ∃ x : B, HasRatio α ⊤ β x :=
    (exists_ratio_top T hβ).elim fun _ h => ⟨_, (hα.symm T.isCharacter s.mul_inv).trans h⟩
  have bounded := (ratio hε).elim fun _ h => hD.exists_bound T hα.1 h αy εy hy
  obtain ⟨N, hN⟩ := exists_stabilizer hφ
  let W := (abelianPart C P B ⊓ FixedPoints.subalgebra C B N.toSubgroup).toSubmodule.map D
  have le : W ≤ ratios T' N.toSubgroup := by
    rintro _ ⟨f, hf, rfl⟩
    exact hD.1.elim fun _ h => (h.2 N f fun γ hγ => hf.2 ⟨γ, hγ⟩).imp fun _ => And.left
  have := forms.finite N
  have := Submodule.finiteDimensional_of_le le
  obtain ⟨a, ha⟩ := exists_ratio_top T' hα.1
  obtain ⟨e, he⟩ := exists_ratio_top T' hε
  by_contra ne
  refine forms.two_lt.not_ge ((Submodule.finrank_mono (t := .span C (({a, e} : Finset B') : Set B')) ?_).trans
    ((finrank_span_finset_le_card _).trans Finset.card_le_two))
  rintro b ⟨β, hb⟩
  replace hb := hb.sub (he.smul (β y))
  obtain ⟨x, hx⟩ := ratio hb.1
  obtain ⟨c, w, hw, w0, zero⟩ := exists_eigenvector_mul (W := W) (a := a) (b := b - β y • e)
    (W.ne_bot_iff.2 ⟨_, ⟨φ, ⟨hφ, fun γ => (hN γ).1 γ.2⟩, rfl⟩, ne⟩) <| by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨_, ⟨x * f, Subalgebra.mul_mem _ ⟨mem_abelianPart_of_fixed fun γ => hx.2 γ trivial, fun γ => hx.2 γ trivial⟩ hf, rfl⟩,
      hD.mul_eq T hα.1 hx αy (by simp [εy]) bounded ha hb hf.1 (hf.2 ⟨y, (hN y).2 fix⟩)⟩
  rw [Finset.coe_pair]
  exact Submodule.mem_span_pair.2 ⟨c, β y, by
    linear_combination -forms.eq_zero ⟨_, (hb.sub (ha.smul c)).mono le_top⟩ (le hw) w0 zero⟩

variable [CompactSpace P] [Field k] [IsAlgClosed k] [CharZero k] (ι : k →+* C) {S : Finset P}
  (hS : ∀ y ∈ S, ∃ ε : P → C, IsCharacter ⊤ ε ∧ ε y ≠ 0)
include hS

theorem IsDefect.eq_zero_of_generic {D : B →ₗ[C] B'} (hD : IsDefect T' D)
    (h : ∀ ψ : P →* kˣ, IsOpen (ψ.ker : Set P) → (∀ y ∈ S, ψ y ≠ 1) → ∀ φ : B, (∀ g, g⁻¹ • φ = ι (ψ g) • φ) → D φ = 0) :
    ∀ φ ∈ abelianPart C P B, D φ = 0 := by
  classical
  induction S using Finset.induction generalizing D with
  | empty => exact fun _ => eq_zero_of_eigenfunctions ι fun ψ hψ => h ψ hψ (by simp)
  | insert y S _ ih =>
    rw [Finset.forall_mem_insert] at hS
    obtain ⟨⟨ε, hε, εy⟩, hS⟩ := hS
    have fix {ψ : P →* kˣ} {φ : B} (hφ : ∀ g, g⁻¹ • φ = ι (ψ g) • φ) {γ} (hγ : ψ γ = 1) : γ • φ = φ := by
      simpa [hγ] using hφ γ⁻¹
    have invariant := ih hS (hD.difference y) fun ψ hψ gen φ hφ => by
      by_cases e : ψ y = 1
      · simp [fix hφ e]
      · simp [inv_inv y ▸ hφ y⁻¹, h ψ hψ (by simpa [e] using gen) φ hφ]
    refine ih hS hD fun ψ hψ gen φ hφ => ?_
    by_cases e : ψ y = 1
    · exact hD.eq_zero unit forms (hε.smul (ε y)⁻¹) (by simp [εy]) (by simpa [sub_eq_zero] using invariant)
        (mem_abelianPart (hψ.mem_nhds ψ.ker.one_mem) (fun a b => by
          rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, mul_comm]) fun _ => fix hφ) (fix hφ e)
    · exact h ψ hψ (by simpa [e] using gen) φ hφ

theorem hasRatio_zero_of_generic [NormOneClass B]
    (h : ∀ (ψ : P →* kˣ), IsOpen (ψ.ker : Set P) → (∀ y ∈ S, ψ y ≠ 1) → ∀ β : P → C,
      (∀ g, ∀ γ ∈ ψ.ker, β (g * γ * g⁻¹) = ι (ψ g) * β γ) → HasRatio T.α₀ ψ.ker β (0 : B) →
        HasRatio T'.α₀ ψ.ker β (0 : B')) {β : P → C} (hβ : HasRatio T.α₀ ⊤ β (0 : B)) :
    HasRatio T'.α₀ ⊤ β (0 : B') := by
  let N : OpenNormalSubgroup P := ⟨⟨⊤, isOpen_univ⟩, inferInstanceAs (⊤ : Subgroup P).Normal⟩
  obtain ⟨D, hD, ratio⟩ := exists_defect T T'
  obtain ⟨⟨u, hu, eu⟩, v, hv, ev⟩ := T.kernel N β hβ
  suffices D (u - v) = 0 from this ▸ ratio (M := N) hβ.1 ⟨u, hu, by simpa, eu⟩
  refine hD.eq_zero_of_generic unit forms ι hS (fun ψ hψ gen φ hφ => ?_) _ (mem_abelianPart_of_fixed fun γ => by
    rw [smul_sub]; linear_combination eu γ trivial - ev γ trivial)
  let M : OpenNormalSubgroup P := ⟨⟨ψ.ker, hψ⟩, ψ.normal_ker⟩
  obtain ⟨b, hb, cl⟩ := exists_hasClass T (M := M) (φ := φ) fun γ (hγ : ψ γ = 1) => by simpa [hγ] using hφ γ⁻¹
  exact (ratio hb.1 cl).unique (T'.tate M) <| h ψ hψ gen b (fun g γ hγ => by
    have := cl.conj g⁻¹
    rw [hφ, inv_inv] at this
    exact this.unique (cl.smul _) hγ) hb

end MainClauses.AnabelianReciprocity.ProP.Descent
