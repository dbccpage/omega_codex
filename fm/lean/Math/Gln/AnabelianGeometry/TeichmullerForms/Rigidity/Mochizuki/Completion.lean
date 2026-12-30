import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.GaussNorm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
theorem GaussPoint.exists_ringHom_extend {A R B : Type} [Ring A] [NormedRing R] [NormedRing B] [CompleteSpace B]
    (i : A →+* R) (hi : DenseRange i) (f : A →+* B) (h : ∀ a, ‖f a‖ = ‖i a‖) :
    ∃ g : R →+* B, Isometry g ∧ ∀ a, g (i a) = f a := by
  let := SeminormedRing.induced A R i
  have ui := (AddMonoidHomClass.isometry_of_norm i fun _ => rfl).isUniformInducing
  have uf := (AddMonoidHomClass.isometry_of_norm f h).uniformContinuous
  let g := IsDenseInducing.extendRingHom ui hi uf
  have hg (a) : g (i a) = f a := uniformly_extend_of_ind ui hi uf a
  have cont : Continuous g := (uniformContinuous_uniformly_extend ui hi uf).continuous
  exact ⟨g, AddMonoidHomClass.isometry_of_norm g fun x =>
    hi.induction_on x (isClosed_eq cont.norm continuous_norm) fun a => by rw [hg, h], hg⟩

variable {k C Ω : Type} [NormedField k] [IsUltrametricDist k] [IsAlgClosed k] [NontriviallyNormedField C]
  [NormedAlgebra k C] [Field Ω] [Algebra k Ω] {t : Ω} [IsParameter k t]

variable (t) in
theorem exists_completion (hC : DenseRange (algebraMap k C)) :
    ∃ (B : Type) (_ : NormedCommRing B) (_ : CompleteSpace B) (_ : IsUltrametricDist B)
      (_ : NormOneClass B) (_ : NormedAlgebra C B) (_ : Algebra Ω B) (_ : Algebra k B)
      (_ : IsScalarTower k C B) (_ : IsScalarTower k Ω B), IsCompletion k t B := by
  obtain ⟨B, _, _, j, norm, dense⟩ : ∃ (B : Type) (_ : NormedCommRing B) (_ : CompleteSpace B) (j : Ω →+* B),
      (∀ x, ‖j x‖ = gaussNorm k t x) ∧ DenseRange j := by
    let n : RingNorm Ω :=
      { toFun := gaussNorm k t
        map_zero' := (gaussNorm_eq_zero k t).2 rfl
        add_le' x y := (gaussNorm_add_le k t x y).trans (max_le_add_of_nonneg (gaussNorm_nonneg ..) (gaussNorm_nonneg ..))
        neg' := gaussNorm_neg k t
        mul_le' := gaussNorm_mul_le k t
        eq_zero_of_map_eq_zero' _ := (gaussNorm_eq_zero k t).1 }
    let : NormedCommRing Ω := { n.toNormedRing with mul_comm }
    exact ⟨UniformSpace.Completion Ω, inferInstance, inferInstance, UniformSpace.Completion.coeRingHom,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.denseRange_coe⟩
  obtain ⟨g, iso, hg⟩ := GaussPoint.exists_ringHom_extend _ hC (j.comp (algebraMap k Ω))
    (by simp [norm, gaussNorm_algebraMap])
  replace iso := iso.norm_map_of_map_zero g.map_zero
  let : NormedAlgebra C B := { g.toAlgebra with norm_smul_le c x := iso c ▸ norm_mul_le (g c) x }
  let := j.toAlgebra
  let := (j.comp (algebraMap k Ω)).toAlgebra
  refine ⟨B, ‹_›, ‹_›, .isUltrametricDist_of_forall_norm_add_le_max_norm ?_, ⟨by simpa using iso 1⟩, inferInstance,
    inferInstance, inferInstance, .of_algebraMap_eq fun c => (hg c).symm, .of_algebraMap_eq' rfl, norm, dense⟩
  exact dense.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) fun x y => by
    simpa only [← map_add, norm] using gaussNorm_add_le k t x y

namespace IsCompletion
variable {B : Type} [NormedCommRing B] [CompleteSpace B] [Algebra Ω B]

theorem isReduced (h : IsCompletion k t B) : IsReduced B := by
  refine ⟨fun x ⟨n, hn⟩ => norm_eq_zero.1 (eq_zero_of_pow_eq_zero (n := n) ?_)⟩
  rw [← norm_zero (E := B), ← hn]
  exact h.2.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun y => by
    rw [← map_pow, h.1, h.1, gaussNorm_pow]

theorem exists_extension (h : IsCompletion k t B) (ε : Ω →+* Ω) (σ : k ≃+* k) (hσ : ∀ c, ‖σ c‖ = ‖c‖)
    (hε : ∀ c, ε (algebraMap k Ω c) = algebraMap k Ω (σ c)) (ht : ε t = t) :
    ∃ f : B →+* B, Isometry f ∧ ∀ x, f (algebraMap Ω B x) = algebraMap Ω B (ε x) :=
  have : IsParameter k (ε t) := by rwa [ht]
  GaussPoint.exists_ringHom_extend _ h.2 ((algebraMap Ω B).comp ε) fun x => by
    simpa [h.1, ht] using gaussNorm_map k t ε σ hσ hε x

variable [NormedAlgebra C B] [Algebra k B] [IsScalarTower k C B] [IsScalarTower k Ω B]

theorem exists_action (h : IsCompletion k t B) (hC : DenseRange (algebraMap k C)) (G : Type) [Group G]
    [MulSemiringAction G Ω] [SMulCommClass G k Ω] (ht : ∀ γ : G, γ • t = t) :
    ∃ _ : MulSemiringAction G B, IsIsometricSMul G B ∧ SMulCommClass G C B ∧ SMulDistribClass G Ω B := by
  choose f iso hf using fun γ : G =>
    h.exists_extension (MulSemiringAction.toRingHom G Ω γ) (.refl k) (fun _ => rfl) (smul_algebraMap γ) (ht γ)
  have cont γ := (iso γ).continuous
  let ρ : G →* B →+* B :=
    { toFun := f
      map_one' := DFunLike.coe_injective <| h.2.equalizer (cont 1) continuous_id (funext fun x => by simp [hf])
      map_mul' a b := DFunLike.coe_injective <|
        h.2.equalizer (cont _) ((cont a).comp (cont b)) (funext fun x => by simp [hf, mul_smul]) }
  let := MulSemiringAction.compHom B ρ
  have smul (γ) (y : Ω) (x : B) : f γ (y • x) = (γ • y) • f γ x := by simp [Algebra.smul_def, hf]
  refine ⟨this, ⟨iso⟩, ⟨fun γ c x => show f γ _ = c • f γ x from ?_⟩, ⟨smul⟩⟩
  exact hC.induction_on c (isClosed_eq ((cont γ).comp (by fun_prop)) (by fun_prop)) fun a => by
    simpa using smul γ (algebraMap k Ω a) x

theorem linearIndependent [CharZero k] (h : IsCompletion k t B) (hC : DenseRange (algebraMap k C))
    {ι : Type} {x : ι → Ω} (hx : LinearIndependent k x) :
    LinearIndependent C fun i => algebraMap Ω B (x i) := by
  refine linearIndependent_iff_finset_linearIndependent.2 fun s => Fintype.linearIndependent_iff.2 fun c hc i => ?_
  let b := Module.Basis.span (hx.comp ((↑) : s → ι) Subtype.val_injective)
  have := b.finiteDimensional_of_finite
  obtain ⟨K, -, hK⟩ := exists_norm_apply_le k t _ (b.coord i)
  have : ‖c i‖ ≤ K * ‖∑ j, c j • algebraMap Ω B (x j)‖ := by
    refine (DenseRange.piMap fun _ : s => hC).induction_on c (isClosed_le (by fun_prop) (by fun_prop)) fun a => ?_
    have := hK (b.equivFun.symm a)
    rw [b.coord_equivFun_symm, ← h.1] at this
    simpa [b, Module.Basis.span_apply, Algebra.smul_def, ← IsScalarTower.algebraMap_apply] using this
  simp only [Function.comp] at hc
  simpa only [hc, norm_zero, mul_zero, norm_le_zero_iff] using this

end IsCompletion

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
