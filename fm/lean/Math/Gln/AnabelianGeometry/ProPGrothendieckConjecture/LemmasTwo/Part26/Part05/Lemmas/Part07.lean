import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open Filter Topology MvPowerSeries
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.IR (ContinuousTwistedCocycles IsUniversalSurfaceCharacter IsSurfaceFoxVector SurfacePowerSeriesRing)
open scoped MvPowerSeries.WithPiTopology
theorem monoidHom_field_eq_one_of_mem_commutator {W F : Type} [Group W] [Field F] (χ : W →* F) : ∀ y ∈ commutator W, χ y = 1 := fun y m => by
  have := congrArg Units.val (MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker χ.toHomUnits m))
  simpa using this
theorem cocycle_eq_zero_on_commutator_of_finiteIndex {V W F : Type} [Group V] [Group W] [Field F] (χ : W →* F) (d : W → F) (f : V →* W) (N : Subgroup W) [N.Normal] (hd : ∀ u v, d (u * v) = d u + χ u * d v)
    (h0 : ∀ y ∈ commutator V, d (f y) = 0) (le : N ≤ f.range) {x : W} (xN : x ∈ N) (x1 : χ x ≠ 1) : ∀ y ∈ commutator W, d y = 0 := by
  have s1 : ∀ y ∈ f.range, d y + χ y * d x = d x + χ x * d y := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := le xN
    have m : v * w * v⁻¹ * w⁻¹ ∈ commutator V := Subgroup.commutator_mem_commutator trivial trivial
    have k := hd (f (v * w * v⁻¹ * w⁻¹)) (f w * f v)
    rw [h0 _ m, monoidHom_field_eq_one_of_mem_commutator χ _ (CurveTowers.l0_cm f m), show f (v * w * v⁻¹ * w⁻¹) * (f w * f v) = f v * f w by simp [mul_assoc], hd, hd] at k
    linear_combination k
  have s2 : ∀ y, d y + χ y * d x = d x + χ x * d y := by
    intro y
    have a := s1 _ (le (Subgroup.Normal.conj_mem inferInstance x xN y))
    have c : χ (y * x * y⁻¹) = χ x := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
    have b : d (y * x * y⁻¹) = d x := by
      rw [c] at a
      have : (d (y * x * y⁻¹) - d x) * (1 - χ x) = 0 := by linear_combination a
      rcases mul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 h
      · exact absurd (sub_eq_zero.1 h).symm x1
    have k := hd (y * x * y⁻¹) y
    rw [inv_mul_cancel_right, hd, b, c] at k
    exact k
  intro y m
  have k := s2 y
  rw [monoidHom_field_eq_one_of_mem_commutator χ y m] at k
  have : d y * (1 - χ x) = 0 := by linear_combination k
  exact (mul_eq_zero.1 this).resolve_right fun h => x1 (sub_eq_zero.1 h).symm
theorem exists_continuous_monoidHom_lift_of_ker_le {V Y T : Type} [Group V] [TopologicalSpace V] [CompactSpace V] [Group Y] [TopologicalSpace Y] [T2Space Y] [Group T] [TopologicalSpace T] (r : V →* Y) (cr : Continuous r)
    (sr : Function.Surjective r) (h : V →* T) (ch : Continuous h) (le : r.ker ≤ h.ker) : ∃ h' : Y →* T, Continuous h' ∧ ∀ v, h' (r v) = h v := by
  have e : ∀ v, r.liftOfSurjective sr ⟨h, le⟩ (r v) = h v := fun v => r.liftOfRightInverse_comp_apply _ _ _ v
  refine ⟨r.liftOfSurjective sr ⟨h, le⟩, ?_, e⟩
  rw [(cr.isClosedMap.isQuotientMap cr sr).continuous_iff]
  exact ch.congr fun v => (e v).symm
theorem sInf_open_normal_pPower_index_le_ker {p : ℕ} [Fact p.Prime] (Z : ClosedProPSurfaceGroup p) {V : Type} [Group V] [TopologicalSpace V] (h : V →* Z.Q) (ch : Continuous h) :
    sInf {U : Subgroup V | U.Normal ∧ IsOpen (U : Set V) ∧ ∃ e, U.index = p ^ e} ≤ h.ker := by
  intro v m
  by_contra n
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := h v)) (fun e => n e.symm)
  refine hN (Subgroup.mem_sInf.1 m (N.toSubgroup.comap h) ⟨inferInstance, N.isOpen.preimage ch, ?_⟩) rfl
  obtain ⟨e, he⟩ := Z.pro N.toOpenSubgroup
  have d : (N.toSubgroup.comap h).index ∣ p ^ e := by
    rw [← he, Subgroup.index_comap]
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).1 d
  exact ⟨k, hk⟩
theorem continuous_prod_descend_of_surjective {A P Q : Type} [TopologicalSpace A] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    (q : P →* Q) (cq : Continuous q) (sq : Function.Surjective q) (F : A × Q → Q) (G : A × P → P) (cG : Continuous G) (e : ∀ z, q (G z) = F (z.1, q z.2)) : Continuous F := by
  have oq : IsOpenQuotientMap q := ⟨sq, cq, q.isOpenMap_of_sigmaCompact sq cq⟩
  exact ((IsOpenQuotientMap.id (X := A)).prodMap oq).isQuotientMap.continuous_iff.2 ((cq.comp cG).congr e)
section
variable {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p)
theorem mem_closure_commutator_of_padic_characters_trivial : ∃ (h : ℕ) (x : Fin h ⊕ Fin h → (⊤ : Subgroup Y.Q)) (χ : (⊤ : Subgroup Y.Q) →* SurfacePowerSeriesRing p h), IsUniversalSurfaceCharacter x χ ∧ (∀ y, ∃ α, IsSurfaceFoxVector x χ y α ∧ ∑ i, α i * X i = χ y - 1) ∧
    ∀ y, (∀ l : (⊤ : Subgroup Y.Q) →* Multiplicative ℤ_[p], Continuous l → l y = 1) → y ∈ closure (commutator (⊤ : Subgroup Y.Q) : Set (⊤ : Subgroup Y.Q)) := by
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
  have hG : ∀ k ∈ (MulAut.conj : Y.Q →* MulAut Y.Q).range, Continuous k ∧ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ Y.a) (k ∘ Y.b) l m = om p Y.a Y.b l m := by
    rintro _ ⟨q, rfl⟩
    have t (l : Y.Q →* Multiplicative ℤ_[p]) y : l (MulAut.conj q y) = l y := by rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
    exact ⟨(by exact (continuous_const.mul continuous_id).mul continuous_const : Continuous fun y => q * y * q⁻¹), fun l m _ _ => by simp only [om, Function.comp_apply, t]⟩
  have cr : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup (⊤ : Subgroup Y.Q) := ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  obtain ⟨h, x, χ, u⟩ := IR.universalStatement_holds p _ _ _ _ _ Y.odd pp Y.sf le_rfl hG ⊤ cr.1
  obtain ⟨f1, -⟩ := IR.foxVectorStatement_holds p _ _ _ _ _ Y.odd pp Y.sf le_rfl hG ⊤ h x χ cr u
  obtain ⟨-, k1, -⟩ := IR.surfaceFoxMatrixProducts_of IR.foxVectorStatement_holds p _ _ _ _ _ Y.odd pp Y.sf le_rfl hG ⊤ h x χ cr u
  exact ⟨h, x, χ, u, f1, fun y o => (k1 y).1.1 ((k1 y).2.1.2 o)⟩
theorem character_eq_of_padicInt_characters_eq {x y : Y.Q} (h : ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → l x = l y) (ψ : Y.Q →* ℂ_[p]) (cψ : Continuous ψ) : ψ x = ψ y := by
  obtain ⟨_, _, _, -, -, k⟩ := mem_closure_commutator_of_padic_characters_trivial Y
  let ι := (MonoidHom.id Y.Q).codRestrict ⊤ fun _ => Subgroup.mem_top _
  have m := k ⟨x * y⁻¹, trivial⟩ fun l cl => by
    have := h (l.comp ι) (cl.comp (continuous_id.subtype_mk _))
    show l (ι (x * y⁻¹)) = 1
    rw [map_mul, map_mul, map_inv, map_inv]
    exact mul_inv_eq_one.2 this
  have c : closure (commutator (⊤ : Subgroup Y.Q) : Set (⊤ : Subgroup Y.Q)) ⊆ {w | ψ w.1 = 1} :=
    closure_minimal (fun w hw => monoidHom_field_eq_one_of_mem_commutator (ψ.comp (Subgroup.subtype ⊤)) w hw) (isClosed_eq (cψ.comp continuous_subtype_val) continuous_const)
  have e : ψ (x * y⁻¹) = 1 := c m
  rw [← inv_mul_cancel_right x y, map_mul, e, one_mul]
theorem exists_matrix_rep_action_on_homology {N : Type} [Group N] [TopologicalSpace N] (κ : N →* MulAut Y.Q) (cκ : Continuous fun z : N × Y.Q => κ z.1 z.2) :
    ∃ (e : ℕ) (τ : N →* Matrix (Fin e) (Fin e) ℤ_[p]), Continuous τ ∧ ∀ n, τ n = 1 → ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (κ n y) = l y := by
  obtain ⟨h, x, χ, u, f1, -⟩ := mem_closure_commutator_of_padic_characters_trivial Y
  let g : N →* Monoid.End (⊤ : Subgroup Y.Q) :=
    { toFun := fun n => ((κ n).toMonoidHom.comp (Subgroup.subtype ⊤)).codRestrict ⊤ fun _ => trivial
      map_one' := MonoidHom.ext fun y => Subtype.ext (by
        show κ 1 y.1 = y.1
        rw [map_one]; rfl)
      map_mul' := fun a b => MonoidHom.ext fun y => Subtype.ext (by
        show κ (a * b) y.1 = κ a (κ b y.1)
        rw [map_mul]; rfl) }
  obtain ⟨τ, cτ, H⟩ := IR.r1_tau f1 u g ((cκ.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _)
  refine ⟨_, τ, cτ, fun n e l cl y => ?_⟩
  have := H n e (fun y => zC p (l y.1).toAdd) (IR.continuous_padicInt_to_padicComplex₂.comp (continuous_toAdd.comp (cl.comp continuous_subtype_val))) (fun y z => by simp) ⟨y, trivial⟩
  exact Multiplicative.toAdd.injective (IR.padicInt_to_padicComplex_injective this)
theorem p_sq_dvd_character_act_sub_near_one {A : Type} [TopologicalSpace A] (a₀ : A) (s : A → Y.Q → Y.Q) (cs : Continuous fun z : A × Y.Q => s z.1 z.2) (s0 : ∀ y, s a₀ y = y) :
    ∀ᶠ a in 𝓝 a₀, ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, (p : ℤ_[p]) ^ 2 ∣ (l (s a y)).toAdd - (l y).toAdd := by
  obtain ⟨h, x, χ, u, f1, -⟩ := mem_closure_commutator_of_padic_characters_trivial Y
  let L (i) (y : Y.Q) : ℤ_[p] := CurveTowers.homologyClassCoord χ ⟨y, trivial⟩ i
  have cL i : Continuous (L i) := (CurveTowers.l0_mc u i).comp (continuous_id.subtype_mk _)
  have ev i : ∀ᶠ a in 𝓝 a₀, ∀ y ∈ (Set.univ : Set Y.Q), ‖L i (s a y) - L i y‖ < (p : ℝ) ^ (-(2 : ℕ) : ℤ) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
      ((((cL i).comp cs).sub ((cL i).comp continuous_snd)).norm.tendsto (a₀, y)).eventually (gt_mem_nhds (by
        show ‖L i (s a₀ y) - L i y‖ < _
        rw [s0, sub_self, norm_zero]
        exact zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _))
  refine (eventually_all.2 ev).mono fun a o l cl y => ?_
  have R := IR.r1_add f1 (.id _) continuous_id (l := fun y : (⊤ : Subgroup Y.Q) => (l y.1).toAdd) (continuous_toAdd.comp (cl.comp continuous_subtype_val)) (fun y z => by simp)
  have e1 := R ⟨s a y, trivial⟩
  have e2 := R ⟨y, trivial⟩
  simp only [RingHom.id_apply] at e1 e2
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [← sub_mul]
  exact Dvd.dvd.mul_right (Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ 2).1 (o i y trivial).le)) _
end
end ProPGrothendieck.MotivicMarkedExtensions.T1
