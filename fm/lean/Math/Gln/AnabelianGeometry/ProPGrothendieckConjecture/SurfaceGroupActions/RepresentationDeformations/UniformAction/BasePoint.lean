import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.SumOfConjugates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.SeriesLinearity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.FiniteExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace Topology
section
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] (r : Γ →* padicAbsGaloisGroup p) (B : Subgroup Γ) (In : Γ → Prop)
structure isBasePointData : Prop where
  cr : Continuous r
  cl : IsClosed (B : Set Γ)
  bi : ∀ s ∈ B, r s = 1 → In s
  nb : ∀ U ∈ nhds (1 : Γ), ∀ᶠ t in nhds 1, ∃ s ∈ U, s ∈ B ∧ r s = t
  fp : ∀ (E n : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Fintype n] [DecidableEq n] (π : E →* Γ) (ρ : E →* Matrix n n ℚ_[p]),
      Continuous π → IsOpen (π.range : Set Γ) → Continuous ρ → (∀ e i j, ‖ρ e i j‖ ≤ 1) → (∀ e, In (π e) → ρ e = 1) →
      ∃ Θ, EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) ρ (SenExponentialRelation Θ) ∧ (∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) →
        EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) ρ fun c P P' => P' = P * diagonal fun i => c ^ w i) ∧ ∀ g Ξ, EventuallyMatrixRelation {e | g⁻¹ * π e * g ∈ B} (r ∘ π) ρ (SenExponentialRelation Ξ) →
        ∀ Φ, IsHiggsFieldIndependent {A | ∀ e, Commute A (ρ e)} Θ Φ → Φ.eval (fun x => Ξ x.1 x.2) = Φ.eval fun x => Θ x.1 x.2
variable {X : Fr p} {E : Type} [Group E] [TopologicalSpace E] (pr : E →* X.E) (π : E →* Γ) (rb : X.E →* padicAbsGaloisGroup p)
structure isFrameBelow : Prop extends isBasePointData r B In where
  c1 : Continuous pr
  c2 : Continuous π
  c3 : Continuous rb
  sj : Function.Surjective pr
  op : IsOpenMap π
  cm : ∀ e, rb (pr e) = r (π e)
  chi : ∀ x, X.χ x = padicCyclotomicChar (rb x)
  geo : ∀ x ∈ X.G, rb x = 1
  inj : ∀ x, X.κ x = 1 → rb x = 1 → x = 1
  lj : ∀ q, ∃ e, pr e = X.j q ∧ π e = 1
  ine : ∀ e, In (π e) → ∃ q, X.κ (pr e) = X.κ (X.j q)
variable {n : Type} [Fintype n] [DecidableEq n]
theorem exp_conj_mul_eq_mul_exp (U : GL n ℂ_[p]) (A : Matrix n n ℂ_[p]) : exp (U.1 * A * U⁻¹.1) * U.1 = U.1 * exp A := by
  have : exp (ConjAct.toConjAct U • A) = ConjAct.toConjAct U • exp A := by
    simp only [exp_eq_tsum_rat, ← tsum_const_smul']
    simp only [ConjAct.units_smul_def, Units.conj_pow, mul_smul_comm, smul_mul_assoc]
  simp only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] at this
  rw [this, Units.inv_mul_cancel_right]
omit [DecidableEq n] in
theorem map_smul_bc_mul (σ : padicAbsGaloisGroup p) (A : Matrix n n ℚ_[p]) (P : Matrix n n ℂ_[p]) : (bc A * P).map (σ • ·) = bc A * P.map (σ • ·) := by
  have := Matrix.map_mul (L := bc A) (M := P) (f := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ)
  refine this.trans (congrArg (· * _) (Eq.symm ?_))
  ext i j; exact (padicAbsGalois_smul_algebraMap σ _).symm
theorem nv_preimage_coe_iff [IsTopologicalGroup E] (U : Subgroup E) (o : IsOpen (U : Set E)) (S : Set E) (a : E → padicAbsGaloisGroup p) (ρ : E → Matrix n n ℚ_[p]) (R) :
    EventuallyMatrixRelation (((↑) : U → E) ⁻¹' S) (fun e => a e) (fun e => ρ e) R ↔ EventuallyMatrixRelation S a ρ R := by
  refine exists_congr fun P => ?_
  rw [show nhds (1 : E) = map ((↑) : U → E) (nhds 1) from (o.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : U)).symm, eventually_map]; rfl
variable {ρ : X.E →* Matrix n n ℚ_[p]}
theorem exists_openNormal_integral_commuting (h : IsOuterRepresentation ρ) : ∃ U : OpenNormalSubgroup X.E, ∀ x ∈ U, (∀ i j, ‖ρ x i j‖ ≤ 1) ∧ (∀ q, X.κ x = X.κ (X.j q) → ρ x = 1) ∧ ∀ q, Commute (ρ (X.j q)) (ρ x) := by
  have f : (Set.range (ρ ∘ X.j)).Finite := IsLocallyConstant.range_finite ((IsLocallyConstant.iff_eventually_eq _).2 fun q => by
    have : Tendsto (q⁻¹ * ·) (nhds q) (nhds 1) := (continuous_const_mul q⁻¹).tendsto' _ _ (by simp)
    filter_upwards [this h.2.2] with y m
    have m : ρ (X.j (q⁻¹ * y)) = 1 := m
    simpa [← map_mul] using congrArg (ρ (X.j q) * ·) m)
  obtain ⟨U, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ρ ⁻¹' ((Set.range (ρ ∘ X.j) \ {1})ᶜ ∩ ⋂ i, ⋂ j, {A | A i j ∈ Metric.closedBall 0 1}))
    ((((f.subset Set.sdiff_subset).isClosed.isOpen_compl).inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage (continuous_id.matrix_elem i j))).preimage h.1) (by
      simp only [Set.mem_preimage, map_one, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨by simp, fun i j => by by_cases e : i = j <;> simp [one_apply, e]⟩)
  have a : ∀ x ∈ U, ∀ q, X.κ x = X.κ (X.j q) → ρ x = 1 := fun x m q e => by
    have : ρ ((X.j q)⁻¹ * x) = 1 := h.2.1 (show X.κ _ = 1 by simp [e])
    by_contra o
    exact (k m).1 ⟨⟨q, by simpa [← map_mul] using (congrArg (ρ (X.j q) * ·) this).symm⟩, o⟩
  refine ⟨U, fun x m => ⟨fun i j => by simpa using Set.mem_iInter₂.1 (k m).2 i j, a x m, fun q => ?_⟩⟩
  have := a (x * (X.j q * x⁻¹ * (X.j q)⁻¹)) (mul_mem m (U.isNormal'.conj_mem _ (inv_mem m) _)) (X.κ x q * q⁻¹) (by rw [map_mul X.j, (X.inn x q).1, map_inv]; simp [mul_assoc])
  simpa [← map_mul, mul_assoc, Commute, SemiconjBy] using (congrArg (· * ρ (X.j q * x)) this).symm
variable {r B In pr π rb} [IsTopologicalGroup E] [CompactSpace E] (D : isFrameBelow r B In pr π rb)
include D
theorem eval_eq_of_isHiggsFieldIndependent (h : IsOuterRepresentation ρ) : ∃ Θ, EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) (SenExponentialRelation Θ) ∧ (∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) →
    EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) fun c P P' => P' = P * diagonal fun i => c ^ w i) ∧ ∀ g Ξ, EventuallyMatrixRelation {e | g⁻¹ * π e * g ∈ B} (r ∘ π) (ρ ∘ pr) (SenExponentialRelation Ξ) →
    ∀ Φ, IsHiggsFieldIndependent (Set.range (ρ ∘ X.j)) Θ Φ → Φ.eval (fun x => Ξ x.1 x.2) = Φ.eval fun x => Θ x.1 x.2 := by
  obtain ⟨U, k⟩ := exists_openNormal_integral_commuting h
  have o : IsOpen (U.toSubgroup.comap pr : Set E) := U.isOpen.preimage D.c1
  have : CompactSpace (U.toSubgroup.comap pr) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  obtain ⟨Θ, a, b, c⟩ := D.fp (U.toSubgroup.comap pr) n (π.comp (Subgroup.subtype _)) (ρ.comp (pr.comp (Subgroup.subtype _))) (D.c2.comp continuous_subtype_val)
    (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact D.op _ o) (h.1.comp (D.c1.comp continuous_subtype_val)) (fun e => (k _ e.2).1)
    fun e m => (D.ine e m).elim (k _ e.2).2.1
  exact ⟨Θ, (nv_preimage_coe_iff _ o _ _ _ _).1 a, fun w P e => (nv_preimage_coe_iff _ o _ _ _ _).1 (b w P e), fun g Ξ e Φ l => c g Ξ ((nv_preimage_coe_iff _ o _ _ _ _).2 e) Φ
    fun T θ u v => l T θ u (by rintro _ ⟨q, rfl⟩; exact v _ fun e => (k _ e.2).2.2 q)⟩
omit [IsTopologicalGroup E] in
theorem exists_continuous_section_open_inertia : ∃ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.E), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous s ∧ ∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B := by
  let E' := (B.comap π).map pr ⊓ (padicInertiaSubgroup p).comap rb
  have : CompactSpace E' := isCompact_iff_compactSpace.1 (((D.cl.preimage D.c2).isCompact.image D.c1).inter_right ((padicInertiaSubgroup_closed p).preimage D.c3))
  let f : E' →* padicInertiaSubgroup p := (rb.comp E'.subtype).codRestrict _ fun x => x.2.2
  have o : IsOpen (f.range : Set (padicInertiaSubgroup p)) := Subgroup.isOpen_of_mem_nhds (g := 1) _ (by
    filter_upwards [continuous_subtype_val.tendsto' (1 : padicInertiaSubgroup p) 1 rfl (D.nb _ (D.op.isOpen_range.mem_nhds ⟨1, map_one π⟩))]
    rintro t ⟨_, ⟨e, rfl⟩, a, b⟩
    exact ⟨⟨pr e, ⟨e, a, rfl⟩, show rb _ ∈ _ by rw [D.cm, b]; exact t.2⟩, Subtype.ext ((D.cm e).trans b)⟩)
  have r1 := fun q => D.geo _ (X.inn 1 q).2.2
  let i : X.Q →* f.rangeRestrict.ker := (X.j.codRestrict E' fun q => Subgroup.mem_inf.2 ⟨let ⟨e, k, k'⟩ := D.lj q; ⟨e, show π e ∈ B from k' ▸ one_mem B, k⟩, show rb _ ∈ padicInertiaSubgroup p from r1 q ▸ one_mem _⟩).codRestrict _
    fun q => Subtype.ext (Subtype.ext (r1 q))
  obtain ⟨s, a, b⟩ := InertiaProjectiveLifting.inertiaProjectiveProP_holds p f.range E' f.rangeRestrict o (((D.c3.comp continuous_subtype_val).subtype_mk _).subtype_mk _) f.rangeRestrict_surjective fun N u v => by
    rw [← N.index_comap_of_surjective (f := i)]
    · exact X.pro _ (u.preimage ((X.con.1.subtype_mk _).subtype_mk _)) inferInstance
    rintro ⟨⟨_, ⟨e, k, rfl⟩, l⟩, m⟩
    have m : rb (pr e) = 1 := congrArg (·.1.1) m
    obtain ⟨q, w⟩ := D.ine e (D.bi _ k (D.cm e ▸ m))
    exact ⟨q, Subtype.ext (Subtype.ext (inv_mul_eq_one.1 (D.inj ((X.j q)⁻¹ * pr e) (by simp [w]) (by simp [m, r1]))))⟩
  exact ⟨_, E'.subtype.comp s, o, continuous_subtype_val.comp a, fun t => ⟨congrArg (·.1.1) (b t), (s t).2.1.imp fun e k => k.symm⟩⟩
omit [CompactSpace E] [IsTopologicalGroup E] in
theorem isSenOperator_comp_section (h : IsOuterRepresentation ρ) {H : Subgroup (padicInertiaSubgroup p)} {s : H →* X.E} (c : Continuous s) (hs : ∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B) {Θ}
    (v : EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) (SenExponentialRelation Θ)) : IsSenOperator (ρ.comp s) Θ := by
  obtain ⟨U, k⟩ := exists_openNormal_integral_commuting h
  obtain ⟨P, v⟩ := v
  have u : (U : Set X.E) ∈ nhds 1 := U.isOpen.mem_nhds (one_mem _)
  have := D.op.image_mem_nhds (v.and (D.c1.tendsto' 1 1 (map_one _) u))
  rw [map_one] at this
  refine ⟨P, ?_⟩
  filter_upwards [(continuous_subtype_val.comp continuous_subtype_val).tendsto' (1 : H) 1 rfl (D.nb _ this), c.tendsto' 1 1 (map_one _) u]
  rintro t ⟨_, ⟨e', ⟨a1, a2⟩, rfl⟩, a3, a4⟩ m
  obtain ⟨b1, e, b2, b3⟩ := hs t
  have a4 : r (π e') = t.1.1 := a4
  obtain ⟨q, w⟩ := D.ine (e'⁻¹ * e) (D.bi _ (by simpa using mul_mem (inv_mem a3) b3) (by simp [a4, ← D.cm e, b2, b1]))
  have z := (k _ (by simpa [b2] using mul_mem (inv_mem a2) m)).2.1 q w
  have z : ρ (s t) = ρ (pr e') := by simpa [← map_mul, b2] using congrArg (ρ (pr e') * ·) z
  have := a1 a3
  simp only [Function.comp, a4, ← z] at this
  exact this
theorem exists_section_and_senOperators (se : SenTheoryOnInertia) : ∃ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.E) (Θ : Fam p X.E), IsInertiaSectionWithSenOperators s Θ ∧ IsRigidFamily₂ Θ ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (ρ : X.E →* Matrix n n ℚ_[p]), IsOuterRepresentation ρ →
    ∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ n ρ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) → EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) fun c P P' => P' = P * diagonal fun i => c ^ w i := by
  obtain ⟨H, s, o, c, hs⟩ := exists_continuous_section_open_inertia D
  obtain ⟨Θ, a, b⟩ := se p H X.odd o
  have x : ∀ t, X.χ (s t) = cH t := fun t => by rw [D.chi, (hs t).1]; rfl
  refine ⟨H, s, fun ι _ _ ρ => Θ ι (ρ.comp s), ⟨o, c, x, ⟨fun ρ e => a.1 _ fun t => by rw [← x, ← e]; rfl, fun ι κ _ _ _ _ ρ ρ' u v => ⟨fun A e => (a.2 ι κ _ _ (u.comp c) (v.comp c)).1 A
    (c.tendsto' 1 1 (map_one _) e), fun r e => (a.2 ι κ _ _ (u.comp c) (v.comp c)).2 _ fun t => e _⟩⟩, fun ι _ _ ρ u => ((b ι _ (u.comp c)).1 _).2 rfl⟩, fun ι _ _ ρ Φ h l y m => ?_, fun ι _ _ ρ h => ?_⟩ <;>
    obtain ⟨T, t1, t2, t3⟩ := eval_eq_of_isHiggsFieldIndependent D h <;> obtain rfl := ((b ι _ (h.1.comp c)).1 _).1 (isSenOperator_comp_section D h c hs t1)
  · obtain ⟨e, rfl⟩ := D.sj y
    refine t3 (π e) _ ?_ Φ l
    obtain ⟨P, t1⟩ := t1
    let u : GL ι ℂ_[p] := ((algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp ρ).toHomUnits (pr e)
    refine ⟨u * P, ?_⟩
    filter_upwards [Continuous.tendsto' (f := fun y => e⁻¹ * y * e) (by fun_prop) 1 1 (by simp) t1] with y k k' l l1 l2
    have r1 : r (π (e⁻¹ * y * e)) = r (π y) := by simp [← D.cm e, D.geo _ m]
    have := k (by simpa using k') l l1
    simp only [Function.comp, r1] at this l2 ⊢
    have f := exp_conj_mul_eq_mul_exp u (zC p l • Θ ι (ρ.comp s))
    rw [mul_smul_comm, smul_mul_assoc] at f
    rw [Units.val_mul, ← mul_assoc]
    erw [f, map_smul_bc_mul]
    rw [mul_assoc, ← this l2, ← mul_assoc, ← mul_assoc]
    congr 1
    change _ = bc (ρ (pr e)) * _
    simp [bc, ← Matrix.map_mul, ← map_mul, mul_assoc]
  · exact t2
end
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {g : ℕ} {a b : Fin g → Q}
theorem prime_dvd_sub_of_generators (hP : ProP p Q) (sf : IsProPSurfaceGroup p a b) {l m : Q →* Multiplicative ℤ_[p]} (cl : Continuous l) (cm : Continuous m)
    (h : ∀ i, (p : ℤ_[p]) ∣ (l (Sum.elim a b i)).toAdd - (m (Sum.elim a b i)).toAdd) (q : Q) : (p : ℤ_[p]) ∣ (l q).toAdd - (m q).toAdd := by
  refine M.mk_dense hP sf ⟨⟨⟨{q | (p : ℤ_[p]) ∣ (l q).toAdd - (m q).toAdd}, fun u v => ?_⟩, by simp⟩, fun u => ?_⟩ ?_ h q
  · convert dvd_add u v using 1; simp; ring_nf
  · convert dvd_neg.2 u using 1; simp; ring_nf
  · convert (IsUltrametricDist.isClosed_ball (0 : ℤ_[p]) 1).preimage (f := fun q => (l q).toAdd - (m q).toAdd) ((continuous_toAdd.comp cl).sub (continuous_toAdd.comp cm)) using 1
    ext q; simp [PadicInt.norm_lt_one_iff_dvd]
theorem eventually_prime_dvd_hom_apply (hP : ProP p Q) (sf : IsProPSurfaceGroup p a b) : ∀ᶠ q in nhds (1 : Q), ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → (p : ℤ_[p]) ∣ (l q).toAdd := by
  have : ∀ᶠ q in nhds (1 : Q), ∀ c : Fin g ⊕ Fin g → ZMod p, ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → (fun i => PadicInt.toZMod (l (Sum.elim a b i)).toAdd) = c → (p : ℤ_[p]) ∣ (l q).toAdd :=
    eventually_all.2 fun c => by
      by_cases e : ∃ m : Q →* Multiplicative ℤ_[p], Continuous m ∧ (fun i => PadicInt.toZMod (m (Sum.elim a b i)).toAdd) = c
      · obtain ⟨m, cm, rfl⟩ := e
        filter_upwards [(continuous_toAdd.comp cm).tendsto' 1 0 (by simp) (Metric.ball_mem_nhds 0 one_pos)] with q k l cl e
        have := prime_dvd_sub_of_generators hP sf cl cm (fun i => by
          rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, congrFun e i, sub_self]) q
        simpa using dvd_add this ((PadicInt.norm_lt_one_iff_dvd (m q).toAdd).1 (mem_ball_zero_iff.1 k))
      · exact .of_forall fun q l cl k => (e ⟨l, cl, k⟩).elim
  exact this.mono fun q k l cl => k _ l cl rfl
variable (p) in
def trivialModPSubgroup (κ : E →* MulAut Q) : Subgroup E where
  carrier := {e | ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ q, (p : ℤ_[p]) ∣ (l (κ e q / q)).toAdd}
  mul_mem' {x y} u v l c q := by convert dvd_add (u l c (κ y q)) (v l c q) using 1; simp
  one_mem' l _ q := by simp
  inv_mem' {x} u l c q := by convert dvd_neg.2 (u l c (κ x⁻¹ q)) using 1; simp
variable {κ : E →* MulAut Q} (hP : ProP p Q) (sf : IsProPSurfaceGroup p a b) (ck : Continuous fun x : E × Q => κ x.1 x.2)
include hP sf ck
omit [IsTopologicalGroup E] in
theorem mem_trivialModPSubgroup_of_generators {e : E} (h : ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ∣ (l (κ e (Sum.elim a b i) / Sum.elim a b i)).toAdd) : e ∈ trivialModPSubgroup p κ := fun l c q => by
  simpa using prime_dvd_sub_of_generators hP sf (l := l.comp (κ e).toMonoidHom) (c.comp (ck.comp (Continuous.prodMk_right e))) c (by simpa using h l c) q
theorem isOpen_trivialModPSubgroup : IsOpen (trivialModPSubgroup p κ : Set E) := Subgroup.isOpen_of_mem_nhds (g := 1) _ (by
  filter_upwards [eventually_all.2 fun i => Continuous.tendsto' (f := fun e => κ e (Sum.elim a b i) / Sum.elim a b i) ((ck.comp (Continuous.prodMk_left _)).div' continuous_const) 1 1 (by simp) (eventually_prime_dvd_hom_apply hP sf)] with e k
  exact mem_trivialModPSubgroup_of_generators hP sf ck fun l c i => k i l c)
omit hP sf ck
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
omit [IsTopologicalGroup Q] in
theorem totallyDisconnectedSpace_of_exact [TotallyDisconnectedSpace Γ] [T2Space E] {j : Q →* E} {π : E →* Γ} (cj : Continuous j) (ij : Function.Injective j) (c : Continuous π) (k : π.ker = j.range) : TotallyDisconnectedSpace E := by
  refine ⟨fun S _ h x u y v => ?_⟩
  have s : (x⁻¹ * ·) '' S ⊆ Set.range j := by
    rintro _ ⟨z, w, rfl⟩
    exact k.le (show π _ = 1 by simp [(h.image π c.continuousOn).subsingleton ⟨z, w, rfl⟩ ⟨x, u, rfl⟩])
  have := h.image (x⁻¹ * ·) (by fun_prop)
  rw [← Set.image_preimage_eq_of_subset s, (cj.isClosedEmbedding ij).isInducing.isPreconnected_image] at this
  have := this.subsingleton.image j
  rw [Set.image_preimage_eq_of_subset s] at this
  exact mul_left_cancel (this ⟨x, u, rfl⟩ ⟨y, v, rfl⟩)
omit [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q] in
theorem exists_continuous_conj_action_on_normal [T2Space E] {j : Q →* E} (cj : Continuous j) (ij : Function.Injective j) [j.range.Normal] :
    ∃ κ : E →* MulAut Q, (Continuous fun x : E × Q => κ x.1 x.2) ∧ ∀ e q, j (κ e q) = e * j q * e⁻¹ := by
  let κ : E →* MulAut Q := (MulAut.congr (MonoidHom.ofInjective ij).symm).toMonoidHom.comp MulAut.conjNormal
  have h : ∀ e q, j (κ e q) = e * j q * e⁻¹ := fun e q => MonoidHom.apply_ofInjective_symm ij _
  exact ⟨κ, (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, h]; fun_prop), h⟩
omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem infinite_range_cyclotomicChar_comp (hp : p ≠ 2) {f : E →* padicAbsGaloisGroup p} (h : (f.range : Set (padicAbsGaloisGroup p)) ∈ nhds 1) : Infinite (padicCyclotomicChar.comp f).range := by
  obtain ⟨_, k⟩ := SenTheoryCharts.tb_holds₃ p hp ⟨_, Subgroup.isOpen_of_mem_nhds _ h⟩
  refine Set.infinite_coe_iff.2 fun n => ?_
  obtain ⟨ε, e, l⟩ := Metric.isOpen_iff.1 (((n.image Units.val).subset (Set.sdiff_subset (t := {1}))).isClosed.isOpen_compl) 1 (by simp)
  obtain ⟨_, ⟨⟨x, rfl⟩, -⟩, u, v, -⟩ := k ε e
  exact l (mem_ball_iff_norm.2 v) ⟨⟨_, ⟨x, rfl⟩, rfl⟩, by simpa using u⟩
end
section
variable {p : ℕ} [Fact p.Prime] {Q E Γ : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [Group Γ] [TopologicalSpace Γ] {g : ℕ} {a b : Fin g → Q} {r : Γ →* padicAbsGaloisGroup p} {B : Subgroup Γ} {In : Γ → Prop} {j : Q →* E} {κ : E →* MulAut Q} {π : E →* Γ}
theorem isOpenMap_of_surjective_continuous [IsTopologicalGroup Γ] [TotallySeparatedSpace Γ] (s : Function.Surjective π) (c : Continuous π) : IsOpenMap π :=
  have := s.compactSpace c
  π.isOpenMap_of_sigmaCompact s c
theorem exists_action_not_mem_closure_zpowers_conj (hA : LayerCohomology) (hE : SenEigenvectors) (se : SenTheoryOnInertia) (ww : WW) (nf : NoFixedCyclicClass) (hp : p ≠ 2) (hP : ProP p Q) (sf : IsProPSurfaceGroup p a b) (P : isBasePointData r B In) (cj : Continuous j) (ck : Continuous fun x : E × Q => κ x.1 x.2)
    (c : Continuous π) (op : IsOpenMap π) (i1 : ∀ e q, j (κ e q) = e * j q * e⁻¹) (i2 : ∀ q, κ (j q) = MulAut.conj q) (i3 : ∀ q, π (j q) = 1) (ine : ∀ e, In (π e) → ∃ q, κ e = κ (j q))
    (h2 : ∀ (e : E) (l m : Q →* Multiplicative ℤ_[p]), Continuous l → Continuous m → om p (κ e ∘ a) (κ e ∘ b) l m = padicCyclotomicChar (r (π e)) * om p a b l m) (sm : ∀ e, e ∈ trivialModPSubgroup p κ)
    (N : ℕ) (hN : ∀ u v : Fin g → Q, (∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p u v l m = om p a b l m) →
      (∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ^ N ∣ (l (u i / a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l (v i / b i)).toAdd) →
      ∃ e, r (π e) = 1 ∧ ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (κ e (a i)) = l (u i) ∧ l (κ e (b i)) = l (v i)) :
    (∀ (O : OpenSubgroup Q) (f : O →* Multiplicative ℂ_[p]), Continuous f → (fun u => (f u).toAdd) ∈ Submodule.span ℂ_[p] {ψ : O → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧ ∃ m : ℕ, m ≤ 1 ∧
      ∀ᶠ e in nhds (1 : E), π e ∈ B → ∀ u v : O, (v : Q) = κ e u → ψ v = zC p (padicCyclotomicChar (r (π e))) ^ m * r (π e) • ψ u}) ∧
    ∀ x : Q, x ≠ 1 → ∀ U : OpenSubgroup E, ∃ e ∈ U, ∀ q, κ e x ∉ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure := by
  let K := (κ.prod (r.comp π)).ker
  let k : E ⧸ K →* MulAut Q := QuotientGroup.lift K κ fun _ m => congrArg Prod.fst m
  let rb : E ⧸ K →* padicAbsGaloisGroup p := QuotientGroup.lift K (r.comp π) fun _ m => congrArg Prod.snd m
  have oq := QuotientGroup.isOpenQuotientMap_mk (N := K)
  have c1 : Continuous fun x : (E ⧸ K) × Q => k x.1 x.2 := (oq.prodMap .id).continuous_comp_iff.1 ck
  have c2 : Continuous rb := oq.continuous_comp_iff.1 (P.cr.comp c)
  have ij : ∀ x, k x = 1 → rb x = 1 → x = 1 := oq.surjective.forall.2 fun e u v => (QuotientGroup.eq_one_iff e).2 (Prod.ext u v)
  let F : E ⧸ K → (Q → Q) × padicAbsGaloisGroup p := fun x => (k x, rb x)
  have cF : Continuous F := (continuous_pi fun q => c1.comp (Continuous.prodMk_left q)).prodMk c2
  have iF : Function.Injective F := fun x y e => inv_mul_eq_one.1 (ij _ (by simp [DFunLike.coe_injective (congrArg Prod.fst e : (k x : Q → Q) = k y)]) (by rw [map_mul, map_inv]; exact inv_mul_eq_one.2 (congrArg Prod.snd e)))
  have t2 : T2Space (E ⧸ K) := .of_injective_continuous iF cF
  have td : TotallyDisconnectedSpace (E ⧸ K) := ⟨isTotallyDisconnected_of_image cF.continuousOn iF (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have cc : Continuous (padicCyclotomicChar : padicAbsGaloisGroup p → ℤ_[p]ˣ) := Units.continuous_iff.2 ⟨padicCyclotomicChar_cont, by simp only [← map_inv]; exact padicCyclotomicChar_cont.comp continuous_inv⟩
  let X : Fr p :=
    { Q := Q, E := E ⧸ K, g := g, a := a, b := b, j := (QuotientGroup.mk' K).comp j, κ := k, G := rb.ker, χ := padicCyclotomicChar.comp rb, odd := hp, pro := hP, sf := sf
      con := ⟨oq.continuous.comp cj, cc.comp c2, c1⟩
      inn := oq.surjective.forall.2 fun e q => ⟨congrArg (QuotientGroup.mk' K) (i1 e q), i2 q, show r (π (j q)) = 1 by rw [i3, map_one]⟩
      geo := ⟨inferInstance, isClosed_singleton.preimage c2, fun x m => show padicCyclotomicChar (rb x) = 1 by rw [m, map_one], infinite_range_cyclotomicChar_comp hp (by
        filter_upwards [P.nb _ (op.isOpen_range.mem_nhds ⟨1, map_one π⟩)]
        rintro _ ⟨_, ⟨e, rfl⟩, -, rfl⟩; exact ⟨e, rfl⟩)⟩
      h2 := oq.surjective.forall.2 h2
      sm := oq.surjective.forall.2 sm
      op := ⟨N, fun u v x y => (hN u v x y).elim fun e m => ⟨e, m⟩⟩ }
  have D : isFrameBelow r B In (X := X) (QuotientGroup.mk' K) π rb := ⟨P, oq.continuous, c, c2, oq.surjective, op, fun _ => rfl, fun _ => rfl, fun _ m => m, ij, fun q => ⟨j q, rfl, i3 q⟩, ine⟩
  obtain ⟨H, s, Θ, pt, rg, ho⟩ := exists_section_and_senOperators D se
  obtain ⟨w1, w2⟩ := ww p X H s Θ pt rg
  refine ⟨fun O f cf => ?_, fun x n U => ?_⟩
  · obtain ⟨O', le, st, -⟩ := (hA.1 p X O.toSubgroup).1 O.isOpen
    obtain ⟨-, d, ρ, φ, tf, hm⟩ := (hA.1 p X O').2 st
    obtain ⟨w, T, u, v⟩ := exists_diagonalization_weights_zero_neg_one hA hE pt w1 w2 tf hm
    exact mem_span_cyclotomic_eigenhoms hA tf hm O le _ D.c1 _ _ w u (ho _ ρ (hA.2 p X _ ρ φ O' tf hm).2.1 w T v) f cf
  · obtain ⟨_, ⟨e, m, rfl⟩, u⟩ := nf p X x n ⟨U.toSubgroup.map (QuotientGroup.mk' K), oq.isOpenMap _ U.isOpen⟩
    exact ⟨e, m, u⟩
end
theorem limit_tower_property_of_base_point : BasePointGroupDescription → LayerCohomology → InvariantHomomorphismsExtend → SenEigenvectors → SenTheoryOnInertia → WW → NoFixedCyclicClass → SurfaceActionLimitTower.OpenImageImpliesWeights := by
  intro fp hA _ hE se ww nf p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ g a b j π hp cv sf ix cj ij cπ sπ kπ li hc ⟨N, hN⟩
  obtain ⟨_, r, ι, V, B, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := fp p K Ω F D hp cv
  have P : isBasePointData r B fun s => ∃ W, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D W ∧ ∀ y ∈ W, W.valuation (s y - y) < 1 :=
    ⟨f1, f8, fun s m e => ⟨V, f6, f9 s m e⟩, f10, fun E n _ _ _ _ _ _ π ρ u v w x y => f11 E n π ρ u v w x fun W m e k => y e ⟨W, m, k⟩⟩
  have : T2Space Q := .of_injective_continuous ij cj
  have := totallyDisconnectedSpace_of_exact cj ij cπ kπ
  have : j.range.Normal := kπ ▸ inferInstance
  have hP : ProP p Q := fun U o _ => ix ⟨U, o⟩
  obtain ⟨κ, ck, i1⟩ := exists_continuous_conj_action_on_normal cj ij
  have i2 : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by simp [i1])
  have o := isOpen_trivialModPSubgroup hP sf ck
  have : CompactSpace (trivialModPSubgroup p κ) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  have pd : (p : ℤ_[p]) ∣ p ^ (N + 1) := dvd_pow_self _ N.succ_ne_zero
  obtain ⟨A1, A2⟩ := exists_action_not_mem_closure_zpowers_conj (E := trivialModPSubgroup p κ) (j := j.codRestrict _ fun q l _ y => by simp [i2]) (κ := κ.comp (Subgroup.subtype _)) (π := π.comp (Subgroup.subtype _)) hA hE se ww nf hp hP sf P
    (cj.subtype_mk _) (ck.comp (continuous_subtype_val.prodMap continuous_id)) (cπ.comp continuous_subtype_val)
    ((isOpenMap_of_surjective_continuous sπ cπ).comp o.isOpenMap_subtype_val) (fun e q => Subtype.ext (i1 e q)) i2 (fun q => kπ.ge ⟨q, rfl⟩) (by
      rintro e ⟨W, u, v⟩
      obtain ⟨e', x, y⟩ := li W u _ v
      obtain ⟨q, z⟩ := kπ.le (show e'⁻¹ * e.1 ∈ π.ker by simp [x])
      have : κ e' = 1 := MulEquiv.ext fun x => ij (by simp [i1, y])
      exact ⟨q, show κ e.1 = κ (j q) by simp [z, this]⟩) (fun e l m u v => f3 _ ▸ hc e _ (i1 e) l m u v) (fun e => e.2) (N + 1) fun u v x y => by
      obtain ⟨e, c, e1, e2, e3⟩ := hN u v x fun l k i => (y l k i).imp (pow_dvd_pow _ N.le_succ).trans (pow_dvd_pow _ N.le_succ).trans
      obtain rfl : c = κ e := funext fun q => ij (by rw [e2, i1])
      refine ⟨⟨e, mem_trivialModPSubgroup_of_generators hP sf ck fun l k i => ?_⟩, f2.ge e1, e3⟩
      rcases i with i | i
      · rw [Sum.elim_inl, map_div, (e3 l k i).1, ← map_div]; exact pd.trans (y l k i).1
      · rw [Sum.elim_inr, map_div, (e3 l k i).2, ← map_div]; exact pd.trans (y l k i).2
  refine ⟨⟨V, f6, ι, f4, fun O f cf => Submodule.span_mono ?_ (A1 O f cf)⟩, fun x n U => ?_⟩
  · rintro ψ ⟨u, v, m, w, z⟩
    obtain ⟨S, s1, s2, s3⟩ := mem_nhds_iff.1 (o.isOpenMap_subtype_val.image_mem_nhds z)
    obtain ⟨U, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s2 s3
    refine ⟨u, v, m, U.toOpenSubgroup, w, fun e l h σ h1 h2 x y h3 => ?_⟩
    obtain ⟨e, t, rfl⟩ := s1 (k l)
    rw [f5 _ σ h1 h2, f3]
    exact t ((f7 _).2 h) x y (ij (h3.trans (i1 _ _).symm))
  · obtain ⟨e, m, u⟩ := A2 x n (U.comap (Subgroup.subtype _) continuous_subtype_val)
    exact ⟨e, m, fun q ⟨y, k, l⟩ => u q (ij (l.trans (i1 _ _).symm) ▸ k)⟩
end ProPGrothendieck.SurfaceGroupOuterActions.C
