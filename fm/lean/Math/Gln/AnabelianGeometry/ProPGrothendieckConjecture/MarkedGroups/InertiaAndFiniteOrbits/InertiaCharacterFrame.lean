import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace Topology ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C
section
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] (r : Γ →* padicAbsGaloisGroup p) (B : Subgroup Γ) (In : Γ → Prop)
  {X : SurfaceGroupOuterActions.Fr p} {E : Type} [Group E] [TopologicalSpace E] (pr : E →* X.E) (π : E →* Γ) (rb : X.E →* padicAbsGaloisGroup p)
structure isCyclotomicFrameBelow : Prop extends isBasePointData r B In where
  c1 : Continuous pr
  c2 : Continuous π
  c3 : Continuous rb
  sj : Function.Surjective pr
  op : IsOpenMap π
  cm : ∀ e, rb (pr e) = r (π e)
  chi : ∀ e, π e ∈ B → r (π e) ∈ padicInertiaSubgroup p → X.χ (pr e) = padicCyclotomicChar (r (π e))
  geo : ∀ x ∈ X.G, rb x = 1
  inj : ∀ x, X.κ x = 1 → rb x = 1 → x = 1
  lj : ∀ q, ∃ e, pr e = X.j q ∧ π e = 1
  ine : ∀ e, In (π e) → ∃ q, X.κ (pr e) = X.κ (X.j q)
variable {n : Type} [Fintype n] [DecidableEq n] {ρ : X.E →* Matrix n n ℚ_[p]}
variable {r B In pr π rb} [IsTopologicalGroup E] [CompactSpace E] (D : isCyclotomicFrameBelow r B In pr π rb)
include D
theorem cyclotomicFrame_k1 (h : SurfaceGroupOuterActions.IsOuterRepresentation ρ) : ∃ Θ, EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) (SenExponentialRelation Θ) ∧ (∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) →
    EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) fun c P P' => P' = P * diagonal fun i => c ^ w i) ∧ ∀ g Ξ, EventuallyMatrixRelation {e | g⁻¹ * π e * g ∈ B} (r ∘ π) (ρ ∘ pr) (SenExponentialRelation Ξ) →
    ∀ Φ, SurfaceGroupOuterActions.IsHiggsFieldIndependent (Set.range (ρ ∘ X.j)) Θ Φ → Φ.eval (fun x => Ξ x.1 x.2) = Φ.eval fun x => Θ x.1 x.2 := by
  obtain ⟨U, k⟩ := exists_openNormal_integral_commuting h
  have o : IsOpen (U.toSubgroup.comap pr : Set E) := U.isOpen.preimage D.c1
  have : CompactSpace (U.toSubgroup.comap pr) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  obtain ⟨Θ, a, b, c⟩ := D.fp (U.toSubgroup.comap pr) n (π.comp (Subgroup.subtype _)) (ρ.comp (pr.comp (Subgroup.subtype _))) (D.c2.comp continuous_subtype_val)
    (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact D.op _ o) (h.1.comp (D.c1.comp continuous_subtype_val)) (fun e => (k _ e.2).1)
    fun e m => (D.ine e m).elim (k _ e.2).2.1
  exact ⟨Θ, (nv_preimage_coe_iff _ o _ _ _ _).1 a, fun w P e => (nv_preimage_coe_iff _ o _ _ _ _).1 (b w P e), fun g Ξ e Φ l => c g Ξ ((nv_preimage_coe_iff _ o _ _ _ _).2 e) Φ
    fun T θ u v => l T θ u (by rintro _ ⟨q, rfl⟩; exact v _ fun e => (k _ e.2).2.2 q)⟩
omit [IsTopologicalGroup E] in
theorem exists_continuous_section_on_open_inertia₂ : ∃ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.E), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous s ∧ ∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B := by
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
theorem cyclotomicFrame_k2 (h : SurfaceGroupOuterActions.IsOuterRepresentation ρ) {H : Subgroup (padicInertiaSubgroup p)} {s : H →* X.E} (c : Continuous s) (hs : ∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B) {Θ}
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
theorem exists_section_with_diagonalizable_operators (se : SurfaceGroupOuterActions.SenTheoryOnInertia) : ∃ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.E) (Θ : Fam p X.E), IsInertiaSectionWithSenOperators s Θ ∧ IsRigidFamily₂ Θ ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (ρ : X.E →* Matrix n n ℚ_[p]), SurfaceGroupOuterActions.IsOuterRepresentation ρ →
    ∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ n ρ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) → EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) fun c P P' => P' = P * diagonal fun i => c ^ w i := by
  obtain ⟨H, s, o, c, hs⟩ := exists_continuous_section_on_open_inertia₂ D
  obtain ⟨Θ, a, b⟩ := se p H X.odd o
  have x : ∀ t, X.χ (s t) = cH t := fun t => by
    obtain ⟨a, e, b, c⟩ := hs t
    have d : r (π e) = t := by rw [← D.cm, b, a]
    rw [← b, D.chi e c (d ▸ t.1.2), d]; rfl
  refine ⟨H, s, fun ι _ _ ρ => Θ ι (ρ.comp s), ⟨o, c, x, ⟨fun ρ e => a.1 _ fun t => by rw [← x, ← e]; rfl, fun ι κ _ _ _ _ ρ ρ' u v => ⟨fun A e => (a.2 ι κ _ _ (u.comp c) (v.comp c)).1 A
    (c.tendsto' 1 1 (map_one _) e), fun r e => (a.2 ι κ _ _ (u.comp c) (v.comp c)).2 _ fun t => e _⟩⟩, fun ι _ _ ρ u => ((b ι _ (u.comp c)).1 _).2 rfl⟩, fun ι _ _ ρ Φ h l y m => ?_, fun ι _ _ ρ h => ?_⟩ <;>
    obtain ⟨T, t1, t2, t3⟩ := cyclotomicFrame_k1 D h <;> obtain rfl := ((b ι _ (h.1.comp c)).1 _).1 (cyclotomicFrame_k2 D h c hs t1)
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
variable {p : ℕ} [Fact p.Prime] {Q E Γ : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [Group Γ] [TopologicalSpace Γ] {g : ℕ} {a b : Fin g → Q} {r : Γ →* padicAbsGaloisGroup p} {B : Subgroup Γ} {In : Γ → Prop} {j : Q →* E} {κ : E →* MulAut Q} {π : E →* Γ}
theorem isBasePointData_inf_open [IsTopologicalGroup Γ] (P : isBasePointData r B In) (V : Subgroup Γ) (o : IsOpen (V : Set Γ)) : isBasePointData r (B ⊓ V) In := by
  have v : (V : Set Γ) ∈ nhds 1 := o.mem_nhds (one_mem V)
  refine ⟨P.cr, P.cl.inter (V.isClosed_of_isOpen o), fun s m => P.bi s m.1, fun U u => (P.nb _ (inter_mem u v)).mono fun t ⟨s, a, b, c⟩ => ⟨s, a.1, ⟨b, a.2⟩, c⟩,
    fun E n _ _ _ _ _ _ π ρ a b c d e => ?_⟩
  obtain ⟨Θ, x, y, z⟩ := P.fp E n π ρ a b c d e
  refine ⟨Θ, x.imp fun _ h => h.mono fun _ k m => k m.1, fun w T h => (y w T h).imp fun _ h => h.mono fun _ k m => k m.1, fun g Ξ h => z g Ξ (h.imp fun _ h => ?_)⟩
  filter_upwards [h, Continuous.tendsto' (f := fun e => g⁻¹ * π e * g) (by fun_prop) 1 1 (by simp) v] with _ k l m using k ⟨m, l⟩
theorem infinite_range_of_cyclotomicChar_mem {G : Type} [Group G] (hp : p ≠ 2) (χ : G →* ℤ_[p]ˣ) (S : Subgroup (padicAbsGaloisGroup p)) (h : (S : Set (padicAbsGaloisGroup p)) ∈ nhds 1) (c : ∀ t ∈ S, t ∈ padicInertiaSubgroup p → padicCyclotomicChar t ∈ χ.range) : Infinite χ.range := by
  obtain ⟨_, k⟩ := SenTheoryCharts.tb_holds₃ p hp ⟨_, Subgroup.isOpen_of_mem_nhds _ h⟩
  refine Set.infinite_coe_iff.2 fun n => ?_
  obtain ⟨ε, e, l⟩ := Metric.isOpen_iff.1 (((n.image Units.val).subset (Set.sdiff_subset (t := {1}))).isClosed.isOpen_compl) 1 (by simp)
  obtain ⟨t, ⟨x, y⟩, u, v, -⟩ := k ε e
  exact l (mem_ball_iff_norm.2 v) ⟨⟨_, c t x y, rfl⟩, by simpa using u⟩
theorem weights_and_no_finite_orbit_of_inertia (hA : C.LayerCohomology) (hE : C.SenEigenvectors) (se : SurfaceGroupOuterActions.SenTheoryOnInertia) (ww : SurfaceGroupOuterActions.WW) (nf : SurfaceGroupOuterActions.NoFixedCyclicClass) (hp : p ≠ 2) (hP : ProP p Q) (sf : IsProPSurfaceGroup p a b) (P : isBasePointData r B In) (cj : Continuous j) (ck : Continuous fun x : E × Q => κ x.1 x.2)
    (c : Continuous π) (op : IsOpenMap π) (i1 : ∀ e q, j (κ e q) = e * j q * e⁻¹) (i2 : ∀ q, κ (j q) = MulAut.conj q) (i3 : ∀ q, π (j q) = 1) (ine : ∀ e, In (π e) → ∃ q, κ e = κ (j q))
    (χ : E →* ℤ_[p]ˣ) (cχ : Continuous χ) (z1 : ∀ e, κ e = 1 → χ e = 1) (z2 : ∀ q, χ (j q) = 1) (z3 : ∀ e, π e ∈ B → r (π e) ∈ padicInertiaSubgroup p → χ e = padicCyclotomicChar (r (π e)))
    (h2 : ∀ (e : E) (l m : Q →* Multiplicative ℤ_[p]), Continuous l → Continuous m → om p (κ e ∘ a) (κ e ∘ b) l m = χ e * om p a b l m) (sm : ∀ e, e ∈ trivialModPSubgroup p κ)
    (N : ℕ) (hN : ∀ u v : Fin g → Q, (∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p u v l m = om p a b l m) →
      (∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ^ N ∣ (l (u i / a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l (v i / b i)).toAdd) →
      ∃ e, (r (π e) = 1 ∧ χ e = 1) ∧ ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (κ e (a i)) = l (u i) ∧ l (κ e (b i)) = l (v i)) :
    (∀ (O : OpenSubgroup Q) (f : O →* Multiplicative ℂ_[p]), Continuous f → (fun u => (f u).toAdd) ∈ Submodule.span ℂ_[p] {ψ : O → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧ ∃ m : ℕ, m ≤ 1 ∧
      ∀ᶠ e in nhds (1 : E), π e ∈ B → ∀ u v : O, (v : Q) = κ e u → ψ v = zC p (padicCyclotomicChar (r (π e))) ^ m * r (π e) • ψ u}) ∧
    ∀ x : Q, x ≠ 1 → ∀ U : OpenSubgroup E, ∃ e ∈ U, ∀ q, κ e x ∉ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure := by
  let K := (κ.prod (r.comp π)).ker
  let k : E ⧸ K →* MulAut Q := QuotientGroup.lift K κ fun _ m => congrArg Prod.fst m
  let rb : E ⧸ K →* padicAbsGaloisGroup p := QuotientGroup.lift K (r.comp π) fun _ m => congrArg Prod.snd m
  let x : E ⧸ K →* ℤ_[p]ˣ := QuotientGroup.lift K χ fun _ m => z1 _ (congrArg Prod.fst m)
  have oq := QuotientGroup.isOpenQuotientMap_mk (N := K)
  have c1 : Continuous fun x : (E ⧸ K) × Q => k x.1 x.2 := (oq.prodMap .id).continuous_comp_iff.1 ck
  have c2 : Continuous rb := oq.continuous_comp_iff.1 (P.cr.comp c)
  have ij : ∀ x, k x = 1 → rb x = 1 → x = 1 := oq.surjective.forall.2 fun e u v => (QuotientGroup.eq_one_iff e).2 (Prod.ext u v)
  let F : E ⧸ K → (Q → Q) × padicAbsGaloisGroup p := fun x => (k x, rb x)
  have cF : Continuous F := (continuous_pi fun q => c1.comp (Continuous.prodMk_left q)).prodMk c2
  have iF : Function.Injective F := fun x y e => inv_mul_eq_one.1 (ij _ (by simp [DFunLike.coe_injective (congrArg Prod.fst e : (k x : Q → Q) = k y)]) (by rw [map_mul, map_inv]; exact inv_mul_eq_one.2 (congrArg Prod.snd e)))
  have t2 : T2Space (E ⧸ K) := .of_injective_continuous iF cF
  have td : TotallyDisconnectedSpace (E ⧸ K) := ⟨isTotallyDisconnected_of_image cF.continuousOn iF (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have c3 : Continuous x := oq.continuous_comp_iff.1 cχ
  let X : SurfaceGroupOuterActions.Fr p :=
    { Q := Q, E := E ⧸ K, g := g, a := a, b := b, j := (QuotientGroup.mk' K).comp j, κ := k, G := rb.ker ⊓ x.ker, χ := x, odd := hp, pro := hP, sf := sf
      con := ⟨oq.continuous.comp cj, c3, c1⟩
      inn := oq.surjective.forall.2 fun e q => ⟨congrArg (QuotientGroup.mk' K) (i1 e q), i2 q, show r (π (j q)) = 1 by rw [i3, map_one], z2 q⟩
      geo := ⟨inferInstance, (isClosed_singleton.preimage c2).inter (isClosed_singleton.preimage c3), inf_le_right, infinite_range_of_cyclotomicChar_mem hp _ ((B.comap π).map (r.comp π)) (by
        filter_upwards [P.nb _ (op.isOpen_range.mem_nhds ⟨1, map_one π⟩)]
        rintro _ ⟨_, ⟨e, rfl⟩, m, rfl⟩; exact ⟨e, m, rfl⟩) (by rintro _ ⟨e, m, rfl⟩ h; exact ⟨e, z3 e m h⟩)⟩
      h2 := oq.surjective.forall.2 h2
      sm := oq.surjective.forall.2 sm
      op := ⟨N, fun u v x y => (hN u v x y).elim fun e m => ⟨e, m⟩⟩ }
  have D : isCyclotomicFrameBelow r B In (X := X) (QuotientGroup.mk' K) π rb := ⟨P, oq.continuous, c, c2, oq.surjective, op, fun _ => rfl, z3, fun _ m => m.1, ij, fun q => ⟨j q, rfl, i3 q⟩, ine⟩
  obtain ⟨H, s, Θ, pt, rg, ho⟩ := exists_section_with_diagonalizable_operators D se
  obtain ⟨w1, w2⟩ := ww p X H s Θ pt rg
  refine ⟨fun O f cf => ?_, fun x n U => ?_⟩
  · obtain ⟨O', le, st, -⟩ := (hA.1 p X O.toSubgroup).1 O.isOpen
    obtain ⟨-, d, ρ, φ, tf, hm⟩ := (hA.1 p X O').2 st
    obtain ⟨w, T, u, v⟩ := exists_diagonalization_weights_zero_neg_one hA hE pt w1 w2 tf hm
    exact mem_span_cyclotomic_eigenhoms hA tf hm O le _ D.c1 _ _ w u (ho _ ρ (hA.2 p X _ ρ φ O' tf hm).2.1 w T v) f cf
  · obtain ⟨_, ⟨e, m, rfl⟩, u⟩ := nf p X x n ⟨U.toSubgroup.map (QuotientGroup.mk' K), oq.isOpenMap _ U.isOpen⟩
    exact ⟨e, m, u⟩
end
end ProPGrothendieck.MarkedSurfaceGroups
