import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {Q : Type} [Group Q] [TopologicalSpace Q] {h : ProPGrothendieck.Ge M →* Q}
def q2K (h : ProPGrothendieck.Ge M →* Q) (φ : MulAut Q) : Prop := ∀ O : OpenSubgroup Q, ∀ ψ ∈ HodgeTateWeightZeroPart p h O.toSubgroup, pl p φ.toMonoidHom O.toSubgroup ψ ∈ HodgeTateWeightZeroPart p h _
variable [IsTopologicalGroup Q] {C} (G : IsProPCurveGroup p C h)
include G
omit [IsTopologicalGroup Q] in
theorem q2_k {α β : MulAut Q} (ca : Continuous α) (cb : Continuous β.symm) {J : Set Q} (w0 : ∀ O : OpenSubgroup Q, ∀ ψ ∈ HodgeTateWeightZeroPart p h O.toSubgroup, ∀ y, y.1 ∈ J → ψ y = 0) (aJ : ∀ y ∈ J, α y ∈ J) (H : ∀ (O : OpenSubgroup Q) (c : O.toSubgroup → ℂ_[p]), Continuous c → (∀ a b, c (a * b) = c a + c b) → (∀ y, y.1 ∈ J → c y = 0) →
    ∀ᶠ s in fixingFiniteSetFilter X.Ω, (∀ x : ℚ_[p], s (algebraMap (Qb p) _ (algebraMap _ _ x)) = algebraMap (Qb p) _ (algebraMap _ _ x)) → ∃ κ : MulAut Q, ActsByRelation h s (κ · = ·) ∧
      ∀ y z z' : O.toSubgroup, α z = κ (α y) → β z' = κ (β y) → c z = c z') : q2K h (α * β⁻¹) := fun O ψ m => by
  refine (Submodule.span_le.2 ?_ : _ ≤ (HodgeTateWeightZeroPart p h _).comap (LinearMap.funLeft ℂ_[p] ℂ_[p] fun u : O.toSubgroup.comap (α * β⁻¹).toMonoidHom => (⟨_, u.2⟩ : O.toSubgroup))) m
  rintro l ⟨c1, c2, S, K⟩
  obtain ⟨T, t⟩ := ((H (O.comap α.toMonoidHom ca) (pl p α.toMonoidHom _ l) (c1.comp ((ca.comp continuous_subtype_val).subtype_mk _))
    (fun x y => (congrArg l (Subtype.ext (map_mul α _ _))).trans (c2 _ _)) fun y o => w0 O l (Submodule.subset_span ⟨c1, c2, S, K⟩) _ (aJ _ o)).and (eventually_inv_mul_mem_openSubgroup G O)).and (show ∀ᶠ s in fixingFiniteSetFilter X.Ω, ∀ z ∈ S, s z = z from ⟨S, fun _ a => a⟩)
  refine Submodule.subset_span ⟨c1.comp (((ca.comp cb).comp continuous_subtype_val).subtype_mk _), fun x y => (congrArg l (Subtype.ext (map_mul (α * β⁻¹) _ _))).trans (c2 _ _),
    T, fun s hs σ cσ hσ u v a b o ha hb => ?_⟩
  obtain ⟨⟨t1, t2⟩, t3⟩ := t s.toRingEquiv hs
  obtain ⟨κ, k1, k2⟩ := t1 fun x => by rw [← IsScalarTower.algebraMap_apply]; exact s.commutes x
  have e : κ a = b := ha ▸ hb ▸ q2_u k1 o
  obtain ⟨u', e'⟩ := G.2.2.1 ((α * β⁻¹) a)
  obtain ⟨v', f, f'⟩ := k1 u'
  have m : h v' ∈ O := by
    rw [← f', e']
    exact (mul_mem_cancel_left (inv_mem (show (α * β⁻¹) a ∈ O from a.2))).1 (t2 κ k1 _)
  refine Eq.trans ?_ (K s t3 σ cσ hσ u' v' ⟨_, a.2⟩ ⟨_, m⟩ f e' rfl)
  refine (k2 ⟨β.symm a, a.2⟩ ⟨α.symm (h v'), show α _ ∈ O by rwa [α.apply_symm_apply]⟩ ⟨β.symm b, b.2⟩ (by rw [α.apply_symm_apply, ← f', e']; rfl) (by simp [e])).symm.trans
    (congrArg l (Subtype.ext (α.apply_symm_apply _)))
variable [T2Space Q]
theorem exists_algEquiv_compatible_of_mulAut (th : HyperbolicCurves.NonabelianMapGeometricIff) (hp : p ≠ 2) {x y : Q} (n : x * y ≠ y * x) (uq : ∀ θ : X.Ω ≃ₐ[Qb p] X.Ω, CarriesHomTo θ h h → ∀ z ∈ M, θ z = z) {φ : MulAut Q} (c : Continuous φ) (c' : Continuous φ.symm) (k : q2K h φ) : ∃ θ : X.Ω ≃ₐ[Qb p] X.Ω, CarriesHomTo θ (φ ∘ h) h := by
  have w : ∀ {φ : Q →* Q} {f : M →ₐ[Qb p] M} {θ : X.Ω ≃ₐ[Qb p] X.Ω}, (∀ z : M, θ z = f z) → (∀ u u' : ProPGrothendieck.Ge M, (∀ x, u.1 (θ x) = θ (u'.1 x)) → φ (h u) = h u') → CarriesHomTo θ (φ ∘ h) h :=
    fun {φ f θ} a b u => (e2_w θ.toRingEquiv (fun z m => (a ⟨z, m⟩ ▸ (f _).2 : θ (⟨z, m⟩ : M) ∈ M)) u).imp fun v e => ⟨e, (b u v e).symm⟩
  obtain ⟨-, O, ψ, a, b, d⟩ := (th p X.Ω _ _ M M C C h h (.id _) hp G G continuous_id ⟨x, y, n⟩).2 ⟨.id _ _, ⟨.refl, fun _ => rfl, fun u v e => congrArg h (geometric_group_ext e)⟩,
    fun f ⟨θ, a, b⟩ => AlgHom.ext fun z => Subtype.ext ((a z).symm.trans (uq θ (w a b) z z.2))⟩
  obtain ⟨f, ⟨θ, a, b⟩, -⟩ := (th p X.Ω _ _ M M C C h h φ.toMonoidHom hp G G c ⟨x, y, fun e => n (φ.injective e)⟩).1 ⟨k, O.comap φ.symm.toMonoidHom c', pl p φ.symm.toMonoidHom _ ψ,
    a.comp ((c'.comp continuous_subtype_val).subtype_mk _), fun x y => (congrArg ψ (Subtype.ext (map_mul φ.symm _ _))).trans (b _ _), fun m => d (by
      have : ∀ (A B : Subgroup Q) (e : A = B) (l : A → ℂ_[p]) (l' : B → ℂ_[p]), (∀ x : A, l x = l' ⟨x, e ▸ x.2⟩) → l ∈ HodgeTateWeightZeroPart p h A → l' ∈ HodgeTateWeightZeroPart p h B := by
        rintro A _ rfl l l' e
        rw [funext e]
        exact id
      exact this _ _ (SetLike.ext fun x => show φ.symm (φ x) ∈ O ↔ x ∈ O by rw [φ.symm_apply_apply]) _ _ (fun x => congrArg ψ (Subtype.ext (φ.symm_apply_apply _))) m)⟩
  exact ⟨θ, w a b⟩
theorem exists_openSubgroup_algEquiv_fixes (fl : CuspFillingLemma) (ri : HomologyModPRigidity) (hp : p ≠ 2) (l : LayerWithFilledCusps h) : ∃ N : OpenSubgroup Q, ∀ (θ : X.Ω ≃ₐ[Qb p] X.Ω) (φ : Q → Q), (∀ y, y⁻¹ * φ y ∈ N) → CarriesHomTo θ (φ ∘ h) h → ∀ z ∈ M, θ z = z := by
  obtain ⟨fe, ⟨C', 𝓙, m⟩, g⟩ := l.fe
  obtain ⟨⟨_, Y, t, t1, _, _⟩, L, k, rfl, a, b, c, -⟩ := fl p X.Ω l.P l.L C' l.r l.x l.k 𝓙 hp fe m g ⟨⊤, inferInstanceAs (⊤ : Subgroup _).Normal⟩
  obtain ⟨cq, on⟩ := l.on G
  have : Finite {f : l.P →* Multiplicative (ZMod (p ^ 1)) // IsLocallyConstant f} := .of_injective (fun f => f.1 ∘ l.x) fun f f' e =>
    Subtype.ext ((fe.2 _ (.of_card (n := 1) (by simp)) _).unique ⟨f.2, e⟩ ⟨f'.2, rfl⟩)
  refine ⟨⟨((⨅ f : {f : l.P →* Multiplicative (ZMod (p ^ 1)) // IsLocallyConstant f}, f.1.ker).comap l.q).map l.O.toSubgroup.subtype, l.O.isOpen.isOpenMap_subtype_val _ (by
    rw [Subgroup.coe_comap, Subgroup.coe_iInf]; exact (isOpen_iInter_of_finite fun f => f.2.isOpen_fiber 1).preimage cq)⟩, fun θ φ n o z w => (θ.symm_apply_eq.1 (ri p X.Ω Y L k b θ.symm (fun u => ?_) z ((a z).2 fun u _ => u.1.commutes ⟨z, l.le w⟩))).symm⟩
  obtain ⟨u₁, e₁⟩ := exists_geometric_element_eq_ringEquiv (M := l.L) u.1.toRingEquiv fun z w => u.1.commutes ⟨z, (a z).2 fun u _ => u.1.commutes ⟨z, w⟩⟩
  obtain ⟨u₀, m₀, e₀⟩ := on u₁
  obtain ⟨v₀, f₀, d⟩ := o u₀
  obtain ⟨y, s, i⟩ := n (h u₀)
  replace i : h v₀ = h u₀ * y := d.trans (inv_mul_eq_iff_eq_mul.1 i.symm)
  have m₁ : h v₀ ∈ l.O := i ▸ mul_mem m₀ y.2
  obtain ⟨v₁, f₁⟩ := exists_geometric_element_eq_ringEquiv (M := l.L) v₀.1.toRingEquiv fun z w => (l.lk.1 z).1 w _ m₁
  obtain ⟨v, f⟩ := exists_geometric_element_eq_ringEquiv (M := L) v₁.1.toRingEquiv fun z w => (a z).1 w _ trivial
  refine ⟨v, fun z => (f _).trans ((f₁ _).trans (θ.eq_symm_apply.2 ((f₀ _).symm.trans ((e₀ _).trans ((e₁ _).trans (congrArg u.1 (θ.apply_symm_apply z))))))), fun r => ?_⟩
  let ι : l.P →* (⊤ : Subgroup l.P) := (MonoidHom.id _).codRestrict ⊤ fun _ => trivial
  have : k v = k u * t (ι (l.q y)) := (c v₁ v trivial fun z => (f z).symm).symm.trans ((congrArg t (Subtype.ext (show l.k v₁ = l.k u₁ * l.q y by
    rw [← l.lk.2 u₀ u₁ m₀ e₀, ← l.lk.2 v₀ v₁ m₁ fun z => (f₁ z).symm, ← map_mul]; exact congrArg _ (Subtype.ext i)))).trans ((map_mul t (ι _) (ι _)).trans (congrArg (· * _) (c u₁ u trivial e₁))))
  rw [this, map_mul, toAdd_mul, add_sub_cancel_left, ← pow_one (p : ℤ_[p]), ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
  exact Subgroup.mem_iInf.1 s ⟨(PadicInt.toZModPow 1).toAddMonoidHom.toMultiplicative.comp (r.toMonoidHom.comp (t.comp ι)), (MeasureValuedCocycles.isLocallyConstant_toZModPow₉ 1).comp_continuous (r.continuous.comp (t1.comp (continuous_id.subtype_mk _)))⟩
theorem exists_open_inner_of_q2K (th : HyperbolicCurves.NonabelianMapGeometricIff) (fl : CuspFillingLemma) (ri : HomologyModPRigidity) (hp : p ≠ 2) {x y : Q} (o : x * y ≠ y * x) (l : LayerWithFilledCusps h) : ∃ N : OpenSubgroup Q, ∀ φ : MulAut Q, Continuous φ → Continuous φ.symm → (∀ y, y⁻¹ * φ y ∈ N) → q2K h φ → ∃ d, ∀ y, d * φ y * d⁻¹ = y := by
  refine (exists_openSubgroup_algEquiv_fixes G fl ri hp l).imp fun N hN n c c' k a => ?_
  obtain ⟨θ, a⟩ := exists_algEquiv_compatible_of_mulAut G th hp o (fun θ => hN θ id (by simp)) c c' a
  obtain ⟨d, hd⟩ := exists_geometric_element_eq_ringEquiv (M := M) θ.toRingEquiv (hN θ n k a)
  replace hd : ∀ x, d.1 x = θ x := hd
  refine ⟨h d, G.2.2.1.forall.2 fun u => ?_⟩
  obtain ⟨v, v1, v2⟩ := a u
  have e : u * d = d * v := geometric_group_ext fun x => by rw [geometric_group_mul_apply, geometric_group_mul_apply, hd, hd, v1]
  rw [show n (h u) = h v from v2.symm, ← map_mul, ← e, map_mul, mul_inv_cancel_right]
end
theorem q2_of (th : HyperbolicCurves.NonabelianMapGeometricIff) (fl : CuspFillingLemma) (ri : HomologyModPRigidity) (ka : FieldMapsAct) (w0 : W0) : Q2 := by
  rintro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji πc - ker - lo ⟨l₀⟩ al
  obtain ⟨G, x₁, x₂, na⟩ := q2_gh mc
  obtain ⟨T₀, -, ka⟩ := ka p Ω Q M C r x h 𝓘 hp fe mc
  have : T2Space Q := .of_injective_continuous ji jc
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  have := G.1.2.2.2.1
  have := IsAlgClosure.isAlgebraic (R := K) (K := κ)
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  let X : ClosedCurveField p := { Ω := Ω, dim := klT.symm.trans G.1.2.1, ζ := ζ, ep := hζ }
  have : j.range.Normal := ker ▸ inferInstance
  choose k hk using fun e : E => show ∃ k : MulAut Q, ∀ y, j (k y) = e * j y * e⁻¹ from
    ⟨((j.ofInjective ji).trans (MulAut.conjNormal e)).trans (j.ofInjective ji).symm, fun y => congrArg Subtype.val ((j.ofInjective ji).apply_symm_apply _)⟩
  have kc : Continuous fun x : E × Q => k x.1 x.2 := (jc.isClosedEmbedding ji).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hk]; fun_prop)
  have sy : ∀ {φ : MulAut Q}, Continuous φ → Continuous φ.symm := fun {φ} c => c.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv)
  have cl : ∀ x, IsClosed {e | π e x = x} := fun x => (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := K) x)).preimage πc
  have pa : ∀ x, ∀ᶠ γ in fixingFiniteSetFilter Ω, ∀ e, ExtendsImageOnConstants ι π γ e → π e x = x := fun x => ⟨{algebraMap _ Ω (ι x)}, fun γ m e ⟨g, c, d⟩ =>
    ι.injective ((d x).trans ((algebraMap _ Ω).injective ((c _).symm.trans (m _ (by simp)))))⟩
  have rg : ∀ e, (∀ x, π e x = x) → ∃ q, j q = e := fun e m => ker.le (AlgEquiv.ext m)
  have pj : ∀ {γ : RingAut Ω} {e} q, ExtendsImageOnConstants ι π γ e → ExtendsImageOnConstants ι π γ (j q * e) := fun q ⟨g, c, d⟩ => ⟨g, c, fun y => by rw [map_mul, show π (j q) = 1 from ker.ge ⟨q, rfl⟩, one_mul, d]⟩
  have op : ∀ (U : Set E) (R : Q → Prop), IsOpen U → IsOpen {e | ∃ q, R q ∧ j q * e ∈ U} := fun U R o => by
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun q => isOpen_const.inter (o.preimage (continuous_const_mul _))
  have lu : ∀ U : Set E, IsOpen U → 1 ∈ U → ∀ᶠ s in fixingFiniteSetFilter Ω, (∀ x : ℚ_[p], s (algebraMap (Qb p) _ (algebraMap _ _ x)) = algebraMap (Qb p) _ (algebraMap _ _ x)) →
      ∃ e ∈ U, ExtendsImageOnConstants ι π s e ∧ ActsByRelation h s (k e · = ·) := fun U o m => by
    have := eventually_mem_open_of_iInter_closed_subset (F := fixingFiniteSetFilter Ω) (t := fun i : OpenSubgroup Q × Q × κ => {e | i.2.1⁻¹ * k e i.2.1 ∈ i.1} ∩ {e | π e i.2.2 = i.2.2}) (P := fun s e => ExtendsImageOnConstants ι π s e ∧ ActsByRelation h s (k e · = ·))
      (fun i => (i.1.isClosed.preimage (f := fun e => i.2.1⁻¹ * k e i.2.1) (by fun_prop)).inter (cl _)) (op U (· ∈ Subgroup.center Q) o) (fun e m => by
        obtain ⟨q, rfl⟩ := rg e fun x => (m (⊤, 1, x)).2
        refine ⟨q⁻¹, inv_mem (Subgroup.mem_center_iff.2 fun y => by_contra fun n => ?_), by simpa⟩
        obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := y⁻¹ * k (j q) y)) fun e => n (ji (by
          have := hk (j q) y
          rw [← inv_mul_eq_one.1 (Set.mem_singleton_iff.1 e).symm] at this
          rw [map_mul, map_mul, ← eq_mul_inv_iff_mul_eq, ← this]))
        exact hN (m (N.toOpenSubgroup, y, 0)).1 rfl) fun i => ((eventually_inv_mul_mem_openSubgroup (X := X) G i.1).and (pa i.2.2)).mono fun s c e d => ⟨c.1 _ d.2 _, c.2 e d.1⟩
    refine (this.and lo).mono fun s c f => ?_
    obtain ⟨e, d, x⟩ := c.2 f
    obtain ⟨q, z, m⟩ := c.1 e ⟨d, fun u => (x u).imp fun v w => ⟨w.1, ji ((hk ..).trans w.2.symm)⟩⟩
    refine ⟨_, m, pj q d, fun u => (x u).imp fun v w => ⟨w.1, ji ?_⟩⟩
    rw [hk, mul_inv_rev, ← mul_assoc, mul_assoc (j q), mul_assoc (j q), ← w.2, ← map_mul, ← Subgroup.mem_center_iff.1 z, map_mul, mul_inv_cancel_right]
  obtain ⟨N, hN⟩ := exists_open_inner_of_q2K (X := X) G th fl ri hp na l₀
  obtain ⟨U, u, o, m⟩ := eventually_nhds_iff.1 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e y => y⁻¹ * k e y ∈ N) fun y _ =>
    (N.isOpen.preimage (continuous_snd.inv.mul kc)).mem_nhds (show y⁻¹ * k 1 y ∈ N by rw [show k 1 y = y from ji (by simp [hk]), inv_mul_cancel]; exact N.one_mem))
  refine (((eventually_mem_open_of_iInter_closed_subset cl (op U (fun _ => True) o) (fun e m => let ⟨q, c⟩ := rg e m; ⟨q⁻¹, trivial, by simpa [c]⟩) pa).and (show ∀ᶠ γ in fixingFiniteSetFilter Ω, _ from ⟨T₀, fun γ o g => ka γ g o⟩)).and
    (eventually_inv_mul_mem_openSubgroup (X := X) G N)).mono fun γ ⟨⟨c1, c2⟩, c3⟩ e P => ?_
  obtain ⟨q, -, m⟩ := c1 e P
  obtain ⟨g, g1, g2⟩ := pj q P
  obtain ⟨α, ca, xa, aJ⟩ := c2 g g1
  have ee : e = (j q)⁻¹ * (j q * e) := by simp
  generalize j q * e = f at m g2 ee
  have cb : Continuous (k f) := by fun_prop
  have H : ∀ (O : OpenSubgroup Q) (c : O.toSubgroup → ℂ_[p]), Continuous c → (∀ a b, c (a * b) = c a + c b) → (∀ y, y.1 ∈ ⋃₀ 𝓘 → c y = 0) →
      ∀ᶠ s in fixingFiniteSetFilter Ω, (∀ x : ℚ_[p], s (algebraMap (Qb p) _ (algebraMap _ _ x)) = algebraMap (Qb p) _ (algebraMap _ _ x)) → ∃ l : MulAut Q, ActsByRelation h s (l · = ·) ∧
        ∀ y z z' : O.toSubgroup, α z = l (α y) → k f z' = l (k f y) → c z = c z' := fun O c c1 c2 c4 => by
    obtain ⟨S, V, A⟩ := al O
    refine ((lu {x | f⁻¹ * x * f ∈ V} (V.isOpen.preimage (f := fun x => f⁻¹ * x * f) (by fun_prop)) (by simp)).and
      (show ∀ᶠ s in fixingFiniteSetFilter Ω, ∀ z ∈ S, s (γ z) = γ z from ⟨S.image γ, fun s w z m => w _ (Finset.mem_image_of_mem _ m)⟩)).mono fun s w r => ?_
    obtain ⟨d, m, ⟨t, t1, t2⟩, x⟩ := w.1 r
    refine ⟨k d, x, fun y z z' e1 e2 => ?_⟩
    obtain ⟨u, hu⟩ := G.2.2.1 y
    obtain ⟨v, v1, v2⟩ := A ((γ.trans s).trans γ.symm) _ m (fun z m => γ.symm_apply_eq.2 (w.2 z m)) ⟨(g.trans t).trans g.symm,
      fun c => γ.symm_apply_eq.2 (by simp [g1, t1]), fun y => g.eq_symm_apply.2 (by simp [← g2, ← t2])⟩ u
    obtain ⟨u', a1, a2⟩ := xa u
    obtain ⟨v', b1, b2⟩ := xa v
    refine v2 c ⟨c1, c2, c4⟩ y z z' hu (α.injective ?_) ?_
    · rw [e1, ← hu, a2, b2]
      refine (q2_u (X := X) x (γ.surjective.forall.2 fun z => ?_)).symm
      have := congrArg γ (v1 z)
      rw [← b1] at this
      simpa [a1] using this
    · have := congrArg j e2
      rw [hk, hk, hk] at this
      rw [eq_inv_mul_iff_mul_eq.2 (mul_inv_eq_iff_eq_mul.1 this)]
      group
  have cc : Continuous (α * (k f)⁻¹ : MulAut Q) := ca.comp (sy cb)
  obtain ⟨d, hd⟩ := hN _ cc (sy cc) ((k f).surjective.forall.2 fun y => by simpa [mul_assoc] using mul_mem (inv_mem (u f m y trivial)) (c3 α xa y))
    (q2_k (X := X) G ca (sy cb) (w0 p Ω Q M C r x h 𝓘 hp fe mc) (fun y => (aJ y).2) H)
  refine ⟨q⁻¹ * d, fun u => (xa u).imp fun v w => ⟨w.1, ?_⟩⟩
  have : d * h v * d⁻¹ = k f (h u) := by simpa [w.2] using hd (k f (h u))
  beta_reduce
  rw [show q⁻¹ * d * h v * (q⁻¹ * d)⁻¹ = q⁻¹ * (d * h v * d⁻¹) * q by group, this, map_mul, map_mul, hk, ee, map_inv]
  group
end ProPGrothendieck.CurveTowers.A
