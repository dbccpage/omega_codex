import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SemilinearExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Projection

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Filter Topology IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂)
open ProPGrothendieck.AbsoluteGenusZero.N (GaloisGroupOverLine)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {X : Mx (cy p K Ω) g n P E} {ι : Ω →+* Qb p} {Y : LocalTripod X ι}
  {F : Type} [Field F] [Algebra (Qb p) F] {u : F} {r : Ge (Qb p)⟮u⟯ →* Y.D} {k : IntermediateField ℚ_[p] (Qb p)} {f : GaloisGroupOverLine k u →* E} {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p}
variable (r f π) in
def k1L : Prop := FiniteDimensional ℚ_[p] k ∧ Continuous f ∧ ∀ γ, (f γ, π γ) ∈ PairsOverPlace X.π.toMonoidHom ι ∧ (∀ c, γ (algebraMap _ F c) = algebraMap _ F (π γ c)) ∧ ActsByRelation r γ.toRingEquiv fun d d' => ActionSendsTo X (f γ) (Y.i d) (Y.i d')
theorem k1_mk (γ : RingAut F) (a : γ u = u) (b : ∀ c ∈ k, γ (algebraMap (Qb p) F c) = algebraMap _ F c) : ∃ s : GaloisGroupOverLine k u, s.toRingEquiv = γ :=
  ⟨.ofRingEquiv (f := γ) fun z => em_eq (k := k) γ.toRingHom (.id F) (fun c => b c c.2) (by rintro _ rfl; exact a) z.2, rfl⟩
theorem k1_g0 {A B : Type} [Field A] [Field B] [Algebra A B] [CharZero B] [IsAlgClosed B] (h : Algebra.IsAlgebraic A B) : IsGalois A B := by
  have : CharZero A := (algebraMap A B).charZero
  have : IsAlgClosure A B := ⟨inferInstance, h⟩
  exact {}
theorem k1_u (γ : GaloisGroupOverLine k u) : γ u = u := γ.commutes ⟨u, mem_adjoin_simple_self k u⟩
theorem k1_gc (s : Ge (Qb p)⟮u⟯) (c : Qb p) : s.1 (algebraMap _ F c) = algebraMap _ F c := s.1.commutes (algebraMap _ (Qb p)⟮u⟯ c)
theorem k1_x {γ : RingAut F} {a v w : Ge (Qb p)⟮u⟯} (b : ∀ z, v.1 (γ z) = γ (a.1 z)) (c : ∀ z, w.1 (γ z) = γ (a.1 z)) : v = w := Subtype.ext (AlgEquiv.ext (γ.surjective.forall.2 fun z => (b z).trans (c z).symm))
variable [IsAlgClosed F] (fd : IsTripodField Y u r)
include fd
omit [IsAlgClosed F] in
theorem exists_cusp_preserving_mulAut_of_action {γ : RingAut F} {σ : RingAut (Qb p)} (a : γ u = u) (b : AbsoluteGenusZero.Og γ σ) : ∃ α : MulAut Y.D, (Continuous α ∧ ∀ y, α y ∈ ⋃₀ CuspGroups₄ Y.T ↔ y ∈ ⋃₀ CuspGroups₄ Y.T) ∧ (∀ c, ActsByRelation r γ c ↔ ∀ d, c d (α d)) ∧ ActsByRelation r γ⁻¹ fun y z => z = α⁻¹ y := by
  obtain ⟨κ, ⟨-, x⟩, -⟩ := fd.2.2.2 γ σ a b
  obtain ⟨C, mc⟩ := fd.1
  have cu : ∀ κ : AbsoluteGenusZero.CuspidalAut Y.T, ∀ y ∈ ⋃₀ CuspGroups₄ Y.T, κ.1.1 y ∈ ⋃₀ CuspGroups₄ Y.T := by
    rintro κ y ⟨_, rfl | ⟨i, q, rfl⟩, m⟩
    · exact ⟨_, .inl rfl, by rw [Set.mem_singleton_iff.1 m, map_one]; rfl⟩
    obtain ⟨t, rfl⟩ := m
    obtain ⟨j, w, e⟩ := (κ.1.2.2 ⟨_, i, q, fun _ => rfl⟩).2
    exact ⟨_, .inr ⟨j, w, rfl⟩, _, ((κ.2.2.2 ⟨_, i, q, fun _ => rfl⟩ t.toAdd).trans (e _)).symm⟩
  refine ⟨κ.1.1, ⟨κ.2.1, fun y => ⟨fun m => by simpa using cu κ⁻¹ _ m, cu κ y⟩⟩, fun c => ⟨fun h => mc.2.2.1.forall.2 fun s => (h s).elim fun v o => x s v o.1 ▸ o.2, fun h s =>
    (exists_galois_conj_adjoin γ σ b (by rintro _ rfl; exact a) s).imp fun v o => ⟨o, x s v o ▸ h _⟩⟩, fun s => (exists_galois_conj_adjoin γ⁻¹ σ⁻¹ (fun c => γ.symm_apply_eq.2 (by rw [b]; exact congrArg _ (σ.apply_symm_apply c).symm))
      (by rintro _ rfl; exact γ.symm_apply_eq.2 a.symm) s).imp fun v o => ⟨o, ?_⟩⟩
  rw [x v s fun z => γ.symm_apply_eq.1 ((o (γ z)).symm.trans (congrArg v.1 (γ.symm_apply_apply z)))]; simp
theorem eq_of_proj_eq_of_conj_agree_on_leaf (p2 : p ≠ 2) {e e'} (a : X.π e = X.π e') (b : ∀ d, ∃ y, ActionSendsTo X e (Y.i d) y ∧ ActionSendsTo X e' (Y.i d) y) : e = e' := by
  obtain ⟨C, mc⟩ := fd.1
  obtain ⟨q, hq⟩ := (X.ex (e⁻¹ * e')).1 (by simp [a])
  have c : ∀ d, q * Y.i d * q⁻¹ = Y.i d := fun d => X.inj (by
    obtain ⟨y, s, t⟩ := b d
    rw [map_mul, map_mul, map_inv, hq, mul_inv_rev, mul_assoc _ e', mul_assoc, ← mul_assoc _ e'⁻¹, ← show _ = e' * _ * _ from t, show X.j y = _ from s]; group)
  obtain ⟨w, rfl⟩ := Y.nm q fun d => ⟨d, (c d).symm⟩
  obtain ⟨s, rfl⟩ := mc.2.2.1 w
  obtain ⟨v, v1, v2⟩ := (A.central_rootsOfUnity_inertia_properties mc p2).1 (s.1.restrictScalars _) fun v => ⟨s * v * s⁻¹, fun z => congrArg (fun w => s.1 (v.1 w)) (s.1.symm_apply_apply z), Y.inj (by simp [c])⟩
  rw [← show v = s from Subtype.ext (AlgEquiv.ext v1), v2, map_one, map_one] at hq
  exact inv_mul_eq_one.1 hq.symm
omit [IsAlgClosed F] in
theorem k1_tr : Transcendental (Qb p) u := fun o => by
  obtain ⟨C, mc⟩ := fd.1
  have := isAlgebraic_adjoin_simple o.isIntegral
  exact zero_ne_one (trdeg_eq_zero.symm.trans mc.1.2.1)
theorem k1_gal : IsGalois k⟮u⟯ F := by
  obtain ⟨C, mc⟩ := fd.1
  have := mc.1.2.2.2.1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (Qb p) F).injective
  let T := algebraicClosure k⟮u⟯ F
  have le : (Qb p)⟮u⟯ ≤ T.toSubfield.toIntermediateField fun c => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap.tower_top _) :=
    adjoin_simple_le_iff.2 (T.algebraMap_mem ⟨u, mem_adjoin_simple_self k u⟩)
  have : Algebra.IsAlgebraic T F := ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic (R := (Qb p)⟮u⟯) z).tower_top_of_subalgebra_le (A := (Qb p)⟮u⟯.toSubalgebra) le⟩
  exact k1_g0 (Algebra.IsAlgebraic.trans _ T _)
variable (p2 : p ≠ 2) (l : k1L r f π)
include l
theorem continuous_galois_projection : Continuous π := have := k1_gal (k := k) fd; e1_cont _ fun t z => ((e1_gal (algebraMap _ F z)).eventually_eq t).mono fun s o => (algebraMap _ F).injective (by rwa [← (l.2.2 _).2.1, ← (l.2.2 _).2.1])
theorem exists_lift_of_fixes_base_field {σ : padicAbsGaloisGroup p} (h : ∀ c ∈ k, σ c = c) : ∃ γ, π γ = σ := by
  obtain ⟨γ, a, b⟩ := (AbsoluteGenusZero.ex_holds _ F σ.toRingEquiv).2 u u (k1_tr fd) (k1_tr fd)
  obtain ⟨s, rfl⟩ := k1_mk γ a fun c m => (b c).trans (congrArg _ (h c m))
  exact ⟨s, AlgEquiv.ext fun c => (algebraMap _ F).injective (((l.2.2 s).2.1 c).symm.trans (b c))⟩
include p2
theorem k1_ge {γ : GaloisGroupOverLine k u} {s : Ge (Qb p)⟮u⟯} (e : ∀ z, γ z = s.1 z) : π γ = 1 ∧ f γ = X.j (Y.i (r s)) := by
  have a : π γ = 1 := AlgEquiv.ext fun c => (algebraMap _ F).injective (((l.2.2 γ).2.1 c).symm.trans ((e _).trans (k1_gc s c)))
  obtain ⟨C, mc⟩ := fd.1
  refine ⟨a, eq_of_proj_eq_of_conj_agree_on_leaf fd p2 (Eq.trans (AlgEquiv.ext fun y => ι.injective (((l.2.2 γ).1 y).trans (by rw [a]; rfl))) ((X.ex _).2 ⟨_, rfl⟩).symm) (mc.2.2.1.forall.2 fun t => ?_)⟩
  obtain ⟨v, v1, v2⟩ := (l.2.2 γ).2.2 t
  exact ⟨_, v2, by rw [k1_x v1 (w := s * t * s⁻¹) fun z => by simp [e]]; simp [ActionSendsTo]⟩
theorem exists_geometric_of_proj_eq_one {γ : GaloisGroupOverLine k u} (h : π γ = 1) : ∃ s : Ge (Qb p)⟮u⟯, (∀ z, γ z = s.1 z) ∧ f γ = X.j (Y.i (r s)) :=
  ⟨⟨.ofRingEquiv (f := γ.toRingEquiv) fun z => em_eq (k := Qb p) γ.toRingEquiv.toRingHom (.id F) (fun c => ((l.2.2 γ).2.1 c).trans (by rw [h]; rfl)) (by rintro _ rfl; exact k1_u γ) z.2, AbsoluteGenusZero.algEquiv_mem_geometricGroup _⟩, fun _ => rfl, (k1_ge fd p2 l fun _ => rfl).2⟩
omit p2 [IsAlgClosed F] in
theorem normalizes_range_leaf_inclusion (γ) : ActionSetCondition X (f γ) (Set.range Y.i) := by
  obtain ⟨C, mc⟩ := fd.1
  have : ∀ γ x y, ActionSendsTo X (f γ) x y → x ∈ Set.range Y.i → y ∈ Set.range Y.i := by
    rintro γ _ y c ⟨d, rfl⟩
    obtain ⟨s, rfl⟩ := mc.2.2.1 d
    exact ((l.2.2 γ).2.2 s).elim fun v o => ⟨_, X.inj (o.2.trans c.symm)⟩
  exact fun x y c => ⟨this γ x y c, this γ⁻¹ y x (by rw [ActionSendsTo, show X.j y = _ from c]; simp [mul_assoc])⟩
theorem k1_on {e σ} (a : (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι) (b : ActionSetCondition X e (Set.range Y.i)) (h : ∀ c ∈ k, σ c = c) : ∃ γ, f γ = e ∧ π γ = σ := by
  obtain ⟨γ, rfl⟩ := exists_lift_of_fixes_base_field fd l h
  obtain ⟨q, hq⟩ := (X.ex ((f γ)⁻¹ * e)).1 (by rw [map_mul, map_inv, inv_mul_eq_one]; exact AlgEquiv.ext fun y => ι.injective (((l.2.2 γ).1 y).trans (a y).symm))
  obtain ⟨w, rfl⟩ := Y.nm q fun d => by
    obtain ⟨y, o⟩ := (X.ex (e * X.j (Y.i d) * e⁻¹)).1 (by simp [(X.ex _).2 ⟨Y.i d, rfl⟩])
    exact (normalizes_range_leaf_inclusion fd l γ _ y (by rw [ActionSendsTo, o, map_mul, map_mul, map_inv, hq]; group)).2 ((b _ y o).1 ⟨d, rfl⟩)
  obtain ⟨C, mc⟩ := fd.1
  obtain ⟨s, rfl⟩ := mc.2.2.1 w
  obtain ⟨t, ht⟩ := k1_mk (k := k) (u := u) s.1.toRingEquiv (s.1.commutes ⟨u, mem_adjoin_simple_self _ u⟩) fun c _ => k1_gc s c
  obtain ⟨t1, t2⟩ := k1_ge fd p2 l (DFunLike.congr_fun ht)
  exact ⟨γ * t, by rw [map_mul, t2, hq, mul_inv_cancel_left], by rw [map_mul, t1, mul_one]⟩
theorem exists_finite_level_containing_root (U : OpenSubgroup E) (hU : ∀ d, X.j (Y.i d) ∈ U) (ζ : Qb p) : ∃ (k' : IntermediateField ℚ_[p] (Qb p)) (j : GaloisGroupOverLine k' u →* GaloisGroupOverLine k u), k1L r (f.comp j) (π.comp j) ∧ ζ ∈ k' ∧ (∀ γ, (∀ z, j γ z = γ z) ∧ f (j γ) ∈ U) ∧
    ∀ γ, f γ ∈ U → π γ ζ = ζ → γ ∈ j.range := by
  have := k1_gal (k := k) fd
  have pc := continuous_galois_projection fd l
  have := l.1
  let A := U.toSubgroup.comap f ⊓ (MulAction.stabilizer _ ζ).comap π
  have oA : IsOpen (A : Set (GaloisGroupOverLine k u)) := (U.isOpen.preimage l.2.1).inter ((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) ζ).preimage pc)
  have cA : IsClosed (A.map π : Set (padicAbsGaloisGroup p)) := ((A.isClosed_of_isOpen oA).isCompact.image pc).isClosed
  have kA : π.ker ≤ A := fun γ o => ⟨(exists_geometric_of_proj_eq_one fd p2 l o).elim fun s h => show f γ ∈ U from h.2 ▸ hU _, show π γ ζ = ζ by rw [show π γ = 1 from o]; rfl⟩
  have fx := InfiniteGalois.fixingSubgroup_fixedField ⟨A.map π, cA⟩
  have le : k ≤ fixedField (A.map π) := fun c m => by
    rintro ⟨_, γ, -, rfl⟩
    exact (algebraMap _ F).injective (((l.2.2 γ).2.1 c).symm.trans (γ.commutes (algebraMap k k⟮u⟯ ⟨c, m⟩)))
  generalize fixedField (A.map π) = k' at fx le
  replace fx : k'.fixingSubgroup = A.map π := fx
  have mA : ∀ γ, γ ∈ A ↔ ∀ c ∈ k', π γ c = c := fun γ => by rw [← IntermediateField.mem_fixingSubgroup_iff, fx, ← Subgroup.mem_comap, Subgroup.comap_map_eq_self kA]
  choose j hj using fun γ : GaloisGroupOverLine k' u => k1_mk (k := k) γ.toRingEquiv (k1_u γ) fun c m => γ.commutes (algebraMap k' k'⟮u⟯ ⟨c, le m⟩)
  have j1 : ∀ γ z, j γ z = γ z := fun γ => DFunLike.congr_fun (hj γ)
  have := k1_gal (k := k') fd
  let J : GaloisGroupOverLine k' u →* GaloisGroupOverLine k u := .mk' j fun a b => AlgEquiv.ext fun z => by simp [j1]
  refine ⟨k', J, ⟨(InfiniteGalois.isOpen_iff_finite k').1 ?_, l.2.1.comp (e1_cont J fun t z => ((e1_gal z).eventually_eq t).mono fun s o => (j1 s z).trans (o.trans (j1 t z).symm)), fun γ =>
    ⟨(l.2.2 _).1, fun c => (j1 γ _).symm.trans ((l.2.2 _).2.1 c), hj γ ▸ (l.2.2 (j γ)).2.2⟩⟩, InfiniteGalois.fixedField_fixingSubgroup k' ▸ ?_, fun γ => ⟨j1 γ, ((mA _).2 fun c m => (algebraMap _ F).injective
      (((l.2.2 _).2.1 c).symm.trans ((j1 γ _).trans (γ.commutes (algebraMap k' k'⟮u⟯ ⟨c, m⟩))))).1⟩, fun γ a b => ?_⟩
  · have := A.quotient_finite_of_isOpen oA
    have := k.fixingSubgroup.quotient_finite_of_isOpen k.fixingSubgroup_isOpen
    have : (A.map π).FiniteIndex := ⟨by
      rw [Subgroup.index_map, sup_eq_left.2 kA]
      exact mul_ne_zero Subgroup.index_ne_zero_of_finite (ne_zero_of_dvd_ne_zero Subgroup.index_ne_zero_of_finite (Subgroup.index_dvd_of_le (H := k.fixingSubgroup) fun σ m => exists_lift_of_fixes_base_field fd l fun c n => m ⟨c, n⟩))⟩
    exact fx ▸ (A.map π).isOpen_of_isClosed_of_finiteIndex cA
  · rw [fx]; rintro ⟨_, γ, m, rfl⟩; exact m.2
  obtain ⟨s, hs⟩ := k1_mk (k := k') γ.toRingEquiv (k1_u γ) fun c m => ((l.2.2 γ).2.1 c).trans (congrArg _ ((mA γ).1 ⟨a, b⟩ c m))
  exact ⟨s, AlgEquiv.ext fun z => (j1 s z).trans (DFunLike.congr_fun hs z)⟩
end ProPGrothendieck.MotivicMarkedExtensions.G
