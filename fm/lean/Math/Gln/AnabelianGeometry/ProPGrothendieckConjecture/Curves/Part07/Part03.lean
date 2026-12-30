import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.CharacterStabilizer

noncomputable section
namespace ProPGrothendieck.CurveTowers.M
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Module
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {K κ Ω E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (Qb p) Ω] [Group E] {Y : ClosedProPSurfaceGroup p}
section
variable {M : IntermediateField (Qb p) Ω} (ι : κ →+* Qb p) (h : Ge M →* Y.Q) (j : Y.Q →* E) (π : E →* (κ ≃ₐ[K] κ))
def ringAutActsAs (γ : RingAut Ω) (e : E) : Prop := ExtendsImageOnConstants ι π γ e ∧ ActsByRelation h γ fun y z => j z = e * j y * e⁻¹
variable {ι h j π}
theorem ci_mul {γ γ' e e'} (a : ringAutActsAs ι h j π γ e) (b : ringAutActsAs ι h j π γ' e') : ringAutActsAs ι h j π (γ * γ') (e * e') := by
  obtain ⟨⟨g, c, d⟩, a⟩ := a
  obtain ⟨⟨g', c', d'⟩, b⟩ := b
  refine ⟨⟨g * g', fun z => (congrArg γ (c' z)).trans (c _), fun z => by rw [map_mul, AlgEquiv.mul_apply, d, d']; rfl⟩, fun u => ?_⟩
  obtain ⟨v, v1, v2⟩ := b u
  obtain ⟨w, w1, w2⟩ := a v
  exact ⟨w, fun z => (w1 _).trans (congrArg γ (v1 z)), by simp only [w2, v2, mul_inv_rev, mul_assoc]⟩
variable (ji : Function.Injective j) (pk : π.ker = j.range)
include pk
theorem ci_ge (u : Ge M) : ringAutActsAs ι h j π u.1.toRingEquiv (j (h u)) :=
  ⟨⟨1, fun c => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (isAlgebraic_algebraMap c), fun y => by rw [show π (j (h u)) = 1 from pk.ge ⟨_, rfl⟩]; rfl⟩,
    fun v => ⟨u * v * u⁻¹, fun z => congrArg (fun w => u.1 (v.1 w)) (u.1.symm_apply_apply z), by simp⟩⟩
include ji
theorem ci_emb : Function.Injective fun e => (π e, fun y => e * j y * e⁻¹) := fun e e' o => by
  obtain ⟨c, w⟩ := pk.le (π.eq_iff.1 (congrArg Prod.fst o))
  rw [AbsoluteGrothendieck.NodalSurfaceGroup.as_center (fun N o _ => Y.pro ⟨N, o⟩) (isProPSurfaceGroup_surfaceSystem_top Y.sf) (c := c) fun s => ji (by
    have : e * j s * e⁻¹ = e' * j s * e'⁻¹ := congrFun (congrArg Prod.snd o) s
    rw [map_mul, map_mul, w, mul_assoc, mul_inv_eq_iff_eq_mul.1 this]
    group), map_one] at w
  exact (inv_mul_eq_one.1 w.symm).symm
theorem ringAutActsAs_unique (hs : Function.Surjective h) {γ e e'} (a : ringAutActsAs ι h j π γ e) (b : ringAutActsAs ι h j π γ e') : e = e' := by
  obtain ⟨⟨g, c, d⟩, a⟩ := a
  obtain ⟨⟨g', c', d'⟩, b⟩ := b
  refine ci_emb ji pk (Prod.ext (AlgEquiv.ext fun y => ι.injective ((algebraMap _ Ω).injective (by rw [d, d', ← c, c']))) (funext (hs.forall.2 fun u => ?_)))
  obtain ⟨v, v1, v2⟩ := b u
  obtain ⟨w, w1, w2⟩ := a u
  obtain rfl : v = w := Subtype.ext (AlgEquiv.ext (γ.surjective.forall.2 fun z => (v1 z).trans (w1 z).symm))
  exact w2.symm.trans v2
end
theorem exists_character_stabilizer_action (O : OpenSubgroup Y.Q) (ψ : O.toSubgroup →* ℂ_[p]) : ∃ (Δ : Subgroup (MulAut Y.Q)) (c : Δ →* MulAut O.toSubgroup),
    (∀ α, α ∈ Δ ↔ Continuous α ∧ ∀ x : O.toSubgroup, ∃ y : O.toSubgroup, y.1 = α x ∧ ψ y = ψ x) ∧ (∀ α y, (c α y).1 = α.1 y) ∧ ∀ α x, ψ (c α x) = ψ x := by
  have : O.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let Δ : Subgroup (MulAut Y.Q) :=
    { carrier := {α | Continuous α ∧ ∀ x : O.toSubgroup, ∃ y : O.toSubgroup, y.1 = α x ∧ ψ y = ψ x}
      one_mem' := ⟨continuous_id, fun x => ⟨x, rfl, rfl⟩⟩
      mul_mem' := fun {α β} u v => ⟨u.1.comp v.1, fun x => by
        obtain ⟨y, e, f⟩ := v.2 x
        obtain ⟨z, e', f'⟩ := u.2 y
        exact ⟨z, by rw [e', e]; rfl, f'.trans f⟩⟩
      inv_mem' := fun {α} u => ⟨Continuous.continuous_symm_of_equiv_compact_to_t2 (f := α.toEquiv) u.1, fun x => by
        have m := AbsoluteGenusZero.mulAut_inv_mem_of_finiteIndex O.toSubgroup α (fun z m => by obtain ⟨y, e, -⟩ := u.2 ⟨z, m⟩; exact e ▸ y.2) x.2
        obtain ⟨y, e, f⟩ := u.2 ⟨_, m⟩
        obtain rfl : y = x := Subtype.ext (by simpa using e)
        exact ⟨⟨_, m⟩, rfl, f.symm⟩⟩ }
  obtain ⟨c, hc⟩ := l1_res (.id _) O.toSubgroup Δ fun α u z m => by obtain ⟨y, e, -⟩ := u.2 ⟨z, m⟩; exact (show y.1 = α z from e) ▸ y.2
  replace hc : ∀ α y, (c α y).1 = α.1 y := hc
  exact ⟨Δ, c, fun _ => .rfl, hc, fun α x => by obtain ⟨y, e, f⟩ := α.2.2 x; rwa [show c α x = y from Subtype.ext ((hc _ _).trans e.symm)]⟩
def ciF (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] : (Ω ≃ₐ[L] Ω) →* RingAut Ω := .mk' AlgEquiv.toRingEquiv fun _ _ => rfl
variable [IsAlgClosed Ω] {B : Finset Ω} {h : Ge (adjoin (Qb p) (B : Set Ω)) →* Y.Q} (gh : HyperbolicCurves.IsProPCurveGroup p ∅ h)
include gh
theorem ci_act {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] (φ : A →* RingAut Ω) (h1 : ∀ a, ∀ z ∈ B, φ a z = z)
    (h2 : ∀ a, ∃ g : RingAut (Qb p), ∀ c, φ a (algebraMap _ Ω c) = algebraMap _ Ω (g c)) (h3 : ∀ z, IsLocallyConstant (φ · z)) : ∃ (g : A →* RingAut (Qb p)) (ρ : A →* MulAut Y.Q),
      (∀ a c, φ a (algebraMap _ Ω c) = algebraMap _ Ω (g a c)) ∧ (∀ z, IsOpen {a | g a z = z}) ∧ (Continuous fun z : A × Y.Q => ρ z.1 z.2) ∧ ∀ a c, ActsByRelation h (φ a) c ↔ ∀ y, c y (ρ a y) := by
  choose g c using h2
  have i := (algebraMap (Qb p) Ω).injective
  obtain ⟨ρ, r⟩ := e1_act gh φ (fun x z o => (adjoin_le_iff (T := ((adjoin (Qb p) (B : Set Ω)).toSubfield.comap (φ x : Ω →+* Ω)).toIntermediateField
      fun c' => show φ x _ ∈ adjoin (Qb p) (B : Set Ω) from (c x c').symm ▸ IntermediateField.algebraMap_mem _ _)).2
      (fun z o => show φ x z ∈ adjoin (Qb p) (B : Set Ω) from (h1 x z o).symm ▸ subset_adjoin _ _ o) o)
    (fun x z o => by obtain ⟨w, rfl⟩ := e1_alg.1 o; exact c x w ▸ isAlgebraic_algebraMap _) h3
  refine ⟨.mk' g fun a b => RingEquiv.ext fun z => i (by rw [← c, map_mul, RingAut.mul_apply, c, c]; rfl), ρ, c, fun z => ?_, r⟩
  convert (h3 (algebraMap _ Ω z)).isOpen_fiber (algebraMap _ Ω z) using 1
  exact Set.ext fun a => i.eq_iff.symm.trans (Eq.congr_left (c a z).symm)
variable [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [IsAlgClosure K κ] {ι : κ →+* Qb p} {j : Y.Q →* E} {π : E →* (κ ≃ₐ[K] κ)}
  (jc : Continuous j) (ji : Function.Injective j) (pc : Continuous π) (pk : π.ker = j.range)
include jc ji pc pk
theorem ci_loc (L : Type) [Field L] [Algebra L Ω] [Algebra.IsAlgebraic L Ω] (h1 : ∀ γ : Ω ≃ₐ[L] Ω, (∀ z ∈ B, γ z = z) ∧ ∃ e, ringAutActsAs ι h j π γ.toRingEquiv e) :
    ∃ f : (Ω ≃ₐ[L] Ω) →* E, Continuous f ∧ ∀ γ, ringAutActsAs ι h j π γ.toRingEquiv (f γ) := by
  choose h1 f hf using h1
  obtain ⟨-, ρ, -, -, c, r⟩ := ci_act gh (ciF L Ω) h1 (fun a => (hf a).1.imp fun _ o => o.1) e1_gal
  have : Algebra.IsAlgebraic K κ := IsAlgClosure.isAlgebraic
  have := krullTopology_t2 (K := K) (L := κ)
  refine ⟨.mk' f fun a b => ringAutActsAs_unique ji pk gh.2.2.1 (hf _) (ci_mul (hf a) (hf b)), (Continuous.isClosedEmbedding (pc.prodMk (continuous_pi fun y => by fun_prop)) (ci_emb ji pk)).isInducing.continuous_iff.2
    (Continuous.prodMk (e1_cont _ fun t z => ((e1_gal (algebraMap _ Ω (ι z))).eventually_eq t).mono fun s o => ι.injective ((algebraMap _ Ω).injective ?_)) (continuous_pi fun y => ?_)), hf⟩
  · exact (((compatible_iff_isAlgebraic_eq_and_algebraMap_eq ι π _ _).1 (hf s).1).2 z).trans (o.trans (((compatible_iff_isAlgebraic_eq_and_algebraMap_eq ι π _ _).1 (hf t).1).2 z).symm)
  · exact (jc.comp (c.comp (Continuous.prodMk_left y))).congr fun a => (r a _).1 (hf a).2 y
theorem ci_fld (lo : ∀ γ : RingAut Ω, (∀ z ∈ B, γ z = z) → (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) → ∃ e, ringAutActsAs ι h j π γ e)
    (W : OpenSubgroup E) (ζ : Ω) : ∃ (L : Subfield Ω) (B₀ : Finset Ω), L = Subfield.closure (B₀ ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) Ω (algebraMap _ _ c)) ∧ ζ ∈ L ∧ (∀ z ∈ B, z ∈ L) ∧
      Algebra.IsAlgebraic L Ω ∧ ∀ γ : RingAut Ω, (∀ z ∈ L, γ z = z) ↔ (∀ z ∈ B, γ z = z) ∧ (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) ∧
        γ ζ = ζ ∧ ∃ e ∈ W, ringAutActsAs ι h j π γ e := by
  have al := gh.1.2.2.2.1
  let _ := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  let F := adjoin ℚ_[p] (B : Set Ω)
  let N := (algebraicClosure F Ω).toSubfield.toIntermediateField (K := Qb p) fun c =>
    mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) c).algHom (IsScalarTower.toAlgHom ℚ_[p] (Qb p) Ω)).tower_top F)
  have l : adjoin (Qb p) (B : Set Ω) ≤ N := adjoin_le_iff.2 fun z o => (algebraicClosure F Ω).algebraMap_mem ⟨z, subset_adjoin _ _ o⟩
  have : Algebra.IsAlgebraic (algebraicClosure F Ω) Ω := ⟨fun z => (al.1 z).tower_top_of_subalgebra_le (A := (adjoin (Qb p) (B : Set Ω)).toSubalgebra) (B := N.toSubalgebra) l⟩
  have : Algebra.IsAlgebraic F Ω := .trans _ (algebraicClosure F Ω) _
  have := isGalois_of_isAlgClosed_of_charZero F
  have b1 : ∀ γ : Ω ≃ₐ[F] Ω, ∀ z ∈ B, γ z = z := fun γ z o => γ.commutes ⟨z, subset_adjoin _ _ o⟩
  obtain ⟨f, fc, hf⟩ := ci_loc gh jc ji pc pk F fun γ => ⟨b1 γ, lo _ (b1 γ) fun c => γ.commutes (algebraMap ℚ_[p] F c)⟩
  have o : IsOpen ((W.toSubgroup.comap f ⊓ MulAction.stabilizer _ ζ : Subgroup _) : Set (Ω ≃ₐ[F] Ω)) := (W.isOpen.preimage fc).inter (stabilizer_isOpen_of_isIntegral ζ)
  let G : ClosedSubgroup (Ω ≃ₐ[F] Ω) := ⟨_, Subgroup.isClosed_of_isOpen _ o⟩
  have e := InfiniteGalois.fixingSubgroup_fixedField G
  have f1 : FiniteDimensional F (fixedField G.1) := (InfiniteGalois.isOpen_iff_finite _).1 (by rw [e]; exact o)
  have : Algebra.EssFiniteType ℚ_[p] F := essFiniteType_iff.2 ⟨_, rfl⟩
  obtain ⟨B₀, hB⟩ := (essFiniteType_iff (K := (fixedField G.1).restrictScalars ℚ_[p])).1 (.comp ℚ_[p] F (fixedField G.1))
  have a0 : Algebra.IsAlgebraic (fixedField G.1) Ω := Algebra.IsAlgebraic.tower_top (K := F) _
  refine ⟨(fixedField G.1).toSubfield, B₀, (congrArg (·.toSubfield) hB).symm.trans (by rw [adjoin_toSubfield, Set.union_comm]; rfl), fun g => g.2.2, fun z m g => b1 g z m, a0,
    fun γ => ⟨fun m => ?_, fun ⟨o1, o2, o3, e, m, r⟩ z n => ?_⟩⟩
  · let s : Ω ≃ₐ[F] Ω := .ofRingEquiv (f := γ) fun z => m _ ((fixedField G.1).algebraMap_mem z)
    have : s ∈ G.1 := e.le ((mem_fixingSubgroup_iff _ _).2 m)
    exact ⟨b1 s, fun c => s.commutes (algebraMap ℚ_[p] F c), this.2, _, this.1, hf s⟩
  · let s : Ω ≃ₐ[F] Ω := .ofRingEquiv (f := γ) fun z => (adjoin_le_iff (T := (RingHom.eqLocusField (γ : Ω →+* Ω) (RingHom.id Ω)).toIntermediateField o2)).2 o1 z.2
    exact n ⟨s, show f s ∈ W from ringAutActsAs_unique ji pk gh.2.2.1 r (hf s) ▸ m, o3⟩
omit jc ji pc pk
theorem ci_psi (O : OpenSubgroup Y.Q) (ψ : O.toSubgroup →* ℂ_[p]) (o : IsOpen (ψ.ker : Set O.toSubgroup)) (C : IntermediateField (Qb p) Ω)
    (hC : ∀ z, z ∈ C ↔ ∀ u, h u ∈ ψ.ker.map O.toSubgroup.subtype → u.1 z = z) : Cv C ∅ ∧ ∃ (i : Ge C →* Ge (adjoin (Qb p) (B : Set Ω))) (f : Ge C →* ψ.ker)
      (Ψ : AbsoluteGenusZero.continuousAdditiveSubmodule p (∅ : Set ψ.ker) ≃ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => C), (∀ t x, (i t).1 x = t.1 x) ∧ (∀ s, (f s).1.1 = h (i s)) ∧ ∀ l s, (l 0).1 s = (Ψ.symm l).1 (f s) := by
  have ie := O.isOpen.isOpenEmbedding_subtypeVal.comp o.isOpenEmbedding_subtypeVal
  obtain ⟨L, i, h', ⟨cv, c1, c2, c3⟩, je, hj, -, hL⟩ := exists_curve_group_of_openSubgroup gh ⟨ψ.ker.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ o⟩
  obtain rfl : C = L := SetLike.ext fun z => (hC z).trans (hL z).symm
  have := cv.2.2.2.1
  have := compactSpace_Ge C
  obtain ⟨f, hf⟩ := fin_grp ((Subgroup.subtype _).comp h') (O.toSubgroup.subtype.comp ψ.ker.subtype) ie.injective fun s => let ⟨x, a, b⟩ := (h' s).2; ⟨⟨x, a⟩, b⟩
  replace hf : ∀ s, (f s).1.1 = (h' s).1 := hf
  have fc : Continuous f := ie.isInducing.continuous_iff.2 ((continuous_subtype_val.comp c1).congr fun s => (hf s).symm)
  have fs : Function.Surjective f := fun x => let ⟨s, e⟩ := c2 ⟨_, x.1, x.2, rfl⟩; ⟨s, ie.injective ((hf s).trans (congrArg Subtype.val e))⟩
  have fk : ∀ s, f s = 1 ↔ s ∈ MaxProPUnramifiedKernel C ∅ p := fun s => by rw [← c3, MonoidHom.mem_ker, Subtype.ext_iff, Subtype.ext_iff, hf, Subtype.ext_iff]; rfl
  obtain ⟨Ψ, hΨ⟩ := AbsoluteGenusZero.exists_linearEquiv_curveHomProduct (p := p) C ∅ f ⟨fun l ⟨a, b, _⟩ => ⟨a.comp fc, fun x y => by simp [b], fun x m => by simpa [(fk x).2 m] using b 1 1⟩, fs.injective_comp_right.injOn, fun l ⟨a, b, c⟩ => by
    obtain ⟨q, q1, q2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift f (.mk' (fun y => Multiplicative.ofAdd (l y)) b) fc fs a fun s m => c s ((fk s).1 m)
    exact ⟨q, ⟨q1, map_mul q, by simp⟩, funext q2⟩⟩
  exact ⟨cv, i, f, Ψ, je, fun s => (hf s).trans (hj s), hΨ⟩
theorem character_part_on_group_and_curve (O : OpenSubgroup Y.Q) (ψ : O.toSubgroup →* ℂ_[p]) (o : IsOpen (ψ.ker : Set O.toSubgroup)) (C : IntermediateField (Qb p) Ω)
    (hC : ∀ z, z ∈ C ↔ ∀ u, h u ∈ ψ.ker.map O.toSubgroup.subtype → u.1 z = z) (θ : ℂ_[p]) (q₀ : O.toSubgroup) (hq : θ * ψ q₀ = 1) (hn : ∀ d, ∃ n : ℕ, ψ d = θ ^ n) :
    Cv C ∅ ∧ ∃ (Δ : Subgroup (MulAut Y.Q)) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Δ →* End ℂ_[p] H) (τ : Δ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => C)) (Φ : H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => C),
    (∀ α, α ∈ Δ ↔ Continuous α ∧ ∀ x : O.toSubgroup, ∃ y : O.toSubgroup, y.1 = α x ∧ ψ y = ψ x) ∧ (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ d x, l (MulAut.conjNormal d x) = ψ d * l x) ∧
    (∀ (α : Δ) (l : H) (x y : ψ.ker), y.1.1 = α.1 x.1 → (η α l).1 y = l.1 x) ∧ Function.Injective Φ ∧ (∀ α l, Φ (η α l) = τ α (Φ l)) ∧
    (∀ δ : Δ, (∀ q, δ.1 q = q₀ * q * q₀.1⁻¹) → Φ.range = (τ δ).eigenspace θ) ∧ ∀ (α : Δ) (γ : RingAut Ω) (g : Qb p → Qb p), (∀ c, γ (algebraMap _ Ω c) = algebraMap _ Ω (g c)) →
      ActsByRelation h γ (fun y z => z = α.1 y) → ActsByRelation h γ⁻¹ (fun y z => z = α.1⁻¹ y) → AbsoluteGenusZero.IsCurvePermutingAction (fun _ : Fin 1 => C) g 1 (fun _ => γ) (τ α) := by
  obtain ⟨cv, i, f, Ψ, je, hf, hΨ⟩ := ci_psi gh O ψ o C hC
  obtain ⟨Δ, c, hΔ, hc, cψ⟩ := exists_character_stabilizer_action O ψ
  obtain ⟨H, η, τ, Φ, a1, a2, a3, a4, a5, a6⟩ := AbsoluteGenusZero.character_part_of_additive_maps_on_ker ψ ∅ c (fun α => continuous_induced_rng.2 ((((hΔ _).1 α.2).1.comp continuous_subtype_val).congr fun y => (hc α y).symm)) cψ
    (fun _ _ m => m) Ψ θ q₀ hq hn
  have kp : ∀ (α : Δ) γ, ActsByRelation h γ (fun y z => z = α.1 y) → ∀ z, γ z ∈ C → z ∈ C := fun α γ x z m => (hC z).2 fun u ⟨y, a, b⟩ => by
    obtain ⟨v, v1, v2⟩ := x u
    exact γ.injective ((v1 z).symm.trans ((hC _).1 m v ⟨c α y, (cψ α y).trans a, (hc _ _).trans ((congrArg α.1 b).trans v2.symm)⟩))
  refine ⟨cv, Δ, H, η, τ, Φ, hΔ, a1, fun α l x y e => a2 α l x y (Subtype.ext (e.trans (hc _ _).symm)), a3, a4, fun δ e => (a5 δ fun q => Subtype.ext ((hc _ _).trans (e q.1))).1,
    fun α γ g og x x' => ?_⟩
  have k : ∀ l (s t : Ge C), (∀ z, t.1 (γ z) = γ (s.1 z)) → (τ α l 0).1 t = (l 0).1 s := fun l s t e => by
    rw [hΨ, hΨ]
    refine a6 α l (f s) (f t) (Subtype.ext ?_)
    obtain ⟨v, v1, v2⟩ := x (i s)
    rw [hc, hf, hf, ← v2, show i t = v from Subtype.ext (AlgEquiv.ext (γ.surjective.forall.2 fun z => by rw [v1, je, je, e]))]
  have k' : ∀ z, γ z ∈ C ↔ z ∈ C := fun z => ⟨kp α γ x z, fun m => kp α⁻¹ γ⁻¹ x' _ (by rwa [show γ⁻¹ (γ z) = z from γ.symm_apply_apply z])⟩
  exact Fin.forall_fin_one.2 ⟨og, k', k⟩
end ProPGrothendieck.CurveTowers.M
