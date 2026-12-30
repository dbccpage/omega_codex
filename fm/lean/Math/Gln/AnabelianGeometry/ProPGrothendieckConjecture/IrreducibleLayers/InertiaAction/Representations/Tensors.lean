import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Representations.MapOfPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.AdmissibleFunctions.FiniteModule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Assembly.Part05

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj j_kernelConj)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open scoped Kronecker
section
variable {C W ι κ : Type} [Field C] [AddCommGroup W] [Module C W] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem x1_inv [Module.Finite C W] {u : (End C W)ˣ} (h : u.1.IsSemisimple) : u.inv.IsSemisimple := by
  obtain ⟨b, e⟩ := (LinearMap.mulLeft C (⟨u.1, Algebra.self_mem_adjoin_singleton C u.1⟩ : Algebra.adjoin C {u.1})).surjective_of_injective
    (fun a b e => Subtype.ext ((Units.mul_right_inj u).1 (congrArg Subtype.val e))) 1
  exact h.of_mem_adjoin_singleton ((show u.inv = b.1 from Units.inv_eq_of_mul_eq_one_right (congrArg Subtype.val e)) ▸ b.2)
variable (C ι κ) in
def tensorToDualHom₂ : (ι × κ → C) →ₗ[C] ((ι → C) →ₗ[C] C) →ₗ[C] κ → C := LinearMap.mk₂ C (fun x l k => l fun i => x (i, k)) (fun _ _ l => funext fun _ => map_add l _ _) (fun _ _ l => funext fun _ => map_smul l _ _) (fun _ _ _ => rfl) fun _ _ _ => rfl
theorem x1_T (M : Matrix ι ι C) (N : Matrix κ κ C) (x l) : tensorToDualHom₂ C ι κ (toLin' (M ⊗ₖ N) x) l = toLin' N (tensorToDualHom₂ C ι κ x (l ∘ₗ toLin' M)) := funext fun k => by
  change l _ = ∑ j, N k j • l _
  simp only [← map_smul, ← map_sum]
  refine congrArg l (funext fun i => ?_)
  simp only [toLin'_apply, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, kroneckerMap_apply, Finset.mul_sum, mul_assoc]
end
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {O O' : OpenSubgroup X.F} {W W' ι κ : Type} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup W'] [Module ℂ_[p] W']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : X.F → End ℂ_[p] W} {ρ' : X.F → End ℂ_[p] W'} (pz : IsSemisimplePoint ζ)
theorem x1_sep {Γ : Type} {T : Submodule ℂ_[p] (Γ → ℂ_[p])} {F : Γ → End ℂ_[p] (ι → ℂ_[p])} (h : ∀ i k, (fun e => LinearMap.toMatrix' (F e) i k) ∈ T) (l : Dual ℂ_[p] _) : (fun e => l (F e)) ∈ T :=
  dual_comp_mem_of_separating_family (fun z : ι × ι => entryLinearMap _ _ z.1 z.2 ∘ₗ LinearMap.toMatrix'.toLinearMap) (fun _ h => LinearMap.toMatrix'.map_eq_zero_iff.1 (Matrix.ext fun i k => h (i, k))) (fun z => h z.1 z.2) l
include pz
omit [DecidableEq ι] [DecidableEq κ] in
theorem baseChange_mul_functionalMatrix {r : X.E → Matrix ι ι ℚ_[p]} {r' : X.E → Matrix κ κ ℚ_[p]} {A : Matrix κ ι ℚ_[p]} (f : ∀ᶠ e in 𝓝 1, A * r e = r' e * A) : bc A * mz ζ r = mz ζ r' * bc A := by
  ext i j
  simp only [mul_apply, mz, of_apply, map_apply, mul_comm (ζ _), ← smul_eq_mul, ← map_smul, ← map_sum]
  refine point_apply_eq_of_eventuallyEq pz (f.mono fun x o => ?_)
  simpa [mul_apply, mul_comm, Algebra.smul_def] using congrArg (algebraMap ℚ_[p] ℂ_[p]) (congrFun (congrFun o i) j)
theorem exists_isSemisimpleConjugatingPair_of_rep (k1 : ProPGrothendieck.IR.J2.K1) (k2 : ProPGrothendieck.IR.J2.K2) {r : X.E → Matrix ι ι ℚ_[p]} (h : IsOpenSubgroupRepresentation r) : ∃ O z, IsSemisimpleConjugatingPair ζ O (rj r) z ∧ z.1 = toLin' (mz ζ r) := by
  classical
  obtain ⟨c1, c2, c3⟩ := k2 p X.E ζ ι r pz h
  obtain ⟨⟨-, c0⟩, -⟩ := k1 p X.E
  obtain ⟨U, c, o, m⟩ := h
  let O := U.comap X.M.j.toMonoidHom X.M.j.continuous
  have mO : ∀ y, y ∈ O ↔ X.M.j y ∈ U := fun _ => .rfl
  let Φ : Dual ℚ_[p] (Matrix ι ι ℚ_[p]) →ₗ[ℚ_[p]] X.F → ℚ_[p] := LinearMap.pi fun y => Dual.eval _ _ (if X.M.j y ∈ U then r (X.M.j y) else 0)
  have φ : ∀ l y, Φ l y = l (if X.M.j y ∈ U then r (X.M.j y) else 0) := fun _ _ => rfl
  have t : ∀ a ∈ U, ∀ b ∈ U, ∀ s : X.F → X.F, (∀ y, X.M.j (s y) = a * X.M.j y * b) → ∀ f ∈ Φ.range, f ∘ s ∈ Φ.range := by
    rintro a ha b hb s e _ ⟨l, rfl⟩
    refine ⟨l ∘ₗ LinearMap.mulLeftRight _ (r a, r b), funext fun y => ?_⟩
    by_cases q : X.M.j y ∈ U
    · simp [φ, e, q, mul_mem (mul_mem ha q) hb, m _ (mul_mem ha q) b hb, m a ha _ q]
    · simp [φ, e, q, mul_mem_cancel_right hb, mul_mem_cancel_left ha]
  have z : ∀ s : X.E → Matrix ι ι ℚ_[p], functionalOnModuleMaps ζ (fun e => (toLin' (bc (s e)) : End ℂ_[p] _)) = toLin' (mz ζ s) := fun s => LinearMap.toMatrix'.injective (Matrix.ext fun i k => by
    simpa [mz] using dual_apply_functionalOnModuleMaps (ζ := ζ) (fun e => (toLin' (bc (s e)) : End ℂ_[p] _)) (entryLinearMap _ _ i k ∘ₗ LinearMap.toMatrix'.toLinearMap))
  have d : coeffsMemCo p fun e => (toLin' (bc (r e)) : End ℂ_[p] _) := x1_sep fun i k => by simpa only [LinearMap.toMatrix'_toLin', map_apply] using c1 i k
  refine ⟨O, ⟨toLin' (mz ζ r), toLin' (mz ζ (r ·⁻¹)), (toLin'_mul ..).symm.trans (c2 ▸ toLin'_one), (toLin'_mul ..).symm.trans (mul_eq_one_comm.1 c2 ▸ toLin'_one)⟩,
    ⟨⟨⟨inferInstance, Φ.range, ⟨inferInstance, fun f q => ⟨?_, ?_, fun x a => ⟨t _ a 1 (one_mem U) (x * ·) (by simp) f q, t 1 (one_mem U) _ a (· * x) (by simp) f q⟩⟩,
      mem_of_superset U.mem_nhds_one fun e a => t e a _ (inv_mem a) _ (j_kernelConj X.M e)⟩, fun l => ?_⟩, by simp [rj, o]; rfl, fun x a y b => ?_⟩, c3, fun l y a => ?_⟩, rfl⟩
  · obtain ⟨l, rfl⟩ := q
    refine l.continuous_of_finiteDimensional.comp (Continuous.comp (g := fun e => if e ∈ U then r e else 0) (continuous_if (fun a h => (U.isClopen.frontier_eq.le h).elim) ?_ continuousOn_const) X.M.j.continuous)
    rwa [show closure {e | e ∈ U} = U from U.isClosed.closure_eq]
  · obtain ⟨l, rfl⟩ := q
    exact fun y a => (congrArg l (if_neg a)).trans l.map_zero
  · rw [Set.indicator_comp_of_zero l.map_zero]
    refine x1_sep (T := scalarExtendedSpan Φ.range) (F := (O : Set X.F).indicator (rj r)) (fun i k => Submodule.subset_span ⟨_, ⟨entryLinearMap _ _ i k, rfl⟩, funext fun y => ?_⟩) l
    by_cases q : X.M.j y ∈ U <;> simp [φ, q, mO, rj]
  · rw [rj, map_mul, m (X.M.j x) a (X.M.j y) b, bc, Matrix.map_mul, toLin'_mul]; rfl
  · have := congrArg l (functionalOnModuleMaps_mul pz (fun f m => (c0 f m).2.2) d (fun l => (c0 _ (d l)).1) 1 (rj r y) 1).2
    rw [dual_apply_functionalOnModuleMaps, z, z, one_mul, mul_one] at this
    refine this.symm.trans (point_eq_of_eventually_eq pz (mem_of_superset U.mem_nhds_one fun e b => congrArg l ?_))
    rw [one_mul, mul_one, rj, rj, j_kernelConj, m (e * X.M.j y) (mul_mem b a) _ (inv_mem b), m _ b (X.M.j y) a, bc, bc, bc, Matrix.map_mul, Matrix.map_mul, toLin'_mul, toLin'_mul]; rfl
variable (hp : p ≠ 2) (pk : ProPGrothendieck.IR.J2.ConjugatingPairFirstFacts)
include hp pk
theorem x1_nat {u u'} (a : IsInnerPart ζ O ρ u) (b : IsInnerPart ζ O' ρ' u') (ψ : W →ₗ[ℂ_[p]] W') (e : ∀ᶠ y in 𝓝 1, ψ ∘ₗ ρ y = ρ' y ∘ₗ ψ) : ψ ∘ₗ u.inv = u'.inv ∘ₗ ψ := by
  obtain ⟨T, t1, t2, t3⟩ := mem_nhds_iff.1 e
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one t2 t3
  have a' := (Pr_mono_and_Pi_iff pz hp pk a.1 (O' := O ⊓ O' ⊓ U.toOpenSubgroup) (inf_le_left.trans inf_le_left)).2.2 a
  have b' := (Pr_mono_and_Pi_iff pz hp pk b.1 (O' := O ⊓ O' ⊓ U.toOpenSubgroup) (inf_le_left.trans inf_le_right)).2.2 b
  have := (((pk p g n X _ hp ζ W pz W' ρ ρ' a'.1.1 b'.1.1).2 u u' a'.1).2.2.2 ψ (fun y m => t1 (hU m.2)) a').1 b'
  ext w
  exact (unit_end_inv_apply_val u' _).symm.trans (congrArg u'.inv ((LinearMap.congr_fun this _).symm.trans (congrArg ψ (unit_end_val_apply_inv u w))))
theorem x1_one (k3 : ProPGrothendieck.IR.J2.K3) (v1 : ProPGrothendieck.IR.J2.V1) (cf : TracesAreFixed ζ) : IsInnerPart ζ ⊤ o1 1 := by
  have r : IsAdmissibleRepresentation₂ (X := X) ⊤ o1 := ⟨(k3 p g n X ⊤ hp ℂ_[p] ℂ_[p] _ 0 0).1 _ (.inl (.const 1)), rfl, fun _ _ _ _ => rfl⟩
  have a := (v1 p g n X ⊤ hp ζ _ pz o1 cf ⟨inferInstance, r, fun V _ => top_unique fun f _ => (show f 1 • (1 : End ℂ_[p] ℂ_[p]) = f by ext; simp) ▸
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, one_mem V, rfl⟩)⟩).2 1 ⟨r, End.isSemisimple_id, Tr_const₂ pz 1⟩
  exact (((pk p g n X ⊤ hp ζ _ pz _ _ _ a.1.1 r).2 _ 1 a.1).2.2.2 (LinearMap.ringLmapEquivSelf ℂ_[p] ℂ_[p] ℂ_[p]).toLinearMap (fun _ _ => rfl) a).2 (LinearEquiv.bijective _) rfl
omit pz hp pk in
theorem x1_of (k1 : ProPGrothendieck.IR.J2.K1) (k2 : ProPGrothendieck.IR.J2.K2) (fn : ProPGrothendieck.IR.J2.NaturalFamilyIsPoint) (k3 : ProPGrothendieck.IR.J2.K3) (_ : ProPGrothendieck.IR.J2.K4) (pk : ProPGrothendieck.IR.J2.ConjugatingPairFirstFacts) (v1 : ProPGrothendieck.IR.J2.V1) (xc : ProPGrothendieck.IR.J2.InnerPartExistsMultiplicative) : ProPGrothendieck.IR.J2.X1 := by
  intro p _ g n X _ hp ζ _ _ _ pz cf
  have : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (r : X.E → Matrix ι ι ℚ_[p]), ∃ N : Matrix ι ι ℂ_[p], IsOpenSubgroupRepresentation r → End.IsSemisimple (toLin' (mz ζ r * N)) ∧ ∃ O u, IsInnerPart ζ O (rj r) u ∧ u.inv = toLin' N := fun ι _ _ r => by
    by_cases h : IsOpenSubgroupRepresentation r
    · obtain ⟨O, z, a, b⟩ := exists_isSemisimpleConjugatingPair_of_rep pz k1 k2 h
      obtain ⟨V, -, u, c, d⟩ := (xc p g n X O hp ζ _ pz _ _ _ a.1 a.1 cf z).1 a
      refine ⟨LinearMap.toMatrix' u.inv, fun _ => ⟨?_, V, u, c, (toLin'_toMatrix' _).symm⟩⟩
      rw [toLin'_mul, toLin'_toMatrix', ← b]
      exact a.2.1.mul_of_commute d.inv_left.symm.units_val (x1_inv c.1.2.1)
    · exact ⟨0, fun o => (h o).elim⟩
  choose N hN using this
  have o := x1_one pz hp pk k3 v1 cf
  have tj : Tendsto X.M.j (𝓝 1) (𝓝 1) := X.M.j.continuous.tendsto' 1 1 (map_one X.M.j)
  have gm : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {r : X.E →* Matrix ι ι ℚ_[p]}, Continuous r → IsOpenSubgroupRepresentation r := fun c => ⟨⊤, c.continuousOn, map_one _, fun _ _ _ _ => map_mul ..⟩
  have n1 : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {r r'} {A : Matrix κ ι ℚ_[p]}, IsOpenSubgroupRepresentation r → IsOpenSubgroupRepresentation r' → (∀ᶠ e in 𝓝 1, A * r e = r' e * A) → bc A * (mz ζ r * N ι r) = mz ζ r' * N κ r' * bc A :=
    fun {ι κ _ _ _ _ r r' A} h h' e => by
      obtain ⟨-, O, u, a, b⟩ := hN ι r h
      obtain ⟨-, O', u', a', b'⟩ := hN κ r' h'
      have := x1_nat pz hp pk a a' (toLin' (bc A)) ((tj.eventually e).mono fun y q => by rw [← toLin'_mul, ← toLin'_mul, ← Matrix.map_mul, q, Matrix.map_mul])
      rw [b, b', ← toLin'_mul, ← toLin'_mul, toLin'.injective.eq_iff] at this
      rw [← Matrix.mul_assoc, baseChange_mul_functionalMatrix pz e, Matrix.mul_assoc, this, Matrix.mul_assoc]
  have n2 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {r}, IsOpenSubgroupRepresentation r → (∀ᶠ y in 𝓝 1, r (X.M.j y) = 1) → N ι r = 1 := fun {ι _ _ r} h e => by
    obtain ⟨-, O, u, a, b⟩ := hN ι r h
    refine toLin'.injective (LinearMap.ext fun w => ?_)
    have := LinearMap.congr_fun (x1_nat pz hp pk o a (LinearMap.toSpanSingleton _ _ w) (e.mono fun y q => by simp [rj, q]; rfl)) 1
    rw [b] at this
    simpa using this.symm
  obtain ⟨ξ, z1, z2⟩ := fn p X.E (fun ι _ _ r => mz ζ r * N ι r) fun ι κ _ _ _ _ r r' c c' => ⟨(hN ι r (gm c)).1, by
    rw [n2 (gm continuous_const) (.of_forall fun _ => rfl), mul_one]
    ext i k
    change (ζ fun _ => algebraMap _ _ ((1 : Matrix ι ι ℚ_[p]) i k)) = _
    by_cases q : i = k <;> simp only [one_apply, q, if_true, if_false, map_one, map_zero]
    exacts [pz.1, ζ.map_zero], fun A e => n1 (gm c) (gm c') e, fun s e => by
    have c'' : Continuous s := continuous_matrix fun a b => ((c.matrix_elem a.1 b.1).mul (c'.matrix_elem a.2 b.2)).congr fun x => by rw [e]; rfl
    obtain ⟨-, O, u, a, b⟩ := hN ι r (gm c)
    obtain ⟨-, O', u', a', b'⟩ := hN κ r' (gm c')
    obtain ⟨-, V, v, d, d'⟩ := hN _ s (gm c'')
    have a := (Pr_mono_and_Pi_iff pz hp pk a.1 (O' := O ⊓ O') inf_le_left).2.2 a
    have a' := (Pr_mono_and_Pi_iff pz hp pk a'.1 (O' := O ⊓ O') inf_le_right).2.2 a'
    have o := (Pr_mono_and_Pi_iff pz hp pk o.1 (O' := O ⊓ O') le_top).2.2 o
    have f := (xc p g n X _ hp ζ _ pz _ _ _ a.1.1 o.1.1 cf u).2 1 a o
    have f := x1_nat pz hp pk d ((xc p g n X _ hp ζ _ pz _ _ _ f.1.1 a'.1.1 cf _).2 u' f a') (tensorToDualHom₂ _ ι κ) (.of_forall fun y => LinearMap.ext₂ fun x l => by
      change tensorToDualHom₂ _ ι κ (rj s y x) l = rj r' y (tensorToDualHom₂ _ ι κ x (l ∘ₗ rj r y⁻¹⁻¹))
      rw [inv_inv, ← x1_T, rj, e]
      exact congrArg (fun M => tensorToDualHom₂ _ ι κ (toLin' M x) l) (Matrix.ext fun _ _ => map_mul (algebraMap ℚ_[p] ℂ_[p]) _ _))
    rw [mul_kronecker_mul]
    refine congrArg₂ (· * ·) (Matrix.ext fun i k => ?_) (toLin'.injective (LinearMap.ext fun x => funext fun i => ?_))
    · exact (congrArg ζ (funext fun x => by rw [e]; exact map_mul (algebraMap ℚ_[p] ℂ_[p]) _ _)).trans (pz.2.2.1 _ ((k2 p X.E ζ ι r pz (gm c)).1 i.1 k.1) _ ((k2 p X.E ζ κ r' pz (gm c')).1 i.2 k.2))
    · have : tensorToDualHom₂ _ ι κ (v.inv x) (.proj i.1) = u'.inv (tensorToDualHom₂ _ ι κ x (.proj i.1 ∘ₗ u.inv)) := LinearMap.congr_fun₂ f x _
      rw [b, b', d', ← x1_T] at this
      exact congrFun this i.2⟩
  refine ⟨ξ, ⟨z1, fun m r h => ?_⟩, fun f a b => (Submodule.span_le (p := LinearMap.eqLocus ξ ζ)).2 ?_ ((k1 p X.E).2.1 _ (j_range_eq_pi_ker (X := X) ▸ MonoidHom.normal_ker _) f a b)⟩
  · obtain ⟨k, s, A, B, c, e, f⟩ := (k1 p X.E).2.2.1 m r h
    have := congrArg (bc B * ·) (n1 h (gm c) (f.mono fun _ => And.left))
    rw [← z2 _ s c, ← baseChange_mul_functionalMatrix z1 (f.mono fun _ => And.left)] at this
    simp only [← Matrix.mul_assoc, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul] at this
    obtain ⟨-, O, u, a, b⟩ := hN _ r h
    exact ⟨O, u, a, by rw [← this, toLin'_mul, ← b]; exact (u.inv_mul_cancel_right _).symm⟩
  rintro f ⟨m, r, i, k, c, e, q⟩
  have := z2 _ r c
  simp only [n2 (gm c) ((tj.eventually e).mono fun y h => h ⟨y, rfl⟩), mul_one] at this
  exact (point_apply_eq_of_eventuallyEq z1 q).trans ((congrFun (congrFun this i) k).trans (point_apply_eq_of_eventuallyEq pz q).symm)
end ProPGrothendieck.IR.J2
