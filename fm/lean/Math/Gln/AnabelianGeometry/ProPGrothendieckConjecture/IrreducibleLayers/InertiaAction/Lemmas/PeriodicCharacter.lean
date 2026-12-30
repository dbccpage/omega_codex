import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Tripod
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.Main

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Kronecker Classical
theorem isOfFinOrder_character_of_period {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {H : Subgroup (padicInertiaSubgroup p)} (o : IsOpen (H : Set (padicInertiaSubgroup p))) (η : H →* ℤ_[p]ˣ) (U : OpenSubgroup H) {u : ℂ_[p]} (n : u ≠ 0)
    (h : ∀ s ∈ U, algebraMap ℚ_[p] ℂ_[p] (η s : ℤ_[p]) * s.1 • u = u) (e : H) : IsOfFinOrder (η e) := by
  obtain ⟨G, a, l, k⟩ := AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm.adm_main p hp (U.toSubgroup.map H.subtype) (fun σ => if m : σ ∈ H then η ⟨σ, m⟩ else 1) u⁻¹ (o.isOpenMap_subtype_val _ U.isOpen) (inv_ne_zero n) (by
    rintro _ ⟨s, m, rfl⟩
    have q := h s m
    rw [Subgroup.coe_subtype, dif_pos s.2, show s.1 • u⁻¹ = (s.1 • u)⁻¹ from map_inv₀ (galoisExtendCompletion s.1.1) u, eq_mul_inv_iff_mul_eq₀ n, inv_mul_eq_iff_eq_mul₀ (right_ne_zero_of_mul (q.trans_ne n)), mul_comm]
    exact q.symm)
  have : CompactSpace (padicInertiaSubgroup p) := padicInertiaSubgroup_compact p
  have : Finite (_ ⧸ G) := Subgroup.quotient_finite_of_isOpen _ a
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := G) Subgroup.index_ne_zero_of_finite e.1
  have := k _ hm
  rw [dif_pos (H.pow_mem e.2 m)] at this
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, m0, (map_pow η e m).symm.trans (Units.ext this)⟩

theorem senTangentVectorExists_of_naturalFamily (k1 : ProPGrothendieck.IR.J2.K1) (fl : ProPGrothendieck.IR.J2.NaturalFamilyIsFunctional) : ProPGrothendieck.IR.J2.SenTangentVectorExists := by
  intro p _ Y
  have : CompactSpace Y.H := isCompact_iff_compactSpace.1 (Y.H.isClosed_of_isOpen Y.op).isCompact
  have : MeasureValuedCocycles.Pf Y.H := {}
  obtain ⟨Θ, nt, sn⟩ := SurfaceGroupOuterActions.se_holds₂ p Y.H Y.odd Y.op
  obtain ⟨δ, d0, d1⟩ := fl p Y.H Θ fun ι κ _ _ _ _ ρ ρ' A c c' => (nt.2 ι κ ρ ρ' c c').1 A
  have ev : ∀ {f h}, f =ᶠ[𝓝 1] h → δ f = δ h := fun {f h} e => sub_eq_zero.1 ((map_sub δ f h).symm.trans (d0 _ e.sub_eq))
  have bs := fun f m => (k1 p Y.H).2.1 ⊥ inferInstance f m (.of_forall fun z o => by rw [Subgroup.mem_bot.1 o, mul_one])
  refine ⟨δ, ⟨d0, fun f mf h mh => ?_, fun ι _ _ ρ c => ((sn ι ρ c).1 _).2 (d1 ι ρ c)⟩, fun ⟨e, n⟩ z => n ?_⟩
  · replace mf := bs f mf
    replace mh := bs h mh
    induction mf using Submodule.span_induction with
    | zero => simp
    | add a b _ _ i j => rw [add_mul, map_add, map_add, i, j, Pi.add_apply]; ring
    | smul a b _ i => rw [smul_mul_assoc, map_smul, map_smul, i, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    | mem f mf =>
    induction mh using Submodule.span_induction with
    | zero => simp
    | add a b _ _ i j => rw [mul_add, map_add, map_add, i, j, Pi.add_apply]; ring
    | smul a b _ i => rw [mul_smul_comm, map_smul, map_smul, i, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    | mem h mh =>
    obtain ⟨m, ρ, i, k, c, -, e⟩ := mf
    obtain ⟨m', ρ', i', k', c', -, e'⟩ := mh
    let r : Y.H →* Matrix (Fin m × Fin m') (Fin m × Fin m') ℚ_[p] := ⟨⟨fun x => ρ x ⊗ₖ ρ' x, by simp⟩, fun x y => by simp only [map_mul, mul_kronecker_mul]⟩
    have q := (d1 _ r (continuous_matrix fun a b => (c.matrix_elem a.1 b.1).mul (c'.matrix_elem a.2 b.2))).trans ((nt.2 _ _ ρ ρ' c c').2 r fun _ => rfl)
    rw [← d1 _ ρ c, ← d1 _ ρ' c'] at q
    replace q := congrFun (congrFun q (i, i')) (k, k')
    have o : ∀ {n : ℕ} (a b : Fin n), algebraMap ℚ_[p] ℂ_[p] ((1 : Matrix (Fin n) (Fin n) ℚ_[p]) a b) = (1 : Matrix (Fin n) (Fin n) ℂ_[p]) a b := fun a b => by
      simp [one_apply, apply_ite (algebraMap ℚ_[p] ℂ_[p])]
    rw [ev (e.mul e'), ev e, ev e', e.self_of_nhds, e'.self_of_nhds]
    simp only [map_one, o]
    exact (congrArg δ (funext fun x => (map_mul _ _ _).symm)).trans q
  · let ρ : Y.H →* Matrix Unit Unit ℚ_[p] := ⟨⟨fun x => of fun _ _ => (Y.η x : ℤ_[p]), by ext; simp⟩, fun x y => by ext; simp [mul_apply]⟩
    have c : Continuous ρ := continuous_matrix fun _ _ => continuous_subtype_val.comp (Units.continuous_val (M := ℤ_[p]) |>.comp Y.ct.2 :)
    obtain ⟨U, hU⟩ := (sn _ ρ c).2
    have := hU 0 1 (by rw [← d1 _ ρ c, show mz δ ρ = 0 from Matrix.ext fun _ _ => z]; simp)
    by_contra n
    refine one_ne_zero ((Submodule.mem_bot _).1 (Submodule.span_le.2 (fun u m => funext fun _ => by_contra fun o => n (isOfFinOrder_character_of_period Y.odd Y.op Y.η U o (fun s t => ?_) e)) this))
    have := congrFun (m s t) ()
    simp only [mulVec, dotProduct, Fintype.sum_unique, zpow_zero, one_smul] at this
    exact this
end ProPGrothendieck.IR.J2
