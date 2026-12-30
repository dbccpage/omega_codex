import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.Linearisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Arcs.KernelRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.RingFiltration

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix ProPGrothendieck.SurfaceGroupOuterActions.B
open ProPGrothendieck.SurfaceGroupOuterActions.A (r1_cm)
section
variable {A A' n : Type} [CommRing A] [IsDomain A] [CommRing A'] [Fintype n] [DecidableEq n] {g : ℕ} {α β : Fin g → GL n A}
  (c : ∀ Z, (∀ i, Z * vl α β i = vl α β i * Z) → ∃ s, Z = scalar n s)
include c
theorem exists_Lr_eq_smul_of_trace_zero (W : Matrix n n A) (w : W.trace = 0) : ∃ s : A, s ≠ 0 ∧ ∃ ξ, RelationDerivative α β ξ = s • W := by
  let f := algebraMap A (FractionRing A)
  have j : Function.Injective f.mapMatrix := (map_injective (m := n) (n := n) (IsFractionRing.injective A (FractionRing A)) :)
  let u := GeneralLinearGroup.map (n := n) f
  have e : ∀ i, vl (u ∘ α) (u ∘ β) i = f.mapMatrix (vl α β i) := by rintro (_ | _) <;> rfl
  obtain ⟨ξ, x⟩ := exists_lr_eq_of_trace_eq_zero (u ∘ α) (u ∘ β) (Field.toIsField _) (fun Z z => by
    obtain ⟨s, Y, a, b⟩ := gc_den fun _ : Unit => Z
    have b : f.mapMatrix (Y ()) = f s • Z := congrFun b ()
    obtain ⟨t, d⟩ := c (Y ()) fun i => j (by rw [map_mul, map_mul, b, ← e, smul_mul_assoc, mul_smul_comm, z])
    have : f s ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective _ _)).2 a
    refine ⟨(f s)⁻¹ * f t, ?_⟩
    rw [← inv_smul_smul₀ this Z, ← b, d]
    ext k l
    by_cases k = l <;> simp [*]) (W.map f) (by rw [← AddMonoidHom.map_trace, w, map_zero])
  obtain ⟨s, η, a, b⟩ := gc_den ξ
  refine ⟨s, a, η, j ((relationDerivative_map α β f _ _ e η).symm.trans ?_)⟩
  rw [b, (isLinearMap_relationDerivative _ _).map_smul, x]
  ext k l
  simp [f]
theorem exists_lift_ker_Lr_smul (o : n) (π : A' →+* A) (ι : A → A') (h : ∀ a, π (ι a) = a) {α' β' : Fin g → GL n A'} (e : ∀ i, vl α β i = (vl α' β' i).map π)
    (ξ : Fin g ⊕ Fin g → Matrix n n A) (z : RelationDerivative α β ξ = 0) : ∃ (s : A) (ζ : _), s ≠ 0 ∧ RelationDerivative α' β' ζ = 0 ∧ ∀ i, (ζ i).map π = s • ξ i := by
  choose s s0 η d using fun x : n × n => exists_Lr_eq_smul_of_trace_zero c (single x.1 x.2 1 - (single x.1 x.2 (1 : A)).trace • single o o 1) (by simp)
  let L := (isLinearMap_relationDerivative α' β').mk' _
  have N : ∀ (θ : Fin g ⊕ Fin g → Matrix n n A) k l, π (L (fun i => (θ i).map ι) k l) = RelationDerivative α β θ k l := fun θ k l => by
    refine (congrFun₂ (relationDerivative_map α' β' π α β e fun i => (θ i).map ι) k l).symm.trans ?_
    congr 1; funext i k l; exact h _
  let t x := ι (s x * (single x.1 x.2 (1 : A)).trace)
  let B : Matrix (n × n) (n × n) A' := of fun y x => (L (fun i => (η x i).map ι) + t x • single o o (1 : A')) y.1 y.2
  have b : π.mapMatrix B = diagonal s := by
    ext y x
    simp only [B, t, RingHom.mapMatrix_apply, map_apply, of_apply, Matrix.add_apply, map_add, N, d, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_mul, h, single_apply, apply_ite π, map_one, map_zero, diagonal_apply, ← Prod.ext_iff]
    rw [mul_sub, mul_assoc, sub_add_cancel]
    by_cases q : x = y <;> simp [q, eq_comm (a := y)]
  let v := B.adjugate *ᵥ fun y => L (fun i => (ξ i).map ι) y.1 y.2
  have k : L (B.det • (fun i => (ξ i).map ι) - ∑ x, v x • fun i => (η x i).map ι) = (∑ x, v x * t x) • single o o 1 := by
    ext k l
    have := congrFun (mulVec_mulVec (fun y => L (fun i => (ξ i).map ι) y.1 y.2) B B.adjugate) (k, l)
    rw [mul_adjugate, smul_mulVec, one_mulVec] at this
    simp only [map_sub, map_smul, map_sum, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.sum_mul]
    rw [sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
    refine this.symm.trans (Finset.sum_congr rfl fun x _ => ?_)
    simp only [B, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, v]; ring
  refine ⟨∏ x, s x, _, Finset.prod_ne_zero_iff.2 fun x _ => s0 x, k.trans ?_, fun i => ?_⟩
  · have := (congrArg trace k).symm.trans (trace_relationDerivative α' β' _)
    rw [trace_smul, trace_single_eq_same, smul_eq_mul, mul_one] at this
    rw [this, zero_smul]
  have v0 : ∀ x, π (v x) = 0 := fun x => by simp [v, mulVec, dotProduct, N, z]
  ext k l
  simp [Matrix.sum_apply, v0, h, π.map_det, -RingHom.mapMatrix_apply, b]
end
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : OnePunctureFrame X) {σ n : Type} [Fintype n] [DecidableEq n] (ρ : X.Q →* Matrix n n (PS p σ))
theorem vl_toHomUnits_generators (i) : vl (ρ.toHomUnits ∘ M.z ∘ .inl) (ρ.toHomUnits ∘ M.z ∘ .inr) i = ρ (M.z i) := by cases i <;> rfl
variable {ρ} in
theorem derivation_loop_eq_zero_iff_linearized_relator (dx : ExistsDerivationAtLoop) {D} (d : IsFamilyDerivation ρ D) : D M.x = 0 ↔ RelationDerivative (ρ.toHomUnits ∘ M.z ∘ .inl) (ρ.toHomUnits ∘ M.z ∘ .inr) (D ∘ M.z) = 0 := by
  have := dx _ n _ _ (M.z ∘ .inl) (M.z ∘ .inr) ρ D d.2
  rw [Sum.elim_comp_inl_inr] at this
  rw [OnePunctureFrame.x, M.lop.1]
  exact this ▸ (ρ.toHomUnits _).mul_left_eq_zero
variable {ρ}
theorem innerDerivation_De (f : IsIntegralFamily₂ ρ) (Z) : IsFamilyDerivation ρ fun y => Z * ρ y - ρ y * Z :=
  ⟨fun k l I => (r1_cm (a := fun _ => Z) (b := ρ) (fun _ _ _ => continuous_const) (fun k l I => (f k l I).1) k l I).sub
    (r1_cm (a := ρ) (b := fun _ => Z) (fun k l I => (f k l I).1) (fun _ _ _ => continuous_const) k l I), fun _ _ => by simp only [map_mul]; noncomm_ring⟩
theorem repDerivation_De_smul {D} (d : IsFamilyDerivation ρ D) (s : PS p σ) : IsFamilyDerivation ρ (s • D) :=
  ⟨fun k l I => by simpa only [← smul_eq_diagonal_mul] using! r1_cm (a := fun _ => diagonal fun _ => s) (fun _ _ _ => continuous_const) d.1 k l I, fun u v => by simp [d.2]⟩
end
theorem familyLifting_of_DX_RP : ExistsDerivationAtLoop → FamiliesFromGenerators₂ → LF := by
  intro dx rp p _ X σ n _ _ _ _ ρ f M ρ' D ⟨f', r, _⟩ sc d x
  obtain ⟨o⟩ : Nonempty n := inferInstance
  have un : ∀ {E E'}, IsFamilyDerivation ρ E → IsFamilyDerivation ρ E' → (∀ i, E (M.z i) = E' (M.z i)) → E = E' := fun {E E'} a b c =>
    ((rp.2 p X σ n ρ f).2.2.2.2.1 (E ∘ X.z)).unique ⟨a, rfl⟩ ⟨b, funext fun i => by simpa using (c (M.e.symm i)).symm⟩
  obtain ⟨π, ι, h, q⟩ : ∃ (π : PS p (σ ⊕ X.I × n × n) →+* PS p σ) (ι : _ → _), (∀ a, π (ι a) = a) ∧ ∀ a I, π a I = a (I.mapDomain .inl) :=
    ⟨(MvPowerSeries.killCompl .inl).toRingHom, _, MvPowerSeries.killCompl_rename_app, fun a I => congrArg a (Finsupp.embDomain_eq_mapDomain _ I)⟩
  have e : ∀ y, ρ y = (ρ' y).map π := fun y => Matrix.ext fun k l => funext fun I => (r y k l I).trans (q _ I).symm
  have c : ∀ Z, (∀ i, Z * ρ (M.z i) = ρ (M.z i) * Z) → ∃ s, Z = scalar n s := fun Z z => sc Z fun y => sub_eq_zero.1 <|
    (congrFun (un (innerDerivation_De f Z) (innerDerivation_De f 0) fun i => by simp only [z i, sub_self, mul_zero, zero_mul]) y).trans (by simp)
  simp only [← vl_toHomUnits_generators M ρ] at c
  have := NoZeroDivisors.to_isDomain (PS p σ)
  obtain ⟨s, ζ, s0, a, b⟩ := exists_lift_ker_Lr_smul c o π ι h (fun i => by rw [vl_toHomUnits_generators M ρ, vl_toHomUnits_generators M ρ', e]) _ ((derivation_loop_eq_zero_iff_linearized_relator M dx d).1 x)
  obtain ⟨D', ⟨d', w⟩, -⟩ := (rp.2 p X _ n ρ' f').2.2.2.2.1 (ζ ∘ M.e.symm)
  obtain rfl : D' ∘ M.z = ζ := funext fun i => by simpa using congrFun w (M.e i)
  have m : IsFamilyDerivation ρ fun y => (D' y).map π := ⟨fun k l I => by simpa only [map_apply, q] using d'.1 k l _, fun u v => by
    simp only [d'.2, e, Matrix.map_mul, Matrix.map_add _ π.map_add]⟩
  refine ⟨s, D', s0, d', (derivation_loop_eq_zero_iff_linearized_relator M dx d').2 a, fun y k l I => ?_⟩
  exact (congrArg (· y k l I) (un m (repDerivation_De_smul d s) b)).symm.trans (q _ I)
end ProPGrothendieck.SurfaceGroupOuterActions.K
