import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.PullbackLattices
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
variable (X) (j : SubspaceFlagVertex K (n + 1)) (z : Pt n (n + 1) K)

theorem thetaLat_lat {u} (h : u ∈ lat p n S) : thetaLat X S j (z.1 * u, z.2) = thetaLat X S j z := by
  simp only [thetaLat, _root_.mul_inv_rev, mul_assoc u⁻¹, mul_mem_cancel_left (inv_mem h)]

theorem thetaLat_congr {y} (h : idem S • y = idem S • z.2) : thetaLat X S j (z.1, y) = thetaLat X S j z :=
  congrArg (PullbackLattices.chosen p S · z.1) (PullbackLattices.bases_congr _ h)

theorem thetaLat_move (g : GA K n) (γ : GeneralLinearOver K (n + 1)) : thetaLat X S (γ • j) (g * z.1, (X.emb γ).val * z.2 * g⁻¹.val) = g • thetaLat X S j z := by
  rw [PullbackLattices.thetaLat_eq, PullbackLattices.thetaLat_eq, ← PullbackLattices.chosen_move, ← PullbackLattices.bases_move _ (X.emb γ), ← map_mul]; rfl

theorem thetaLat_coset (lev : IsLev p S) (h : ∃ a, Begins S a z.2) : ∃ x : GA K n, thetaLat X S j z = x • (cong p K n : Set (GA K n)) :=
  h.elim fun _ h => PullbackLattices.chosen_coset h _ _

theorem thetaLat_eventually (lev : IsLev p S) (h : ∃ a, Begins S a z.2) : ∀ᶠ y in 𝓝 z.2, thetaLat X S j (z.1, y) = thetaLat X S j z :=
  h.elim fun _ h => (PullbackLattices.near lev.finite h (PullbackLattices.eventually_conj (p := p) (X.emb j.g))).mono fun _ ⟨_, m, e⟩ =>
    congrArg (PullbackLattices.chosen p S · z.1) ((PullbackLattices.bases_congr _ e).trans (PullbackLattices.bases_left m))

theorem PullbackLattices.thetaLat_fin (lev : IsLev p S) (s : List (SubspaceFlagVertex K (n + 1))) :
    ∃ T : Finset _, ∀ z : Pt n (n + 1) K, (∃ a, Begins S a z.2) → ∃ γ, s.map (fun j => X.latAct γ (thetaLat X S j z)) ∈ T := by
  obtain ⟨C, -, hC⟩ := (isCompact_cong (p := 1) (K := K) (N := n + 1)).elim_nhds_subcover
    (fun k => {k' | ∀ j ∈ s, thetaLat X S j (1, cols k') = thetaLat X S j (1, cols k)}) fun k _ => s.finite_toSet.eventually_all.2 fun j _ =>
      (continuous_cols.tendsto k).eventually (thetaLat_eventually X j (1, cols k) lev ⟨k, rfl⟩)
  choose T hT using fun k => X.finite_classes (U := ⨅ j ∈ s, MulAction.stabilizer (GA K n) (thetaLat X S j (1, cols k)))
    (Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
      simp only [Subgroup.coe_iInf]
      refine (Filter.biInter_mem s.finite_toSet).2 fun j _ => ?_
      obtain ⟨x, e⟩ := thetaLat_coset X j (1, cols k) lev ⟨k, rfl⟩
      filter_upwards [eventually_conj (p := p) x] with g hg
      rwa [e, SetLike.mem_coe, MulAction.mem_stabilizer_iff, smul_smul, eq_comm, leftCoset_eq_iff, ← mul_assoc]))
  refine ⟨C.biUnion fun k => (T k).image fun t => s.map fun j => t • thetaLat X S j (1, cols k), fun z ⟨a, h⟩ => ?_⟩
  obtain ⟨k', hk, x, hx⟩ := exists_integral h 1
  obtain ⟨x, hx, m⟩ : ∃ x : GA K n, Begins S k' (z.2 * x.val) ∧ z.1⁻¹ * x ∈ lat p n S := ⟨_, one_mul k' ▸ of_part' hx Tr.part_mix, mix_mem x _⟩
  obtain ⟨k, hk, e⟩ := Set.mem_iUnion₂.1 (hC hk)
  obtain ⟨γ, u, hu, ht⟩ := hT k x
  refine ⟨γ, Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_image.2 ⟨_, ht, List.map_congr_left fun j hj => ?_⟩⟩⟩
  simp only [Subgroup.mem_iInf, MulAction.mem_stabilizer_iff] at hu
  rw [mul_smul, hu j hj, mul_smul, ← e j hj, thetaLat_congr X j (1, z.2 * x.val) (y := cols k') hx, ← thetaLat_move X j _ x 1, ← thetaLat_lat X j z m]
  simp only [one_smul, map_one, Units.val_one, Matrix.one_mul, mul_mul, mul_inv_cancel, Matrix.mul_one, mul_one, mul_inv_cancel_left]
  rfl

end ArtinAllFields.Zeta.DualThetaLift
