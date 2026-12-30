import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Congruence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.ActionOnPoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.AncestorsAndOrbits

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {Φ : FamAtEveryPrime A}

theorem pow_dvd_factorial_mul_cocycle_add_ab_atEveryPrime (hnl : LevelMatricesCocycleAtEveryPrime p) (hpr : PairsPermuteClassesAtEveryPrime p) {a : Φ.J 0} {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK}
    {τ : T.KK →+* Φ.C 0} {q : (Φ.z 0).G.De → X.F} (hT : Φ.GeneratedWithMatrixAction T f) (hP : Φ.SendsGeneratorsToChain a T f τ) (l m : ℕ) (hm : l < m)
    (π : (Φ.z l).G.De → (Φ.z 0).G.De) (hπ : ∀ σ c, Φ.φ0 l ((π σ).1 c) = σ.1 (Φ.φ0 l c))
    (hc : {x' : Φ.I (l + 1) | ∃ x : Φ.I m, Φ.PointTendsToClass m x (fun j => τ (f m j)) ∧ Φ.IsAncestorOf x (l + 1) x'}.ncard < (Φ.M 0).R)
    (x : Φ.I m) (hx : Φ.PointTendsToClass m x fun j => τ (f m j)) (x' : Φ.I l) (ha : Φ.IsAncestorOf x l x') :
    ∀ᶠ t in NonprincipalUltrafilter, ∀ σ : (Φ.z l).G.De, Eqv (Φ.zt t l).β (Φ.rep l x' t) (σ.1 (Φ.rep l x' t)) ∧
      Φ.Cov T τ (π σ) (q (π σ)) ∧ q (π σ) ∈ Φ.V l → ∀ i, (p : ℤ_[p]) ^ Φ.k l ∣
        ((Φ.M 0).R.factorial : ℤ_[p]) * ((Φ.zt t l).P (Φ.rep l x' t) σ i + (Φ.M l).ab (q (π σ)) i) := by
  by_contra hcon
  have h1 := Ultrafilter.eventually_not.2 hcon
  have h2 := h1.mono fun t ht => not_forall.1 ht
  obtain ⟨δ, hδ⟩ := Filter.Eventually.choice h2
  have hm8 := (hnl X A Φ.toApAtEveryPrime.toScAtEveryPrime m).2.2.2.2.2.2.2.1
  obtain ⟨t0, h0, hev⟩ := exists_eventually_coset_and_congr₂_atEveryPrime (Φ.V m) hm8 (Φ.k l) (fun t => q (π (δ t)))
    (fun t => (Φ.zt t l).P (Φ.rep l x' t) (δ t)) _ hδ
  obtain ⟨⟨-, -, hv⟩, hnd⟩ := Classical.not_imp.1 h0
  obtain ⟨v, hvd⟩ : ∃ v, v = q (π (δ t0)) := ⟨_, rfl⟩
  obtain ⟨b, hbd⟩ : ∃ b : (Φ.M l).B, b = (Φ.zt t0 l).P (Φ.rep l x' t0) (δ t0) := ⟨_, rfl⟩
  simp only [← hvd, ← hbd] at hv hnd hev
  have hv0 : v ∈ Φ.V 0 := antitone_levelSubgroup₆_atEveryPrime hnl Φ (Nat.zero_le l) hv
  obtain ⟨S, hS1, hS2⟩ := hpr X A Φ l v hv δ
  obtain ⟨hfix, hsh⟩ := hS2 x' b ((hδ.and hev).mono fun t ht => ⟨(Classical.not_imp.1 ht.1).1.1, ht.2.2⟩)
  have hat : ∀ u : Φ.I m, Φ.PointTendsToClass m u (fun j => τ (f m j)) → Φ.PointTendsToClass m (S m u) fun j => τ (f m j) := fun u hu => by
    have h3 := (hS1 m hm.le).2.2 u _ (Φ.nF m v⁻¹ fun j => τ (f m j)) hu ((hδ.and hev).mono fun t ht j => by
      obtain ⟨-, hcv, -⟩ := (Classical.not_imp.1 ht.1).1
      rw [← hπ, hcv.2, ← tower_action_point_eq_nF_inv_atEveryPrime hnl hT hP.1 m hv0 hcv.1 ht.2.1])
    obtain ⟨-, -, -, -, -, -, -, -, -, h10, h11, -⟩ := hnl X A Φ.toApAtEveryPrime.toScAtEveryPrime m
    rwa [← h10 _ hv0 _ (inv_mem hv0), mul_inv_cancel, h11] at h3
  obtain ⟨u, hu1, hu2⟩ := exists_anc_succ_par_eq₂_atEveryPrime ha hm
  obtain ⟨N, ⟨N', hN⟩, hN'⟩ := exists_dvd_factorial_iterate_eq₂
    {x' : Φ.I (l + 1) | ∃ x : Φ.I m, Φ.PointTendsToClass m x (fun j => τ (f m j)) ∧ Φ.IsAncestorOf x (l + 1) x'} (S (l + 1)) (hS1 (l + 1) (by omega)).1.1
    (fun w ⟨x1, e1, e2⟩ => ⟨S m x1, hat x1 e1, anc_map_of_par_comm_atEveryPrime (fun l' hl' => (hS1 l' hl').2.1) e2 (by omega)⟩)
    _ hc u ⟨x, hx, hu1⟩
  have h4 := (par_iterate_and_dvd_sub_mul (S (l + 1)) (Φ.par l) x' (Φ.clu l) (b + (Φ.M l).ab v) ((p : ℤ_[p]) ^ Φ.k l)
    (fun w hw => by rw [(hS1 l le_rfl).2.1, hw, hfix])
    (fun w hw i => by simpa only [Pi.add_apply, add_assoc] using hsh w hw i) u hu2 N).2
  refine hnd fun i => ?_
  have h5 := h4 i
  rw [hN', sub_add_cancel_left, dvd_neg] at h5
  rw [hN, Nat.cast_mul, mul_comm (N : ℤ_[p]), mul_assoc]
  exact Dvd.dvd.mul_left h5 _

end

end AbsoluteGrothendieck.LevelTower.Pp
