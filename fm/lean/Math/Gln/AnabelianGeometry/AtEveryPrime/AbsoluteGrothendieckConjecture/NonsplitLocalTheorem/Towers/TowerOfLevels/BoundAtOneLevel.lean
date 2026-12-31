import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.BoundAtOneLevel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.RestrictionBound

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def AncestorCloseToNegLiftAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ Φ : FamAtEveryPrime A, Φ.Big (ppKAtEveryPrime p) →
    ∀ (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F),
    Φ.GeneratedByMatrixFamily T f → Φ.MapsGeneratorsToChain₇ a T f τ → Φ.IsDecompositionLift₃ T τ q → ∀ l, ∃ m1, ∀ n, m1 ≤ l + n → ∀ x : Φ.I (l + n),
      Φ.PointTendsTo₇ (l + n) x (fun j => τ (f (l + n) j)) → ∀ᶠ t in NonprincipalUltrafilter, ∀ r b,
        ‖Φ.et l (ppAAtEveryPrime Φ l n x) t r b + Φ.φ0 l ((Φ.z 0).G.hy (fun δ => (Φ.M l).ab (q δ)) r b)‖ ≤
          (p : ℝ) ^ (-(l : ℝ))

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Pp

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem eventually_ancestorZero_ne₅_atEveryPrime (hI : InAtEveryPrime p) (hqw : TowerStabiliserGroupAtEveryPrime p) (hb0 : AncestorLimitsBaseLevelAtEveryPrime p) (hlev : AncestorCloseToNegLiftAtEveryPrime p) (hG : G0AtEveryPrime X) (Φ : FamAtEveryPrime A)
    (hB : Φ.Big (ppKAtEveryPrime p)) (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0)
    (q : (Φ.z 0).G.De → X.F) (hT : Φ.GeneratedByMatrixFamily T f) (hP : Φ.MapsGeneratorsToChain₇ a T f τ) (hQ : Φ.IsDecompositionLift₃ T τ q)
    (i : ℕ) (j : Φ.J i) (b : Φ.J 0) (u : Φ.I 0)
    (hΔ : (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) +
      Φ.LevelZeroCoordinates u a b * τ (f i j) ≠ 0) :
    ∃ M, ∀ m, M ≤ m → ∀ x : Φ.I m, Φ.PointTendsTo₇ m x (fun j => τ (f m j)) → Φ.ancestorZero m x ≠ u := by
  have hch := hP.2.2
  obtain ⟨hA, -, -, -⟩ := hb0 X A Φ
  obtain ⟨F, hF⟩ : ∃ F, F = (Φ.z 0).G.frm ((Φ.z i).c j)
      (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) := ⟨_, rfl⟩
  rw [← hF] at hΔ
  obtain ⟨C0, hC0d⟩ : ∃ C0 : ℝ, C0 = ∑ r', ‖(Φ.z i).c j r'‖ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C0 := hC0d ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨k, hk⟩ := exists_pow_small₂ (p := p) C0 _ (norm_pos_iff.2 hΔ) i
  obtain ⟨m1, hm1⟩ := hlev X A hG Φ hB a T f τ q hT hP hQ (i + k)
  refine ⟨max m1 (i + k), fun m hm x hx hu => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = i + k + n := ⟨m - (i + k), by omega⟩
  have hev := hm1 n (by omega) x hx
  have e1 : (fun j => τ (f (i + k + n) (ppιAtEveryPrime Φ (i + k) n j))) = fun j => τ (f (i + k) j) :=
    funext fun j => chain_iterated_iota_atEveryPrime hch (i + k) n j
  have e2 : (fun j => τ (f (i + k) (ppιAtEveryPrime Φ i k j))) = fun j => τ (f i j) :=
    funext fun j => chain_iterated_iota_atEveryPrime hch i k j
  have hatl0 : Φ.PointTendsTo₇ (i + k) (ppAAtEveryPrime Φ (i + k) n x) (fun j => τ (f (i + k + n) (ppιAtEveryPrime Φ (i + k) n j))) :=
    at_iterated_parent₂_atEveryPrime hb0 (i + k) n x (fun j => τ (f (i + k + n) j)) hx
  rw [e1] at hatl0
  have hati0 : Φ.PointTendsTo₇ i (ppAAtEveryPrime Φ i k (ppAAtEveryPrime Φ (i + k) n x)) (fun j => τ (f (i + k) (ppιAtEveryPrime Φ i k j))) :=
    at_iterated_parent₂_atEveryPrime hb0 i k (ppAAtEveryPrime Φ (i + k) n x) (fun j => τ (f (i + k) j)) hatl0
  rw [e2] at hati0
  have hu' : Φ.ancestorZero i (ppAAtEveryPrime Φ i k (ppAAtEveryPrime Φ (i + k) n x)) = u := by
    rw [← pp_ancestorZero_A_atEveryPrime, ← pp_ancestorZero_A_atEveryPrime]; exact hu
  have hli := ((hA i _).2.2.1 a _ hati0 (hch i).1.1).2.1 j b
  rw [hu'] at hli
  have hφ : Tendsto (fun t => ppφAtEveryPrime Φ i k (Φ.Y i (ppAAtEveryPrime Φ i k (ppAAtEveryPrime Φ (i + k) n x)) t j b)) NonprincipalUltrafilter
      (𝓝 (ppφAtEveryPrime Φ i k (Φ.φ0 i (Φ.LevelZeroCoordinates u a b * τ (f i j))))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hli ⊢
    simpa only [← map_sub, norm_iterated_phi_atEveryPrime] using hli
  have hll := (tendsto_Y_sub_iterated_parent_atEveryPrime hb0 i k (ppAAtEveryPrime Φ (i + k) n x) j b).add hφ
  rw [zero_add, iterated_phi_phi0_atEveryPrime] at hll
  have hll' : Tendsto (fun t => Φ.Y (i + k) (ppAAtEveryPrime Φ (i + k) n x) t (ppιAtEveryPrime Φ i k j) b + Φ.φ0 (i + k) F) NonprincipalUltrafilter
      (𝓝 (Φ.φ0 (i + k) (Φ.LevelZeroCoordinates u a b * τ (f i j)) + Φ.φ0 (i + k) F)) :=
    (hll.congr fun t => sub_add_cancel _ _).add tendsto_const_nhds
  have hbd : ∀ᶠ t in NonprincipalUltrafilter, ‖Φ.Y (i + k) (ppAAtEveryPrime Φ (i + k) n x) t (ppιAtEveryPrime Φ i k j) b + Φ.φ0 (i + k) F‖ ≤
      C0 * (p : ℝ) ^ (-((i + k : ℕ) : ℝ)) := by
    filter_upwards [hev] with t ht
    rw [hF, ← frm_hy_iterated_iota_eq_atEveryPrime hI hqw hG a T f τ q hT hP hQ i k j b]
    unfold FamAtEveryPrime.Y
    rw [← gaussField_frm_add]
    exact norm_frm_le_mul _ _ _ _ _ hC0 (by positivity) (hC0d ▸ norm_c_iterated_iota_le_atEveryPrime i k j) fun r => ht r b
  have hle := le_of_tendsto hll'.norm hbd
  rw [← map_add, norm_phi0₃_atEveryPrime, add_comm (Φ.LevelZeroCoordinates u a b * τ (f i j)) F] at hle
  exact absurd hk (not_lt.2 hle)

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Pp

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {Φ : FamAtEveryPrime A}

theorem antitone_V_atEveryPrime (hnl : LevelMatricesCocycleAtEveryPrime p) (Φ : FamAtEveryPrime A) : Antitone Φ.V :=
  antitone_nat_of_succ_le fun l => (hnl X A Φ.toApAtEveryPrime.toScAtEveryPrime l).2.2.2.2.2.1

theorem embedding_a_eq_nF_inv_atEveryPrime (hnl : LevelMatricesCocycleAtEveryPrime p) {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.GeneratedByMatrixFamily T f)
    (hτ : Φ.IsEmbeddingOverPadicAlgClosure₄ τ) (m : ℕ) {v d : X.F} (hv : v ∈ Φ.V 0) (hd : d ∈ T.D) (hw : v⁻¹ * d ∈ Φ.V m) :
    (fun j => τ (T.a d (f m j))) = Φ.nF m v⁻¹ fun j => τ (f m j) := by
  obtain ⟨-, h2, -, -, -, -, h7, -, -, h10, h11, -⟩ := hnl X A Φ.toApAtEveryPrime.toScAtEveryPrime m
  have hd' : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E := hd
  have h1 := hT.2.2.2.2.1 τ hτ ⟨_, hd'⟩ m
  have e : (fun j => τ (T.a d (f m j))) = fun j => τ (T.act ⟨_, hd'⟩ (f m j)) :=
    funext fun j => by rw [Pre0AtEveryPrime.a, dif_pos hd']
  rw [← e] at h1
  have h3 : Φ.nF m d (fun j => τ (T.a d (f m j))) = fun j => τ (f m j) := h1
  have hd0 : d ∈ Φ.V 0 := by simpa using mul_mem hv (h7 hw)
  rw [← h3, ← h10 _ (inv_mem hv) _ hd0]
  unfold ScAtEveryPrime.nF ScAtEveryPrime.nv
  rw [h2 _ hw, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Pp

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {Φ : FamAtEveryPrime A}

theorem pow_dvd_factorial_mul_P_add_ab₄_atEveryPrime (hnl : LevelMatricesCocycleAtEveryPrime p) (hpr : PairsPermuteClassesAtEveryPrime p) {a : Φ.J 0} {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK}
    {τ : T.KK →+* Φ.C 0} {q : (Φ.z 0).G.De → X.F} (hT : Φ.GeneratedByMatrixFamily T f) (hP : Φ.MapsGeneratorsToChain₇ a T f τ) (l m : ℕ) (hm : l < m)
    (π : (Φ.z l).G.De → (Φ.z 0).G.De) (hπ : ∀ σ c, Φ.φ0 l ((π σ).1 c) = σ.1 (Φ.φ0 l c))
    (hc : {x' : Φ.I (l + 1) | ∃ x : Φ.I m, Φ.PointTendsTo₇ m x (fun j => τ (f m j)) ∧ Φ.IsAncestor₇ x (l + 1) x'}.ncard < (Φ.M 0).R)
    (x : Φ.I m) (hx : Φ.PointTendsTo₇ m x fun j => τ (f m j)) (x' : Φ.I l) (ha : Φ.IsAncestor₇ x l x') :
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
  have hv0 : v ∈ Φ.V 0 := antitone_V_atEveryPrime hnl Φ (Nat.zero_le l) hv
  obtain ⟨S, hS1, hS2⟩ := hpr X A Φ l v hv δ
  obtain ⟨hfix, hsh⟩ := hS2 x' b ((hδ.and hev).mono fun t ht => ⟨(Classical.not_imp.1 ht.1).1.1, ht.2.2⟩)
  have hat : ∀ u : Φ.I m, Φ.PointTendsTo₇ m u (fun j => τ (f m j)) → Φ.PointTendsTo₇ m (S m u) fun j => τ (f m j) := fun u hu => by
    have h3 := (hS1 m hm.le).2.2 u _ (Φ.nF m v⁻¹ fun j => τ (f m j)) hu ((hδ.and hev).mono fun t ht j => by
      obtain ⟨-, hcv, -⟩ := (Classical.not_imp.1 ht.1).1
      rw [← hπ, hcv.2, ← embedding_a_eq_nF_inv_atEveryPrime hnl hT hP.1 m hv0 hcv.1 ht.2.1])
    obtain ⟨-, -, -, -, -, -, -, -, -, h10, h11, -⟩ := hnl X A Φ.toApAtEveryPrime.toScAtEveryPrime m
    rwa [← h10 _ hv0 _ (inv_mem hv0), mul_inv_cancel, h11] at h3
  obtain ⟨u, hu1, hu2⟩ := exists_anc_succ_par_eq₃_atEveryPrime ha hm
  obtain ⟨N, ⟨N', hN⟩, hN'⟩ := exists_dvd_factorial_iterate_eq₂
    {x' : Φ.I (l + 1) | ∃ x : Φ.I m, Φ.PointTendsTo₇ m x (fun j => τ (f m j)) ∧ Φ.IsAncestor₇ x (l + 1) x'} (S (l + 1)) (hS1 (l + 1) (by omega)).1.1
    (fun w ⟨x1, e1, e2⟩ => ⟨S m x1, hat x1 e1, anc_map_of_par_comm₂_atEveryPrime (fun l' hl' => (hS1 l' hl').2.1) e2 (by omega)⟩)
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

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Pp

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem liftFormsAtEveryLevel_of_ancestorClose_atEveryPrime (hI : InAtEveryPrime p) (hqw : TowerStabiliserGroupAtEveryPrime p) (hb0 : AncestorLimitsBaseLevelAtEveryPrime p) (hlev : AncestorCloseToNegLiftAtEveryPrime p) : LiftFormsAtEveryLevelAtEveryPrime p := by
  intro X A hG Φ hB a T f τ q hT hP hQ
  classical
  have hM : ∀ u : Φ.I 0, ∃ M : ℕ, (¬ ∀ (i : ℕ) (j : Φ.J i) (b : Φ.J 0),
      (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) +
        Φ.LevelZeroCoordinates u a b * τ (f i j) = 0) →
      ∀ m, M ≤ m → ∀ x : Φ.I m, Φ.PointTendsTo₇ m x (fun j => τ (f m j)) → Φ.ancestorZero m x ≠ u := by
    intro u
    by_cases hu : ∀ (i : ℕ) (j : Φ.J i) (b : Φ.J 0),
        (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) +
          Φ.LevelZeroCoordinates u a b * τ (f i j) = 0
    · exact ⟨0, fun h => absurd hu h⟩
    · push_neg at hu
      obtain ⟨i, j, b, hΔ⟩ := hu
      obtain ⟨M, hM⟩ := eventually_ancestorZero_ne₅_atEveryPrime hI hqw hb0 hlev hG Φ hB a T f τ q hT hP hQ i j b u hΔ
      exact ⟨M, fun _ => hM⟩
  choose M hM using hM
  refine ⟨Finset.univ.sup M, fun m hm x hx i j b => ?_⟩
  by_contra hne
  refine hM (Φ.ancestorZero m x) (fun h => hne (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left (h i j b))) m
    ((Finset.le_sup (Finset.mem_univ _)).trans hm) x hx rfl

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Pp

end
