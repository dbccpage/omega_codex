import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield CentralizerFixesRootsOfUnity)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc LocalGaloisTower section12_lemma19 section12_lemma24 section12_lemma4 tower_isAlgebraic_adjoin_transcendental)
open ProPGrothendieck.CurveTowers.T.B (InertialCentralizer InertialCentralizerPResidual discComap b1_sh Sm_of_Sm_map b1_co b1_cm inertialCentralizerPResidual_le b1_z0 restrict_mem_of_inertialCentralizer exists_smul_pow_apply_eq_norm_sub_pow_lt_one exists_ringAut_restrict_inertialCentralizer smul_add_mem_disc_ring_and_uniformizer b1_tr embedding_inv_apply_of_intertwines b1_im apply_eq_of_mem_inertialCentralizer b1_rw lt_grp)
open AbsoluteGrothendieck.L0 (Qb)
theorem v_b1 (lu : K.SmoothLayersFormModPower) (lt : CuspidalLocalTowerLemma) (he : B.DiscOverInertiaField) (hu : B.UniqueUpToLayer) (rp : B.OtherParametersLemma) (zk : B.InertialCentralizerLemma) (c4 : B.C4) (pt : L.LocalDiscPointsLemma) (eq : L.LocalDiscEquivariance) : ForAllCuspidalTowers₂ fun p _ _ T l N v D _ X I => ∀ (c : B.Lc T N v D l.K I) X' n, c.ι X' = X → V.HyperellipticDiscCondition T l N v D X n → ¬ p ∣ n → IsSmoothWithCoordinate c.v' c.D' (fx _ c.T'.af ⊤) X' ∧ ∃ W : Qb p → ResidueDisc₂ c.T'.KK, L.CircleFieldAndGroup c.T' c.v' c.Γ (W '' {ω | ω ^ n = 1}) ∧
    ∀ ω, ω ^ n = 1 → L.IsUnbranchedDiscParameter₂ c.T' c.v' c.D' (W ω) (X' - algebraMap _ _ ω) ∧ ∀ ω', ω' ^ n = 1 → ∃ Φ ∈ L.LocalTowerAutomorphisms c.T' c.v' c.Γ, Φ '' L.LocalDiscRegularFunctions c.T' (W ω) = L.LocalDiscRegularFunctions c.T' (W ω') ∧ ∃ g : padicAbsGaloisGroup p, ∀ b, Φ (algebraMap _ _ b) = algebraMap _ _ (g b) := by
  classical
  intro p _ Y T v D ζ U X na vc hζ sm l N I hU md fl hI dx c X' n rfl ⟨W, b, dk, ur, b0, ⟨Φ, f1, b', ω₀, f2, f3, f4⟩, mq⟩ pn
  obtain ⟨l1, l2, -⟩ := (lt p Y T v D ζ U _ na vc hζ sm l N I hU md fl hI dx).2 c
  obtain rfl : U = l.U := OpenSubgroup.toSubgroup_injective hU
  obtain ⟨⟨I₀, i1, -, i3⟩, -⟩ := lu p Y T v D ζ _ _ na vc hζ sm
  have ku : l.K ≤ l.U.toSubgroup := l.cl.1.1
  have mI : ∀ d, d ∈ I ↔ d ∈ DistinguishedElements T v ∧ d ∈ l.U := fun d => Set.ext_iff.1 hI d
  have i : Function.Injective c.ι := c.ι.injective
  have hv := fun a => (c.ok.2.2.2.1 a).2.1
  have hD := fun a => (c.ok.2.2.2.1 a).2.2
  have s1 : IsSmoothWithCoordinate v D (fx _ T.af l.U) (c.ι X' - 1) := by simpa [sub_eq_add_neg] using b1_sh Y.odd na vc sm (-1) (by simp)
  obtain ⟨s2, W', dk', le⟩ := he p Y T v D ζ _ _ na vc hζ s1 l.K I W ku l.cl.2.1 l.cl.2.2 hI dk ur
  replace hu := hu p Y T v D ζ _ _ na vc hζ s1 l.K I W ku l.cl.2.1 l.cl.2.2 hI dk ur
  replace zk := zk p Y T N md
  have s3 : IsSmoothWithCoordinate c.v' c.D' (fx _ c.T'.af ⊤) X' := Sm_of_Sm_map hv hD (by simpa [l2] using b1_sh Y.odd na vc s2 1 (by simp))
  have na' : IsNonarchimedean c.v' := fun a b => by rw [hv, hv, hv, map_add]; exact na _ _
  have vc' : ∀ a : Qb p, c.v' (algebraMap _ _ a) = ‖a‖ := fun a => by rw [hv, c.ι.commutes, vc]
  have dx' : c.D' X' = 1 := i (by rw [hD, dx, map_one])
  have va : ∀ d a, c.v' (c.T'.af d a) = c.v' a := c.ok.2.1.forall.2 fun d a => by
    rw [hv, hv, (c.ok.2.2.2.1 a).1]; exact i3 d (i1.ge ((mI d).1 d.2).1 :) _
  replace pt := pt p c.Y' c.T' c.v' c.D' X' ζ ⊤ na' vc' s3 dx' va l1 hζ
  replace eq := eq p c.Y' c.T' c.v' c.D' X' ζ ⊤ na' vc' s3 dx' va l1 hζ c.Γ
  have e1 : c.ι X' - 1 = c.ι (X' - 1) := by rw [map_sub, map_one]
  have co := b1_co c l.cl.2.1 ku (fun d m => ((mI d).1 m).2) (e1 ▸ dk) (by rw [l2, ← e1]; exact dk') le ur
  have kv : ∀ σ ∈ InertialCentralizerPResidual T N ∅, ∀ a, v (σ a) = v a := fun σ m a => ((zk ∅).2.2 {z | v z = v a} (fun τ o => by
    obtain ⟨g, hg⟩ := (zk ∅).1 _ (inv_mem o)
    obtain ⟨d, -, e⟩ := (hu _ g (b1_cm (inv_mem o)) (fun c => (hg c).1) (mq _ (inv_mem o)).2.1).1
    refine ⟨d⁻¹, ?_⟩
    rw [map_inv]
    exact (τ.toEquiv.image_eq_preimage_symm _).trans ((Set.ext fun z => (congrArg (· = v a) (e z)).to_iff).trans ((T.af d).symm.toEquiv.image_eq_preimage_symm {z | v z = v a}).symm)) σ m).le ⟨a, rfl, rfl⟩
  have gd : ∀ σ ∈ InertialCentralizerPResidual T N ∅, ∀ γ : RingAut c.T'.KK, (∀ a, c.ι (γ a) = σ (c.ι a)) → γ ∈ L.LocalTowerAutomorphisms c.T' c.v' c.Γ ∧ L.LocalAutomorphismCondition c.T' c.v' γ ∧ ∃ g : padicAbsGaloisGroup p, ∀ b, γ (algebraMap _ _ b) = algebraMap _ _ (g b) := fun σ m γ e => by
    obtain ⟨g, hg⟩ := (zk ∅).1 _ (inertialCentralizerPResidual_le m)
    have : ∀ b, γ (algebraMap _ _ b) = algebraMap _ _ (g b) := fun b => i (by rw [e, c.ι.commutes, c.ι.commutes, (hg b).1])
    exact ⟨restrict_mem_of_inertialCentralizer c fl (inertialCentralizerPResidual_le m) (kv σ m) e, fun b o => by rw [this, ← map_sub, vc']; exact (hg b).2 o, g, this⟩
  have n0 : n ≠ 0 := fun o => pn (o ▸ dvd_zero p)
  have : NeZero n := ⟨n0⟩
  have n1 : ∀ ω : Qb p, ω ^ n = 1 → ‖ω‖ = 1 := fun ω o => (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [← norm_pow, o, norm_one])
  have f5 : (b' / b) • Φ (c.ι X') = c.ι X' := by
    rw [div_eq_inv_mul, mul_smul, Algebra.smul_def b', ← f2, ← map_mul, ← Algebra.smul_def, (mq Φ (inertialCentralizerPResidual_le f1)).1, inv_smul_smul₀ b0]
  have ex : ∀ ω : Qb p, ∃ σ ∈ InertialCentralizerPResidual T N ∅, ∃ (γ : RingAut c.T'.KK) (V : ResidueDisc₂ c.T'.KK), (∀ a, c.ι (γ a) = σ (c.ι a)) ∧ (ω ^ n = 1 → L.IsUnbranchedDiscParameter₂ c.T' c.v' c.D' V (X' - algebraMap _ _ ω) ∧ γ '' L.LocalDiscRegularFunctions c.T' (discComap c.ι W') = L.LocalDiscRegularFunctions c.T' V) := fun ω => by
    by_cases o : ω ^ n = 1
    swap
    · exact ⟨1, one_mem _, 1, discComap c.ι W', fun _ => rfl, fun k => absurd k o⟩
    obtain ⟨j, -, rfl⟩ := f3.eq_pow_of_pow_eq_one o
    obtain ⟨u, u1, u2⟩ := exists_smul_pow_apply_eq_norm_sub_pow_lt_one (zk ∅).1 (inertialCentralizerPResidual_le f1) f5 f4 (n1 _ f3.pow_eq_one).le j
    obtain ⟨γ, e⟩ := exists_ringAut_restrict_inertialCentralizer c (inertialCentralizerPResidual_le (pow_mem f1 j))
    obtain ⟨g1, -, g, g2⟩ := gd _ (pow_mem f1 j) γ e
    obtain ⟨⟨V, k1, k2, -⟩, -⟩ := eq _ _ g γ g1 co g2
    have u3 : ‖u‖ = 1 := by
      rw [← sub_add_cancel u (ω₀ ^ j), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [n1 _ o]; exact u2.ne), n1 _ o, max_eq_right u2.le]
    have u4 : X' - algebraMap _ _ (ω₀ ^ j) = u • γ (X' - 1) + algebraMap _ _ (u - ω₀ ^ j) := by
      rw [map_sub, map_one, smul_sub, i (show c.ι (u • γ X') = c.ι X' by rw [map_smul, e, u1]), map_sub, Algebra.smul_def, mul_one]; ring
    have d0 : c.D' (γ (X' - 1)) ≠ 0 := fun z => by
      have := congrArg c.D' u4
      rw [map_sub, map_add, c.D'.map_smul, z, dx', c.D'.map_algebraMap, c.D'.map_algebraMap] at this
      simp at this
    obtain ⟨a1, a2⟩ := smul_add_mem_disc_ring_and_uniformizer vc' k1.dk u3 u2 u4
    exact ⟨_, pow_mem f1 j, γ, V, e, fun _ => ⟨⟨rp p _ _ _ _ Y.odd na' vc' _ (tower_isAlgebraic_adjoin_transcendental _ (b1_tr d0)) d0 V _ a1 k1.dk a2, k1.ur⟩, k2⟩⟩
  choose σ z1 γ V z2 z3 using ex
  refine ⟨s3, V, fun B K₀ fd => ?_, fun ω o => ⟨(z3 ω o).1, fun ω' o' => ?_⟩⟩
  swap
  · obtain ⟨g1, -, g2⟩ := gd _ (mul_mem (z1 ω') (inv_mem (z1 ω))) (γ ω' * (γ ω)⁻¹) fun a => by rw [RingAut.mul_apply, z2, embedding_inv_apply_of_intertwines c (z2 ω), RingAut.mul_apply]
    exact ⟨_, g1, by rw [← (z3 ω o).2, ← b1_im, inv_mul_cancel_right, (z3 ω' o').2], g2⟩
  obtain ⟨B', hB⟩ : ∃ B' : Finset T.KK, B' = B.image c.ι ∪ (Polynomial.nthRootsFinset n (1 : Qb p)).image fun ω => σ ω (c.ι X') := ⟨_, rfl⟩
  obtain ⟨K₁, k1, e, k2⟩ := c4 p Y T N md B' K₀ fd
  refine ⟨K₁, k1, e, fun m => ?_⟩
  obtain ⟨K, ϖ, Z, ρ, k3, k4, k5, k6⟩ := k2 m
  have zz : InertialCentralizerPResidual T N B' ≤ InertialCentralizerPResidual T N ∅ := (zk ∅).2.1 _ (Set.empty_subset _)
  obtain ⟨Z', hZ⟩ := lt_grp c.ι Z
  choose τ t1 t2 using fun δ : Z' => (hZ δ).1 δ.2
  have t3 : ∀ (δ : RingAut c.T'.KK) (τ : Z), (∀ a, c.ι (δ a) = τ.1 (c.ι a)) → ∀ a, δ (algebraMap _ _ a) = algebraMap _ _ (ρ τ a) := fun δ τ e a => i (by rw [e, c.ι.commutes, c.ι.commutes, k6])
  have t4 := fun δ => t3 _ ⟨_, t1 δ⟩ (t2 δ)
  have ia := (algebraMap (Qb p) c.T'.KK).injective
  let ρ' : Z' →* (Qb p ≃ₐ[K] Qb p) := .mk' (fun δ => ρ ⟨_, t1 δ⟩) fun δ ε => AlgEquiv.ext fun a => ia (by rw [← t4, AlgEquiv.mul_apply, ← t4, ← t4]; rfl)
  have rr : ρ'.range = ρ.range := le_antisymm (by rintro _ ⟨δ, rfl⟩; exact ⟨_, rfl⟩) (by
    rintro _ ⟨τ, rfl⟩
    obtain ⟨δ, e⟩ := exists_ringAut_restrict_inertialCentralizer c (inertialCentralizerPResidual_le (zz (k5 τ.2)))
    exact ⟨⟨δ, (hZ δ).2 ⟨τ, τ.2, e⟩⟩, AlgEquiv.ext fun a => ia ((t4 _ a).symm.trans (t3 δ τ e a))⟩)
  have st : ∀ ω, ω ^ n = 1 → ∀ δ : Z', ∀ a ∈ L.LocalDiscRegularFunctions c.T' (V ω), δ.1 a ∈ L.LocalDiscRegularFunctions c.T' (V ω) := fun ω o δ => by
    have w1 := inertialCentralizerPResidual_le (z1 ω)
    have := (zk B').2.2 (σ ω '' W'.A) (fun θ h => by
      have h' := mul_mem (inv_mem w1) (mul_mem (b1_z0 h) w1)
      obtain ⟨g, hg⟩ := (zk ∅).1 _ h'
      have fX : ((σ ω)⁻¹ * (θ * σ ω)) (c.ι X') = c.ι X' := by
        rw [RingAut.mul_apply, RingAut.mul_apply, apply_eq_of_mem_inertialCentralizer h (hB ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero n0) _).2 o)) : _ ∈ B')]
        exact (σ ω).symm_apply_apply _
      obtain ⟨d, -, e⟩ := (hu _ g (b1_cm h') (fun c => (hg c).1) (mq _ h').2.1).2 W' dk' le (by rw [map_sub, fX, map_one]) ((mq _ h').2.2 fX)
      exact ⟨d, by rw [← b1_im, ← b1_im, ← (b1_cm w1 d).eq, b1_im (σ ω), ← e, ← b1_im, mul_inv_cancel_left]⟩) _ (k5 (t1 δ))
    have e : ∀ a, c.ι (((γ ω)⁻¹ * (δ.1 * γ ω)) a) = ((σ ω)⁻¹ * (τ δ * σ ω)) (c.ι a) := fun a => by
      rw [RingAut.mul_apply, RingAut.mul_apply, embedding_inv_apply_of_intertwines c (z2 ω), t2, z2]; rfl
    obtain ⟨-, -, g, hg⟩ := gd _ (mul_mem (inv_mem (z1 ω)) (mul_mem (zz (k5 (t1 δ))) (z1 ω))) _ e
    rw [← (z3 ω o).2]
    rintro _ ⟨a, m, rfl⟩
    refine ⟨_, b1_rw (fun a m => ?_) hg m, (γ ω).apply_symm_apply _⟩
    obtain ⟨a', m', k⟩ := this.le ⟨_, ⟨_, m, rfl⟩, rfl⟩
    show c.ι _ ∈ W'.A
    rw [e]
    exact ((RingEquiv.symm_apply_eq (σ ω)).2 k.symm).symm ▸ m'
  refine ⟨K, ϖ, Z', ρ', k3, rr ▸ k4, fun δ => ?_⟩
  obtain ⟨g1, g2, g, g3⟩ := gd _ (zz (k5 (t1 δ))) _ (t2 δ)
  refine ⟨g1, g2, fun a m => i ((t2 δ a).trans (apply_eq_of_mem_inertialCentralizer (inertialCentralizerPResidual_le (k5 (t1 δ))) (hB ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ m) : _ ∈ B'))), ?_, t4 δ⟩
  rintro _ ⟨ω, o, rfl⟩
  have e : δ.1 '' L.LocalDiscRegularFunctions c.T' (V ω) = L.LocalDiscRegularFunctions c.T' (V ω) := Set.Subset.antisymm (Set.image_subset_iff.2 (st ω o δ)) fun a m => ⟨_, st ω o δ⁻¹ a m, δ.1.apply_symm_apply a⟩
  refine ⟨e, fun z h => ?_⟩
  have cv := (z3 ω o).1
  obtain ⟨z', y1, y2⟩ := ((eq _ _ g δ g1 cv g3).2 _ _ z cv e h.1).1
  exact ⟨z', ⟨y1, fun a m f k => y1.2.2 a ((cv.dk.2.2.1 a).2 ⟨(section12_lemma24 _ a).2 fun d => f d (l1 d), cv.dk.1.1 a (((V ω).W.valuation_le_one_iff a).1 k.le), ((pt _ _ cv).2.2.1 a).1 m⟩) k⟩, y2⟩
end ProPGrothendieck.CurveTowers.W
