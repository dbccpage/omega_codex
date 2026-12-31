import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.ClassChains.Transports
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.NoBasePoints

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Dc AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Nl AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem cl_sym_atEveryPrime (hI : InAtEveryPrime p) (l : ℕ) {v : X.F} (hv : v ∈ Φ.V 0) (t : ℕ) : ∃ y : SymAtEveryPrime (Φ.M l) (Φ.M l), y.Conj v ∧
    y.Lat (Φ.zt t l) (Φ.zt t l) (Φ.N l (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v)) := by
  have he := (inl_mem_E0_iff₃_atEveryPrime Φ.toScAtEveryPrime v).2 hv
  have he' := (inl_mem_E0_iff₃_atEveryPrime Φ.toScAtEveryPrime v⁻¹).2 (inv_mem hv)
  obtain ⟨y, hy⟩ := (hI.pair.2 X (Φ.M l)).1 v (Φ.full l) fun w =>
    ⟨fun hw => by simpa only [cj_inl₂_atEveryPrime] using (Φ.N_eq l _ he w hw).1, fun hw => by
      have := (Φ.N_eq l _ he' _ hw).1
      rw [cj_inl₂_atEveryPrime] at this
      simpa [mul_assoc] using this⟩
  exact ⟨y, hy, sym_lat_zt_levelMatrix_atEveryPrime Φ.toApAtEveryPrime t l he y hy.1 fun w hw => (hy.2 w hw).trans (cj_inl₂_atEveryPrime v w).symm⟩

theorem cl_chain_atEveryPrime (hI : InAtEveryPrime p) (i : ℕ) {v : X.F} (hv : v ∈ Φ.V i) (t : ℕ) (δ : (Φ.z i).G.De) :
    ∃ c : ∀ l, TrAtEveryPrime (Φ.zt t l) (Φ.zt t l), (∀ l, (c l).y.Conj v ∧ (c l).N = Φ.N l (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v)) ∧
      (∀ x, (c i).γ x = δ.1 x) ∧ (∀ x : (Φ.zt t i).G.CC, (c i).map x =
        (show (Φ.zt t i).G.De from δ).1 x + (Φ.zt t i).β ((Φ.M i).ab v)) ∧
      ∀ l, i ≤ l → (Φ.st t l).Compat (Φ.st t l) (c l) (c (l + 1)) := by
  have hv0 : v ∈ Φ.V 0 := chain_V_le_V_zero₂_atEveryPrime Φ.toScAtEveryPrime i hv
  have he := (inl_mem_E0_iff₃_atEveryPrime Φ.toScAtEveryPrime v).2 hv0
  obtain ⟨T0, b1, b2, b3, b4⟩ := ((hI.pair.2 X (Φ.M i)).2.2 (Φ.zt t i)).1 v hv δ
  obtain ⟨c, c1, c2⟩ := cl_rec
    (α := fun l => {T : TrAtEveryPrime (Φ.zt t l) (Φ.zt t l) // T.y.Conj v ∧ T.N = Φ.N l (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v)}) i
    (fun l => by
      obtain ⟨y, y1, y2⟩ := cl_sym_atEveryPrime Φ hI l hv0 t
      obtain ⟨T, t1, t2⟩ := hI.pair.1 X X _ _ _ _ y _ y2
      exact ⟨⟨T, t1 ▸ y1, t2⟩⟩)
    ⟨T0, b1, b2.trans (levelMatrix_inl₃_atEveryPrime Φ.toScAtEveryPrime i hv).symm⟩
    (fun l T T' => (Φ.st t l).Compat (Φ.st t l) T.1 T'.1)
    (fun l T => by
      obtain ⟨y, y1, y2⟩ := cl_sym_atEveryPrime Φ hI (l + 1) hv0 t
      obtain ⟨T', t1, t2, t3⟩ := (((hI.pair.2 X (Φ.M l)).2.2 (Φ.zt t l)).2 _ _ _ _ _ _ (Φ.st t l) (Φ.st t l)).1
        T.1 y _ (y1.1.trans T.2.1.1.symm)
        (fun w hw => (y1.2 w hw).trans (T.2.1.2 w (chain_V_succ_le₂_atEveryPrime Φ.toScAtEveryPrime l hw)).symm) y2 (Φ.N_blk l _ he)
      exact ⟨⟨T', t1 ▸ y1, t2⟩, t3⟩)
  refine ⟨fun l => (c l).1, fun l => (c l).2, ?_, ?_, c2⟩
  · simp only [c1]; exact b3
  · simp only [c1]; exact b4

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cl

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Dc AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Nl AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M M' : L0.ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')

theorem cluster_transport_eq₂_atEveryPrime (hI : InAtEveryPrime p) {μ C : ℝ} (hF : s.Fine μ C) (T : TrAtEveryPrime z z) (T' : TrAtEveryPrime z' z') {x' w' : z'.G.CC}
    {x w : z.G.CC} {c c' : M.B} (hx : z'.Cl x') (hw : z'.Cl w') (he : Eqv z'.β w' (T'.map x'))
    (h1 : s.Clu (T'.map x') (T.map (x + z.β c))) (h2 : s.Clu w' (w + z.β c')) :
    ∃ a : M.B, w + z.β c' = T.map x + z.β (T.y.q c) + z.β ((p : ℤ_[p]) ^ s.k • a) := by
  have hc := (levelClassesAtPoint_transport_map_iff_atEveryPrime T' hI.tr x').2 hx
  have := cluster_eq_add_beta_prime_pow_smul_atEveryPrime s hF hc h1 (cluster_of_eqv₄_atEveryPrime s hI.cl hF hw hc he h2)
  rwa [transport_map_add_beta₇_atEveryPrime] at this

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cl

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Dc AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Nl AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem at_nv_of_transport₃_atEveryPrime (hI : InAtEveryPrime p) (l : ℕ) {e : GroupCrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) (T : ∀ t, TrAtEveryPrime (Φ.zt t l) (Φ.zt t l))
    (d1 : ∀ t, (T t).N = Φ.N l e) (γ : ℕ → Φ.C l ≃+* Φ.C l) (d3 : ∀ t, (T t).γ = γ t) (x x' : Φ.I l)
    (hx' : ∀ᶠ t in NonprincipalUltrafilter, Eqv (Φ.zt t l).β (Φ.rep l x' t) ((T t).map (Φ.rep l x t)))
    (y y' : Φ.J l → Φ.C 0) (hat : Φ.PointTendsTo₇ l x y) (hy : ∀ᶠ t in NonprincipalUltrafilter, ∀ j, γ t (Φ.φ0 l (y j)) = Φ.φ0 l (y' j)) :
    Φ.PointTendsTo₇ l x' (Φ.nv l e y') := by
  have c1 : ∀ t a, ‖γ t a‖ = ‖a‖ := fun t a => d3 t ▸ (T t).γ_norm a
  have hE : ∀ᶠ t in NonprincipalUltrafilter, ∀ j b, (Φ.zt t l).E (Φ.rep l x' t) j (Φ.ι0 l b) =
      ∑ i, (Φ.z l).G.io (Φ.N l e j i) * γ t ((Φ.zt t l).E (Φ.rep l x t) i (Φ.ι0 l b)) := by
    filter_upwards [hx', cl_repCl_atEveryPrime Φ l] with t a1 a2 j b
    have e1 := (((hI.cl X _ (Φ.zt t l)).2.2.2.2.2.2.1 _).2.2.2.1 _ a1).2
    have e2 := congrFun (congrFun (etaFormMatrix_transport_map_atEveryPrime (T t) hI.tr (a2 x)) j) (Φ.ι0 l b)
    rw [transportFormMatrix₃AtEveryPrime, d1, d3, Matrix.mul_apply] at e2
    refine Eq.trans ?_ (e2.trans (sum_levelMatrix_row_iota0_atEveryPrime Φ l he b _))
    simp only [PtAtEveryPrime.E, Matrix.of_apply, e1]
  have hY : ∀ᶠ t in NonprincipalUltrafilter, ∀ j b, Φ.Y l x' t j b = ∑ i, (Φ.z l).G.io (Φ.N l e j i) * γ t (Φ.Y l x t i b) := by
    filter_upwards [hE] with t a1 j b
    have hp : (p : Φ.C l) ^ Φ.e t l j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    apply mul_left_cancel₀ hp
    rw [← E_rep_iota0_eq_pow_mul_Y_atEveryPrime, a1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : Φ.N l e j i = 0
    · simp [h]
    · rw [E_rep_iota0_eq_pow_mul_Y_atEveryPrime, map_mul, map_pow, map_natCast, levelMatrix_preserves_exponent_blocks₆_atEveryPrime Φ.toApAtEveryPrime t he l j i h]
      ring
  intro b j j'
  have n3 := (levelMatricesCocycle_of_In_atEveryPrime hI X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn : ∀ j, Φ.φ0 l (Φ.nv l e y' j) = ∑ i, (Φ.z l).G.io (Φ.N l e j i) * Φ.φ0 l (y' i) :=
    fun j => by simp only [ScAtEveryPrime.nv, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, n3]
  have lim : Tendsto (fun t => ∑ i, ∑ i', (Φ.z l).G.io (Φ.N l e j i) * (Φ.z l).G.io (Φ.N l e j' i') *
      γ t (Φ.Y l x t i b * Φ.φ0 l (y i') - Φ.Y l x t i' b * Φ.φ0 l (y i))) NonprincipalUltrafilter (𝓝 (∑ i : Φ.J l, ∑ i' : Φ.J l, 0)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun i' _ => by
      have h0 : Tendsto (fun t => γ t (Φ.Y l x t i b * Φ.φ0 l (y i') - Φ.Y l x t i' b * Φ.φ0 l (y i))) NonprincipalUltrafilter (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [c1]
        exact tendsto_zero_iff_norm_tendsto_zero.1 (hat b i i')
      have := h0.const_mul ((Φ.z l).G.io (Φ.N l e j i) * (Φ.z l).G.io (Φ.N l e j' i'))
      rwa [mul_zero] at this
  simp only [Finset.sum_const_zero] at lim
  refine lim.congr' ((hY.and hy).mono fun t ht => ?_)
  simp only [ht.1, ht.2, hn, map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cl

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Dc AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Nl AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]

theorem pairsPermuteClasses_of_In_atEveryPrime (hI : InAtEveryPrime p) : PairsPermuteClassesAtEveryPrime p := by
  intro X A Φ i v hv δ
  have he := (inl_mem_E0_iff₃_atEveryPrime Φ.toScAtEveryPrime v).2 (chain_V_le_V_zero₂_atEveryPrime Φ.toScAtEveryPrime i hv)
  choose c c1 c2 c3 c4 using fun t => cl_chain_atEveryPrime Φ hI i hv t (δ t)
  have hT : ∀ (l : ℕ) (x : Φ.I l), ∃ x' : Φ.I l,
      ∀ᶠ t in NonprincipalUltrafilter, Eqv (Φ.zt t l).β (Φ.rep l x' t) ((c t l).map (Φ.rep l x t)) := fun l x => by
    refine Ultrafilter.eventually_exists_iff.1 ?_
    filter_upwards [Φ.reps l, cl_repCl_atEveryPrime Φ l] with t a1 a2
    obtain ⟨u, hu, e1⟩ := a1.2.2.2 _ ((levelClassesAtPoint_transport_map_iff_atEveryPrime (c t l) hI.tr _).2 (a2 x))
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨u, e1⟩
  choose T hT using hT
  have hu : ∀ l : ℕ, ∀ᶠ t in NonprincipalUltrafilter, ∀ x x' : Φ.I l, Eqv (Φ.zt t l).β (Φ.rep l x t) (Φ.rep l x' t) → x = x' :=
    fun l => (Φ.reps l).mono fun t h x x' e => h.1 (h.2.2.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ x')) e)
  have hk := fun (l : ℕ) (hl : i ≤ l) (x' : Φ.I (l + 1)) =>
    (((cl_repCl_atEveryPrime Φ (l + 1)).and (hT (l + 1) x')).and ((Φ.limitVector_eventually l x').and (Φ.limitVector_eventually l (T (l + 1) x')))).mono
      fun t h => (Φ.fine t l).elim fun μ h1 => h1.elim fun C h2 =>
        cluster_transport_eq₂_atEveryPrime (Φ.st t l) hI h2.2 (c t l) (c t (l + 1)) (h.1.1 x') (h.1.1 _) h.1.2
          (Φ.pair t l (c t l) (c t (l + 1)) v (c1 t (l + 1)).1 (c4 t l hl) _ _ (h.1.1 x') h.2.1) h.2.2
  have hpar : ∀ l, i ≤ l → ∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x') := fun l hl x' => by
    refine cl_ev_const ?_
    filter_upwards [hk l hl x', hu l, hT l (Φ.par l x')] with t a1 a2 a3
    obtain ⟨a, ha⟩ := a1
    exact (a2 _ _ (cl_eqv_trans_atEveryPrime (Φ.zt t l) a3 (cl_eq_eqv_atEveryPrime (Φ.zt t l) ha))).symm
  have hγ : ∀ t (w w' : Φ.C 0), (δ t).1 (Φ.φ0 i w) = Φ.φ0 i w' → ∀ l, i ≤ l →
      (c t l).γ (Φ.φ0 l w) = Φ.φ0 l w' := fun t w w' h l hl => by
    induction l, hl using Nat.le_induction with
    | base => exact (c2 t _).trans h
    | succ l hl ih => exact ((c4 t l hl).2.2.2.1 (Φ.φ0 l w)).trans (congrArg (Φ.s l).φ ih)
  refine ⟨T, fun l hl => ⟨Finite.injective_iff_bijective.1 fun x x' e => ?_, hpar l hl, fun x y y' h1 h2 => ?_⟩,
    fun x b h => ?_⟩
  · refine cl_ev_const ?_
    filter_upwards [hu l, hT l x, hT l x'] with t a1 a2 a3
    rw [e] at a2
    exact a1 _ _ ((eqv_transport_map_iff₄_atEveryPrime (c t l) _ _).1 (cl_eqv_trans_atEveryPrime (Φ.zt t l) (cl_eqv_symm_atEveryPrime (Φ.zt t l) a2) a3))
  · exact at_nv_of_transport₃_atEveryPrime Φ hI l he (fun t => c t l) (fun t => (c1 t l).2) (fun t => (c t l).γ) (fun _ => rfl) x _ (hT l x)
      y y' h1 (h2.mono fun t h j => hγ t _ _ (h j) l hl)
  · have hx : T i x = x := by
      refine cl_ev_const ?_
      filter_upwards [hu i, hT i x, h] with t a1 a2 a3
      exact a1 _ _ (cl_eqv_trans_atEveryPrime (Φ.zt t i) a2 (cl_eqv_symm_atEveryPrime (Φ.zt t i) (cl_fix_atEveryPrime (Φ.zt t i) (δ t) a3.1 (c3 t _))))
    refine ⟨hx, fun x' hp => cl_ev_const ?_⟩
    filter_upwards [hk i le_rfl x', h] with t a1 a3
    obtain ⟨a, ha⟩ := a1
    rw [hpar i le_rfl, hp, hx, cl_q_conj_atEveryPrime hv _ (c1 t i).1] at ha
    exact cl_cg_atEveryPrime hI.cl (Φ.zt t i) (δ t) _ ha a3.1 (c3 t _) a3.2

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Cl

end
