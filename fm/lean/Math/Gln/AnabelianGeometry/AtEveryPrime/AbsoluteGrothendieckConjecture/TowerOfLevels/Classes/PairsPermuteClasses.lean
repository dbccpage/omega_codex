import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.PairsPermuteClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.TransportChains02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.ClusterTransport02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.TransportedPoint02

namespace AbsoluteGrothendieck.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]

theorem cl_eq_eqv_atEveryPrime {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) {w u : z.G.CC} {c c' a : M.B}
    (h : w + z.β c' = u + z.β c + z.β a) : Eqv z.β u w :=
  ⟨c + a - c', by rw [cl_beta_sub_atEveryPrime, cl_beta_add_atEveryPrime]; linear_combination h⟩

theorem cl_fix_atEveryPrime {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) {x u : z.G.CC} (δ : z.G.De) {n : M.B}
    (h1 : Eqv z.β x (δ.1 x)) (h2 : u = δ.1 x + z.β n) : Eqv z.β x u := cl_eqv_trans_atEveryPrime z h1 ⟨n, h2⟩

theorem cl_cg_atEveryPrime (hI : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) {x u : z.G.CC} (δ : z.G.De) (k : ℕ)
    {c c' a b n : M.B} (h : x + z.β c' = u + z.β c + z.β ((p : ℤ_[p]) ^ k • a)) (h1 : Eqv z.β x (δ.1 x))
    (h2 : u = δ.1 x + z.β n) (h3 : ∀ i, (p : ℤ_[p]) ^ k ∣ z.P x δ i - b i) (i : Fin M.h) :
    (p : ℤ_[p]) ^ k ∣ c' i - (c + b + n) i := by
  have hP : z.β (z.P x δ) = δ.1 x - x := by
    obtain ⟨d, hd⟩ := h1
    exact Classical.epsilon_spec (p := fun a => z.β a = δ.1 x - x) ⟨d, by rw [hd]; ring⟩
  have e : c' = z.P x δ + n + c + (p : ℤ_[p]) ^ k • a := cl_beta_inj_atEveryPrime hI z (by
    rw [cl_beta_add_atEveryPrime, cl_beta_add_atEveryPrime, cl_beta_add_atEveryPrime, hP]
    linear_combination h + h2)
  obtain ⟨d, hd⟩ := h3 i
  refine ⟨d + a i, ?_⟩
  rw [e]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination hd

theorem pairsPermuteClasses_holds₁₁_atEveryPrime (hI : InAtEveryPrime p) : PairsPermuteClassesAtEveryPrime p := by
  intro X A Φ i v hv δ
  have he := (inl_mem_E0_iff_mem_levelSubgroup_zero₂_atEveryPrime Φ.toScAtEveryPrime v).2 (levelSubgroup_le_zero₇_atEveryPrime Φ.toScAtEveryPrime i hv)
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
        cluster_transport_eq_atEveryPrime (Φ.st t l) hI h2.2 (c t l) (c t (l + 1)) (h.1.1 x') (h.1.1 _) h.1.2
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
  · exact transported_class_at_point_atEveryPrime Φ hI l he (fun t => c t l) (fun t => (c1 t l).2) (fun t => (c t l).γ) (fun _ => rfl) x _ (hT l x)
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

end AbsoluteGrothendieck.LevelTower.Cl
