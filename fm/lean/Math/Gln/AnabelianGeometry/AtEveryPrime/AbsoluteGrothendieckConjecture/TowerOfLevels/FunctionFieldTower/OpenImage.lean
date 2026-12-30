import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FunctionFieldTower.OpenImage
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FunctionFieldTower.Action


namespace AbsoluteGrothendieck.LevelTower.To
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A) {K : Type} [Field K] [Algebra (Qb p) K] (f : ∀ l, Φ.J l → K)

theorem to_anti_atEveryPrime {l m : ℕ} (h : l ≤ m) : Φ.V m ≤ Φ.V l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (levelSubgroup_succ_le₄_atEveryPrime _ _).trans ih

def to_G_atEveryPrime (l : ℕ) (U : Subgroup (padicAbsGaloisGroup p)) : Subgroup (ArithSemidirectProduct₂AtEveryPrime A) where
  carrier := {e | e ∈ Φ.E0 ∧ e.left ∈ Φ.V l ∧ glAtEveryPrime e ∈ U}
  mul_mem' := fun {e e'} ⟨a, b, c⟩ ⟨a', b', c'⟩ => ⟨mul_mem a a', by
    have := mul_mem (Φ.N_eq l e a _ b').1 b
    simpa [cjAtEveryPrime] using this, mul_mem c c'⟩
  one_mem' := ⟨one_mem _, one_mem _, one_mem _⟩
  inv_mem' := fun {e} ⟨a, b, c⟩ => ⟨inv_mem a, by
    have := (Φ.N_eq l e⁻¹ (inv_mem a) _ (inv_mem b)).1
    simpa [cjAtEveryPrime] using this, inv_mem c⟩

theorem to_G_nhds_atEveryPrime (l : ℕ) {U : Subgroup (padicAbsGaloisGroup p)} (hU : IsOpen (U : Set (padicAbsGaloisGroup p))) (e : ArithSemidirectProduct₂AtEveryPrime A) :
    ∀ᶠ q : X.F × A.G1 in 𝓝 (e.left, e.right), e⁻¹ * ⟨q.1, q.2⟩ ∈ to_G_atEveryPrime Φ l U := by
  have c1 : Continuous fun q : X.F × A.G1 => (e⁻¹ * ⟨q.1, q.2⟩ : ArithSemidirectProduct₂AtEveryPrime A).left :=
    continuous_const.mul (A.cont.comp (continuous_const.prodMk continuous_fst))
  have c2 : Continuous fun q : X.F × A.G1 => glAtEveryPrime (e⁻¹ * ⟨q.1, q.2⟩ : ArithSemidirectProduct₂AtEveryPrime A) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_snd)
  have e1 : e⁻¹ * ⟨e.left, e.right⟩ = 1 := inv_mul_cancel e
  filter_upwards [((Φ.M l).ex.1.preimage c1).mem_nhds (by simp only [Set.mem_preimage, e1]; exact one_mem _),
    ((hU.inter Φ.U0_open).preimage c2).mem_nhds (by simp only [Set.mem_preimage, e1]; exact ⟨one_mem _, one_mem _⟩)]
    with q h1 h2
  exact ⟨(Φ.mem0 _).2 ⟨levelSubgroup_le_zero₇_atEveryPrime _ l h1, h2.2⟩, h1, h2.1⟩
variable (hf : IntermediateField.adjoin (Qb p) {u : K | ∃ l j, u = f l j} = ⊤)
include hf

theorem to_cont_atEveryPrime (z : K) : ∃ (l : ℕ) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ e : to_E_atEveryPrime Φ f, (e : ArithSemidirectProduct₂AtEveryPrime A) ∈ to_G_atEveryPrime Φ l U → to_act_atEveryPrime Φ f hf e z = z := by
  have two : ∀ (x y : K) (op : K), (∀ α : RingAut K, α x = x → α y = y → α op = op) →
      (∃ (l : ℕ) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
        ∀ e : to_E_atEveryPrime Φ f, (e : ArithSemidirectProduct₂AtEveryPrime A) ∈ to_G_atEveryPrime Φ l U → to_act_atEveryPrime Φ f hf e x = x) →
      (∃ (l : ℕ) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
        ∀ e : to_E_atEveryPrime Φ f, (e : ArithSemidirectProduct₂AtEveryPrime A) ∈ to_G_atEveryPrime Φ l U → to_act_atEveryPrime Φ f hf e y = y) →
      ∃ (l : ℕ) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
        ∀ e : to_E_atEveryPrime Φ f, (e : ArithSemidirectProduct₂AtEveryPrime A) ∈ to_G_atEveryPrime Φ l U → to_act_atEveryPrime Φ f hf e op = op :=
    fun x y op h ⟨l, U, a, b⟩ ⟨m, U', a', b'⟩ => ⟨max l m, U ⊓ U', a.inter a', fun e he => h _
      (b e ⟨he.1, to_anti_atEveryPrime Φ (le_max_left _ _) he.2.1, he.2.2.1⟩)
      (b' e ⟨he.1, to_anti_atEveryPrime Φ (le_max_right _ _) he.2.1, he.2.2.2⟩)⟩
  refine to_ind_atEveryPrime Φ f hf (fun z => ∃ (l : ℕ) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ e : to_E_atEveryPrime Φ f, (e : ArithSemidirectProduct₂AtEveryPrime A) ∈ to_G_atEveryPrime Φ l U → to_act_atEveryPrime Φ f hf e z = z) (fun s => ⟨0, MulAction.stabilizer _ s, stabilizer_isOpen_of_isIntegral s, fun e he => ?_⟩)
    (fun l j => ?_) (fun x y => two x y _ fun α a b => by rw [map_add, a, b])
    (fun x y => two x y _ fun α a b => by rw [map_mul, a, b])
    (fun x h => two x x _ (fun α a _ => by rw [map_inv₀, a]) h h) z
  · exact ((to_act_rel_atEveryPrime Φ f hf e).1 s).trans (congrArg _ he.2.2)
  · obtain ⟨U, h1, -, h2⟩ := exists_open_levelMatrix_eq_one₄_atEveryPrime Φ.toScAtEveryPrime l
    exact ⟨l, U, h1, fun e he => to_act_f_atEveryPrime Φ f hf e l (h2 e he.2.1 he.2.2).2 j⟩

theorem to_closed_atEveryPrime : IsClosed {q : X.F × A.G1 | (⟨q.1, q.2⟩ : ArithSemidirectProduct₂AtEveryPrime A) ∈ to_E_atEveryPrime Φ f} := by
  refine isClosed_of_closure_subset fun q hq => ?_
  set S := {q : X.F × A.G1 | (⟨q.1, q.2⟩ : ArithSemidirectProduct₂AtEveryPrime A) ∈ to_E_atEveryPrime Φ f}
  haveI : (𝓝[S] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq
  let e : ArithSemidirectProduct₂AtEveryPrime A := ⟨q.1, q.2⟩
  have hS : ∀ᶠ r in 𝓝[S] q, r ∈ S := self_mem_nhdsWithin
  have hG : ∀ (l : ℕ) {U : Subgroup (padicAbsGaloisGroup p)}, IsOpen (U : Set (padicAbsGaloisGroup p)) →
      ∀ᶠ r : X.F × A.G1 in 𝓝[S] q, e⁻¹ * ⟨r.1, r.2⟩ ∈ to_G_atEveryPrime Φ l U := fun l U hU =>
    (to_G_nhds_atEveryPrime Φ l hU e).filter_mono nhdsWithin_le_nhds
  have he : e ∈ Φ.E0 := by
    obtain ⟨r, h1, h2⟩ := (hS.and (hG 0 (U := ⊤) isOpen_univ)).exists
    have := mul_mem h1.1 (inv_mem h2.1)
    rwa [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
  have hw : ∀ z, ∃ w, ∀ᶠ r in 𝓝[S] q, ∀ h : r ∈ S, to_act_atEveryPrime Φ f hf ⟨_, h⟩ z = w := fun z => by
    obtain ⟨l, U, h1, h2⟩ := to_cont_atEveryPrime Φ f hf z
    obtain ⟨r0, a1, a2⟩ := (hS.and (hG l h1)).exists
    refine ⟨to_act_atEveryPrime Φ f hf ⟨_, a1⟩ z, (hG l h1).mono fun r hr h => ?_⟩
    have := h2 (⟨_, a1⟩⁻¹ * ⟨_, h⟩) (by
      have := mul_mem (inv_mem a2) hr
      simpa [mul_assoc] using this)
    rw [map_mul, map_inv, RingAut.mul_apply] at this
    exact ((to_act_atEveryPrime Φ f hf ⟨_, a1⟩).symm_apply_eq.1 this)
  choose w hw using hw
  have key : ∀ (x y : K), (∀ᶠ r in 𝓝[S] q, r ∈ S → x = y) → x = y := fun x y h =>
    let ⟨_, h1, h2⟩ := (hS.and h).exists; h2 h1
  let g : K →+* K :=
    { toFun := w
      map_one' := key _ _ ((hw 1).mono fun r a h => by rw [← a h, map_one])
      map_mul' := fun x y => key _ _ (by
        filter_upwards [hw (x * y), hw x, hw y] with r a b c h using by rw [← a h, ← b h, ← c h, map_mul])
      map_zero' := key _ _ ((hw 0).mono fun r a h => by rw [← a h, map_zero])
      map_add' := fun x y => key _ _ (by
        filter_upwards [hw (x + y), hw x, hw y] with r a b c h using by rw [← a h, ← b h, ← c h, map_add]) }
  have hg : to_Rel_atEveryPrime Φ f (algebraMap (Qb p) K) f e g := by
    refine ⟨fun s => key _ _ ?_, fun l => funext fun j => key _ _ ?_⟩
    · filter_upwards [hw (algebraMap (Qb p) K s), hG 0 (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) s)] with r a b h
      refine (a h).symm.trans (((to_act_rel_atEveryPrime Φ f hf ⟨_, h⟩).1 s).trans (congrArg _ ?_))
      exact (glAtEveryPrime e).symm_apply_eq.1 b.2.2
    · obtain ⟨U, h1, -, h2⟩ := exists_open_levelMatrix_eq_one₄_atEveryPrime Φ.toScAtEveryPrime l
      filter_upwards [eventually_all.2 fun k => hw (f l k), hG l h1] with r a b h
      have e1 := to_N_mul_atEveryPrime Φ l he b.1
      rw [mul_inv_cancel_left, to_N_one_atEveryPrime Φ l b.1 (h2 _ b.2.1 b.2.2).2, Matrix.map_one _ (map_zero _) (map_one _),
        mul_one] at e1
      rw [← e1]
      refine Eq.trans ?_ (congrFun ((to_act_rel_atEveryPrime Φ f hf ⟨_, h⟩).2 l) j)
      exact congrFun (congrArg _ (funext fun k => (a k h).symm)) j
  obtain ⟨α, h1, -⟩ := to_mk_atEveryPrime Φ f hf _ he (RingHom.id K) g (fun _ => rfl) hg
  exact ⟨he, α, h1⟩

theorem to_img_atEveryPrime (hI : InAtEveryPrime p) (hyy : LimitPointPropertiesAtEveryPrime p) (hcnt : OrbitCountBoundAtEveryPrime p) (hG : G0AtEveryPrime X) {a : Φ.J 0} (τ : K →+* Φ.C 0)
    (hτ : Φ.IsOverPadicAlgClosure τ) (hch : Φ.Chain a fun l j => τ (f l j)) (l : ℕ) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ σ ∈ U, ∃ e : to_E_atEveryPrime Φ f, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ Φ.V l ∧ glAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) = σ := by
  classical
  let Z : Subgroup A.G1 := (to_E_atEveryPrime Φ f ⊓ to_G_atEveryPrime Φ l ⊤).map SemidirectProduct.rightHom
  let U1 : Subgroup A.G1 := Φ.U0.subgroupOf A.G1
  haveI : CompactSpace A.G1 := isCompact_iff_compactSpace.1 (A.G1.isClosed_of_isOpen A.G1_open).isCompact
  have hZc : IsClosed (Z : Set A.G1) := by
    have := isClosedMap_snd_of_compactSpace _ ((to_closed_atEveryPrime Φ f hf).inter
      (((Φ.V l).isClosed_of_isOpen (Φ.M l).ex.1).preimage continuous_fst))
    convert this using 1
    exact Set.ext fun σ => ⟨fun ⟨e, h, h'⟩ => ⟨(e.left, e.right), ⟨h.1, h.2.2.1⟩, h'⟩,
      fun ⟨q, h, h'⟩ => ⟨⟨q.1, q.2⟩, ⟨h.1, h.1.1, h.2, trivial⟩, h'⟩⟩
  have hle : Z ≤ U1 := fun σ ⟨e, h, h'⟩ => h' ▸ ((Φ.mem0 e).1 h.1.1).2
  have hn : ∀ i j : Φ.J 0, ‖(1 : Matrix (Φ.J 0) (Φ.J 0) ℂ_[p]) i j‖ ≤ 1 := fun i j => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have hfin : Finite (U1 ⧸ Z.subgroupOf U1) := by
    by_contra hc
    haveI := not_finite_iff_infinite.1 hc
    let s : Fin (Φ.M l).R → U1 := fun i => ((Infinite.natEmbedding (U1 ⧸ Z.subgroupOf U1) i).out)
    let e : Fin (Φ.M l).R → ArithSemidirectProduct₂AtEveryPrime A := fun i => SemidirectProduct.inr (s i)
    have he : ∀ i, e i ∈ Φ.E0 := fun i => (Φ.mem0 _).2 ⟨one_mem _, (s i).2⟩
    choose γ0 g1 g2 g3 g4 using fun i => (hI.emb _ _ (Φ.z 0).G (Φ.z 0).G (glAtEveryPrime (e i)) 1 1 hn hn (mul_one _)).1
    let γ := fun i => RingEquiv.ofBijective (γ0 i) ⟨(γ0 i).injective, g4 i (mul_one _)⟩
    have hs : ∀ i s, γ0 i (algebraMap (Qb p) (Φ.C 0) s) = algebraMap (Qb p) (Φ.C 0) (glAtEveryPrime (e i) s) := fun i s =>
      (g2 i _).trans (congrArg _ (padicAbsGalois_smul_coe _ _))
    have hι : ∀ m j, τ (f m (Φ.ι0 m j)) = τ (f 0 j) := fun m j => by
      induction m with
      | zero => rfl
      | succ m ih => exact ((hch m).2 _).trans ih
    let y : Fin (Φ.M l).R → ∀ m, Φ.J m → Φ.C 0 := fun i m => Φ.nv m (e i) fun j => γ0 i (τ (f m j))
    have hy : ∀ i, Φ.Chain a (y i) := fun i m => by
      have h1 := (hyy X A hG Φ a m).2 _ (hch m).1
      refine ⟨h1.1 _ (he i) K (f m) τ ((γ0 i).comp τ) hτ (fun _ => rfl) (fun s => (congrArg _ (hτ s)).trans (hs i s)) ?_,
        fun j => (nv_succ_apply_iota₂_atEveryPrime _ m (he i) _ j).trans (by simp only [(hch m).2, y])⟩
      have := congrArg (γ0 i) h1.2.2.2.2.1
      simpa [g3, Matrix.one_apply, apply_ite] using this
    refine absurd ((hcnt X A hG Φ a).2.1 l _ y hy fun i j v hv h => ?_) (lt_irrefl _)
    have hv0 := (inl_mem_E0_iff_mem_levelSubgroup_zero₂_atEveryPrime Φ.toScAtEveryPrime v).2 (levelSubgroup_le_zero₇_atEveryPrime _ l hv)
    have r1 : to_Rel_atEveryPrime Φ f (algebraMap (Qb p) (Φ.C 0)) (y j) (SemidirectProduct.inl v * e i) ((γ0 i).comp τ) :=
      ⟨fun s => (congrArg _ (hτ s)).trans (hs i s), fun m => by
        rw [h m, to_N_mul_atEveryPrime Φ m hv0 (he i), to_v_mul_atEveryPrime, ScAtEveryPrime.nF, nv_eq_algebraic_matrix_action₂_atEveryPrime Φ m hv0]
        simp only [y, nv_eq_algebraic_matrix_action₂_atEveryPrime Φ m (he i)]
        rfl⟩
    have r2 : to_Rel_atEveryPrime Φ (fun m k => τ (f m k)) (algebraMap (Qb p) (Φ.C 0)) (y j) (e j) (γ j).toRingHom :=
      ⟨hs j, fun m => (nv_eq_algebraic_matrix_action₂_atEveryPrime Φ m (he j) _).symm⟩
    have r3 := to_comp_atEveryPrime Φ f (inv_mem (he j)) (mul_mem hv0 (he i)) (to_inv_atEveryPrime Φ _ (he j) r2) r1
    have hm := mul_mem (inv_mem (he j)) (mul_mem hv0 (he i))
    obtain ⟨α, h1, -⟩ := to_mk_atEveryPrime Φ f hf (algebraMap (Qb p) (Φ.C 0)) hm τ _ hτ r3
    have hz : ((s j)⁻¹ * s i : U1) ∈ Z.subgroupOf U1 := ⟨_, ⟨⟨hm, α, h1⟩, (to_G_atEveryPrime Φ l ⊤).mul_mem
      ((to_G_atEveryPrime Φ l ⊤).inv_mem ⟨he j, one_mem _, trivial⟩)
      ((to_G_atEveryPrime Φ l ⊤).mul_mem ⟨hv0, hv, trivial⟩ ⟨he i, one_mem _, trivial⟩)⟩, by simp [e]⟩
    have := QuotientGroup.eq.2 hz
    simp only [s, QuotientGroup.out_eq'] at this
    exact Fin.ext ((Infinite.natEmbedding _).injective this).symm
  haveI : U1.FiniteIndex := by
    haveI := Subgroup.quotient_finite_of_isOpen U1 (Φ.U0_open.preimage continuous_subtype_val)
    exact Subgroup.finiteIndex_of_finite_quotient
  haveI : Z.FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index hle]
    exact mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.FiniteIndex.index_ne_zero⟩
  refine ⟨Z.map A.G1.subtype, A.G1_open.isOpenMap_subtype_val _ (Z.isOpen_of_isClosed_of_finiteIndex hZc), ?_⟩
  rintro _ ⟨_, ⟨e, h, rfl⟩, rfl⟩
  exact ⟨⟨e, h.1⟩, h.2.2.1, rfl⟩

end

end AbsoluteGrothendieck.LevelTower.To
