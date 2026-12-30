import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Dichotomy.FixedFamily
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInductionCapping

noncomputable section
namespace ProPGrothendieck.SO.D
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.DualityKoszulLatticeNorm AbsoluteGrothendieck.SurfaceGroupFreeCover ProPGrothendieck.SO.C ProPGrothendieck.SO.U Topology Filter
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_convolution_eq_of_isPGroup {P : Type} [Group P] [Fintype P] (h : IsPGroup p P) {f : P → ℤ_[p]} (u : PadicInt.toZMod (∑ t, f t) ≠ 0) (g : P → ℤ_[p]) : ∃ a : P → ℤ_[p], ∀ t, ∑ x, f (t * x) * a x = g t := by
  classical
  refine (Matrix.mulVec_surjective_iff_isUnit (A := .of fun t x => f (t * x)) |>.2 ((Matrix.isUnit_iff_isUnit_det _).2 (by_contra fun n => ?_)) g).imp fun a => congrFun
  obtain ⟨v, v0, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ((RingHom.map_det _ _).symm.trans (PadicInt.ker_toZMod.ge n))
  let K := LinearMap.ker (PadicInt.toZMod.mapMatrix (Matrix.of fun t x => f (t * x))).mulVecLin
  let : MulAction P K := { smul g w := ⟨fun x => w.1 (g⁻¹ * x), funext fun t => .trans (Fintype.sum_equiv (.mulLeft g⁻¹) _ _ fun x => by simp [mul_assoc]) (congrFun w.2 (t * g))⟩
                           one_smul w := Subtype.ext (funext fun x => congrArg w.1 (by simp)), mul_smul a b w := Subtype.ext (funext fun x => congrArg w.1 (by simp [mul_assoc])) }
  have : Nontrivial K := ⟨⟨v, e⟩, 0, fun z => v0 (congrArg Subtype.val z)⟩
  obtain ⟨w, a, b⟩ := h.exists_fixed_point_of_prime_dvd_card_of_fixed_point K (a := 0) (by rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]; exact dvd_pow_self _ Module.finrank_pos.ne') fun _ => rfl
  have c : ∀ x, w.1 x = w.1 1 := fun x => (congrFun (congrArg Subtype.val (a x)) x).symm.trans (congrArg w.1 (inv_mul_cancel x))
  have : ∑ x, PadicInt.toZMod (f (1 * x)) * w.1 x = 0 := congrFun w.2 1
  simp only [one_mul, fun x => congrArg (PadicInt.toZMod (f x) * ·) (c x), ← Finset.sum_mul, ← map_sum] at this
  exact b (Subtype.ext (funext fun x => ((c x).trans ((mul_eq_zero.1 this).resolve_left u)).symm))
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ] {R : Subgroup Φ} {U : ℕ → Subgroup Φ}
omit [T2Space Φ] in
theorem exists_transfer_eq_restrict (hP : ProP p Φ) {d} {x : Fin d → (⊤ : Subgroup Φ)} (hx : FreeSys p ⊤ d x) (V : Subgroup Φ) [n : V.Normal] [Fintype (Φ ⧸ V)] (o : IsOpen (V : Set Φ)) {l : Φ → ℤ_[p]} (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn ⊤ l) :
    ∃ m, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn V m ∧ ∀ r ∈ V, ∑ t : Φ ⧸ V, m (t.out⁻¹ * r * t.out) = l r := by
  classical
  have := QuotientGroup.discreteTopology o
  let τ : Φ ⧸ V →* MulAut (Φ ⧸ V → Multiplicative ℤ_[p]) := mulAutArrow
  have c : Continuous fun z : (Φ ⧸ V) × _ => τ z.1 z.2 := continuous_prod_of_discrete_left.2 fun g => continuous_pi fun t => continuous_apply (g⁻¹ * t)
  let : TopologicalSpace (_ ⋊[τ] _) := .induced SemidirectProduct.equivProd inferInstance
  have i : IsEmbedding (SemidirectProduct.equivProd (φ := τ)) := ⟨⟨rfl⟩, Equiv.injective _⟩
  have c1 : Continuous (SemidirectProduct.left (φ := τ)) := continuous_fst.comp i.continuous
  have c2 : Continuous (SemidirectProduct.right (φ := τ)) := continuous_snd.comp i.continuous
  have : IsTopologicalGroup (_ ⋊[τ] _) :=
    { continuous_mul := i.continuous_iff.2 ((c1.fst'.mul (c.comp (c2.fst'.prodMk c1.snd'))).prodMk (c2.fst'.mul c2.snd'))
      continuous_inv := i.continuous_iff.2 ((c.comp (c2.inv.prodMk c1.inv)).prodMk c2.inv) }
  have : CompactSpace (_ ⋊[τ] _) := (SemidirectProduct.equivProd.toHomeomorphOfIsInducing i.1).symm.compactSpace
  have := i.t2Space
  have : TotallyDisconnectedSpace (Multiplicative ℤ_[p]) := inferInstanceAs (TotallyDisconnectedSpace ℤ_[p])
  have := i.isTotallyDisconnected_range.1 (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨f, cf, fx⟩ := exists_continuous_hom_lift_of_freeSystem p _ hx (_ ⋊[τ] _) (fun O a _ => have := O.quotient_finite_of_isOpen a; IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun s => by
    obtain ⟨k, e⟩ := IsPGroup.iff_card.2 (hP V o n) s.right
    obtain ⟨z, e⟩ := SemidirectProduct.range_inl_eq_ker_rightHom.ge (show s ^ p ^ k ∈ _ from (map_pow SemidirectProduct.rightHom s _).trans e)
    have : Tendsto (fun j : ℕ => (SemidirectProduct.inl (z ^ p ^ j) : _ ⋊[τ] _)) atTop (𝓝 1) := i.tendsto_nhds_iff.2 ((tendsto_pi_nhds.2 fun t => show Tendsto (fun j : ℕ => p ^ j • (z t).toAdd) _ (𝓝 0) by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).mul_const (z t).toAdd).prodMk_nhds tendsto_const_nhds)
    obtain ⟨j, w⟩ := (this.eventually_mem (a.mem_nhds O.one_mem)).exists
    exact ⟨k + j, (QuotientGroup.eq_one_iff (s ^ p ^ (k + j))).2 (by rwa [pow_add, pow_mul, ← e, ← map_pow])⟩)) fun i => ⟨Pi.mulSingle 1 (.ofAdd (l (x i))), (x i : Φ)⟩
  have e1 : ∀ y, (f y).right = y := freeProP_hom_ext p hP hx (SemidirectProduct.rightHom.comp f) (QuotientGroup.mk' V) (c2.comp cf) QuotientGroup.continuous_mk fun i => congrArg SemidirectProduct.right (fx i)
  have e2 : ∀ y z t, (f (y * z)).left t = (f y).left t * (f z).left ((y : Φ ⧸ V)⁻¹ * t) := fun y z t => by rw [map_mul, ← e1]; rfl
  have e3 : ∀ y, ∏ t, (f y).left t = .ofAdd (l y) := freeProP_hom_ext p hP hx (.mk' (fun y => ∏ t, (f y).left t) fun y z => by simp only [e2, Finset.prod_mul_distrib]; exact congrArg _ (Equiv.prod_comp (.mulLeft (y : Φ ⧸ V)⁻¹) (f z).left))
    (.mk' (fun y => .ofAdd (l y)) fun y z => h.2 y trivial z trivial) (continuous_finsetProd _ fun t _ => (continuous_apply t).comp (c1.comp cf)) (continuousOn_univ.1 h.1) fun i => by simp [fx]; rfl
  refine ⟨fun y => ((f y).left 1).toAdd, ⟨((continuous_apply 1).comp (c1.comp cf)).continuousOn, fun y a z _ => by simp [-map_mul, e2, (QuotientGroup.eq_one_iff y).2 a]⟩, fun r a => .trans (Finset.sum_congr rfl fun t _ => ?_) (e3 r)⟩
  have := (e2 t.out (t.out⁻¹ * r * t.out) t).symm.trans (by rw [mul_assoc, mul_inv_cancel_left, e2])
  rw [QuotientGroup.out_eq', inv_mul_cancel, (QuotientGroup.eq_one_iff r).2 a, inv_one, one_mul, mul_comm] at this
  exact congrArg Multiplicative.toAdd (mul_right_cancel this)
theorem exists_padic_family_not_Ext (T : IsCofinalOpenNormalTower R U) (hP : ProP p Φ) (hF : IsFreeProP p (⊤ : Subgroup Φ)) {β : ℕ → Φ → ℤ_[p]} (f : Fam R U β) (x : Fix R U β) (n : ¬ ∀ i, Ext R (U i) (β i)) : ∃ B : ℕ → Φ → ℤ_[p], Fam R U B ∧ Fix R U B ∧ ∃ i, ¬ Ext R (U i) fun r => PadicInt.toZMod (B i r) := by
  have t := T.2.2.2.1
  have hFr := fun i => AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p Φ hP hF (U i) (t i).2.1
  obtain ⟨e, h1, h2⟩ : ∃ a : ℕ, (∀ j, ∃ χ, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U j) χ ∧ ∀ r ∈ R, ∃ z, β j r - χ r = p ^ a * z) ∧ ¬ ∀ j, ∃ χ, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U j) χ ∧ ∀ r ∈ R, ∃ z, β j r - χ r = p ^ (a + 1) * z := by_contra fun o =>
    n fun i => (u2_cl hP hF (t i).2.1 (t i).2.2.2 (β := fun _ : Unit => β i) (fun _ => continuous_const) 0).2 () fun a => a.rec (motive := fun a => ∀ j, ∃ χ, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U j) χ ∧ ∀ r ∈ R, ∃ z, β j r - χ r = p ^ a * z)
      (fun j => ⟨0, ⟨continuousOn_const, by simp⟩, by simp⟩) (fun a q => by_contra fun w => o ⟨a, q, w⟩) i
  obtain ⟨ch, hc⟩ := exists_compatible_homs_mod p R U β T hFr f _ h1
  have g := u2_fs T f ⟨fun i => u2_hi (hc i).1 (t i).2.2.2, fun i => (hc i).2.2⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Φ → ℤ_[p], B = fun i r => padicIntDivPrimePow p e (β i r - ch i r) := ⟨_, rfl⟩
  have b i r (m : r ∈ R) : (p : ℤ_[p]) ^ e * B i r = β i r - ch i r := hB ▸ prime_pow_mul_divPrimePow p ((hc i).2.1 r m)
  have ne := padicInt_prime_pow_ne_zero p e
  have fi i := finite_quotient_subgroupOf_of_isOpen (U i) _ (t (i + 1)).2.1
  have gB : Fam R U B := ⟨fun i => ⟨⟨hB ▸ continuousOn_divPrimePow p (g.1 i).1.1 (hc i).2.1, fun y u z v => mul_left_cancel₀ ne (by rw [mul_add, b _ _ u, b _ _ v, b _ _ (mul_mem u v)]; exact (g.1 i).1.2 y u z v)⟩,
    fun y u z v => mul_left_cancel₀ ne (by rw [b _ _ v, b _ _ (T.1.conj_mem z v y)]; exact (g.1 i).2 y u z v)⟩, fun i r m => mul_left_cancel₀ ne (by
      rw [b _ _ m]
      exact (g.2 i r m).trans ((corestriction_congr _ _ fun v _ => (b _ _ (inv_mul_mul_mem_of_normal T.1 m v)).symm).trans (corestriction_map _ _ (AddMonoidHom.mulLeft ((p : ℤ_[p]) ^ e)) (B (i + 1)) r)))⟩
  refine ⟨B, gB, fun i y => ?_, by_contra fun o => h2 fun j => ?_⟩
  · have := T.1
    have := fun i => (t i).1
    exact family_extends_of_prime_pow_mul_extends p R U hP hF T e _ (u2_fs T (β := fun j r => B j (y * r * y⁻¹)) ⟨fun j => cl_inv_conj T.1 (fun z m => (t j).1.conj_mem z m y) (gB.1 j),
      fun j r m => (gB.2 j _ (T.1.conj_mem r m y)).trans (corestriction_conj R _ _ (gB.1 _).2 y m).symm⟩ gB) (fun j => by
        have q : Ext R (U j) (ch j) := ⟨_, (hc j).1, fun _ _ => rfl⟩
        obtain ⟨χ, u, v⟩ := cl_ext_add (x j y) (cl_ext_add (cl_ext_neg (cl_ext_conj T.1 (fun z m => (t j).1.conj_mem z m y) q)) q)
        exact ⟨χ, u, fun r m => by simp only [v r m, mul_sub, b _ _ m, b _ _ (T.1.conj_mem r m y)]; ring⟩) i
  obtain ⟨η, u, v⟩ := not_not.1 (not_exists.1 o j)
  obtain ⟨_, a, ha⟩ := hFr j
  obtain ⟨l, u', v'⟩ := exists_padicInt_lift_hom_of_freeSys p (U j) (t j).2.1 ha η u
  refine ⟨fun z => ch j z + p ^ e * l z, ⟨(hc j).1.1.add (continuousOn_const.mul u'.1), fun y a z b => by simp only [(hc j).1.2 y a z b, u'.2 y a z b]; ring⟩, fun r m => ?_⟩
  obtain ⟨w, q⟩ := exists_eq_prime_mul_of_toZMod_eq_zero p (v := B j r - l r) (by rw [map_sub, v' r ((t j).2.2.2 m), v r m, sub_self])
  exact ⟨w, by linear_combination (p : ℤ_[p]) ^ e * q - b j r m⟩
theorem exists_surface_quotient_of_not_extends (T : IsCofinalOpenNormalTower R U) (hP : ProP p Φ) (hF : IsFreeProP p (⊤ : Subgroup Φ)) {β : ℕ → Φ → ℤ_[p]} (f : Fam R U β) (x : Fix R U β) (n : ¬ ∀ i, Ext R (U i) (β i)) : ∃ i g, 1 ≤ g ∧ AbsoluteGrothendieck.UniformWeights.IsProPSurfaceQuotient p (U i) R g := by
  classical
  obtain ⟨B, f, fx, j, n⟩ := exists_padic_family_not_Ext T hP hF f x n
  have t := T.2.2.2.1
  have zc := continuous_padicInt_toZMod p
  have rd : ∀ {V} {η : Φ → ℤ_[p]}, Ext R V η → Ext R V fun r => PadicInt.toZMod (η r) := fun ⟨χ, u, v⟩ => ⟨fun z => PadicInt.toZMod (χ z), ⟨zc.comp_continuousOn u.1, fun y a z b => by simp only [u.2 y a z b, map_add]⟩, fun r m => congrArg _ (v r m)⟩
  have f' : Fam R U fun i r => PadicInt.toZMod (B i r) := ⟨fun i => ⟨⟨zc.comp_continuousOn (f.1 i).1.1, fun y u z v => by simp only [(f.1 i).1.2 y u z v, map_add]⟩, fun y u z v => congrArg _ ((f.1 i).2 y u z v)⟩,
    fun i r m => have := finite_quotient_subgroupOf_of_isOpen (U i) _ (t (i + 1)).2.1; (congrArg _ (f.2 i r m)).trans (corestriction_map _ _ (PadicInt.toZMod (p := p)).toAddMonoidHom _ r).symm⟩
  obtain ⟨Ψ, _, _, _, _, _, _, d, x, θ, r, hP', hx, c, hB, on, mr, nr, cl, lv⟩ := surfaceQuotient_one_relator p as_h2 Φ R U _ _ _ hP hF T f' (fun i y => by simpa only [map_sub] using rd (fx i y)) (t j).2.2.1 fun e => n (cl_ext_congr (fun r m => (f'.2 j r m).symm) e)
  have := T.1
  have nR := T.1.comap θ
  have : CompactSpace (U j) := isCompact_iff_compactSpace.1 ((U j).isClosed_of_isOpen (t j).2.1).isCompact
  have cR : IsClosed (R.subgroupOf (U j) : Set (U j)) := T.2.1.preimage continuous_subtype_val
  have := AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup.totallyDisconnected_quotient_of_isClosed _ cR
  let q := (QuotientGroup.mk' (R.subgroupOf (U j))).comp (θ.codRestrict _ hB)
  have qk : q.ker = R.comap θ := Subgroup.ext fun z => QuotientGroup.eq_one_iff (θ.codRestrict _ hB z)
  suffices z : ∀ l : Ψ → ℤ_[p], AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn ⊤ l → l r = 0 by
    obtain ⟨g, a, b, g1, hS⟩ := AbsoluteGrothendieck.UniformWeights.freeQuotientIsSurfaceGroup_holds₂ p Ψ _ d x q _ hP' hx (QuotientGroup.continuous_mk.comp (c.subtype_mk _)) (QuotientGroup.mk_surjective.forall.2 fun y => (on y y.2).imp fun z e =>
      (QuotientGroup.eq_iff_div_mem.2 (by rw [div_eq_mul_inv]; exact e)).symm) (fun l hl => qk ▸ d2_van _ r cl l (u2_hi hl le_top) (z l hl))
      (fun O _ u v => qk ▸ lv O u (qk ▸ v)) ⟨r, qk.ge mr, nr⟩
    exact ⟨j, g, g1, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance, QuotientGroup.mk' _, a, b, ⟨QuotientGroup.continuous_mk, QuotientGroup.mk_surjective, fun v => QuotientGroup.eq_one_iff _⟩, hS⟩
  refine fun l hl => by_contra fun l0 => n (rd (family_extends_of_prime_pow_mul_extends p R U hP hF T (l r).valuation B f (fun i => u2_dn T (family_const_mul p R U T B f _) i (j + 1) ?_) j))
  have cr := family_eq_corestriction_add p R U T B f j i _ mr
  have le : U (j + 1 + i) ≤ U j := antitone_nat_of_succ_le (fun i => (t i).2.2.1) (by omega)
  rw [add_comm i]
  generalize j + 1 + i = k at *
  have := (t k).1.comap θ
  have o : IsOpen ((U k).comap θ : Set Ψ) := (t k).2.1.preimage c
  have := Subgroup.quotient_finite_of_isOpen _ o
  have := Fintype.ofFinite (Ψ ⧸ (U k).comap θ)
  have : CompactSpace ((U k).comap θ) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  have lR : R.comap θ ≤ (U k).comap θ := Subgroup.comap_mono (t k).2.2.2
  rw [on_cor_pull T.1 (t k).2.2.2 θ hB on (f.1 k).2 mr, finsum_eq_sum_of_fintype] at cr
  replace nr := fun e => nr ((f'.2 j _ mr).symm.trans ((congrArg _ cr).trans e))
  obtain ⟨m, hm, e⟩ := exists_transfer_eq_restrict hP' hx _ o hl
  obtain ⟨a, ha⟩ := exists_convolution_eq_of_isPGroup (IsPGroup.iff_card.2 (hP' _ o ‹_›)) nr fun t => m (t.out⁻¹ * r * t.out)
  have wd : ∀ {η : Ψ → ℤ_[p]}, (∀ u ∈ (U k).comap θ, ∀ y ∈ R.comap θ, η (u * y * u⁻¹) = η y) → ∀ y : Ψ, η ((y : Ψ ⧸ (U k).comap θ).out⁻¹ * r * (y : Ψ ⧸ (U k).comap θ).out) = η (y⁻¹ * r * y) := fun h y => by
    obtain ⟨u, w⟩ := QuotientGroup.mk_out_eq_mul ((U k).comap θ) y
    rw [w, ← h _ (inv_mem u.2) _ (inv_mul_mul_mem_of_normal nR mr y)]; exact congrArg _ (by group)
  have ad := (f.1 k).1
  let F : R.comap θ →* Multiplicative ℤ_[p] := .mk' (fun y => .ofAdd (∑ x : Ψ ⧸ (U k).comap θ, B k ((θ x.out)⁻¹ * θ y * (θ x.out)⁻¹⁻¹) * a x)) fun y z => by
    rw [← ofAdd_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => by rw [← add_mul, ← ad.2 _ (T.1.conj_mem _ y.2 _) _ (T.1.conj_mem _ z.2 _)]; simp [mul_assoc])
  let K := F.eqLocus (.mk' (fun y => .ofAdd (m y)) fun y z => congrArg Multiplicative.ofAdd (hm.2 _ (lR y.2) _ (lR z.2)))
  have hK : R.comap θ ≤ K.map (Subgroup.subtype _) := cl.ge.trans (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun y u => by
      obtain ⟨y, rfl⟩ := isConj_iff.1 (show IsConj r y from (Group.mem_conjugatesOfSet_iff.1 u).elim fun _ w => w.1 ▸ w.2)
      refine ⟨⟨_, nR.conj_mem _ mr y⟩, congrArg Multiplicative.ofAdd (.trans (Finset.sum_congr rfl fun x _ => congrArg (· * a x) ?_) ((ha (y⁻¹ : Ψ)).trans ((wd (u2_hi hm lR).2 _).trans (by rw [inv_inv])))), rfl⟩
      rw [← x.out_eq', ← QuotientGroup.mk_mul, wd (η := fun z => B k (θ z)) fun u v y w => by simp only [map_mul, map_inv, (f.1 k).2 _ v _ w], Quotient.out_eq']
      simp [mul_assoc])
    ((T.2.1.preimage c).isClosedMap_subtype_val _ (isClosed_eq (X := ℤ_[p]) (continuous_finsetSum _ fun x _ => (ad.1.comp_continuous (by fun_prop) fun y => T.1.conj_mem _ y.2 _).mul_const _) (hm.1.comp_continuous continuous_subtype_val fun y => lR y.2))))
  choose χ h1 h2 using fun x : Ψ ⧸ (U k).comap θ => fx k (θ x.out)⁻¹
  obtain ⟨w, hw⟩ : ∑ x, a x ∣ (p : ℤ_[p]) ^ (l r).valuation := dvd_trans (b := l r) ⟨∑ t : Ψ ⧸ (U k).comap θ, B k (θ (t.out⁻¹ * r * t.out)), by
    rw [← e r (lR mr), ← Finset.sum_congr rfl fun t _ => ha t, Finset.sum_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, mul_comm]; exact congrArg _ (Equiv.sum_comp (.mulRight x) fun t => B k (θ (t.out⁻¹ * r * t.out)))⟩
      (by conv_lhs => rw [PadicInt.unitCoeff_spec l0]
          simp)
  refine as_h2 Φ ((U k).comap θ) _ R _ (θ.comp (Subgroup.subtype _)) _ T.1 T.2.1 (t k).2.2.2 (c.comp continuous_subtype_val) (fun y => y.2) (fun y u => (on y (le u)).elim fun z v =>
    ⟨⟨z, (U k).inv_mem_iff.1 (((U k).mul_mem_cancel_left u).1 ((t k).2.2.2 v))⟩, v⟩) ((family_const_mul p R U T B f _).1 k) ⟨fun y => w * (m y - ∑ x, χ x (θ y) * a x), ⟨(((hm.1.comp_continuous continuous_subtype_val fun y => y.2).sub
      (continuous_finsetSum _ fun x _ => ((h1 x).1.comp_continuous (c.comp continuous_subtype_val) fun y => y.2).mul_const _)).const_mul w).continuousOn, fun y _ z _ => by
        simp only [Subgroup.coe_mul, map_mul, hm.2 _ y.2 _ z.2, fun x => (h1 x).2 _ y.2 _ z.2, add_mul, Finset.sum_add_distrib]; ring⟩, fun y u => ?_⟩
  obtain ⟨z, v, s⟩ := hK u
  simp only [hw, ← show z.1 = y.1 from s, ← show (∑ x : Ψ ⧸ (U k).comap θ, B k ((θ x.out)⁻¹ * θ z * (θ x.out)⁻¹⁻¹) * a x) = m z from v, fun x => h2 x _ z.2, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, MonoidHom.comp_apply, Subgroup.subtype_apply]
  ring
theorem fixedFamilyGivesSurface_holds : FixedFamilyGivesSurface := fun _ _ _ _ _ _ _ hP _ _ _ _ _ hF T _ => exists_surface_quotient_of_not_extends T hP hF
end ProPGrothendieck.SO.D
