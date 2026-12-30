import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.OrdersInSplitAlgebra
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
section

open scoped NumberField TensorProduct Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix Filter

set_option linter.unusedSectionVars false

namespace DefiniteUnitaryGroup

theorem exists_isReps {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (K : Subgroup H)
    (ho : IsOpen (K : Set H)) (hc : IsCompact (K : Set H)) (g : H) : ∃ J, IsReps K g J := by
  have := QuotientGroup.discreteTopology ho
  have hf : ((fun u : H => ((u * g : H) : H ⧸ K)) '' K).Finite :=
    (hc.image (QuotientGroup.continuous_mk.comp (continuous_mul_const g))).finite_of_discrete
  have ex : ∀ c : H ⧸ K, ∃ j : H, c ∈ (fun u : H => ((u * g : H) : H ⧸ K)) '' K →
      (j : H ⧸ K) = c ∧ ∃ u ∈ K, j = u * g := fun c => by
    by_cases h : c ∈ (fun u : H => ((u * g : H) : H ⧸ K)) '' K
    · obtain ⟨u, hu, e⟩ := h
      exact ⟨_, fun _ => ⟨e, u, hu, rfl⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose s hs using ex
  refine ⟨hf.toFinset.image s, fun j hj => ?_, fun u hu v hv => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨-, u, hu, e⟩ := hs c (hf.mem_toFinset.1 hc)
    exact ⟨u, hu, 1, one_mem _, by rw [e, mul_one]⟩
  · have e : ((u * g * v : H) : H ⧸ K) = (u * g : H) := QuotientGroup.mk_mul_of_mem _ hv
    refine ⟨s (u * g : H), ⟨Finset.mem_image_of_mem _ (hf.mem_toFinset.2 ⟨u, hu, rfl⟩), ?_⟩, ?_⟩
    · rw [← QuotientGroup.eq, e]; exact (hs _ ⟨u, hu, rfl⟩).1
    · rintro j ⟨hj, h⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hj
      rw [← QuotientGroup.eq, e, (hs c (hf.mem_toFinset.1 hc)).1] at h
      rw [h]

theorem IsReps.map {H H' : Type} [Group H] [Group H'] {K : Subgroup H} {g : H} {J : Finset H}
    (h : IsReps K g J) (f : H →* H') (hf : Function.Injective f) :
    IsReps (K.map f) (f g) (J.image f) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨j, hj', rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨u, hu, v, hv, rfl⟩ := h.1 j hj'
    exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, by simp⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨j, ⟨a, b⟩, c⟩ := h.2 u hu v hv
    refine ⟨f j, ⟨Finset.mem_image_of_mem _ a, _, b, by simp⟩, ?_⟩
    rintro _ ⟨hj, x, hx, e⟩
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hj
    rw [← map_inv, ← map_mul, ← map_mul, ← map_mul] at e
    rw [c j' ⟨hj', hf e ▸ hx⟩]

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) {w u : Pl E} {n : ℕ}

theorem norm_le_one_iff_valuation_le_one₂ (x : Ew E w) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := Valued.toNormedField.norm_le_one_iff

theorem tSplAt : TSplAt n E B := by
  intro C w
  have h : conjPlace E w = conjPlace E w := rfl
  have h' := cPl_cPl w
  let e : Ew E w ≃+* Ew E (conjPlace E w) := RingEquiv.ofRingHom (cw C h) (cw C h')
    (RingHom.ext (localConj_localConj₂ C h' h)) (RingHom.ext (localConj_localConj₂ C h h'))
  refine ⟨e, ⟨valuation_localConj C h, c_apply C h⟩, fun ψ => ⟨{
            toFun := fun x => ((ψ (localDagger C h' x)).map (cw C h))ᵀ
            invFun := fun M => localDagger C h (ψ.symm (M.map (cw C h'))ᵀ)
            left_inv := fun x => ?_
            right_inv := fun M => ?_
            map_mul' := fun x y => by rw [localDagger_mul, map_mul, Matrix.map_mul, transpose_mul]
            map_add' := fun x y => by ext; simp
            commutes' := fun a => ?_ }, fun x => ?_⟩⟩
  · have : (((ψ (localDagger C h' x)).map (cw C h))ᵀ.map (cw C h'))ᵀ = ψ (localDagger C h' x) := by
      ext; simp [localConj_localConj₂]
    simp only [this, ψ.symm_apply_apply, localDagger_localDagger]
  · ext; simp [localDagger_localDagger, localConj_localConj₂]
  · rw [Algebra.algebraMap_eq_smul_one, localDagger_smul, localDagger_one, map_smul, map_one,
      Algebra.algebraMap_eq_smul_one]
    ext i j
    simp only [transpose_apply, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul, eq_comm (a := j)]
    split_ifs <;> simp [localConj_localConj₂]
  · change ((ψ (localDagger C h' _)).map (cw C h))ᵀ = _
    rw [pr_dagger_eq_localDagger C h, localDagger_localDagger]; rfl

theorem tSpl : SplitPlaceProperties := fun _ _ _ _ _ _ _ _ _ _ _ => tSplAt

theorem coe_splitMatrixComponent (ψ : Spl B n w) (g : FiniteAdelicUnitaryGroup₄ B C) : (splitPlaceProjection C ψ g).val = ψ (pr B w g.1.1) := rfl

theorem injOn_splitMatrixComponent (hw : conjPlace E w ≠ w) (ψ : Spl B n w) : Set.InjOn (splitPlaceProjection C ψ) (LocalUnitarySubgroup₂ B C w) :=
  fun _ ha _ hb e => localUnitarySubgroup_ext C hw ha hb (ψ.injective (congrArg Units.val e))

theorem Gv_conjugate_place : LocalUnitarySubgroup₂ B C (conjPlace E w) = LocalUnitarySubgroup₂ B C w := by
  ext g; simp only [mem_localUnitarySubgroup_iff₂, cPl_cPl]; exact forall_congr' fun _ => forall_comm

variable {C} {S : Finset (Pl E)} (F : Frame n B C S)

theorem Frame.exists_j (hw : conjPlace E w ≠ w) (ψ : Spl B n w) (hψ : (F.O w : Set (LocalAlgebraAt B w)) = ordOf B ψ) :
    ∃ j : GL (Fin n) (Ew E w) →* FiniteAdelicUnitaryGroup₄ B C, j.range = LocalUnitarySubgroup₂ B C w ∧ (∀ x, splitPlaceProjection C ψ (j x) = x) ∧
      ∀ x, j x ∈ F.K ↔ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  obtain ⟨ι, -, h2, h3, h4⟩ := F.facts.iota w hw
  let φ := Units.mapEquiv ψ.symm.toRingEquiv.toMulEquiv
  have hO : ∀ x, ψ.symm x ∈ F.O w ↔ SymplecticTransfer.IsIntegralMatrix₃ w x := fun x => by
    rw [← SetLike.mem_coe, hψ]; simp [ordOf, SymplecticTransfer.IsIntegralMatrix₃]
  refine ⟨ι.comp φ.toMonoidHom, ?_, fun x => Units.ext ?_, fun x => ?_⟩
  · rw [MonoidHom.range_comp, (MonoidHom.range_eq_top (f := φ.toMonoidHom)).2 φ.surjective, ← h2, MonoidHom.range_eq_map]
  · change ψ (prG C w (ι (φ x))).val = _
    rw [h3]; exact ψ.apply_symm_apply _
  · rw [SymplecticTransfer.mem_integralGLSubgroup, ← hO, ← hO]; exact h4 (φ x)

theorem Frame.O_c (ψ : Spl B n w) (hψ : (F.O w : Set (LocalAlgebraAt B w)) = ordOf B ψ) {e} (he : IsInducedByConjugation E C w e)
    (ψ' : Spl B n (conjPlace E w)) (h : ∀ x, ψ' (pr B _ (dag B (adc C) x)) = ((ψ (pr B w x)).map e)ᵀ) :
    (F.O (conjPlace E w) : Set (LocalAlgebraAt B _)) = ordOf B ψ' := by
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, pr B _ (dag B (adc C) x) = y :=
    ⟨dag B (adc C) (singleAdelicAlgebra _ y), by rw [adjointInvolution_adjointInvolution, pr_singleAdelicAlgebra]⟩
  have : pr B _ (dag B (adc C) x) ∈ ordOf B ψ' ↔ pr B w x ∈ F.O w := by
    rw [← SetLike.mem_coe, hψ]
    simp only [ordOf, Set.mem_ofPred_eq, h, transpose_apply, map_apply, he.1]; exact forall_comm
  rw [this]
  refine ⟨fun h => ?_, F.stab w x⟩
  have := F.stab _ _ h
  rwa [adjointInvolution_adjointInvolution, cPl_cPl] at this

theorem Frame.hk (hD : Datum B n C S) : Nonempty (Hk F) := by
  choose j j1 j2 j3 using fun i : HeckeOperatorIndex₃ F => F.exists_j i.2.2.1 i.1.2.1 i.2.2.2.1
  have h0 : ∀ i : HeckeOperatorIndex₃ F, i.1.2.2 ≠ 0 := fun i e => by
    have := i.2.2.2.2; rw [e, map_zero] at this; exact WithZero.exp_ne_zero this.symm
  let d : ∀ i : HeckeOperatorIndex₃ F, GL (Fin n) (Ew E i.1.1) := fun i =>
    SymplecticTransfer.dg fun a => if a.val = 0 then Units.mk0 _ (h0 i) else 1
  have hd : ∀ i, IsFirstHeckeDiagonal i.1.2.2 (d i) := fun i => by
    simp only [IsFirstHeckeDiagonal, d, SymplecticTransfer.dg, apply_ite Units.val, Units.val_mk0, Units.val_one]
  choose J hJ using fun i : HeckeOperatorIndex₃ F => exists_isReps _ SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact (d i)
  have mem : ∀ i x, j i x ∈ LocalUnitarySubgroup₂ B C i.1.1 := fun i x => j1 i ▸ ⟨x, rfl⟩
  have KL : ∀ i : HeckeOperatorIndex₃ F, ∀ x ∈ LocalUnitarySubgroup₂ B C i.1.1, x ∈ F.K ↔ splitPlaceProjection C i.1.2.1 x ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin n) := by
    intro i x hx
    obtain ⟨x, rfl⟩ := (j1 i).ge hx
    rw [j2, j3]
  refine ⟨⟨fun i => j i (d i), fun i => (J i).image (j i), fun i => mem i _, fun i => j2 i _ ▸ hd i,
    fun i => ?_, fun i => ?_, fun i => injOn_splitMatrixComponent C i.2.2.1 _, KL, fun i => ?_⟩⟩
  · convert (hJ i).map (j i) (Function.LeftInverse.injective (j2 i))
    ext x
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := (j1 i).ge h.2
      exact ⟨x, (j3 i x).1 h.1, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨(j3 i x).2 hx, mem i x⟩
  · rw [Finset.image_image, show (splitPlaceProjection C i.1.2.1) ∘ j i = id from funext (j2 i), Finset.image_id, j2]
    exact hJ i
  · obtain ⟨e, he, h⟩ := tSplAt (n := n) (B := B) C i.1.1
    obtain ⟨ψ', hψ'⟩ := h i.1.2.1
    have hw : conjPlace E (conjPlace E i.1.1) ≠ conjPlace E i.1.1 := fun e => i.2.2.1 (cPl_inj e)
    let i' : HeckeOperatorIndex₃ F := ⟨⟨conjPlace E i.1.1, ψ', e i.1.2.2⟩,
      fun h => i.2.1 (cPl_cPl i.1.1 ▸ (hD.spl _ h).2), hw, F.O_c _ i.2.2.2.1 he ψ' hψ',
      (he.1 _).trans i.2.2.2.2⟩
    refine ⟨i', rfl, injOn_splitMatrixComponent C hw ψ' (mem i' _) (by rw [Gv_conjugate_place]; exact inv_mem (mem i _)) ?_⟩
    refine (j2 i' _).trans (Units.ext ((hd i').trans ?_))
    rw [coe_splitMatrixComponent, ← dagger_eq_inv_of_unitary, hψ', ← coe_splitMatrixComponent, j2, hd i, diagonal_map (map_zero _), diagonal_transpose]
    congr 1; ext a; split_ifs <;> simp [i']

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix Filter

set_option linter.unusedSectionVars false

namespace DefiniteUnitaryGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {w u : Pl E} {n : ℕ} {S : Finset (Pl E)}

theorem reducedNorm_pr_eq_apply (hN : ReducedNormProperties n E B) (x : Ad E ⊗[E] B) (w : Pl E) :
    reducedNorm₂ n (Ew E w) (pr B w x) = reducedNorm₂ n (Ad E) x w := hN.map _ _ (ev w) x

theorem reducedNorm_at_conjPlace (hN : ReducedNormProperties n E B) (g : FiniteAdelicUnitaryGroup₄ B C) {y : Ad E} (hy : y * C.c y = 1)
    (h : reducedNorm₂ n (Ad E) g.1.1 w = y w) : reducedNorm₂ n (Ad E) g.1.1 (conjPlace E w) = y (conjPlace E w) := by
  have h1 : C.c (reducedNorm₂ n (Ad E) g.1.1) * reducedNorm₂ n (Ad E) g.1.1 = 1 := by
    have := congrArg (reducedNorm₂ n (Ad E)) g.2
    rwa [hN.mul, hN.dag, hN.one] at this
  have h2 := congrArg (· (conjPlace E w)) h1
  have h3 := congrArg (· (conjPlace E w)) hy
  simp only [ad_mul] at h2 h3
  rw [c_loc C rfl h] at h2
  calc _ = (y (conjPlace E w) * C.c y (conjPlace E w)) * reducedNorm₂ n (Ad E) g.1.1 (conjPlace E w) := by
        rw [h3]; exact (one_mul _).symm
    _ = _ := by rw [mul_assoc, h2]; exact mul_one _

theorem y_ne {y : Ad E} (hy : y * C.c y = 1) (w) : y w ≠ 0 :=
  left_ne_zero_of_mul_eq_one (congrArg (· w) hy)

theorem exists_unitary_reducedNorm_apply_eq (F : Frame n B C S) (hn : 0 < n) (hD : Datum B n C S) (hN : ReducedNormProperties n E B)
    (hL : ∀ w ∈ S, Nonempty (LocDiv n B w)) (hH : ∀ w, conjPlace E w = w → HypFacts n B C w)
    {y : Ad E} (hy : y * C.c y = 1) (w : Pl E) : ∃ g : FiniteAdelicUnitaryGroup₄ B C, reducedNorm₂ n (Ad E) g.1.1 w = y w ∧
      (Valued.v (y w) = 1 → g ∈ F.K) := by
  simp only [← reducedNorm_pr_eq_apply hN]
  by_cases hw : conjPlace E w = w
  · have hS : w ∉ S := fun h => (hD.spl w h).1 hw
    obtain ⟨k, hk, e⟩ := (hH w hw).reducedNorm₂ (F.K ⊓ LocalUnitarySubgroup₂ B C w) ⟨F.ψ w hS, fun x hx => by
      rw [← F.O_spl] at hx ⊢
      have := F.stab w x hx
      rwa [hw] at this, fun g => by
      rw [← F.O_spl, Subgroup.mem_inf, and_comm, F.mem_K]
      refine and_congr_right fun hg => ⟨fun h => h w, fun h u => ?_⟩
      by_cases e : u = w
      · exact e ▸ h
      · rw [coe_unitaryComponent, (mem_localUnitarySubgroup_iff₂ C).1 hg u e (by rwa [hw])]; exact one_mem _⟩ y hy
    exact ⟨k, e, fun _ => hk.1⟩
  by_cases hS : w ∈ S
  · obtain ⟨ι, -, -, h3, h4⟩ := F.facts.iota w hw
    obtain ⟨L⟩ := hL w hS
    let N : (LocalAlgebraAt B w)ˣ →* Ew E w :=
      { toFun := fun x => reducedNorm₂ n (Ew E w) x.val, map_one' := hN.one _, map_mul' := fun _ _ => hN.mul _ _ _ }
    have hv := WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 (y_ne hy w))
    set m := WithZero.log (Valued.v (y w))
    have hP : Valued.v (N (L.P ^ m)) = WithZero.exp (-m) := by
      rw [map_zpow, map_zpow₀, show Valued.v (N L.P) = _ from L.unif, ← WithZero.exp_zsmul]; simp
    obtain ⟨x, hx⟩ := L.nsurj (y w * N (L.P ^ m)) (by rw [map_mul, hP, ← hv, ← WithZero.exp_add]; simp)
    have h1 : N (L.P ^ m) * N (L.P ^ m)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    obtain ⟨x, rfl⟩ := hD.div w hS x fun e => by
      have := hN.scal (Ew E w) 0
      rw [map_zero, zero_pow hn.ne', ← e, hx] at this
      exact mul_ne_zero (y_ne hy w) (left_ne_zero_of_mul_eq_one h1) this
    have h2 : N (x * (L.P ^ m)⁻¹) = y w := by
      rw [map_mul, show N x = _ from hx, mul_assoc, h1, mul_one]
    refine ⟨ι (x * (L.P ^ m)⁻¹), by rw [← coe_unitaryComponent, h3]; exact h2, fun h => (h4 _).2 ?_⟩
    rw [F.O_div w hS, F.O_div w hS]
    change Valued.v (N _) ≤ 1 ∧ Valued.v (N _) ≤ 1
    rw [map_inv, map_inv₀, h2, h]; simp
  · obtain ⟨j, -, j2, j3⟩ := F.exists_j hw (F.ψ w hS) (F.O_spl w hS)
    let i : Fin n := ⟨0, hn⟩
    refine ⟨j (SymplecticTransfer.dg (Pi.mulSingle i (Units.mk0 _ (y_ne hy w)))), ?_, fun h => (j3 _).2
      (SymplecticTransfer.diagonal_mem_integralGL_iff.2 fun a => ?_)⟩
    · rw [(hN.cp _ (F.ψ w hS) _).2, ← coe_splitMatrixComponent, j2, SymplecticTransfer.diagonalGL_val, det_diagonal, ← Units.coe_prod,
        Finset.prod_pi_mulSingle']
      simp
    · by_cases e : a = i
      · subst e; simpa using SymplecticTransfer.norm_of_val w (k := 0) h
      · simp [e]

theorem exists_unitary_reducedNorm_eq (F : Frame n B C S) (hn : 0 < n) (hD : Datum B n C S) (hN : ReducedNormProperties n E B)
    (hL : ∀ w ∈ S, Nonempty (LocDiv n B w)) (hH : ∀ w, conjPlace E w = w → HypFacts n B C w)
    {y : Ad E} (hy : y * C.c y = 1) : ∃ g : FiniteAdelicUnitaryGroup₄ B C, reducedNorm₂ n (Ad E) g.1.1 = y ∧
      ((∀ w, Valued.v (y w) = 1) → g ∈ F.K) := by
  choose g g1 g2 using exists_unitary_reducedNorm_apply_eq F hn hD hN hL hH hy
  let r : Pl E → Pl E → Prop := WellOrderingRel
  let s : Pl E → Pl E := fun w => if r (conjPlace E w) w then conjPlace E w else w
  have s1 : ∀ w, s (conjPlace E w) = s w := fun w => by
    simp only [s, cPl_cPl]
    rcases trichotomous_of r (conjPlace E w) w with h | h | h
    · rw [if_pos h, if_neg (asymm_of r h)]
    · simp [h]
    · rw [if_pos h, if_neg (asymm_of r h)]
  have s2 : ∀ w, s w = w ∨ s w = conjPlace E w := fun w => by simp only [s]; split_ifs <;> simp
  have fin : {w | Valued.v (y w) ≠ 1}.Finite := ((ad_ae y).union (ad_ae (C.c y))).subset fun w hw => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    have := congrArg (fun x : Ad E => Valued.v (x w)) hy
    simp only [ad_mul, map_mul] at this
    exact hw (eq_one_of_one_le_mul_left h.1 h.2 (this.trans (map_one _)).ge)
  obtain ⟨x, hx⟩ := F.glue (fun w => pr B w (g (s w)).1.1)
    ((fin.union (fin.preimage cPl_inj.injOn)).subset fun w hw => by
      by_contra h
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hw ((F.mem_K _).1 (g2 _ (by rcases s2 w with e | e <;> rw [e]; exacts [h.1, h.2])) w))
  obtain ⟨a, rfl⟩ := exists_G C x fun u => by rw [hx, hx, s1]; exact G_loc C _ _
  refine ⟨a, FiniteAdeleRing.ext _ fun w => ?_, fun h => (F.mem_K _).2 fun w => ?_⟩
  · rw [← reducedNorm_pr_eq_apply hN, hx, reducedNorm_pr_eq_apply hN]
    rcases s2 w with e | e <;> rw [e]
    · exact g1 w
    · have := reducedNorm_at_conjPlace hN _ hy (g1 (conjPlace E w))
      rwa [cPl_cPl] at this
  · rw [coe_unitaryComponent, hx]; exact (F.mem_K _).1 (g2 _ (h _)) w

theorem not_cpt (F : Frame n B C S) (hn : 2 ≤ n) (hN : ReducedNormProperties n E B) (hS : w ∉ S) (hw : conjPlace E w ≠ w) :
    ¬ IsCompact {s : FiniteAdelicUnitaryGroup₄ B C | s ∈ LocalUnitarySubgroup₂ B C w ∧ reducedNorm₂ n (Ad E) (s.1 : Ad E ⊗[E] B) = 1} := by
  intro h
  obtain ⟨j, j1, j2, -⟩ := F.exists_j hw (F.ψ w hS) (F.O_spl w hS)
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, hn⟩
  have hab : a ≠ b := by simp [a, b]
  have hc : Continuous fun x : LocalAlgebraAt B w => F.ψ w hS x a b := IsModuleTopology.continuous_of_linearMap
    ((Matrix.entryLinearMap (Ew E w) (Ew E w) a b).comp (F.ψ w hS).toLinearMap)
  refine noncompact_univ (Ew E w) ?_
  convert h.image (hc.comp ((continuous_auxiliary w).comp (emb_G C).continuous))
  refine (Set.eq_univ_of_forall fun t => ?_).symm
  let g : GL (Fin n) (Ew E w) := GeneralLinearGroup.mkOfDetNeZero (transvection a b t)
    (by rw [det_transvection_of_ne _ _ hab]; exact one_ne_zero)
  have hg : j g ∈ LocalUnitarySubgroup₂ B C w := j1 ▸ ⟨g, rfl⟩
  have h1 : reducedNorm₂ n (Ad E) (j g).1.1 w = (1 : Ad E) w := by
    rw [← reducedNorm_pr_eq_apply hN, (hN.cp _ (F.ψ w hS) _).2, ← coe_splitMatrixComponent, j2]
    exact det_transvection_of_ne _ _ hab _
  refine ⟨j g, ⟨hg, FiniteAdeleRing.ext _ fun u => ?_⟩, ?_⟩
  · by_cases e : u = w
    · exact e ▸ h1
    by_cases e' : u = conjPlace E w
    · exact e' ▸ reducedNorm_at_conjPlace hN _ (by simp) h1
    · rw [← reducedNorm_pr_eq_apply hN, (mem_localUnitarySubgroup_iff₂ C).1 hg u e e', hN.one]; rfl
  · change (splitPlaceProjection C (F.ψ w hS) (j g)).val a b = t
    rw [j2]; simp [g, transvection, hab]

theorem tHk : THk := fun _ _ _ _ _ _ _ _ _ _ _ _ _ F hn hD hN _ _ hL hH =>
  ⟨F.hk hD, fun _ hy => let ⟨g, a, b⟩ := exists_unitary_reducedNorm_eq F (by omega) hD hN hL hH hy
    ⟨⟨g, a⟩, fun h => ⟨g, b h, a⟩⟩, fun _ => not_cpt F hn hN⟩

end DefiniteUnitaryGroup
end
