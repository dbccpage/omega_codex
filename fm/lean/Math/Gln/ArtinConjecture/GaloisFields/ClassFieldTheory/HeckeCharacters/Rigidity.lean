import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.WeakApproximation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_markers
open ArtinGaloisProofs.HeckeCharacterOfForm
variable {F : Type} [Field F] [NumberField F]

theorem finiteLocalIdele_components (v : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) :
    ((uF v x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).1 = 1 ∧ ((uF v x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).2 v = x ∧
      ∀ u, u ≠ v → ((uF v x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).2 u = 1 := by
  refine ⟨?_, ?_, fun u h => ?_⟩
  · rw [uF, RamanujanSelberg.finitePlaceEmbedding, ← uu, nonUnitalUnitsMap_val]
    exact add_zero _
  · rw [uF, RamanujanSelberg.finitePlaceEmbedding, ← uu, nonUnitalUnitsMap_val]
    show 1 + RestrictedProduct.single (fun u : RamanujanSelberg.Pl F => u.adicCompletionIntegers F) v _ v = _
    rw [RestrictedProduct.single_eq_same]; simp
  · rw [uF, RamanujanSelberg.finitePlaceEmbedding, ← uu, nonUnitalUnitsMap_val]
    show 1 + RestrictedProduct.single (fun u : RamanujanSelberg.Pl F => u.adicCompletionIntegers F) v _ u = _
    rw [RestrictedProduct.single_eq_of_ne' _ _ (Ne.symm h), add_zero]

def uH (v : RamanujanSelberg.Pl F) : (v.adicCompletion F)ˣ →* (RamanujanSelberg.Ad F)ˣ where
  toFun := uF v
  map_one' := by simp [uF, diagonalUnit_one₃]
  map_mul' a b := by simp [uF, diagonalUnit_mul₄]

theorem of_unif (χ : (RamanujanSelberg.Ad F)ˣ →* Circle) (v : RamanujanSelberg.Pl F) (h : ∀ ϖ, RamanujanSelberg.Unif v ϖ → χ (uF v ϖ) = 1)
    (x : (v.adicCompletion F)ˣ) : χ (uF v x) = 1 := by
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.e_tw.exists_unif v
  have hx : Valued.v (x : v.adicCompletion F) ≠ 0 := by simp
  set m := WithZero.log (Valued.v (x : v.adicCompletion F)) with hm
  have hu : RamanujanSelberg.Unif v (x * π ^ (m + 1)) := by
    unfold RamanujanSelberg.Unif at *
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hπ, ← WithZero.exp_zsmul,
      ← WithZero.exp_log hx, ← hm, ← WithZero.exp_add, WithZero.exp_inj, smul_eq_mul]
    ring
  have h1 : (χ.comp (uH v)) (x * π ^ (m + 1)) = 1 := h _ hu
  have h2 : (χ.comp (uH v)) π = 1 := h _ hπ
  rw [map_mul, map_zpow, h2, _root_.one_zpow, mul_one] at h1
  exact h1

theorem int_kill {χ : (RamanujanSelberg.Ad F)ˣ →* Circle} (hχ : Continuous χ) : ∃ I : Finset (RamanujanSelberg.Pl F),
    ∀ r : (R F)ˣ, (∀ i ∈ I, (r : R F) i = 1) → χ (Units.map inR r) = 1 := by
  have hc : Continuous fun x : (R F)ˣ => (χ (Units.map inR x) : ℂ) :=
    continuous_subtype_val.comp (hχ.comp (Continuous.units_map _ inR_cont))
  have hN : (fun x : (R F)ˣ => (χ (Units.map inR x) : ℂ)) ⁻¹' Metric.ball 1 (1 / 2) ∈ 𝓝 1 :=
    hc.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (1 : ℂ) (by norm_num))
  rw [Units.isInducing_embedProduct.nhds_eq_comap, mem_comap] at hN
  obtain ⟨t, ht, hs⟩ := hN
  rw [map_one, Prod.one_eq_mk, nhds_prod_eq, mem_prod_iff] at ht
  obtain ⟨A, hA, B, hB, hAB⟩ := ht
  have hB' : MulOpposite.op ⁻¹' B ∈ 𝓝 (1 : R F) := MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hB
  rw [nhds_pi, Filter.mem_pi] at hA hB'
  obtain ⟨I, hI, a, ha, hsa⟩ := hA
  obtain ⟨J, hJ, b, hb, hsb⟩ := hB'
  refine ⟨hI.toFinset ∪ hJ.toFinset, fun r hr => Circle.ext (ArtinGaloisProofs.HeckeCharacterOfForm.nss fun j => ?_)⟩
  have hmem : r ^ j ∈ (fun x : (R F)ˣ => (χ (Units.map inR x) : ℂ)) ⁻¹' Metric.ball 1 (1 / 2) := by
    refine hs (hAB ⟨hsa fun i hi => ?_, hsb fun i hi => ?_⟩)
    · have : ((r ^ j : (R F)ˣ) : R F) i = 1 := by
        rw [Units.val_pow_eq_pow_val, Pi.pow_apply, hr i (by simp [hi]), one_pow]
      show ((r ^ j : (R F)ˣ) : R F) i ∈ a i
      rw [this]; exact mem_of_mem_nhds (ha i)
    · have e : ((r⁻¹ : (R F)ˣ) : R F) i = 1 := by
        have := congrFun r.inv_mul i
        rwa [Pi.mul_apply, hr i (by simp [hi]), mul_one] at this
      have : (((r ^ j)⁻¹ : (R F)ˣ) : R F) i = 1 := by
        rw [← inv_pow, Units.val_pow_eq_pow_val, Pi.pow_apply, e, one_pow]
      show (((r ^ j)⁻¹ : (R F)ˣ) : R F) i ∈ b i
      rw [this]; exact mem_of_mem_nhds (hb i)
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, map_pow, map_pow] at hmem
  simpa using hmem

def evU (v : RamanujanSelberg.Pl F) : (RamanujanSelberg.Ad F)ˣ →* (v.adicCompletion F)ˣ :=
  Units.map { toFun := fun y => y.2 v, map_one' := rfl, map_mul' := fun _ _ => rfl }

theorem continuous_ideleEvalUnits (v : RamanujanSelberg.Pl F) : Continuous (evU (F := F) v) :=
  Continuous.units_map _ ((RestrictedProduct.continuous_eval v).comp continuous_snd)

theorem ideleEvalUnits_finiteLocalIdele_self (v : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) : evU v (uF v x) = x := Units.ext (finiteLocalIdele_components v x).2.1
theorem ideleEvalUnits_finiteLocalIdele_of_ne {u v : RamanujanSelberg.Pl F} (h : u ≠ v) (x : (v.adicCompletion F)ˣ) : evU u (uF v x) = 1 :=
  Units.ext ((finiteLocalIdele_components v x).2.2 u h)

theorem kill_off {χ : (RamanujanSelberg.Ad F)ˣ →* Circle} (hχ : Continuous χ) (T : Finset (RamanujanSelberg.Pl F))
    (hT : ∀ u ∉ T, ∀ x, χ (uF u x) = 1) (y : (RamanujanSelberg.Ad F)ˣ) (h1 : (y : RamanujanSelberg.Ad F).1 = 1)
    (h2 : ∀ u ∈ T, evU u y = 1) : χ y = 1 := by
  obtain ⟨I, hI⟩ := int_kill hχ
  let good : (RamanujanSelberg.Ad F)ˣ → RamanujanSelberg.Pl F → Prop := fun y u =>
    (evU u y : u.adicCompletion F) ∈ u.adicCompletionIntegers F ∧
      (((evU u y)⁻¹ : (u.adicCompletion F)ˣ) : u.adicCompletion F) ∈ u.adicCompletionIntegers F ∧ (u ∈ I → evU u y = 1)
  have key : ∀ (s : Finset (RamanujanSelberg.Pl F)) (y : (RamanujanSelberg.Ad F)ˣ), (y : RamanujanSelberg.Ad F).1 = 1 → (∀ u ∈ T, evU u y = 1) →
      (∀ u ∉ s, good y u) → χ y = 1 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro y h1 _ hg
      have hr : ∀ u, ∃ e : (u.adicCompletionIntegers F)ˣ,
          Units.map ((u.adicCompletionIntegers F).toSubring.subtype : _ →* _) e = evU u y :=
        fun u => sub_unit _ _ (hg u (by simp)).1 (hg u (by simp)).2.1
      choose e he using hr
      have heq : Units.map inR (MulEquiv.piUnits.symm e : (R F)ˣ) = y := by
        refine Units.ext (Prod.ext h1.symm (RestrictedProduct.ext _ _ fun u => ?_))
        exact congrArg Units.val (he u)
      rw [← heq]
      refine hI _ fun i hi => ?_
      refine Subtype.ext ?_
      exact (congrArg Units.val (he i)).trans (congrArg Units.val ((hg i (by simp)).2.2 hi))
    | @insert a s ha ih =>
      intro y h1 h2 hg
      have hx : χ (uF a (evU a y)) = 1 := by
        by_cases haT : a ∈ T
        · rw [h2 a haT, show uF a 1 = (1 : (RamanujanSelberg.Ad F)ˣ) from map_one (uH a), map_one]
        · exact hT a haT _
      let y' : (RamanujanSelberg.Ad F)ˣ := y * uF a (evU a y)⁻¹
      have e1 : ∀ u, evU u y' = if u = a then 1 else evU u y := by
        intro u
        split_ifs with h
        · subst h; rw [map_mul, ideleEvalUnits_finiteLocalIdele_self, mul_inv_cancel]
        · rw [map_mul, ideleEvalUnits_finiteLocalIdele_of_ne h, mul_one]
      have hy' : χ y' = 1 := by
        refine ih y' ?_ (fun u hu => ?_) fun u hu => ?_
        · show (y : RamanujanSelberg.Ad F).1 * ((uF a (evU a y)⁻¹ : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).1 = 1
          rw [h1, (finiteLocalIdele_components a _).1, one_mul]
        · rw [e1]; split_ifs
          · rfl
          · exact h2 u hu
        · by_cases hua : u = a
          · simp only [good, e1, if_pos hua, inv_one, Units.val_one]
            exact ⟨one_mem _, one_mem _, fun _ => trivial⟩
          · simp only [good, e1, if_neg hua]
            exact hg u (by simp [hua, hu])
      have e2 : χ (uF a (evU a y)⁻¹) = 1 := by
        rw [show uF a (evU a y)⁻¹ = (uF a (evU a y))⁻¹ from map_inv (uH a) _, map_inv, hx, inv_one]
      rw [map_mul, e2, mul_one] at hy'
      exact hy'
  have f1 : ∀ᶠ u : RamanujanSelberg.Pl F in cofinite, (y : RamanujanSelberg.Ad F).2 u ∈ u.adicCompletionIntegers F := (y : RamanujanSelberg.Ad F).2.2
  have f2 : ∀ᶠ u : RamanujanSelberg.Pl F in cofinite, ((y⁻¹ : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).2 u ∈ u.adicCompletionIntegers F :=
    ((y⁻¹ : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).2.2
  refine key (I ∪ (eventually_cofinite.1 (f1.and f2)).toFinset) y h1 h2 fun u hu => ?_
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, not_or] at hu
  have := Classical.not_not.1 hu.2
  refine ⟨this.1, ?_, fun h => absurd h hu.1⟩
  rw [← map_inv]; exact this.2

def mk (T : Finset (RamanujanSelberg.Pl F)) (x : F) : RamanujanSelberg.Ad F :=
  (algebraMap F (InfiniteAdeleRing F) x, RestrictedProduct.structureMap (fun v : RamanujanSelberg.Pl F => v.adicCompletion F)
    (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) cofinite
    fun v => if h : v ∈ T ∧ algebraMap F (v.adicCompletion F) x ∈ v.adicCompletionIntegers F then ⟨_, h.2⟩ else 1)

theorem mk_fst (T : Finset (RamanujanSelberg.Pl F)) (x : F) : (mk T x).1 = algebraMap F (InfiniteAdeleRing F) x := rfl

theorem mk_snd (T : Finset (RamanujanSelberg.Pl F)) (x : F) (u : RamanujanSelberg.Pl F) :
    (mk T x).2 u = if u ∈ T ∧ algebraMap F (u.adicCompletion F) x ∈ u.adicCompletionIntegers F
      then algebraMap F (u.adicCompletion F) x else 1 := by
  show ((dite _ _ _ : u.adicCompletionIntegers F) : u.adicCompletion F) = _
  split_ifs <;> rfl

theorem mk_tendsto (T : Finset (RamanujanSelberg.Pl F)) (x : ℕ → F) (r : R F) (hr : ∀ u ∉ T, r u = 1)
    (ht : ∀ u ∈ T, Tendsto (fun i => algebraMap F (u.adicCompletion F) (x i)) atTop (𝓝 (r u : u.adicCompletion F)))
    (hi : ∀ w : InfinitePlace F, Tendsto (fun i => algebraMap F w.Completion (x i)) atTop (𝓝 1))
    (hx : ∀ i, ∀ u ∈ T, algebraMap F (u.adicCompletion F) (x i) ∈ u.adicCompletionIntegers F) :
    Tendsto (fun i => mk T (x i)) atTop (𝓝 (inR r)) := by
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun w => hi w)
    ((RestrictedProduct.isEmbedding_structureMap.continuous.tendsto r).comp (tendsto_pi_nhds.2 fun u => ?_))
  rw [tendsto_subtype_rng]
  by_cases hu : u ∈ T
  · refine (ht u hu).congr fun i => ?_
    rw [dif_pos ⟨hu, hx i u hu⟩]
  · simp only [hu, false_and, dite_false, hr u hu]
    exact tendsto_const_nhds

theorem rigid {ω : (RamanujanSelberg.Ad F)ˣ →* Circle} (hω : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ ω)
    (hae : ∀ᶠ u : RamanujanSelberg.Pl F in cofinite, ∀ x, ω (uF u x) = 1) (w : RamanujanSelberg.Pl F) (k : (v : RamanujanSelberg.Pl F) → (v.adicCompletionIntegers F)ˣ)
    (hk : ∀ u, u ≠ w → k u = 1) : ω (uF w (Units.map ((w.adicCompletionIntegers F).subtype : _ →* _) (k w))) = 1 := by
  set T : Finset (RamanujanSelberg.Pl F) := insert w (eventually_cofinite.1 hae).toFinset with hTd
  have hT : ∀ u ∉ T, ∀ x, ω (uF u x) = 1 := fun u hu => by
    simp only [hTd, Finset.mem_insert, Set.Finite.mem_toFinset, not_or] at hu
    exact Classical.not_not.1 hu.2
  obtain ⟨x₀, hx₀, hi₀⟩ := approx T fun v => ((k v.1 : v.1.adicCompletionIntegers F) : v.1.adicCompletion F)
  have kv : ∀ u : RamanujanSelberg.Pl F, Valued.v ((k u : u.adicCompletionIntegers F) : u.adicCompletion F) = 1 := by
    intro u
    have a := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (k u : u.adicCompletionIntegers F).2
    have b := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (((k u)⁻¹ : (u.adicCompletionIntegers F)ˣ) : u.adicCompletionIntegers F).2
    have c := congrArg (fun z : u.adicCompletionIntegers F => Valued.v (z : u.adicCompletion F)) (k u).mul_inv
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at c
    refine le_antisymm a ?_
    rw [← c]
    exact (mul_le_mul' le_rfl b).trans (mul_one _).le
  have ev : ∀ᶠ i in atTop, ∀ v : T, Valued.v (algebraMap F (v.1.adicCompletion F) (x₀ i)) = 1 := by
    refine eventually_all.2 fun v => ?_
    have ho : {y : v.1.adicCompletion F | Valued.v (y - ((k v.1 : v.1.adicCompletionIntegers F) : v.1.adicCompletion F)) < 1} ∈
        𝓝 ((k v.1 : v.1.adicCompletionIntegers F) : v.1.adicCompletion F) :=
      ((isOpen_lt v.1 1).preimage (continuous_id.sub continuous_const)).mem_nhds (by simp)
    filter_upwards [(hx₀ v).eventually_mem ho] with i hi
    have := Valuation.map_add_eq_of_lt_left Valued.v (lt_of_lt_of_eq hi (kv v.1).symm)
    rwa [add_sub_cancel, kv] at this
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  let x : ℕ → F := fun i => x₀ (i + N)
  have hv1 : ∀ i, ∀ u ∈ T, Valued.v (algebraMap F (u.adicCompletion F) (x i)) = 1 := fun i u hu =>
    hN (i + N) (by omega) ⟨u, hu⟩
  have hxw : ∀ i, x i ≠ 0 := fun i e => by
    have := hv1 i w (Finset.mem_insert_self _ _)
    simp [e] at this
  have hx : ∀ i, ∀ u ∈ T, algebraMap F (u.adicCompletion F) (x i) ∈ u.adicCompletionIntegers F := fun i u hu =>
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (hv1 i u hu).le
  have hx' : ∀ i, ∀ u ∈ T, algebraMap F (u.adicCompletion F) (x i)⁻¹ ∈ u.adicCompletionIntegers F := fun i u hu =>
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (by rw [map_inv₀, map_inv₀, hv1 i u hu, inv_one])
  have hm : ∀ i, mk T (x i) * mk T (x i)⁻¹ = 1 := fun i => by
    refine Prod.ext ?_ (RestrictedProduct.ext _ _ fun u => ?_)
    · show (mk T (x i)).1 * (mk T (x i)⁻¹).1 = 1
      rw [mk_fst, mk_fst, ← map_mul, mul_inv_cancel₀ (hxw i), map_one]
    · show (mk T (x i)).2 u * (mk T (x i)⁻¹).2 u = 1
      rw [mk_snd, mk_snd]
      by_cases hu : u ∈ T
      · rw [if_pos ⟨hu, hx i u hu⟩, if_pos ⟨hu, hx' i u hu⟩, ← map_mul, mul_inv_cancel₀ (hxw i), map_one]
      · simp [hu]
  let m : ℕ → (RamanujanSelberg.Ad F)ˣ := fun i => ⟨mk T (x i), mk T (x i)⁻¹, hm i, by rw [mul_comm]; exact hm i⟩
  have hω1 : ∀ i, ω (m i) = 1 := fun i => by
    let P : (RamanujanSelberg.Ad F)ˣ := Units.map (algebraMap F (RamanujanSelberg.Ad F)).toMonoidHom (Units.mk0 (x i) (hxw i))
    have hP : ω P = 1 := hω.2 _
    have h : ω (P * (m i)⁻¹) = 1 := by
      refine kill_off hω.1 T hT _ ?_ fun u hu => Units.ext ?_
      · show algebraMap F (InfiniteAdeleRing F) (x i) * (mk T (x i)⁻¹).1 = 1
        rw [mk_fst, ← map_mul, mul_inv_cancel₀ (hxw i), map_one]
      · show algebraMap F (u.adicCompletion F) (x i) * (mk T (x i)⁻¹).2 u = 1
        rw [mk_snd, if_pos ⟨hu, hx' i u hu⟩, ← map_mul, mul_inv_cancel₀ (hxw i), map_one]
    rw [map_mul, hP, one_mul, map_inv, inv_eq_one] at h
    exact h
  have hone : (MulEquiv.piUnits.symm k : (R F)ˣ) = one_at w (k w) := by
    refine Units.ext (funext fun u => ?_)
    show ((k u : (u.adicCompletionIntegers F)ˣ) : u.adicCompletionIntegers F) = (Pi.mulSingle w ((k w : (w.adicCompletionIntegers F)ˣ) : w.adicCompletionIntegers F) : R F) u
    by_cases h : u = w
    · subst h; rw [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne h, hk u h, Units.val_one]
  rw [← one_at_eq, ← hone]
  have hout : ∀ u ∉ T, k u = 1 := fun u hu => hk u fun e => hu (e ▸ Finset.mem_insert_self _ _)
  have hs := fun u (hu : u ∈ T) => (hx₀ ⟨u, hu⟩).comp (tendsto_add_atTop_nat N)
  have hsi := fun w' => (hi₀ w').comp (tendsto_add_atTop_nat N)
  have lim : Tendsto m atTop (𝓝 (Units.map inR (MulEquiv.piUnits.symm k : (R F)ˣ))) := by
    rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
    refine Tendsto.prodMk_nhds ?_ ((MulOpposite.continuous_op.tendsto _).comp ?_)
    · exact mk_tendsto T x (fun u => (k u : u.adicCompletionIntegers F))
        (fun u hu => by rw [hout u hu]; rfl) hs hsi hx
    · refine mk_tendsto T (fun i => (x i)⁻¹) (fun u => (((k u)⁻¹ : (u.adicCompletionIntegers F)ˣ) : u.adicCompletionIntegers F))
        (fun u hu => by rw [hout u hu, inv_one]; rfl) (fun u hu => ?_) (fun w' => ?_) hx'
      · have hne : ((k u : u.adicCompletionIntegers F) : u.adicCompletion F) ≠ 0 := fun e => by
          have := kv u
          simp [e] at this
        have := (hs u hu).inv₀ hne
        simp only [Function.comp_def, ← map_inv₀] at this
        convert this using 2
        exact eq_inv_of_mul_eq_one_left (congrArg Subtype.val (k u).inv_mul)
      · simpa [Function.comp_def, map_inv₀, x] using (hsi w').inv₀ one_ne_zero
  exact tendsto_nhds_unique ((hω.1.tendsto _).comp lim) (tendsto_const_nhds.congr fun i => (hω1 i).symm)

end ArtinGaloisProofs.e_markers
