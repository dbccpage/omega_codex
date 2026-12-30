import Gln.ArtinConjecture.GaloisFields.Statements.CocycleOperator.Eigenvalue
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
open scoped Classical
namespace ArtinGaloisProofs.StandardLevelReduction
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open ArtinSoluble.L.Op

section grp
variable {G : Type} [Group G] (a : G) (U : Subgroup G)

def cj : Subgroup G := U.comap (MulAut.conj a).toMonoidHom

theorem mem_conjLevel_iff {v : G} : v ∈ cj a U ↔ a * v * a⁻¹ ∈ U := Iff.rfl

theorem mem_cj' {u : G} : a⁻¹ * u * a ∈ cj a U ↔ u ∈ U := by
  rw [mem_conjLevel_iff]; simp [mul_assoc]

theorem quot_iff (x y : G) :
    QuotientGroup.leftRel U x y ↔ QuotientGroup.leftRel (cj a U) (a⁻¹ * x * a) (a⁻¹ * y * a) := by
  rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply,
    show (a⁻¹ * x * a)⁻¹ * (a⁻¹ * y * a) = a⁻¹ * (x⁻¹ * y) * a by group, mem_cj']

def qEquiv : G ⧸ U ≃ G ⧸ cj a U :=
  Quotient.congr (MulAut.conj a⁻¹).toEquiv fun x y => by
    show QuotientGroup.leftRel U x y ↔ QuotientGroup.leftRel (cj a U) (a⁻¹ * x * a⁻¹⁻¹) (a⁻¹ * y * a⁻¹⁻¹)
    rw [inv_inv]; exact quot_iff a U x y

theorem qEquiv_mk (x : G) : qEquiv a U (QuotientGroup.mk x) = QuotientGroup.mk (a⁻¹ * x * a) := by
  show QuotientGroup.mk (a⁻¹ * x * a⁻¹⁻¹) = _
  rw [inv_inv]

theorem dbl_iff (x y : G) :
    DoubleCoset.setoid (U : Set G) U x y ↔
      DoubleCoset.setoid (cj a U : Set G) (cj a U) (a⁻¹ * x * a) (a⁻¹ * y * a) := by
  rw [DoubleCoset.rel_iff, DoubleCoset.rel_iff]
  constructor
  · rintro ⟨u, hu, u', hu', rfl⟩
    exact ⟨_, (mem_cj' a U).2 hu, _, (mem_cj' a U).2 hu', by group⟩
  · rintro ⟨v, hv, v', hv', e⟩
    refine ⟨_, (mem_conjLevel_iff a U).1 hv, _, (mem_conjLevel_iff a U).1 hv', ?_⟩
    calc y = a * (a⁻¹ * y * a) * a⁻¹ := by group
      _ = _ := by rw [e]; group

def dEquiv : DoubleCoset.Quotient (U : Set G) U ≃ DoubleCoset.Quotient (cj a U : Set G) (cj a U) :=
  Quotient.congr (MulAut.conj a⁻¹).toEquiv fun x y => by
    show DoubleCoset.setoid (U : Set G) U x y ↔
      DoubleCoset.setoid (cj a U : Set G) (cj a U) (a⁻¹ * x * a⁻¹⁻¹) (a⁻¹ * y * a⁻¹⁻¹)
    rw [inv_inv]; exact dbl_iff a U x y

theorem dEquiv_mk (x : G) :
    dEquiv a U (DoubleCoset.mk U U x) = DoubleCoset.mk (cj a U) (cj a U) (a⁻¹ * x * a) := by
  show DoubleCoset.mk (cj a U) (cj a U) (a⁻¹ * x * a⁻¹⁻¹) = _
  rw [inv_inv]

theorem qEquiv_out (x : G ⧸ U) : ∃ v ∈ cj a U, (qEquiv a U x).out = a⁻¹ * x.out * a * v := by
  have e : qEquiv a U x = QuotientGroup.mk (a⁻¹ * x.out * a) := by
    rw [← qEquiv_mk]; exact congrArg _ (QuotientGroup.out_eq' x).symm
  rw [e]
  obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (cj a U) (a⁻¹ * x.out * a)
  exact ⟨v, v.2, hv⟩

theorem dEquiv_out (d : DoubleCoset.Quotient (U : Set G) U) :
    ∃ v ∈ cj a U, ∃ v' ∈ cj a U, (dEquiv a U d).out = v * (a⁻¹ * d.out * a) * v' := by
  have e : dEquiv a U d = DoubleCoset.mk (cj a U) (cj a U) (a⁻¹ * d.out * a) := by
    rw [← dEquiv_mk]; exact congrArg _ (Quotient.out_eq' d).symm
  rw [e]
  obtain ⟨v, v', hv, hv', h⟩ := CompatibilityTheory.DoubleCoset.mk_out_eq_mul (cj a U) (cj a U) (a⁻¹ * d.out * a)
  exact ⟨v, hv, v', hv', h⟩

end grp

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def matrixConj (a : FiniteAdelicGeneralLinear₂ K N) : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) ≃ₜ Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) where
  toFun x := a.val * x * (a⁻¹).val
  invFun x := (a⁻¹).val * x * a.val
  left_inv x := by
    show (a⁻¹).val * (a.val * x * (a⁻¹).val) * a.val = x
    simp [mul_assoc]
  right_inv x := by
    show a.val * ((a⁻¹).val * x * a.val) * (a⁻¹).val = x
    simp [mul_assoc]
  continuous_toFun := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  continuous_invFun := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

theorem isNeat_conj_level (a : FiniteAdelicGeneralLinear₂ K N) {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (h : IsNeat U) : IsNeat (cj a U) := by
  have hc : Continuous fun v : FiniteAdelicGeneralLinear₂ K N => a * v * a⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨h.isOpen.preimage hc, ?_, fun γ b hb ho => ?_⟩
  · have e : (cj a U : Set (FiniteAdelicGeneralLinear₂ K N)) = (fun u : FiniteAdelicGeneralLinear₂ K N => a⁻¹ * u * a) '' (U : Set (FiniteAdelicGeneralLinear₂ K N)) := by
      ext v
      constructor
      · exact fun hv => ⟨a * v * a⁻¹, hv, by group⟩
      · rintro ⟨u, hu, rfl⟩; exact (mem_cj' a U).2 hu
    rw [e]
    exact h.compact.image ((continuous_const.mul continuous_id).mul continuous_const)
  · refine h.free γ (b * a⁻¹) ?_ ho
    rw [mem_conjLevel_iff] at hb
    simpa [mul_assoc] using hb

theorem cpt_entry (v : RamanujanSelberg.Pl K) (g : FiniteAdelicGeneralLinear₂ K N) (i j : Fin N) : (cpt v g).val i j = g.val i j v := rfl

theorem adelicGL_ext_component {g h : FiniteAdelicGeneralLinear₂ K N} (e : ∀ v, cpt v g = cpt v h) : g = h := by
  refine Units.ext (Matrix.ext fun i j => RestrictedProduct.ext _ _ fun v => ?_)
  exact (cpt_entry v g i j).symm.trans ((congrArg (fun m => m.val i j) (e v)).trans (cpt_entry v h i j))

def singleTerm₂ (w : RamanujanSelberg.Pl K) (x : w.adicCompletion K) : FiniteAdeles₈ K :=
  RestrictedProduct.single (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) w x

theorem adeleSingle_same (w : RamanujanSelberg.Pl K) (x : w.adicCompletion K) : singleTerm₂ w x w = x :=
  RestrictedProduct.single_eq_same _ _ x

theorem adeleSingle_of_ne {w v : RamanujanSelberg.Pl K} (h : v ≠ w) (x : w.adicCompletion K) : singleTerm₂ w x v = 0 :=
  RestrictedProduct.single_eq_of_ne _ x h

theorem localEmbedding_entry (w : RamanujanSelberg.Pl K) (y : GL (Fin N) (w.adicCompletion K)) (i j : Fin N) :
    (finitePlaceInclusion₂ w y).val i j = ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad K)) i j).2 +
      singleTerm₂ w ((y.val - 1) i j) := rfl

theorem one_entry (v : RamanujanSelberg.Pl K) (i j : Fin N) :
    ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad K)) i j).2 v = (1 : Matrix (Fin N) (Fin N) (v.adicCompletion K)) i j := by
  by_cases h : i = j
  · subst h; simp only [Matrix.one_apply_eq]; rfl
  · simp only [Matrix.one_apply_ne h]; rfl

theorem component_localEmbedding_same (w : RamanujanSelberg.Pl K) (y : GL (Fin N) (w.adicCompletion K)) : cpt w (finitePlaceInclusion₂ w y) = y := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [cpt_entry, localEmbedding_entry]
  show ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad K)) i j).2 w + _ = _
  refine (congrArg₂ (· + ·) (one_entry w i j) (adeleSingle_same w _)).trans ?_
  rw [Matrix.sub_apply]
  abel

theorem component_localEmbedding_of_ne₃ {w v : RamanujanSelberg.Pl K} (hv : v ≠ w) (y : GL (Fin N) (w.adicCompletion K)) : cpt v (finitePlaceInclusion₂ w y) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [cpt_entry, localEmbedding_entry]
  show ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad K)) i j).2 v + _ = _
  refine (congrArg₂ (· + ·) (one_entry v i j) (adeleSingle_of_ne hv _)).trans ?_
  rw [add_zero, Units.val_one]

theorem localEmbedding_mul₄ (w : RamanujanSelberg.Pl K) (x y : GL (Fin N) (w.adicCompletion K)) : finitePlaceInclusion₂ w (x * y) = finitePlaceInclusion₂ w x * finitePlaceInclusion₂ w y := by
  unfold finitePlaceInclusion₂
  rw [map_mul]
  exact map_mul _ _ _

theorem localEmbedding_inv₂ (w : RamanujanSelberg.Pl K) (x : GL (Fin N) (w.adicCompletion K)) : finitePlaceInclusion₂ w x⁻¹ = (finitePlaceInclusion₂ w x)⁻¹ := by
  unfold finitePlaceInclusion₂
  rw [map_inv]
  exact map_inv _ _

theorem conj_localEmbedding₃ (a : FiniteAdelicGeneralLinear₂ K N) (w : RamanujanSelberg.Pl K) (y : GL (Fin N) (w.adicCompletion K)) :
    a⁻¹ * finitePlaceInclusion₂ w y * a = finitePlaceInclusion₂ w ((cpt w a)⁻¹ * y * cpt w a) := by
  refine adelicGL_ext_component fun v => ?_
  rw [map_mul, map_mul, map_inv]
  by_cases h : v = w
  · subst h; rw [component_localEmbedding_same, component_localEmbedding_same]
  · rw [component_localEmbedding_of_ne₃ h, component_localEmbedding_of_ne₃ h, mul_one, inv_mul_cancel]

theorem entry_mem_integers_of_mem_maximalCompact {v : RamanujanSelberg.Pl K} {g : GL (Fin N) (v.adicCompletion K)} (h : g ∈ RamanujanSelberg.KO v N) (i j : Fin N) :
    g.val i j ∈ v.adicCompletionIntegers K := by
  obtain ⟨c, rfl⟩ := h
  exact (c.val i j).2

theorem eventually_component_mem_maximalCompact (a : FiniteAdelicGeneralLinear₂ K N) : ∀ᶠ w in cofinite, cpt w a ∈ RamanujanSelberg.KO w N := by
  have h1 : ∀ᶠ w in cofinite, ∀ i j, a.val i j w ∈ w.adicCompletionIntegers K :=
    eventually_all.2 fun i => eventually_all.2 fun j => (a.val i j).2
  have h2 : ∀ᶠ w in cofinite, ∀ i j, (a⁻¹).val i j w ∈ w.adicCompletionIntegers K :=
    eventually_all.2 fun i => eventually_all.2 fun j => ((a⁻¹).val i j).2
  filter_upwards [h1, h2] with w p q
  refine ⟨⟨Matrix.of fun i j => ⟨_, p i j⟩, Matrix.of fun i j => ⟨_, q i j⟩, ?_, ?_⟩, Units.ext (Matrix.ext fun i j => rfl)⟩
  · apply Matrix.map_injective (f := (w.adicCompletionIntegers K).subtype) Subtype.val_injective
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (cpt w a).mul_inv
  · apply Matrix.map_injective (f := (w.adicCompletionIntegers K).subtype) Subtype.val_injective
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (cpt w a).inv_mul

theorem ev_single {O : Set (FiniteAdeles₈ K)} (hO : O ∈ 𝓝 0) : ∀ᶠ w in cofinite, ∀ x ∈ w.adicCompletionIntegers K,
    singleTerm₂ w x ∈ O := by
  let R := fun u : RamanujanSelberg.Pl K => u.adicCompletion K
  let A := fun u : RamanujanSelberg.Pl K => ((u.adicCompletionIntegers K) : Set (R u))
  let f : (∀ u, A u) → FiniteAdeles₈ K := RestrictedProduct.structureMap R A cofinite
  have hf : Continuous f := RestrictedProduct.isEmbedding_structureMap.continuous
  let z : ∀ u, A u := fun u => ⟨0, zero_mem (u.adicCompletionIntegers K)⟩
  have hz : f z = 0 := by ext u; rfl
  have hm : f ⁻¹' O ∈ 𝓝 z := hf.continuousAt.preimage_mem_nhds (hz ▸ hO)
  rw [nhds_pi, Filter.mem_pi] at hm
  obtain ⟨I, hI, t, ht, hs⟩ := hm
  filter_upwards [hI.compl_mem_cofinite] with w hw x hx
  let y : ∀ u, A u := Function.update z w ⟨x, hx⟩
  have hy : f y ∈ O := hs fun u hu => by
    have : u ≠ w := fun e => hw (e ▸ hu)
    simp only [y, Function.update_of_ne this]
    exact mem_of_mem_nhds (ht u)
  suffices e : singleTerm₂ w x = f y by rw [e]; exact hy
  refine RestrictedProduct.ext _ _ fun u => ?_
  show _ = (y u).val
  by_cases h : u = w
  · subst h; simp [y]; exact adeleSingle_same _ _
  · simp only [y, Function.update_of_ne h]; exact adeleSingle_of_ne h _

theorem tend_val (k : (p : Σ w : RamanujanSelberg.Pl K, RamanujanSelberg.KO w N) → RamanujanSelberg.KO p.1 N) :
    Tendsto (fun p => (finitePlaceInclusion₂ p.1 (k p).1).val) (comap Sigma.fst cofinite)
      (𝓝 (1 : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K))) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have e : ∀ p : Σ w : RamanujanSelberg.Pl K, RamanujanSelberg.KO w N, (1 : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K)) i j +
      singleTerm₂ p.1 (((k p).1.val - 1) i j) = (finitePlaceInclusion₂ p.1 (k p).1).val i j := by
    intro p
    refine Eq.trans (congrArg (fun z : FiniteAdeles₈ K => z + singleTerm₂ p.1 (((k p).1.val - 1) i j)) ?_) (localEmbedding_entry p.1 _ i j).symm
    by_cases h : i = j
    · subst h; simp only [Matrix.one_apply_eq]; rfl
    · simp only [Matrix.one_apply_ne h]; rfl
  refine Tendsto.congr e ?_
  have h0 : Tendsto (fun p : Σ w : RamanujanSelberg.Pl K, RamanujanSelberg.KO w N => singleTerm₂ p.1 (((k p).1.val - 1) i j))
      (comap Sigma.fst cofinite) (𝓝 0) := by
    refine tendsto_def.2 fun O hO => ?_
    filter_upwards [preimage_mem_comap (ev_single hO)] with p hp
    refine hp _ ?_
    rw [Matrix.sub_apply]
    refine sub_mem (entry_mem_integers_of_mem_maximalCompact (k p).2 i j) ?_
    by_cases h : i = j
    · subst h; rw [Matrix.one_apply_eq]; exact one_mem _
    · rw [Matrix.one_apply_ne h]; exact zero_mem _
  have h1 := (tendsto_const_nhds (x := (1 : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K)) i j)).add h0
  rw [add_zero] at h1
  exact h1

theorem eventually_localEmbedding_maximalCompact_mem {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (hU : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N))) :
    ∀ᶠ w in cofinite, ∀ k ∈ RamanujanSelberg.KO w N, finitePlaceInclusion₂ w k ∈ U := by
  let l : Filter (Σ w : RamanujanSelberg.Pl K, RamanujanSelberg.KO w N) := comap Sigma.fst cofinite
  have h1 : Tendsto (fun p : Σ w : RamanujanSelberg.Pl K, RamanujanSelberg.KO w N => (finitePlaceInclusion₂ p.1 p.2.1).val) l
      (𝓝 (1 : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K))) := tend_val fun p => p.2
  have h2 : Tendsto (fun p : Σ w : RamanujanSelberg.Pl K, RamanujanSelberg.KO w N => ((finitePlaceInclusion₂ p.1 p.2.1)⁻¹).val) l
      (𝓝 (1 : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K))) := by
    exact (tend_val fun p => p.2⁻¹).congr fun p => congrArg Units.val (localEmbedding_inv₂ p.1 p.2.1)
  have ht : Tendsto (fun p : Σ w : RamanujanSelberg.Pl K, RamanujanSelberg.KO w N => finitePlaceInclusion₂ p.1 p.2.1) l (𝓝 1) := by
    rw [(Units.isInducing_embedProduct (M := Matrix (Fin N) (Fin N) (FiniteAdeles₈ K))).tendsto_nhds_iff, map_one]
    have h3 := h1.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp h2)
    exact h3
  have hn : (U : Set (FiniteAdelicGeneralLinear₂ K N)) ∈ 𝓝 (1 : FiniteAdelicGeneralLinear₂ K N) := hU.mem_nhds U.one_mem
  have hU' : ∀ᶠ p in l, (fun p : Σ w : RamanujanSelberg.Pl K, RamanujanSelberg.KO w N => finitePlaceInclusion₂ p.1 p.2.1) p ∈ (U : Set (FiniteAdelicGeneralLinear₂ K N)) :=
    ht.eventually_mem hn
  have hU'' := Filter.eventually_comap.1 hU'
  exact hU''.mono fun w h k hk => h ⟨w, ⟨k, hk⟩⟩ rfl

end ArtinGaloisProofs.StandardLevelReduction
