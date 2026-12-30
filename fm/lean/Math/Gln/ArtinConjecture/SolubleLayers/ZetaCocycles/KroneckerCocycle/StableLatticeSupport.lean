import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PadicKroneckerClass
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Join
open scoped Pointwise
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] {w : Pl k} {P : Set (Pl k)}

def ev (w : Pl k) : Af k →ₐ[k] w.adicCompletion k :=
  ⟨⟨⟨⟨fun x => x w, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩

def pr (w : Pl k) : (n → Af k) →ₗ[k] n → w.adicCompletion k := (ev w).toLinearMap.compLeft n

theorem ext_placeProj {x y : n → Af k} (h : ∀ w, pr w x = pr w y) : x = y :=
  funext fun i => DFunLike.ext _ _ fun w => congrFun (h w) i

theorem mem_zeroAt {x : n → Af k} : x ∈ zeroAt P ↔ ∀ w ∈ P, pr w x = 0 :=
  ⟨fun h w hw => funext fun i => h i w hw, fun h i w hw => congrFun (h w hw) i⟩

open Classical in
theorem placeProj_idem_smul (x : n → Af k) : pr w (idem P • x) = if w ∈ P then pr w x else 0 := by
  funext i; change (if w ∈ P then 1 else 0) * x i w = _
  split_ifs; exacts [one_mul _, zero_mul _]

theorem placeProj_mulVec (A : Matrix n n k) (x : n → Af k) : pr w (A.map (algebraMap k _) *ᵥ x) = A.map (algebraMap k _) *ᵥ pr w x :=
  funext fun i => (ev w).toRingHom.map_mulVec _ _ i

theorem pr_vecMul_map (A : Matrix n n k) (x : n → Af k) : pr w (x ᵥ* A.map (algebraMap k _)) = pr w x ᵥ* A.map (algebraMap k _) :=
  funext fun i => (ev w).toRingHom.map_vecMul _ _ i

theorem continuous_placeProj : Continuous (pr (n := n) w) :=
  continuous_pi fun i => (show Continuous (ev w) from RestrictedProduct.continuous_eval w).comp (continuous_apply i)

theorem mem_box {x : n → Af k} {m : k} : x ∈ box univ 0 m ↔ ∀ w i, Valued.v (pr w x i) ≤ w.valuation k m := by
  have (i : n) (w : Pl k) : x i w - (0 : n → Af k) i w = pr w x i := sub_zero _
  simp only [box, mem_setOf_eq, this, mem_univ, true_imp_iff]; exact forall_comm

theorem v_alg (m : k) : Valued.v (algebraMap k (w.adicCompletion k) m) = w.valuation k m :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w m

theorem placeProj_surjective : Function.Surjective (pr (n := n) w) := fun t => by
  classical
  exact ⟨fun i => RestrictedProduct.single (fun w : Pl k => w.adicCompletionIntegers k) w (t i),
    funext fun i => Pi.single_eq_same (M := fun w : Pl k => w.adicCompletion k) w (t i)⟩

theorem isOpenMap_placeProj : IsOpenMap (pr (n := n) w) := by
  refine (IsTopologicalAddGroup.isOpenMap_iff_nhds_zero (f := pr (n := n) w)).2 (((hasBasis_box 0).map _).ge_iff.2 fun m hm => ?_)
  have h0 : 0 < ‖algebraMap k (w.adicCompletion k) m‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hm))
  filter_upwards [Metric.ball_mem_nhds (0 : n → w.adicCompletion k) h0] with t ht
  obtain ⟨x, rfl⟩ := placeProj_surjective t
  refine ⟨idem {w} • x, mem_box.2 fun u i => ?_, by simp [placeProj_idem_smul]⟩
  rw [placeProj_idem_smul]; split_ifs with h
  · obtain rfl := h; rw [← v_alg]
    exact Valued.toNormedField.norm_le_iff.1 ((norm_le_pi_norm _ i).trans (mem_ball_zero_iff.1 ht).le)
  · simp

theorem denseRange_co : DenseRange (X.co (n := n)) :=
  DenseRange.piMap fun _ : n => (X.b⁻¹.mulLeft.surjective.denseRange).comp denseRange_algebraMap (continuous_const.mul continuous_id)

theorem isFin_add {X : CMTypeData k p} {Z : Set (n → Af k)} (h : X.IsFin Z) {x y} (hx : x ∈ Z) (e : y - x ∈ zeroAt X.connᶜ) : y ∈ Z := by
  obtain ⟨Z, -, -, rfl⟩ := h; obtain ⟨z, hz, e'⟩ := hx
  exact ⟨z, hz, mem_zeroAt.2 fun w hw => by
    rw [← sub_add_sub_cancel y x, map_add, mem_zeroAt.1 e w hw, mem_zeroAt.1 e' w hw, add_zero]⟩

variable [DecidableEq n] (G : Config k n)

@[simp] theorem ad_one (x) : G.ad 1 x = x := by simp [Config.ad]
theorem ad_mul (γ γ' x) : G.ad (γ * γ') x = G.ad γ (G.ad γ' x) := by simp [Config.ad, Matrix.map_mul]
theorem continuous_ad (γ) : Continuous (G.ad γ) := continuous_const.matrix_mulVec continuous_id

structure Lat (A : Submodule (𝓞 k) (n → Af k)) : Prop where
  compact : IsCompact (A : Set (n → Af k))
  isOpen : IsOpen (A : Set (n → Af k))
  smul : ∀ γ, ∀ x ∈ A, G.ad γ x ∈ A
  idem : ∀ P : Set (Pl k), ∀ x ∈ A, idem P • x ∈ A

def adelicBoxSubmodule (m : k) : Submodule (𝓞 k) (n → Af k) where
  carrier := box univ 0 m
  zero_mem' := mem_box.2 (by simp)
  add_mem' h h' := mem_box.2 fun w i => Valuation.map_add_le _ (mem_box.1 h w i) (mem_box.1 h' w i)
  smul_mem' c x h := mem_box.2 fun w i => by
    rw [← algebraMap_smul k c, map_smul, Pi.smul_apply, Algebra.smul_def, map_mul, v_alg]
    exact mul_le_of_le_one_of_le (w.valuation_le_one c) (mem_box.1 h w i)

theorem exists_lat : ∃ D : k, D ≠ 0 ∧ ∀ m : k, m ≠ 0 → ∃ A, Lat G A ∧ adelicBoxSubmodule (D * m) ≤ A ∧ A ≤ adelicBoxSubmodule m := by
  obtain ⟨D, hD, int⟩ := G.bounded
  refine ⟨D, by simpa, fun m hm => ?_⟩
  obtain ⟨A, mem⟩ : ∃ A : Submodule (𝓞 k) (n → Af k), ∀ x, x ∈ A ↔ ∀ γ, G.ad γ x ∈ box univ 0 m :=
    ⟨⨅ γ, (adelicBoxSubmodule m).comap (((G.ρ γ).val.map (algebraMap k (Af k))).mulVecLin.restrictScalars _), fun _ => Submodule.mem_iInf _⟩
  have h1 : adelicBoxSubmodule (D * m) ≤ A := fun x hx => (mem _).2 fun γ => mem_box.2 fun w i => by
    rw [Config.ad, placeProj_mulVec]
    refine Valuation.map_sum_le _ fun j _ => ?_
    simp only [map_apply]; rw [map_mul, v_alg]
    grw [mem_box.1 hx w j]
    rw [← map_mul, mul_left_comm, ← mul_assoc, map_mul]
    exact mul_le_of_le_one_left' (w.valuation_le_one (⟨_, int γ i j⟩ : 𝓞 k))
  have h2 : A ≤ adelicBoxSubmodule m := fun x hx => by have := (mem _).1 hx 1; rwa [ad_one] at this
  have ho : IsOpen (A : Set (n → Af k)) := AddSubgroup.isOpen_mono (H₁ := (adelicBoxSubmodule (D * m)).toAddSubgroup) (H₂ := A.toAddSubgroup) h1
    (isClopen_box _ _ (mul_ne_zero (by simpa) hm)).2
  refine ⟨A, ⟨(isCompact_box _ _).of_isClosed_subset (A.toAddSubgroup.isClosed_of_isOpen ho) h2, ho,
    fun γ x hx => (mem _).2 fun γ' => ad_mul G _ _ _ ▸ (mem _).1 hx _, fun P x hx => (mem _).2 fun γ => mem_box.2 fun w i => ?_⟩, h1, h2⟩
  rw [Config.ad, mulVec_smul, placeProj_idem_smul]; split_ifs
  exacts [mem_box.1 ((mem _).1 hx γ) w i, by simp]

theorem exists_small {N : Set (n → Af k)} (h : N ∈ 𝓝 0) : ∃ A, Lat G A ∧ ∀ x ∈ A, x ∈ N := by
  obtain ⟨m, hm, e⟩ := (hasBasis_box 0).mem_iff.1 h
  obtain ⟨D, -, h⟩ := exists_lat G; obtain ⟨A, h1, -, h2⟩ := h m (by simpa)
  exact ⟨A, h1, fun x hx => e (h2 hx)⟩

theorem exists_large {K : Set (n → Af k)} (h : IsCompact K) : ∃ A, Lat G A ∧ ∀ x ∈ K, x ∈ A := by
  obtain ⟨m, hm, e⟩ := exists_subset_box h
  obtain ⟨D, hD, h⟩ := exists_lat G; obtain ⟨A, h1, h2, -⟩ := h (D⁻¹ * (m : k)⁻¹) (by simp [hD, hm])
  rw [mul_inv_cancel_left₀ hD] at h2
  exact ⟨A, h1, fun x hx => h2 (e hx)⟩

structure Frame extends Support X G where
  A : Submodule (𝓞 k) (n → Af k)
  lat : Lat G A
  trans : ∀ t ∈ Smoothing.trans ⟨G.w₂, G.Y, Λ⟩, t ∈ A
  add : ∀ x ∈ Z, ∀ a ∈ A, x + a ∈ Z

theorem exists_frame (hG : G.Fits X) {K : Set (n → Af k)} (hK : IsCompact K) : ∃ S : Frame X G, ∀ x ∈ K, pr G.w₁ x ∈ G.Z → x ∈ S.Z := by
  obtain ⟨N₁, n₁, e₁⟩ := compact_open_separated_add_right G.Z.isCompact G.Z.isOpen le_rfl
  obtain ⟨N₂, n₂, e₂⟩ := compact_open_separated_add_right G.Y.isCompact G.Y.isOpen le_rfl
  obtain ⟨A₀, l₀, h₀⟩ := exists_small G
    (inter_mem (f := 𝓝 0) (continuous_placeProj.tendsto' 0 0 (map_zero _) n₁) (continuous_placeProj.tendsto' 0 0 (map_zero _) n₂))
  obtain ⟨pc, -, pp⟩ := perp A₀.toAddSubgroup l₀.compact l₀.isOpen
  obtain ⟨A₁, l₁, h₁⟩ := exists_large G (hK.union pc)
  let Λ := A₁.map ((pr G.w₂).restrictScalars (𝓞 k))
  let A := A₁ ⊓ A₀.comap (DistribSMul.toLinearMap (𝓞 k) (n → Af k) (idem {G.w₁}))
  let Z := {x | ∃ z ∈ (A₁ : Set (n → Af k)) ∩ pr G.w₁ ⁻¹' G.Z, x - z ∈ zeroAt X.connᶜ}
  have ho : IsOpen (A : Set (n → Af k)) := l₁.isOpen.inter (l₀.isOpen.preimage (continuous_const_smul (idem {G.w₁})))
  have trans : ∀ t ∈ Smoothing.trans ⟨G.w₂, G.Y, Λ⟩, t ∈ A := by
    rintro t ⟨z, x, hx, e⟩
    have e : idem {G.w₂} • x = t := ext_placeProj fun w => by
      rw [placeProj_idem_smul]; split_ifs with h
      · obtain rfl := h; exact e
      · exact (mem_zeroAt.1 z w h).symm
    have e' : idem {G.w₁} • t = 0 := ext_placeProj fun w => by
      rw [placeProj_idem_smul, map_zero]; split_ifs with h
      exacts [mem_zeroAt.1 z _ fun e => hG.2.2 (Eq.trans (Eq.symm h) e), rfl]
    exact ⟨e ▸ l₁.idem _ _ hx, show idem {G.w₁} • t ∈ A₀ from e' ▸ zero_mem _⟩
  have add : ∀ x ∈ Z, ∀ a ∈ A, x + a ∈ Z := fun x ⟨z, hz, e⟩ a ha =>
    ⟨z + a, ⟨add_mem hz.1 ha.1, e₁ ⟨_, hz.2, pr G.w₁ a, by simpa [placeProj_idem_smul] using (h₀ _ ha.2).1, (map_add _ _ _).symm⟩⟩, by simpa⟩
  refine ⟨⟨⟨hG, Λ, ?_, ⟨hG.2.1, l₁.compact.image continuous_placeProj, isOpenMap_placeProj _ l₁.isOpen, G.Y.isCompact, G.Y_zero, ?_⟩, Z,
    ⟨_, l₁.compact.inter_right (G.Z.isCompact.isClosed.preimage continuous_placeProj), l₁.isOpen.inter (G.Z.isOpen.preimage continuous_placeProj), rfl⟩,
    ?_, fun x hx t ht => add x hx t (trans t ht), ?_⟩, A,
    ⟨l₁.compact.of_isClosed_subset (A.toAddSubgroup.isClosed_of_isOpen ho) inter_subset_left, ho,
      fun γ x hx => ⟨l₁.smul _ _ hx.1, ?_⟩, fun P x hx => ⟨l₁.idem _ _ hx.1, ?_⟩⟩, trans, add⟩,
    fun x hx e => ⟨x, ⟨h₁ _ (.inl hx), e⟩, mem_zeroAt.2 (by simp)⟩⟩
  · rintro γ _ ⟨x, hx, rfl⟩; exact ⟨_, l₁.smul γ x hx, placeProj_mulVec _ _⟩
  · intro y hy u hu
    have := pp (idem {G.w₂} • u) fun x hx => by
      rw [← hu (idem {G.w₂} • x) ⟨mem_zeroAt.2 fun w hw => by rw [placeProj_idem_smul, if_neg hw], _, l₁.idem {G.w₂} _ (h₁ x (.inr hx)), rfl⟩,
        dotProduct_smul, dotProduct_smul, dotProduct_comm]
    exact e₂ ⟨y, hy, pr G.w₂ u, by simpa [placeProj_idem_smul] using (h₀ _ this).2, rfl⟩
  · rintro γ x ⟨z, hz, e⟩
    exact ⟨G.ad γ z, ⟨l₁.smul _ _ hz.1, by rw [mem_preimage, Config.ad, placeProj_mulVec]; exact G.Z_smul _ _ hz.2⟩,
      mem_zeroAt.2 fun w hw => by rw [Config.ad, Config.ad, ← mulVec_sub, placeProj_mulVec, mem_zeroAt.1 e w hw, mulVec_zero]⟩
  · rintro x ⟨z, hz, e⟩
    have := mem_zeroAt.1 e _ hG.1
    rw [map_sub, sub_eq_zero] at this
    change pr G.w₁ x ∈ G.Z; rw [this]; exact hz.2
  · simpa [Config.ad, mulVec_smul] using l₀.smul γ _ hx.2
  · simpa [smul_comm (idem P)] using l₀.idem P _ hx.2

def Kills (S : Smoothing k n) {I : Type} [Fintype I] (b : I → ℂ) (t : I → n → Af k) : Prop :=
  (∀ i, t i ∈ S.trans) ∧ ∀ y, pr S.w y ∈ S.Y → ∑ i, b i * psi k (y ⬝ᵥ t i) = 0

theorem sum_family {I T : Type} [Fintype I] (b : I → ℂ) (t : I → T) (f : T → ℂ) :
    ∑ a ∈ (∑ i, Finsupp.single (t i) (b i)).support, (∑ i, Finsupp.single (t i) (b i)) a * f a = ∑ i, b i * f (t i) :=
  show Finsupp.linearCombination ℂ f (∑ i, Finsupp.single (t i) (b i)) = _ by simp

theorem mem_family {I T : Type} [Fintype I] {b : I → ℂ} {t : I → T} {a} (h : a ∈ (∑ i, Finsupp.single (t i) (b i)).support) :
    ∃ i, t i = a := by
  classical
  contrapose! h; simp [Finsupp.single_apply, h]

theorem Kills.sum {G : Config k n} {Λ} {I : Type} [Fintype I] {b : I → ℂ} {t} (h : Kills ⟨G.w₂, G.Y, Λ⟩ b t) {φ}
    (hφ : FourierSupp G.w₂ G.Y φ) (γ x) : ∑ i, b i * φ (x - G.ad γ (t i)) = 0 := by
  have := congrFun (hφ (∑ i, .single (G.ad γ (t i)) (b i)) ⟨fun a ha => ?_, fun y hy => ?_⟩) x
  · rwa [conv_apply, ← sum_family b (fun i => G.ad γ (t i)) fun a => φ (x - a)] at *
  · obtain ⟨i, rfl⟩ := mem_family ha
    exact ⟨mem_zeroAt.2 fun w hw => by rw [Config.ad, placeProj_mulVec, mem_zeroAt.1 (h.1 i).1 w hw, mulVec_zero], trivial⟩
  · rw [sum_family]; simp only [Config.ad, dotProduct_mulVec]
    exact h.2 _ (by rw [pr_vecMul_map]; exact G.Y_smul _ _ hy)

theorem exists_kills {X : CMTypeData k p} {S : Smoothing k n} (h : S.Good X) :
    ∃ (I : Type) (_ : Fintype I) (b : I → ℂ) (t : _), ∑ i, b i = 1 ∧ Kills S b t := by
  have z : 0 ∈ S.trans := ⟨mem_zeroAt.2 (by simp), S.Λ.zero_mem⟩
  refine h.Y_compact.induction_on (p := fun Y => ∃ (I : Type) (_ : Fintype I) (b : I → ℂ) (t : _), ∑ i, b i = 1 ∧ Kills ⟨S.w, Y, S.Λ⟩ b t)
    ⟨Unit, inferInstance, 1, 0, by simp, fun _ => z, fun _ => False.elim⟩
    (fun _ _ le ⟨I, i, b, t, h1, h2, h3⟩ => ⟨I, i, b, t, h1, h2, fun y hy => h3 y (le hy)⟩) ?_ fun y hy => ?_
  · rintro Y Y' ⟨I, _, b, t, h1, h2, h3⟩ ⟨I', _, b', t', h4, h5, h6⟩
    refine ⟨I × I', inferInstance, fun i => b i.1 * b' i.2, fun i => t i.1 + t' i.2, by simp [Fintype.sum_prod_type, ← Finset.mul_sum, h1, h4],
      fun i => ⟨mem_zeroAt.2 fun w hw => by rw [map_add, mem_zeroAt.1 (h2 _).1 w hw, mem_zeroAt.1 (h5 _).1 w hw, add_zero],
        S.Λ.add_mem (h2 i.1).2 (h5 i.2).2⟩, fun y hy => ?_⟩
    rw [← mul_eq_zero.2 (hy.imp (h3 y) (h6 y)), Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [dotProduct_add, AddChar.map_add_eq_mul, mul_mul_mul_comm]
  obtain ⟨y, rfl⟩ := placeProj_surjective y
  obtain ⟨t, ht, e⟩ : ∃ t ∈ S.trans, psi k (y ⬝ᵥ t) ≠ 1 := by
    by_contra! e
    have : pr S.w y + pr S.w (-y) ∈ S.Y := h.Y_add _ hy (-y) fun t ht => by simp [AddChar.map_neg_eq_inv, e t ht]
    exact h.Y_zero (by simpa using this)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (isOpenMap_placeProj.image_mem_nhds
    ((psi_const.comp_continuous (continuous_id.dotProduct (continuous_const (y := t)))).eventually_eq y)), Fin 2, inferInstance,
    (1 - psi k (y ⬝ᵥ t))⁻¹ • ![1, -psi k (y ⬝ᵥ t)], ![t, 0], ?_, Fin.forall_fin_two.2 ⟨ht, z⟩, ?_⟩
  · have := sub_ne_zero.2 e.symm; simp; field_simp; ring
  · rintro u ⟨v, hv, e'⟩
    have : u ⬝ᵥ t = v ⬝ᵥ t := DFunLike.ext _ _ fun w => by
      have d (u : n → Af k) : (u ⬝ᵥ t) w = pr w u ⬝ᵥ pr w t := (ev w).toRingHom.map_dotProduct _ _
      rw [d, d]; by_cases hw : w = S.w
      · subst hw; exact congrArg (· ⬝ᵥ _) e'.symm
      · simp [mem_zeroAt.1 ht.1 w hw]
    simp [this, show psi k (v ⬝ᵥ t) = psi k (y ⬝ᵥ t) from hv]

end ArtinSoluble.Z.K.Join
