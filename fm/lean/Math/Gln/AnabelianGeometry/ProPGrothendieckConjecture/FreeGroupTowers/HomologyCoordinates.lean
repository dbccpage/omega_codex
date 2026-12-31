import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.FreeProPSchreier

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.L0 (form)
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {V : Subgroup G} {n : ℕ}

theorem additive_ext_of_freeSys (hP : ProP p G) (hV : IsOpen (V : Set G)) {a : Fin n → V} (ha : FreeSys p V n a) {A : Type} [AddGroup A]
    [TopologicalSpace A] [T2Space A] (w w' : V → A) (hw : Continuous w) (hw' : Continuous w') (m : ∀ v v', w (v * v') = w v + w v')
    (m' : ∀ v v', w' (v * v') = w' v + w' v') (e : ∀ i, w (a i) = w' (a i)) (v : V) : w v = w' v := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  let f : V →* Multiplicative A := MonoidHom.mk' (fun v => Multiplicative.ofAdd (w v)) fun v v' => by rw [m, ofAdd_add]
  let f' : V →* Multiplicative A := MonoidHom.mk' (fun v => Multiplicative.ofAdd (w' v)) fun v v' => by rw [m', ofAdd_add]
  have h := OpenSubgroupsFreeSurfaceProP.CrossedMapSemisimplicity.eq_top_of_isClosed_of_freeSystem_mem p (proP_of_isOpen_subgroup₄ hP hV) (OpenSubgroupModule.Rel.freeSys_top ha) (f.eqLocus f') (isClosed_eq (X := A) hw hw') e
  have : v ∈ f.eqLocus f' := h ▸ Subgroup.mem_top v
  exact this

theorem continuous_zc₄ : Continuous (GaussFieldAbelConverse.zc p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val

theorem homologyCoordinates_det_iff (hP : ProP p G) (hV : IsOpen (V : Set G)) {a : Fin n → V} (ha : FreeSys p V n a) :
    ∃ ab : G → Fin n → ℤ_[p], (∀ i, IsHom p V fun v => ab v i) ∧ (∀ i, ab (a i) = Pi.single i 1) ∧
    (∀ l, IsHom p V l → ∀ v ∈ V, l v = ∑ i, l (a i) * ab v i) ∧
    (∀ w : G → ℂ_[p], ContinuousOn w V → (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') → ∀ v ∈ V, w v = form (fun i => w (a i)) (ab v)) ∧
    ∀ c : G → G, (∀ v ∈ V, c v ∈ V) → ContinuousOn c V → (∀ v ∈ V, ∀ v' ∈ V, c (v * v') = c v * c v') →
      ∀ u, ActsOnExteriorPowerBy p V n c u ↔ u = (Matrix.of fun i l => ab (c (a l)) i).det := by
  classical
  choose l hl hla using fun i : Fin n => OpenSubgroupsFreeSurfaceProP.PowerAutomorphism.exists_continuous_padic_hom_of_freeSystem p _ (OpenSubgroupModule.Rel.freeSys_top ha) (Pi.single i 1)
  let ab : G → Fin n → ℤ_[p] := fun v i => if h : v ∈ V then (l i ⟨v, h⟩).toAdd else 0
  have hab : ∀ v (h : v ∈ V) i, ab v i = (l i ⟨v, h⟩).toAdd := fun v h i => dif_pos h
  have hc : ∀ i, Continuous fun v : V => (l i v).toAdd := fun i => continuous_toAdd.comp (hl i)
  have h1 : ∀ i k, (l i (a k)).toAdd = (Pi.single k 1 : Fin n → ℤ_[p]) i := fun i k => by
    rw [Pi.single_comm]
    exact congrArg Multiplicative.toAdd (hla i k)
  have key : ∀ w : V → ℤ_[p], Continuous w → (∀ v v', w (v * v') = w v + w v') → ∀ v, w v = ∑ i, w (a i) * (l i v).toAdd :=
    fun w hw m => additive_ext_of_freeSys hP hV ha w _ hw (continuous_finsetSum _ fun i _ => continuous_const.mul (hc i)) m
      (fun v v' => by simp [mul_add, Finset.sum_add_distrib]) fun k => by simp [h1, Pi.single_apply]
  refine ⟨ab, fun i => ⟨continuousOn_iff_continuous_domRestrict.2 ((hc i).congr fun v => (hab v v.2 i).symm), fun x hx y hy => ?_⟩,
    fun k => funext fun i => (hab _ (a k).2 i).trans (h1 i k), fun w hw v hv => ?_, fun w hw m v hv => ?_, fun c hcV hcc m u => ?_⟩
  · show ab _ i = ab x i + ab y i
    rw [hab _ (mul_mem hx hy), hab x hx, hab y hy, ← toAdd_mul, ← map_mul]
    rfl
  · simp only [hab v hv]
    exact key (fun v => w v) (continuousOn_iff_continuous_domRestrict.1 hw.1) (fun v v' => hw.2 _ v.2 _ v'.2) ⟨v, hv⟩
  · simp only [form, hab v hv]
    exact additive_ext_of_freeSys hP hV ha (fun v => w v) (fun v => ∑ i, GaussFieldAbelConverse.zc p (l i v).toAdd * w (a i)) (continuousOn_iff_continuous_domRestrict.1 hw)
      (continuous_finsetSum _ fun i _ => (continuous_zc₄.comp (hc i)).mul continuous_const) (fun v v' => m _ v.2 _ v'.2)
      (fun v v' => by simp [add_mul, Finset.sum_add_distrib]) (fun k => by simp [h1, Pi.single_apply, apply_ite]) ⟨v, hv⟩
  · have e : (Matrix.of fun i k => ab (c (a k)) i) = Matrix.of fun i k => (l i ⟨c (a k), hcV _ (a k).2⟩).toAdd := by
      ext i k
      exact hab _ _ i
    rw [e]
    constructor
    · rintro ⟨_, H⟩
      have o : (Matrix.of fun i k => (l i (a k)).toAdd) = 1 := by
        ext i k
        rw [Matrix.of_apply, h1, Matrix.one_apply, Pi.single_apply]
      rw [H l a hl, o, Matrix.det_one, mul_one]
    · rintro rfl
      refine ⟨hcV, fun f x hf => ?_⟩
      have hf' : ∀ i v, (f i v).toAdd = ∑ j, (f i (a j)).toAdd * (l j v).toAdd := fun i =>
        key (fun v => (f i v).toAdd) (continuous_toAdd.comp (hf i)) fun v v' => by simp
      have hl' : ∀ j (v : V), (l j ⟨c v, hcV _ v.2⟩).toAdd = ∑ k, (l j ⟨c (a k), hcV _ (a k).2⟩).toAdd * (l k v).toAdd := fun j =>
        key (fun v => (l j ⟨c v, hcV _ v.2⟩).toAdd)
          ((hc j).comp ((continuousOn_iff_continuous_domRestrict.1 hcc).subtype_mk _)) fun v v' => by
            rw [← toAdd_mul, ← map_mul]
            exact congrArg (fun z => (l j z).toAdd) (Subtype.ext (m _ v.2 _ v'.2))
      have e1 : (Matrix.of fun i k => (f i (x k)).toAdd) =
          (Matrix.of fun i j => (f i (a j)).toAdd) * Matrix.of fun j k => (l j (x k)).toAdd := by
        ext i k
        exact hf' i _
      have e2 : (Matrix.of fun i k => (f i ⟨c (x k), hcV _ (x k).2⟩).toAdd) = (Matrix.of fun i j => (f i (a j)).toAdd) *
          ((Matrix.of fun i k => (l i ⟨c (a k), hcV _ (a k).2⟩).toAdd) * Matrix.of fun j k => (l j (x k)).toAdd) := by
        ext i k
        exact (hf' i _).trans (Finset.sum_congr rfl fun j _ => congrArg _ (hl' j _))
      rw [e1, e2, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, mul_left_comm]
end

example : (∀ (p r : ℕ) (G : Type) [Fact p.Prime] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (V : OpenSubgroup G), Fr p G r →
      ∃ (e : Fin (V.toSubgroup.index * (r - 1) + 1) → V.toSubgroup) (x : Fin (V.toSubgroup.index * (r - 1) + 1) → G → ℤ_[p]),
        (∀ i k, x i (e k) = if i = k then 1 else 0) ∧ (∀ i, IsHom p V.toSubgroup (x i)) ∧
        (∀ l (v : V.toSubgroup), IsHom p V.toSubgroup l → l v = ∑ i, l (e i) * x i v) ∧
        (∀ (w : G → ℂ_[p]) (v : V.toSubgroup), ContinuousOn w V.toSubgroup → (∀ a b : V.toSubgroup, w (a * b) = w a + w b) →
          w v = ∑ i, algebraMap ℚ_[p] ℂ_[p] (x i v) * w (e i)) ∧
        ∀ (c : G → G) (u : ℤ_[p]), Set.MapsTo c V.toSubgroup V.toSubgroup → ContinuousOn c V.toSubgroup →
          (∀ a b : V.toSubgroup, c (a * b) = c a * c b) →
          ((Matrix.of fun i k => x i (c (e k))).det = u ↔ ActsOnExteriorPowerBy p V.toSubgroup (V.toSubgroup.index * (r - 1) + 1) c u)) ↔ allHomologyCoordinates := by
  constructor
  · intro H p _ G _ _ _ _ _ _ r h V hV
    obtain ⟨e, x, h1, h2, h3, h4, h5⟩ := H p r G ⟨V, hV⟩ h
    exact ⟨fun i => e i, fun v i => x i v, fun i => (e i).2, h2, fun k => funext fun i => (h1 i k).trans (Pi.single_apply k 1 i).symm,
      fun l hl v hv => h3 l ⟨v, hv⟩ hl, fun w hw m v hv => h4 w ⟨v, hv⟩ hw fun a b => m _ a.2 _ b.2,
      fun c a b m u => (h5 c u a b fun a b => m _ a.2 _ b.2).symm.trans eq_comm⟩
  · intro H p r G _ _ _ _ _ _ _ V h
    obtain ⟨e, x, h0, h2, h1, h3, h4, h5⟩ := H p G r h V.toSubgroup V.isOpen
    exact ⟨fun i => ⟨e i, h0 i⟩, fun i v => x v i, fun i k => (congrFun (h1 k) i).trans (Pi.single_apply k 1 i), h2,
      fun l v hl => h3 l hl v v.2, fun w v hw m => h4 w hw (fun a ha b hb => m ⟨a, ha⟩ ⟨b, hb⟩) v v.2,
      fun c u a b m => eq_comm.trans (h5 c a b (fun a ha b hb => m ⟨a, ha⟩ ⟨b, hb⟩) u).symm⟩

theorem allHomologyCoordinates_holds : allHomologyCoordinates := by
  intro p _ G _ _ _ _ _ _ r h V hV
  obtain ⟨-, a, ha⟩ := two_le_rank_and_exists_freeSys_of_isOpen h hV
  obtain ⟨ab, H⟩ := homologyCoordinates_det_iff h.2.1 hV ha
  exact ⟨fun i => a i, ab, fun i => (a i).2, H⟩
end ProPGrothendieck.FreeGroupTowers
