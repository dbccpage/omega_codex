import Gln.AnabelianGeometry.CoveringTowers.Crowell.Topology
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Layer

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Function Tower.Profinite

variable {p : ℕ} [Fact p.Prime]

namespace Surface

variable {Γ M : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] [AddCommGroup M]
  [Module ℤ_[p] M] [TopologicalSpace M] [ContinuousSMul ℤ_[p] M] [T2Space M]

variable (p) in
def rangeSubmodule (f : Γ →ₜ* Multiplicative M) : Submodule ℤ_[p] M where
  carrier := Set.range fun x => (f x).toAdd
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, by simp⟩
  smul_mem' := by
    rintro c _ ⟨x, rfl⟩
    refine PadicInt.denseRange_natCast.induction_on c ?_ fun n =>
      ⟨x ^ n, by simp [Nat.cast_smul_eq_nsmul]⟩
    exact (isCompact_range (continuous_toAdd.comp f.continuous)).isClosed.preimage
      (continuous_id.smul continuous_const)

theorem finite_quotient [IsTopologicalGroup Γ] {S : Subgroup Γ} (hS : IsOpen (S : Set Γ)) {d : ℕ}
    (τ : S →ₜ* Multiplicative (Fin d → ℤ_[p])) {q : Γ →ₜ* Multiplicative M} (hq : Surjective q)
    {N : Submodule ℤ_[p] M} (h : ∀ s, τ s = 1 → (q s).toAdd ∈ N) : Module.Finite ℤ_[p] (M ⧸ N) := by
  have := compactSpace_of_isClosed (S.isClosed_of_isOpen hS)
  have := finiteIndex_of_isOpen hS
  let R := rangeSubmodule p (M := (Fin d → ℤ_[p]) × M) (τ.prod (q.comp (subtypeMap S)))
  let a := LinearMap.fst _ _ _ ∘ₗ R.subtype
  let b := N.mkQ ∘ₗ LinearMap.snd _ _ _ ∘ₗ R.subtype
  have hab : LinearMap.ker a ≤ LinearMap.ker b := by
    rintro ⟨_, s, rfl⟩ hs
    exact (Submodule.Quotient.mk_eq_zero N).2 (h s hs)
  have := Module.Finite.equiv a.quotKerEquivRange.symm
  have hb : (LinearMap.range b).FG := Submodule.range_liftQ _ b hab ▸ Submodule.fg_range _
  constructor
  convert (Submodule.fg_span (Set.finite_range fun c : Γ ⧸ S => N.mkQ (q c.out).toAdd)).sup hb
  refine (eq_top_iff.2 fun v _ => ?_).symm
  obtain ⟨x, rfl⟩ := (N.mkQ_surjective.comp (Multiplicative.toAdd.surjective.comp hq)) v
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul S x
  refine Submodule.mem_sup.2 ⟨_, Submodule.subset_span ⟨x, rfl⟩, N.mkQ (q s.1⁻¹).toAdd,
    ⟨⟨_, s⁻¹, rfl⟩, rfl⟩, ?_⟩
  simp [hs]

end Surface

variable {E E₀ : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E₀] [TopologicalSpace E₀] [IsTopologicalGroup E₀] {T T₀ : Type} [CommGroup T]
  [TopologicalSpace T] [CommGroup T₀] [TopologicalSpace T₀] {W : Subgroup E} {W₀ : Subgroup E₀}

structure Crowell.IsAlexanderMap (K : Crowell p T) (τ : W →ₜ* T)
    (q : derived W 1 →ₜ* Multiplicative K.module) : Prop where
  scalar_surjective : Surjective τ
  scalar_eq_one_iff : ∀ w, τ w = 1 ↔ w.1 ∈ derived W 1
  surjective : Surjective q
  eq_one_iff : ∀ x, q x = 1 ↔ x.1 ∈ derived W 2
  conj : ∀ (w : W) x x', x'.1 = w.1 * x.1 * w.1⁻¹ → (q x').toAdd = Iwasawa.of p (τ w) • (q x).toAdd

namespace Crowell.IsAlexanderMap

variable {K : Crowell p T} {τ : W →ₜ* T} {q : derived W 1 →ₜ* Multiplicative K.module}
  {K₀ : Crowell p T₀} {τ₀ : W₀ →ₜ* T₀} {q₀ : derived W₀ 1 →ₜ* Multiplicative K₀.module}

theorem exists_toAdd_eq (h : K.IsAlexanderMap τ q) (v : K.module) : ∃ x, (q x).toAdd = v :=
  h.surjective (.ofAdd v)

variable [CompactSpace E]

theorem exists_linearMap (h : K.IsAlexanderMap τ q) (h₀ : K₀.IsAlexanderMap τ₀ q₀) (f : E →ₜ* E₀)
    (hf : ∀ w ∈ W, f w ∈ W₀) (j : T →ₜ* T₀) (hj : ∀ w, j (τ w) = τ₀ ⟨f w, hf w w.2⟩) :
    ∃ l : K.module →ₗ[ℤ_[p]] K₀.module, Continuous l ∧
      (∀ (a : Iwasawa p T) v, l (a • v) = Iwasawa.map p j a • l v) ∧
      ∀ x x', x'.1 = f x.1 → (q₀ x').toAdd = l (q x).toAdd := by
  have := K.isFree
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  have := compactSpace_of_isClosed (isClosed_derived_succ W 0)
  have : T2Space (Multiplicative K.module) := inferInstanceAs (T2Space K.module)
  let f' : derived W 1 →ₜ* derived W₀ 1 := Profinite.restrict f fun _ => map_mem_derived f hf
  obtain ⟨m, hm⟩ : ∃ m : _ →ₜ* _, ∀ x, m (q x) = q₀ (f' x) :=
    ⟨_, descend_apply q h.surjective (q₀.comp f') fun x hx =>
      (h₀.eq_one_iff _).2 (map_mem_derived f hf ((h.eq_one_iff x).1 hx))⟩
  let l : K.module →+ K₀.module := AddMonoidHom.toMultiplicative.symm m.toMonoidHom
  have hc : Continuous l := m.continuous
  have hl (x) : l (q x).toAdd = (q₀ (f' x)).toAdd := hm x
  refine ⟨⟨l.toAddHom, Iwasawa.map_padicInt_smul l hc⟩, hc, fun a v => ?_, fun x x' hx => ?_⟩
  · refine Iwasawa.semilinear_of_equivariant j l hc (fun t => ?_) a
    obtain ⟨w, rfl⟩ := h.scalar_surjective t
    obtain ⟨x, rfl⟩ := h.exists_toAdd_eq v
    rw [← h.conj w x ⟨_, conj_mem_derived (fun y => (W.le_normalizer w.2 y).1) x.2⟩ rfl, hl, hl, hj]
    exact h₀.conj _ _ _ (by simp [f'])
  · rw [show x' = f' x from Subtype.ext hx]
    exact (hl x).symm

theorem exists_transition {W₀ : Subgroup E} {τ₀ : W₀ →ₜ* T₀}
    {q₀ : derived W₀ 1 →ₜ* Multiplicative K₀.module} (h : K.IsAlexanderMap τ q)
    (h₀ : K₀.IsAlexanderMap τ₀ q₀) (hW : IsOpenIn W W₀) (hW₀ : IsClosed (W₀ : Set E)) (j : T →ₜ* T₀)
    (hj : ∀ w, j (τ w) = τ₀ ⟨w, hW.le w.2⟩) :
    ∃ f : K.Transition K₀ j, ∀ x x', x'.1 = x.1 → (q₀ x').toAdd = f.hom (q x).toAdd := by
  obtain ⟨l, -, hs, hl⟩ := h.exists_linearMap h₀ (.id E) (fun _ hw => hW.le hw) j hj
  have := compactSpace_of_isClosed (isClosed_derived_succ W₀ 0)
  refine ⟨⟨l, hs, ?_⟩, hl⟩
  refine Surface.finite_quotient (hW.isOpen_comap (subtypeMap _) fun x => derived_le hW₀ 1 x.2)
    ((K.isBasis.equiv : T →ₜ* Multiplicative (Fin K.rank → ℤ_[p])).comp
      (τ.comp (Profinite.restrict (subtypeMap _) fun _ hx => hx))) h₀.surjective fun s hs => ?_
  exact ⟨_, (hl ⟨_, (h.scalar_eq_one_iff _).1 (K.isBasis.equiv.map_eq_one_iff.1 hs)⟩ s rfl).symm⟩

theorem exists_action [T2Space E₀] (f : E →ₜ* E₀) (hf : Surjective f) {U : Subgroup E₀}
    (hW : ∀ w, w ∈ W ↔ f w ∈ U) {K : Crowell p (Layer U)} {τ : W →ₜ* Layer U}
    {q : derived W 1 →ₜ* Multiplicative K.module} (h : K.IsAlexanderMap τ q)
    (hτ : ∀ w, τ w = Layer.mk U ⟨f w, (hW w).1 w.2⟩) :
    ∃ A : K.Action (Layer.act U),
      (∀ (u : U) v, A.rep ⟨u, Subgroup.le_normalizer u.2⟩ v = Iwasawa.of p (Layer.mk U u) • v) ∧
      ∀ (y : E) (hy : f y ∈ Subgroup.normalizer (U : Set E₀)) x x', x'.1 = y * x.1 * y⁻¹ →
        (q x').toAdd = A.rep ⟨_, hy⟩ (q x).toAdd := by
  set N := Subgroup.normalizer (U : Set E₀)
  have hN {y : E} (hy : f y ∈ N) (w) (hw : w ∈ W) : y * w * y⁻¹ ∈ W := by
    simpa [hW] using (hy _).1 ((hW w).1 hw)
  have key (e : N) : ∃ l : Module.End ℤ_[p] K.module,
      (∀ (a : Iwasawa p (Layer U)) v, l (a • v) = Iwasawa.map p (Layer.act U e) a • l v) ∧
      ∀ y, f y = e → ∀ x x', x'.1 = y * x.1 * y⁻¹ → (q x').toAdd = l (q x).toAdd := by
    obtain ⟨e, he⟩ := e
    obtain ⟨z, rfl⟩ := hf e
    obtain ⟨l, -, hs, hl⟩ := h.exists_linearMap h (conjMap z) (hN he) (Layer.act U ⟨_, he⟩)
      fun w => by simp [hτ]
    refine ⟨l, hs, fun y hy x x' hx => ?_⟩
    have h₁ : f (y * z⁻¹) = 1 := by simp [hy]
    let w : W := ⟨y * z⁻¹, (hW _).2 (h₁ ▸ U.one_mem)⟩
    have hw : τ w = 1 := (hτ w).trans ((congrArg _ (Subtype.ext h₁)).trans (map_one (Layer.mk U)))
    rw [h.conj w ⟨_, conj_mem_derived (hN he) x.2⟩ x' (by simp [hx, w, mul_assoc]), hw, map_one,
      one_smul]
    exact hl _ _ rfl
  choose r hs hr using key
  have hr' {y : E} (hy : f y ∈ N) (x : derived W 1) :=
    hr ⟨_, hy⟩ y rfl x ⟨_, conj_mem_derived (hN hy) x.2⟩ rfl
  have hf' := hf.restrictPreimage (N : Set E₀)
  refine ⟨⟨⟨⟨r, LinearMap.ext fun v => ?_⟩, fun ⟨a, ha⟩ ⟨b, hb⟩ => LinearMap.ext fun v => ?_⟩, hs,
    fun v => ?_⟩, fun ⟨u, hu⟩ v => ?_, fun y hy => hr _ y rfl⟩ <;>
    obtain ⟨x, rfl⟩ := h.exists_toAdd_eq v
  · exact (hr 1 1 (map_one f) x x (by simp)).symm
  · obtain ⟨y, rfl⟩ := hf a
    obtain ⟨z, rfl⟩ := hf b
    change r _ _ = r _ (r _ _)
    rw [← hr' hb, ← hr' ha]
    exact (hr _ (y * z) (map_mul f y z) _ _ (by simp [mul_assoc])).symm
  · refine ((f.continuous.isClosedMap.restrictPreimage (N : Set E₀)).isQuotientMap
      f.continuous.restrictPreimage hf').continuous_iff.2 ?_
    refine Continuous.congr ?_ fun y => hr' y.2 x
    exact continuous_toAdd.comp (q.continuous.comp (Continuous.subtype_mk (by fun_prop) _))
  · obtain ⟨w, rfl⟩ := hf u
    exact (hr' _ x).symm.trans ((h.conj ⟨w, (hW w).2 hu⟩ x _ rfl).trans (by rw [hτ]))

end Crowell.IsAlexanderMap

end MainClauses.AnabelianReciprocity.Tower
