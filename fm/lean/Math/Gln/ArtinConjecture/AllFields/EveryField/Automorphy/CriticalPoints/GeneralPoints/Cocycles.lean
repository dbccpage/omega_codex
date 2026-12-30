import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Crystalline
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.DeformationProblems
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.Pn
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk Filter
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {G F C ν : Type} [Group G] [TopologicalSpace G] [NontriviallyNormedField F] [NormedField C] [NormedAlgebra F C] [IsUltrametricDist C]
  [Fintype ν] [DecidableEq ν]

def continuousCharacterCocycles (χ : G → F) : Submodule F (G → F) where
  carrier := {c | Continuous c ∧ ∀ a b, c (a * b) = c a + χ a * c b}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' h k := ⟨h.1.add k.1, fun a b => by simp only [Pi.add_apply, h.2, k.2]; ring⟩
  smul_mem' t _ h := ⟨h.1.const_smul t, fun a b => by simp only [Pi.smul_apply, smul_eq_mul, h.2]; ring⟩

section
variable {s : Set G} (gen : RankInduction₂.Rep.Gens p s)
include gen

theorem gens_zero {M : Type} [AddCommGroup M] {u : G → M} (c : IsLocallyConstant u) (t : ∀ g, p • u g = 0) (z : ∀ g ∈ s, u g = 0)
    (m : ∀ g h, u (g * h) = u g + u h) (g) : u g = 0 := by
  have k {V : Type} [AddCommGroup V] (_ : Module (ZMod p) V) (u : G → V) (c : IsLocallyConstant u) (z : ∀ g ∈ s, u g = 0) (m : ∀ g h, u (g * h) = u g + u h) : u g = 0 :=
    (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun l => gen (l ∘ u) (by simp [m]) (c.comp l).continuous (fun g a => by simp [z g a]) g
  exact congrArg Subtype.val (k (V := (nsmulAddMonoidHom p : M →+ M).ker) (AddCommGroup.zmodModule fun x => Subtype.ext x.2) (fun g => ⟨u g, t g⟩)
    (.desc _ Subtype.val c Subtype.val_injective) (fun g a => Subtype.ext (z g a)) fun g h => Subtype.ext (m g h))

variable [CompactSpace G] (hp : ‖(p : F)‖ < 1) {χ : G → F} (sm : ∀ g, ‖χ g - 1‖ < 1)
include hp sm

theorem cocycle_mem_of_generators (W : Submodule F C) [IsClosed (W : Set C)] {b : G → C} (c : Continuous b) (m : ∀ g h, b (g * h) = b g + χ g • b h) (z : ∀ g ∈ s, b g ∈ W) (g) : b g ∈ W := by
  obtain ⟨a, -, mx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (f := fun g => ‖W.mkQ (b g)‖) (W.continuous_mkQ.comp c).norm.continuousOn
  by_contra no
  have pos : 0 < ‖W.mkQ (b a)‖ := (norm_pos_iff.2 (by simpa)).trans_le (mx (Set.mem_univ g))
  let N := W.toAddSubgroup ⊔ (IsUltrametricDist.ball_openAddSubgroup C pos).toAddSubgroup
  have mem (x) : x ∈ N ↔ ‖W.mkQ x‖ < ‖W.mkQ (b a)‖ := by
    refine AddSubgroup.mem_sup.trans ⟨?_, fun h => ?_⟩
    · rintro ⟨w, hw, y, hy, rfl⟩
      rw [map_add, show W.mkQ w = 0 by simpa using hw, zero_add]
      exact (Submodule.Quotient.norm_mk_le W y).trans_lt (mem_ball_zero_iff.1 hy)
    · obtain ⟨y, e, l⟩ := Submodule.Quotient.norm_mk_lt (W.mkQ x) (sub_pos.2 h)
      exact ⟨x - y, (Submodule.Quotient.eq W).1 e.symm, y, mem_ball_zero_iff.2 (by linarith), sub_add_cancel ..⟩
  have k {t : F} (l : ‖t‖ < 1) (g) : t • b g ∈ N := by
    rw [mem, map_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_left (mx (Set.mem_univ g)) (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left pos l)
  have := QuotientAddGroup.discreteTopology (N := N) (AddSubgroup.isOpen_mono le_sup_right (OpenAddSubgroup.isOpen _))
  refine lt_irrefl _ ((mem _).1 ((QuotientAddGroup.eq_zero_iff _).1 (gens_zero gen (u := fun g => (b g : C ⧸ N))
    ((@IsLocallyConstant.iff_continuous _ _ _ (_) this _).2 (continuous_quot_mk.comp c)) (fun g => ?_)
    (fun g h => (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_sup_left (z g h))) (fun g h => ?_) a)))
  · exact (QuotientAddGroup.eq_zero_iff (p • b g)).2 (Nat.cast_smul_eq_nsmul F p (b g) ▸ k hp g)
  · rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_iff_sub_mem, m]
    simpa [sub_smul] using k (sm g) h

theorem exists_bounded_cocycle_forms_ne_zero [CompleteSpace F] [Finite s] {ι : Type} [Finite ι] {r : G → Matrix Unit Unit C} (hr : ∀ g, r g () () = algebraMap F C (χ g))
    (f : ι → cocycles r →ₗ[C] C) (ne : ∀ i, f i ≠ 0) :
    ∃ c ∈ continuousCharacterCocycles χ, (∀ g, ‖c g‖ ≤ 1) ∧ ∃ b : cocycles r, (∀ g, b.1 g () = algebraMap F C (c g)) ∧ ∀ i, f i b ≠ 0 := by
  obtain ⟨U, hU⟩ : ∃ U : continuousCharacterCocycles χ →ₗ[F] cocycles r, ∀ c g i, (U c).1 g i = algebraMap F C (c.1 g) :=
    ⟨⟨⟨fun c => ⟨fun g _ => algebraMap F C (c.1 g), continuous_pi fun _ => (continuous_algebraMap F C).comp c.2.1,
      fun g h => by ext ⟨⟩; simp [Matrix.mulVec, dotProduct, hr, c.2.2]⟩, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp [Algebra.smul_def]⟩, fun _ _ _ => rfl⟩
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun i => LinearMap.ker ((f i).restrictScalars F ∘ₗ U)) fun i top => ne i <| by
    ext b
    have z (c) : f i (U c) = 0 := top.ge (Submodule.mem_top (x := c))
    obtain ⟨W, _, sub⟩ : ∃ W : Submodule F C, FiniteDimensional F W ∧ (b.1 · ()) '' s ⊆ W := ⟨_, .span_of_finite F (Set.toFinite _), Submodule.subset_span⟩
    have := W.closed_of_finiteDimensional
    have co := (continuous_apply ()).comp b.2.1
    have mul (g h) : b.1 (g * h) () = b.1 g () + χ g • b.1 h () := by simp [b.2.2, Matrix.mulVec, dotProduct, hr, Algebra.smul_def]
    let w (g) : W := ⟨b.1 g (), cocycle_mem_of_generators gen hp sm W co mul (fun g m => sub ⟨g, m, rfl⟩) g⟩
    have e := Module.finBasis F W
    let c (k) : continuousCharacterCocycles χ := ⟨fun g => e.coord k (w g), (e.coord k).continuous_of_finiteDimensional.comp (co.subtype_mk _),
      fun g h => by simp [show w (g * h) = w g + χ g • w h from Subtype.ext (mul g h)]⟩
    have : b = ∑ k, (e k).1 • U (c k) := by
      ext g ⟨⟩
      refine (congrArg Subtype.val (e.sum_repr (w g))).symm.trans ?_
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, hU]
      exact Finset.sum_congr rfl fun k _ => (Algebra.smul_def ..).trans (mul_comm ..)
    exact (congrArg (f i) this).trans (by simp [z])
  obtain ⟨M, pos, bd⟩ := (isCompact_range c.2.1).isBounded.exists_pos_norm_le
  obtain ⟨t, t0, lt⟩ := NormedField.exists_norm_lt F (inv_pos.2 pos)
  refine ⟨_, (t • c).2, fun g => (norm_mul t _).trans_le ((mul_le_mul lt.le (bd _ ⟨g, rfl⟩) (norm_nonneg _) (by positivity)).trans inv_mul_le_one), U (t • c), fun g => hU .., fun i => ?_⟩
  rw [map_smul, LinearMap.map_smul_of_tower]
  exact smul_ne_zero (norm_pos_iff.1 t0) (hc i)
end

variable [NormedAlgebra (PadicAlgCl p) C] [CompleteSpace C] {K K' : PField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] K']

theorem exists_corner [HasQuad K] [CompleteSpace F] (p2 : p ≠ 2) {s : Set K.fixingSubgroup} [Finite s] (gen : RankInduction₂.Rep.Gens p s) (hp : ‖(p : F)‖ < 1)
    {V : MatRep K.fixingSubgroup ν C} {h} (o : IsOrd V h) {i l : ν} (ne : i ≠ l) (ext : ∀ j, h l ≤ h j ∧ h j ≤ h i)
    (χ : K.fixingSubgroup → F) (sm : ∀ g, ‖χ g - 1‖ < 1) (hr : ∀ g, V g i i / V g l l = algebraMap F C (χ g)) :
    ∃ c ∈ continuousCharacterCocycles χ, (∀ g, ‖c g‖ ≤ 1) ∧ ∀ᶠ x in cofinite, V2 (fun g => V g + .single i l (algebraMap F C (x * c g) * V g l l)) l (h i - h l) := by
  have : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact
  obtain ⟨f, a, f0, H⟩ := o.exists_v2 p2 ne ext
  obtain ⟨c, m, le, b, e, b0⟩ := exists_bounded_cocycle_forms_ne_zero gen hp sm (by exact hr) f f0
  refine ⟨c, m, le, ?_⟩
  filter_upwards [eventually_all.2 fun σ => ((mul_left_injective₀ (b0 σ)).comp (algebraMap F C).injective).tendsto_cofinite.eventually (eventually_cofinite_ne (a σ))] with x k
  simpa only [Submodule.coe_smul, Pi.smul_apply, e, smul_eq_mul, map_mul] using H (algebraMap F C x • b) fun σ => by rw [map_smul]; exact k σ

theorem nrm_eq (w : weil K) : nrm C w = algebraMap (PadicAlgCl p) C (algebraMap ℚ_[p] _ (((cyc w.1 : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ deg w.1)) := by
  rw [← algNorm_recip, Algebra.norm_eq_prod_embeddings]
  simp only [nrm, mono, Pi.one_apply, zpow_one]

theorem v2_conj {V : K.fixingSubgroup → Matrix ν ν C} {V' : K'.fixingSubgroup → Matrix ν ν C} {l k} (h : V2 V l k) (s : Weil p) {γ : Matrix ν ν C} (u : IsUnit γ)
    (H : ∀ w' : weil K', ∃ w : weil K, w'.1 * s = s * w.1 ∧ V' (weilToGalois w') * γ = γ * V (weilToGalois w) ∧ V' (weilToGalois w') l l = V (weilToGalois w) l l) : V2 V' l k := by
  obtain ⟨x, eq, ne⟩ := h
  refine ⟨fun i => ∑ j, γ i j • s • x j, fun w' i => ?_, fun w => ?_⟩
  · obtain ⟨w, a, b, c⟩ := H w'
    have n : nrm C w' = nrm C w := by
      rw [nrm_eq, nrm_eq, show cyc w'.1 = cyc w.1 by simpa [mul_comm (cyc s)] using congrArg cyc a, show deg w'.1 = deg w.1 by simpa [add_comm (deg s)] using congrArg deg a]
    have act (w : Weil p) (c : ν → C) (y : ν → Per p C) : w • ∑ j, c j • y j = ∑ j, c j • w • y j := by simp only [Finset.smul_sum, smul_comm w (_ : C)]
    have mul (M N : Matrix ν ν C) (y : ν → Per p C) : ∑ j, M i j • ∑ m, N j m • y m = ∑ m, (M * N) i m • y m := by
      simp only [Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, mul_smul]; exact Finset.sum_comm
    simp only [act, ← mul_smul w'.1, a, mul_smul s]
    rw [mul, b, ← mul, c, n, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← act, eq, smul_comm s, smul_comm]
  · by_contra! z
    obtain ⟨i, hi⟩ := ne (w * s)
    refine hi (congrFun (Matrix.mulVec_injective_of_isUnit u (a₁ := fun i => fontaineMap ((w * s) • x i)) (a₂ := 0) (funext fun i => ?_)) i)
    rw [Matrix.mulVec_zero]
    refine Eq.trans ?_ (z i)
    simp only [Finset.smul_sum, smul_comm w (_ : C), map_sum, map_smul, ← mul_smul w]
    rfl

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.Pn
