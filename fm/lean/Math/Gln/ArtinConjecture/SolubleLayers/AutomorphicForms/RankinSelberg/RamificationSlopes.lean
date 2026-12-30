import Gln.Functoriality.Statements.Assembly.LocalGlobal.Conductors
noncomputable section
namespace ArtinSoluble.X.A12.Slope
open LocalCorrespondence LocalCorrespondence.LF Matrix Module Filter
open WeilDeligneDictionary (closureAbs ramGroup ramFix Through IsCond Rst)
variable {x y : LF} {n f g : ℕ} {V : WD x n} {L : IntermediateField x.K x.Kb} {i : ℕ} {w : x.W} {v : Fin n → ℂ}

theorem one_lt_q (x : LF) : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem cond_eq (h : IsCond V f) : WeilDeligneDictionary.cond V = f :=
  IsLeast.csInf_eq ⟨h, fun _ k => h.1.elim fun L t => (Nat.cast_injective ((h.2 L t).symm.trans (k.2 L t))).le⟩

def ram (L : IntermediateField x.K x.Kb) (i : ℕ) : Set x.W := {w | deg w = 0 ∧ ∀ z ∈ L, ∀ ϖ ∈ L, closureAbs x z ≤ 1 → closureAbs x ϖ < 1 →
  (∀ u ∈ L, closureAbs x u < 1 → closureAbs x u ≤ closureAbs x ϖ) → closureAbs x (w.1.1 z - z) ≤ closureAbs x ϖ ^ (i + 1)}

def wt (L : IntermediateField x.K x.Kb) (i : ℕ) : ℚ := Nat.card (ramGroup L i) / Nat.card (ramGroup L 0)

def cd (S : Submodule ℂ (Fin n → ℂ)) : ℚ := n - finrank ℂ S

theorem codim_nonneg₂ (S : Submodule ℂ (Fin n → ℂ)) : 0 ≤ cd S := by simpa [cd] using S.finrank_le

theorem mem_inertiaInvariants_ker_monodromy : v ∈ V.inertiaInvariantsKerMonodromy ↔ (∀ w, deg w = 0 → V.ρ w *ᵥ v = v) ∧ V.N *ᵥ v = 0 := by
  simp only [WD.inertiaInvariantsKerMonodromy, WD.inv, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]

theorem mem_ram {σ : L ≃ₐ[x.K] L} (r : ∀ z : L, (σ z : x.Kb) = w.1.1 z) : w ∈ ram L i ↔ deg w = 0 ∧ σ ∈ ramGroup L i := by
  simp only [ram, ramGroup, Set.mem_setOf_eq, AddSubgroupClass.coe_sub, r, Subtype.forall]

theorem ram_anti : Antitone (ram L) := fun _ _ l _ h => ⟨h.1, fun z a ϖ b c d e =>
  (h.2 z a ϖ b c d e).trans (pow_le_pow_of_le_one (spectralNorm_nonneg _) d.le (by omega))⟩

theorem through (V : WD x n) : ∀ᶠ L : FiniteGaloisIntermediateField x.K x.Kb in atTop, Through V L := by
  obtain ⟨L, _, _, h⟩ := WeilDeligneDictionary.inertiaThroughFiniteExtension_holds x n V
  exact (eventually_ge_atTop (.mk L)).mono fun N le => ⟨inferInstance, inferInstance, fun w d k => h w d fun z m => k z (le m)⟩

section
variable [FiniteDimensional x.K L] [IsGalois x.K L]

variable (L) in
def res (w : x.W) : L ≃ₐ[x.K] L := w.1.1.restrictNormal L

theorem res_apply (w : x.W) (z : L) : (res L w z : x.Kb) = w.1.1 z := w.1.1.restrictNormal_commutes L z

theorem res_eq {u} : res L w = res L u ↔ ∀ z ∈ L, w.1.1 z = u.1.1 z := by simp only [AlgEquiv.ext_iff, Subtype.ext_iff, res_apply, Subtype.forall]

theorem mem_ramFix : v ∈ ramFix V L i ↔ ∀ w ∈ ram L i, V.ρ w *ᵥ v = v := by
  simp only [ramFix, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
  exact forall_congr' fun w => imp_congr_left ⟨fun ⟨d, _, m, r⟩ => (mem_ram r).2 ⟨d, m⟩, fun h => ⟨h.1, _, ((mem_ram (res_apply w)).1 h).2, res_apply w⟩⟩

theorem ram_zero : w ∈ ram L 0 ↔ deg w = 0 := ⟨And.left, fun d => by
  obtain ⟨M, N, G⟩ := WeilDeligneDictionary.kMod x L ‹_› ‹_›
  exact (mem_ram (res_apply w)).2 ⟨d, (WeilDeligneDictionary.RamificationLocalGlobal.ram_iff G 0 w _ d (res_apply w)).2 (WeilDeligneDictionary.EpsilonArtinConductor.ramificationGroupProperties_holds.zero _ _ G.lev _ ((WeilDeligneTheory.weil.ker M.pt _ (M.θ w).2).1.1 ((M.deg w).trans d)))⟩⟩

theorem image_ram : ramGroup L i = res L '' ram L i := by
  obtain ⟨M, N, G⟩ := WeilDeligneDictionary.kMod x L ‹_› ‹_›
  refine subset_antisymm (fun σ m => ?_) (Set.image_subset_iff.2 fun w h => ((mem_ram (res_apply w)).1 h).2)
  obtain ⟨w, d, r⟩ := WeilDeligneDictionary.RamificationGroupsAgree.surj G σ (WeilDeligneDictionary.RamificationLocalGlobal.mono i m)
  exact ⟨w, (mem_ram r).2 ⟨d, m⟩, AlgEquiv.ext fun z => Subtype.ext ((res_apply w z).trans (r z).symm)⟩

theorem ram_conj (h : w ∈ ram L i) (u : x.W) : u⁻¹ * w * u ∈ ram L i := ⟨by simpa [deg] using h.1, fun z a ϖ b c d e => by
  have eq : ∀ z, closureAbs x (u.1.1 z) = closureAbs x z := fun z => (spectralNorm_eq_of_equiv u.1.1 z).symm
  rw [← eq (_ - _)]; simpa using h.2 (u.1.1 z) (res_apply u ⟨z, a⟩ ▸ Subtype.prop _) ϖ b (by rwa [eq]) d e⟩

variable (L i) in
theorem card_pos : (0 : ℚ) < Nat.card (ramGroup L i) :=
  have : Nonempty (ramGroup L i) := ⟨1, fun z ϖ _ _ _ => by simpa [closureAbs, spectralNorm_zero] using pow_nonneg (spectralNorm_nonneg _) _⟩
  Nat.cast_pos.2 Nat.card_pos

variable (L i) in
theorem wt_pos : 0 < wt L i := div_pos (card_pos ..) (card_pos ..)
end

theorem formula (h : IsCond V f) (t : Through V L) :
    ∀ᶠ b in atTop, f = cd V.inertiaInvariantsKerMonodromy + ∑ i ∈ Finset.range b, wt L (i + 1) * cd (ramFix V L (i + 1)) := by
  have ⟨_, _, _⟩ := t
  obtain ⟨M, N, G⟩ := WeilDeligneDictionary.kMod x L t.1 t.2.1
  obtain ⟨b, top⟩ := WeilDeligneDictionary.ArtinConductorSum.fix_top G (WeilDeligneDictionary.kRam _ _ _ _ G) WeilDeligneDictionary.EpsilonArtinConductor.ramificationGroupProperties_holds t
  filter_upwards [eventually_ge_atTop b] with c le
  rw [← h.2 L t, WeilDeligneDictionary.artinCond, finsum_eq_sum_of_support_subset (s := .range (c + 1)), Finset.sum_range_succ', div_self (card_pos L 0).ne',
    (WeilDeligneDictionary.ArtinConductorSum.fix_zero G (WeilDeligneDictionary.kRam _ _ _ _ G) WeilDeligneDictionary.EpsilonArtinConductor.ramificationGroupProperties_holds V).antisymm (WeilDeligneDictionary.ArtinConductorSum.inv_le ..)]
  · simp only [cd, wt]; linarith
  · exact Function.support_subset_iff'.2 fun i m => by rw [top i (by simp at m; omega)]; simp

theorem abs_map (e : Ext x y) (z u : x.Kb) (k : ℕ) : closureAbs y (e.b z) ≤ closureAbs y (e.b u) ^ k ↔ closureAbs x z ≤ closureAbs x u ^ k := by
  have av : ∀ x : LF, ∃ a : AbsoluteValue x.Kb ℝ, ∀ z, spectralNorm x.K x.Kb z = a z := fun x =>
    let _ : NontriviallyNormedField x.K := Valued.toNontriviallyNormedField x.K (WithZero (Multiplicative ℤ))
    let _ := spectralNorm.normedField x.K x.Kb
    ⟨NormedField.toAbsoluteValue x.Kb, fun _ => rfl⟩
  obtain ⟨a, ha⟩ := av x
  obtain ⟨b, hb⟩ := av y
  simp only [closureAbs, ha, hb, ← map_pow]
  generalize u ^ k = u
  by_cases z0 : z = 0; simp [z0]
  by_cases u0 : u = 0; simp [u0]
  have h1 := LocalCorrespondence.ExtensionUniformizerNorm.fwd_le e (z := z / u)
  have h2 := LocalCorrespondence.ExtensionUniformizerNorm.fwd_lt e (z := u / z)
  simp only [ha, hb, map_div₀] at h1 h2
  rw [div_le_one (by simpa), div_le_one (by simpa)] at h1
  rw [div_lt_one (by simpa), div_lt_one (by simpa)] at h2
  exact ⟨le_imp_le_of_lt_imp_lt h2, h1⟩

theorem exists_field {k K A B : Type} [Field k] [Field K] [Field A] [Field B] [Algebra k K] [Algebra k A] [Algebra K B] [IsGalois k A]
    [FiniteDimensional k K] (b : A ≃+* B) (c : ∀ a, b (algebraMap k A a) = algebraMap K B (algebraMap k K a)) :
    ∀ᶠ L : FiniteGaloisIntermediateField k A in atTop, ∃ N : IntermediateField K B, FiniteDimensional K N ∧ IsGalois K N ∧ ∀ z, b z ∈ N ↔ z ∈ L.1 := by
  let _ := ((algebraMap K B).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K B := .of_algebraMap_eq' rfl
  let e : A ≃ₐ[k] B := .ofRingEquiv c
  let j := e.symm.toAlgHom.comp (IsScalarTower.toAlgHom k K B)
  have : FiniteDimensional k j.fieldRange := j.toLinearMap.finiteDimensional_range
  filter_upwards [eventually_ge_atTop (.mk (IntermediateField.normalClosure k j.fieldRange A))] with L le
  let N := (L.1.map e.toAlgHom).toSubfield.toIntermediateField (K := K) fun a => ⟨j a, le (j.fieldRange.le_normalClosure ⟨a, rfl⟩), e.apply_symm_apply _⟩
  let q : L.1 ≃ₐ[k] N := { IntermediateField.intermediateFieldMap e L.1 with }
  have := q.toLinearEquiv.finiteDimensional
  have := IsGalois.of_algEquiv q
  exact ⟨N, .right k K N, .tower_top_of_isGalois k K N, fun _ => b.injective.mem_set_image⟩

theorem card_image {A B C D : Type} {s : Set A} {t : Set B} {f : A → C} {g : B → D} (φ : A → B) (h : φ '' s = t)
    (e : ∀ a b, f a = f b ↔ g (φ a) = g (φ b)) : Nat.card (f '' s) = Nat.card (g '' t) := by
  rw [← h, Set.image_image, Set.image_eq_range, Set.image_eq_range]
  exact Nat.card_congr ((Setoid.quotientKerEquivRange _).symm.trans (.trans (Quotient.congrRight fun a b => e a b) (Setoid.quotientKerEquivRange _)))

theorem im_ex (e : Ext x y) : ∃ f : ℕ, y.q = x.q ^ f ∧ ∀ w' : y.W, ∃ w : x.W, e.Im w' w ∧ deg w = f * deg w' := by
  obtain ⟨M, M', le, -, -, -, H⟩ := LocalCorrespondence.exAll' x y e
  obtain ⟨W, f, -, h1, h2, -⟩ := WeilDeligneTheory.weil.sub M.pt M'.pt le
  refine ⟨f, by rw [← M'.q, ← M.q, h1], fun w => ⟨M.θ.symm ⟨_, (W.le (M'.θ w).2).1⟩, (H _ _).2 (by simp), ?_⟩⟩
  rw [← M.deg, ← M'.deg, MulEquiv.apply_symm_apply]; exact h2 _ (M'.θ w).2

theorem cond_res (e : Ext x y) (d : 0 < e.deg) (unr : ∀ w, deg w = 0 → ∃ w', e.Im w' w) {U : WD y n} (r : WD.IsRes e V U)
    (hV : IsCond V f) (hU : IsCond U g) : g = f := by
  obtain ⟨⟨L⟩, t, N, _, _, mem⟩ := ((through V).and (letI := e.f.toAlgebra; haveI : FiniteDimensional x.K y.K := finite_of_finrank_pos d;
    exists_field (k := x.K) (K := y.K) e.b e.comm)).exists
  obtain ⟨k, q, im⟩ := im_ex e
  have k0 : k ≠ 0 := fun h => (one_lt_q y).ne' (by simp [q, h])
  choose φ im dg using im
  have act : ∀ (w : y.W) z, w.1.1 (e.b z) = e.b ((φ w).1.1 z) := fun w z => (im w z).symm
  have d0 : ∀ w, deg (φ w) = 0 ↔ deg w = 0 := by simp [dg, k0]
  have onto : ∀ w, deg w = 0 → w ∈ Set.range φ := fun w d => (unr w d).imp fun u h => by
    have : (φ u).1.1 = w.1.1 := AlgEquiv.ext fun z => e.b.injective ((im u z).trans (h z).symm)
    obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
    exact M.θ.injective (Subtype.ext (AlgEquiv.ext fun z => M.ι.injective (by rw [M.eq, M.eq, this])))
  have le : ∀ z u, closureAbs y (e.b z) ≤ closureAbs y (e.b u) ↔ closureAbs x z ≤ closureAbs x u := fun z u => by simpa only [pow_one] using abs_map e z u 1
  have le1 : ∀ z, closureAbs y (e.b z) ≤ 1 ↔ closureAbs x z ≤ 1 := fun z => abs_map e z z 0
  have lt1 : ∀ z, closureAbs y (e.b z) < 1 ↔ closureAbs x z < 1 := fun z => by simpa [closureAbs, spectralNorm_one] using (le 1 z).not
  have rm : ∀ i, φ '' ram N i = ram L i := fun i => (congrArg _ (Set.ext fun w => by
    simp only [ram, Set.mem_preimage, Set.mem_setOf_eq, e.b.surjective.forall, mem, act, ← map_sub e.b, le, le1, lt1, abs_map, d0])).trans
      (Set.image_preimage_eq_of_subset fun w h => onto w h.1)
  have cr : ∀ i, Nat.card (ramGroup N i) = Nat.card (ramGroup L i) := fun i => by
    rw [image_ram, image_ram]
    exact card_image φ (rm i) fun a b => by simp only [res_eq, e.b.surjective.forall, mem, act, e.b.injective.eq_iff]
  obtain ⟨X, hN, hX⟩ := r
  have inj := mulVec_injective_iff_isUnit.2 X.isUnit
  have dim : ∀ {A B : Submodule ℂ (Fin n → ℂ)}, (∀ v, X.1 *ᵥ v ∈ A ↔ v ∈ B) → cd A = cd B := fun {A B} h => by
    obtain rfl : A.comap X.toLin.toLinearEquiv.toLinearMap = B := Submodule.ext h
    rw [cd, cd, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  have fx : ∀ i v, X.1 *ᵥ v ∈ ramFix U N i ↔ v ∈ ramFix V L i := fun i v => by
    rw [mem_ramFix, mem_ramFix, ← rm, Set.forall_mem_image]
    exact forall₂_congr fun w _ => by rw [mulVec_mulVec, hX _ _ (im w), ← mulVec_mulVec, inj.eq_iff]
  have iN : cd U.inertiaInvariantsKerMonodromy = cd V.inertiaInvariantsKerMonodromy := dim fun v => by
    rw [mem_inertiaInvariants_ker_monodromy, mem_inertiaInvariants_ker_monodromy]
    exact and_congr (by simpa only [mem_ramFix, ram_zero] using fx 0 v) (by rw [mulVec_mulVec, hN, ← mulVec_mulVec, inj.eq_iff' (mulVec_zero _)])
  obtain ⟨b, e1, e2⟩ := ((formula hV t).and (formula (L := N) hU ⟨‹_›, ‹_›, fun w d h => X.isUnit.mul_right_cancel (by
    rw [hX _ _ (im w), t.2.2 _ ((d0 w).2 d) fun z m => e.b.injective ((im w z).trans (h _ ((mem z).2 m))), one_mul, mul_one])⟩)).exists
  qify; simp only [e1, e2, iN, wt, cr, dim (fx _)]

end ArtinSoluble.X.A12.Slope
