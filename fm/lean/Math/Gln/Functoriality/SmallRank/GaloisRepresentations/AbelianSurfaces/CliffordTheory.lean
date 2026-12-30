import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.Imprimitivity
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystemTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CompatibleSystems
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TraceIdentity
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Module Matrix
open EllipticTateModule (IsComplexConjugation₄ IsQuadraticExtensionFld)
open EllipticTateModule.BigImagePersistence (max_smul nat_smul)
open scoped Classical Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace CliffordImprimitivity
variable {l n : ℕ} [Fact l.Prime] {r : Rep n (Ql l)} {N : Fld} {m m' : Ideal Zb → ℤ} {v : Fin n → Ql l}
def rh (h : IsContinuousFinitelyRamified ⊥ r) : G →* Matrix (Fin n) (Fin n) (Ql l) :=
  (Units.coeHom _).comp (MonoidHom.mk' r fun a b => h.hom a (Gal_bot a) b (Gal_bot b))

lemma wt_up (h : IsContinuousFinitelyRamified ⊥ r) (hw : IsPureOfWeight₅ 1 ⊥ r) (fd : FiniteDimensional ℚ N) : IsPureOfWeight₅ 1 N r := by
  obtain ⟨B, hB⟩ := h.fin
  obtain ⟨B', hB'⟩ := hw
  refine ⟨B ∪ B', fun P hP o φ hφ z hz ι => ?_⟩
  obtain ⟨ψ, hψ, e⟩ := AutomorphicRepresentationsGL.LB.frob_res bot_le h.hom (hB P hP fun p hp => o p (by simp [hp])) hφ
  rw [h.hom.inv (Gal_bot _), h.hom.inv (Gal_bot _), inv_pow, _root_.inv_inj] at e
  have q : EllipticTateModule.normOfPlaceUnder N P = EllipticTateModule.normOfPlaceUnder ⊥ P ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ ⊥ N P := by
    obtain ⟨f, -, hq⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ (bot_le : ⊥ ≤ N) P
    rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.relativeResidueDegree_eq_of_pow hq]; exact hq
  rw [e, Units.val_pow_eq_pow_val, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ ((IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic _)),
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, roots_multiset_prod_X_sub_C] at hz
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
  rw [map_pow, norm_pow, hB' P hP (fun p hp => o p (by simp [hp])) ψ hψ w hw ι, q, pow_one, pow_one, Nat.cast_pow,
    eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt (by positivity)]

lemma chr (h : IsContinuousFinitelyRamified ⊥ r) (ho : InertiaEigenvaluesOneOrCyclotomic ⊥ r) (hw : IsPureOfWeight₅ 1 N r) (v0 : v ≠ 0) (hv : IsCommonEigenvector₂ (rh h) (Gal N) v) :
    ∃ χ : G → (Ql l)ˣ, (∀ g ∈ Gal N, rh h g *ᵥ v = (χ g : Ql l) • v) ∧ IsHom (Gal N) χ ∧ IsContinuousFinitelyRamified N (WeilDeligneTheory.r1 χ) ∧
      InertiaEigenvaluesOneOrCyclotomic N (WeilDeligneTheory.r1 χ) ∧ IsPureOfWeight₅ 1 N (WeilDeligneTheory.r1 χ) := by
  have : ∀ g, ∃ a : (Ql l)ˣ, g ∈ Gal N → rh h g *ᵥ v = (a : Ql l) • v := fun g => by
    by_cases hg : g ∈ Gal N
    · obtain ⟨a, ha⟩ := hv g hg
      exact ⟨Units.mk0 a fun e => v0 (mv_inj _ g (by simpa [e] using ha)), fun _ => ha⟩
    · exact ⟨1, fun c => (hg c).elim⟩
  choose χ hχ using this
  have ij := smul_left_injective (Ql l) v0
  have hm : IsHom (Gal N) χ := fun a ha b hb => Units.ext (ij (by
    simp only [← hχ _ (mul_mem ha hb), ← mv, hχ b hb, mulVec_smul, hχ a ha, Units.val_mul, smul_smul, mul_comm]))
  have rt : ∀ g ∈ Gal N, ∀ z ∈ (WeilDeligneTheory.r1 χ g).val.charpoly.roots, z ∈ (r g).val.charpoly.roots := fun g hg z hz => by
    have e : (WeilDeligneTheory.r1 χ g).val.charpoly = X - C (χ g : Ql l) := by
      rw [charpoly, det_fin_one, charmatrix_apply_eq]; rfl
    rw [e, roots_X_sub_C, Multiset.mem_singleton] at hz
    rw [hz, mem_roots (charpoly_monic _).ne_zero, ← charpoly_toLin', ← End.hasEigenvalue_iff_isRoot_charpoly]
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 (hχ g hg), v0⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 v0
  obtain ⟨B, hB⟩ := h.fin
  obtain ⟨B', hB'⟩ := hw
  refine ⟨χ, hχ, hm, ⟨fun a ha b hb => Units.ext ?_, ?_, B, fun P hP o g hg => Units.ext ?_⟩,
    fun P hP hl g hg z hz => ho P hP hl g ⟨hg.1, Gal_bot g⟩ z (rt g hg.2 z hz),
    B', fun P hP o φ hφ z hz => hB' P hP o φ hφ z (rt φ hφ.1 z hz)⟩
  · simp [TensorProductLifting.dg, hm a ha b hb]
  · have c : Continuous fun A : Matrix (Fin n) (Fin n) (Ql l) => (diagonal fun _ : Fin 1 => (A *ᵥ v) j / v j) := by
      fun_prop
    refine (c.comp_continuousOn (h.cont.mono fun g _ => Gal_bot g)).congr fun g hg => ?_
    show diagonal _ = diagonal fun _ => (rh h g *ᵥ v) j / v j
    rw [hχ g hg, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hj]
  · have : (χ g : Ql l) = 1 := ij (by
      have := hB P hP o g ⟨hg.1, Gal_bot g⟩
      simp only [← hχ g hg.2]; show (r g).val *ᵥ v = _; simp [this])
    simp [TensorProductLifting.dg, this]

abbrev InertiaPlaceIndex (l : ℕ) (N : Fld) := {p : Ideal Zb × G // p.1.IsMaximal ∧ (l : Zb) ∈ p.1 ∧ p.2 ∈ Ine p.1 ⊓ Gal N}
def ev (l : ℕ) [Fact l.Prime] (N : Fld) (m : Ideal Zb → ℤ) (p : InertiaPlaceIndex l N) : Ql l := eps l p.1.2 ^ m p.1.1
def TypeEigenspace (h : IsContinuousFinitelyRamified ⊥ r) (N : Fld) (m : Ideal Zb → ℤ) : Submodule (Ql l) (Fin n → Ql l) :=
  ⨅ p : InertiaPlaceIndex l N, End.eigenspace (toLin' (rh h p.1.2)) (ev l N m p)
lemma mem_typeEigenspace_iff {h : IsContinuousFinitelyRamified ⊥ r} : v ∈ TypeEigenspace h N m ↔ ∀ p : InertiaPlaceIndex l N, rh h p.1.2 *ᵥ v = ev l N m p • v := by
  simp only [TypeEigenspace, Submodule.mem_iInf, End.mem_eigenspace_iff, toLin'_apply]
lemma mulVec_mem_typeEigenspace_conj {h : IsContinuousFinitelyRamified ⊥ r} (nm : (Gal N).Normal) (s : G) (hv : v ∈ TypeEigenspace h N m)
    (e : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → m (s⁻¹ • P) = m' P) : rh h s *ᵥ v ∈ TypeEigenspace h N m' :=
  mem_typeEigenspace_iff.2 fun ⟨⟨P, g⟩, a, b, c, d⟩ => by
    have := mem_typeEigenspace_iff.1 hv ⟨⟨s⁻¹ • P, s⁻¹ * g * s⟩, max_smul a _, nat_smul b _,
      by simpa using EllipticTateModule.BigImagePersistence.conj_mem_inertia_smul₉ s⁻¹ c, nm.conj_mem' g d s⟩
    simp only [ev, DworkFamily.M.MonodromyTraceIdentity.eps_conj, e P a b] at this ⊢
    rw [mv_conj, this, mulVec_smul]
lemma mem_typeEigenspace_iff_hasInertiaType {h : IsContinuousFinitelyRamified ⊥ r} {χ : G → (Ql l)ˣ} (v0 : v ≠ 0) (hχ : ∀ g ∈ Gal N, rh h g *ᵥ v = (χ g : Ql l) • v) :
    v ∈ TypeEigenspace h N m ↔ HasInertiaType N χ m := mem_typeEigenspace_iff.trans
  ⟨fun H P a b g c => smul_left_injective _ v0 ((hχ g c.2).symm.trans (H ⟨⟨P, g⟩, a, b, c⟩)),
    fun H ⟨⟨P, g⟩, a, b, c⟩ => by rw [hχ g c.2, H P a b g c]; rfl⟩

def ScalesTypeBySign (l : ℕ) (m : Ideal Zb → ℤ) (s : G) (e : ℤ) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → 2 * m (s • P) - 1 = e * (2 * m P - 1)
omit [Fact l.Prime] in
lemma ScalesTypeBySign.mul {s t e f} (a : ScalesTypeBySign l m s e) (b : ScalesTypeBySign l m t f) : ScalesTypeBySign l m (s * t) (e * f) := fun P p q => by
  rw [mul_smul, a _ (max_smul p t) (nat_smul q t), b P p q, mul_assoc]
def TypeSignSubgroup (l : ℕ) (m : Ideal Zb → ℤ) (E : Subgroup ℤˣ) : Subgroup G where
  carrier := {s | ∃ e ∈ E, ScalesTypeBySign l m s e}
  one_mem' := ⟨1, one_mem _, fun P _ _ => by simp⟩
  mul_mem' := fun ⟨e, a, b⟩ ⟨f, c, d⟩ => ⟨e * f, mul_mem a c, b.mul d⟩
  inv_mem' := fun {s} ⟨e, a, b⟩ => ⟨e, a, fun P p q => by
    have := b _ (max_smul p s⁻¹) (nat_smul q s⁻¹)
    rw [smul_inv_smul] at this
    rw [this, ← mul_assoc, Int.units_coe_mul_self, one_mul]⟩
omit [Fact l.Prime] in
lemma mem_S {s} : s ∈ TypeSignSubgroup l m ⊥ ↔ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → m (s • P) = m P :=
  ⟨fun ⟨e, a, b⟩ P p q => by have := b P p q; rw [Subgroup.mem_bot.1 a] at this; simp at this; omega,
    fun H => ⟨1, one_mem _, fun P p q => by simp [H P p q]⟩⟩

lemma fields (fd : FiniteDimensional ℚ N) (hN : Gal N ≤ TypeSignSubgroup l m ⊥)
    (hc : ∀ c, IsComplexConjugation₄ c → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → m P + m (c • P) = (1 : ℕ)) :
    ∃ (k : Fld) (e : ℕ), Gal k = TypeSignSubgroup l m ⊥ ∧ IsCMSubfield₂ k ∧ 0 < e ∧ (e = 1 → IsQuadraticExtensionFld ⊥ k) ∧ ∃ σ : Fin (2 * e) → G,
      ∀ g, ∃! i, (σ i)⁻¹ * g ∈ Gal k := by
  have le : TypeSignSubgroup l m ⊥ ≤ TypeSignSubgroup l m ⊤ := fun s ⟨e, _, b⟩ => ⟨e, trivial, b⟩
  obtain ⟨k, fk, ek⟩ := TotallyRealModularity.SLTwoPerfect.fix _ hN
  obtain ⟨F, fF, eF⟩ := TotallyRealModularity.SLTwoPerfect.fix _ (hN.trans le)
  have c1 : ∀ c, IsComplexConjugation₄ c → c ∈ Gal F := fun c h => eF ▸ ⟨-1, trivial, fun P p q => by have := hc c h P p q; simp; omega⟩
  have c2 : ∀ c, IsComplexConjugation₄ c → c ∉ Gal k := fun c h a => by
    obtain ⟨P, p, q⟩ := exists_over (Fact.out : l.Prime)
    have := hc c h P p q
    have := mem_S.1 (ek ▸ a) P p q
    omega
  obtain ⟨c, cx⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have Q : IsQuadraticExtensionFld F k := ⟨TotallyRealModularity.SLTwoPerfect.gal_le (by rw [ek, eF]; exact le), fk, by
    rw [ek, eF]
    rintro g ⟨e, -, a⟩ h ⟨f, -, b⟩ p q
    obtain rfl := (Int.units_eq_one_or e).resolve_left fun c => p ⟨e, c ▸ one_mem _, a⟩
    obtain rfl := (Int.units_eq_one_or f).resolve_left fun c => q ⟨f, c ▸ one_mem _, b⟩
    exact ⟨1, one_mem _, by simpa using a.mul b⟩, c, c1 c cx, c2 c cx⟩
  have : Finite (G ⧸ Gal k) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal k)
  have ix := Subgroup.relIndex_mul_index (Gal_anti Q.le)
  have := nf F
  rw [TotallyRealModularity.StableLatticeIwasawa.relIndex_gal_eq_two Q] at ix
  have i0 := (Gal k).index_ne_zero_of_finite
  let q := Finite.equivFinOfCardEq (α := G ⧸ Gal k) ix.symm
  refine ⟨k, _, ek, ⟨F, TotallyRealModularity.SLTwoPerfect.tr_of fF c1, Q, c2⟩, by omega, fun e => ?_, fun i => (q.symm i).out, fun g => ?_⟩
  · have t : ∀ g, g ∈ Gal F := fun g => Subgroup.index_eq_one.1 e ▸ trivial
    exact ⟨bot_le, fk, fun g _ h _ => Q.two g (t g) h (t h), c, Gal_bot c, c2 c cx⟩
  · simp only [← QuotientGroup.eq, QuotientGroup.out_eq', Equiv.symm_apply_eq]
    exact existsUnique_eq
end CliffordImprimitivity
open CliffordImprimitivity
theorem clf (hW : T.CharacterTypesAndWeights) (hF : T.UnramifiedAtLFiniteOrder) : T.CliffordInducedFromType := by
  intro l n _ r hn h hi ho hw ⟨N₀, χ, _, f0, hχ, hp⟩
  let N := IntermediateField.normalClosure ℚ N₀ Qb
  have fd : FiniteDimensional ℚ N := inferInstance
  have nm : (Gal N).Normal := (InfiniteGalois.normal_iff_isGalois N).2 inferInstance
  have le : Gal N ≤ Gal N₀ := Gal_anti (IntermediateField.le_normalClosure N₀)
  have ir : IsIrreducibleMatrixRep (rh h) := fun U hU => hi U fun g _ => hU g trivial
  have wt := wt_up h hw fd
  obtain ⟨v, v0, hv⟩ := eig (rh h) hn (Gal N) (fun i => (Units.coeHom _).comp
    (MonoidHom.mk' (fun g => χ i g) fun a b => (hχ i).1 a (le a.2) b (le b.2))) fun g => by
      show (r g).val.trace = ∑ i, (χ i g : Ql l)
      rw [trace_eq_sum_roots_charpoly, hp g (le g.2), Finset.prod_eq_multiset_prod,
        ← Function.comp_def (fun a => X - C a) (fun i => (χ i g : Ql l)), ← Multiset.map_map, roots_multiset_prod_X_sub_C]; rfl
  obtain ⟨ψ, e0, h0, r0, o0, w0⟩ := chr h ho wt v0 hv
  obtain ⟨m, tm, m01⟩ := (hF l N ψ fd).2.2.2 h0 o0
  have vm := (mem_typeEigenspace_iff_hasInertiaType v0 e0).2 tm
  have hc := hW l N ψ m 1 fd r0 tm w0
  have hN : Gal N ≤ TypeSignSubgroup l m ⊥ := fun g hg => mem_S.2 ((hF l N ψ fd).2.2.1 h0 m tm g hg)
  obtain ⟨k, e, ek, cm, ep, eq, σ, hσ⟩ := fields fd hN hc
  let Y := {w | w ∈ TypeEigenspace h N m ∧ IsCommonEigenvector₂ (rh h) (Gal N) w}
  obtain ⟨b, bY, sp, li⟩ := Submodule.exists_fun_fin_finrank_span_eq (Ql l) Y
  have np : 0 < finrank (Ql l) (Submodule.span (Ql l) Y) :=
    finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, Submodule.subset_span ⟨vm, hv⟩⟩, by simpa using v0⟩
  generalize finrank (Ql l) (Submodule.span (Ql l) Y) = n' at b bY sp li np
  let B := (of b)ᵀ
  have hB : Function.Injective B.mulVec := mulVec_injective_iff.2 li
  have rg : LinearMap.range B.mulVecLin = Submodule.span (Ql l) Y := (range_mulVecLin B).trans sp
  obtain ⟨L, r', LB, hr, hm⟩ := sub (rh h) (Gal k) B hB (by
    rw [rg]
    exact fun s hs w hw => (Submodule.span_le (p := (Submodule.span (Ql l) Y).comap (toLin' (rh h s)))).2
      (fun y hy => Submodule.subset_span ⟨mulVec_mem_typeEigenspace_conj nm s hy.1 (mem_S.1 (ek ▸ inv_mem hs)), ev_conj _ nm hy.2 s⟩) hw)
  have inj : Function.Injective fun i => ev l N fun P => m ((σ i)⁻¹ • P) := fun i j E => by
    have x0 : rh h (σ i) *ᵥ v ≠ 0 := fun c => v0 (mv_inj _ _ c)
    obtain ⟨θ, e1, -⟩ := chr h ho wt x0 (ev_conj _ nm hv _)
    have a := mulVec_mem_typeEigenspace_conj nm (σ i) vm fun _ _ _ => rfl
    have u := (hF l N θ fd).2.1 _ _ ((mem_typeEigenspace_iff_hasInertiaType x0 e1).1 a)
      ((mem_typeEigenspace_iff_hasInertiaType (m := fun P => m ((σ j)⁻¹ • P)) x0 e1).1 (mem_typeEigenspace_iff.2 fun p => (mem_typeEigenspace_iff.1 a p).trans (congrArg (· • _) (congrFun E p))))
    refine (hσ (σ i)).unique (by simp) (ek ▸ mem_S.2 fun P p q => ?_)
    rw [mul_smul, ← u _ (max_smul p _) (nat_smul q _), inv_smul_smul]
  obtain ⟨dm, tr, irr⟩ := ind (rh h) ir (Gal k) σ hσ B (fun g => (r' g).val) (fun s hs => (hr s hs).2) hB np
    (fun i => TypeEigenspace h N fun P => m ((σ i)⁻¹ • P))
    (((End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun p : InertiaPlaceIndex l N => toLin' (rh h p.1.2)) fun p q φ =>
      End.mapsTo_maxGenEigenspace_of_comm (comm _ ir nm v0 hv q.2.2.2.2 p.2.2.2.2) φ).comp inj).mono
      fun i => iInf_mono fun p => End.eigenspace_le_maxGenEigenspace)
    fun i x => mulVec_mem_typeEigenspace_conj nm _ (Submodule.span_le.2 (fun y (hy : y ∈ Y) => hy.1) (rg.le ⟨x, rfl⟩)) fun _ _ _ => rfl
  choose θ t1 t2 t3 t4 using fun j => chr h ho wt (li.ne_zero j) (bY j).2
  obtain ⟨S, hS⟩ := h.fin
  have kN : Gal N ≤ Gal k := ek ▸ hN
  refine ⟨k, N, n', r', m, θ, cm, by nlinarith, fun E => eq (by nlinarith), fun E => ?_,
    ⟨hm, ?_, S, fun P p o g hg => Units.ext ?_⟩, irr, ⟨_, σ, fun i => Gal_bot _, fun g _ => hσ g, fun g _ => tr g⟩,
    fun P p q => ⟨m01 P, fun g hg => mem_S.1 (ek ▸ hg) P p q, fun c cc => hc c cc P p q⟩, TotallyRealModularity.SLTwoPerfect.gal_le kN, fd,
    fun j => ⟨t3 j, (mem_typeEigenspace_iff_hasInertiaType (li.ne_zero j) (t1 j)).1 (bY j).1⟩, fun g hg => ?_⟩
  · have : 2 ≤ e := by have := mt eq E; omega
    nlinarith
  · have c : Continuous fun A : Matrix (Fin n) (Fin n) (Ql l) => L * A * B := by fun_prop
    exact (c.comp_continuousOn (h.cont.mono fun g _ => Gal_bot g)).congr fun g hg => (hr g hg).1
  · rw [(hr g hg.2).1, show rh h g = 1 from congrArg Units.val (hS P p o g ⟨hg.1, Gal_bot g⟩), Matrix.mul_one, LB]; rfl
  · have : rh h g * B = B * diagonal fun j => (θ j g : Ql l) := by
      ext a j; rw [mul_diagonal, mul_comm]; exact congrFun (t1 j g hg) a
    rw [(hr g (kN hg)).1, Matrix.mul_assoc, this, ← Matrix.mul_assoc, LB, Matrix.one_mul]
end AbelianSurfaceModularity
