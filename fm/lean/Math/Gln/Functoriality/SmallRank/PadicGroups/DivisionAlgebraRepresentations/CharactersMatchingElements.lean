import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.InducedRepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.FixedVectorsLocalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.QuasiCharacterParameters
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

theorem trace_semi {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [FiniteDimensional ℂ V] (s : ℂ ≃+* ℂ) (e : V ≃+ V') (he : ∀ (z : ℂ) y, e (z • y) = s z • e y)
    (T : Module.End ℂ V) : FiniteDimensional ℂ V' ∧ ∃ T' : Module.End ℂ V',
      LinearMap.trace ℂ _ T' = s (LinearMap.trace ℂ _ T) ∧ ∀ y, T' (e y) = e (T y) := by
  let b := Module.finBasis ℂ V
  have h' : ∀ (z : ℂ) y, e.symm (z • y) = s.symm z • e.symm y := fun z y => e.injective (by simp [he])
  let b' : Module.Basis _ ℂ V' := .ofEquivFun
    { toFun := fun y i => s (b.repr (e.symm y) i)
      map_add' := fun x y => by ext; simp
      map_smul' := fun z y => by ext; simp [h']
      invFun := fun c => e (b.equivFun.symm fun i => s.symm (c i))
      left_inv := fun y => by simp
      right_inv := fun c => by ext; simp [Finsupp.single_apply] }
  have r : ∀ y i, b'.repr (e y) i = s (b.repr y i) := fun y i => by simp [b']
  have r' : ∀ i, b' i = e (b i) := fun i => b'.ext_elem fun j => by
    rw [r]; simp [Finsupp.single_apply, apply_ite s]
  let T' : Module.End ℂ V' :=
    { toFun := fun y => e (T (e.symm y))
      map_add' := by simp
      map_smul' := fun z y => by simp [h', he] }
  refine ⟨Module.Finite.of_basis b', T', ?_, fun y => by simp [T']⟩
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b']
  simp [Matrix.trace, LinearMap.toMatrix_apply, r', T', r]

section
variable {H H' : Type} [Group H] [TopologicalSpace H] [Group H'] [TopologicalSpace H']
theorem HasChar.tr {σ : Rp H} {σ' : Rp H'} (Φ : H ≃ₜ* H') (s : ℂ ≃+* ℂ) (e : σ.Y ≃+ σ'.Y)
    (he : ∀ (z : ℂ) y, e (z • y) = s z • e y) (h1 : ∀ᶠ k in 𝓝 1, ∀ y, σ'.π (Φ k) (e y) = e (σ.π k y))
    {g g' c a} (h2 : ∀ y, σ'.π g' (e y) = c • e (σ.π g y)) (h : HasChar σ g a) :
    HasChar σ' g' (c * s a) := by
  obtain ⟨N, hN, h⟩ := h
  have := Filter.inter_mem hN h1
  rw [← map_one Φ.symm] at this
  refine ⟨Φ.symm ⁻¹' _, Φ.symm.continuous.continuousAt.preimage_mem_nhds this, fun J o c' le => ?_⟩
  let J₀ : Subgroup H := J.comap Φ.toMulEquiv.toMonoidHom
  have m : ∀ k ∈ J₀, k ∈ N ∧ ∀ y, σ'.π (Φ k) (e y) = e (σ.π k y) := fun k hk => by
    have := le hk
    rwa [Set.mem_preimage, show Φ.symm (Φ.toMulEquiv.toMonoidHom k) = k from Φ.symm_apply_apply k] at this
  have m' : ∀ k ∈ J, Φ.symm k ∈ J₀ := fun k hk => show Φ (Φ.symm k) ∈ J by rwa [Φ.apply_symm_apply]
  obtain ⟨fd, T, t1, t2⟩ := h J₀ (o.preimage Φ.continuous) (Φ.toHomeomorph.isCompact_preimage.2 c')
    fun k hk => (m k hk).1
  let e₀ : Representation.invariants (σ.π.comp J₀.subtype) ≃+
      Representation.invariants (σ'.π.comp J.subtype) :=
    { toFun := fun y => ⟨e y, fun k => by
        have := (m _ (m' k k.2)).2 y
        rw [Φ.apply_symm_apply] at this
        exact this.trans (congrArg e (y.2 ⟨_, m' k k.2⟩))⟩
      invFun := fun y => ⟨e.symm y, fun k => e.injective (by
        refine ((m k k.2).2 _).symm.trans ?_
        rw [e.apply_symm_apply]; exact y.2 ⟨Φ k, k.2⟩)⟩
      left_inv := fun y => by simp
      right_inv := fun y => by simp
      map_add' := fun x y => Subtype.ext (e.map_add _ _) }
  obtain ⟨fd', T', u1, u2⟩ := trace_semi s e₀ (fun z y => Subtype.ext (he z y)) T
  refine ⟨fd', c • T', by rw [map_smul, u1, t1, smul_eq_mul], fun x => ?_⟩
  obtain ⟨x, rfl⟩ := e₀.surjective x
  rw [LinearMap.smul_apply, u2]
  change c • e (T x) - σ'.π g' (e x) ∈ _
  rw [h2, ← smul_sub, ← map_sub]
  refine Submodule.smul_mem _ _ ?_
  have := t2 x
  generalize (T x : σ.Y) - σ.π g x = z at this
  induction this using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, hk, y, rfl⟩ := hz
    exact Submodule.subset_span ⟨Φ k, hk, e y, by rw [map_sub, (m k hk).2]⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b _ hb => rw [he]; exact Submodule.smul_mem _ _ hb

theorem inv_disj [IsTopologicalGroup H] {σ : Rp H} (sm : SymplecticTransfer.Smooth σ.π) (J : Subgroup H)
    (hJ : IsCompact (J : Set H)) {x : σ.Y} (h1 : ∀ k ∈ J, σ.π k x = x)
    (h2 : x ∈ Submodule.span ℂ {z | ∃ k ∈ J, ∃ y, z = σ.π k y - y}) : x = 0 := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  obtain ⟨m, f, z, e⟩ := Submodule.mem_span_set'.1 h2
  choose k hk y hy using fun i => (z i).2
  let U : Subgroup J :=
    { carrier := {k | ∀ i, σ.π k (y i) = y i}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb i => by simp [hb i, ha i]
      inv_mem' := fun {a} ha i => by
        conv_lhs => rw [← ha i]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  have ho : IsOpen (U : Set J) := by
    have : (U : Set J) = ⋂ i, Subtype.val ⁻¹' {k | σ.π k (y i) = y i} := by ext; simp [U]
    rw [this]; exact isOpen_iInter_of_finite fun i => (sm _).preimage continuous_subtype_val
  have := U.quotient_finite_of_isOpen ho
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let _ := Fintype.ofFinite (J ⧸ U.normalCore)
  let A : Module.End ℂ σ.Y := ∑ c : J ⧸ U.normalCore, σ.π c.out
  have a1 : A x = (Fintype.card (J ⧸ U.normalCore) : ℂ) • x := by
    simp [A, LinearMap.sum_apply, h1, Nat.cast_smul_eq_nsmul]
  have a2 : ∀ i, A (z i) = 0 := fun i => by
    rw [hy, map_sub, sub_eq_zero]
    simp only [A, LinearMap.sum_apply]
    rw [← Equiv.sum_comp (Equiv.mulRight ((⟨k i, hk i⟩ : J) : J ⧸ U.normalCore)) fun c => σ.π c.out (y i)]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.normalCore (c.out * ⟨k i, hk i⟩)
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at hu
    simp [hu, U.normalCore_le u.2 i]
  rw [← e, map_sum] at a1
  simpa [a2, e] using a1.symm

theorem HasChar.uniq {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {σ : Rp (AutomorphicComparison.GLv (Fin n) v)}
    (sm : SymplecticTransfer.Smooth σ.π) {g a b} (h : HasChar σ g a) (h' : HasChar σ g b) : a = b := by
  obtain ⟨N, hN, h⟩ := h
  obtain ⟨N', hN', h'⟩ := h'
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (Filter.inter_mem hN hN')
  obtain ⟨-, T, rfl, t⟩ := h _ (SymplecticTransfer.principalCongruenceSubgroupGL_open m) (SymplecticTransfer.principalCongruenceSubgroupGL_compact m) fun k hk => (hm k hk).1
  obtain ⟨-, T', rfl, t'⟩ := h' _ (SymplecticTransfer.principalCongruenceSubgroupGL_open m) (SymplecticTransfer.principalCongruenceSubgroupGL_compact m) fun k hk => (hm k hk).2
  congr 1
  ext x
  exact sub_eq_zero.1 (inv_disj sm _ (SymplecticTransfer.principalCongruenceSubgroupGL_compact m) (fun k hk => (T x - T' x).2 ⟨k, hk⟩)
    (by simpa using sub_mem (t x) (t' x)))

theorem ex_cc {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {σ : Rp (AutomorphicComparison.GLv (Fin n) v)}
    (G : σ.Good) {g a} (h : HasChar σ g a) : ∃ ω, AutomorphicRepresentationsGL.IsLocalCentralCharacter σ ω := by
  obtain ⟨N, hN, h⟩ := h
  have := G.2.1
  obtain ⟨y, y0⟩ := exists_ne (0 : σ.Y)
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (Filter.inter_mem hN ((G.1 y).mem_nhds (by simp)))
  obtain ⟨fd, -⟩ := h _ (SymplecticTransfer.principalCongruenceSubgroupGL_open m) (SymplecticTransfer.principalCongruenceSubgroupGL_compact m) fun k hk => (hm k hk).1
  have cm : ∀ z g, σ.π (Matrix.GeneralLinearGroup.scalar (Fin n) z) * σ.π g =
      σ.π g * σ.π (Matrix.GeneralLinearGroup.scalar (Fin n) z) := fun z g => by
    rw [← map_mul, ← map_mul]; congr 1
    exact Units.ext (Matrix.scalar_commute z.1 (fun _ => Commute.all _ _) g.1)
  have key : ∀ z, ∃ c : ℂ, σ.π (Matrix.GeneralLinearGroup.scalar (Fin n) z) = c • 1 := fun z => by
    let W := Representation.invariants (σ.π.comp (SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m).subtype)
    have : Nontrivial W := ⟨⟨y, fun k => (hm k k.2).2⟩, 0, fun c => y0 (congrArg Subtype.val c)⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (((σ.π (Matrix.GeneralLinearGroup.scalar (Fin n) z))).restrict
      (p := W) (q := W) fun x hx k => by
        change (σ.π _ * σ.π _) x = _
        rw [← cm, Module.End.mul_apply]; exact congrArg _ (hx k))
    obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
    refine ⟨c, ?_⟩
    rcases G.2.2 (Module.End.eigenspace (σ.π (Matrix.GeneralLinearGroup.scalar (Fin n) z)) c)
      (fun g u hu => by
        rw [Module.End.mem_eigenspace_iff] at hu ⊢
        rw [← Module.End.mul_apply, cm, Module.End.mul_apply, hu, map_smul]) with e | e
    · refine (hx.2 (Subtype.ext ((Submodule.eq_bot_iff _).1 e _ ?_))).elim
      exact Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hx.apply_eq_smul)
    · ext u; exact Module.End.mem_eigenspace_iff.1 (e ▸ Submodule.mem_top)
  choose c hc using key
  have inj : ∀ a b : ℂ, a • (1 : Module.End ℂ σ.Y) = b • 1 → a = b := fun a b e =>
    smul_left_injective ℂ y0 (by simpa using congrArg (· y) e)
  let ω : (AdelicSymplecticBasics.Fv F v)ˣ →* ℂ :=
    { toFun := c
      map_one' := inj _ _ (by rw [← hc]; simp)
      map_mul' := fun a b => inj _ _ (by rw [← hc, map_mul, map_mul, hc, hc, smul_mul_smul_comm, one_mul]) }
  exact ⟨ω.toHomUnits, hc⟩
end

section
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem dvd_of_separable_dvd_charpoly_of_aeval_eq_zero (M : Matrix ι ι K) {p r : K[X]} (hp : p.Separable) (h : p ∣ M.charpoly)
    (hr : aeval M r = 0) : p ∣ r := by
  let f := algebraMap K (AlgebraicClosure K)
  by_cases r0 : r = 0
  · simp [r0]
  rw [← map_dvd_map' f]
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots hp.map.ne_zero ((Multiset.le_iff_subset
    (nodup_roots hp.map)).2 fun μ hμ => ?_)
  have a : μ ∈ spectrum _ (M.map f) := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (by
    rw [Matrix.charpoly_map]; exact (isRoot_of_mem_roots hμ).dvd (Polynomial.map_dvd f h))
  have b := spectrum.subset_polynomial_aeval (M.map f) (r.map f) ⟨μ, a, rfl⟩
  have c : aeval (M.map f) (r.map f) = 0 := by
    rw [aeval_map_algebraMap]
    exact (aeval_algHom_apply ((Algebra.ofId K _).mapMatrix (m := ι)) M r).trans (by rw [hr, map_zero])
  rw [c] at b
  refine (mem_roots (by simpa using r0)).2 (by_contra fun n0 => ?_)
  exact spectrum.mem_iff.1 b (by simpa using (Ne.isUnit n0).map (algebraMap _ (Matrix ι ι _)))
theorem sep_inv (g : GL ι K) [CharZero K] (h : g.val.charpoly.Separable) : g⁻¹.val.charpoly.Separable := by
  refine PerfectField.separable_iff_squarefree.2 fun r ⟨t, ht⟩ => ?_
  have e := Matrix.charpoly_inv g⁻¹.val (Units.isUnit _)
  rw [← Matrix.coe_units_inv, inv_inv, ← Matrix.reverse_charpoly, ht, reverse_mul_of_domain,
    reverse_mul_of_domain] at e
  have u := h.squarefree r.reverse (e ▸ (dvd_mul_right _ _).mul_left _)
  have r0 : r.coeff 0 ≠ 0 := fun c => by
    have := Matrix.det_eq_sign_charpoly_coeff g⁻¹.val
    rw [ht] at this
    simp only [mul_coeff_zero, c, zero_mul, mul_zero] at this
    exact g⁻¹.det_ne_zero this
  have := natDegree_eq_zero_of_isUnit u
  rw [reverse_natDegree, natTrailingDegree_eq_zero.2 (.inr r0), tsub_zero] at this
  rw [eq_C_of_natDegree_eq_zero this]
  exact isUnit_C.2 r0.isUnit
variable {D : Type} [Ring D] [Algebra K D] [FiniteDimensional K D] {n : ℕ}
theorem IsPrd.dvd {x : D} {p r : K[X]} (hn : 0 < n) (h : IsPrd n K x p) (hp : p.Separable)
    (hr : aeval x r = 0) : p ∣ r := by
  let b := Module.finBasis K D
  refine dvd_of_separable_dvd_charpoly_of_aeval_eq_zero (Algebra.leftMulMatrix b x) hp ?_ (by rw [aeval_algHom_apply, hr, map_zero])
  rw [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
  exact (dvd_pow_self p hn.ne').trans (dvd_of_eq h.2)
theorem IsPrd.deg {x : D} {p : K[X]} (h : IsPrd n K x p) : n * p.natDegree = Module.finrank K D := by
  rw [← h.1.natDegree_pow, h.2, LinearMap.charpoly_natDegree]
theorem inv_poly {p : K[X]} (h0 : p.coeff 0 ≠ 0) {A : Type} [Ring A] [Algebra K A] (g : Aˣ)
    (h : aeval (g : A) p = 0) : ((g⁻¹ : Aˣ) : A) = aeval (g : A) (C (-(p.coeff 0)⁻¹) * p.divX) := by
  rw [← p.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at h
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [map_mul, aeval_C, ← mul_assoc, ← Algebra.commutes, mul_assoc, h, ← map_neg, ← map_mul]
  simp [h0]
end

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) {g : AutomorphicComparison.GLv (Fin n) w} {g' : (LocalAlgebraAt B w)ˣ}
theorem Match.dim (h : Match g g') : Module.finrank E B = n ^ 2 := by
  have := h.2.deg
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Module.finrank_baseChange] at this
  rw [← this, sq]
include N
theorem natDegree_eq_of_isPrd_local (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) {x : LocalAlgebraAt B w} {q} (h : IsPrd n (Ew E w) x q) :
    q.natDegree = n := by
  have := h.deg
  rw [Module.finrank_baseChange, hd, sq] at this
  exact Nat.eq_of_mul_eq_mul_left hn this
theorem Match.of (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) (h : g.val.charpoly.Separable)
    (h' : ∀ r, aeval (g' : LocalAlgebraAt B w) r = 0 → g.val.charpoly ∣ r) : Match g g' := by
  obtain ⟨q, hq⟩ := N.ex _ (g' : LocalAlgebraAt B w)
  refine ⟨h, ?_⟩
  rwa [← eq_of_monic_of_dvd_of_natDegree_le g.val.charpoly_monic hq.1 (h' q (N.root _ _ q hq))
    (by simp [natDegree_eq_of_isPrd_local N hn hd hq])]
theorem Match.det (h : Match g g') : g.val.det = reducedNorm₂ n (Ew E w) (g' : LocalAlgebraAt B w) := by
  rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero N h.2, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
theorem Match.inv (hn : 0 < n) (h : Match g g') : Match g⁻¹ g'⁻¹ := by
  have h0 : g.val.charpoly.coeff 0 ≠ 0 := fun c => g.det_ne_zero (by
    rw [Matrix.det_eq_sign_charpoly_coeff, c, mul_zero])
  refine .of N hn h.dim (sep_inv g h.1) fun r hr => dvd_of_separable_dvd_charpoly_of_aeval_eq_zero _ (sep_inv g h.1) dvd_rfl ?_
  rw [inv_poly h0 g' (N.root _ _ _ h.2), ← aeval_comp] at hr
  obtain ⟨t, ht⟩ := h.2.dvd hn h.1 hr
  rw [inv_poly h0 g (Matrix.aeval_self_charpoly _), ← aeval_comp, ht, map_mul, Matrix.aeval_self_charpoly,
    zero_mul]
end
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup
open MeasureTheory
section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {w u : Pl E}
noncomputable def sqTr (Φ : AutomorphicComparison.GLv (Fin n) w ≃ₜ* AutomorphicComparison.GLv (Fin n) u)
    (hK : ∀ g, Φ g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n))
    (hd : ∀ g, ‖(Φ g).val.det‖ = 1 ↔ ‖g.val.det‖ = 1) (δ : SymplecticTransfer.SqInt w (Fin n)) : SymplecticTransfer.SqInt u (Fin n) :=
  { δ with
    π := δ.π.comp Φ.symm.toMulEquiv.toMonoidHom
    smooth := fun y => (δ.smooth y).preimage Φ.symm.continuous
    irr := ⟨δ.irr.1, fun W hW => δ.irr.2 W fun g y hy => by
      obtain ⟨g, rfl⟩ := Φ.symm.surjective g
      exact hW g y hy⟩
    ip_inv := fun g => δ.ip_inv _
    sq := fun x y => by
      let e := Φ.toHomeomorph.toMeasurableEquiv
      have m : (SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup w (Fin n) : Set (AutomorphicComparison.GLv (Fin n) w))).map e =
          SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup u (Fin n) : Set (AutomorphicComparison.GLv (Fin n) u)) := by
        have := Φ.isHaarMeasure_map (SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup w (Fin n) : Set (AutomorphicComparison.GLv (Fin n) w)))
        refine @SymplecticTransfer.eq_normalizedHaar_of_measure_eq_one _ _ _ _ _ _ _ _ _ this _ ?_
        refine (e.map_apply _).trans ?_
        rw [← SymplecticTransfer.haarGL_K (v := w) (ι := Fin n)]
        congr 1; ext g; exact hK g
      rw [← m, e.restrict_map, lintegral_map_equiv]
      rw [show e ⁻¹' {g | ‖g.val.det‖ = 1} = {g | ‖g.val.det‖ = 1} from Set.ext hd]
      exact (lintegral_congr fun g =>
        congrArg (fun g => ‖δ.ip x (δ.π g y)‖ₑ ^ 2) (Φ.symm_apply_apply g)).trans_lt (δ.sq x y) }
variable (e : Ew E w ≃+* Ew E u) (he : ∀ x, Valued.v (e x) = Valued.v x)
noncomputable def conjInverseTransposeEquiv : AutomorphicComparison.GLv (Fin n) w ≃ₜ* AutomorphicComparison.GLv (Fin n) u where
  toFun g := SymplecticTransfer.starGL (Matrix.GeneralLinearGroup.map e.toRingHom g)
  invFun g := SymplecticTransfer.starGL (Matrix.GeneralLinearGroup.map e.symm.toRingHom g)
  left_inv g := by dsimp only; rw [SymplecticTransfer.map_starGL, SymplecticTransfer.starGL_starGL]; ext; simp
  right_inv g := by dsimp only; rw [SymplecticTransfer.map_starGL, SymplecticTransfer.starGL_starGL]; ext; simp
  map_mul' g h := by rw [map_mul, SymplecticTransfer.starGL_mul]
  continuous_toFun := SymplecticTransfer.starGL_cont.comp (SymplecticTransfer.glMap_cont (cont_of_v e.toAddMonoidHom fun x => (he x).le))
  continuous_invFun := SymplecticTransfer.starGL_cont.comp (SymplecticTransfer.glMap_cont (cont_of_v e.symm.toAddMonoidHom fun x => by
    rw [← he]; simp))
theorem det_conjInverseTransposeEquiv (g : AutomorphicComparison.GLv (Fin n) w) : (conjInverseTransposeEquiv e he g).val.det = e g⁻¹.val.det := by
  change (SymplecticTransfer.starGL _).val.det = _
  rw [SymplecticTransfer.starGL_det, ← map_inv]; exact (e.toRingHom.map_det _).symm
theorem charpoly_conjInverseTransposeEquiv_inv (g : AutomorphicComparison.GLv (Fin n) w) : (conjInverseTransposeEquiv e he g)⁻¹.val.charpoly = g.val.charpoly.map e := by
  change ((g.val.map e)ᵀ.submatrix Fin.revPerm.symm Fin.revPerm.symm).charpoly = _
  rw [← Matrix.reindex_apply, Matrix.charpoly_reindex, Matrix.charpoly_transpose]
  exact Matrix.charpoly_map _ e.toRingHom
include he in
theorem norm_e (hq : SymplecticTransfer.qv u = SymplecticTransfer.qv w) (x : Ew E w) : ‖e x‖ = ‖x‖ := by
  by_cases h : x = 0
  · simp [h]
  have := (WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 h)).symm
  rw [SymplecticTransfer.norm_of_val _ this, SymplecticTransfer.norm_of_val _ ((he x).trans this), hq]
include he in
theorem isUnramifiedTwist_of_isStar {σ σ₁ : Rp (AutomorphicComparison.GLv (Fin n) w)} {σ' σ₁'} (h1 : IsStar e σ σ') (h2 : IsStar e σ₁ σ₁')
    (h : IsUnramifiedTwist σ σ₁) : IsUnramifiedTwist σ' σ₁' := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨f₁, hf₁⟩ := h2
  obtain ⟨χ, a, i, hi⟩ := UT_iff_exists_unramified_character_twist.1 h
  refine UT_iff_exists_unramified_character_twist.2 ⟨(χ.comp (Units.map e.symm.toMonoidHom))⁻¹, fun u hu => ?_, f.symm.trans (i.trans f₁),
    fun g y => ?_⟩
  · rw [MonoidHom.inv_apply, inv_eq_one]
    exact a _ ((he _).symm.trans ((congrArg _ (e.apply_symm_apply u)).trans hu))
  · obtain ⟨g, rfl⟩ := (conjInverseTransposeEquiv e he).surjective g
    obtain ⟨y, rfl⟩ := f.surjective y
    have : Units.map e.symm.toMonoidHom (Matrix.GeneralLinearGroup.det (conjInverseTransposeEquiv e he g)) =
        (Matrix.GeneralLinearGroup.det g)⁻¹ := by
      rw [← map_inv]
      exact Units.ext ((congrArg e.symm (det_conjInverseTransposeEquiv e he g)).trans (e.symm_apply_apply _))
    rw [MonoidHom.inv_apply, MonoidHom.comp_apply, this, map_inv, inv_inv]
    change f₁ (i (f.symm (σ'.π (SymplecticTransfer.starGL _) _))) = _ • σ₁'.π (SymplecticTransfer.starGL _) (f₁ (i (f.symm _)))
    rw [← hf, f.symm_apply_apply, f.symm_apply_apply, hi, f₁.map_smul, hf₁]
end

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem residueCard_conjPlace_eq (w : Pl E) : SymplecticTransfer.qv (conjPlace E w) = SymplecticTransfer.qv w := by
  unfold SymplecticTransfer.qv
  congr 1
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
    (Ideal.map_comap_of_surjective _ (IsCMField.ringOfIntegersComplexConj E).surjective _).symm).toEquiv

variable {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
theorem localDagger_aeval (C : AdConj E) {w u : Pl E} (h : conjPlace E w = u) (e : Ew E w →+* Ew E u)
    (he : ∀ a, cw C h a = e a) (x : LocalAlgebraAt B w) (r : (Ew E w)[X]) :
    localDagger C h (aeval x r) = aeval (localDagger C h x) (r.map e) := by
  have p : ∀ m : ℕ, localDagger C h (x ^ m) = localDagger C h x ^ m := fun m => by
    induction m with
    | zero => simpa using localDagger_one C h
    | succ m ih => rw [pow_succ, localDagger_mul, ih, pow_succ']
  induction r using Polynomial.induction_on' with
  | add p q a b => simp [a, b]
  | monomial m a => 
    rw [map_monomial, aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, localDagger_smul, p, he]

theorem jacquetLanglandsAtConjugatePlace_holds : JacquetLanglandsAtConjugatePlace := by
  intro n E _ _ _ B _ _ _ _ _ C S F w e θ θ' hn N H ne hc hθ
  let Φ := conjInverseTransposeEquiv (n := n) e hc.1
  have nm := norm_e e hc.1 (residueCard_conjPlace_eq w)
  have nd : ∀ g, ‖(Φ g).val.det‖ = ‖g.val.det‖⁻¹ := fun g => by
    rw [det_conjInverseTransposeEquiv, nm, Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, norm_inv]
  refine ⟨fun σ => ⟨⟨σ.Y, σ.π.comp Φ.symm.toMulEquiv.toMonoidHom⟩, .refl _ _, fun g y =>
    congrArg (fun g => σ.π g y) (Φ.symm_apply_apply g).symm⟩, fun σ σ' ⟨f, hf⟩ ⟨⟨δ, x, i, hi⟩, h⟩ =>
    ⟨⟨sqTr Φ (fun g => ?_) (fun g => by rw [nd, inv_eq_one]) δ, -x, f.symm.trans i, fun g y => ?_⟩,
      fun g g' m => ?_⟩, fun _ _ _ _ => isUnramifiedTwist_of_isStar e hc.1⟩
  · change SymplecticTransfer.starGL _ ∈ _ ↔ _
    rw [SymplecticTransfer.starGL_mem_integralGLSubgroup, SymplecticTransfer.mem_integralGLSubgroup, SymplecticTransfer.mem_integralGLSubgroup, ← map_inv]
    exact and_congr (forall₂_congr fun i j => by rw [← nm]; rfl) (forall₂_congr fun i j => by rw [← nm]; rfl)
  · obtain ⟨g, rfl⟩ := Φ.surjective g
    obtain ⟨y, rfl⟩ := f.surjective y
    change i (f.symm (σ'.π (SymplecticTransfer.starGL _) _)) = (‖(Φ g).val.det‖ : ℂ) ^ _ • δ.π (Φ.symm (Φ g)) (i (f.symm _))
    rw [← hf, f.symm_apply_apply, f.symm_apply_apply, hi, nd, Φ.symm_apply_apply, Complex.ofReal_inv,
      Complex.ofReal_neg, Complex.inv_cpow _ _ (by
        rw [Complex.arg_ofReal_of_nonneg (norm_nonneg _)]; exact Real.pi_pos.ne), Complex.cpow_neg, inv_inv]
    rfl
  · obtain ⟨g, rfl⟩ := Φ.surjective g
    obtain ⟨ι, -, -, h1, -⟩ := H.iota (conjPlace E w) (by rw [cPl_cPl]; exact ne.symm)
    have ce : ∀ a, cw C rfl a = e.toRingHom a := fun a => by
      have := c_apply C (w := w) rfl (singleTerm₂ w a)
      rw [hc.2, singleAdele_apply_self] at this; exact this.symm
    have d : localDagger C rfl (prG C w (ι g') : LocalAlgebraAt B w) = (g'⁻¹ : (LocalAlgebraAt B (conjPlace E w))ˣ) := by
      rw [coe_unitaryComponent, ← pr_dagger_eq_localDagger, dagger_eq_inv_of_unitary, ← coe_unitaryComponent, map_inv, h1]
    have m' := m.inv N hn
    have : Match g (prG C w (ι g')) := by
      refine .of N hn m.dim ?_ fun r hr => ?_
      · exact (separable_map e.toRingHom).1 (charpoly_conjInverseTransposeEquiv_inv e hc.1 g ▸ m'.1)
      · rw [← map_dvd_map' e.toRingHom]
        refine charpoly_conjInverseTransposeEquiv_inv e hc.1 g ▸ m'.2.dvd hn m'.1 ?_
        rw [← d, ← localDagger_aeval C rfl _ ce, hr, map_zero]
    have := (h _ _ this).tr Φ (.refl ℂ) f.toAddEquiv (fun z y => f.map_smul z y)
      (.of_forall fun k y => (hf k y).symm) (c := 1) (g' := Φ g) fun y => by rw [one_smul]; exact (hf g y).symm
    rwa [one_mul, ← hθ, h1] at this
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup
open WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicRepresentationsGL
theorem ex_cpow {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : c ≠ 0) : ∃ z : ℂ, ∀ k : ℤ, (q : ℂ) ^ ((k : ℂ) * z) = c ^ k := by
  have l : Complex.log q ≠ 0 := by
    rw [← Complex.ofReal_log (by linarith)]; exact_mod_cast (Real.log_pos hq).ne'
  refine ⟨Complex.log c / Complex.log q, fun k => ?_⟩
  rw [Complex.cpow_int_mul, Complex.cpow_def_of_ne_zero (by exact_mod_cast (by linarith : q ≠ 0)),
    mul_div_cancel₀ _ l, Complex.exp_log hc]
theorem zpow_cpow {q : ℝ} (hq : 0 < q) (k : ℤ) (z : ℂ) : ((q ^ k : ℝ) : ℂ) ^ z = (q : ℂ) ^ ((k : ℂ) * z) := by
  rw [← Real.rpow_intCast, Complex.ofReal_cpow hq.le, ← Complex.cpow_mul] <;>
    simp [← Complex.ofReal_log hq.le, Real.pi_pos, Real.pi_pos.le]
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ} {σ σ' : Rp (AutomorphicComparison.GLv (Fin n) w)}
theorem v_unit (u : (Ew E w)ˣ) : ∃ k : ℤ, Valued.v (u : Ew E w) = WithZero.exp k :=
  ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 u.ne_zero)).symm⟩
theorem norm_unit {u : Ew E w} (h : Valued.v u = 1) : ‖u‖ = 1 := by
  simpa using SymplecticTransfer.norm_of_val w (k := 0) h
theorem UT_iff_exists_iso_twist : IsUnramifiedTwist σ σ' ↔ ∃ z, IsIsomorphicRep σ (σ'.tw z) := by
  refine UT_iff_exists_unramified_character_twist.trans ⟨fun ⟨χ, a, e, h⟩ => ?_, fun ⟨z, e, h⟩ => ?_⟩
  · obtain ⟨p, hp⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective E w (WithZero.exp 1)
    have p0 : p ≠ 0 := fun c => WithZero.exp_ne_zero (hp.symm.trans (by rw [c, map_zero]))
    obtain ⟨z, hz⟩ := ex_cpow (SymplecticTransfer.one_lt_residueCard₇ w) (χ (Units.mk0 p p0)).ne_zero
    refine ⟨z, e, fun g y => (h g y).trans ?_⟩
    obtain ⟨k, hk⟩ := v_unit (Matrix.GeneralLinearGroup.det g)
    have := a (Matrix.GeneralLinearGroup.det g / Units.mk0 p p0 ^ k) (by
      rw [Units.val_div_eq_div_val, map_div₀, hk, Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_mk0, hp,
        ← WithZero.exp_zsmul]; simp)
    rw [_root_.map_div, div_eq_one, map_zpow] at this
    change _ = (‖g.val.det‖ : ℂ) ^ z • σ'.π g (e y)
    rw [this, SymplecticTransfer.norm_of_val w (x := g.val.det) hk, zpow_cpow (SymplecticTransfer.residueCard_pos₃ w), hz, Units.val_zpow_eq_zpow_val]
  · let χ : (Ew E w)ˣ →* ℂ :=
      { toFun := fun u => (‖u.val‖ : ℂ) ^ z
        map_one' := by simp
        map_mul' := fun a b => by
          rw [Units.val_mul, norm_mul, Complex.ofReal_mul,
            Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)] }
    exact ⟨χ.toHomUnits, fun u hu => Units.ext (by simp [χ, norm_unit hu]), e, h⟩
theorem good_aut {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {σ σ' : Rp H}
    {s : ℂ ≃+* ℂ} (h : IsConjugateRep s σ σ') (G : σ.Good) : σ'.Good := by
  obtain ⟨e, h1, h2⟩ := h
  have : RingHomSurjective s.toRingHom := ⟨s.surjective⟩
  exact AutomorphicRepresentationsGL.Loc.good_of G (σ := s.toRingHom) ⟨⟨e, e.map_add⟩, h1⟩ e.bijective id continuous_id
    Function.surjective_id rfl 1 (by simp) (by simp) fun g y => by rw [Pi.one_apply, one_smul]; exact (h2 g y).symm
theorem good_iso (h : IsIsomorphicRep σ σ') (G : σ.Good) : σ'.Good := good_aut (isConjugateRep_refl_of_iso h) G
theorem tw_iso (h : IsIsomorphicRep σ σ') (z) : IsIsomorphicRep (σ.tw z) (σ'.tw z) :=
  let ⟨e, h⟩ := h; ⟨e, fun g y => (e.map_smul _ _).trans (congrArg _ (h g y))⟩
theorem tw_tw (z : ℂ) : IsIsomorphicRep σ ((σ.tw (-z)).tw z) := ⟨.refl _ _, fun g y => by
  change σ.π g y = (‖g.val.det‖ : ℂ) ^ z • (‖g.val.det‖ : ℂ) ^ (-z) • σ.π g y
  rw [smul_smul, ← Complex.cpow_add _ _ (by simpa using g.det_ne_zero)]; simp⟩
end

theorem eq_zero_of_not_mem_weilGroup (x : Pt) (φ : WeilDeligneTheory.Par x) (t) {g} (h : g ∉ x.W) : Z x φ t g = 0 :=
  (by simp [Z_apply, TwistedIrreducibleInvariant, BoundedIrreducibleWeilCharacter.not_mem _ h] : ∀ φ : Multiset (IrrF x × ℝ), Z x φ t g = 0) φ
theorem Z1 {x : Pt} {φ : WeilDeligneTheory.Par x} {a j s} (h : φ = {((a, j), s)}) (t g) :
    Z x φ t g = a.1 g * nrm x.k x.P s g * sg j t := h ▸ congrFun (congrFun (Z_single x ((a, j), s)) t) g
structure LF : Prop where
  lp : LocalGLRepresentationTheorems
  x : AutomorphicRepresentationsGL.T.LocalLanglandsCompatibilities
  w : WeilDeligneTheory.T.Weil
namespace LF
variable (A : LF) {x : Pt} {n : ℕ} {σ σ' : Rp (AutomorphicComparison.GLv (Fin n) x.v)}
include A
theorem isRec (x : Pt) : IsRec x (rec' x) := (Classical.epsilon_spec A.lp.ht).1 x
theorem iso (G : σ.Good) (h : IsIsomorphicRep σ σ') : rec' x _ σ = rec' x _ σ' :=
  (A.isRec x).iso _ _ (.refl _) _ _ G h
theorem good (G : σ.Good) (z) : (σ.tw z).Good := ((A.x x).1 _ σ z G).1
theorem Z_tw (G : σ.Good) (z t g) :
    Z x (rec' x _ (σ.tw z)) t g = Z x (rec' x _ σ) t g * nrm x.k x.P z g := by
  have h : IsSmoothCharacterBounded False x.k x.P 1 (WeilDeligneTheory.triv x.W * nrm x.k x.P z) :=
    ((show IsUnramifiedIrreducible (trivialIrreducibleWeilCharacter x.k x.P) from fun g hg => trivialIrreducibleWeilCharacter_apply ((A.w.le x).1 hg)).isB.isWeilCharacter₂ |> isWeilCharacter_iff.1).tw A.w
      False.elim
  rw [((A.x x).1 _ σ z G).2, z_tenP A.w, mul_comm (nrm _ _ _), invariant_parameterOfCharacter A.w x h]
  by_cases hg : g ∈ x.W
  · rw [Pi.mul_apply, show WeilDeligneTheory.triv x.W g = 1 from trivialIrreducibleWeilCharacter_apply hg, one_mul]
  · rw [eq_zero_of_not_mem_weilGroup x _ t hg, zero_mul, zero_mul]
theorem parameterCharacter_rec_twist (G : σ.Good) (z g) :
    chP x (rec' x _ (σ.tw z)) g = chP x (rec' x _ σ) g * nrm x.k x.P z g := by
  rw [parameterCharacter_eq_invariant A.w, parameterCharacter_eq_invariant A.w, A.Z_tw G]
theorem single (G : σ.Good) {a j s} (h : rec' x _ σ = {((a, j), s)}) (z : ℂ) :
    ∃ a' : BoundedIrreducibleWeilCharacter x.k x.P, a'.1 = a.1 * nrm x.k x.P (z.im * Complex.I) ∧
      rec' x _ (σ.tw z) = {((a', j), s + z.re)} := by
  refine ⟨⟨_, isIrr_tw A.w a (by simp)⟩, rfl, Z_inj A.w x ?_⟩
  funext t g
  rw [A.Z_tw G, Z1 h]
  refine Eq.trans ?_ (Z1 rfl t g).symm
  have := congrFun (nrm_add A.w x z.re (z.im * Complex.I)) g
  rw [z.re_add_im] at this
  simp only [this, Complex.ofReal_add, nrm_add A.w, Pi.mul_apply]; ring
theorem ess (hn : 0 < n) : EssSq σ ↔ σ.Good ∧ ∃ a, rec' x _ σ = {a} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun ⟨δ, r, h⟩ => ?_, fun ⟨G, ⟨⟨a, j⟩, s⟩, h⟩ => ?_⟩
  · have G : (AutomorphicComparison.squareIntegrableRep δ).Good := ⟨δ.smooth, δ.irr⟩
    obtain ⟨⟨a, j⟩, ha⟩ := (A.lp.z93 x _ _ this G).1 ⟨δ, .refl _ _, fun _ _ => rfl⟩
    obtain ⟨b, -, hb⟩ := A.single G ha r
    exact ⟨good_iso (repIso_symm₇ h) (A.good G r), _, (A.iso (A.good G r) (repIso_symm₇ h)).symm.trans hb⟩
  · obtain ⟨b, -, hb⟩ := A.single G h (-s)
    obtain ⟨δ, hδ⟩ := (A.lp.z93 x _ _ this (A.good G _)).2 ⟨(b, j), hb.trans (by simp; rfl)⟩
    exact ⟨δ, s, repIso_trans₆ (tw_tw s) (tw_iso hδ s)⟩
theorem UT_iff_exists_Z_eq_mul_nrm (G : σ.Good) (G' : σ'.Good) : IsUnramifiedTwist σ σ' ↔
    ∃ z, ∀ t g, Z x (rec' x _ σ) t g = Z x (rec' x _ σ') t g * nrm x.k x.P z g :=
  UT_iff_exists_iso_twist.trans (exists_congr fun z => ⟨fun h t g => by rw [A.iso G h, A.Z_tw G'], fun h =>
    (A.isRec x).inj _ _ _ G (A.good G' z) (Z_inj A.w x (by funext t g; rw [h, A.Z_tw G']))⟩)
theorem ex_nrm (x : Pt) {c : ℂ} (hc : c ≠ 0) : ∃ z, ∀ g, nrm x.k x.P z g = c ^ deg x.k x.P g := by
  obtain ⟨z, hz⟩ := ex_cpow (q := x.q) (by exact_mod_cast (A.w.phi x).2.2.1) hc
  exact ⟨z, fun g => by simpa [nrm] using hz _⟩
theorem unr {a : BoundedIrreducibleWeilCharacter x.k x.P} (h : IsUnramifiedIrreducible a) : ∃ z, ∀ g ∈ x.W, a.1 g = nrm x.k x.P z g := by
  obtain ⟨z, hz⟩ := A.ex_nrm x (c := (a.1 (Phi x.k x.P))⁻¹) (inv_ne_zero fun c => by
    simpa [c] using h.norm A.w)
  exact ⟨z, fun g hg => by rw [h.val A.w x hg, hz, inv_zpow']⟩
end LF

theorem tSt (hS : SteinbergJacquetLanglands) (lp : LocalGLRepresentationTheorems) (rx : AutomorphicRepresentationsGL.T.LocalLanglandsCompatibilities) (hW : WeilDeligneTheory.T.Weil) : TSt := by
  intro n k _ w D _ _ _ hn h1 h2 h3
  have A : LF := ⟨lp, rx, hW⟩
  let x := ptV k w
  have G : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], (AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv ι x.v)).Good := fun ι _ _ =>
    ⟨fun y => by convert isOpen_univ; exact Set.eq_univ_of_forall fun _ => rfl, inferInstanceAs (Nontrivial ℂ), fun V _ =>
      (isSimpleModule_iff_finrank_eq_one.2 (Module.finrank_self ℂ)).eq_bot_or_eq_top V⟩
  obtain ⟨a, t, h⟩ := ((A.isRec x).sc (Fin 1) _ inferInstance (G _)).1 fun c ⟨b, hb⟩ =>
    (hb.ne (Subsingleton.elim _ _)).elim
  obtain ⟨σ', G', hq⟩ := (lp.z1 x n (AutomorphicRepresentationsGL.borel n) fun _ => AutomorphicRepresentationsGL.triv _).1 a t fun i => ⟨G _, by
    have : Unique ((AutomorphicRepresentationsGL.borel n).B i) := ⟨⟨⟨i, rfl⟩⟩, fun a => Subtype.ext a.2⟩
    exact ((A.isRec x).iso _ _ (Equiv.ofUnique (Fin 1) _) _ _ (G _) ⟨.refl _ _, fun _ _ => rfl⟩).trans h⟩
  obtain ⟨a₀, t₀, u₀, h₀⟩ := ((rx x).2.1 n σ' hn G').1.1 ⟨G', 0, by simp only [zero_sub]; exact hq⟩
  refine ⟨σ', hS n k w D hn h1 h2 h3 σ' G' hq, fun σ Gσ => ?_⟩
  refine Iff.trans ⟨fun h => ?_, fun ⟨a, t, u, h⟩ => ?_⟩ ((rx x).2.1 n σ hn Gσ).1.symm
  · obtain ⟨z, hz⟩ := UT_iff_exists_iso_twist.1 h
    obtain ⟨b, hb, e⟩ := A.single G' h₀ z
    exact ⟨b, _, fun g hg => by rw [hb, Pi.mul_apply, u₀ g hg, nrm_I hW x _ hg, one_mul],
      (A.iso Gσ hz).trans e⟩
  · obtain ⟨z, hz⟩ := A.unr u
    obtain ⟨z₀, hz₀⟩ := A.unr u₀
    refine (A.UT_iff_exists_Z_eq_mul_nrm Gσ G').2 ⟨z + t - (z₀ + t₀), fun s g => ?_⟩
    rw [Z1 h, Z1 h₀]
    by_cases hg : g ∈ x.W
    · rw [hz g hg, hz₀ g hg]
      rw [mul_right_comm _ _ (nrm _ _ _ _), ← Pi.mul_apply (nrm _ _ _), ← Pi.mul_apply (nrm _ _ z₀),
        ← nrm_add hW, ← nrm_add hW, ← Pi.mul_apply (nrm _ _ (z₀ + _)), ← nrm_add hW, add_sub_cancel]
    · simp [BoundedIrreducibleWeilCharacter.not_mem _ hg]
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions Matrix WeilDeligneTheory SymplecticTransfer
open AutomorphicComparison (Rp GLv)

namespace DefiniteUnitaryGroup
variable {x : Pt} {n : ℕ}

theorem sat_card (i : Fin n) : (Finset.univ.filter fun a => i < a).card +
    (Finset.univ.filter fun a => a < i).card + 1 = n := by
  rw [Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio]
  have := i.2; omega

theorem sat_halfModulusMulChar (χ : BorelBlockIndex n → x.Kˣ →* ℂˣ) {ϖ : x.Kˣ} (hϖ : ‖ϖ.val‖ = (qv x.v)⁻¹) (i : Fin n) :
    halfModulusMulChar χ (Pi.mulSingle (M := fun _ : Fin n => x.Kˣ) i ϖ⁻¹) * ((qv x.v : ℂ) ^ (((n : ℂ) - 1) / 2) * χ i ϖ) =
      (qv x.v : ℂ) ^ (Finset.univ.filter fun a => i < a).card := by
  have q0 : (qv x.v : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ x.v
  have e : halfModulusMulChar χ (Pi.mulSingle (M := fun _ : Fin n => x.Kˣ) i ϖ⁻¹) =
      (qv x.v : ℂ) ^ (AutomorphicRepresentationsGL.borel n).rho i * (χ i ϖ : ℂ)⁻¹ := by
    refine (Finset.prod_eq_single (s := (Finset.univ : Finset (Fin n))) i (fun j _ hj => ?_) (by simp)).trans ?_
    · simp [hj]
    · simp [hϖ]
  have h := congrArg (Nat.cast (R := ℂ)) (sat_card i)
  push_cast at h
  rw [e, mul_mul_mul_comm, inv_mul_cancel₀ (χ i ϖ).ne_zero, mul_one, ← Complex.cpow_add _ _ q0,
    ← Complex.cpow_natCast]
  congr 1
  change (((Finset.univ.filter fun a => i < a).card : ℂ) - (Finset.univ.filter fun a => a < i).card) / 2 + _ = _
  linear_combination (-1 / 2 : ℂ) * h

theorem sat_fn {V : Type} [AddCommGroup V] [Module ℂ V] (χ : BorelBlockIndex n → x.Kˣ →* ℂˣ) {ϖ : x.Kˣ}
    (hϖ : ‖ϖ.val‖ = (qv x.v)⁻¹) {g : GLv (Fin n) x.v} (hg : IsFirstHeckeDiagonal ϖ.val g) (hn : 0 < n) {J}
    (hJ : IsReps (IntegralGLSubgroup x.v (Fin n)) g J) (φ : GLv (Fin n) x.v → V)
    (h1 : ∀ (d : Fin n → x.Kˣ) (p g : GLv (Fin n) x.v), (∀ a b, b < a → p.val a b = 0) →
      (∀ i, p.val i i = d i) → φ (p * g) = halfModulusMulChar χ d • φ g)
    (h2 : ∀ y, ∀ k ∈ IntegralGLSubgroup x.v (Fin n), φ (y * k) = φ y) (y) :
    ∑ j ∈ J, φ (y * j) = (∑ i : Fin n, (qv x.v : ℂ) ^ (((n : ℂ) - 1) / 2) * χ i ϖ) • φ y := by
  have q0 : (qv x.v : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ x.v
  obtain ⟨I, M, hI, hM, hs⟩ := sat_reps hϖ hg hn
  obtain ⟨k, hk, H⟩ := exists_upper y n
  have up : ∀ a b, b < a → (y * k).val a b = 0 := fun a b h => H a b h (by omega)
  have h0 : ∀ i, (y * k).val i i ≠ 0 := fun i hi => (y * k).det_ne_zero (by
    rw [det_of_isUpperTriangular up]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
  obtain ⟨c, e⟩ : ∃ c : ℂ, ∀ z, φ (y * k * z) = c • φ z :=
    ⟨_, fun z => h1 (fun i => Units.mk0 _ (h0 i)) (y * k) z up fun _ => rfl⟩
  have e1 : ∀ j, φ (y * j) = c • φ (k⁻¹ * j) := fun j => by rw [← e]; congr 1; group
  have e2 : φ y = c • φ 1 := by rw [← e, mul_one, h2 _ _ hk]
  simp only [e1]
  rw [← Finset.smul_sum, (hJ.isIndexedDoubleCosetReps_mul_left (inv_mem hk)).sum hI φ h2, e2, smul_comm]
  congr 1
  have e3 : ∀ p ∈ I, φ (M p)⁻¹ = (((qv x.v : ℂ) ^ (Finset.univ.filter fun a => p.1 < a).card)⁻¹ *
      ((qv x.v : ℂ) ^ (((n : ℂ) - 1) / 2) * χ p.1 ϖ)) • φ 1 := fun p hp => by
    rw [← mul_inv_cancel (M p), h1 _ _ _ (hM p hp).1 (hM p hp).2, smul_smul, mul_assoc,
      (mul_comm _ _).trans (sat_halfModulusMulChar χ hϖ p.1), inv_mul_cancel₀ (pow_ne_zero _ q0), one_smul]
  rw [Finset.sum_congr rfl e3, ← Finset.sum_smul, hs fun i => ((qv x.v : ℂ) ^
    (Finset.univ.filter fun a => i < a).card)⁻¹ * ((qv x.v : ℂ) ^ (((n : ℂ) - 1) / 2) * χ i ϖ)]
  simp only [mul_inv_cancel_left₀ (pow_ne_zero _ q0)]

theorem sat_quo (χ : BorelBlockIndex n → x.Kˣ →* ℂˣ) {ϖ : x.Kˣ}
    (hϖ : ‖ϖ.val‖ = (qv x.v)⁻¹) {g : GLv (Fin n) x.v} (hg : IsFirstHeckeDiagonal ϖ.val g) (hn : 0 < n) {J}
    (hJ : IsReps (IntegralGLSubgroup x.v (Fin n)) g J) {σ : Rp (GLv (Fin n) x.v)}
    (hq : AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun i => chR _ (χ i)) 0) σ) (y : σ.Y)
    (hy : ∀ k ∈ IntegralGLSubgroup x.v (Fin n), σ.π k y = y) :
    ∑ j ∈ J, σ.π j y = (∑ i : Fin n, (qv x.v : ℂ) ^ (((n : ℂ) - 1) / 2) * χ i ϖ) • y := by
  obtain ⟨T, hT, hT'⟩ := hq
  have inv : IsRightInvariantSpace (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun i => chR _ (χ i)) 0) := isRightInvariantSpace_span fun h f hf =>
    Submodule.subset_span ⟨hf.1.rt h, fun l p g hl => by
      simp only [rt, mul_assoc]; exact hf.2 l p _ hl⟩
  obtain ⟨f, hf, rfl⟩ : y ∈ Submodule.map T _ := hT ▸ Submodule.mem_top
  have : CompactSpace (IntegralGLSubgroup x.v (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
  obtain ⟨Q, _, _, q, hq⟩ := avg (inv.rep.comp (IntegralGLSubgroup x.v (Fin n)).subtype) {⟨f, hf⟩} fun y _ => by
    have := (smooth_of_mem_span (fun f hf => hf.1) y.2).preimage
      (continuous_subtype_val (p := (· ∈ IntegralGLSubgroup x.v (Fin n))))
    convert this using 1
    exact Set.ext fun k => Subtype.ext_iff
  replace hq := hq _ (Finset.mem_singleton_self _)
  have e : T (∑ c, (inv.rep.comp (IntegralGLSubgroup x.v (Fin n)).subtype) (q c) ⟨f, hf⟩).1 = (Fintype.card Q : ℂ) • T f := by
    rw [Submodule.coe_sum, map_sum]
    refine (Finset.sum_congr rfl fun c _ => (hT' (q c) f hf).trans (hy _ (q c).2)).trans ?_
    simp [Nat.cast_smul_eq_nsmul]
  generalize (∑ c, (inv.rep.comp (IntegralGLSubgroup x.v (Fin n)).subtype) (q c) ⟨f, hf⟩) = φ at hq e
  obtain ⟨φ, hφ⟩ := φ
  have key : ∑ j ∈ J, rt j φ = (∑ i : Fin n, (qv x.v : ℂ) ^ (((n : ℂ) - 1) / 2) * χ i ϖ) • φ := by
    funext z
    rw [Finset.sum_apply]
    refine sat_fn χ hϖ hg hn hJ φ (fun d p g a b => ?_)
      (fun y k hk => congrFun (congrArg Subtype.val (hq ⟨k, hk⟩)) y) z
    clear hq e
    induction hφ using Submodule.span_induction with
    | mem f h => exact ((mem_Ind χ f).1 h).2 d p g a b
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => rw [Pi.smul_apply, ha, smul_comm]; rfl
  have := congrArg T key
  rw [map_sum, map_smul, Finset.sum_congr rfl fun j _ => hT' j φ hφ, e] at this
  simp only [map_smul] at this
  rw [← Finset.smul_sum, smul_comm _ (Fintype.card Q : ℂ) (T f)] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) this

theorem sat_single {α β : Type} (s : Finset α) (f : α → β) :
    ∑ i ∈ s, ({f i} : Multiset β) = s.val.map f := by
  rw [← Multiset.bind_singleton]; rfl

theorem sat_sort {α : Type} (φ : Multiset (α × ℝ)) (h : φ.card = n) :
    ∃ a : Fin n → α × ℝ, (∀ i j, i ≤ j → (a j).2 ≤ (a i).2) ∧ φ = ∑ i, {a i} := by
  subst h
  induction φ using Quotient.inductionOn with | h l => ?_
  refine ⟨l.get ∘ Tuple.sort fun i => -(l.get i).2, fun i j h =>
    neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -(l.get i).2) h), ?_⟩
  refine Eq.trans ?_ (Equiv.sum_comp (Tuple.sort fun i => -(l.get i).2) fun i => ({l.get i} : Multiset _)).symm
  rw [sat_single, Fin.univ_val_map, List.ofFn_get]; rfl

theorem sat_seg (t : ℝ) : seg x 0 t = nrm x.k x.P t := by simp [seg]

theorem sum_satake_eq_parameterCharacter_frobenius (hW : T.Weil) {φ : Par x} (h : SymmetricPowerDeduction.Loc.Unr φ) :
    (SymmetricPowerDeduction.Loc.sat φ).sum = chP x φ (Phi x.k x.P) := by
  refine Eq.trans ?_ ((map_multiset_sum (Pi.evalAddMonoidHom (fun _ : G => ℂ) (Phi x.k x.P)) _).trans
    (congrArg _ (Multiset.map_map _ _ _))).symm
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  change a.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(a.2 : ℂ)) = a.1.1.1 _ * seg x a.1.2 a.2 _
  rw [(h a ha).1, sat_seg, nrm, (hW.phi x).2.1]; simp

theorem tSat (hP : AutomorphicRepresentationsGL.LocalGLRepresentationTheorems) (hX : AutomorphicRepresentationsGL.T.LocalLanglandsCompatibilities) (hW : T.Weil) (hD : T.Dec) (hR : T.Rec) : FirstHeckeOperatorFrobeniusTrace := by
  intro x n σ ϖ g J hn G hs hϖ hg hJ y hy
  have A : LF := ⟨hP, hX, hW⟩
  have U := (hP.cas x _ σ G).1 hs
  have hc : (AutomorphicRepresentationsGL.rec' x _ σ).card = n := by
    have := (isRec hP x).dim _ σ G
    rw [Fintype.card_fin, SymmetricPowerDeduction.Loc.parameterDim, Multiset.map_congr rfl (g := fun _ => 1) fun a ha => by
      change ⌊(a.1.1.1 1).re⌋₊ * (a.1.2 + 1) = 1
      rw [(U a ha).1, (U a ha).2 1 (one_mem _)]; simp] at this
    simpa using this
  obtain ⟨a, ha, e⟩ := sat_sort (α := IrrF x) _ hc
  have U' : ∀ i, (a i).1.2 = 0 ∧ IsUnramifiedIrreducible (a i).1.1 := fun i => U _ (Multiset.mem_of_le (e.trans (sat_single _ a)).ge
    (Multiset.mem_map_of_mem _ (Finset.mem_univ i)))
  choose χ hχ hχ' using fun i => chi_ex hW hD hR (U' i).2 (a i).2
  have h1 : ∀ i : BorelBlockIndex n, (chR ((AutomorphicRepresentationsGL.borel n).B i) (χ i)).Good ∧ AutomorphicRepresentationsGL.rec' x _ (chR ((AutomorphicRepresentationsGL.borel n).B i) (χ i)) = {a i} :=
    fun i => ⟨detCharacterRep_good _ (hχ i), (rec_detCharacterRep hP _ (borelBlockEquiv i) (hχ i)).trans ((quasiCharacterParameter_eq_singleton hD (hχ' i)).trans (by
      rw [← (U' i).1]))⟩
  have h2 : ∀ i j : BorelBlockIndex n, i < j → ¬ SymmetricPowerDeduction.Loc.ZelevinskySegmentPrecedes (l := locOf x) (a i) (a j) := fun i j h ⟨_, k, k1, _, k2, _⟩ => by
    have := ha i j h.le
    change (a j).2 - ((((a j).1.2 + 1 : ℕ) : ℝ) - 1) / 2 = (a i).2 - ((((a i).1.2 + 1 : ℕ) : ℝ) - 1) / 2 + k at k2
    rw [(U' i).1, (U' j).1] at k2
    have : (1 : ℝ) ≤ k := by exact_mod_cast k1
    linarith
  obtain ⟨ρ, Gρ, hq⟩ := ((hP.z1 x n (AutomorphicRepresentationsGL.borel n) _).2 a h1 h2).1
  obtain ⟨ε, hε⟩ := (isRec hP x).inj _ _ _ Gρ G (Eq.trans ((isRec hP x).lang n (AutomorphicRepresentationsGL.borel n) _ a ρ h1 h2 Gρ hq) e.symm)
  have hq' : AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun i => chR _ (χ i)) 0) σ := by
    obtain ⟨T, h, h'⟩ := hq
    exact ⟨ε.toLinearMap ∘ₗ T, by rw [Submodule.map_comp, h, Submodule.map_top, LinearEquiv.range],
      fun g f hf => (congrArg ε (h' g f hf)).trans (hε g _)⟩
  have nϖ : ‖ϖ‖ = (qv x.v)⁻¹ := (norm_of_val x.v hϖ).trans (zpow_neg_one _)
  have p0 : ϖ ≠ 0 := norm_pos_iff.1 (nϖ ▸ inv_pos.2 (residueCard_pos₃ _))
  rw [sat_quo χ (ϖ := Units.mk0 ϖ p0) nϖ hg hn hJ hq' y hy, sum_satake_eq_parameterCharacter_frobenius hW ((hP.cas x _ _ (A.good G _)).1 (by
    obtain ⟨y, y0, h⟩ := hs
    refine ⟨y, y0, fun k hk => ?_⟩
    change (‖k.val.det‖ : ℂ) ^ _ • σ.π k y = y
    rw [norm_det_integralGLSubgroup hk, h k hk]; simp)), A.parameterCharacter_rec_twist G]
  congr 1
  obtain ⟨w1, w2, -, w3⟩ := hW.phi x
  have e1 : chP x (AutomorphicRepresentationsGL.rec' x _ σ) (Phi x.k x.P) = ∑ i, (χ i (weilReciprocityMap x ⟨_, w1⟩) : ℂ) := by
    have : chP x (AutomorphicRepresentationsGL.rec' x _ σ) = ∑ i, (a i).1.1.1 * seg x (a i).1.2 (a i).2 :=
      (congrArg (chP x) (e.trans (sat_single _ a))).trans (congrArg Multiset.sum (Multiset.map_map _ _ _))
    rw [this, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← weilCharacter_apply, ← hχ' i, (U' i).1, sat_seg]
  rw [e1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv := hR.val x ⟨_, w1⟩
  rw [w2] at hv
  obtain ⟨γ, hγ, h⟩ := exists_inertia_forall_unit_eq hW hR (Units.mk0 ϖ p0 / weilReciprocityMap x ⟨_, w1⟩) (by
    rw [Units.val_div_eq_div_val, norm_div, norm_of_val x.v hv, Units.val_mk0, norm_of_val x.v hϖ,
      div_self (zpow_ne_zero _ (residueCard_ne_zero₄ _))])
  have := h _ _ _ (hχ' i)
  rw [(U' i).2 γ hγ, _root_.map_div, Units.val_eq_one, div_eq_one] at this
  rw [this, mul_comm, nrm, w2, show GaloisComparison.qq x.k x.P = _ from w3, qv]
  congr 2
  push_cast; ring

end DefiniteUnitaryGroup
end
