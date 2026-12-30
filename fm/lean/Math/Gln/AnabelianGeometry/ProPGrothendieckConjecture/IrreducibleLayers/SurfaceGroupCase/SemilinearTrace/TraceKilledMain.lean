import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearTrace.OuterSemilinearAction

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam bc IsNaturalTensorDerivation IsInducedOperator TransformsBy cb)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem j1_ext {Q A : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [TopologicalSpace A] [Zero A] {O : Subgroup Q} (o : IsOpen (O : Set Q)) {f : O → A} (c : Continuous f) :
    ∃ g : Q → A, Continuous g ∧ (∀ y : O, g y = f y) ∧ ∀ y ∉ O, g y = 0 := by
  classical
  refine ⟨fun y => if h : y ∈ O then f ⟨y, h⟩ else 0, continuousOn_univ.1 ?_, fun y => dif_pos y.2, fun y h => dif_neg h⟩
  rw [← Set.union_compl_self (O : Set Q)]
  refine ContinuousOn.union_of_isOpen ?_ (continuousOn_const.congr fun y h => dif_neg h) o (O.isClosed_of_isOpen o).isOpen_compl
  exact continuousOn_iff_continuous_domRestrict.2 (c.congr fun y => Eq.symm (dif_pos (show y.1 ∈ O from y.2)))
theorem j1_of (je : ProPGrothendieck.IR.FirstJetsAtFiniteOrderCharacters) : ProPGrothendieck.IR.J1 := by
  rintro p _ X G - - - w ν T O y₀ l nt cm op hO hl ψ cψ n1 ⟨-, n, hn⟩ h2 k hk B γ on hγ
  obtain ⟨R, _, _, _, _, _, χ, σ, cχ, cs, hs, sp, -, _, _, H⟩ := je p X O n hO
  obtain ⟨f, f1, f2, f3⟩ := H ψ cψ n1 hn
  have l1 : l 1 = 0 := by simpa using hl.2.2 1 O.one_mem 1 O.one_mem
  have c0 : Continuous fun y => (ψ y).fst := continuous_fst.comp cψ
  let ψ' : O →* DualNumber ℂ_[p] := ⟨⟨fun y => ⟨(ψ y).fst, (ψ y).fst * l y⟩, by ext <;> simp [l1]⟩, fun u v => by
    ext
    · exact (congrArg TrivSqZeroExt.fst (map_mul ψ u v)).trans (TrivSqZeroExt.fst_mul _ _)
    · change (ψ (u * v)).fst * l (u * v) = (ψ u).fst * ((ψ v).fst * l v) + (ψ u).fst * l u * (ψ v).fst
      rw [map_mul, TrivSqZeroExt.fst_mul, hl.2.2 _ u.2 _ v.2]; ring⟩
  obtain ⟨f', f1', -⟩ := H ψ' (c0.prodMk (c0.mul (hl.1.comp continuous_subtype_val))) n1 hn
  have := f.toRingHom.domain_nontrivial
  have := IsModuleTopology.isTopologicalRing ℚ_[p] R
  let b := finBasis ℚ_[p] R
  have : T2Space R := .of_injective_continuous b.equivFun.injective (IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap)
  obtain ⟨⟨e, he, ke⟩, kl⟩ := as_to.1 hk
  obtain ⟨r, D, d1, dm, dc, di, d⟩ := j1_co hO χ σ cs hs sp
  obtain ⟨s, A, a1, a2, a3⟩ := d e k ke fun y => j1_fix hO.1 χ cχ fun l c => kl l c y
  obtain ⟨t1, t2⟩ := f3 k A B a1 on (continuous_induced_rng.2 (((continuous_frame_action e).comp continuous_subtype_val).congr fun y => (ke y).symm))
    fun u v => Subtype.ext (by simp [ke])
  obtain rfl : γ = f (D e⁻¹).trace := (a2.map f).mul_right_cancel (by rw [← map_mul, a3, map_pow, t1, t2, hγ, f2])
  have z := j1_tr σ b cs nt D d1 dm dc _ s fun ρ c h => cm _ ρ ⟨c, fun e m => (di e 1 O.one_mem (by rw [map_one]; exact m)).elim (h e),
    Filter.mem_of_superset (hO.1.mem_nhds O.one_mem) fun q m => (di _ q m (X.inn 1 q).2.1).elim (h _)⟩ _ (inv_mem he)
  obtain ⟨cd, du⟩ := continuous_dualMatrixRep_and_neg_transpose nt (j1_cs σ b cs)
  choose φ p1 p2 p3 using fun i => j1_ext hO.1 ((IsModuleTopology.continuous_of_linearMap (b.coord i)).comp cχ)
  replace p2 (i) (y : O) : φ i y = b.repr (χ y) i := p2 i y
  obtain ⟨g, g1, g2, g3⟩ := j1_ext hO.1 c0
  have lc : IsLocallyConstant g := by
    have fin : (Set.range g).Finite := ((Polynomial.nthRootsFinset (p ^ n) (1 : ℂ_[p])).finite_toSet.insert 0).subset (by
      rintro _ ⟨q, rfl⟩
      by_cases m : q ∈ O
      · exact .inr ((Polynomial.mem_nthRootsFinset (pow_pos (Fact.out : p.Prime).pos n) 1).2 ((congrArg (· ^ p ^ n) (g2 ⟨q, m⟩)).trans (hn _)))
      · exact .inl (g3 q m))
    have := fin.to_subtype
    exact ((IsLocallyConstant.iff_continuous _).2 g1.rangeFactorization).comp Subtype.val
  have tf : TransformsBy (dualMatrixRep₂ (j1M b (ringActionEnd σ))) φ := ⟨cd, fun i => ⟨p1 i, fun e q => by
    by_cases m : q ∈ O
    · rw [p2 i ⟨_, hO.2 _ (continuous_frame_action e⁻¹) _ m⟩, ← hs e⁻¹ ⟨q, m⟩ _ rfl]
      simp only [fun i => p2 i ⟨q, m⟩]
      exact (congrFun (LinearMap.toMatrix_mulVec_repr b b (σ e⁻¹).toLinearMap (χ ⟨q, m⟩)) i).symm
    · rw [p3 i _ fun h => m (by simpa using hO.2 _ (continuous_frame_action e) _ h)]
      simp [p3 _ q m]⟩⟩
  have sn (F : R →ₐ[ℚ_[p]] DualNumber ℂ_[p]) (a) : (F a).snd = b.constr ℚ_[p] (fun i => (F (b i)).snd) a := by
    conv_lhs => rw [← b.sum_repr a, map_sum, TrivSqZeroExt.snd_sum]
    simp
  have ce (c) (y : O) : cb φ c y = b.constr ℚ_[p] c (χ y) := by simp [cb, p2]
  have o := op _ _ _ tf fun i => (f' (b i)).snd
  rw [show cb φ _ = g * l from funext fun q => by
    by_cases m : q ∈ O
    · rw [ce _ ⟨q, m⟩, ← sn, f1', Pi.mul_apply, g2 ⟨q, m⟩]; rfl
    · simp [cb, p3 _ q m, g3 q m], j1_lc nt op hO.1 hl lc] at o
  rw [sn, LinearMap.ext_on_range sp fun y => show b.constr ℚ_[p] (fun i => (f (b i)).snd) (χ y) = b.constr ℚ_[p] (ν _ (dualMatrixRep₂ (j1M b (ringActionEnd σ))) *ᵥ fun i => (f' (b i)).snd) (χ y) by rw [← sn, f1, h2, ← ce, ← o, Pi.mul_apply, g2]]
  simp only [Basis.constr_apply_fintype, mulVec, dotProduct, du, Finset.smul_sum, ← smul_mul_assoc, Basis.equivFun_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by simp only [← Finset.sum_mul, smul_neg, Finset.sum_neg_distrib, z, neg_zero, zero_mul]
end ProPGrothendieck.IR
