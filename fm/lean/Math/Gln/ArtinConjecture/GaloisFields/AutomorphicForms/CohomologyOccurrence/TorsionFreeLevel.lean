import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.StableLattice
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicAvatar.LocalIdeles
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FormCohomologyOccurrence

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem exists_open_torsionFree_subgroup (w : RamanujanSelberg.Pl K) (n : ℕ) : ∃ P : Subgroup (GL (Fin n) (w.adicCompletion K)),
    IsOpen (P : Set (GL (Fin n) (w.adicCompletion K))) ∧ ∀ k ∈ P, IsOfFinOrder k → k = 1 := by
  obtain ⟨p, hp, hpw⟩ := ArtinGaloisProofs.LocalIdeleConjugation.exists_prime_mem w
  let O : Set (GL (Fin n) (w.adicCompletion K)) := {g | ∀ i j, Valued.v (g.val i j -
    (1 : Matrix (Fin n) (Fin n) (w.adicCompletion K)) i j) ≤ Valued.v ((p : w.adicCompletion K) ^ 2)}
  have hp0 : Valued.v.restrict ((p : w.adicCompletion K) ^ 2) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    refine pow_ne_zero _ ?_
    rw [← map_natCast (algebraMap K (w.adicCompletion K))]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hO : O ∈ 𝓝 (1 : GL (Fin n) (w.adicCompletion K)) := by
    refine IsOpen.mem_nhds ?_ (fun i j => by simp)
    simp only [O, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have e : {x : w.adicCompletion K | Valued.v x ≤ Valued.v ((p : w.adicCompletion K) ^ 2)} =
        {x | Valued.v.restrict x ≤ Valued.v.restrict ((p : w.adicCompletion K) ^ 2)} :=
      Set.ext fun x => by
        simp only [Set.mem_ofPred_eq]
        exact (Valuation.restrict_le_iff (Valued.v : Valuation (w.adicCompletion K) _)).symm
    have ho : IsOpen {x : w.adicCompletion K | Valued.v x ≤ Valued.v ((p : w.adicCompletion K) ^ 2)} :=
      e ▸ Valued.isOpen_closedBall (w.adicCompletion K) hp0
    exact ho.preimage ((Units.continuous_val.matrix_elem i j).sub continuous_const)
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL hO
  exact ⟨SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m, SymplecticTransfer.principalCongruenceSubgroupGL_open m, fun k hk hf => UnitaryCusps.GeneralLinearApproximation.congruenceTorsionFree_holds K (Fin n) w p k hp hpw (hm k hk) hf⟩

def evF (w : RamanujanSelberg.Pl K) : FiniteAdeleRing (𝓞 K) K →+* w.adicCompletion K where
  toFun x := x w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def localSubgroupProduct (V : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin n) (w.adicCompletion K))) :
    Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 K) K)) :=
  ⨅ w, (V w).comap (GeneralLinearGroup.map (evF w))

theorem mem_localSubgroupProduct {V : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin n) (w.adicCompletion K))}
    {g : GL (Fin n) (FiniteAdeleRing (𝓞 K) K)} :
    g ∈ localSubgroupProduct V ↔ ∀ w, ∃ h ∈ V w, h.val = fun a b => (g.val a b) w := by
  simp only [localSubgroupProduct, Subgroup.mem_iInf, Subgroup.mem_comap]
  refine forall_congr' fun w => ⟨fun h => ⟨_, h, rfl⟩, fun ⟨h, hm, e⟩ => ?_⟩
  have : GeneralLinearGroup.map (evF w) g = h := Units.ext (Eq.trans rfl e.symm)
  exact this ▸ hm

theorem isOpen_isCompact_of_le_maximalCompact (w : RamanujanSelberg.Pl K) (V : Subgroup (GL (Fin n) (w.adicCompletion K)))
    (ho : IsOpen (V : Set (GL (Fin n) (w.adicCompletion K)))) (hle : V ≤ RamanujanSelberg.KO w n) :
    IsOpen (V : Set (GL (Fin n) (w.adicCompletion K))) ∧ IsCompact (V : Set (GL (Fin n) (w.adicCompletion K))) :=
  ⟨ho, SymplecticTransfer.integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ho) ((RamanujanSelberg.hkL K n w).1 ▸ hle)⟩

set_option synthInstance.maxHeartbeats 200000 in
theorem mul_right_invariant_of_locally_invariant (ψ : RamanujanSelberg.GK K n → ℂ) (hψ : Continuous ψ)
    (V : ∀ v : RamanujanSelberg.Pl K, Subgroup (GL (Fin n) (v.adicCompletion K)))
    (hK : ∀ᶠ v in cofinite, V v = SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (hf : ∀ v, ∀ k ∈ V v, ∀ g, ψ (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k) = ψ g)
    (a : RamanujanSelberg.GK K n) (a1 : a.1 = 1) (a2 : ∀ v, LocalHarmonicAnalysis.NumberFieldFlath.cA v a ∈ V v) (g : RamanujanSelberg.GK K n) : ψ (g * a) = ψ g := by
  by_contra hne
  let c := ψ (g * a)
  let W : Set _ := (fun x => ψ (g * (((1, x) : RamanujanSelberg.GK K n)))) ⁻¹' {c}
  have hW : IsClosed W :=
    isClosed_singleton.preimage (hψ.comp (continuous_const.mul (continuous_const.prodMk continuous_id)))
  obtain ⟨T, hT⟩ := (AutomorphicRepresentationsGL.Loc.Kf_compact.inter_right hW).elim_finite_subfamily_closed
    (fun v : RamanujanSelberg.Pl K => AutomorphicRepresentationsGL.Loc.cp v ⁻¹' {1}) (fun v => isClosed_singleton.preimage (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v))
    (Set.disjoint_iff_inter_eq_empty.2 <| Set.eq_empty_of_forall_notMem fun x ⟨hx, hx'⟩ => hne (by
      have e : x = 1 := AutomorphicRepresentationsGL.Loc.gl_ext fun v => (Set.mem_iInter.1 hx' v).trans (map_one _).symm
      have := hx.2
      simp only [W, Set.mem_preimage, Set.mem_singleton_iff, e] at this
      rw [show (((1, 1) : RamanujanSelberg.GK K n)) = 1 from rfl, mul_one] at this
      exact this.symm))
  let B := T ∪ (Filter.eventually_cofinite.1 hK).toFinset
  have key : ∀ S : Finset (RamanujanSelberg.Pl K), ∀ b : RamanujanSelberg.GK K n, b.1 = 1 → (∀ v, LocalHarmonicAnalysis.NumberFieldFlath.cA v b ∈ V v) →
      (∀ v ∈ B, v ∉ S → LocalHarmonicAnalysis.NumberFieldFlath.cA v b = 1) → ψ (g * b) ≠ c := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro b b1 b2 b3 hc
      have mK : b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := LocalHarmonicAnalysis.NumberFieldFlath.mem_adelicCompact_iff_components.2 ⟨by rw [b1]; exact one_mem _, fun v => by
        by_cases hv : v ∈ B
        · rw [b3 v hv (by simp)]; exact one_mem _
        · have : V v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
            by_contra h
            exact hv (Finset.mem_union_right _ ((Filter.eventually_cofinite.1 hK).mem_toFinset.2 h))
          exact this ▸ b2 v⟩
      refine Set.eq_empty_iff_forall_notMem.1 (Set.disjoint_iff_inter_eq_empty.1 hT) b.2 ⟨⟨(LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 mK).2, ?_⟩, Set.mem_iInter₂.2 fun w hw =>
        b3 w (Finset.mem_union_left _ hw) (by simp)⟩
      show ψ (g * _) = c
      rw [show ((1, b.2) : RamanujanSelberg.GK K n) = b from Prod.ext b1.symm rfl]
      exact hc
    | insert v S hv ih =>
      intro b b1 b2 b3
      let b' : RamanujanSelberg.GK K n := b * (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v (LocalHarmonicAnalysis.NumberFieldFlath.cA v b))⁻¹
      have e : ∀ w, LocalHarmonicAnalysis.NumberFieldFlath.cA w b' = if w = v then 1 else LocalHarmonicAnalysis.NumberFieldFlath.cA w b := fun w => by
        split_ifs with h
        · rw [h]; simp [b', LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_self]
        · simp [b', LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_one_of_ne h]
      have := ih b' (by simp [b', b1, AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) (fun w => by
        rw [e]; split_ifs with h
        · exact one_mem _
        · exact b2 w) (fun w hw hw' => by
        rw [e]; split_ifs with h
        · rfl
        · exact b3 w hw (by simp [h, hw']))
      rwa [← hf v _ (b2 v) (g * b'), show g * b' * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v (LocalHarmonicAnalysis.NumberFieldFlath.cA v b) = g * b by simp [b', mul_assoc]] at this
  exact key B a a1 a2 (fun v hv hv' => absurd hv hv') rfl

theorem adelicGL_right_invariant_of_locally_invariant (φ : RamanujanSelberg.G K n → ℂ) (hφ : Continuous φ)
    (V : ∀ v : RamanujanSelberg.Pl K, Subgroup (GL (Fin n) (v.adicCompletion K))) (hK : ∀ᶠ v in cofinite, V v = RamanujanSelberg.KO v n)
    (hf : ∀ v, ∀ k ∈ V v, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v k) = φ g) (u : GL (Fin n) (FiniteAdeleRing (𝓞 K) K))
    (hu : ∀ w, ∃ k ∈ V w, k.val = fun a b => (u.val a b) w) (h g : RamanujanSelberg.G K n)
    (hh : ∀ a b, (h.val a b).1 = (if a = b then 1 else 0) ∧ (h.val a b).2 = u.val a b) : φ (g * h) = φ g := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  obtain ⟨-, hjF, -⟩ := RamanujanSelberg.isoB K n e he
  obtain ⟨e1, e2, e3⟩ := he h
  have key : ∀ (w : InfinitePlace K) a b, RamanujanSelberg.evI w (h.val a b) = if a = b then 1 else 0 := fun w a b => by
    show (h.val a b).1 w = _
    rw [(hh a b).1]
    split_ifs <;> rfl
  have := mul_right_invariant_of_locally_invariant (fun x => φ (e.symm x)) (hφ.comp e.symm.continuous) V
    (hK.mono fun v h => h.trans (RamanujanSelberg.hkL K n v).1) (fun v k hk x => by
      show φ (e.symm (x * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k)) = φ (e.symm x)
      rw [map_mul, ← hjF, e.symm_apply_apply]
      exact hf v k hk _) (e h) ?_ (fun v => ?_) (e g)
  · simpa only [← map_mul, e.symm_apply_apply] using this
  · refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · rw [e1 w]
      apply Units.ext
      ext a b
      simp only [GeneralLinearGroup.map_apply, Prod.fst_one, Pi.one_apply, Units.val_one, Matrix.one_apply, RingHom.comp_apply, key]
      split_ifs <;> simp
    · rw [e2 w]
      apply Units.ext
      ext a b
      simp only [GeneralLinearGroup.map_apply, Prod.snd_one, Pi.one_apply, Units.val_one, Matrix.one_apply, RingHom.comp_apply, key]
      split_ifs <;> simp
  · obtain ⟨k, hk, hkv⟩ := hu v
    suffices LocalHarmonicAnalysis.NumberFieldFlath.cA v (e h) = k from this ▸ hk
    apply Units.ext
    rw [hkv]
    refine Matrix.ext fun a b => ?_
    show ((e h).2.val a b) v = (u.val a b) v
    rw [e3]
    exact congrArg (fun z : FiniteAdeleRing (𝓞 K) K => z v) (hh a b).2

end ArtinGaloisProofs.FormCohomologyOccurrence
