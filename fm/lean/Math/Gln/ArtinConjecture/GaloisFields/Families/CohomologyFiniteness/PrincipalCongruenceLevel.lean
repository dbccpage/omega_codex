import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.StableLattice
import Gln.ForMathlib.Compatibility.Lemmas
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace ArtinGaloisProofs.ArithmeticGroupFiniteComplex
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL.Loc (Kf mem_Kf cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ gl_ext continuous_localComponent₂ eventually_localComponent_mem_integral₂ Kf_compact)
section glob
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem mem_prodGL {J : ∀ w : Pl K, Subgroup (GL (Fin N) (Fv K w))} {x : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)} :
    x ∈ ArithmeticGroupCohomology.prodGL J ↔ ∀ w, cp w x ∈ J w := Subgroup.mem_iInf

theorem conj_ind (S : Finset (Pl K)) : ∀ U : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)),
    (∀ v, ∃ T : Finset (GL (Fin N) (Fv K v)), ∀ u ∈ U, ∃ t ∈ T, t⁻¹ * cp v u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) →
    (∀ v ∉ S, ∀ u ∈ U, cp v u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) →
    ∃ h : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), ∀ u ∈ U, h⁻¹ * u * h ∈ Kf K (Fin N) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro U _ hS
    refine ⟨1, fun u hu => ?_⟩
    simpa using mem_Kf.2 fun v => hS v (Finset.notMem_empty v) u hu
  | insert a S ha ih =>
    intro U hT hS
    obtain ⟨T, hTa⟩ := hT a
    obtain ⟨g, hg⟩ := loc_conj a (U.map (cp a)) T (by
      rintro _ ⟨u, hu, rfl⟩; exact hTa u hu)
    set j : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) := (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL a g).2 with hj
    have ex : ∀ x : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), x = j⁻¹ * (j * x * j⁻¹) * j := fun x => by group
    have hxa : ∀ x, cp a x = g⁻¹ * cp a (j * x * j⁻¹) * g := by
      intro x
      conv_lhs => rw [ex x]
      rw [map_mul, map_mul, map_inv, hj, cp_jF_snd]
    have hxn : ∀ x, ∀ v, v ≠ a → cp v x = cp v (j * x * j⁻¹) := by
      intro x v h
      conv_lhs => rw [ex x]
      rw [map_mul, map_mul, map_inv, hj, localComponent_finiteEmbedding_of_ne₂ h]; simp
    have hU' : ∀ x ∈ U.comap (MulAut.conj j).toMonoidHom, j * x * j⁻¹ ∈ U := fun x hx' => by
      have := Subgroup.mem_comap.1 hx'
      rwa [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
    have ha' : ∀ x ∈ U.comap (MulAut.conj j).toMonoidHom, cp a x ∈ SymplecticTransfer.IntegralGLSubgroup a (Fin N) := by
      intro x hx'
      rw [hxa x]
      exact hg _ ⟨_, hU' x hx', rfl⟩
    have h1 : ∀ v, ∃ T : Finset (GL (Fin N) (Fv K v)), ∀ x ∈ U.comap (MulAut.conj j).toMonoidHom,
        ∃ t ∈ T, t⁻¹ * cp v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := by
      intro v
      by_cases hv : v = a
      · subst hv
        exact ⟨{1}, fun x hx' => ⟨1, Finset.mem_singleton_self _, by rw [inv_one, one_mul]; exact ha' x hx'⟩⟩
      · obtain ⟨T', hT'⟩ := hT v
        refine ⟨T', fun x hx' => ?_⟩
        rw [hxn x v hv]
        exact hT' _ (hU' x hx')
    have h2 : ∀ v ∉ S, ∀ x ∈ U.comap (MulAut.conj j).toMonoidHom, cp v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := by
      intro v hv x hx'
      by_cases hva : v = a
      · subst hva; exact ha' x hx'
      · rw [hxn x v hva]
        exact hS v (fun hm => (Finset.mem_insert.1 hm).elim hva hv) _ (hU' x hx')
    obtain ⟨h', hh'⟩ := ih (U.comap (MulAut.conj j).toMonoidHom) h1 h2
    refine ⟨j * h', fun u hu => ?_⟩
    have hm : j⁻¹ * u * j ∈ U.comap (MulAut.conj j).toMonoidHom := by
      rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      have e : j * (j⁻¹ * u * j) * j⁻¹ = u := by group
      rw [e]; exact hu
    have := hh' _ hm
    convert this using 1
    group

theorem conj_cpt (U : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) (hU : IsCompact (U : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)))) :
    ∃ h : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), ∀ u ∈ U, h⁻¹ * u * h ∈ Kf K (Fin N) := by
  classical
  obtain ⟨T, -, hT⟩ := SymplecticTransfer.cover_cosets (J := Kf K (Fin N)) ModularityOverCMFields.PGLTwoReductionCM.Kf_open hU
  refine conj_ind (T.biUnion fun t => (Filter.eventually_cofinite.1 (eventually_localComponent_mem_integral₂ (ι := Fin N) t)).toFinset) U
    (fun v => ⟨T.image (cp v), fun u hu => ?_⟩) (fun v hv u hu => ?_)
  · obtain ⟨t, ht, hk⟩ := hT u hu
    exact ⟨cp v t, Finset.mem_image_of_mem _ ht, by rw [← map_inv, ← map_mul]; exact mem_Kf.1 hk v⟩
  · obtain ⟨t, ht, hk⟩ := hT u hu
    have e : u = t * (t⁻¹ * u) := by group
    rw [e, map_mul]
    refine mul_mem ?_ (mem_Kf.1 hk v)
    by_contra hc
    exact hv (Finset.mem_biUnion.2 ⟨t, ht, (Set.Finite.mem_toFinset _).2 hc⟩)

open scoped Classical in
def PrincipalCongruenceLocalLevel (p : Finset (Pl K) × ℕ) (v : Pl K) : Subgroup (GL (Fin N) (Fv K v)) :=
  if v ∈ p.1 then SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin N) p.2 else SymplecticTransfer.IntegralGLSubgroup v (Fin N)

theorem principalCongruenceLocalLevel_le (p : Finset (Pl K) × ℕ) (v : Pl K) : PrincipalCongruenceLocalLevel (N := N) p v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := by
  unfold PrincipalCongruenceLocalLevel; split_ifs
  · exact fun g hg => (SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 hg).1
  · exact le_rfl

theorem principalCongruenceLocalLevel_isLevel (p : Finset (Pl K) × ℕ) : ArithmeticGroupCohomology.IsLev (PrincipalCongruenceLocalLevel (N := N) p) := by
  refine ⟨fun v => ⟨?_, principalCongruenceLocalLevel_le p v⟩, p.1.finite_toSet.subset fun v hv => by_contra fun h => hv (if_neg h)⟩
  unfold PrincipalCongruenceLocalLevel; split_ifs
  · exact SymplecticTransfer.principalCongruenceSubgroupGL_open _
  · exact SymplecticTransfer.integralGLSubgroup_open

theorem principalCongruenceSubgroupGL_inter (v : Pl K) (y : GL (Fin N) (Fv K v)) (h : ∀ m, y ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin N) m) : y = 1 := by
  by_contra hy
  have ho : ({y}ᶜ : Set (GL (Fin N) (Fv K v))) ∈ 𝓝 1 :=
    isOpen_compl_singleton.mem_nhds (fun e => hy (Set.mem_singleton_iff.1 e).symm)
  obtain ⟨m, -, hm⟩ := SymplecticTransfer.principalCongruenceSubgroupGL_basis.mem_iff.1 ho
  exact hm (h m) rfl

theorem open_lev (V : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) (hV : IsOpen (V : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)))) :
    ∃ J : ∀ w : Pl K, Subgroup (GL (Fin N) (Fv K w)), ArithmeticGroupCohomology.IsLev J ∧ ArithmeticGroupCohomology.prodGL J ≤ V := by
  classical
  have hdir : Directed (· ⊇ ·) fun p : Finset (Pl K) × ℕ => (ArithmeticGroupCohomology.prodGL (PrincipalCongruenceLocalLevel (N := N) p) : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) := by
    intro p q
    refine ⟨(p.1 ∪ q.1, max p.2 q.2), ?_, ?_⟩ <;>
    · intro x hx
      rw [SetLike.mem_coe, mem_prodGL] at hx ⊢
      intro w
      have hw := hx w
      unfold PrincipalCongruenceLocalLevel at hw ⊢
      split_ifs at hw ⊢ with h1 h2
      · exact SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega) hw
      · exact absurd (Finset.mem_union.2 (by tauto)) h2
      · exact (SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 hw).1
      · exact hw
  have hcpt : ∀ p : Finset (Pl K) × ℕ, IsCompact (ArithmeticGroupCohomology.prodGL (PrincipalCongruenceLocalLevel (N := N) p) : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) := by
    intro p
    refine Kf_compact.of_isClosed_subset
      ((ArithmeticGroupCohomology.prodGL (PrincipalCongruenceLocalLevel (N := N) p)).isClosed_of_isOpen (ModularityOverCMFields.PGLTwoReductionCM.prodGL_open (principalCongruenceLocalLevel_isLevel p))) fun x hx => ?_
    rw [SetLike.mem_coe, mem_prodGL] at hx
    exact mem_Kf.2 fun w => principalCongruenceLocalLevel_le p w (hx w)
  obtain ⟨p, hp⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact hdir hcpt (U := (V : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)))) (by
    intro x hx
    have h1 : x = 1 := by
      refine gl_ext fun w => ?_
      rw [map_one]
      refine principalCongruenceSubgroupGL_inter w _ fun m => ?_
      have := Set.mem_iInter.1 hx ({w}, m)
      rw [SetLike.mem_coe, mem_prodGL] at this
      have hw := this w
      unfold PrincipalCongruenceLocalLevel at hw
      rwa [if_pos (Finset.mem_singleton_self w)] at hw
    rw [h1]; exact hV.mem_nhds V.one_mem)
  exact ⟨PrincipalCongruenceLocalLevel p, principalCongruenceLocalLevel_isLevel p, hp⟩

end glob
end ArtinGaloisProofs.ArithmeticGroupFiniteComplex
