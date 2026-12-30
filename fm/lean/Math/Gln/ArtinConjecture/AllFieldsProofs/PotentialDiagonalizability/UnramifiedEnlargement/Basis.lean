import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnramifiedEnlargement.RootsOfUnity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedExtensionBasis
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy Polynomial Matrix
open scoped IntermediateField
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def OO : Subring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  mul_mem' {a b} ha hb := by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb

theorem mem_integers_iff_norm_le_one₂₂ {x : PadicAlgCl p} : x ∈ OO p ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem galois_norm_algEquiv_apply₂ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (z : PadicAlgCl p) : ‖σ z‖ = ‖z‖ :=
  (spectralNorm_eq_of_equiv (σ.restrictScalars ℚ_[p]) z).symm

theorem repr_adj (K : IntermediateField ℚ_[p] (PadicAlgCl p)) {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N)
    {ω : PadicAlgCl p} (hω : ω ^ N = 1) {z : PadicAlgCl p} (hz : z ∈ K⟮ω⟯) :
    ∃ (n : ℕ) (c : Fin n → PadicAlgCl p), (∀ i, c i ∈ K) ∧ z = ∑ i, c i * ω ^ (i : ℕ) ∧
      (‖z‖ ≤ 1 → ∀ i, ‖c i‖ ≤ 1) := by
  classical
  have hint : IsIntegral K ω := (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ω).tower_top
  let pb := IntermediateField.adjoin.powerBasis hint
  let zz : K⟮ω⟯ := ⟨z, hz⟩
  let c : Fin pb.dim → PadicAlgCl p := fun i => ((pb.basis.repr zz i : K) : PadicAlgCl p)
  have cK : ∀ i, c i ∈ K := fun i => (pb.basis.repr zz i).2
  have hz' : ∀ (f : PadicAlgCl p →ₐ[K] PadicAlgCl p), f z = ∑ i, c i * f ω ^ (i : ℕ) := by
    intro f
    have h := congrArg (fun y : K⟮ω⟯ => f (y : PadicAlgCl p)) (pb.basis.sum_repr zz)
    rw [← h]
    simp only [AddSubmonoidClass.coe_finsetSum, map_sum, PowerBasis.coe_basis, Algebra.smul_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow, IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.AdjoinSimple.coe_gen]
    congr 1
    exact f.commutes (pb.basis.repr zz i)
  refine ⟨pb.dim, c, cK, hz' (AlgHom.id _ _), fun h1 => ?_⟩
  set g := minpoly K ω with hg
  have gdvd : g ∣ X ^ N - 1 := minpoly.dvd K ω (by simp [hω])
  have girr : Irreducible g := minpoly.irreducible hint
  have gmon : g.Monic := minpoly.monic hint
  set g' := g.map (algebraMap K (PadicAlgCl p)) with hg'
  have nod : g'.roots.Nodup := Polynomial.nodup_roots girr.separable.map
  set rs := g'.roots.toFinset with hrs
  have hcard : rs.card = pb.dim := by
    rw [hrs, Multiset.toFinset_card_of_nodup nod, IsAlgClosed.card_roots_eq_natDegree, hg', natDegree_map,
      IntermediateField.adjoin.powerBasis_dim]
  let ρ : Fin pb.dim → PadicAlgCl p := fun k => (rs.equivFin.symm (Fin.cast hcard.symm k) : PadicAlgCl p)
  have ρinj : Function.Injective ρ := fun a b h =>
    Fin.cast_injective _ (rs.equivFin.symm.injective (Subtype.ext h))
  have ρmem : ∀ k, ρ k ∈ rs := fun k => (rs.equivFin.symm (Fin.cast hcard.symm k)).2
  have ρroot : ∀ k, aeval (ρ k) g = 0 := fun k => by
    have := ρmem k
    rw [hrs, Multiset.mem_toFinset, mem_roots_map_of_injective (algebraMap K (PadicAlgCl p)).injective
      gmon.ne_zero] at this
    rwa [aeval_def]
  have ρN : ∀ k, ρ k ^ N = 1 := fun k => by
    have := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero gdvd (ρroot k)
    simpa [sub_eq_zero] using this
  have ρconj : ∀ k, ∃ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, σ ω = ρ k := fun k => by
    have e : minpoly K (ρ k) = minpoly K ω :=
      (minpoly.eq_of_irreducible_of_monic girr (ρroot k) gmon).symm
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (PadicAlgCl p)).1 e
    exact ⟨σ, hσ⟩
  choose σ hσ using ρconj
  set e : Fin pb.dim → PadicAlgCl p := fun k => σ k z with he
  have enorm : ∀ k, ‖e k‖ ≤ 1 := fun k => by rw [he, galois_norm_algEquiv_apply₂]; exact h1
  have eV : Matrix.vandermonde ρ *ᵥ c = e := by
    funext k
    show _ = (σ k : PadicAlgCl p →ₐ[K] PadicAlgCl p) z
    rw [hz', Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.vandermonde_apply, mul_comm, AlgEquiv.coe_algHom, hσ]
  have dnorm : ‖(Matrix.vandermonde ρ).det‖ = 1 := by
    rw [Matrix.det_vandermonde, norm_prod]
    refine Finset.prod_eq_one fun a _ => ?_
    rw [norm_prod]
    refine Finset.prod_eq_one fun b hb => ?_
    exact norm_sub_rootOfUnity_eq_one hN hp (ρN b) (ρN a) fun h => (ne_of_lt (Finset.mem_Ioi.1 hb)) (ρinj h).symm
  let Vo : Matrix (Fin pb.dim) (Fin pb.dim) (OO p) :=
    Matrix.vandermonde fun k => ⟨ρ k, (mem_integers_iff_norm_le_one₂₂.2 (norm_rootOfUnity₂ hN (ρN k)).le)⟩
  have hVo : (OO p).subtype.mapMatrix Vo = Matrix.vandermonde ρ := by
    ext a b
    simp [Vo, Matrix.vandermonde_apply]
  have adjInt : ∀ a b, ‖(Matrix.vandermonde ρ).adjugate a b‖ ≤ 1 := fun a b => by
    rw [← hVo, ← RingHom.map_adjugate]
    exact ((Vo.adjugate a b)).2
  have key : (Matrix.vandermonde ρ).adjugate *ᵥ e = (Matrix.vandermonde ρ).det • c := by
    rw [← eV, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  intro i
  have ki := congrFun key i
  rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at ki
  have : ‖(Matrix.vandermonde ρ).det * c i‖ ≤ 1 := by
    rw [← ki]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (adjInt i k) (norm_nonneg _) (enorm k)
  rwa [norm_mul, dnorm, one_mul] at this

end ArtinAllFieldsProofs.UnramifiedExtensionBasis
