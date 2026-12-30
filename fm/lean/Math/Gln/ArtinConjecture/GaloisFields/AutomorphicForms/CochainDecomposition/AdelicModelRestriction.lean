import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CochainDecomposition.FixedVectorsTensor
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CochainDecomposition.LocalComponent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Irreducibility
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
open ArithmeticGroupCohomology (localToAdelicGL localComponentGL prodGL dbl)
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
noncomputable section
namespace ArtinGaloisProofs.IsotypicCochainTensor
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A)

theorem cG_surj {N n : ℕ} (h : N = n + 1) (R : Type) [CommRing R] : Function.Surjective (cG h R) := by
  subst h
  exact fun g => ⟨g, Units.ext (by ext; simp [cG])⟩

theorem cG_inj {N n : ℕ} (h : N = n + 1) (R : Type) [CommRing R] : Function.Injective (cG h R) := by
  subst h
  have e : ∀ g, cG (rfl : n + 1 = n + 1) R g = g := fun g => Units.ext (by ext; simp [cG])
  exact fun a b hab => by rwa [e, e] at hab

def jj (w : RamanujanSelberg.Pl D.K) : GL (Fin D.N) (w.adicCompletion D.K) →* AutomorphicCohomology.GfN D.K M.n :=
  ((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.symm.toMonoidHom.comp (localToAdelicGL w)).comp (cG M.hN _)

def cc (x : AutomorphicCohomology.GfN D.K M.n) (w : RamanujanSelberg.Pl D.K) : GL (Fin (M.n + 1)) (w.adicCompletion D.K) :=
  localComponentGL w (AutomorphicCohomology.eN D.K M.n x)

theorem cc_mul (x y : AutomorphicCohomology.GfN D.K M.n) (w : RamanujanSelberg.Pl D.K) : cc M (x * y) w = cc M x w * cc M y w := by
  simp [cc]

theorem cc_inv (x : AutomorphicCohomology.GfN D.K M.n) (w : RamanujanSelberg.Pl D.K) : cc M x⁻¹ w = (cc M x w)⁻¹ := by
  simp [cc]

theorem component_localEmbedding_self (w : RamanujanSelberg.Pl D.K) (g : GL (Fin D.N) (w.adicCompletion D.K)) : cc M (jj M w g) w = cG M.hN _ g := by
  show localComponentGL w (UnitaryTraceFormula.e0 D.K (M.n + 1) ((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.symm (localToAdelicGL w (cG M.hN _ g)))) = _
  rw [show UnitaryTraceFormula.e0 D.K (M.n + 1) ((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.symm (localToAdelicGL w (cG M.hN _ g))) = localToAdelicGL w (cG M.hN _ g)
    from (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.apply_symm_apply _]
  exact AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc w _

theorem component_localEmbedding_of_ne {w w' : RamanujanSelberg.Pl D.K} (h : w' ≠ w) (g : GL (Fin D.N) (w.adicCompletion D.K)) : cc M (jj M w g) w' = 1 := by
  show localComponentGL w' (UnitaryTraceFormula.e0 D.K (M.n + 1) ((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.symm (localToAdelicGL w (cG M.hN _ g)))) = _
  rw [show UnitaryTraceFormula.e0 D.K (M.n + 1) ((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.symm (localToAdelicGL w (cG M.hN _ g))) = localToAdelicGL w (cG M.hN _ g)
    from (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.apply_symm_apply _]
  exact AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc_ne h _

theorem cc_ext {x y : AutomorphicCohomology.GfN D.K M.n} (h : ∀ w, cc M x w = cc M y w) : x = y :=
  (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.injective (AutomorphicRepresentationsGL.Loc.gl_ext h)

theorem comm_triv {w : RamanujanSelberg.Pl D.K} {x : AutomorphicCohomology.GfN D.K M.n} (h : cc M x w = 1) (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    Commute x (jj M w g) := cc_ext M fun u => by
  rw [cc_mul, cc_mul]
  by_cases e : u = w
  · subst e; rw [h, one_mul, mul_one]
  · rw [component_localEmbedding_of_ne M e, one_mul, mul_one]

theorem decomp (x : AutomorphicCohomology.GfN D.K M.n) (w : RamanujanSelberg.Pl D.K) : ∃ g r, x = jj M w g * r ∧ cG M.hN _ g = cc M x w ∧
    cc M r w = 1 ∧ ∀ u ≠ w, cc M r u = cc M x u := by
  obtain ⟨g, hg⟩ := cG_surj M.hN _ (cc M x w)
  refine ⟨g, (jj M w g)⁻¹ * x, by simp, hg, ?_, fun u hu => ?_⟩
  · rw [cc_mul, cc_inv, component_localEmbedding_self, hg, inv_mul_cancel]
  · rw [cc_mul, cc_inv, component_localEmbedding_of_ne M hu, inv_one, one_mul]

def PP (i : ℕ) : Submodule ℂ M.u.M.Y :=
  (Submodule.pi Set.univ fun _ => M.Zs).comap M.u.i ⊓
    ⨅ (p : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) (_ : p.1.card ≠ i), LinearMap.ker ((LinearMap.proj p).comp M.u.i)

theorem action_mem_invariantSubspace (i : ℕ) (x : AutomorphicCohomology.GfN D.K M.n) {y : M.u.M.Y} (hy : y ∈ PP M i) : M.u.M.π x y ∈ PP M i := by
  obtain ⟨⟨-, hinv⟩, -⟩ := (M.u.spectralCorrespondence₂.irr _ _ M.cor).1
  refine ⟨fun p _ => ?_, ?_⟩
  · rw [M.u.harm.eqv]
    exact hinv _ _ (hy.1 p trivial)
  · refine (Submodule.mem_iInf _).2 fun p => (Submodule.mem_iInf _).2 fun hp => LinearMap.mem_ker.2 ?_
    show M.u.i (M.u.M.π x y) p = 0
    have h0 := hy.2
    simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply] at h0
    rw [M.u.harm.eqv, h0 p hp, map_zero]

def invariantSubspaceRep (i : ℕ) : Representation ℂ (AutomorphicCohomology.GfN D.K M.n) (PP M i) where
  toFun x := (M.u.M.π x).restrict fun y hy => action_mem_invariantSubspace M i x hy
  map_one' := LinearMap.ext fun y => Subtype.ext (by simp)
  map_mul' x z := LinearMap.ext fun y => Subtype.ext (by simp)

theorem restrictedRep_apply₂ (i : ℕ) (x : AutomorphicCohomology.GfN D.K M.n) (y : PP M i) : (invariantSubspaceRep M i x y : M.u.M.Y) = M.u.M.π x y := rfl

def InLev (x : AutomorphicCohomology.GfN D.K M.n) : Prop := ∀ w, cc M x w ∈ (Uw w).map (cG M.hN _)

theorem inLev_jj_of_mem_localLevel {w : RamanujanSelberg.Pl D.K} {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ Uw w) : InLev M (jj M w g) := fun u => by
  by_cases e : u = w
  · subst e; rw [component_localEmbedding_self]; exact ⟨g, hg, rfl⟩
  · rw [component_localEmbedding_of_ne M e]; exact one_mem _

theorem mem_K (x : AutomorphicCohomology.GfN D.K M.n) : x ∈ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K ↔ InLev M x := by
  show AutomorphicCohomology.eN D.K M.n x ∈ M.L.K ↔ _
  rw [M.hL]
  simp [ArithmeticGroupCohomology.Level.triv, ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf, InLev, cc]

theorem chi_one (k : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K) : ((AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).χ k : ℂ) = 1 := by
  have : ∀ (L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa D.K (M.n + 1))) (U : Subgroup _), L = ArithmeticGroupCohomology.Level.triv ℂ U → ∀ k : L.K, (L.χ k : ℂ) = 1 := by
    rintro L U rfl k; simp [ArithmeticGroupCohomology.Level.triv]
  exact this M.L _ M.hL ⟨AutomorphicCohomology.eN D.K M.n k.1, k.2⟩

theorem mem_X3 (i : ℕ) (y : M.u.M.Y) : y ∈ X3 M i ↔ y ∈ PP M i ∧ ∀ x, InLev M x → M.u.M.π x y = y := by
  simp only [X3, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, chi_one, one_smul, sub_eq_zero]
  refine and_congr (by simp [PP, Submodule.mem_iInf]) ⟨fun h x hx => h ⟨x, (mem_K M x).2 hx⟩, fun h k => h _ ((mem_K M k.1).1 k.2)⟩

def orbSum {G : Type} [Group G] (U : Subgroup G) (t : G) : MonoidAlgebra ℂ G :=
  ∑ᶠ q ∈ MulAction.orbit U (t : G ⧸ U), MonoidAlgebra.single (Quotient.out q) 1

theorem orb_apply {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (U : Subgroup G) (t : G) (hf : (MulAction.orbit U (t : G ⧸ U)).Finite) (y : V) :
    ρ.asAlgebraHom (orbSum U t) y = ∑ q ∈ hf.toFinset, ρ q.out y := by
  rw [orbSum, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, LinearMap.sum_apply]
  simp [Representation.asAlgebraHom_single]

theorem perm {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (U : Subgroup G) (t : G) (hf : (MulAction.orbit U (t : G ⧸ U)).Finite) {y : V} (hy : ∀ u ∈ U, ρ u y = y)
    {u : G} (hu : u ∈ U) : ρ u (∑ q ∈ hf.toFinset, ρ q.out y) = ∑ q ∈ hf.toFinset, ρ q.out y := by
  rw [map_sum]
  refine Finset.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : U)) (fun h => ?_) (fun h _ => ?_)
  · simp only [Set.Finite.mem_toFinset, MulAction.toPerm_apply]
    rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff, MulAction.orbit_smul]
  · have e : MulAction.toPerm (⟨u, hu⟩ : U) h = ((u * h.out : G) : G ⧸ U) := by
      conv_lhs => rw [← QuotientGroup.out_eq' h]
      rfl
    rw [e]
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul U (u * h.out)
    erw [hv]
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hy _ v.2]

theorem asAlgebraHom_heckeElement_apply (w : RamanujanSelberg.Pl D.K) (t : GL (Fin D.N) (w.adicCompletion D.K))
    (hf : (MulAction.orbit (Uw w) (t : GL (Fin D.N) (w.adicCompletion D.K) ⧸ Uw w)).Finite) {y : M.u.M.Y}
    (hy : ∀ u ∈ Uw w, M.u.M.π (jj M w u) y = y) :
    M.u.M.π.asAlgebraHom (hkG M w t) y = ∑ q ∈ hf.toFinset, M.u.M.π (jj M w q.out) y := by
  let c := cG M.hN (w.adicCompletion D.K)
  let F : GL (Fin D.N) (w.adicCompletion D.K) ⧸ Uw w → _ ⧸ (Uw w).map c :=
    fun q => ((c q.out : _) : _ ⧸ (Uw w).map c)
  have Fmk : ∀ g : GL (Fin D.N) (w.adicCompletion D.K), F (g : _ ⧸ Uw w) = ((c g : _) : _ ⧸ (Uw w).map c) := fun g => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (Uw w) g
    show ((c (Quotient.out (g : GL (Fin D.N) (w.adicCompletion D.K) ⧸ Uw w)) : _) : _ ⧸ (Uw w).map c) = _
    erw [hu]
    rw [QuotientGroup.eq, map_mul, mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem ⟨u, u.2, rfl⟩
  have Finj : Function.Injective F := fun p q h => by
    obtain ⟨u, hu, e⟩ := QuotientGroup.eq.1 h
    rw [← map_inv, ← map_mul] at e
    rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' q, QuotientGroup.eq]
    exact cG_inj M.hN _ e ▸ hu
  have him : MulAction.orbit ((Uw w).map c) ((c t : _) : _ ⧸ (Uw w).map c) = F '' MulAction.orbit (Uw w) (t : _ ⧸ Uw w) := by
    ext z
    constructor
    · rintro ⟨⟨_, u, hu, rfl⟩, rfl⟩
      refine ⟨_, ⟨⟨u, hu⟩, rfl⟩, ?_⟩
      show F ((u * t : _) : _ ⧸ Uw w) = _
      rw [Fmk, map_mul]
      rfl
    · rintro ⟨_, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
      refine ⟨⟨c u, u, hu, rfl⟩, ?_⟩
      show _ = F ((u * t : _) : _ ⧸ Uw w)
      rw [Fmk, map_mul]
      rfl
  unfold hkG ArithmeticGroupCohomology.dbl
  erw [him, finsum_mem_image Finj.injOn]
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨⟨_, v, hv, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul ((Uw w).map c) (c q.out)
  rw [Representation.asAlgebraHom_single, one_smul]
  show M.u.M.π (((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.symm.toMonoidHom.comp (localToAdelicGL w)) (Quotient.out (F q))) y = _
  erw [e]
  rw [← map_mul c]
  show M.u.M.π (jj M w (q.out * v)) y = _
  rw [map_mul, map_mul, Module.End.mul_apply, hy v hv]

theorem X3_inv (i : ℕ) (w : RamanujanSelberg.Pl D.K) (t : GL (Fin D.N) (w.adicCompletion D.K))
    (hf : (MulAction.orbit (Uw w) (t : GL (Fin D.N) (w.adicCompletion D.K) ⧸ Uw w)).Finite) {y : M.u.M.Y}
    (hy : y ∈ X3 M i) : M.u.M.π.asAlgebraHom (hkG M w t) y ∈ X3 M i := by
  obtain ⟨hP, hK⟩ := (mem_X3 M i y).1 hy
  have hU : ∀ u ∈ Uw w, M.u.M.π (jj M w u) y = y := fun u hu => hK _ (inLev_jj_of_mem_localLevel M hu)
  rw [asAlgebraHom_heckeElement_apply M w t hf hU, mem_X3]
  refine ⟨Submodule.sum_mem _ fun q _ => action_mem_invariantSubspace M i _ hP, fun x hx => ?_⟩
  obtain ⟨g, r, rfl, hg, hr, hru⟩ := decomp M x w
  obtain ⟨u, hu, e⟩ := hx w
  rw [← hg] at e
  obtain rfl := cG_inj M.hN _ e
  have hrL : InLev M r := fun v => by
    by_cases h : v = w
    · subst h; rw [hr]; exact one_mem _
    · rw [hru v h]; exact hx v
  rw [map_mul, Module.End.mul_apply, map_sum]
  have : ∀ q : GL (Fin D.N) (w.adicCompletion D.K) ⧸ Uw w, M.u.M.π r (M.u.M.π (jj M w q.out) y) = M.u.M.π (jj M w q.out) y :=
    fun q => by
      rw [← Module.End.mul_apply, ← map_mul, (comm_triv M hr q.out).eq, map_mul, Module.End.mul_apply, hK r hrL]
  rw [Finset.sum_congr rfl fun q _ => this q]
  exact perm (M.u.M.π.comp (jj M w)) (Uw w) t hf hU hu

end ArtinGaloisProofs.IsotypicCochainTensor
