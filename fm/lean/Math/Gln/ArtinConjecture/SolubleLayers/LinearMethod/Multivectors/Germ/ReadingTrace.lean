import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.ReadingDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.HeckeOperator
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.CentralAction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.Trace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.MirabolicTest.MirabolicMonoid
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors.GermScalars
open Loc
open Op hiding Level
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Fam.Source B} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔰.𝔈 (𝒦 v)} {N : ℕ}
  {X : Frame 𝔰.Q K 𝒦} {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {S : Set (RamanujanSelberg.Pl K)} {Z : Zeta F N 𝔰.𝔭 X} {Λ : ∀ v, Line (𝒦 v) N}

theorem mem_J_iff {v} (max : (Λ v).IsMax) (a : FiniteAdelicGeneralLinear₂ K N) : a.map (X.π v) ∈ (Λ v).J ↔ ArtinGalois.Z.cpt (X.pl v) a ∈ RamanujanSelberg.KO _ N := by
  rw [MirabolicTest.mem_maximalCompact_iff_integral_and_norm_det, ZetaEigenvalues.map_π]
  generalize ArtinGalois.Z.cpt (X.pl v) a = g
  refine Iff.trans (b := _ ∈ Vec.cpt (𝒦 v) N) ⟨FarAux.mem_cpt (Λ := Λ v), fun h => max.mem _ h.1 h.2⟩ (and_congr (forall₂_congr fun i j => (ZetaEigenvalues.norm_iso (X.homeo v) _).1) ?_)
  rw [← (ZetaEigenvalues.norm_iso (X.homeo v) g.val.det).2, RingEquiv.map_det]; rfl

theorem map_isCoc {R R' δ : Type} [CommRing R] [CommRing R'] [Fintype δ] [DecidableEq δ] {L : Op.Level K N R δ} {k} (h : OperatorSummands.IsCoc L k)
    (j : Matrix δ δ R →+* Matrix δ δ R') : OperatorSummands.IsCoc ⟨L.U, L.neat, j.toMonoidHom.comp L.σ⟩ fun t a a' => j (k t a a') := by
  refine ⟨⟨fun t n => ?_, fun t n => ?_, fun γ t a a' => by rw [h.1.left], fun u v t a a' =>
    (j.map_mul ..).symm.trans ((congrArg j (h.1.right u v t a a')).trans (j.map_mul ..))⟩, ?_⟩
  · funext a a'; simp [h.1.deg t n]
  · funext a a'; simp [h.1.rel t n]
  · funext t a a'
    simpa only [ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.map_cob j, Pi.zero_apply, map_zero] using congrArg j (congrFun₃ h.2 t a a')

theorem scal_descend {E δ : Type} [Field E] [CharZero E] [Fintype δ] [DecidableEq δ] {L L₁ : Op.Level K N E δ} (fn : Cl.Finer L₁ L) {f f₁ k T r H s}
    (hT : IsKer L L r T) (h : ∀ η, L.IsCo η → cob η = 0 → cap f₁ k η - cap f T η ∈ ZetaEigenvalues.bd L₁) (sc : OperatorSummands.Scal L₁ f₁ k H s) : OperatorSummands.Scal L f T H s := fun η c => by
  have := (ZetaEigenvalues.bd L₁).sub_mem (sc η (Cl.class_mono c fun _ => fn.isCo)) (h η c.mem c.closed)
  rw [sub_sub_sub_cancel_left] at this
  exact fn.of_exact ((ZetaEigenvalues.co L).sub_mem (hT.isCo_cap _ _) ((ZetaEigenvalues.co L).smul_mem s c.mem)) this

set_option maxHeartbeats 800000 in
open AdelicRules in
variable (𝒱 hU Z) in
theorem exists_trace [IsTotallyComplex K] {R : Type} [CommRing R] {κ : U →* Rˣ} (lev : ArtinGalois.Z.IsLevelK S U κ) (fin : S.Finite) (sub : S ⊆ tame p K) (max : ∀ v, (Λ v).IsMax) :
    ∃ (U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (h : IsNeat U') (t : Finset U), Fits X 𝒱 h 1 S Λ ∧ ∀ k : Kern K 𝒦 𝒱, Good U' S Z Λ k →
      (∀ (A : Type) [CommRing A] [Algebra ℂ_[p] A] (ϰ : U →* Aˣ), κ.ker ≤ ϰ.ker → OperatorSummands.IsCoc (level X 𝒱 hU ϰ) (trace t ϰ k)) ∧
      ∀ ϰ : U →* ℂ_[p]ˣ, κ.ker ≤ ϰ.ker → ∀ H s, OperatorSummands.Scal (X.level 𝒱 h 1) (Z.fund U') k H s → OperatorSummands.Scal (X.level 𝒱 hU ϰ) (Z.fund U) (trace t ϰ k) H s := by
  let L : Op.Level K N R Empty := ⟨U, hU, 1⟩
  have std := ZetaEigenvalues.isStd_empty (p := p) (L := L) fin lev
  obtain ⟨V, le : V ≤ U, h, ker, nm, prod, full⟩ := ZetaEigenvalues.exists_core (L := L) lev fin std
  have rep {T} (s : T ⊆ tame p K) (a : FiniteAdelicGeneralLinear₂ K N) : X.rep 𝒱 (part T a) = 1 := Cl.rep_tame X 𝒱 fun v => by rw [cpt_part, if_neg fun m => ZetaEigenvalues.pl_not_mem_tame X v (s m)]
  have fit {T} (f : T.Finite) (s : S ⊆ T) : Fits X 𝒱 h 1 T Λ := by
    refine ⟨f, ⟨fun u m => std.le u (le m), prod, fun a k => ⟨⟨_, full (tame p K \ T) (fun _ m n => m.2 (s n)) a fun w _ => k w⟩, rfl, rfl⟩, .const _,
      fun u e => congrArg ((1 : ℂ_[p]) • ·) ((congrArg (X.rep 𝒱) e).symm.trans (rep le_rfl _))⟩, fun a => ?_, fun v g => ⟨⟨atP X v g, ?_⟩, rfl, by rw [(max v).one]; rfl⟩⟩
    · simp only [mem_J_iff (max _)]
      refine ⟨fun m v => ?_, fun m => full _ (Set.compl_subset_compl.2 sub) a (by rwa [← X.range_place, Set.forall_mem_range])⟩
      simpa [ZetaEigenvalues.pl_not_mem_tame] using std.le _ (le m) (X.pl v)
    · have := full {X.pl v} (Set.singleton_subset_iff.2 fun m => ZetaEigenvalues.pl_not_mem_tame X v (sub m)) (atP X v g) <| by
        rintro _ rfl; exact (mem_J_iff (max v) _).1 (Set.mem_of_eq_of_mem (HeckeKernels.cp_atP_eq_self (X := X) g.1) g.2)
      rwa [← localEmbedding_cpt_eq_part, HeckeKernels.atP_eq, component_localEmbedding₃] at this
  have nV : (V.subgroupOf U).Normal := ⟨fun v m u => nm u u.2 v m⟩
  have fV := @Fintype.ofFinite _ (ZetaEigenvalues.finite_rel hU h)
  have (q : U ⧸ V.subgroupOf U) : ∃ u : U, QuotientGroup.mk u = q ∧ part S u.1 = u := by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨⟨_, std.prod S u u.2⟩, QuotientGroup.eq.2 ?_, by rw [part_part, Set.inter_self]⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, ← eq_inv_mul_of_mul_eq (part_mul_compl S u.1)]
    exact full _ le_rfl u fun w _ => std.le u u.2 w
  choose r hr pr using this
  have r1 (q) : X.rep 𝒱 (r q) = 1 := by rw [← pr, rep sub]
  refine ⟨V, h, Finset.univ.map ⟨r, Function.LeftInverse.injective hr⟩, fit fin le_rfl, fun k g => ?_⟩
  obtain ⟨T, fT, z⟩ := g.zeta
  have hk := (IsZeta.isKer ⟨z.deg, z.rel, z.left, z.closed, z.right, fun w m => z.sph w ⟨m.1, m.2 ∘ .inr⟩⟩
    (S := S ∪ T) (fit (fin.union fT) Set.subset_union_left) Z.isFund g.line).1
  have conj (q τ a a') : k τ (a * r q) (a' * r q) = k τ a a' := Matrix.ext fun i j => by
    let e (a a') : Kern K 𝒦 𝒱 →L[ℂ_[p]] ℂ_[p] := ⟨⟨⟨(· τ a a' i j), fun _ _ => rfl⟩, fun _ _ => rfl⟩,
      ((continuous_apply a').comp (continuous_apply_apply τ a)).matrix_elem i j⟩
    refine sub_eq_zero.1 (g.span (e (a * r q) (a' * r q) - e a a') fun A f t s _ => sub_eq_zero.2 ?_)
    suffices kerOf (1 : V →* ℂ_[p]ˣ) Z A f t τ (a * r q) (a' * r q) = kerOf (1 : V →* ℂ_[p]ˣ) Z A f t τ a a' from congrFun₂ this i j
    refine ZetaEigenvalues.ker_conj Z A (std.le _ (r q).2) (by rw [← pr, part_part, Set.inter_eq_right.2 s]) (fun v => ⟨fun m => ?_, fun m => ?_⟩) ..
    · simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using nm _ (r q).2 _ m
    · simpa only [inv_inv] using nm _ (U.inv_mem (r q).2) _ m
  constructor
  · intro A _ _ ϰ l
    have c := map_isCoc ⟨hk, z.closed⟩ (algebraMap ℂ_[p] A).mapMatrix
    have σ (q) : (level X 𝒱 hU ϰ).σ (r q) = (ϰ (r q) : A) • 1 := by
      change (ϰ (r q) : A) • (algebraMap ℂ_[p] A).mapMatrix (X.rep 𝒱 (r q)) = _
      rw [r1, map_one]
    refine (ZetaEigenvalues.Sub.trace (L := level X 𝒱 hU ϰ) (V := V.subgroupOf U) ?_ ?_ nV fV hr c.1 c.2 (fun q τ a a' => ?_) fun τ a a' => ?_).1
    · refine fun u => ⟨⟨u.1, le u.2⟩, rfl, ?_⟩
      change (algebraMap ℂ_[p] A).mapMatrix ((1 : ℂ_[p]) • X.rep 𝒱 u.1) = (ϰ ⟨u.1, le u.2⟩ : A) • _
      rw [show ϰ ⟨u.1, le u.2⟩ = 1 from l (ker ⟨u.1, le u.2⟩ u.2), Units.val_one, one_smul, one_smul]
    · exact fun _ => .rfl
    · rw [σ q, smul_one_mul, mul_smul_one]; exact congrArg _ (congrArg _ (conj ..))
    · exact (Finset.sum_map ..).trans (Finset.sum_congr rfl fun q _ => by rw [σ q, smul_one_mul]; rfl)
  · intro ϰ l H s
    have fn : Cl.Finer (X.level 𝒱 h 1) (X.level 𝒱 hU ϰ) := fun u => ⟨le u.2, congrArg (fun x : ℂ_[p]ˣ => x.val • X.rep 𝒱 u.1) (l (ker ⟨u.1, le u.2⟩ u.2))⟩
    have σ (q) : (X.level 𝒱 hU ϰ).σ (r q) = (ϰ (r q) : ℂ_[p]) • 1 := congrArg ((ϰ (r q) : ℂ_[p]) • ·) (r1 q)
    have := ZetaEigenvalues.Sub.trace (L := X.level 𝒱 hU ϰ) (V := V.subgroupOf U) (T := trace (Finset.univ.map ⟨r, Function.LeftInverse.injective hr⟩) ϰ k)
      (fun u => ⟨⟨u.1, (fn u).1⟩, rfl, (fn u).2.symm⟩) (fun _ => .rfl) nV fV hr hk z.closed
      (fun q τ a a' => by rw [σ q, smul_one_mul, mul_smul_one]; exact congrArg _ (conj ..))
      fun τ a a' => (Finset.sum_map ..).trans (Finset.sum_congr rfl fun q _ => by rw [σ q, smul_one_mul]; rfl)
    exact scal_descend fn this.1.1 (this.2 _ · Z.isFund)

end ArtinSoluble.L.Multivectors.GermScalars
