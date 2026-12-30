import Gln.GaussianModel.FiniteCovers.Assembly.Eigenvalues
import Gln.GaussianModel.FiniteCovers.Assembly.GaloisNumberFieldEmbedding
import Gln.GaussianModel.FiniteCovers.Algebraicity.Defs
import Gln.GaussianModel.Foundations.Galois.CompactGroups.PeterWeyl
import Mathlib.Topology.Algebra.ClopenNhdofOne

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Integers Filter Topology LanglandsGroupTheory FiniteCoverTheory.Statement
open GaussianFoundations.Motives (Qbar GalQ inertia)
open GaussianFoundations.SlidingFunctions (IsFrobAt)
open Maass.Legs (primesAbove eventually_primesAbove mem_primesAbove)

variable {L L' : Lin} [World L] [World L'] [Sheaves L] [Places L] {Z : Flow} {S : Stage L Z} {F : Type} [Field F] [NumberField F]
  {k : IntermediateField ℚ Qbar} [NumberField k] {e : k ≃+* F} {Λ : Labels S.E.toCover F} {d a : ℕ} {ρ : Unitary Λ.group d}
  {α : Ideles.Place F → Multiset ℂ} {g : GaloisGroup F ≃ₜ* k.fixingSubgroup}

def toGalois (n : S.FrobeniusCompatibleLabels e Λ) : Λ.group →ₜ* k.fixingSubgroup :=
  ⟨(S.T.galois.1.comp Λ.group.subtype).codRestrict _ fun x => (n.mem_iff x).1 x.2, (S.T.galois.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem eventually_exists_isFrob_isFrobAt_mem_inertia (n : S.FrobeniusCompatibleLabels e Λ) : ∀ᶠ p in cofinite, ∀ v ∈ primesAbove F p, ∃ z u σ, S.T.InClass p z ∧ u.1 = z ^ primeDegree v ∧
    Λ.IsFrob v u ∧ IsFrobAt (under e v) σ ∧ (σ⁻¹ * toGalois n u).1 ∈ inertia p := n.frob.mono fun _ h v m => by
  obtain ⟨z, u, 𝔭, σ, cls, pow, f, eq, h⟩ := h v m
  obtain rfl : 𝔭 = under e v := IsDedekindDomain.HeightOneSpectrum.ext eq
  exact ⟨z, u, σ, cls, pow, f, h⟩

theorem eventually_hasPolynomial (n : S.FrobeniusCompatibleLabels e Λ) (i : Identifies e g) {K : Type} [Field K] (r : k.fixingSubgroup →* GL (Fin d) K) :
    ∀ᶠ p : Nat.Primes in cofinite, (∀ σ, σ.1 ∈ inertia p → r σ = 1) → ∀ v ∈ primesAbove F p,
      ∃ z u, S.T.InClass p z ∧ u.1 = z ^ primeDegree v ∧ Λ.IsFrob v u ∧ HasPolynomial (r ∘ g) v (r (toGalois n u)).1.charpoly := by
  filter_upwards [eventually_exists_isFrob_isFrobAt_mem_inertia n] with p h un v m
  obtain ⟨z, u, σ, cls, pow, f, frob, near⟩ := h v m
  have same := un _ near
  rw [map_mul, map_inv, inv_mul_eq_one] at same
  refine ⟨z, u, cls, pow, f, same ▸ i.hasPolynomial r (fun τ t => un τ ?_) frob⟩
  have : SlidingFunctions.Systems.primeOf (under e v) = p :=
    (SlidingFunctions.Systems.Ideals.natCast_mem p.2).1 (by simpa [asIdeal_under] using mem_primesAbove.1 m)
  exact this ▸ (SlidingFunctions.Systems.Ideals.inInertiaAt_inInertia t).mem

theorem isOpen_ker {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M] [TopologicalSpace M] [T1Space M] (f : G →ₜ* M)
    (h : (Set.range f).Finite) : IsOpen (f.1.ker : Set G) :=
  have : Finite f.1.range := h.to_subtype
  f.1.ker.isOpen_of_isClosed_of_finiteIndex (isClosed_singleton.preimage f.continuous)

theorem eventually_inertia {U : Set GalQ} (h : U ∈ 𝓝 1) : ∀ᶠ p : Nat.Primes in cofinite, ↑(inertia p) ⊆ U :=
  have ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff ℚ Qbar U).1 h
  (Motives.eventually_primes_iff.2 (Motives.eventually_inertia_le E)).mono fun _ l _ m => le (l m)

theorem isArtin (n : S.FrobeniusCompatibleLabels e Λ) (ex : S.Existence) (h : HasEigenvalues Λ ρ α) (fin : (Set.range ρ).Finite) : IsArtin α d := by
  obtain ⟨g, i⟩ := exists_identifies e
  have onto : Function.Surjective (toGalois n) := fun σ =>
    have ⟨z, e⟩ := S.T.surjective σ; ⟨⟨z, (n.mem_iff z).2 (e ▸ σ.2)⟩, Subtype.ext e⟩
  have o : IsOpenMap (toGalois n) :=
    ((S.T.galois.1.isOpenMap_of_sigmaCompact S.T.surjective S.T.galois.continuous).comp Λ.isOpen.isOpenMap_subtype_val).subtype_mk _
  obtain ⟨r, eq⟩ := exists_comp_of_ker _ (o.isQuotientMap (toGalois n).continuous onto) ρ fun x one => by
    obtain ⟨y, m, e⟩ := ex ⟨ρ.1.ker.map Λ.group.subtype, Λ.isOpen.isOpenMap_subtype_val _ (isOpen_ker ρ fin)⟩ x (congrArg Subtype.val one)
    exact Subtype.ext e ▸ m
  replace fin : (Set.range r).Finite := fin.subset (Set.range_subset_iff.2 (onto.forall.2 fun x => ⟨x, (eq x).symm⟩))
  refine ⟨((toGL d).comp r).comp g, (fin.image (toGL d)).subset (Set.range_subset_iff.2 fun _ => ⟨_, ⟨_, rfl⟩, rfl⟩), eventually_primesAbove.1 ?_⟩
  filter_upwards [eventually_hasPolynomial n i ((toGL d).comp r).1, eventually_primesAbove.2 h,
    eventually_inertia ((k.fixingSubgroup_isOpen.isOpenMap_subtype_val _ (isOpen_ker r fin)).mem_nhds ⟨1, map_one r, rfl⟩)] with p poly h un v m
  obtain ⟨-, u, -, -, f, poly⟩ := poly (fun σ i => by
    obtain ⟨τ, one : r τ = 1, e⟩ := un i
    exact (congrArg (toGL d) (Subtype.ext e ▸ one)).trans (map_one _)) v m
  rw [← polynomial_zero (h v m u f), ← eq]
  exact poly

theorem mem_component {z : Z} (h : ∀ H : OpenSubgroup Z, z ∈ H) : z ∈ connectedComponent 1 := by
  let c : Z →* Z.ker := Z.phase.codRestrict _ Z.pos_phase
  have m : c z ∈ connectedComponent 1 := by
    rw [connectedComponent_eq_iInter_isClopen, Set.mem_iInter]
    rintro ⟨U, o, one⟩
    obtain ⟨H, le⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one o one
    exact le (h (H.comap c (Z.continuous_phase.subtype_mk _)))
  rw [← Z.real_mul_phase z]
  exact mul_mem_connectedComponent_one ((isPreconnected_range Z.continuous_real).subset_connectedComponent ⟨0, Z.real_zero⟩ ⟨_, rfl⟩)
    (continuous_subtype_val.mapsTo_connectedComponent _ m)

theorem galois_eq_one_iff (ex : S.Existence) (z : Z) : S.T.galois z = 1 ↔ z ∈ connectedComponent 1 :=
  ⟨fun h => mem_component (ex · z h), fun m => by simpa using S.T.galois.continuous.mapsTo_connectedComponent _ m⟩

theorem eventually_galois {Θ : Integers.Theta L'} {N : Cover Θ Z} (m : IsMorphism S.E.toCover N (.id Z)) {U : Set GalQ} (h : U ∈ 𝓝 1) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ z, IsFrobenius N p z → ∃ σ, Motives.IsFrobenius p σ ∧ σ⁻¹ * S.T.galois z ∈ U := by
  obtain ⟨V, n, mul⟩ := exists_nhds_one_split h
  obtain ⟨Y, q, lie, small⟩ := exists_lie_hom (S.T.galois.continuous.tendsto' 1 1 (map_one S.T.galois) n)
  filter_upwards [m.frobenius q.1 lie, S.eventually_inClass, eventually_inertia n] with p conj ⟨θ, cls, frob⟩ un z f
  obtain ⟨g, e : q θ = q _⟩ := conj z θ f frob
  obtain ⟨σ, s, i⟩ := SlidingFunctions.Packets.isFrobMod_of_inClass (SlidingFunctions.Packets.inClass_conj cls g⁻¹)
  refine ⟨σ, s, ?_⟩
  convert mul _ (un i) (S.T.galois _) (small ((g⁻¹ * θ * g⁻¹⁻¹)⁻¹ * z) (by simp [e, mul_assoc])) using 1
  simp [mul_assoc]

theorem closure_normalClosure {s : Set Z} (c : s ⊆ connectedComponent 1) (pos : ∀ t, ∃ z ∈ s, Z.pos z = t)
    (h : ∀ d (π : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ), (∀ z ∈ s, π z = 1) → (Set.range π).Finite) :
    closure (Subgroup.normalClosure s) = connectedComponent (1 : Z) := by
  have : (Subgroup.connectedComponentOfOne Z).Normal := ⟨fun x m g => by
    have := (IsTopologicalGroup.continuous_conj g).mapsTo_connectedComponent 1 m
    rwa [mul_one, mul_inv_cancel] at this⟩
  refine (closure_minimal (Subgroup.normalClosure_le_normal (N := .connectedComponentOfOne Z) c) isClosed_connectedComponent).antisymm
    fun z m => by_contra fun n => ?_
  let M := (Subgroup.normalClosure s).topologicalClosure
  have : M.Normal := Subgroup.is_normal_topologicalClosure _
  have : IsClosed (M : Set Z) := isClosed_closure
  have one z (m : z ∈ s) : (z : Z ⧸ M) = 1 := (QuotientGroup.eq_one_iff z).2 (subset_closure (Subgroup.subset_normalClosure m))
  have : CompactSpace (Z ⧸ M) := ⟨(Z.isCompact_ker.image QuotientGroup.continuous_mk).of_isClosed_subset isClosed_univ <|
    QuotientGroup.forall_mk.2 fun x _ => have ⟨y, m, e⟩ := pos (-Z.pos x); ⟨x * y, by simp [Z.pos_mul, e], by simp [one y m]⟩⟩
  obtain ⟨d, ρ, cont, unitary, small⟩ := Galois.exists_rep (compl_singleton_mem_nhds (Ne.symm (mt (QuotientGroup.eq_one_iff (N := M) z).1 n)))
  let π : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ := ⟨(ρ.codRestrict _ fun g => by
    rw [Matrix.mem_unitaryGroup_iff, unitary, ← map_mul, mul_inv_cancel, map_one]).comp (QuotientGroup.mk' M),
    (cont.comp QuotientGroup.continuous_mk).subtype_mk _⟩
  let K : OpenSubgroup Z := ⟨_, isOpen_ker π (h d π fun z m => Subtype.ext ((congrArg ρ (one z m)).trans (map_one ρ)))⟩
  exact small z (congrArg Subtype.val (K.isClopen.connectedComponent_subset (one_mem K) m)) rfl

end FiniteCoverTheory.Join
