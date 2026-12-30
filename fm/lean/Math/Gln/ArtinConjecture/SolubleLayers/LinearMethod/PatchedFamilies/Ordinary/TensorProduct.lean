import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalHeckeTrace.LinearAlgebra
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalHeckeTrace.LocalEndomorphisms
namespace ArtinSoluble.L.PatchedFamilies.Ord.OrdinaryTensorProduct
open Module Polynomial ArtinGaloisProofs.ProductLevelLocalAction
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem kills [FiniteDimensional ℂ V] (Φ : End ℂ V →ₐ[ℂ] End ℂ W) (y : W) (b : End ℂ V)
    (h : ∀ v, (∀ a, Φ a y = 0 → a v = 0) → b v = 0) : Φ b y = 0 := by
  let I : Ideal (End ℂ V) := ⟨⟨⟨{a | Φ a y = 0}, by simp +contextual⟩, by simp⟩, by simp +contextual⟩
  have := IsSemisimpleRing.moduleEnd ℂ V
  obtain ⟨e, i, eq⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  refine eq.ge (Ideal.mem_span_singleton'.2 ⟨b, LinearMap.ext fun v => sub_eq_zero.1 ((b.map_sub _ _).symm.trans (h _ fun a ha => ?_))⟩)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (eq.le ha)
  rw [map_sub, ← End.mul_apply, mul_assoc, i, sub_self]

theorem eigen [FiniteDimensional ℂ V] {G : Submodule ℂ W} (Φ : End ℂ V →ₐ[ℂ] End ℂ G) (y : G) {E : End ℂ W} {T b : End ℂ V} {P : ℂ → Prop} {s : ℂ}
    (e : ∀ y : G, E y = Φ T y) (m : y.1 ∈ ⨆ z : {z // P z}, E.maxGenEigenspace z.1)
    (h : ∀ v ∈ ⨆ z : {z // P z}, T.maxGenEigenspace z.1, (∀ a (z : ℂ), (Φ a y).1 = z • y.1 → a v = z • v) → b v = s • v) :
    (Φ b y).1 = s • y.1 := by
  have k (a) (z : ℂ) : (Φ a y).1 = z • y.1 ↔ Φ (a - z • 1) y = 0 := by simp [sub_eq_zero, ← Subtype.coe_inj]
  refine (k ..).2 (kills Φ y _ fun v hv => sub_eq_zero.2 (h v ?_ fun a z ha => sub_eq_zero.1 (hv _ ((k ..).1 ha))))
  have ev (Q : ℂ[X]) : ∀ y : G, (Φ (aeval T Q) y).1 = aeval E Q y := by
    induction Q using Polynomial.induction_on with
    | C => simp
    | add _ _ a b => intro y; simp only [map_add, LinearMap.add_apply, G.coe_add, a, b]
    | monomial n z ih => intro y; rw [pow_succ, ← mul_assoc]; generalize C z * _ = Q at *; simp only [map_mul, End.mul_apply, ih, aeval_X, e]
  obtain ⟨s, hs, n, z⟩ := (mem_part E P _).1 m
  exact (mem_part T P _).2 ⟨s, hs, n, hv _ (Subtype.ext ((ev _ y).trans z))⟩

theorem map_part {K H : Type} [NormedField K] [AddCommGroup H] [Module K H] (ι : K ≃+* ℂ) (e : H →+ W) (sl : ∀ (a : K) x, e (a • x) = ι a • e x)
    {T : End K H} {E : End ℂ W} {l : K} (h : ∀ x, E (e x) = e ((l • T) x)) {x} (m : x ∈ ⨆ a : {a : K // ‖a‖ = 1}, T.maxGenEigenspace a.1) :
    e x ∈ ⨆ z : {z // ‖ι.symm z‖ = ‖l‖}, E.maxGenEigenspace z.1 := by
  induction m using Submodule.iSup_induction' with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | mem a x m =>
    refine Submodule.mem_iSup_of_mem ⟨ι (l * a), by simp [a.2]⟩ ?_
    rw [End.mem_maxGenEigenspace] at m ⊢
    refine m.imp fun k m => (ArtinGaloisProofs.ProductLevelGenEigenspace.semi_pow ι.toRingHom e sl _ _ h (l * a) _ rfl k x).trans ?_
    rw [mul_smul, ← smul_sub, _root_.smul_pow, LinearMap.smul_apply, m, smul_zero, map_zero]

theorem localHeckeOperator_apply_of_normalizes {x : LocalCorrespondence.LF} {n} {σ : LocalCorrespondence.Irr x n} {U g T} (h : ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ U g T) (hn : ∀ u ∈ U, g⁻¹ * u * g ∈ U) (v) :
    (T v).1 = σ.π g v.1 := by
  have : MulAction.orbit U (g : _ ⧸ U) = {(g : _ ⧸ U)} := Set.eq_singleton_iff_unique_mem.2
    ⟨MulAction.mem_orbit_self _, fun _ ⟨u, e⟩ => e.symm.trans (QuotientGroup.eq.2 (mul_assoc g⁻¹ u.1 g ▸ hn _ u.2)).symm⟩
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U g
  rw [h, this, finsum_mem_singleton, e, map_mul]
  exact congrArg (σ.π g) (sub_eq_zero.1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 v.2 u.1) u.2))

end ArtinSoluble.L.PatchedFamilies.Ord.OrdinaryTensorProduct
