import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.AutomorphismLifts
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.TotallyRamified
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.ResidueField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.GaloisAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.FixedFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Base

namespace AbsoluteGrothendieck.W71.GaussFieldBase

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g) (K : IntermediateField (completedMaxUnramified p) ℂ_[p])
  [FiniteDimensional (completedMaxUnramified p) K]

def gaussFieldBaseDef1 : Subfield G.CC := K.toSubfield.map G.io

theorem gaussFieldBase_lemma6 : Function.Injective G.io :=
  (AddMonoidHomClass.isometry_of_norm G.io G.io_norm).injective

theorem gaussFieldBase_lemma7 (x : ℂ_[p]) (hx : x ∈ K) : G.io x ∈ gaussFieldBaseDef1 G K :=
  Subfield.mem_map.2 ⟨x, hx, rfl⟩

theorem gaussFieldBase_lemma4 : gaussFieldBaseDef1 G K ≤ G.C' := by
  rintro _ ⟨y, -, rfl⟩
  exact (G.memIffMemRangeEmbedding _).2 ⟨y, rfl⟩

theorem gaussFieldBase_lemma1 {y : G.CC} (hy : IsAlgebraic G.C' y) : y ∈ G.C' := by
  haveI := G.C'_alg
  have hi := minpoly.irreducible hy.isIntegral
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible G.C' hi
  obtain ⟨z, hz⟩ := minpoly.mem_range_of_degree_eq_one G.C' y h1
  rw [← hz]
  exact z.2

theorem gaussFieldBase_lemma5 (y : G.CC) (hy : IsAlgebraic (gaussFieldBaseDef1 G K) y) : ∃ x, G.io x = y :=
  (G.memIffMemRangeEmbedding y).1 (gaussFieldBase_lemma1 G (AbsoluteGrothendieck.GaussPointSenTheory.G.isAlgebraic_subfield_mono (gaussFieldBase_lemma4 G K) hy))

theorem gaussFieldBase_lemma2 : IsClosed (gaussFieldBaseDef1 G K : Set G.CC) := by
  rw [gaussFieldBaseDef1, Subfield.coe_map]
  exact (AddMonoidHomClass.isometry_of_norm G.io G.io_norm).isClosedEmbedding.isClosedMap _
    (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.isClosed_finite_intermediateField₂ K)

theorem gaussFieldBase_lemma3 : ∃ π ∈ gaussFieldBaseDef1 G K, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧
    ∀ x ∈ gaussFieldBaseDef1 G K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := by
  obtain ⟨π, hπ, h0, h1, h2⟩ := AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.finiteExt_discretely_valued K
  refine ⟨G.io π, gaussFieldBase_lemma7 G K π hπ, by rwa [G.io_norm], by rwa [G.io_norm], ?_⟩
  rintro x ⟨k, hk, rfl⟩ hx
  obtain ⟨n, hn⟩ := h2 k hk (fun h => hx (by simp [h]))
  exact ⟨n, by rw [G.io_norm, G.io_norm, hn]⟩

def gaussFieldBaseDef2 : K ≃+* gaussFieldBaseDef1 G K :=
  RingEquiv.ofBijective
    ((G.io.comp (algebraMap K ℂ_[p])).codRestrict (gaussFieldBaseDef1 G K)
      (fun k => gaussFieldBase_lemma7 G K k k.2))
    ⟨fun a b h => Subtype.ext (gaussFieldBase_lemma6 G (congrArg Subtype.val h)),
     fun ⟨_, k, hk, rfl⟩ => ⟨⟨k, hk⟩, rfl⟩⟩

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
theorem gaussFieldBase_lemma9 (E : IntermediateField (gaussFieldBaseDef1 G K) G.CC)
    (hE : FiniteDimensional (gaussFieldBaseDef1 G K) E) :
    ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧
      (∃ π ∈ gaussFieldBaseDef1 G K, ‖π‖ = ‖vp‖ ^ Module.finrank (gaussFieldBaseDef1 G K) E) ∧
      (∀ x ∈ gaussFieldBaseDef1 G K, x ≠ 0 →
        ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((Module.finrank (gaussFieldBaseDef1 G K) E : ℤ) * k)) ∧
      (∀ z ∈ E, ∃ a : Fin (Module.finrank (gaussFieldBaseDef1 G K) E) → G.CC,
        (∀ i, a i ∈ gaussFieldBaseDef1 G K) ∧ z = ∑ i, a i * vp ^ (i : ℕ)) := by
  have hinj : Function.Injective G.io := gaussFieldBase_lemma6 G
  have hio := G.io_norm
  have hEr : ∀ y ∈ E, ∃ x : ℂ_[p], G.io x = y := by
    intro y hy
    have halg : IsAlgebraic (gaussFieldBaseDef1 G K) (⟨y, hy⟩ : E) := Algebra.IsAlgebraic.isAlgebraic _
    have h2 : IsAlgebraic (gaussFieldBaseDef1 G K) y := by
      have := (IsAlgebraic.algebraMap (A := G.CC) halg)
      simpa using this
    obtain ⟨x, hx⟩ := gaussFieldBase_lemma5 G K y h2
    exact ⟨x, hx⟩
  let E0 : IntermediateField K ℂ_[p] :=
    (E.toSubfield.comap G.io).toIntermediateField (fun x => by
      change G.io (x : ℂ_[p]) ∈ E
      exact E.algebraMap_mem ⟨G.io x, gaussFieldBase_lemma7 G K x x.2⟩)
  have hmemE0 : ∀ x : ℂ_[p], x ∈ E0 ↔ G.io x ∈ E := fun x => Iff.rfl
  let j0 : E0 →+* E :=
    (G.io.comp (E0.val : E0 →+* ℂ_[p])).codRestrict E (fun x => (hmemE0 x).1 x.2)
  have hj : Function.Bijective j0 := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact hinj (congrArg Subtype.val hab)
    · intro y
      obtain ⟨x, hx⟩ := hEr y y.2
      exact ⟨⟨x, (hmemE0 x).2 (hx ▸ y.2)⟩, Subtype.ext hx⟩
  let i := gaussFieldBaseDef2 G K
  let j := RingEquiv.ofBijective j0 hj
  have hc : (algebraMap (gaussFieldBaseDef1 G K) E).comp i.toRingHom =
      j.toRingHom.comp (algebraMap K E0) := by
    ext x; rfl
  have hn : Module.finrank K E0 = Module.finrank (gaussFieldBaseDef1 G K) E :=
    Algebra.finrank_eq_of_equiv_equiv i j hc
  have hE0 : FiniteDimensional K E0 := by
    apply Module.finite_of_finrank_pos
    rw [hn]; exact Module.finrank_pos
  obtain ⟨v0, hv0, hv0p, hv01, ⟨π0, hπ0, hπ0n⟩, hdisc, hbasis⟩ := AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.finiteExt_totally_ramified K E0 hE0
  rw [hn] at hπ0n hdisc
  refine ⟨G.io v0, (hmemE0 v0).1 hv0, by rwa [hio], by rwa [hio],
    ⟨G.io π0, gaussFieldBase_lemma7 G K π0 hπ0, by rw [hio, hio]; exact hπ0n⟩, ?_, ?_⟩
  · intro x hx hx0
    obtain ⟨x0, hx0m, rfl⟩ := Subfield.mem_map.1 hx
    have hx00 : x0 ≠ 0 := by rintro rfl; exact hx0 (map_zero G.io)
    obtain ⟨k, hk⟩ := hdisc x0 hx0m hx00
    exact ⟨k, by rw [hio, hio]; exact hk⟩
  · intro z hz
    obtain ⟨z0, hzz⟩ := hEr z hz
    subst hzz
    have hz0 : z0 ∈ E0 := (hmemE0 z0).2 hz
    have hb2 := hbasis z0 hz0
    have ha := hb2.choose_spec.1
    have hza := hb2.choose_spec.2
    refine ⟨fun k => G.io (hb2.choose (Fin.cast hn.symm k)), fun k => gaussFieldBase_lemma7 G K _ (ha _), ?_⟩
    calc G.io z0 = G.io (∑ i, hb2.choose i * v0 ^ (i : ℕ)) := congrArg G.io hza
      _ = ∑ i, G.io (hb2.choose i) * G.io v0 ^ (i : ℕ) := by
          simp only [map_sum, map_mul, map_pow]
      _ = _ := (Fin.sum_congr' (fun i => G.io (hb2.choose i) * G.io v0 ^ (i : ℕ))
          hn.symm).symm

theorem gaussFieldBase_lemma8 (Q : Polynomial (gaussFieldBaseDef1 G K)) (hm : Q.Monic) (hd : 0 < Q.natDegree)
    (hc : ∀ i, ‖(Q.coeff i : G.CC)‖ ≤ 1) :
    ∃ x ∈ gaussFieldBaseDef1 G K, ‖x‖ ≤ 1 ∧ ‖Polynomial.aeval x Q‖ < 1 := by
  let e := gaussFieldBaseDef2 G K
  have he : ∀ z : K, ((e z : gaussFieldBaseDef1 G K) : G.CC) = G.io (z : ℂ_[p]) :=
    fun z => rfl
  let Q0 : Polynomial K := Q.map (e.symm : gaussFieldBaseDef1 G K →+* K)
  have hQ : Q0.map (e : K →+* gaussFieldBaseDef1 G K) = Q := by
    simp only [Q0, Polynomial.map_map, ← RingEquiv.coe_ringHom_trans, RingEquiv.symm_trans_self]
    exact Polynomial.map_id
  have hQ0m : Q0.Monic := hm.map _
  have hQ0d : 0 < Q0.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective e.symm.injective]; exact hd
  have hQ0c : ∀ i, ‖(Q0.coeff i : ℂ_[p])‖ ≤ 1 := by
    intro i
    rw [← G.io_norm, ← he, Polynomial.coeff_map]
    simpa using hc i
  obtain ⟨x0, hx0K, hx0, hx0P⟩ := AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.exists_norm_aeval_lt_one_finiteExt K Q0 hQ0m hQ0d hQ0c
  refine ⟨G.io x0, gaussFieldBase_lemma7 G K x0 hx0K, by rw [G.io_norm]; exact hx0, ?_⟩
  have hcomp : ((gaussFieldBaseDef1 G K).subtype).comp (e : K →+* gaussFieldBaseDef1 G K) =
      G.io.comp (algebraMap K ℂ_[p]) := by
    ext z; rfl
  have key : Polynomial.aeval (G.io x0) Q = G.io (Polynomial.aeval x0 Q0) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, ← hQ,
      Polynomial.eval₂_map]
    congr 1
  rw [key, G.io_norm]
  exact hx0P

end

end AbsoluteGrothendieck.W71.GaussFieldBase
