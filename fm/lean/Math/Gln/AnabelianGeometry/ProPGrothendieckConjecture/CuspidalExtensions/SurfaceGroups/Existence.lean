import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.MarkedExtensionExistence

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable (p : ℕ) [Fact p.Prime] (g n : ℕ)
abbrev exs_G : Type := FreeGroup (Fin g ⊕ Fin g ⊕ Fin n)
structure exs_J where
  N : Subgroup (exs_G g n)
  no : N.Normal
  fi : Finite (exs_G g n ⧸ N)
  pg : IsPGroup p (exs_G g n ⧸ N)
  re : rel (fun i => FreeGroup.of (.inl i)) (fun i => FreeGroup.of (.inr (.inl i))) (fun i => FreeGroup.of (.inr (.inr i))) ∈ N
variable {p g n}
def exs_D (N : exs_J p g n) : Type := exs_G g n ⧸ N.N
instance exs_i1 (N : exs_J p g n) : Group (exs_D N) := haveI := N.no; QuotientGroup.Quotient.group N.N
instance exs_i2 (N : exs_J p g n) : TopologicalSpace (exs_D N) := ⊥
instance exs_i3 (N : exs_J p g n) : DiscreteTopology (exs_D N) := ⟨rfl⟩
instance exs_i4 (N : exs_J p g n) : Finite (exs_D N) := N.fi
def exs_m (N : exs_J p g n) : exs_G g n →* exs_D N := haveI := N.no; QuotientGroup.mk' N.N
variable (p g n) in
def exs_j : exs_G g n →* ∀ N : exs_J p g n, exs_D N := MonoidHom.pi exs_m
variable (p g n) in
def exs_P : Subgroup (∀ N : exs_J p g n, exs_D N) := (exs_j p g n).range.topologicalClosure
variable (p g n) in
def exs_x : exs_G g n →* exs_P p g n := (exs_j p g n).codRestrict _ fun x => Subgroup.le_topologicalClosure _ ⟨x, rfl⟩
instance existenceGroupProfinite : Pf (exs_P p g n) :=
  have : CompactSpace (exs_P p g n) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact
  {}
theorem exs_pro (U : OpenSubgroup (exs_P p g n)) : ∃ e, U.toSubgroup.index = p ^ e := by
  have : U.toSubgroup.FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen _ U.isOpen
    exact Subgroup.finiteIndex_of_finite_quotient
  have ho : IsOpen (U.toSubgroup.normalCore : Set (exs_P p g n)) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ U.isClosed)
  have hp : IsPGroup p (exs_P p g n ⧸ U.toSubgroup.normalCore) := by
    intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    have : Filter.Tendsto (fun k : ℕ => x ^ p ^ k) Filter.atTop (nhds 1) := by
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro N
      obtain ⟨k, hk⟩ := N.pg (x.1 N)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop k] with l hl
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
      change (1 : exs_D N) = x.1 N ^ p ^ (k + d)
      have hk' : (x.1 N : exs_D N) ^ p ^ k = 1 := hk
      rw [pow_add, pow_mul, hk', one_pow]
    obtain ⟨k, hk⟩ := (this.eventually (ho.mem_nhds (one_mem _))).exists
    exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩
  obtain ⟨m, hn⟩ := hp.exists_card_eq
  have := Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le
  rw [Subgroup.index_eq_card U.toSubgroup.normalCore, hn, Nat.dvd_prime_pow Fact.out] at this
  obtain ⟨e, -, he⟩ := this
  exact ⟨e, he⟩
theorem exs_dense : DenseRange (exs_x p g n) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  exact subset_of_eq rfl
end
theorem everyTypeOccurs_of_basicProperties : SurfaceGroupBasicProperties → EveryTypeOccurs := by
  rintro ⟨-, -, hZ, -⟩ p _ g n
  choose c hc using fun i : Fin n => ((hZ p).2.2 (exs_P p g n) exs_pro (exs_x p g n (FreeGroup.of (.inr (.inr i))))).exists
  refine ⟨exs_P p g n, inferInstance, inferInstance, inferInstance, ⟨⟨fun i => exs_x p g n (FreeGroup.of (.inl i)),
    fun i => exs_x p g n (FreeGroup.of (.inr (.inl i))), c, exs_pro, ?_, fun D _ _ hD u v w h => existsUnique_of_exists_of_unique ?_ ?_⟩⟩⟩
  · simp only [hc]
    rw [← map_rel _ _ _ (exs_x p g n)]
    refine Subtype.ext (funext fun N => ?_)
    have := N.no
    exact (QuotientGroup.eq_one_iff (N := N.N) _).2 N.re
  · let r : exs_G g n →* D := FreeGroup.lift (Sum.elim u (Sum.elim v w))
    let N : exs_J p g n := ⟨r.ker, inferInstance, Finite.of_injective _ (QuotientGroup.kerLift_injective r),
      hD.of_injective _ (QuotientGroup.kerLift_injective r), by rw [MonoidHom.mem_ker, map_rel]; simpa [r] using h⟩
    let l : exs_D N →* D := QuotientGroup.kerLift r
    let t : exs_P p g n →* D := { toFun f := l (f.1 N), map_one' := map_one l, map_mul' f g := map_mul l _ _ }
    have ht (x) : t (exs_x p g n x) = r x := QuotientGroup.kerLift_mk r _
    have : IsLocallyConstant fun f : exs_P p g n => f.1 N := (IsLocallyConstant.iff_continuous _).2
      ((continuous_apply N).comp continuous_subtype_val)
    exact ⟨t, this.comp l, by simp [ht, r], by simp [ht, r], by simp [hc, ht, r]⟩
  · rintro t t' ⟨h, h0, h1, h2⟩ ⟨h', h0', h1', h2'⟩
    let _ : TopologicalSpace D := ⊥
    have : DiscreteTopology D := ⟨rfl⟩
    have e : t.comp (exs_x p g n) = t'.comp (exs_x p g n) := by
      ext i
      rcases i with i | i | i
      · exact (h0 i).trans (h0' i).symm
      · exact (h1 i).trans (h1' i).symm
      · have := (h2 i).trans (h2' i).symm
        rwa [hc] at this
    exact DFunLike.coe_injective (exs_dense.equalizer h.continuous h'.continuous (congrArg DFunLike.coe e))
end ProPGrothendieck.CuspidalExtension
