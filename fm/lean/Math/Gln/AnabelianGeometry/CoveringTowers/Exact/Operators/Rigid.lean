import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Rigidity
import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.Transpose

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Operators

open Filter Iwasawa Topology

variable {p : ℕ} [Fact p.Prime]

section Lift

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]

def liftMeasure (ν : MonoidAlgebra (ZMod p) T) : Iwasawa p T :=
  ∑ x ∈ ν.coeff.support, (ν.coeff x).val * of p x

theorem not_dvd_liftMeasure [CompactSpace T] [TotallyDisconnectedSpace T] {ν : MonoidAlgebra (ZMod p) T}
    (hν : ν ≠ 0) : ¬(p : Iwasawa p T) ∣ liftMeasure ν := by
  classical
  obtain ⟨x, hx⟩ : ν.coeff.support.Nonempty := by simpa using hν
  obtain ⟨V, hV, hxV, hle⟩ := compact_exists_isClopen_in_isOpen (x := x)
    (ν.coeff.support.erase x).finite_toSet.isClosed.isOpen_compl (by simp)
  rintro ⟨a, ha⟩
  have := congrArg (integralMod (.charFn (ZMod p) hV)) ha
  simp only [liftMeasure, map_sum, integralMod_natCast_mul, integralMod_of, LocallyConstant.coe_charFn] at this
  rw [Finset.sum_eq_single_of_mem x hx fun y hy hne => by
    rw [Set.indicator_of_notMem fun h => hle h (Finset.mem_erase.2 ⟨hne, hy⟩), mul_zero]] at this
  exact Finsupp.mem_support_iff.1 hx (by simpa [hxV] using this)

theorem exists_ringHom_quotient {I : Ideal (MonoidAlgebra (ZMod p) T)}
    (hI : ∀ᶠ x in 𝓝 1, .single x 1 - 1 ∈ I) :
    ∃ π : Iwasawa p T →+* _ ⧸ I, ∀ x, π (of p x) = Ideal.Quotient.mk I (.single x 1) := by
  let : Algebra ℤ_[p] (_ ⧸ I) := ((algebraMap (ZMod p) (_ ⧸ I)).comp PadicInt.toZMod).toAlgebra
  let χ := (Ideal.Quotient.mk I).toMonoidHom.comp (MonoidAlgebra.of (ZMod p) T)
  have hχ : IsOpen (χ.ker : Set T) :=
    χ.ker.isOpen_of_mem_nhds (hI.mono fun _ => Ideal.Quotient.eq.2)
  exact ⟨(eval p χ hχ).toRingHom, eval_of χ hχ⟩

end Lift

variable {g : ℕ} {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

theorem isRigid (h : Setting ρ Φ) : IsRigid (ZMod p) fun e => (layerAction Φ e).toMonoidHom := by
  intro ν hν
  obtain ⟨F, n, -, hF⟩ := exists_maximalIdeal_pow_le_span h.liesOver ⊤ (not_dvd_liftMeasure hν)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((isOpen_maximalIdeal_pow p (Layer Φ.kernel) n).preimage (continuous_of.sub (continuous_const (y := 1))))
    (by simp)
  refine ⟨F, U.toOpenSubgroup, fun I hνI hI x hx => ?_⟩
  obtain ⟨π, hπ⟩ := exists_ringHom_quotient hI
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hπ, map_one, ← π.map_one, ← map_sub]
  refine (Ideal.span_le (I := RingHom.ker π)).2 ?_ (hF (hU hx))
  rintro _ (rfl | ⟨e, he, rfl⟩)
  · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast, ← map_natCast (algebraMap (ZMod p) _),
      ZMod.natCast_self, map_zero]
  · refine Eq.trans ?_ (Ideal.Quotient.eq_zero_iff_mem.2 (hνI e he))
    conv_rhs => rw [← ν.sum_coeff_single]
    simp only [liftMeasure, Finsupp.sum, map_sum, ← nsmul_eq_mul, map_nsmul, map_of, hπ]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← map_nsmul, MonoidAlgebra.smul_single]
    simp

end MainClauses.AnabelianReciprocity.Tower.Exact.Operators
