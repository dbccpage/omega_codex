import Gln.AutomorphicForms.GeneralLinear.CharacterExtension.Statement
import Gln.GaussianModel.Foundations.Ideles.Volume

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.Round
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem cov (hl : AllIdeleLogNormProperties) (k : Type) [Field k] [NumberField k] : ∃ K : Set (Ad k)ˣ, IsCompact K ∧ ∀ z : (Ad k)ˣ, ∃ a : kˣ,
    zr k (-ln z) * (Units.map (algebraMap k (Ad k)).toMonoidHom a * z) ∈ K := by
  obtain ⟨K, hK, h⟩ := GaussianFoundations.Ideles.exists_compact k
  refine ⟨K, hK, fun z => ?_⟩
  have e (x : (Ad k)ˣ) : GaussianFoundations.Ideles.inorm x = Real.exp (ln x) := by
    rw [← Real.exp_log (GaussianFoundations.Ideles.inorm_pos x), GaussianFoundations.Ideles.inorm_eq]; rfl
  obtain ⟨a, m⟩ := h (zr k (-ln z) * z) (by rw [e, (hl k).mul, ((hl k).zr _).1]; simp)
  refine ⟨a, ?_⟩
  rw [mul_comm _ z, ← mul_assoc]
  exact m

theorem cq (ha : AdelesLocallyCompact) (hs : St_sa) (hl : AllIdeleLogNormProperties) : Rx.LatticeClosedCocompact := by
  intro k _ _ T hT
  have A := ha k
  have := A.lc
  have L := hl k
  let ι : kˣ →* (Ad k)ˣ := Units.map (algebraMap k (Ad k)).toMonoidHom
  let Z : Multiplicative ℝ →* (Ad k)ˣ := .mk' (fun x => zr k x.toAdd) fun x y => L.zr'.2 _ _
  have zp (m : ℤ) : zr k T ^ m = zr k (m * T) := by
    have := (map_zpow Z (.ofAdd T) m).symm
    simpa [Z] using this
  constructor
  · obtain ⟨K, hK, n⟩ := exists_compact_mem_nhds (1 : Ad k)
    have f := (((hs k).2.2.2.2.2 K hK).preimage Units.val_injective.injOn).image ι
    have l1 : ln (1 : (Ad k)ˣ) = 0 := by simpa using L.rat 1
    have : DiscreteTopology (Rx.lat k T) := by
      refine discreteTopology_iff_isOpen_singleton_one.2 (isOpen_singleton_of_finite_mem_nhds _
        (s := {x | x.1.val ∈ K ∧ |ln x.1| < T}) (inter_mem ?_ ?_) ((f.preimage Subtype.val_injective.injOn).subset ?_))
      · exact (Units.continuous_val.comp continuous_subtype_val).continuousAt.preimage_mem_nhds n
      · exact (isOpen_lt (L.cont.comp continuous_subtype_val).abs continuous_const).mem_nhds (by simpa [l1] using hT)
      · rintro ⟨x, m⟩ ⟨a, b⟩
        obtain ⟨_, ⟨y, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 m
        simp only [L.mul, L.rat, zp, (L.zr _).1, zero_add, abs_mul, abs_of_pos hT] at b
        have : |j| < 1 := by exact_mod_cast (mul_lt_iff_lt_one_left hT).1 b
        obtain rfl := Int.abs_lt_one_iff.1 this
        exact ⟨y, by simpa using a, by simp [ι]⟩
    exact Subgroup.isClosed_of_discreteTopology
  · obtain ⟨K, hK, h⟩ := cov hl k
    refine ⟨(((((isCompact_Icc (a := 0) (b := T)).image L.zr'.1).mul hK).image QuotientGroup.continuous_mk)).of_isClosed_subset
      isClosed_univ fun q _ => ?_⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a, m⟩ := h z
    refine ⟨_, ⟨_, ⟨ln z - ⌊ln z / T⌋ * T, ⟨Int.sub_floor_div_mul_nonneg _ hT, (Int.sub_floor_div_mul_lt _ hT).le⟩, rfl⟩, _, m, rfl⟩, ?_⟩
    have : zr k (ln z - ⌊ln z / T⌋ * T) * (zr k (-ln z) * (ι a * z)) = z * (ι a * zr k T ^ (-⌊ln z / T⌋)) := by
      rw [← mul_assoc, ← L.zr'.2, zp, mul_comm, mul_comm _ z, mul_assoc]; congr 3; push_cast; ring
    refine (congrArg _ this).trans (QuotientGroup.mk_mul_of_mem _ (Subgroup.mul_mem_sup ⟨a, rfl⟩ ⟨_, rfl⟩))

end GeneralLinearForms.Proofs₂.Round
