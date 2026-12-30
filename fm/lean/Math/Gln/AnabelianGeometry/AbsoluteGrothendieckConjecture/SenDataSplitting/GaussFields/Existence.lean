import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.Setting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.Density
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.Naturality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.KummerData

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isCompatibleRootsOfUnity_eps : isCompatibleRootsOfUnity p (eps p) :=
  Classical.epsilon_spec (AbsoluteGrothendieck.GaussFields.LogDerivativeLimits.exists_isCompatibleRootsOfUnity (p := p) (CC := ℂ_[p]))

theorem gaussField_continuous_zc : Continuous (GaussFieldAbelConverse.zc p) :=
  (AddMonoidHomClass.isometry_of_norm (GaussFieldAbelConverse.zc p)
    (fun a : ℤ_[p] => padicComplex_norm_algebraMap (a : ℚ_[p]))).continuous

theorem exists_compatibleRoots_isKummerMap {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
    [IsAlgClosed CC]
    (S : gaussFieldSetting p CC) {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε) (K : Subfield CC) (hK : K = S.FF)
    (i : Fin S.g) : ∃ (r : ℕ → CC) (κ : isometricAutFixing K → ℤ_[p]),
      isCompatiblePowRoots p (S.y i) r ∧ isKummerMap K ε r κ := by
  subst hK
  obtain ⟨r, hr⟩ := exists_isCompatiblePowRoots (p := p) (S.y i)
  have hy : S.y i ∈ S.FF :=
    coe_FF0_subset_FF S (gaussRationalFunctionField_subset_FF0 S (Subfield.subset_closure (Or.inr ⟨i, rfl⟩)))
  obtain ⟨κ, hκ⟩ := exists_isKummerMap_of_isCompatiblePowRoots S hε hy (AbsoluteGrothendieck.GaussFields.LogDerivativeLimits.gaussVariable_ne_zero S i) hr
  exact ⟨r, κ, hr, hκ⟩

theorem nonempty_gaussField : ∀ g : ℕ, Nonempty (GaussField₂ p g) := by
  intro g
  obtain ⟨CC, i1, i2, i3, i4, i5, S, io, hg, hx, hio, hr⟩ := GaussFieldAbelConverse.Ch.exists_gaussFieldSetting p g
  subst hg
  have hFF : S.FF0 = S.FF := by
    rw [S.FF_eq, hx, Set.union_eq_left.2 (Set.singleton_subset_iff.2 (zero_mem S.FF0)),
      Subfield.closure_eq]
  have hε : isCompatibleRootsOfUnity p (fun n => io (eps p n)) := GaussFieldAbelConverse.HiggsFieldBound.et_eps_map io (isCompatibleRootsOfUnity_eps p)
  choose rt κ hk using fun i => exists_compatibleRoots_isKummerMap p S hε S.FF0 hFF i
  exact ⟨{ CC := CC
           norm_p := S.norm_p
           io := io
           io_norm := hio
           zp_cont := (AddMonoidHomClass.isometry_of_norm io hio).continuous.comp (gaussField_continuous_zc p)
           C' := S.C'
           memIffMemRangeEmbedding := hr
           C'_closed := S.C'_closed
           C'_alg := S.C'_algClosed
           θ := S.y
           gauss := S.gauss
           FF := S.FF0
           FF_eq := S.FF0_eq
           dense := GaussFieldAbelConverse.Mx.closure_algebraic_over_FF0_eq_univ S
           rt := rt
           κ := κ
           kum := hk }⟩

end
end AbsoluteGrothendieck.W71.GaussFieldEmbeddings
