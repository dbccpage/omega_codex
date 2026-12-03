import AlgebraicGeometry.Picard.PoincareBundle.AbelianGeometricIntegrality
import AlgebraicGeometry.Picard.PoincareBundle.Canonical.WeilAmpleProductLine
import AlgebraicGeometry.Picard.PoincareBundle.Canonical.WeilPolarizationDescent
import AlgebraicGeometry.Picard.PoincareBundle.Canonical.WeilPositiveDescent
import AlgebraicGeometry.Picard.PoincareBundle.CubicalInducingPointClasses
import AlgebraicGeometry.Picard.PoincareBundle.CubicalInducingProducts
import AlgebraicGeometry.Picard.PoincareBundle.FaithfulFactorDescent
import AlgebraicGeometry.Picard.PoincareBundle.FiberFormulaRecovery
import AlgebraicGeometry.Picard.PoincareBundle.Field.DualComplement
import AlgebraicGeometry.Picard.PoincareBundle.Field.DualGroupHom
import AlgebraicGeometry.Picard.PoincareBundle.Field.DualScalar
import AlgebraicGeometry.Picard.PoincareBundle.Field.Extension
import AlgebraicGeometry.Picard.PoincareBundle.Field.GroupRigidity
import AlgebraicGeometry.Picard.PoincareBundle.Field.ProductBaseChange
import AlgebraicGeometry.Picard.PoincareBundle.Field.QuotientScalarCovers
import AlgebraicGeometry.Picard.PoincareBundle.GeneralFieldHomDescent
import AlgebraicGeometry.Picard.PoincareBundle.GeneralFieldPolarizationDescent
import AlgebraicGeometry.Picard.PoincareBundle.Geometric.PolarizationComparison
import AlgebraicGeometry.Picard.PoincareBundle.Geometric.WeilIsotropy
import AlgebraicGeometry.Picard.PoincareBundle.GroundFormulaGeometricPositivity
import AlgebraicGeometry.Picard.PoincareBundle.InducingClass
import AlgebraicGeometry.Picard.PoincareBundle.InducingNormalization
import AlgebraicGeometry.Picard.PoincareBundle.InducingPullback
import AlgebraicGeometry.Picard.PoincareBundle.InducingMap
import AlgebraicGeometry.Picard.PoincareBundle.InducingPicardPullback
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.ContainmentBaseChange
import AlgebraicGeometry.Picard.PoincareBundle.MonoidalHomReflection
import AlgebraicGeometry.Picard.PoincareBundle.MonoidalScalarPreservation
import AlgebraicGeometry.Picard.PoincareBundle.PolarizationTypeDescent
import AlgebraicGeometry.Picard.PoincareBundle.PositiveFormulaAffineSquare
import AlgebraicGeometry.Picard.PoincareBundle.RepresentedDualBaseChange
import AlgebraicGeometry.Picard.PoincareBundle.Scalar.FactorDescent
import AlgebraicGeometry.Picard.PoincareBundle.UniversalKernelFrameEvaluation
import AlgebraicGeometry.Picard.PoincareBundle.IntersectionObstructionValues
import AlgebraicGeometry.Picard.PoincareBundle.KernelFrameSymmetryValue
import AlgebraicGeometry.Picard.PoincareBundle.SecondKernelFrameEvaluation
import AlgebraicGeometry.Picard.PoincareBundle.Canonical.GlobalKernelIsotropy
import AlgebraicGeometry.Picard.PoincareBundle.Canonical.IsotropicLineDescent
import AlgebraicGeometry.Picard.PoincareBundle.Reference.IsotropicLineDescent
import AlgebraicGeometry.Picard.PoincareBundle.InducingLineFormulaTransport
import AlgebraicGeometry.Picard.PoincareBundle.Reference.IsotropicAmpleDescent
import AlgebraicGeometry.Picard.PoincareBundle.PolarizedAmpleLineDescent
import AlgebraicGeometry.Picard.PoincareBundle.Canonical.WeilAmpleLineDescent
import AlgebraicGeometry.Picard.PoincareBundle.Finite.AlgebraCharacter
import AlgebraicGeometry.Picard.PoincareBundle.Finite.CoalgebraGroupLike
import AlgebraicGeometry.Picard.PoincareBundle.MultiplicationSquareProducts
import AlgebraicGeometry.Picard.PoincareBundle.Pulled.KernelUnitValues
import AlgebraicGeometry.Picard.PoincareBundle.Pulled.UnitContraction
import AlgebraicGeometry.Picard.PoincareBundle.Scalar.KernelUnitValues
import AlgebraicGeometry.Picard.PoincareBundle.Pulled.VerticalUnitDescent
import AlgebraicGeometry.Picard.PoincareBundle.Scalar.IntrinsicLineDescent
import AlgebraicGeometry.Picard.PoincareBundle.Scalar.IntrinsicComparison
import AlgebraicGeometry.Picard.PoincareBundle.Vertical.ParameterTranslations
import AlgebraicGeometry.Picard.PoincareBundle.Vertical.ParameterIntrinsicDescent
import AlgebraicGeometry.Picard.PoincareBundle.Intrinsic.DescentOverTests
import AlgebraicGeometry.Picard.PoincareBundle.Intrinsic.DescentIso
import AlgebraicGeometry.Picard.PoincareBundle.Pulled.FiberIsoNaturality
import AlgebraicGeometry.Picard.PoincareBundle.ParameterIntrinsicCompatibility
import AlgebraicGeometry.Picard.PoincareBundle.Intrinsic.TranslationTests
import AlgebraicGeometry.Picard.PoincareBundle.ParameterIntrinsicIso
import AlgebraicGeometry.Picard.PoincareBundle.Intrinsic.CanonicalCompatibility
import AlgebraicGeometry.Picard.PoincareBundle.Ordinary.DescentIso
import AlgebraicGeometry.Picard.PoincareBundle.Ordinary.KernelPairCompatibility
import AlgebraicGeometry.Picard.PoincareBundle.Intrinsic.LineRecovery
import AlgebraicGeometry.Picard.PoincareBundle.SquareIntrinsicFiberFormula
import AlgebraicGeometry.Picard.PoincareBundle.Scalar.DescentRecovery
import AlgebraicGeometry.Picard.PoincareBundle.SquareIntrinsicBaseFormula
import AlgebraicGeometry.Picard.PoincareBundle.ParameterSquareData
import AlgebraicGeometry.Picard.PoincareBundle.ParameterSquarePointFormula
import AlgebraicGeometry.Picard.PoincareBundle.ParameterSquareIntrinsic
import AlgebraicGeometry.Picard.PoincareBundle.ParameterSquareDescent
import AlgebraicGeometry.Picard.PoincareBundle.Finite.WeightCharacter
import AlgebraicGeometry.Picard.PoincareBundle.ParameterLineRecovery
import AlgebraicGeometry.Picard.PoincareBundle.Scalar.ParameterRecovery
import AlgebraicGeometry.Picard.PoincareBundle.CharacterFamilySquare
import AlgebraicGeometry.Picard.PoincareBundle.CharacterFamilyLine
import AlgebraicGeometry.Picard.PoincareBundle.Recovered.IntrinsicScalars
import AlgebraicGeometry.Picard.PoincareBundle.Recovered.KernelPairingCharacter
import AlgebraicGeometry.Picard.PoincareBundle.CharacterFamilyFrames
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.IntrinsicPairing
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.PointNormalization
import AlgebraicGeometry.Picard.PoincareBundle.CharacterComparison
import AlgebraicGeometry.Picard.PoincareBundle.CharacterScalars
import AlgebraicGeometry.Picard.PoincareBundle.CharacterFamilyScalars
import AlgebraicGeometry.Picard.PoincareBundle.ParameterCharacterValues
import AlgebraicGeometry.Picard.PoincareBundle.CharacterFamilyEvaluation
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.CharacterEvaluation
import AlgebraicGeometry.Picard.PoincareBundle.WeilCharacterTransport
import AlgebraicGeometry.Picard.PoincareBundle.WeilIntrinsicCharacter
import AlgebraicGeometry.Picard.PoincareBundle.CartierTorsionRepresentative
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.PointComposition
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.TorsionCharacter
import AlgebraicGeometry.Picard.PoincareBundle.Canonical.ScalarLineIso
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.KernelPointPairing
import AlgebraicGeometry.Picard.PoincareBundle.Intrinsic.KernelTranslation
import AlgebraicGeometry.Picard.PoincareBundle.CartierKernelPairingComparison
import AlgebraicGeometry.Picard.PoincareBundle.CartierSheafPoint
import AlgebraicGeometry.Picard.PoincareBundle.CharacterSectionEvaluation
import AlgebraicGeometry.Picard.PoincareBundle.WeilTorsionCharacter
import AlgebraicGeometry.Picard.PoincareBundle.WeilUnitDetection
import AlgebraicGeometry.Picard.PoincareBundle.WeilKernelPairingComparison
import AlgebraicGeometry.Picard.PoincareBundle.Canonical.DualDataEquality
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Algebra.Group.Subgroup.Basic
import AlgebraicGeometry.Picard.PoincareBundle.Line.Bundles
import AlgebraicGeometry.Picard.PoincareBundle.Affine.Descent
import AlgebraicGeometry.Picard.PoincareBundle.TildePullback
import AlgebraicGeometry.Picard.PoincareBundle.QuasiCoherent
import AlgebraicGeometry.Picard.PoincareBundle.Affine.Classification
import AlgebraicGeometry.Picard.PoincareBundle.Geometric.AffineDescent
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.Scheme
import AlgebraicGeometry.Picard.PoincareBundle.BeckDescent
import AlgebraicGeometry.Picard.PoincareBundle.ModuleLocality
import AlgebraicGeometry.Picard.PoincareBundle.Open.BaseChange
import AlgebraicGeometry.Picard.PoincareBundle.Open.Descent
import AlgebraicGeometry.Picard.PoincareBundle.InvariantRestriction
import AlgebraicGeometry.Picard.PoincareBundle.Affine.QuasiCoherent
import AlgebraicGeometry.Picard.PoincareBundle.Affine.Invariant
import AlgebraicGeometry.Picard.PoincareBundle.GlobalLineDescent
import AlgebraicGeometry.Picard.PoincareBundle.Line.DescentUniqueness
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.Splitting
import AlgebraicGeometry.Picard.PoincareBundle.DualMaps
import AlgebraicGeometry.Picard.PoincareBundle.Origin
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.Pair
import AlgebraicGeometry.Picard.PoincareBundle.ModuleBaseChangeFunctor
import AlgebraicGeometry.Picard.PoincareBundle.ModuleBaseChangeMate
import AlgebraicGeometry.Picard.PoincareBundle.ModuleDescentBaseChange
import AlgebraicGeometry.Picard.PoincareBundle.SwitchLineDescent
import AlgebraicGeometry.Picard.PoincareBundle.Cech.Switch
import AlgebraicGeometry.Picard.PoincareBundle.Cech.Diagonal
import AlgebraicGeometry.Picard.PoincareBundle.Cech.Symmetry
import AlgebraicGeometry.Picard.PoincareBundle.Cech.ModelLinearity
import AlgebraicGeometry.Picard.PoincareBundle.Cech.TripleExtension
import AlgebraicGeometry.Picard.PoincareBundle.ExtensionComposition
import AlgebraicGeometry.Picard.PoincareBundle.Cech.FlatCoordinates
import AlgebraicGeometry.Picard.PoincareBundle.Cech.Permutations
import AlgebraicGeometry.Picard.PoincareBundle.EffectiveCechDescent
import AlgebraicGeometry.Picard.PoincareBundle.Geometric.KernelLinearization
import AlgebraicGeometry.Picard.PoincareBundle.Affine.SectionsPullback
import AlgebraicGeometry.Picard.PoincareBundle.Affine.PushforwardSections
import AlgebraicGeometry.Picard.PoincareBundle.TildeMate
import AlgebraicGeometry.Picard.PoincareBundle.Affine.Composition
import AlgebraicGeometry.Picard.PoincareBundle.Geometric.CocycleDescent
import AlgebraicGeometry.Picard.PoincareBundle.Intrinsic.CechCocycle
import AlgebraicGeometry.Picard.PoincareBundle.Affine.CechCoordinates
import AlgebraicGeometry.Picard.PoincareBundle.Affine.IntrinsicComparison
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.UnderlyingDescent
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.AffineCharts
import AlgebraicGeometry.Picard.PoincareBundle.Cech.InvariantUniversal
import AlgebraicGeometry.Picard.PoincareBundle.Cech.CoalgebraMorphisms
import AlgebraicGeometry.Picard.PoincareBundle.Cech.DescentRecovery
import AlgebraicGeometry.Picard.PoincareBundle.Geometric.CechRecovery
import AlgebraicGeometry.Picard.PoincareBundle.Affine.CechInvariantQuasiCoherent
import AlgebraicGeometry.Picard.PoincareBundle.GluingReflection
import AlgebraicGeometry.Picard.PoincareBundle.Cech.MorphismDescent
import AlgebraicGeometry.Picard.PoincareBundle.Affine.Factorization
import AlgebraicGeometry.Picard.PoincareBundle.Affine.CechEffectivity
import AlgebraicGeometry.Picard.PoincareBundle.Affine.CechPullback
import AlgebraicGeometry.Picard.PoincareBundle.EqualizerTargetChange
import AlgebraicGeometry.Picard.PoincareBundle.Cech.OverlapExtension
import AlgebraicGeometry.Picard.PoincareBundle.Geometric.OverlapInvariant
import AlgebraicGeometry.Picard.PoincareBundle.Ordinary.AffineEffectivity
import AlgebraicGeometry.Picard.PoincareBundle.Open.CechInvariant
import AlgebraicGeometry.Picard.PoincareBundle.Open.SquareNormalization
import AlgebraicGeometry.Picard.PoincareBundle.Cech.InvariantObjectChange
import AlgebraicGeometry.Picard.PoincareBundle.Ordinary.LineDescentUniqueness
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.GlobalLineDescent
import AlgebraicGeometry.Picard.PoincareBundle.Tensor.LinePullback
import AlgebraicGeometry.Picard.PoincareBundle.Bilinear.ContractionPullback
import AlgebraicGeometry.Picard.PoincareBundle.Bilinear.GlobalDescent
import AlgebraicGeometry.Picard.PoincareBundle.SplitMultiplicativeLineDescent
import AlgebraicGeometry.Picard.PoincareBundle.Biextension.Square
import AlgebraicGeometry.Picard.PoincareBundle.Biextension.PairingBilinear
import AlgebraicGeometry.Picard.PoincareBundle.Biextension.AxisData
import AlgebraicGeometry.Picard.PoincareBundle.RectangularLineDescent
import AlgebraicGeometry.Picard.PoincareBundle.Isotropic.BiextensionLineDescent
import AlgebraicGeometry.Picard.PoincareBundle.ConcreteKernelPairing
import AlgebraicGeometry.Picard.PoincareBundle.Canonical.BiextensionAxes
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.TorsionKernelFrame
import AlgebraicGeometry.Picard.PoincareBundle.CanonicalPoincare.Obstruction
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.FramesFromGlobal
import AlgebraicGeometry.Picard.PoincareBundle.FiberFrameProducts
import AlgebraicGeometry.Picard.PoincareBundle.FiberBilinearComposition
import AlgebraicGeometry.Picard.PoincareBundle.Pulled.LineBilinear
import AlgebraicGeometry.Picard.PoincareBundle.Bilinear.AlgebraTransport
import AlgebraicGeometry.Picard.PoincareBundle.Pulled.KernelFrames
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.FramesPullback
import AlgebraicGeometry.Picard.PoincareBundle.CanonicalPoincare.LineDescent
import AlgebraicGeometry.Picard.PoincareBundle.TorsionPairing
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.CentralFrames
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.ProductEquivariance
import AlgebraicGeometry.Picard.PoincareBundle.TransverseProductEquivariance
import AlgebraicGeometry.Picard.PoincareBundle.Bilinear.DescentRecovery
import AlgebraicGeometry.Picard.PoincareBundle.Product.GlobalDescent
import AlgebraicGeometry.Picard.PoincareBundle.Geometric.RecoveredFibers
import AlgebraicGeometry.Picard.PoincareBundle.Bilinear.RecoveryCompatibility
import AlgebraicGeometry.Picard.PoincareBundle.QuotientBilinearEquivariance
import AlgebraicGeometry.Picard.PoincareBundle.CanonicalPoincare.FiberProduct
import AlgebraicGeometry.Picard.PoincareBundle.Product.SquareRecoveryFormula
import AlgebraicGeometry.Picard.PoincareBundle.CanonicalPoincare.VerticalFibers
import AlgebraicGeometry.Picard.PoincareBundle.EquivariantGlobalProductRecovery
import AlgebraicGeometry.Picard.PoincareBundle.EquivariantVerticalProductRecovery
import AlgebraicGeometry.Picard.PoincareBundle.Recovered.ProductBilinear
import AlgebraicGeometry.Picard.PoincareBundle.Bilinear.PullbackFaithful
import AlgebraicGeometry.Picard.PoincareBundle.Recovered.MorphismDescent
import AlgebraicGeometry.Picard.PoincareBundle.Neutral.AxisTransport
import AlgebraicGeometry.Picard.PoincareBundle.CanonicalPoincare.NeutralFibers
import AlgebraicGeometry.Picard.PoincareBundle.CanonicalPoincare.SecondUnitFrame
import AlgebraicGeometry.Picard.PoincareBundle.CanonicalPoincare.Homomorphism
import AlgebraicGeometry.Picard.PoincareBundle.CanonicalPoincare.PoincarePullback
import AlgebraicGeometry.Picard.PoincareBundle.Biextension.PowerClasses
import AlgebraicGeometry.Picard.PoincareBundle.CanonicalPoincare.Uniqueness
import AlgebraicGeometry.Picard.PoincareBundle.ComplementaryIsogeny
import AlgebraicGeometry.Picard.PoincareBundle.CoprimeOrthogonalProduct
import AlgebraicGeometry.Picard.PoincareBundle.CoprimeOrthogonalRepresented
import AlgebraicGeometry.Picard.PoincareBundle.CoprimePairing
import AlgebraicGeometry.Picard.PoincareBundle.DescendedIsogeny
import AlgebraicGeometry.Picard.PoincareBundle.DescendedScalarComplement
import AlgebraicGeometry.Picard.PoincareBundle.DualMapCongruence
import AlgebraicGeometry.Picard.PoincareBundle.EffectiveOverQuotient
import AlgebraicGeometry.Picard.PoincareBundle.Finite.DualPullback
import AlgebraicGeometry.Picard.PoincareBundle.HomogeneousComparison
import AlgebraicGeometry.Picard.PoincareBundle.Line.Comparison
import AlgebraicGeometry.Picard.PoincareBundle.DualHomomorphism
import AlgebraicGeometry.Picard.PoincareBundle.FamilyIdentity
import AlgebraicGeometry.Picard.PoincareBundle.PullbackInjective
import AlgebraicGeometry.Picard.PoincareBundle.TensorPullback
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.ScalarClasses
import AlgebraicGeometry.Picard.PoincareBundle.PositiveMultiple
import AlgebraicGeometry.Picard.PoincareBundle.PositiveScalar
import AlgebraicGeometry.Picard.PoincareBundle.Product.KernelQuotient
import AlgebraicGeometry.Picard.PoincareBundle.Product.Noetherian
import AlgebraicGeometry.Picard.PoincareBundle.RelativeComparison
import AlgebraicGeometry.Picard.PoincareBundle.Scalar.Complement
import AlgebraicGeometry.Picard.PoincareBundle.Scalar.PullbackCancellation
import AlgebraicGeometry.Picard.PoincareBundle.SharedDualComplement
import AlgebraicGeometry.Picard.PoincareBundle.SharedRepresentation
import AlgebraicGeometry.Picard.PoincareBundle.SharedTorsionHomomorphism
import AlgebraicGeometry.Picard.PoincareBundle.SharedTorsionIsogeny
import AlgebraicGeometry.Picard.PoincareBundle.TorsionHomomorphism
import AlgebraicGeometry.Picard.PoincareBundle.Affine.FamilyFrameUniqueness
import AlgebraicGeometry.Picard.PoincareBundle.Canonical.PairingValues
import AlgebraicGeometry.Picard.PoincareBundle.CanonicalPoincare.FamilyIso
import AlgebraicGeometry.Picard.PoincareBundle.CoprimeKernelEmbedding
import AlgebraicGeometry.Picard.PoincareBundle.DiagonalLineAmpleness
import AlgebraicGeometry.Picard.PoincareBundle.DiagonalLineClass
import AlgebraicGeometry.Picard.PoincareBundle.DiagonalRecovery
import AlgebraicGeometry.Picard.PoincareBundle.FamilyZeroRestriction
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.Orthogonal
import AlgebraicGeometry.Picard.PoincareBundle.HomogeneousSectionEquality
import AlgebraicGeometry.Picard.PoincareBundle.KernelFrame.Global
import AlgebraicGeometry.Picard.PoincareBundle.KernelFrame.Rigidity
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.ParameterSquare
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.PreimageQuotient
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.SplitInclusions
import AlgebraicGeometry.Picard.PoincareBundle.NormalizedKernelFrame
import AlgebraicGeometry.Picard.PoincareBundle.NormalizedComparison
import AlgebraicGeometry.Picard.PoincareBundle.NormalizedPositiveFormula
import AlgebraicGeometry.Picard.PoincareBundle.PairingIsoTransport
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.FamilyKernel
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.FamilyNormalization
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.LineClasses
import AlgebraicGeometry.Picard.PoincareBundle.Product.PairingValues
import AlgebraicGeometry.Picard.PoincareBundle.PullSectionEquality
import AlgebraicGeometry.Picard.PoincareBundle.Pulled.DiagonalPositivity
import AlgebraicGeometry.Picard.PoincareBundle.RepresentedFamilyIsomorphism
import AlgebraicGeometry.Picard.PoincareBundle.SecondUnitRecovery
import AlgebraicGeometry.Picard.PoincareBundle.SplitKernelPairing
import AlgebraicGeometry.Picard.PoincareBundle.Tensor.ClassComparison
import AlgebraicGeometry.Picard.PoincareBundle.MultiplicationPullbackSquare
import AlgebraicGeometry.Picard.PoincareBundle.KernelFrame.CoordinateMap
import AlgebraicGeometry.Picard.PoincareBundle.KernelFrame.FixedMap
import AlgebraicGeometry.Picard.PoincareBundle.KernelFrame.PullbackSquare
import AlgebraicGeometry.Picard.PoincareBundle.KernelFrame.CoordinateTransverse
import AlgebraicGeometry.Picard.PoincareBundle.MultiplicationRestrictionCommutes
import AlgebraicGeometry.Picard.PoincareBundle.KernelFrame.SquareTransverse
import AlgebraicGeometry.Picard.PoincareBundle.IdentityKernelFrames
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.FramesSubgroup
import AlgebraicGeometry.Picard.PoincareBundle.KernelFrame.SquareValues
import AlgebraicGeometry.Picard.PoincareBundle.Pulled.KernelFrameIsotropy
import AlgebraicGeometry.Picard.PoincareBundle.Vertical.KernelFrameRigidity
import AlgebraicGeometry.Picard.PoincareBundle.IsomorphicKernelFrames
import AlgebraicGeometry.Picard.PoincareBundle.Biextension.OriginNormalization
import AlgebraicGeometry.Picard.PoincareBundle.TransverseKernelOriginUnits
import AlgebraicGeometry.Picard.PoincareBundle.ExchangedKernelFrames
import AlgebraicGeometry.Picard.PoincareBundle.IsomorphicBiextensionIsotropy
import AlgebraicGeometry.Picard.PoincareBundle.Symmetric.KernelIsotropy
import AlgebraicGeometry.Picard.PoincareBundle.Recovered.KernelIsotropy
import AlgebraicGeometry.Picard.PoincareBundle.MixedCanonicalKernelPairing
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.KernelOrthogonal
import AlgebraicGeometry.Picard.PoincareBundle.PullbackKernelContainment
import AlgebraicGeometry.Picard.PoincareBundle.EffectiveQuotientFactor
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.DecompositionQuotient
import AlgebraicGeometry.Picard.PoincareBundle.OrthogonalKernelDecomposition
import AlgebraicGeometry.Picard.PoincareBundle.CoprimeDescendedKernelIso
import AlgebraicGeometry.Picard.PoincareBundle.OrthogonalKernelImageChange
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.CoprimeKernelIso
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.Degree
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.TypeTransport
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.TypeDescent
import AlgebraicGeometry.Picard.PoincareBundle.CanonicalPoincare.FamilyRecovery
import AlgebraicGeometry.Picard.PoincareBundle.SharedTorsionKernelIso
import AlgebraicGeometry.Picard.PoincareBundle.SharedTorsionType
import AlgebraicGeometry.Picard.PoincareBundle.TypedKernelAnnihilator
import AlgebraicGeometry.Picard.PoincareBundle.SharedTorsionTypedIsogeny
import AlgebraicGeometry.Picard.PoincareBundle.FramedDescentPairing
import AlgebraicGeometry.Picard.PoincareBundle.TransverseCharacterRatio
import AlgebraicGeometry.Picard.PoincareBundle.Vertical.KernelDescent
import AlgebraicGeometry.Picard.PoincareBundle.Vertical.DescentTranslation
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.ScalarLineIso
import AlgebraicGeometry.Picard.PoincareBundle.Reference.PositiveFormula
import AlgebraicGeometry.Picard.PoincareBundle.Reference.Symmetry
import AlgebraicGeometry.Picard.PoincareBundle.Reference.PairingIndependence
import AlgebraicGeometry.Picard.PoincareBundle.Reference.TypedDescent
import AlgebraicGeometry.Picard.PoincareBundle.PolarizationTorsionPairing
import AlgebraicGeometry.Picard.PoincareBundle.PolarizedTypedDescent
import AlgebraicGeometry.Picard.PoincareBundle.FramedDescentIso
import AlgebraicGeometry.Picard.PoincareBundle.IsomorphicCoordinateTransport
import AlgebraicGeometry.Picard.PoincareBundle.IsomorphicVerticalDescent
import AlgebraicGeometry.Picard.PoincareBundle.Vertical.ParameterKernelFrames
import AlgebraicGeometry.Picard.PoincareBundle.Vertical.ParameterProducts
import AlgebraicGeometry.Picard.PoincareBundle.GlobalVerticalDescentCharacter
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.GlobalFrameEvaluation
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.GlobalFrameProducts
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.GlobalDescentCharacter
import AlgebraicGeometry.Picard.PoincareBundle.Pulled.MultiplicationUnits
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.ScalarProductIso
import AlgebraicGeometry.Picard.PoincareBundle.KernelFrame.Ext
import AlgebraicGeometry.Picard.PoincareBundle.IsomorphicVerticalCharacter
import AlgebraicGeometry.Picard.PoincareBundle.Scalar.PullbackKernelFrames
import AlgebraicGeometry.Picard.PoincareBundle.Intrinsic.PullbackLineDescent
import AlgebraicGeometry.Picard.PoincareBundle.Affine.CocyclePoints
import AlgebraicGeometry.Picard.PoincareBundle.Affine.CocycleUniversalMaps
import AlgebraicGeometry.Picard.PoincareBundle.AlgebraCocycleAssociativity
import AlgebraicGeometry.Picard.PoincareBundle.AlgebraCocycleNormalization
import AlgebraicGeometry.Picard.PoincareBundle.AlgebraCocycleSplitting
import AlgebraicGeometry.Picard.PoincareBundle.AssociativeFrameCocycle
import AlgebraicGeometry.Picard.PoincareBundle.Bilinear.SectionFrames
import AlgebraicGeometry.Picard.PoincareBundle.Bilinear.UnitSections
import AlgebraicGeometry.Picard.PoincareBundle.Canonical.BundledDual
import AlgebraicGeometry.Picard.PoincareBundle.Canonical.WeilData
import AlgebraicGeometry.Picard.PoincareBundle.Canonical.WeilPolarizedDescent
import AlgebraicGeometry.Picard.PoincareBundle.CoalgebraTensorMaps
import AlgebraicGeometry.Picard.PoincareBundle.CocycleComultiplication
import AlgebraicGeometry.Picard.PoincareBundle.CocyclePointEvaluation
import AlgebraicGeometry.Picard.PoincareBundle.CocycleSchemeEquation
import AlgebraicGeometry.Picard.PoincareBundle.CocycleSchemeSolution
import AlgebraicGeometry.Picard.PoincareBundle.Finite.AffineLineFrame
import AlgebraicGeometry.Picard.PoincareBundle.Finite.AffineLineSections
import AlgebraicGeometry.Picard.PoincareBundle.Finite.CocycleSchemeValues
import AlgebraicGeometry.Picard.PoincareBundle.Finite.MultiplicativeLineSplitting
import AlgebraicGeometry.Picard.PoincareBundle.Finite.NormalizedLineFrame
import AlgebraicGeometry.Picard.PoincareBundle.Finite.SymmetricCocycle
import AlgebraicGeometry.Picard.PoincareBundle.GivenDualGroupCompatibility
import AlgebraicGeometry.Picard.PoincareBundle.GlobalNormalizedLineFrame
import AlgebraicGeometry.Picard.PoincareBundle.Line.NaturalSchemeCocycle
import AlgebraicGeometry.Picard.PoincareBundle.MultiplicativeFrameCoefficients
import AlgebraicGeometry.Picard.PoincareBundle.MultiplicativeFrameCorrection
import AlgebraicGeometry.Picard.PoincareBundle.MultiplicativeLineCocycle
import AlgebraicGeometry.Picard.PoincareBundle.MultiplicativeSectionFrames
import AlgebraicGeometry.Picard.PoincareBundle.NaturalAlgebraCocycle
import AlgebraicGeometry.Picard.PoincareBundle.NaturalProductFrames
import AlgebraicGeometry.Picard.PoincareBundle.NaturalSchemeCocycle
import AlgebraicGeometry.Picard.PoincareBundle.Reference.StandardWeilValue
import AlgebraicGeometry.Picard.PoincareBundle.Reference.Torsion
import AlgebraicGeometry.Picard.PoincareBundle.Reference.WeilPairing
import AlgebraicGeometry.Picard.PoincareBundle.RescaledFiberFrameNaturality
import AlgebraicGeometry.Picard.PoincareBundle.RescaledLineFrames
import AlgebraicGeometry.Picard.PoincareBundle.SchemeCocycleCoordinates
import AlgebraicGeometry.Picard.PoincareBundle.SchemeCocycleRecovery
import AlgebraicGeometry.Picard.PoincareBundle.SchemeCocycleSplitting
import AlgebraicGeometry.Picard.PoincareBundle.StandardWeilPolarizedDescent
import AlgebraicGeometry.Picard.PoincareBundle.StandardWeilTypedDescent
import AlgebraicGeometry.Picard.PoincareBundle.Symmetric.CocycleCoalgebra
import AlgebraicGeometry.Picard.PoincareBundle.TorsionPairingApply
import AlgebraicGeometry.Picard.PoincareBundle.TwistedGroupLikeUnit
import AlgebraicGeometry.Picard.PoincareBundle.UniversalCocycleProduct
import AlgebraicGeometry.Picard.PoincareBundle.WeilCanonicalTorsionPairing
import AlgebraicGeometry.Picard.PoincareBundle.Finite.GroupLineFrame
import AlgebraicGeometry.Picard.PoincareBundle.SchemeCocycleTransport
import AlgebraicGeometry.Picard.PoincareBundle.Finite.GroupCocycleSplitting
import AlgebraicGeometry.Picard.PoincareBundle.Finite.GroupMultiplicativeSplitting
import AlgebraicGeometry.Picard.PoincareBundle.TripleTensorPowerIso
import AlgebraicGeometry.Picard.PoincareBundle.PositiveFormulaPowers
import AlgebraicGeometry.Picard.PoincareBundle.Poincare.PowerLineIso
import AlgebraicGeometry.Picard.PoincareBundle.PositiveFormulaIsomorphism
import AlgebraicGeometry.Picard.PoincareBundle.PositivePoincareMultiple
import AlgebraicGeometry.Picard.PoincareBundle.FramedFormulaPullback
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.LineTransport
import AlgebraicGeometry.Picard.PoincareBundle.Finite.KernelLineTransport
import AlgebraicGeometry.Picard.PoincareBundle.SectionNormalizedTransport
import AlgebraicGeometry.Picard.PoincareBundle.NormalizedKernelTranslation
import AlgebraicGeometry.Picard.PoincareBundle.Line.AutomorphismUnits
import AlgebraicGeometry.Picard.PoincareBundle.ProperProductLineUnits
import AlgebraicGeometry.Picard.PoincareBundle.Line.IsoRatios
import AlgebraicGeometry.Picard.PoincareBundle.ProperProductUnitNaturality
import AlgebraicGeometry.Picard.PoincareBundle.IsomorphismDefectCocycle
import AlgebraicGeometry.Picard.PoincareBundle.Subgroup.TranslationFibers
import AlgebraicGeometry.Picard.PoincareBundle.FiberIsomorphismRatios
import AlgebraicGeometry.Picard.PoincareBundle.Subgroup.TranslationDefect
import AlgebraicGeometry.Picard.PoincareBundle.Subgroup.ProductDefect
import AlgebraicGeometry.Picard.PoincareBundle.Subgroup.DefectParameters
import AlgebraicGeometry.Picard.PoincareBundle.Subgroup.DefectCoordinates
import AlgebraicGeometry.Picard.PoincareBundle.Subgroup.DefectCocycle
import AlgebraicGeometry.Picard.PoincareBundle.NormalizedTranslationUnit
import AlgebraicGeometry.Picard.PoincareBundle.Subgroup.TransportUnit
import AlgebraicGeometry.Picard.PoincareBundle.NormalizedDefectUnitLaws
import AlgebraicGeometry.Picard.PoincareBundle.ScaledLineIsomorphisms
import AlgebraicGeometry.Picard.PoincareBundle.ScaledFiberIsomorphisms
import AlgebraicGeometry.Picard.PoincareBundle.Symmetric.TranslationCocycle
import AlgebraicGeometry.Picard.PoincareBundle.CorrectedSubgroupTransport
import AlgebraicGeometry.Picard.PoincareBundle.Symmetric.KernelLinearization
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.TransportLineDescent
import AlgebraicGeometry.Picard.PoincareBundle.Symmetric.KernelLineDescent
import AlgebraicGeometry.Picard.PoincareBundle.TransportDefectComparison
import AlgebraicGeometry.Picard.PoincareBundle.Subgroup.TranslationRatio
import AlgebraicGeometry.Picard.PoincareBundle.TranslationDefectChange
import AlgebraicGeometry.Picard.PoincareBundle.TranslationSymmetryIndependence
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.TranslationSymmetricDescent
import AlgebraicGeometry.Picard.PoincareBundle.Line.BilinearSelfSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.Line.TensorSelfSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.RigidifiedFormulaEquivariance
import AlgebraicGeometry.Picard.PoincareBundle.TripleTensorFactorSwap
import AlgebraicGeometry.Picard.PoincareBundle.Tensor.CongrMapComparison
import AlgebraicGeometry.Picard.PoincareBundle.Tensor.LineIsoCoherence
import AlgebraicGeometry.Picard.PoincareBundle.Tensor.SwapNaturality
import AlgebraicGeometry.Picard.PoincareBundle.Tensor.CongrComposition
import AlgebraicGeometry.Picard.PoincareBundle.Tensor.FixedRestriction
import AlgebraicGeometry.Picard.PoincareBundle.Tensor.PullbackSwap
import AlgebraicGeometry.Picard.PoincareBundle.Tensor.NormalizedRestriction
import AlgebraicGeometry.Picard.PoincareBundle.Tensor.ExchangedRestriction
import AlgebraicGeometry.Picard.PoincareBundle.ExternalTensorSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.FixedFiberSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.InducingFormulaSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.InducingFormulaFieldSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.Reference.FormulaSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.EquivariantLineContraction
import AlgebraicGeometry.Picard.PoincareBundle.Line.SymmetryFibers
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.IntersectionSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.IntersectionFramePullbacks
import AlgebraicGeometry.Picard.PoincareBundle.SymmetryTransportedFrames
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.IntersectionFrameExchange
import AlgebraicGeometry.Picard.PoincareBundle.RestrictedLineEquivariance
import AlgebraicGeometry.Picard.PoincareBundle.Tensor.CompositionForward
import AlgebraicGeometry.Picard.PoincareBundle.Tensor.SquareComparison
import AlgebraicGeometry.Picard.PoincareBundle.RestrictedTensorSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.RestrictedBilinearEquivariance
import AlgebraicGeometry.Picard.PoincareBundle.Isotropic.InducingProductSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.Symmetric.ProductOriginTransport
import AlgebraicGeometry.Picard.PoincareBundle.Reference.IsotropicInducingProduct
import AlgebraicGeometry.Picard.PoincareBundle.ProperOriginCoefficients
import AlgebraicGeometry.Picard.PoincareBundle.Bilinear.RestrictionComposition
import AlgebraicGeometry.Picard.PoincareBundle.Bilinear.RestrictionSquare
import AlgebraicGeometry.Picard.PoincareBundle.FramedInducingFormula
import AlgebraicGeometry.Picard.PoincareBundle.FramedSubgroupInducingProduct
import AlgebraicGeometry.Picard.PoincareBundle.FramedTensorContraction
import AlgebraicGeometry.Picard.PoincareBundle.FramedSubgroupFiberProducts
import AlgebraicGeometry.Picard.PoincareBundle.IntersectionFrameValues
import AlgebraicGeometry.Picard.PoincareBundle.Kernel.NeutralRowFrame
import AlgebraicGeometry.Picard.PoincareBundle.Isotropic.OriginFrameComparison
import AlgebraicGeometry.Picard.PoincareBundle.NaturalOriginLineFrames
import AlgebraicGeometry.Picard.PoincareBundle.ProperFiberAutomorphismScalar
import AlgebraicGeometry.Picard.PoincareBundle.Neutral.RowInducingAutomorphism
import AlgebraicGeometry.Picard.PoincareBundle.EqualOriginRatiosCommutation
import AlgebraicGeometry.Picard.PoincareBundle.Tensor.FiberComposition
import AlgebraicGeometry.Picard.PoincareBundle.Subgroup.ProductNaturality
import AlgebraicGeometry.Picard.PoincareBundle.Bilinear.FiberPresentation
import AlgebraicGeometry.Picard.PoincareBundle.PresentedIsoRestriction
import AlgebraicGeometry.Picard.PoincareBundle.FramedProductPresentation
import AlgebraicGeometry.Picard.PoincareBundle.PresentedFramedProductNaturality
import AlgebraicGeometry.Picard.PoincareBundle.Subgroup.InducingProductPresentation
import AlgebraicGeometry.Picard.PoincareBundle.ExternalTensorPointSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.FixedFiberPointSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.Line.SymmetryFormulaFibers
import AlgebraicGeometry.Picard.PoincareBundle.Tensor.SymmetryAtPoint
import AlgebraicGeometry.Picard.PoincareBundle.Bilinear.ContractionIntertwining
import AlgebraicGeometry.Picard.PoincareBundle.InducingFiberContractionSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.Isotropic.FramePointSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.Symmetric.PresentedInducingProduct
import AlgebraicGeometry.Picard.PoincareBundle.Isotropic.SubgroupFiberCommutativity
import AlgebraicGeometry.Picard.PoincareBundle.Reference.SubgroupProductCommutativity
import AlgebraicGeometry.Picard.PoincareBundle.OriginTranslationRatio
import AlgebraicGeometry.Picard.PoincareBundle.Neutral.RowContractionFormula
import AlgebraicGeometry.Picard.PoincareBundle.Neutral.RowFiberPresentation
import AlgebraicGeometry.Picard.PoincareBundle.Isotropic.NeutralProductComparison
import AlgebraicGeometry.Picard.PoincareBundle.Isotropic.OriginRatios
import AlgebraicGeometry.Picard.PoincareBundle.Isotropic.TranslationCommutation
import AlgebraicGeometry.Picard.PoincareBundle.OriginPathDefectSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.Isotropic.TranslationDefectSymmetry
import AlgebraicGeometry.Picard.PoincareBundle.Isotropic.InducingLineDescent

/-! # Epi -/

namespace OAI.AlgebraicGeometry.Picard.PoincareBundle.Epi.Construction

/-!
# PoincareBundle: polarization descent through a maximal isotropic kernel

`PolarizationDescentTheorem.polarization_descent_through_maximal_isotropic_kernel`
constructs the quotient polarization over an arbitrary field in the base universe.
The actual finite flat quotient isogeny, source polarization, and represented dual
abelian data are the inputs. The prime is coprime to the source polarization degree;
it need not be invertible in the field.

Kernel containment and maximal isotropy concern finite subgroup schemes. The
maximal-isotropy hypothesis is equality of full scheme-valued annihilators after
every algebraically closed field base change. It quantifies over all test schemes
and their base changes, retaining infinitesimal information in characteristic q.

The conclusion gives the actual equation f^dual λ' f = q^h λ, the unchanged
finite-flat degree and geometric kernel type, and positivity on every geometric
fiber. Uniqueness holds for the underlying isogeny of every competing polarization,
regardless of its recorded type; the fixed-type polarization record is unique.

The proof constructs the ample quotient line by effective kernel descent, obtains
its inducing homomorphism from the geometric cube identity and Picard universal
property, and proves the Poincare formula. Faithful algebraic closure and effective
scalar quotients descend the homomorphism to the original field. Constructed scalar
complements prove its isogeny geometry, and geometric comparison gives its type and
positivity. No descended line, linearization, splitting, or polarization is assumed.

`Statements/PoincareBundle.lean` is neither imported nor changed. The declaration below exports
the concrete proved theorem in the PoincareBundle proof namespace.
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.MonObj _root_.AlgebraicGeometry

universe u v

section Categorical

variable {C : Type u} [Category.{v} C]

/-- Pullback along an epimorphism is injective when the target is a dual
object for a contravariant equivalence. -/
theorem dual_pullback_injective
    (D : Cᵒᵖ ≌ C) {A B : C} (f : A ⟶ B) [Epi f] :
    Function.Injective
      (fun p : B ⟶ D.functor.obj (op B) => f ≫ p ≫ D.functor.map f.op) := by
  intro p r h
  have : Mono (D.functor.map f.op) := inferInstance
  apply (cancel_mono (D.functor.map f.op)).mp
  apply (cancel_epi f).mp
  simpa only [Category.assoc] using h

/-- Relations in the slice detect the underlying relations. -/
theorem over_coequalizes_left {S : C} {A B W : Over S}
    (f : A ⟶ B) (g : A ⟶ W)
    (hg : ∀ {T : Over S} (x y : T ⟶ A),
      x ≫ f = y ≫ f → x ≫ g = y ≫ g) :
    ∀ {T : C} (x y : T ⟶ A.left),
      x ≫ f.left = y ≫ f.left → x ≫ g.left = y ≫ g.left := by
  intro T x y hxy
  let T' : Over S := Over.mk (x ≫ A.hom)
  let x' : T' ⟶ A := Over.homMk x rfl
  let y' : T' ⟶ A := Over.homMk y (by
    change y ≫ A.hom = x ≫ A.hom
    rw [← Over.w f, ← Category.assoc, ← Category.assoc, hxy])
  exact congrArg Over.Hom.left (hg x' y' (Over.OverMorphism.ext hxy))

/-- Effective epimorphisms of the underlying objects remain effective
epimorphisms in a slice category. -/
theorem effectiveEpi_over_of_left {S : C} {A B : Over S}
    (f : A ⟶ B) [EffectiveEpi f.left] : EffectiveEpi f := by
  constructor
  refine ⟨{
    desc := fun {W} g hg => ?_
    fac := ?_
    uniq := ?_
  }⟩
  · have hrel : ∀ {T : C} (x y : T ⟶ A.left),
        x ≫ f.left = y ≫ f.left → x ≫ g.left = y ≫ g.left :=
      over_coequalizes_left f g hg
    let d := EffectiveEpi.desc f.left g.left hrel
    refine Over.homMk d ?_
    apply (cancel_epi f.left).mp
    rw [← Category.assoc, EffectiveEpi.fac, Over.w g, Over.w f]
  · intro W g hg
    apply Over.OverMorphism.ext
    dsimp
    apply EffectiveEpi.fac
    exact over_coequalizes_left f g hg
  · intro W g hg m hm
    apply Over.OverMorphism.ext
    exact EffectiveEpi.uniq f.left g.left (over_coequalizes_left f g hg)
      m.left (congrArg Over.Hom.left hm)

end Categorical

section GroupObjects

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {A B Z : C} [GrpObj A] [GrpObj B] [GrpObj Z]

/-- A homomorphism which kills the kernel of an effective quotient
descends uniquely as a morphism. The hypothesis tests the kernel on all
objects, so it also detects nonreduced subgroup schemes. -/
theorem exists_unique_morphism_of_kernel_trivial
    (f : A ⟶ B) [IsMonHom f] [EffectiveEpi f]
    (g : A ⟶ Z) [IsMonHom g]
    (hker : ∀ (T : C) (x : T ⟶ A), x ≫ f = 1 → x ≫ g = 1) :
    ∃! d : B ⟶ Z, f ≫ d = g := by
  have hrel : ∀ {T : C} (x y : T ⟶ A),
      x ≫ f = y ≫ f → x ≫ g = y ≫ g := by
    intro T x y hxy
    have hk : (x / y) ≫ f = 1 := by rw [GrpObj.div_comp, hxy, div_self']
    have hd := hker T (x / y) hk
    rw [GrpObj.div_comp, div_eq_one] at hd
    exact hd
  exact ⟨EffectiveEpi.desc f g hrel, EffectiveEpi.fac f g hrel,
    fun d hd => EffectiveEpi.uniq f g hrel d hd⟩

/-- The descended morphism preserves the group law when the product
of the quotient with itself is epimorphic. -/
theorem isMonHom_of_comp
    (f : A ⟶ B) [IsMonHom f] [Epi (f ⊗ₘ f)]
    (g : A ⟶ Z) [IsMonHom g] (d : B ⟶ Z)
    (hd : f ≫ d = g) : IsMonHom d := by
  constructor
  · rw [← IsMonHom.one_hom f, Category.assoc, hd, IsMonHom.one_hom g]
  · apply (cancel_epi (f ⊗ₘ f)).mp
    rw [← Category.assoc, ← IsMonHom.mul_hom f, Category.assoc, hd,
      IsMonHom.mul_hom g]
    rw [← Category.assoc, tensorHom_comp_tensorHom, hd]

/-- Descent of a group homomorphism from the kernel criterion. -/
theorem exists_unique_hom_of_kernel_trivial
    (f : A ⟶ B) [IsMonHom f] [EffectiveEpi f] [Epi (f ⊗ₘ f)]
    (g : A ⟶ Z) [IsMonHom g]
    (hker : ∀ (T : C) (x : T ⟶ A), x ≫ f = 1 → x ≫ g = 1) :
    ∃! d : B ⟶ Z, IsMonHom d ∧ f ≫ d = g := by
  obtain ⟨d, hd, hu⟩ := exists_unique_morphism_of_kernel_trivial f g hker
  exact ⟨d, ⟨isMonHom_of_comp f g d hd, hd⟩, fun e he => hu e he.2⟩

variable [BraidedCategory C]

/-- Pointwise integer multiplication of a homomorphism into a commutative
group object is again a homomorphism. Multiplicative notation is used
because mathlib's group-object API uses `GrpObj`. -/
theorem isMonHom_pow [IsCommMonObj Z]
    (g : A ⟶ Z) [IsMonHom g] (n : ℕ) : IsMonHom (g ^ n) := by
  induction n with
  | zero =>
      change IsMonHom (1 : A ⟶ Z)
      change IsMonHom (toUnit A ≫ η[Z])
      infer_instance
  | succ n ih =>
      have : IsMonHom (g ^ n) := ih
      rw [pow_succ, Hom.mul_def]
      infer_instance

/-- If the quotient kernel is killed by n, then n times any homomorphism
out of the source descends uniquely through the quotient. -/
theorem exists_unique_multiple_descent
    [IsCommMonObj Z]
    (f : A ⟶ B) [IsMonHom f] [EffectiveEpi f] [Epi (f ⊗ₘ f)]
    (g : A ⟶ Z) [IsMonHom g] (n : ℕ)
    (hker : ∀ (T : C) (x : T ⟶ A), x ≫ f = 1 → x ^ n = 1) :
    ∃! d : B ⟶ Z, IsMonHom d ∧ f ≫ d = g ^ n := by
  have : IsMonHom (g ^ n) := isMonHom_pow g n
  apply exists_unique_hom_of_kernel_trivial f (g ^ n)
  intro T x hx
  rw [MonObj.comp_pow, ← MonObj.pow_comp, hker T x hx, MonObj.one_comp]

end GroupObjects

section Schemes

/-- Flat surjections which are quasi-compact are effective quotients
also as morphisms over their base scheme. -/
theorem effectiveEpi_over_of_fpqc
    {S : Scheme.{u}} {A B : Over S} (f : A ⟶ B)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left] :
    EffectiveEpi f :=
  effectiveEpi_over_of_left f

/-- A property stable under composition and base change is preserved
by products of morphisms over a fixed base. -/
theorem property_tensor_over
    (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    {S : Scheme.{u}} {A B X Y : Over S}
    (f : A ⟶ B) (g : X ⟶ Y) (hf : P f.left) (hg : P g.left) :
    P (f ⊗ₘ g).left := by
  rw [Over.tensorHom_left]
  exact MorphismProperty.pullbackMap hf hg (Over.w f).symm (Over.w g).symm

/-- The product of two fpqc quotient morphisms is still an effective
epimorphism in the slice category. -/
theorem effectiveEpi_tensor_over_of_fpqc
    {S : Scheme.{u}} {A B X Y : Over S}
    (f : A ⟶ B) (g : X ⟶ Y)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    [Flat g.left] [Surjective g.left] [QuasiCompact g.left] :
    EffectiveEpi (f ⊗ₘ g) := by
  let : MorphismProperty.IsStableUnderComposition
      (@AlgebraicGeometry.Surjective.{u}) :=
    ⟨fun _ _ hf hg => ⟨hg.1.comp hf.1⟩⟩
  have : Flat (f ⊗ₘ g).left := property_tensor_over (@Flat) f g inferInstance inferInstance
  have : Surjective (f ⊗ₘ g).left :=
    property_tensor_over (@AlgebraicGeometry.Surjective) f g inferInstance inferInstance
  have : QuasiCompact (f ⊗ₘ g).left :=
    property_tensor_over (@QuasiCompact) f g inferInstance inferInstance
  exact effectiveEpi_over_of_fpqc (f ⊗ₘ g)

/-- A group-scheme homomorphism which vanishes on the scheme-theoretic
kernel of an fpqc quotient has a unique descended group-scheme homomorphism.
Testing all S-schemes retains infinitesimal, nonreduced kernel data. -/
theorem fpqc_group_hom_descent
    {S : Scheme.{u}} {A B Z : Over S}
    [GrpObj A] [GrpObj B] [GrpObj Z]
    (f : A ⟶ B) [IsMonHom f]
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (g : A ⟶ Z) [IsMonHom g]
    (hker : ∀ (T : Over S) (x : T ⟶ A), x ≫ f = 1 → x ≫ g = 1) :
    ∃! d : B ⟶ Z, IsMonHom d ∧ f ≫ d = g := by
  have : EffectiveEpi f := effectiveEpi_over_of_fpqc f
  have : EffectiveEpi (f ⊗ₘ f) := effectiveEpi_tensor_over_of_fpqc f f
  exact exists_unique_hom_of_kernel_trivial f g hker

/-- First factorization in PoincareBundle: containment of the isogeny kernel in
A[n] makes n times a homomorphism factor through the quotient.
This is a scheme-theoretic statement in every characteristic. -/
theorem fpqc_multiple_descent
    {S : Scheme.{u}} {A B Z : Over S}
    [GrpObj A] [GrpObj B] [GrpObj Z] [IsCommMonObj Z]
    (f : A ⟶ B) [IsMonHom f]
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (g : A ⟶ Z) [IsMonHom g] (n : ℕ)
    (hker : ∀ (T : Over S) (x : T ⟶ A), x ≫ f = 1 → x ^ n = 1) :
    ∃! d : B ⟶ Z, IsMonHom d ∧ f ≫ d = g ^ n := by
  have : EffectiveEpi f := effectiveEpi_over_of_fpqc f
  have : EffectiveEpi (f ⊗ₘ f) := effectiveEpi_tensor_over_of_fpqc f f
  exact exists_unique_multiple_descent f g n hker

/-- Kernel containment constructs the unique first Poincare-family quotient factor and its actual line pullback. -/
theorem fpqc_multiple_first_line_factor
    {S : Scheme.{u}} {A B Z X : Over S}
    [GrpObj A] [GrpObj B] [GrpObj Z] [IsCommMonObj Z]
    (f : A ⟶ B) [IsMonHom f] [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (φ : A ⟶ Z) [IsMonHom φ] (n : ℕ)
    (hker : ∀ (T : Over S) (x : T ⟶ A), x ≫ f = 1 → x ^ n = 1)
    (P : Line.Bundles.LineBundle (Z ⊗ X).left) :
    ∃! α : B ⟶ Z, IsMonHom α ∧ f ≫ α = φ ^ n ∧
      Nonempty ((Scheme.Modules.pullback (f ⊗ₘ 𝟙 X).left).obj
        (FirstBiextensionFactor.descendedLine P α).sheaf ≅
        (FirstBiextensionFactor.familyLine P (φ ^ n)).sheaf) := by
  obtain ⟨α, hα, hu⟩ := fpqc_multiple_descent f φ n hker
  refine ⟨α, ⟨hα.1, hα.2, ⟨FirstBiextensionFactor.pullbackIso P f (φ ^ n) α hα.2⟩⟩, ?_⟩
  intro β hβ
  exact hu β ⟨hβ.1, hβ.2.1⟩

/-- Kernel containment and genuine symmetry construct both canonical coordinate actions without assuming a kernel splitting. -/
theorem fpqc_multiple_canonical_coordinate_actions
    {S : Scheme.{u}} {A B Z : Over S}
    [GrpObj A] [GrpObj B] [GrpObj Z] [IsCommMonObj Z]
    (f : A ⟶ B) [IsMonHom f] [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (φ : A ⟶ Z) [IsMonHom φ] (n : ℕ)
    (hker : ∀ (T : Over S) (x : T ⟶ A), x ≫ f = 1 → x ^ n = 1)
    (P : Line.Bundles.LineBundle (Z ⊗ A).left)
    (symmetry : (Scheme.Modules.pullback (β_ A A).hom.left).obj
      (FirstBiextensionFactor.familyLine P (φ ^ n)).sheaf ≅
      (FirstBiextensionFactor.familyLine P (φ ^ n)).sheaf) :
    Nonempty (RectangularTransport.AxisData f f (Geometric.KernelLinearization.overModulePullbacks S)
      (FirstBiextensionFactor.familyLine P (φ ^ n)).sheaf) := by
  obtain ⟨α, hα, _⟩ := fpqc_multiple_descent f φ n hker
  exact ⟨Canonical.BiextensionAxes.axisData P f (φ ^ n) α hα.2 symmetry⟩

end Schemes

section AbelianSchemes

/-- A commutative smooth proper group scheme with geometrically connected
fibers. This is geometric data, with no polarization or descent axiom. -/
structure AbelianScheme (S : Scheme.{u}) where
  toOver : Over S
  [group : GrpObj toOver]
  [commutative : IsCommMonObj toOver]
  [smooth : Smooth toOver.hom]
  [proper : IsProper toOver.hom]
  [geometricallyConnected : GeometricallyConnected toOver.hom]

attribute [instance] AbelianScheme.group AbelianScheme.commutative
  AbelianScheme.smooth AbelianScheme.proper AbelianScheme.geometricallyConnected

namespace AbelianScheme

variable {S : Scheme.{u}}

/-- A finite flat surjective, finitely presented group homomorphism.
These conditions give a finite locally free quotient in the intended use. -/
structure Isogeny (A B : AbelianScheme S) where
  hom : A.toOver ⟶ B.toOver
  [isMonHom : IsMonHom hom]
  [finite : IsFinite hom.left]
  [flat : Flat hom.left]
  [surjective : Surjective hom.left]
  [finitePresentation : LocallyOfFinitePresentation hom.left]

attribute [instance] Isogeny.isMonHom Isogeny.finite Isogeny.flat
  Isogeny.surjective Isogeny.finitePresentation

/-- Points of the scheme-theoretic kernel on an arbitrary test scheme. -/
noncomputable def Isogeny.kernelPoints {A B : AbelianScheme S} (f : Isogeny A B) (T : Over S) :
    Subgroup (T ⟶ A.toOver) :=
  (IsMonHom.monoidHom f.hom T).ker

/-- Points of A[n] on an arbitrary test scheme. -/
noncomputable def torsionPoints (A : AbelianScheme S) (n : ℕ) (T : Over S) :
    Subgroup (T ⟶ A.toOver) :=
  (powMonoidHom n).ker

@[simp]
theorem Isogeny.mem_kernelPoints {A B : AbelianScheme S}
    (f : Isogeny A B) (T : Over S) (x : T ⟶ A.toOver) :
    x ∈ f.kernelPoints T ↔ x ≫ f.hom = 1 := Iff.rfl

@[simp]
theorem mem_torsionPoints (A : AbelianScheme S) (n : ℕ)
    (T : Over S) (x : T ⟶ A.toOver) :
    x ∈ A.torsionPoints n T ↔ x ^ n = 1 := Iff.rfl

/-- The first factorization required by PoincareBundle, now expressed for genuine
abelian schemes and the scheme-theoretic torsion-kernel inclusion. -/
theorem isogeny_multiple_descent
    {A B Z : AbelianScheme S} (f : Isogeny A B)
    (g : A.toOver ⟶ Z.toOver) [IsMonHom g] (n : ℕ)
    (hker : ∀ T : Over S, f.kernelPoints T ≤ A.torsionPoints n T) :
    ∃! d : B.toOver ⟶ Z.toOver, IsMonHom d ∧ f.hom ≫ d = g ^ n := by
  apply fpqc_multiple_descent f.hom g n
  intro T x hx
  exact hker T hx

end AbelianScheme

end AbelianSchemes

variable {M N V : Type*} [CommGroup M] [CommGroup N] [CommGroup V]

/-- The right annihilator of a subgroup for a multiplicative bilinear pairing. -/
def rightAnnihilator (e : M →* N →* V) (H : Subgroup M) : Subgroup N where
  carrier := {y | ∀ x ∈ H, e x y = 1}
  one_mem' := fun x _ => (e x).map_one
  mul_mem' := by
    intro y z hy hz x hx
    rw [map_mul, hy x hx, hz x hx, _root_.mul_one]
  inv_mem' := by
    intro y hy x hx
    rw [map_inv, hy x hx, inv_one]

@[simp]
theorem mem_rightAnnihilator (e : M →* N →* V) (H : Subgroup M) (y : N) :
    y ∈ rightAnnihilator e H ↔ ∀ x ∈ H, e x y = 1 := Iff.rfl

/-- Orthogonality in a split symplectic block separates into the two
annihilator conditions. No assumption about reducedness or cardinality
is used in this pointwise group calculation. -/
theorem split_orthogonal_iff (e : M →* N →* V)
    (H : Subgroup M) (K : Subgroup N) (x : M) (y : N) :
    (∀ a ∈ H, ∀ b ∈ K, e a y / e x b = 1) ↔
      x ∈ rightAnnihilator e.flip K ∧ y ∈ rightAnnihilator e H := by
  constructor
  · intro h
    constructor
    · intro b hb
      have ht := h 1 H.one_mem b hb
      simpa using ht
    · intro a ha
      have ht := h a ha 1 K.one_mem
      simpa using ht
  · rintro ⟨hx, hy⟩ a ha b hb
    change ∀ b ∈ K, e x b = 1 at hx
    rw [hy a ha, hx b hb, div_self']

/-- If a product subgroup is self-annihilating for the split alternating
pairing, its opposite component is forced to be the annihilator of the
chosen component. This is the algebra behind the opposite-kernel rule. -/
theorem opposite_kernel_unique (e : M →* N →* V)
    (H : Subgroup M) (K : Subgroup N)
    (hself : ∀ (x : M) (y : N),
      (x ∈ H ∧ y ∈ K) ↔ ∀ a ∈ H, ∀ b ∈ K, e a y / e x b = 1) :
    K = rightAnnihilator e H := by
  ext y
  constructor
  · intro hy
    exact ((split_orthogonal_iff e H K 1 y).mp
      ((hself 1 y).mp ⟨H.one_mem, hy⟩)).2
  · intro hy
    exact ((hself 1 y).mpr ((split_orthogonal_iff e H K 1 y).mpr
      ⟨(rightAnnihilator e.flip K).one_mem, hy⟩)).2

end OAI.AlgebraicGeometry.Picard.PoincareBundle.Epi.Construction
