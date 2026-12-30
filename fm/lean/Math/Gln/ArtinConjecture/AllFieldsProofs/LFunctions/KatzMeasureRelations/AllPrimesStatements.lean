import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.NormAssemblyStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.ArtinAssemblyStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def HeadProjGalAll : Prop := ∀ (p : ℕ) [Fact p.Prime], HeadProjGal (p := p)

def HeadModulusInsertAll : Prop := ∀ (p : ℕ) [Fact p.Prime], HeadModulusInsert (p := p)

def HeadFrobUnifAll : Prop := ∀ (p : ℕ) [Fact p.Prime], HeadFrobUnif (p := p)

def HeadPullContAll : Prop := ∀ (p : ℕ) [Fact p.Prime], HeadPullCont (p := p)

def HeadKatzReadAll : Prop := ∀ (p : ℕ) [Fact p.Prime], HeadKatzRead (p := p)

def HeadArtinCharsAll : Prop := ∀ (p : ℕ) [Fact p.Prime], HeadArtinChars (p := p)

def HeadModulusSubAll : Prop := ∀ (p : ℕ) [Fact p.Prime], HeadModulusSub (p := p)

def HeadPullNormAll : Prop := ∀ (p : ℕ) [Fact p.Prime], HeadPullNorm (p := p)

def NormRelationReductionAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], NormRelationReduction (p := p)

def ArtinFormalismReductionAllPrimes : Prop := ∀ (p : ℕ) [Fact p.Prime], ArtinFormalismReduction (p := p)

end ArtinAllFieldsProofs.Z.G
