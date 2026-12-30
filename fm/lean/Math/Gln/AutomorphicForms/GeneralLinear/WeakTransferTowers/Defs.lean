import Gln.AutomorphicForms.GeneralLinear.Background.TransferHypotheses
import Gln.AutomorphicForms.GeneralLinear.Background.CofiniteProducts
import Gln.AutomorphicForms.GeneralLinear.Background.DiagonalCharacterForms

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.WeakTransferTowers
open GeneralLinearForms.SatakeSystemBackground

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def WLf (f : Form F) (D : RealIsobaricSum E) : Prop :=
  ∀ᶠ w in cofinite, ∃ a, Sat (w.under (𝓞 F)) f.φ a ∧ D.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))
def IsWeakInduction (e : Form E) (Y : RealIsobaricSum F) : Prop := ∃ b : Pl E → Multiset ℂ, (∀ᶠ w in cofinite, Sat w e.φ (b w)) ∧
  ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (∑ᶠ w ∈ {w : Pl E | w.under (𝓞 F) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))))
variable (F E) in
def HasWeakInductions : Prop := ∀ e : Form E, Eigen e → ∃ Y : RealIsobaricSum F, IsWeakInduction e Y
variable (F E) in
def HasL : Prop := ∀ f : Form F, Eigen f → ∃ D : RealIsobaricSum E, WLf f D

end GeneralLinearForms.WeakTransferTowers
