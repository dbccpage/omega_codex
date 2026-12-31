import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.IsomorphismExtension
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.Statements

noncomputable section

namespace PadicSections
namespace G
namespace UltraproductLimitExtension

open FrattiniFrame FamilyLimitIsomorphism LimitIsomorphismProperties ExtensionIsSnoc IsomorphismExtension

theorem limitIsoExtensionOverConstants_of_pointExtensionExists (hEx : ExtensionExists) : LimitIsoExtensionWithConstantMap := by
  intro F hF U _ s t Θ x hx
  choose Y hY heq using fun i => eq_snocObject (hx i)
  have e : x = fun i => snocObject (s i) (Y i) (hY i) := funext heq
  subst e
  exact core F U (fun o => by obtain ⟨y, hy⟩ := hEx F hF o; exact new_of_ext hy) s t Θ Y hY

theorem ext_of (hEx : ExtensionExists) : LimitIsomorphismExtension := by
  intro F hF U hU s t hst x hx
  obtain ⟨Θ⟩ := hst
  obtain ⟨x', Θ', hx', -⟩ := limitIsoExtensionOverConstants_of_pointExtensionExists hEx F hF U hU s t Θ x hx
  exact ⟨x', hx', ⟨Θ'⟩⟩

end UltraproductLimitExtension
end G
end PadicSections
