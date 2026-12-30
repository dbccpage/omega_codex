import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OpenSubgroupField.DivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.OpenSubgroupField.PrincipalDivisors

namespace PadicSections
namespace G

theorem tGenLeaf : TGenLeaf := by
  intro k F _ _ _ hk hF hV
  exact ⟨tGen_deg_one k F hk hF hV, tGen_ord k F hk hF hV,
    isPrincipalValuationDivisor_iff_mem_prin k F hk hF hV (tGen_ord k F hk hF hV), tGen_surj k F hk hF hV, tGen_deg k F hk hF hV⟩

end G
end PadicSections
