import Gln.GaussianModel.Ramanujan.Statement
import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Statement

namespace GeneralLinearForms.RamanujanBridge

def Equiv : Prop := Claim ↔ ∀ n, RamanujanBound.Statement.Ramanujan n

end GeneralLinearForms.RamanujanBridge
