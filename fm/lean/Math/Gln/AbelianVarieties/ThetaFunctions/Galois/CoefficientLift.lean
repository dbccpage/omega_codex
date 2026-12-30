import Gln.AbelianVarieties.ThetaFunctions.Galois.TorsionDefs

namespace Five

open Height

def up {M : Fld} (p : Fin 6 → M × M) : Fin 6 → Qb × Qb := fun i => ((p i).1, (p i).2)

end Five
