import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Part07
import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Part10
import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Split
import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Part03
import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Part02
import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Glue

namespace GeneralLinearForms.Proofs₂.Round

theorem leg (hb : AdelicAnalysis.St_bas) (hk : Rq.Group01Def1) : Rq.St_leg := fun k _ _ α S h =>
  l_fin hb hk k α S h (l_all (l_inter l_mul) l_prod (l_split round_lemma3 l_mul) l_ray round_lemma2 k α S h)

end GeneralLinearForms.Proofs₂.Round
