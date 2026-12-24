import OaiMub_PairSemantics_Coordinates0
import OaiMub_PairSemantics_Coordinates1
import OaiMub_PairSemantics_Coordinates2
import OaiMub_PairSemantics_Coordinates3
import OaiMub_PairSemantics_Coordinates4
import OaiMub_PairSemantics_Coordinates5
import OaiMub_PairSemantics_Coordinates6
import OaiMub_PairSemantics_Coordinates7
import OaiMub_PairSemantics_Coordinates8
import OaiMub_PairSemantics_Coordinates9
import OaiMub_PairSemantics_Coordinates10
import OaiMub_PairSemantics_Coordinates11
import OaiMub_PairSemantics_Coordinates12
import OaiMub_PairSemantics_Coordinates13
import OaiMub_PairSemantics_Coordinates14

namespace OAI

namespace MUB6.Certificate.PairSemantics

def coordinates (i : Fin 909) : ExponentCode :=
  ((#[coordinateChunk0, coordinateChunk1, coordinateChunk2, coordinateChunk3, coordinateChunk4, coordinateChunk5, coordinateChunk6, coordinateChunk7, coordinateChunk8, coordinateChunk9, coordinateChunk10, coordinateChunk11, coordinateChunk12, coordinateChunk13, coordinateChunk14])[i.val / 64]!)[i.val % 64]!

noncomputable def momentVector (H : CMatrix) : Fin 909 → ℝ :=
  fun i => (coordinates i).moment H

end MUB6.Certificate.PairSemantics

end OAI
