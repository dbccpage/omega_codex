import OaiMub_MixedData_Source0
import OaiMub_MixedData_Source1
import OaiMub_MixedData_Source2
import OaiMub_MixedData_Source3
import OaiMub_MixedData_Source4
import OaiMub_MixedData_Source5
import OaiMub_MixedData_Source6
import OaiMub_MixedData_Source7
import OaiMub_MixedData_Source8
import OaiMub_MixedData_Source9
import OaiMub_MixedData_Source10
import OaiMub_MixedData_Source11
import OaiMub_MixedData_Source12
import OaiMub_MixedData_Source13
import OaiMub_MixedData_Source14
import OaiMub_MixedData_Source15
import OaiMub_MixedData_Source16
import OaiMub_MixedData_Source17
import OaiMub_MixedData_Source18

namespace OAI

namespace MUB6.Certificate.MixedData

def sourceRows (i : Fin 2425) : Integer.Sparse (Fin 3237) :=
  ((#[sourceChunk0, sourceChunk1, sourceChunk2, sourceChunk3, sourceChunk4, sourceChunk5, sourceChunk6, sourceChunk7, sourceChunk8, sourceChunk9, sourceChunk10, sourceChunk11, sourceChunk12, sourceChunk13, sourceChunk14, sourceChunk15, sourceChunk16, sourceChunk17, sourceChunk18])[i.val / 128]!)[i.val % 128]!

end MUB6.Certificate.MixedData

end OAI
