import analysis.mutually_unbiased.mixed_data.Source0
import analysis.mutually_unbiased.mixed_data.Source1
import analysis.mutually_unbiased.mixed_data.Source2
import analysis.mutually_unbiased.mixed_data.Source3
import analysis.mutually_unbiased.mixed_data.Source4
import analysis.mutually_unbiased.mixed_data.Source5
import analysis.mutually_unbiased.mixed_data.Source6
import analysis.mutually_unbiased.mixed_data.Source7
import analysis.mutually_unbiased.mixed_data.Source8
import analysis.mutually_unbiased.mixed_data.Source9
import analysis.mutually_unbiased.mixed_data.Source10
import analysis.mutually_unbiased.mixed_data.Source11
import analysis.mutually_unbiased.mixed_data.Source12
import analysis.mutually_unbiased.mixed_data.Source13
import analysis.mutually_unbiased.mixed_data.Source14
import analysis.mutually_unbiased.mixed_data.Source15
import analysis.mutually_unbiased.mixed_data.Source16
import analysis.mutually_unbiased.mixed_data.Source17
import analysis.mutually_unbiased.mixed_data.Source18

namespace OAI

namespace MUB6.Certificate.MixedData

def sourceRows (i : Fin 2425) : Integer.Sparse (Fin 3237) :=
  ((#[sourceChunk0, sourceChunk1, sourceChunk2, sourceChunk3, sourceChunk4, sourceChunk5, sourceChunk6, sourceChunk7, sourceChunk8, sourceChunk9, sourceChunk10, sourceChunk11, sourceChunk12, sourceChunk13, sourceChunk14, sourceChunk15, sourceChunk16, sourceChunk17, sourceChunk18])[i.val / 128]!)[i.val % 128]!

end MUB6.Certificate.MixedData

end OAI
