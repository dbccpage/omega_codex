import analysis.mutually_unbiased.mixed_targets.KeyChunk0
import analysis.mutually_unbiased.mixed_targets.KeyChunk1
import analysis.mutually_unbiased.mixed_targets.KeyChunk2
import analysis.mutually_unbiased.mixed_targets.KeyChunk3
import analysis.mutually_unbiased.mixed_targets.KeyChunk4
import analysis.mutually_unbiased.mixed_targets.KeyChunk5
import analysis.mutually_unbiased.mixed_targets.KeyChunk6
import analysis.mutually_unbiased.mixed_targets.KeyChunk7
import analysis.mutually_unbiased.mixed_targets.KeyChunk8
import analysis.mutually_unbiased.mixed_targets.KeyChunk9
import analysis.mutually_unbiased.mixed_targets.KeyChunk10
import analysis.mutually_unbiased.mixed_targets.KeyChunk11
import analysis.mutually_unbiased.mixed_targets.KeyChunk12
import analysis.mutually_unbiased.mixed_targets.KeyChunk13
import analysis.mutually_unbiased.mixed_targets.KeyChunk14
import analysis.mutually_unbiased.mixed_targets.KeyChunk15
import analysis.mutually_unbiased.mixed_targets.KeyChunk16
import analysis.mutually_unbiased.mixed_targets.KeyChunk17
import analysis.mutually_unbiased.mixed_targets.KeyChunk18
import analysis.mutually_unbiased.mixed_targets.KeyChunk19
import analysis.mutually_unbiased.mixed_targets.KeyChunk20
import analysis.mutually_unbiased.mixed_targets.KeyChunk21
import analysis.mutually_unbiased.mixed_targets.KeyChunk22
import analysis.mutually_unbiased.mixed_targets.KeyChunk23
import analysis.mutually_unbiased.mixed_targets.KeyChunk24
import analysis.mutually_unbiased.mixed_targets.KeyChunk25
import analysis.mutually_unbiased.mixed_targets.KeyChunk26
import analysis.mutually_unbiased.mixed_targets.KeyChunk27
import analysis.mutually_unbiased.mixed_targets.KeyChunk28
import analysis.mutually_unbiased.mixed_targets.KeyChunk29
import analysis.mutually_unbiased.mixed_targets.KeyChunk30
import analysis.mutually_unbiased.mixed_targets.KeyChunk31
import analysis.mutually_unbiased.mixed_targets.KeyChunk32
import analysis.mutually_unbiased.mixed_targets.KeyChunk33
import analysis.mutually_unbiased.mixed_targets.KeyChunk34
import analysis.mutually_unbiased.mixed_targets.KeyChunk35
import analysis.mutually_unbiased.mixed_targets.KeyChunk36
import analysis.mutually_unbiased.mixed_targets.KeyChunk37
import analysis.mutually_unbiased.mixed_targets.KeyChunk38
import analysis.mutually_unbiased.mixed_targets.KeyChunk39
import analysis.mutually_unbiased.mixed_targets.KeyChunk40
import analysis.mutually_unbiased.mixed_targets.KeyChunk41
import analysis.mutually_unbiased.mixed_targets.KeyChunk42
import analysis.mutually_unbiased.mixed_targets.KeyChunk43
import analysis.mutually_unbiased.mixed_targets.KeyChunk44
import analysis.mutually_unbiased.mixed_targets.KeyChunk45
import analysis.mutually_unbiased.mixed_targets.KeyChunk46
import analysis.mutually_unbiased.mixed_targets.KeyChunk47
import analysis.mutually_unbiased.mixed_targets.KeyChunk48
import analysis.mutually_unbiased.mixed_targets.KeyChunk49
import analysis.mutually_unbiased.mixed_targets.KeyChunk50
import analysis.mutually_unbiased.mixed_targets.KeyChunk51
import analysis.mutually_unbiased.mixed_targets.KeyChunk52
import analysis.mutually_unbiased.mixed_targets.KeyChunk53
import analysis.mutually_unbiased.mixed_targets.KeyChunk54
import analysis.mutually_unbiased.mixed_targets.KeyChunk55
import analysis.mutually_unbiased.mixed_targets.KeyChunk56
import analysis.mutually_unbiased.mixed_targets.KeyChunk57
import analysis.mutually_unbiased.mixed_targets.KeyChunk58
import analysis.mutually_unbiased.mixed_targets.KeyChunk59
import analysis.mutually_unbiased.mixed_targets.KeyChunk60
import analysis.mutually_unbiased.mixed_targets.KeyChunk61
import analysis.mutually_unbiased.mixed_targets.KeyChunk62
import analysis.mutually_unbiased.mixed_targets.KeyChunk63
import analysis.mutually_unbiased.mixed_targets.KeyChunk64
import analysis.mutually_unbiased.mixed_targets.KeyChunk65
import analysis.mutually_unbiased.mixed_targets.KeyChunk66
import analysis.mutually_unbiased.mixed_targets.KeyChunk67
import analysis.mutually_unbiased.mixed_targets.KeyChunk68
import analysis.mutually_unbiased.mixed_targets.KeyChunk69
import analysis.mutually_unbiased.mixed_targets.KeyChunk70
import analysis.mutually_unbiased.mixed_targets.KeyChunk71
import analysis.mutually_unbiased.mixed_targets.KeyChunk72
import analysis.mutually_unbiased.mixed_targets.KeyChunk73
import analysis.mutually_unbiased.mixed_targets.KeyChunk74
import analysis.mutually_unbiased.mixed_targets.KeyChunk75
import analysis.mutually_unbiased.mixed_targets.KeyChunk76
import analysis.mutually_unbiased.mixed_targets.KeyChunk77
import analysis.mutually_unbiased.mixed_targets.KeyChunk78
import analysis.mutually_unbiased.mixed_targets.KeyChunk79
import analysis.mutually_unbiased.mixed_targets.KeyChunk80
import analysis.mutually_unbiased.mixed_targets.KeyChunk81
import analysis.mutually_unbiased.mixed_targets.KeyChunk82
import analysis.mutually_unbiased.mixed_targets.KeyChunk83
import analysis.mutually_unbiased.mixed_targets.KeyChunk84
import analysis.mutually_unbiased.mixed_targets.KeyChunk85
import analysis.mutually_unbiased.mixed_targets.KeyChunk86
import analysis.mutually_unbiased.mixed_targets.KeyChunk87
import analysis.mutually_unbiased.mixed_targets.KeyChunk88
import analysis.mutually_unbiased.mixed_targets.KeyChunk89
import analysis.mutually_unbiased.mixed_targets.KeyChunk90

namespace OAI

namespace MUB6.Certificate.MixedTargetSemantics

theorem allKeyMomentChunks (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (c : Fin 91) (k : Fin 2886) (hk : k.val / 32 = c.val) :
    5 * GramNormalization.eval B (GramAssembly.key k) =
      Integer.Sparse.eval (keyMomentRows k) (originalVector B) := by
  fin_cases c
  · exact keyMomentChunkSound0 B hB k hk
  · exact keyMomentChunkSound1 B hB k hk
  · exact keyMomentChunkSound2 B hB k hk
  · exact keyMomentChunkSound3 B hB k hk
  · exact keyMomentChunkSound4 B hB k hk
  · exact keyMomentChunkSound5 B hB k hk
  · exact keyMomentChunkSound6 B hB k hk
  · exact keyMomentChunkSound7 B hB k hk
  · exact keyMomentChunkSound8 B hB k hk
  · exact keyMomentChunkSound9 B hB k hk
  · exact keyMomentChunkSound10 B hB k hk
  · exact keyMomentChunkSound11 B hB k hk
  · exact keyMomentChunkSound12 B hB k hk
  · exact keyMomentChunkSound13 B hB k hk
  · exact keyMomentChunkSound14 B hB k hk
  · exact keyMomentChunkSound15 B hB k hk
  · exact keyMomentChunkSound16 B hB k hk
  · exact keyMomentChunkSound17 B hB k hk
  · exact keyMomentChunkSound18 B hB k hk
  · exact keyMomentChunkSound19 B hB k hk
  · exact keyMomentChunkSound20 B hB k hk
  · exact keyMomentChunkSound21 B hB k hk
  · exact keyMomentChunkSound22 B hB k hk
  · exact keyMomentChunkSound23 B hB k hk
  · exact keyMomentChunkSound24 B hB k hk
  · exact keyMomentChunkSound25 B hB k hk
  · exact keyMomentChunkSound26 B hB k hk
  · exact keyMomentChunkSound27 B hB k hk
  · exact keyMomentChunkSound28 B hB k hk
  · exact keyMomentChunkSound29 B hB k hk
  · exact keyMomentChunkSound30 B hB k hk
  · exact keyMomentChunkSound31 B hB k hk
  · exact keyMomentChunkSound32 B hB k hk
  · exact keyMomentChunkSound33 B hB k hk
  · exact keyMomentChunkSound34 B hB k hk
  · exact keyMomentChunkSound35 B hB k hk
  · exact keyMomentChunkSound36 B hB k hk
  · exact keyMomentChunkSound37 B hB k hk
  · exact keyMomentChunkSound38 B hB k hk
  · exact keyMomentChunkSound39 B hB k hk
  · exact keyMomentChunkSound40 B hB k hk
  · exact keyMomentChunkSound41 B hB k hk
  · exact keyMomentChunkSound42 B hB k hk
  · exact keyMomentChunkSound43 B hB k hk
  · exact keyMomentChunkSound44 B hB k hk
  · exact keyMomentChunkSound45 B hB k hk
  · exact keyMomentChunkSound46 B hB k hk
  · exact keyMomentChunkSound47 B hB k hk
  · exact keyMomentChunkSound48 B hB k hk
  · exact keyMomentChunkSound49 B hB k hk
  · exact keyMomentChunkSound50 B hB k hk
  · exact keyMomentChunkSound51 B hB k hk
  · exact keyMomentChunkSound52 B hB k hk
  · exact keyMomentChunkSound53 B hB k hk
  · exact keyMomentChunkSound54 B hB k hk
  · exact keyMomentChunkSound55 B hB k hk
  · exact keyMomentChunkSound56 B hB k hk
  · exact keyMomentChunkSound57 B hB k hk
  · exact keyMomentChunkSound58 B hB k hk
  · exact keyMomentChunkSound59 B hB k hk
  · exact keyMomentChunkSound60 B hB k hk
  · exact keyMomentChunkSound61 B hB k hk
  · exact keyMomentChunkSound62 B hB k hk
  · exact keyMomentChunkSound63 B hB k hk
  · exact keyMomentChunkSound64 B hB k hk
  · exact keyMomentChunkSound65 B hB k hk
  · exact keyMomentChunkSound66 B hB k hk
  · exact keyMomentChunkSound67 B hB k hk
  · exact keyMomentChunkSound68 B hB k hk
  · exact keyMomentChunkSound69 B hB k hk
  · exact keyMomentChunkSound70 B hB k hk
  · exact keyMomentChunkSound71 B hB k hk
  · exact keyMomentChunkSound72 B hB k hk
  · exact keyMomentChunkSound73 B hB k hk
  · exact keyMomentChunkSound74 B hB k hk
  · exact keyMomentChunkSound75 B hB k hk
  · exact keyMomentChunkSound76 B hB k hk
  · exact keyMomentChunkSound77 B hB k hk
  · exact keyMomentChunkSound78 B hB k hk
  · exact keyMomentChunkSound79 B hB k hk
  · exact keyMomentChunkSound80 B hB k hk
  · exact keyMomentChunkSound81 B hB k hk
  · exact keyMomentChunkSound82 B hB k hk
  · exact keyMomentChunkSound83 B hB k hk
  · exact keyMomentChunkSound84 B hB k hk
  · exact keyMomentChunkSound85 B hB k hk
  · exact keyMomentChunkSound86 B hB k hk
  · exact keyMomentChunkSound87 B hB k hk
  · exact keyMomentChunkSound88 B hB k hk
  · exact keyMomentChunkSound89 B hB k hk
  · exact keyMomentChunkSound90 B hB k hk

theorem allKeyMoments (B : Fin 7 → Basis) (hB : IsMUBFamily B) (k : Fin 2886) :
    5 * GramNormalization.eval B (GramAssembly.key k) =
      Integer.Sparse.eval (keyMomentRows k) (originalVector B) := by
  exact allKeyMomentChunks B hB ⟨k.val / 32, by omega⟩ k rfl

end MUB6.Certificate.MixedTargetSemantics

end OAI
