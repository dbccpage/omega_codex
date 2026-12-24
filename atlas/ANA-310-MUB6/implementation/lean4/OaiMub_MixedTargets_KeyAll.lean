import OaiMub_MixedTargets_KeyChunk0
import OaiMub_MixedTargets_KeyChunk1
import OaiMub_MixedTargets_KeyChunk2
import OaiMub_MixedTargets_KeyChunk3
import OaiMub_MixedTargets_KeyChunk4
import OaiMub_MixedTargets_KeyChunk5
import OaiMub_MixedTargets_KeyChunk6
import OaiMub_MixedTargets_KeyChunk7
import OaiMub_MixedTargets_KeyChunk8
import OaiMub_MixedTargets_KeyChunk9
import OaiMub_MixedTargets_KeyChunk10
import OaiMub_MixedTargets_KeyChunk11
import OaiMub_MixedTargets_KeyChunk12
import OaiMub_MixedTargets_KeyChunk13
import OaiMub_MixedTargets_KeyChunk14
import OaiMub_MixedTargets_KeyChunk15
import OaiMub_MixedTargets_KeyChunk16
import OaiMub_MixedTargets_KeyChunk17
import OaiMub_MixedTargets_KeyChunk18
import OaiMub_MixedTargets_KeyChunk19
import OaiMub_MixedTargets_KeyChunk20
import OaiMub_MixedTargets_KeyChunk21
import OaiMub_MixedTargets_KeyChunk22
import OaiMub_MixedTargets_KeyChunk23
import OaiMub_MixedTargets_KeyChunk24
import OaiMub_MixedTargets_KeyChunk25
import OaiMub_MixedTargets_KeyChunk26
import OaiMub_MixedTargets_KeyChunk27
import OaiMub_MixedTargets_KeyChunk28
import OaiMub_MixedTargets_KeyChunk29
import OaiMub_MixedTargets_KeyChunk30
import OaiMub_MixedTargets_KeyChunk31
import OaiMub_MixedTargets_KeyChunk32
import OaiMub_MixedTargets_KeyChunk33
import OaiMub_MixedTargets_KeyChunk34
import OaiMub_MixedTargets_KeyChunk35
import OaiMub_MixedTargets_KeyChunk36
import OaiMub_MixedTargets_KeyChunk37
import OaiMub_MixedTargets_KeyChunk38
import OaiMub_MixedTargets_KeyChunk39
import OaiMub_MixedTargets_KeyChunk40
import OaiMub_MixedTargets_KeyChunk41
import OaiMub_MixedTargets_KeyChunk42
import OaiMub_MixedTargets_KeyChunk43
import OaiMub_MixedTargets_KeyChunk44
import OaiMub_MixedTargets_KeyChunk45
import OaiMub_MixedTargets_KeyChunk46
import OaiMub_MixedTargets_KeyChunk47
import OaiMub_MixedTargets_KeyChunk48
import OaiMub_MixedTargets_KeyChunk49
import OaiMub_MixedTargets_KeyChunk50
import OaiMub_MixedTargets_KeyChunk51
import OaiMub_MixedTargets_KeyChunk52
import OaiMub_MixedTargets_KeyChunk53
import OaiMub_MixedTargets_KeyChunk54
import OaiMub_MixedTargets_KeyChunk55
import OaiMub_MixedTargets_KeyChunk56
import OaiMub_MixedTargets_KeyChunk57
import OaiMub_MixedTargets_KeyChunk58
import OaiMub_MixedTargets_KeyChunk59
import OaiMub_MixedTargets_KeyChunk60
import OaiMub_MixedTargets_KeyChunk61
import OaiMub_MixedTargets_KeyChunk62
import OaiMub_MixedTargets_KeyChunk63
import OaiMub_MixedTargets_KeyChunk64
import OaiMub_MixedTargets_KeyChunk65
import OaiMub_MixedTargets_KeyChunk66
import OaiMub_MixedTargets_KeyChunk67
import OaiMub_MixedTargets_KeyChunk68
import OaiMub_MixedTargets_KeyChunk69
import OaiMub_MixedTargets_KeyChunk70
import OaiMub_MixedTargets_KeyChunk71
import OaiMub_MixedTargets_KeyChunk72
import OaiMub_MixedTargets_KeyChunk73
import OaiMub_MixedTargets_KeyChunk74
import OaiMub_MixedTargets_KeyChunk75
import OaiMub_MixedTargets_KeyChunk76
import OaiMub_MixedTargets_KeyChunk77
import OaiMub_MixedTargets_KeyChunk78
import OaiMub_MixedTargets_KeyChunk79
import OaiMub_MixedTargets_KeyChunk80
import OaiMub_MixedTargets_KeyChunk81
import OaiMub_MixedTargets_KeyChunk82
import OaiMub_MixedTargets_KeyChunk83
import OaiMub_MixedTargets_KeyChunk84
import OaiMub_MixedTargets_KeyChunk85
import OaiMub_MixedTargets_KeyChunk86
import OaiMub_MixedTargets_KeyChunk87
import OaiMub_MixedTargets_KeyChunk88
import OaiMub_MixedTargets_KeyChunk89
import OaiMub_MixedTargets_KeyChunk90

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
