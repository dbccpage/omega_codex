import OaiMub_GramAssembly_Block1Reindex0
import OaiMub_GramAssembly_Block1Reindex1
import OaiMub_GramAssembly_Block1Reindex2
import OaiMub_GramAssembly_Block1Reindex3
import OaiMub_GramAssembly_Block1Reindex4
import OaiMub_GramAssembly_Block1Reindex5
import OaiMub_GramAssembly_Block1Reindex6
import OaiMub_GramAssembly_Block1Reindex7
import OaiMub_GramAssembly_Block1Reindex8
import OaiMub_GramAssembly_Block1Reindex9
import OaiMub_GramAssembly_Block1Reindex10
import OaiMub_GramAssembly_Block1Reindex11
import OaiMub_GramAssembly_Block1Reindex12
import OaiMub_GramAssembly_Block1Reindex13
import OaiMub_GramAssembly_Block1Reindex14
import OaiMub_GramAssembly_Block1Reindex15
import OaiMub_GramAssembly_Block1Reindex16
import OaiMub_GramAssembly_Block1Reindex17
import OaiMub_GramAssembly_Block1Reindex18
import OaiMub_GramAssembly_Block1Reindex19
import OaiMub_GramAssembly_Block1Reindex20

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block1

theorem entries_reindex (i j : Fin 21) :
    Integer.Sparse.reindex key (entries i j) = GramEntries.Block1.entries i j := by
  fin_cases i
  · exact entries_reindex_0 j
  · exact entries_reindex_1 j
  · exact entries_reindex_2 j
  · exact entries_reindex_3 j
  · exact entries_reindex_4 j
  · exact entries_reindex_5 j
  · exact entries_reindex_6 j
  · exact entries_reindex_7 j
  · exact entries_reindex_8 j
  · exact entries_reindex_9 j
  · exact entries_reindex_10 j
  · exact entries_reindex_11 j
  · exact entries_reindex_12 j
  · exact entries_reindex_13 j
  · exact entries_reindex_14 j
  · exact entries_reindex_15 j
  · exact entries_reindex_16 j
  · exact entries_reindex_17 j
  · exact entries_reindex_18 j
  · exact entries_reindex_19 j
  · exact entries_reindex_20 j

end MUB6.Certificate.GramAssembly.Block1

end OAI
