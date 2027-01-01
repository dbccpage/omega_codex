module

public import LGGR.EvaluatedPathKernels
public import LGGR.DescentAndTransport

@[expose] public section

namespace LGGR

/-- The two samples have the same totals in the order local, global, signed discrepancy. -/
theorem phone_totals_agree :
    (PaperAE004.phoneLocalSum, PaperAE004.phoneGlobalSum, PaperAE004.phoneDeltaSum) =
    (LGGR3.localSum LGGR3.phoneSamples, LGGR3.globalSum LGGR3.phoneSamples,
      LGGR3.defectSum LGGR3.phoneSamples) := by decide

end LGGR
