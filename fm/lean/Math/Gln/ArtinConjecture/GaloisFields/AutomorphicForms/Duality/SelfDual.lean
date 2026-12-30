import Gln.ArtinConjecture.GaloisFields.Statements.Whittaker.Shalika
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalSelfDuality
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
theorem ArtinGalois.F3G.selfDual_holds : ArtinGalois.F3G.SelfDual := by
  unfold ArtinGalois.F3G.SelfDual
  intro x ψ₀ ψ h0 h0' h h'
  obtain ⟨a, ha⟩ := RankinSelbergTheory.LocalZetaIntegrals₂.exists_shift (F := x.F) (v := x.v) h0 h0' h h'
  exact ⟨(a : x.K), a.ne_zero, ha⟩
