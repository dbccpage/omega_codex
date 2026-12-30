import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.LimitAndDivision
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Spectral
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Gluing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.DworkCongruence
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L L₁ : LimitField p}
  [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν : Ch L}

theorem Pt.residue_surj (y : Pt p A) (h : ∀ c : ℕ → Z.WittSubring p, ∃ b, HasLim (fun m => (c m).1) (y.x b)) (r) : ∃ b, ¬ IsUnit (y.f b - r) := by
  obtain ⟨a, m, la⟩ := y.C.mem_ultralimitRing.1 r.2
  obtain ⟨π, dv⟩ := y.C.exists_dv_Br
  choose c mc lt using fun j => _root_.ArtinSoluble.L.Op.EllipticFunctions.DworkCongruence.exists_near (dv.le _ (m j))
  obtain ⟨b, lb⟩ := h fun j => ⟨c j, mc j⟩
  obtain ⟨l, _, hl⟩ := OverconvergentLimits.exists_lim y.C
  refine ⟨b, (mem_maximalIdeal _).1 ?_⟩
  rw [← pow_one (maximalIdeal _), Subtype.ext (la.unique (hl fun j => ⟨_, m j⟩)),
    show y.f b = _ from Subtype.ext (lb.unique (hl fun j => ⟨_, Coef.Wr_le_unramifiedCompositumRing (mc j)⟩))]
  exact LaurentCoefficients.lim_mem l fun j => (pow_one (maximalIdeal _)).ge (dv.nonunit ((norm_sub_rev ..).trans_lt (lt j)))

end ArtinSoluble.L.Fam
