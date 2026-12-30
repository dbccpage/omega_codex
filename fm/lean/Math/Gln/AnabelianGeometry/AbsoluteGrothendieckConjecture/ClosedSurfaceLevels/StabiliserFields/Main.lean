import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.StabiliserFields.VertexGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.StabiliserFields.StabiliserImage

namespace AbsoluteGrothendieck.ClosedGroupLevels.Fd
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Fd (fd_A fd_B fd_C LocallyConstantCharacterModP fd_D fd_E1 fd_E2 fd_In fd_L fd_L_main fd_Mv_inv fd_Mv_mul)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Fd (fd_Proj fd_Proj_main IsHomUnramifiedOutside fd_card_free fd_card_q fd_cnt fd_cyc fd_desc fd_fin fd_full fd_kill fd_l_stab)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Fd (exists_open_normal_prime_pow_index_killed exists_place_comap_eq_of_valuationSubring eq_one_of_coprime_pow_eq_one_of_proP exists_fixedField_riemannHurwitz fd_split)
end AbsoluteGrothendieck.ClosedGroupLevels.Fd
namespace AbsoluteGrothendieck.ClosedGroupLevels.Fd.fd_In
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Fd.fd_In (card free gen grp mk rank rhi)
end AbsoluteGrothendieck.ClosedGroupLevels.Fd.fd_In

namespace AbsoluteGrothendieck.ClosedGroupLevels.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ClosedGroupLevels.Ba
variable (p : ℕ) [Fact p.Prime]

theorem fd_main (hI : fd_In p) (hD : fd_D p) (h1 : OneCaseStatement p) (hKs : LevelKernelGroupsStatement p) (hTw : TwistedConjugationAction p)
    (hDe : InvertedEdgeVanishes p) (hNu : QuotientGenusAndHomologyAction p) (hPr : Prj_Cut p) (hNd : LevelNodeIffTree p) : TowerQuotientByStabiliser p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N N' _ hN' hle hnz V hV KK _ _ ac' hT F1 _ _ _ _ _ _ q hq
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (IsClosed.isCompact (isClosed_singleton.preimage H.2.1))
  have hN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono hle hN'
  have hNc := N.isClosed_of_isOpen hN
  obtain ⟨o1, -⟩ := h1 hp Γ E π g n α β x H N' hN'
  obtain ⟨k1, k2⟩ := hKs hp Γ E π g n α β x H N' hN'
  obtain ⟨k2, k3, k4, -, k6⟩ := k2 V hV
  obtain ⟨t1, -⟩ := (hTw hp Γ E π g n α β x H N' hN' V hV).2 KK ac' hT
  obtain ⟨d1, d2, -⟩ := hDe hp Γ E π g n α β x H N N' hN' hle hnz
  obtain ⟨hSemi, hOpen, h0, g1, n1, z', X', hLs', hGT', hrk'⟩ := hT
  obtain ⟨hVc, hOV, hVN, hVz⟩ := o1 V (Or.inl hV)
  have hSc : IsClosed ((N ⊓ nz V : Subgroup π.ker) : Set π.ker) := hNc.inter (fd_nz_closed hVc)
  have hVS : V ≤ N ⊓ nz V := le_inf (hVN.trans hle) Subgroup.le_normalizer
  have h : ∀ a : (N ⊓ nz V : Subgroup π.ker), ((a : π.ker) : E) ∈ Sv π N' V := fun a =>
    ⟨(coe_NE π).2 (hnz a.2.1), (coe_NE π).2 a.2.2⟩
  have hKz : ∀ Y : Subgroup π.ker, Op p N' ≤ Y → Y ≤ V → CentraliserModProPResidual₂ p N' V ⊓ N ≤ nz Y := fun Y a b =>
    inf_le_left.trans (centraliserModProPResidual_le_normaliser k3 a b)
  have hKS : CentraliserModProPResidual₂ p N' V ⊓ N ≤ N ⊓ nz V := le_inf inf_le_right (hKz V hOV.le le_rfl)
  have hKV : V ⊓ (CentraliserModProPResidual₂ p N' V ⊓ N) = Op p N' := le_antisymm (fun s hs => k2 s (hVN hs.1) ((k3 s).1 hs.2.1))
    fun o ho => ⟨hOV.le ho, (k3 o).2 ⟨Subgroup.le_normalizer (proPResidual_le₂ N' ho), fun d hd => by
      have := mul_mem ho (conj_mem_proPResidual (Subgroup.le_normalizer (hVN hd)) (inv_mem ho))
      simpa [mul_assoc] using this⟩, hle (proPResidual_le₂ N' ho)⟩
  have hLin : Lin (Qb p) (rs π ac' (N ⊓ nz V) h) := ⟨fun f c => by
      have h2 := hSemi ⟨_, h f⟩ c
      rw [show π ((f : π.ker) : E) = 1 from (f : π.ker).2] at h2
      exact h2, fun z => (hOpen z).preimage
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk h)⟩
  have hK : ∀ f : (N ⊓ nz V : Subgroup π.ker), rs π ac' (N ⊓ nz V) h f = 1 ↔ (f : π.ker) ∈ CentraliserModProPResidual₂ p N' V ⊓ N := fun f =>
    (t1 f ⟨_, h f⟩ rfl).trans ((k3 f).symm.trans ⟨fun a => ⟨a, f.2.1⟩, fun a => a.1⟩)
  have hTo : ∀ (f : π.ker) (m : ℕ), f ∈ N ⊓ nz V → m ≠ 0 → f ^ m ∈ CentraliserModProPResidual₂ p N' V ⊓ N →
      ∃ b : ℕ, Nat.Coprime p b ∧ f ^ b ∈ Op p N' := fun f m hf hm hfm => by
    obtain ⟨m', hm', h2⟩ := k4 _ ((k3 _).1 hfm.1)
    have hm0 : m' ≠ 0 := fun e => (Fact.out : p.Prime).ne_one (by simpa [e] using hm')
    obtain ⟨a, b, hb, e⟩ := fd_split p (mul_ne_zero hm hm0)
    rw [← pow_mul, e, pow_mul] at h2
    exact ⟨b, hb, k1 _ a (pow_mem (hnz hf.1) b) h2⟩
  have hU : IsOpen (V.subgroupOf (N ⊓ nz V) : Set (N ⊓ nz V : Subgroup π.ker)) := by
    have e : V.subgroupOf (N ⊓ nz V) = N'.subgroupOf (N ⊓ nz V) := Subgroup.ext fun a =>
      ⟨fun ha => hVN ha, fun ha => hVz.le ⟨ha, a.2.2⟩⟩
    rw [e]; exact hN'.preimage continuous_subtype_val
  obtain ⟨M, _, _, _, _, _, j, γ, m, z, X, O, hγ, hFix, e1, e2, hm, e3, e4, e5, e6, e7⟩ := fd_E1 p hI hp
    (rs π ac' (N ⊓ nz V) h) hSc hVc hVS inf_le_right (inf_le_left.trans (hnz.trans (normaliser_le_normaliser_proPResidual N'))) hU hKS hKV hLin hK
    hTo {Y | Y ∈ LevelFlags₂ π x N' ∧ Y ≤ V} (fun Y hY => by
      obtain ⟨-, a2, -, a4⟩ := o1 Y (Or.inr hY.1)
      exact ⟨hY.2, le_antisymm ((inf_le_inf_right _ hVN).trans a4.le) (le_inf hY.2 Subgroup.le_normalizer),
        a2.not_ge⟩) (fd_flag hNd hp H hN' hV) (fun Y hY => by
      obtain ⟨a1, a2, -, -⟩ := o1 Y (Or.inr hY.1)
      obtain ⟨ν, hν, h2⟩ := k6 Y hY.1 hY.2 N hN hnz
      refine ⟨⟨ν, hν.1.1, hν.2⟩, le_antisymm (fun s hs => ?_) (sup_le
        (Malnormality.procyclic_le_of_isClosed₄ (hSc.inter (fd_nz_closed a1)) ⟨⟨hν.1.1, hν.2⟩, hν.1.2⟩) (le_inf hKS (hKz Y a2.le hY.2)))⟩
      obtain ⟨c, hc, h3⟩ := h2 s ⟨⟨hs.1.1, hs.2⟩, hs.1.2⟩
      have h4 : s * c⁻¹ ∈ CentraliserModProPResidual₂ p N' V ⊓ N := ⟨(k3 _).2 h3, N.mul_mem hs.1.1 (N.inv_mem (Malnormality.procyclic_le_of_isClosed₄ hNc hν.1.1 hc))⟩
      simpa using mul_mem (Subgroup.mem_sup_right h4 : s * c⁻¹ ∈ Cyc ν ⊔ (CentraliserModProPResidual₂ p N' V ⊓ N)) (Subgroup.mem_sup_left hc))
    z' X' (fun b => ⟨⟨(hLs'.1 b).1, (hLs'.1 b).2.1⟩, (hLs'.1 b).2.2⟩) (fun Y hY => hLs'.2 Y hY.1 hY.2) hGT' hrk'
  obtain ⟨u1, -, -, -, u5⟩ := (ProLQuotients.gr_up p π.ker N hN).2 F1 q hq
  have hO : Op p N' ≤ Op p N := by
    obtain ⟨F2, _, _, _, _, _, _, q', hq'⟩ := (ProLQuotients.gr_up p π.ker N' hN').1
    rw [← Nq_eq_Op_of_Up hq, ← Nq_eq_Op_of_Up hq']; exact u5 N' F2 q' hle hN' hq'
  have hkill : ∀ f ∈ N, (∃ b : ℕ, Nat.Coprime p b ∧ f ^ b ∈ Op p N') → f ∈ Op p N := fun f hf ⟨b, hb, h2⟩ =>
    (mem_proPResidual_iff_map_eq_one hq ⟨f, hf⟩).2 (eq_one_of_coprime_pow_eq_one_of_proP p u1 hb (by rw [← map_pow]; exact (mem_proPResidual_iff_map_eq_one hq _).1 (hO h2)))
  have hKO : CentraliserModProPResidual₂ p N' V ⊓ N ≤ Op p N := fun f hf => hkill f hf.2 (hTo f 1 (hKS hf) one_ne_zero (by rwa [pow_one]))
  have hPj : ∀ D : Subgroup F1, IsClosed (D : Set F1) → ¬ IsOpen (D : Set F1) → PuncturedLineInertia.Proj p D := fun D hD ho => by
    obtain ⟨⟨g2, α2, β2, -, hS⟩, -⟩ := hNu π.ker g n α β x N F1 q H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.1 hN hq
    exact hPr F1 g2 _ _ D u1 hS hD ho
  obtain ⟨ρ, al, a, a1, a2, a3, a4, a5, a6, a7⟩ := fd_E3 p (fd_L_main p) hD hp (rs π ac' (N ⊓ nz V) h) hq hN hSc
    inf_le_left u1 hPj hO hKO hLin hK hγ hFix hm e3 e5 e6
    fun P => (e7 P).imp_right fun h f hf => hkill f f.2.1 (h f hf)
  refine ⟨h, γ, m, ρ, al, z, X, a, ⟨fun c => ⟨(e1 c).1.1, (e1 c).1.2, (e1 c).2⟩, fun Y a b => e2 Y ⟨a, b⟩⟩, hm, a1,
    fun c => Iff.trans (not_congr ⟨fun hc => ?_, fun hc => ?_⟩) (a2 c), e3, a3, e4, a4, a5, a6, fun D hD => ?_⟩
  · have hz : (z c : π.ker) ∈ (N ⊓ nz V) ⊓ nz (X c) := (e1 c).2.ge (Subgroup.mem_sup_left (Malnormality.self_mem_procyclic _))
    exact stabiliserImage_eq_proPResidual_iff.1 hc ⟨hz.1.1, hz.2⟩
  · by_cases hi : Inv π x N N' (X c)
    · exact d1 _ hi
    · have h2 := d2 _ (e1 c).1.1 V hV (e1 c).1.2 hi
      exact stabiliserImage_eq_proPResidual_iff.2 fun s hs => sup_le (Malnormality.procyclic_le_of_isClosed₄ (isClosed_proPResidual₂ hNc) hc) hKO ((e1 c).2.le ⟨⟨hs.1, h2 hs⟩, hs.2⟩)
  · obtain ⟨w, w1, w2, L, _, _, i, af, w4, w5, w6⟩ := a7 D hD
    refine ⟨w, w1, w2, L, inferInstance, inferInstance, i, af, w4, fun w' => (w5 w').trans
      ⟨fun hh o γ' ho e => ?_, fun hh f hf => hh f ⟨_, h f⟩ hf rfl⟩, fun u d γ' hd e l => ?_⟩
    · have hs : o ∈ N ⊓ nz V := ⟨proPResidual_le₂ N ho, (coe_NE π).1 (e ▸ γ'.2.2)⟩
      rw [show γ' = ⟨_, h ⟨o, hs⟩⟩ from Subtype.ext e]
      exact hh ⟨o, hs⟩ ho
    · have hs : (u : π.ker) ∈ N ⊓ nz V := ⟨u.2, (coe_NE π).1 (e ▸ γ'.2.2)⟩
      rw [show γ' = ⟨_, h ⟨u, hs⟩⟩ from Subtype.ext e]
      exact w6 u d ⟨u, hs⟩ hd rfl l

end
end AbsoluteGrothendieck.ClosedGroupLevels.Fd
