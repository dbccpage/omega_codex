import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.HeckeCharacter
import Gln.Functoriality.SmallRank.Parts.Part03
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation
open hf

lemma hf.normal_cyclotomicField (n : ℕ) : IsGaloisOverRat₂ (cyc n) := fun g h hh => mem_Gal_cyc.2 fun z hz => by
  have := mem_Gal_cyc.1 hh (g⁻¹ z) (by rw [← map_pow, hz, map_one])
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, ← AlgEquiv.mul_apply, mul_inv_cancel]
  rfl

theorem H.fill (hLo : PolarisedDeformation.K.Lo) : H.Fill := by
  have hFl : PolarisedDeformation.K.Fl := PolarisedDeformation.K.fl AutomorphicTensorProduct.quad'
  intro l m k a e _ b₀ K X ι D Z T w v ψ hm m2 hk ok km a2 hla hK fX gX hD hq kD nD hZ dz rT cov sT sym wt hψ
  have fc := fd_cyc (n := l) (Fact.out : l.Prime).pos
  have fK := hK.1.fd
  obtain ⟨L, M, Mt, L₂, σ, tw, d1, d2, d3, h, spl, zz, two, dq, ns, ell, out, hc1, hc2⟩ :=
    auxiliaryFieldsExist_of_fields hFl l m k a K (X ⊔ cyc l) D Z hm m2 hk ok km a2 hla hK inferInstance
      ⟨gX.1.trans le_sup_left, fun g hg x hx => mem_Gal_sup.2
        ⟨gX.2 g hg x (Gal_sup_le_left hx), normal_cyclotomicField l g x (Gal_sup_le_right hx)⟩⟩ hD hq kD nD hZ dz
  have le := hu.le_of_fieldTower₂ tw
  have I : ∀ b, WeightDataAtEll₂ e K T (ψ b) (v b) (w b) := fun b =>
    ⟨hK, cov, fun t ht j => ⟨(hψ b t ht j).1, (hψ b t ht j).2.1, (hψ b t ht j).2.2.1⟩, wt b, sym b⟩
  obtain ⟨θ, d, tD, tZ, rq⟩ := theta_ex e h hK le hD hZ dz rT cov sT hψ ell out ns fun P hP =>
    cop_ex hm hk fK (hD.max P hP) (hq P hP) (kD P hP)
  have fMt := (hu.harrisFields_isUnramifiedCMField h).1.fd
  have LMt := (harrisFields_base_le_intermediate₂ h).trans (harrisFields_intermediate_le_top₂ h)
  have gK : Gal (kp L) ≤ Gal (kp K) := Gal_anti (hu.totally_real_subfield_mono le)
  obtain ⟨L', tw', fd', e1, e2, k1, k2, k3, k4⟩ := kill hFl hLo ι b₀ I d hD hZ dz (fun P hP => (zz P hP).2) tZ rq
    (X := X ⊔ cyc l ⊔ Mt) inferInstance ⟨(inf_le_left.trans LMt).trans le_sup_right, fun g hg x hx =>
      mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨gX.2 g (gK hg) x (Gal_sup_le_left (Gal_sup_le_left hx)),
        normal_cyclotomicField l g x (Gal_sup_le_right (Gal_sup_le_left hx))⟩, h.nor g hg x (Gal_sup_le_right hx)⟩⟩
  have le' := hu.le_of_fieldTower₂ tw'
  obtain ⟨σ', h', hσ⟩ := exists_harrisFields_sup h fd' le' (disj_mono e2 le_sup_right)
  have lT : ∀ t ∈ T, t.IsMaximal ∧ (l : Zb) ∈ t := fun t ht =>
    ⟨rT.1 t ht, (cov t (rT.1 t ht)).2 fun o => o t ht (Same.refl _ _)⟩
  have d' := fun b => dat_up h' le' hσ (fun P hP => k1 P (.inl hP)) lT (d b)
  have nM := hu.nf h'.fdM
  choose χ hχ using fun b => fil_of hLo (I b) (d' b) hD ι (k4 b)
  have dM : LinearlyDisjointFromGalois K (Mt ⊔ L') (X ⊔ cyc l) := fun g hg => by
    obtain ⟨x, hx, m1⟩ := d3 g hg
    obtain ⟨y, hy, m2⟩ := e2 x (harrisFields_gal_top_le_gal_base₂ h hx)
    refine ⟨y, mem_Gal_sup.2 ⟨by simpa using mul_mem hx (inv_mem (Gal_sup_le_right m2)), hy⟩, ?_⟩
    simpa [mul_assoc] using mul_mem (Gal_sup_le_left m2) m1
  have one : ∀ P : Ideal Zb, (P ∈ Z ∨ (P.IsMaximal ∧ (l : Zb) ∈ P ∧ b₀ = true)) → loc L' P ≤ Gal (Mt ⊔ L') →
      ∀ b, ∀ g ∈ loc L' P, red (ind (d' b).har (c1_hom (d' b).rep)) g = 1 := fun P hP s b g hg =>
    red_one _ _ (s hg) fun j => k3 P hP b g hg _ (Gal_anti (inf_le_left.trans le') (hσ j).1)
  have sD : ∀ P ∈ D, loc Mt P ≤ Gal (Mt ⊔ L') := fun P hP g hg =>
    mem_Gal_sup.2 ⟨hg.2, k1 P (.inl hP) (hu.loc_anti LMt P hg)⟩
  refine ⟨L', M ⊔ L', Mt ⊔ L', L₂ ⊔ L', nM, σ', θ, fun b => ind (d' b).har (c1_hom (d' b).rep), χ,
    tw.trans tw', disj_mono (disj_trans d1 (disj_mono e1 le_sup_left)) le_sup_left,
    disj_mono (disj_trans d2 (disj_mono e2 le_sup_left)) le_sup_left, disj_mono dM le_sup_left, h',
    fun P hP g hg => k1 P hP ⟨hg.1, spl P (hP.imp_right fun q => ⟨q.1, q.2.1⟩) hg⟩,
    fun hb P hP hl => one P (.inr ⟨hP, hl, hb⟩) ((d' true).ell P hP hl),
    fun P hP g hg => tD P hP g ⟨hg.1, Gal_anti (harrisFields_inducing_le_top₂ h) (Gal_sup_le_left hg.2)⟩, fun P hP => ?_, ?_,
    fun P hP => ?_, fun g hg => red_eq _ _ _ rq hg, fun b => ⟨hχ b, ?_, fun P hP s hs => ?_⟩⟩
  · have s : loc L' P ≤ Gal (Mt ⊔ L') := fun g hg =>
      mem_Gal_sup.2 ⟨(zz P hP).2 (hu.loc_anti le' P hg), hg.2⟩
    exact ⟨fun g hg => k2 P hP ⟨hg.1, (zz P hP).1 hg⟩, s, one P (.inl hP) s⟩
  · obtain ⟨P, hP, g, hg, n⟩ := two
    exact ⟨P, hP, g, hg, fun ⟨x, hx, q⟩ => n ⟨x, Gal_anti (hu.totally_real_subfield_mono le') hx, q⟩⟩
  · have := hu.nf (hu.harrisFields_isUnramifiedCMField h)
    have := hu.nf (hu.harrisFields_isUnramifiedCMField h')
    rw [mh1.residueCard_eq_of_split₂ le_sup_left (hD.max P hP) (sD P hP), mh1.inertia_inf_gal_eq_of_decomposition_le le_sup_left (sD P hP)]
    exact dq P hP
  · obtain ⟨P, hP⟩ := nD
    refine induced_image_of_actsAffinelyOnCosets _ _ (c1_cont (d' b).rep) (hD.max P hP) (hD.ne P hP) ((d' b).wild P hP)
      (fun x hx => ?_) (fun q => ?_) fun q => ?_
    · obtain ⟨y, hy, m1⟩ := dM x (Gal_anti (le.trans le') hx)
      exact ⟨y, hy, Gal_sup_le_right m1⟩
    · exact ⟨by rw [(hc1 q).1, sup_eq_right.2 le'], by rw [(hc1 q).2]⟩
    · obtain ⟨c', ε, n, f1, f2⟩ := hc2 q
      refine ⟨c', ε, n, fun g hg => ?_, fun b d => ?_⟩
      · obtain ⟨s, b, d, hs, af⟩ := f1 g (Gal_anti le' hg)
        exact ⟨s, b, d, hs, by simpa using aff_up (L' := L') h (fun j => (hσ j).2) (one_mem _) af⟩
      · obtain ⟨g, hg, af⟩ := f2 b d
        obtain ⟨y, hy, m1⟩ := e2 g hg.1
        have := aff_up (L' := L') h (fun j => (hσ j).2) (inv_mem (Gal_sup_le_right m1)) af
        rw [show g * (y⁻¹ * g)⁻¹ = y by group] at this
        refine ⟨y, ⟨hy, ?_⟩, this⟩
        have q2 : y⁻¹ * g ∈ Gal (cyc l) := Gal_sup_le_right (Gal_sup_le_left m1)
        simpa using mul_mem (Subgroup.mem_inf.1 hg).2 (inv_mem q2)
  · obtain ⟨π, hπ⟩ := (d' b).lT P hP s hs
    exact ⟨fun j x => θ b ((σ' j)⁻¹ * x * σ' j), π, fun g hg => ind_diag _ _ ((d' b).ell _
      (WeilDeligneTheory.A.max_smul (lT P hP).1 s) (Same.nat ⟨s, hs, rfl⟩ (lT P hP).2) hg), hπ⟩

end PolarisedDeformation
