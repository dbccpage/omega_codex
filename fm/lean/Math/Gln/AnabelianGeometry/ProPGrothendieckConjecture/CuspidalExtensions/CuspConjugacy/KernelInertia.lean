import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspConjugacy.TrivialOnFiltration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.FilledGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.TrivialActions

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical

theorem kernelActsThroughProPGroup_of : FilledCuspFiltrationLemma → LF → HyperbolicSurfaceCuspLemma → KernelActsThroughProPGroup := by
  intro hGS hLF hCU p _ g n B F E B' P E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ χ M r A h hχ hr
  have c0 : Continuous fun x => χ (M.π (r x)) := hχ.comp (M.π.continuous.comp hr)
  have : CompactSpace (LastCuspNormalisingLifts A) := isCompact_iff_compactSpace.1 (isClosed_subgroupD A hr c0).isCompact
  have : Pf (LastCuspNormalisingLifts A) := {}
  let π : LastCuspNormalisingLifts A →* B' := A.N.π.toMonoidHom.comp (LastCuspNormalisingLifts A).subtype
  have pc : Continuous π := A.N.π.continuous.comp continuous_subtype_val
  have ps : Function.Surjective π := fun x => by
    obtain ⟨e, h1, h2⟩ := exists_mem_subgroupD_proj_eq A x
    exact ⟨⟨e, h1⟩, h2⟩
  obtain ⟨Bs, Γ, hB, hH, hL⟩ := hGS p g n P F (FilledGroupOfAddedCusp A h)
  let ρ : LastCuspNormalisingLifts A →* Bs := (((KernelConj A.N).comp (LastCuspNormalisingLifts A).subtype).prod ((((KernelConj M).comp r).prod (χ.comp (M.π.toMonoidHom.comp r))).comp π)).codRestrict Bs
    fun x => (hB _).2 (Bl_congr_kernelConj A A hCU h _ (filledGroup_N_refl A) x.1 x.2)
  have r1 : ∀ x ∈ (r.comp π).ker, (ρ x).1.2 = 1 := fun x hx => by
    change (KernelConj M (r (π x)), χ (M.π (r (π x)))) = 1
    rw [show r (π x) = 1 from hx]; simp
  have key := mem_filtration_of_conj_pow Γ ρ (r.comp π).ker inferInstance (isClosed_eq (hr.comp pc) continuous_const) (fun x hx => by
      rw [Γ.one]
      exact ⟨MonoidHom.mem_ker.2 (congrArg Prod.snd (r1 x hx)), MonoidHom.mem_ker.2 (congrArg Prod.fst (r1 x hx))⟩)
    (c0.comp pc) (continuous_kernelConj_apply M (hr.comp (pc.comp continuous_fst)) continuous_snd)
    (fun x q h1 h2 => hLF p g n F M.S ⟨KernelConj M (r (π x)), continuous_kernelConj_apply M continuous_const continuous_id,
      continuous_kernelConj_apply M (a := fun _ => (r (π x))⁻¹) continuous_const continuous_id⟩ _ q h (M.mark _ _ (j_kernelConj M _)) h1 h2)
    fun j => hL _ _ j (fun q => continuous_kernelConj_apply A.N (continuous_subtype_val.comp continuous_subtype_val) continuous_const) fun x => x.2.2
  have z1 : ∀ x ∈ (r.comp π).ker, (∀ j, ρ x ∈ Γ.H j) → π x ∈ A.Z := fun x hx o => by
    obtain ⟨t, ht⟩ := (hH _).1 o
    have h1 : KernelConj A.N x = MulAut.conj (A.N.S.c (Fin.last n) (ofAdd t)) := congrArg Prod.fst ht
    refine ⟨hx, (A.N.j (A.N.S.c (Fin.last n) (ofAdd t)))⁻¹ * x, by rw [map_mul, map_inv, Mx_proj_comp_j, inv_one, one_mul]; rfl, ?_, fun q => ?_⟩
    · rw [map_mul, map_inv, A.fj, phi_last_cusp_generator_eq_one, map_one, inv_one, one_mul]; exact x.2.1.trans hx
    · refine mul_inv_eq_iff_eq_mul.1 ?_
      rw [← j_kernelConj, map_mul, map_inv, kernelConj_j_eq_conj, h1, inv_mul_cancel]; rfl
  have z2 : ∀ x, π x = 1 → ∀ j, ρ x ∈ Γ.H j := fun x hx => (hH _).2 (by
    obtain ⟨q, hq⟩ := (A.N.ex x).1 hx
    have h1 := x.2.2 1
    rw [show A.N.π x = 1 from hx, ← hq, kernelConj_j_eq_conj, map_one r, map_one M.π, map_one χ, Units.val_one, one_mul] at h1
    obtain ⟨t, rfl⟩ := ((hCU p g (n + 1) P A.N.S (by omega)).2.2 (Fin.last n)).2.1 q (mul_inv_eq_iff_eq_mul.1 h1)
    exact ⟨toAdd t, Prod.ext ((congrArg (KernelConj A.N) hq.symm).trans (kernelConj_j_eq_conj _ _)) (r1 x ((congrArg r hx).trans (map_one r)))⟩)
  let Z : Subgroup E' := (A.f.toMonoidHom.ker ⊓ (r.comp A.N.π.toMonoidHom).ker) ⊓ (KernelConj A.N).ker
  have Zc : IsClosed (Z : Set E') := by
    refine ((isClosed_eq A.f.continuous continuous_const).inter (isClosed_eq (hr.comp A.N.π.continuous) continuous_const)).inter ?_
    have : ((KernelConj A.N).ker : Set E') = ⋂ q, {e | KernelConj A.N e q = q} := by
      ext e; simp [MulEquiv.ext_iff]
    change IsClosed ((KernelConj A.N).ker : Set E')
    rw [this]
    exact isClosed_iInter fun q => isClosed_eq (continuous_kernelConj_apply A.N continuous_id continuous_const) continuous_const
  have Ze : (Z.map A.N.π.toMonoidHom : Set B') = A.Z := Set.ext fun x => ⟨by
    rintro ⟨e, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨h2, e, rfl, h1, fun q => mul_inv_eq_iff_eq_mul.1 (by rw [← j_kernelConj, show KernelConj A.N e = 1 from h3]; rfl)⟩, by
    rintro ⟨h1, e, rfl, h3, h4⟩
    exact ⟨e, ⟨⟨h3, h1⟩, MulEquiv.ext fun q => A.N.inj (by rw [j_kernelConj, (h4 q).eq]; simp)⟩, rfl⟩⟩
  have Zn : (Z.map A.N.π.toMonoidHom).Normal := Subgroup.Normal.map inferInstance _ A.N.surj
  refine ⟨⟨_, Ze, Zn, Ze ▸ (Zc.isCompact.image A.N.π.continuous).isClosed, fun V v1 v2 => ?_⟩, ps.forall.2 fun e => ps.forall.2 fun d he hd H => z1 e he ?_⟩
  · obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one v1 V.one_mem
    have := U.isNormal'
    have o : IsOpen (V.normalCore : Set B') := Subgroup.isOpen_mono (H₁ := U.toSubgroup) (Subgroup.normal_le_normalCore.2 hU) U.isOpen
    have : Finite (B' ⧸ V.normalCore) := Subgroup.quotient_finite_of_isOpen _ o
    have : V.normalCore.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hp : IsPGroup p (r.ker ⧸ V.normalCore.subgroupOf r.ker) := by
      rintro ⟨x, hx⟩
      obtain ⟨e, rfl⟩ := ps x
      obtain ⟨a, ha⟩ := (key e hx).1 (V.normalCore.comap π) (o.preimage pc) inferInstance fun y hy o =>
        Subgroup.normal_le_normalCore.2 v2 (Ze.ge (z1 y hy o))
      exact ⟨a, (QuotientGroup.eq_one_iff (_ ^ _)).2 (show π e ^ p ^ a ∈ V.normalCore from map_pow π e _ ▸ ha)⟩
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 hp
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Fact.out).1 ((Subgroup.relIndex_dvd_of_le_left r.ker V.normalCore_le).trans (dvd_of_eq ha))
    exact ⟨b, hb⟩
  · refine (key e he).2 d hd fun W a w1 w2 w3 w4 => ?_
    have E : (W.map π).comap π = W := Subgroup.comap_map_eq_self fun x hx => w3 x ((congrArg r hx).trans (map_one r)) (z2 x hx)
    have := H (W.map π) a ((pc.isClosedMap.isQuotientMap pc ps).isOpen_preimage.1 (by rw [← E] at w1; exact w1)) (w2.map _ ps) ⟨_, w4, map_pow π e _⟩
    rw [← E, Subgroup.mem_comap]
    simp only [map_mul, map_inv, map_pow]
    exact this
end ProPGrothendieck.CuspidalExtension
