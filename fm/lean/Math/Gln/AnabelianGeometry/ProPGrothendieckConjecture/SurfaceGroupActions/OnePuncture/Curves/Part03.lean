import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.InnerAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.MarkedSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphBijection.CorrespondingFlag

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter
theorem crossedProduct_WE_of_Wg {p : ℕ} [Fact p.Prime] {Q E E' : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E']
    [TotallyDisconnectedSpace E'] {Γ : Subgroup (padicAbsGaloisGroup p)} (π : E' →* Γ) (φ : Q ≃* π.ker) (m : E →* E') (κ : E → Q → Q) (r : E → padicAbsGaloisGroup p) (h1 : Continuous φ) (h2 : Continuous φ.symm)
    (om : IsOpenMap m) (hr : ∀ e, (π (m e)).1 = r e) (hk : ∀ e q, (φ (κ e q) : E') = m e * φ q * (m e)⁻¹) (w : HasWeightsZeroOneAlong p κ r Set.univ) : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π := by
  intro V oV ψ hψ
  let O : OpenSubgroup Q := ⟨V.comap φ.toMonoidHom, oV.preimage h1⟩
  let t : V → O := fun v => ⟨φ.symm v, show φ (φ.symm v) ∈ V by simp⟩
  let f : O →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun u => .ofAdd (ψ ⟨φ u, u.2⟩)) fun a b => by
    rw [← ofAdd_add, ← hψ.2]; congr 2; exact Subtype.ext (map_mul φ a.1 b.1)
  have e : LinearMap.funLeft ℂ_[p] ℂ_[p] t (fun u => (f u).toAdd) = ψ := funext fun v => congrArg ψ (Subtype.ext (φ.apply_symm_apply v))
  rw [← e]
  refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ : _ ≤ Submodule.comap _ _) (w O f (hψ.1.comp ((h1.comp continuous_subtype_val).subtype_mk _))))
  rintro χ ⟨c, a, n, hn, ev⟩
  obtain ⟨W, hW, eW⟩ := isOpen_induced_iff.1 oV
  have mW : ∀ y : π.ker, y.1 ∈ W ↔ y ∈ V := fun y => Set.ext_iff.1 eW y
  have nb := inter_mem (hW.mem_nhds ((mW 1).2 V.one_mem)) (map_one m ▸ om.image_mem_nhds ev)
  obtain ⟨T, sT, oT, uT⟩ := mem_nhds_iff.1 nb
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oT uT
  refine Submodule.subset_span ⟨⟨c.comp ((h2.comp continuous_subtype_val).subtype_mk _), fun u v => (congrArg χ (Subtype.ext (map_mul φ.symm u.1 v.1))).trans (a (t u) (t v))⟩,
    n, N.toSubgroup, by omega, N.isOpen, fun x hx u y hy => ?_⟩
  obtain ⟨-, s, hs, rfl⟩ := sT (hN hx)
  have k : y * u.1⁻¹ ∈ V := (mW _).1 (sT (hN (show _ ∈ N.toSubgroup by
    simpa [hy, mul_assoc] using N.toSubgroup.mul_mem hx (N.isNormal'.conj_mem _ (N.toSubgroup.inv_mem hx) u.1.1)))).1
  have k' : y ∈ V := by simpa using V.mul_mem k u.2
  refine ⟨k', ?_⟩
  rw [zpow_natCast, hr]
  exact hs trivial (t u) (t ⟨y, k'⟩) (φ.symm_apply_eq.2 (Subtype.ext (by rw [hk, hy]; simp [t])))
theorem onePunctureCurves_LQ_holds : CentralInertiaQuotient := by
  intro p _ Q E _ _ _ _ _ _ _ _ _ _ _ g n α β x j r κ hp hP hM cj ij cr ro inn ker mk w
  obtain ⟨k, hk⟩ : ∃ k : IntermediateField ℚ_[p] (PadicAlgCl p), k.fixingSubgroup = r.range := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨r.range, r.range.isClosed_of_isOpen ro⟩⟩
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun s => ij (by simp [(inn _ _).1])
  let K := (κ.prod r).ker
  let m := QuotientGroup.mk' K
  have hm : ∀ e, m e = 1 ↔ κ e = 1 ∧ r e = 1 := fun e => (QuotientGroup.eq_one_iff e).trans Prod.ext_iff
  let π : E ⧸ K →* k.fixingSubgroup := QuotientGroup.lift K (r.codRestrict _ fun e => hk ▸ ⟨e, rfl⟩) fun _ h => Subtype.ext (congrArg Prod.snd h)
  have oq := QuotientGroup.isOpenQuotientMap_mk (N := K)
  have cπ : Continuous π := oq.continuous_comp_iff.1 (cr.subtype_mk _)
  let F : E ⧸ K → (Q → Q) × padicAbsGaloisGroup p := fun x => ((QuotientGroup.kerLift (κ.prod r) x).1, (QuotientGroup.kerLift (κ.prod r) x).2)
  have cF : Continuous F := oq.continuous_comp_iff.1 ((continuous_pi fun q => (cj.isClosedEmbedding ij).isInducing.continuous_iff.2
    ((show Continuous fun e : E => e * j q * e⁻¹ by fun_prop).congr fun e => (inn e q).1.symm)).prodMk cr)
  have iF : Function.Injective F := fun x y e => QuotientGroup.kerLift_injective _ (Prod.ext (DFunLike.coe_injective (congrArg Prod.fst e)) (congrArg Prod.snd e :))
  have t2 : T2Space (E ⧸ K) := .of_injective_continuous iF cF
  have td : TotallyDisconnectedSpace (E ⧸ K) := ⟨isTotallyDisconnected_of_image cF.continuousOn iF (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let φ : Q ≃* π.ker := .ofBijective ((m.comp j).codRestrict _ fun q => Subtype.ext (inn 1 q).2) ⟨(injective_iff_map_eq_one _).2 fun q h =>
    MarkedGraphOfGroups.as_center hp hP hM fun s => (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun ((kj q).symm.trans ((hm _).1 (congrArg Subtype.val h)).1) s)).symm, by
      rintro ⟨⟨e⟩, he⟩
      have h : r e = 1 := congrArg Subtype.val he
      obtain ⟨q, hq⟩ := ker e h
      exact ⟨q, Subtype.ext (QuotientGroup.eq.2 (Prod.ext (show κ _ = 1 by simp [kj, hq]) (show r _ = 1 by simp [h, (inn 1 q).2])))⟩⟩
  have h1 : Continuous φ := (oq.continuous.comp cj).subtype_mk _
  have h2 : Continuous φ.symm := h1.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv)
  have hc : ∀ e q, (φ (κ e q) : E ⧸ K) = m e * φ q * (m e)⁻¹ := fun e q => congrArg m (inn e q).1
  refine ⟨k, E ⧸ K, _, _, inferInstance, inferInstance, t2, td, π, φ, m, (InfiniteGalois.isOpen_iff_finite k).1 (by rw [hk]; exact ro), h1, h2, oq.continuous, oq.surjective, fun _ => rfl, fun _ => rfl,
    by rw [hk]; exact ro, cπ, fun s => ?_, MarkedGraphOfGroups.proP_of_continuous_mulEquiv₂ h1 hP, MarkedGraphOfGroups.marked_system_map_homeomorphic_iso φ h1 h2 hM, fun c => ?_, crossedProduct_WE_of_Wg π φ m _ r h1 h2 oq.isOpenMap (fun _ => rfl) hc w⟩
  · obtain ⟨e, he⟩ := hk.le s.2
    exact ⟨m e, Subtype.ext he⟩
  · obtain ⟨u, cu, u1, hu⟩ := mk c
    refine ⟨φ.toMonoidHom.comp u, h1.comp cu, congrArg φ u1, oq.surjective.forall.2 fun e => (hu e).elim fun q hq => ⟨φ q, (hc e _).symm.trans ?_⟩⟩
    rw [hq, map_mul, map_mul, map_inv]; rfl
end ProPGrothendieck.SurfaceGroupOuterActions.K
