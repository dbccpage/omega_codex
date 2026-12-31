import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part10

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E.B
open Filter Topology Function Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem exists_conj_action_on_kernel₂ (t3 : T3) {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2) {K κ P E : Type} [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {μ : (κ ≃ₐ[K] κ) →* ℤ_[p]ˣ} {g}
    (X : CuspidalExtension.Mx μ g 0 P E) (sp : IsProPSurfaceGroup₃ p P) (h : LayerTraceIsCurveCoefficient p X.j.toMonoidHom X.π.toMonoidHom) (ι) : ∃ k : E → P → P, (∀ e q, X.j (k e q) = e * X.j q * e⁻¹) ∧ SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (k ·.1) Prod.snd (MotivicMarkedExtensions.PairsOverPlace X.π.toMonoidHom ι) := by
  have x : IsGaloisExtensionByGroup X.j.toMonoidHom X.π.toMonoidHom := ⟨X.j.continuous, X.inj, X.π.continuous, X.surj, Subgroup.ext X.ex⟩
  obtain ⟨k, k2, -⟩ := k_act x
  exact ⟨(k ·), k2, fun O l u => Submodule.span_mono (by
    rintro ψ ⟨a, b, m, d, e⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at e
    exact ⟨a, b, m, d, e.mono fun z w o => w ⟨z, o⟩ rfl trivial⟩) (t3 p K κ P E _ _ p2 x sp h ι (pairsOverEmbedding _ ι) (k.comp ((MonoidHom.fst _ _).comp (Subgroup.subtype _))) rfl (fun z => k2 _) O l u)⟩
theorem layer_root_lemma_three_of_aux (t3 : T3) : LayerRootLemma3 := by
  intro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π p2 x g ⟨g2, a, b, pb⟩ tq ι N k hN hk O f cf
  obtain ⟨Γ, G, _, _, _, _, _, _, ϖ, α, β, z, -, cϖ, -, hyp⟩ := CurveGroupType.existsGraphMovingExtension_holds p p2 g 1 le_rfl (by omega)
  have : CompactSpace ϖ.ker := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by rw [MonoidHom.coe_ker]; exact isClosed_singleton.preimage cϖ))
  obtain ⟨q, kq⟩ := sq_q hyp.1 pb
  obtain ⟨g1, a1, b1, y1, p1, e1⟩ := openSubgroup_preAll_riemann_hurwitz hyp.1 kq O.toSubgroup O.isOpen'
  obtain rfl : y1 = Fin.elim0 := Subsingleton.elim _ _
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen'
  have g3 : 2 ≤ g1 := by have := Nat.pos_of_ne_zero O.toSubgroup.index_ne_zero_of_finite; nlinarith
  have : Pf O.toSubgroup := CuspidalExtension.profinite_openSubgroup O
  obtain ⟨S, s1, s2⟩ := (x.1.isClosedEmbedding x.2.1).isInducing.isOpen_iff.1 O.isOpen
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s1 (by simpa using s2.ge O.one_mem)
  obtain ⟨R, hR⟩ : ∃ R : OpenSubgroup E, ∀ q, j q ∈ R ↔ q ∈ O.toSubgroup.subtype.range := ⟨⟨O.toSubgroup.map j ⊔ W.toSubgroup, Subgroup.isOpen_mono le_sup_right W.isOpen⟩, fun q => ⟨fun m => by
    obtain ⟨_, ⟨u, o, rfl⟩, v, m, e⟩ := Subgroup.mem_sup_of_normal_right.1 m
    simpa using mul_mem o (s2.le (show j (u⁻¹ * q) ∈ S by simpa [← e] using w m)), fun ⟨u, e⟩ => Subgroup.mem_sup_left ⟨u, u.2, congrArg j e⟩⟩⟩
  obtain ⟨k₁, _, _, _, j₁, φ₁, x₁, h₁, u₁, t₁⟩ := exists_layer_over_open_part (p := p) x _ continuous_subtype_val Subtype.val_injective R hR
  obtain ⟨μ, o, -⟩ := exists_secondHomology_character x₁ p2 g3 p1
  obtain ⟨Q, E', _, _, _, _, _, _, X, r, φ, -, rc, φc, -, fj, fp, sp, tx, -, fac⟩ := proP_quotient_surface_extension x₁ g3 p1 o (t₁ tq)
  obtain ⟨c, hc, wg⟩ := exists_conj_action_on_kernel₂ t3 p2 X sp tx ι
  obtain ⟨m, mm, e⟩ := fac (fun u => (f u).toAdd) ⟨cf, map_mul f, nofun⟩
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] fun y : O => (⟨r y, trivial⟩ : (⊤ : OpenSubgroup Q))) (wg ⊤ (.mk' (fun u => ofAdd (m u)) mm.2.1) mm.1)
  rw [Submodule.map_span] at this
  refine (congrArg (· ∈ _) (funext e)).mpr (Submodule.span_mono ?_ this)
  rintro _ ⟨ψ, ⟨c1, c2, n, n1, ev⟩, rfl⟩
  refine ⟨c1.comp (rc.subtype_mk _), fun u v => (congrArg ψ (Subtype.ext (map_mul r u v))).trans (c2 ⟨_, trivial⟩ ⟨_, trivial⟩), n, n1, ?_⟩
  filter_upwards [continuous_subtype_val.continuousAt ((R.isOpen.isOpenMap_subtype_val.prodMap IsOpenMap.id).image_mem_nhds (x := (1, 1))
    (((φc.prodMap (continuous_id (X := padicAbsGaloisGroup p))).tendsto' (1, 1) 1 (Prod.ext φ.map_one rfl)).eventually ev))] with ζ ⟨y, ey, s⟩ _ u v h
  have s1 : y.1.1 = ζ.1.1 := congrArg (·.1) s
  rw [← show y.2 = ζ.1.2 from congrArg (·.2) s]
  refine ey (fun t => (congrArg ι ((DFunLike.congr_fun (fp y.1) t).trans (u₁ ..))).trans ((s ▸ hN.le ζ.2 :) t)) ⟨r u, trivial⟩ ⟨r v, trivial⟩ (X.inj (Eq.trans ?_ (hc _ _).symm))
  change X.j (r v) = φ y.1 * X.j (r u) * (φ y.1)⁻¹
  rw [← fj, ← fj, ← map_inv, ← map_mul, ← map_mul]
  exact congrArg φ (Subtype.ext (by simp [h₁, s1, ← hk, ← h]))
end ProPGrothendieck.MonodromyTensorLemmas.E.B
