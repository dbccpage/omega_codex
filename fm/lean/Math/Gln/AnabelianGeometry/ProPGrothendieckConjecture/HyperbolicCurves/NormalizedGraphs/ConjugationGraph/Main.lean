import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.ConjugationGraph.Units
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
omit [IsTopologicalGroup Q] in
theorem continuous_mulAut_inv₂ {z : MulAut Q} (c : Continuous z) : Continuous ⇑z⁻¹ := c.continuous_symm_of_equiv_compact_to_t2 (f := z.toEquiv)
omit [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
theorem normal_range_conj : (MulAut.conj.range : Subgroup (MulAut Q)).Normal := ⟨by
  rintro _ ⟨q, rfl⟩ g
  exact ⟨g q, MulEquiv.ext fun x => by simp⟩⟩
variable [TotallyDisconnectedSpace Q]
theorem exists_mem_conj_eq_of_nearly_central (U : OpenSubgroup Q) : ∃ N : OpenSubgroup Q, ∀ q, (∀ x, x⁻¹ * (q * x * q⁻¹) ∈ N) → ∃ u ∈ U, MulAut.conj u = MulAut.conj q := by
  have o : IsOpen ((U : Set Q) * (Subgroup.center Q : Set Q)) := U.isOpen.mul_right
  obtain ⟨N, hN⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed (o.isClosed_compl.isCompact) (fun N : OpenSubgroup Q => ⋂ x, {q | x⁻¹ * (q * x * q⁻¹) ∈ N})
    (fun N => isClosed_iInter fun x => N.isClosed.preimage (by fun_prop)) (Set.eq_empty_of_forall_notMem fun q ⟨a, b⟩ => a ⟨1, U.one_mem, q, Subgroup.mem_center_iff.2 fun x => by
      by_contra n
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := x⁻¹ * (q * x * q⁻¹)))
        fun e => n (by rw [eq_comm, ← mul_inv_eq_iff_eq_mul, ← inv_mul_eq_one, eq_comm]; exact inv_eq_one.1 (by simpa [mul_assoc] using e.symm) |>.symm)
      exact hN (Set.mem_iInter.1 (Set.mem_iInter.1 b N.toOpenSubgroup) x) rfl, one_mul q⟩)
    fun N N' => ⟨N ⊓ N', Set.iInter_mono fun _ _ h => h.1, Set.iInter_mono fun _ _ h => h.2⟩
  refine ⟨N, fun q h => ?_⟩
  obtain ⟨u, m, c, hc, rfl⟩ : q ∈ (U : Set Q) * (Subgroup.center Q : Set Q) := by_contra fun n => (Set.eq_empty_iff_forall_notMem.1 hN q) ⟨n, Set.mem_iInter.2 h⟩
  refine ⟨u, m, MulEquiv.ext fun x => ?_⟩
  simp only [MulAut.conj_apply, mul_inv_rev]
  rw [mul_assoc u c, ← Subgroup.mem_center_iff.1 hc x]
  group
theorem pa_graph_conj_of_nearly_normalised (hp : p ≠ 2) (ga : GaloisActionAndLayers) {A : Cu X Q} (tg : A.IsProPGroupOfCurve₂) {N : Subgroup (MulAut Q)} {z : MulAut Q} (cN : ∀ n ∈ N, Continuous n) (cz : Continuous z)
    (cm : ∀ n ∈ N, z * n * z⁻¹ * n⁻¹ ∈ MulAut.conj.range) (nm : HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ n ∈ N, κ * n * κ⁻¹ ∈ N) :
    A.IsIntertwinedPairGroup A z.toMonoidHom (N.map ((MonoidHom.id _).prod (MulAut.conj z).toMonoidHom)) := by
  obtain ⟨-, uq, g, -⟩ := ga p X hp Q A tg
  refine ⟨cz, ?_, fun U => ?_⟩
  · rintro _ ⟨n, m, rfl⟩
    exact ⟨cN n m, (cz.comp (cN n m)).comp (continuous_mulAut_inv₂ cz), fun u => by simp⟩
  obtain ⟨W, hW⟩ := exists_mem_conj_eq_of_nearly_central U
  obtain ⟨O, le, ch⟩ := (g W).2.1
  let T : Subgroup (MulAut Q) :=
    { carrier := {α | ∀ x, x⁻¹ * α x ∈ O}
      one_mem' := fun x => by simp [O.one_mem]
      mul_mem' := fun {a b} h k x => by simpa [mul_assoc] using mul_mem (k x) (h (b x))
      inv_mem' := fun {a} h x => by simpa using inv_mem (h (a⁻¹ x)) }
  have cj : ∀ b : MulAut Q, Continuous b → ∀ a ∈ T, b * a * b⁻¹ ∈ T := fun b c a h x => by simpa using (ch b c _).2 (h (b⁻¹ x))
  refine nearOne_mono (nearOne_and nm (g O).1) fun s ⟨n1, κ, gκ, t⟩ κ₁ κ₂ g1 g2 => ?_
  obtain rfl := uq s _ _ gκ g1
  obtain rfl := uq s _ _ gκ g2
  rintro _ ⟨n, m, rfl⟩
  have i := normal_range_conj (Q := Q)
  obtain ⟨q, e⟩ := mul_mem (cm _ (n1 κ gκ n m)) (i.conj_mem _ (inv_mem (cm n m)) κ)
  have c1 : Continuous ⇑(z * n) := cz.comp (cN n m)
  have c2 : Continuous ⇑(z * n * z⁻¹) := c1.comp (continuous_mulAut_inv₂ cz)
  have tq : MulAut.conj q ∈ T := by
    convert mul_mem (mul_mem (mul_mem (cj z cz κ t) (cj _ c1 _ (inv_mem t))) (cj _ c2 κ t)) (inv_mem (show κ ∈ T from t)) using 1
    rw [e]; group
  obtain ⟨v, mv, ev⟩ := hW q fun x => le (tq x)
  refine ⟨v, mv, κ * n * κ⁻¹, n1 κ gκ n m, Prod.ext rfl ?_⟩
  show z * (κ * n * κ⁻¹) * z⁻¹ = _ * (κ * (z * n * z⁻¹) * κ⁻¹)
  rw [ev, e]; group
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem conjugation_graph_of_lemmas (hQ : CharactersCocyclesFromValues ∧ FreeLineConnected ∧ RestrictionCompositionFormRules ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (ubp : UB') : NZg := by
  obtain ⟨-, -, co, rp, ga⟩ := hQ
  intro p _ Ω Q _ _ _ _ _ _ _ _ _ M C h N z S hp G na cN iN cz cm nm hy inf
  have := G.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), G.1.2.1, trdeg_eq_zero (R := M), add_zero]
  let X : ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ζ, ep := hζ }
  obtain ⟨_, _, t, B, π, mp, i⟩ := rp p X hp M C Q h G
  obtain ⟨J, a, -, b⟩ := (co p X hp t B _ Q π mp ⊤).1
  obtain rfl : J = X.PointwiseFixingSubgroup M := Subgroup.ext fun s => (a s).trans (and_iff_left trivial)
  let A : Cu X Q := ⟨t, B, _, π, mp⟩
  have tg : A.IsProPGroupOfCurve₂ := ⟨M, C, h, G, rfl, i⟩
  have pi := mem_J_and_proj_eq (A := A) rfl i
  have nm' : HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ n ∈ N, κ * n * κ⁻¹ ∈ N := ⟨S, S.finite_toSet, fun s m κ g => nm s κ (mem_Fx_iff_forall_apply_eq.1 m) fun u => by
    obtain ⟨a, -, c⟩ := g.2 _ (pi u).1
    obtain ⟨v, e⟩ := exists_galois_elem_eq_of_mem_J (A := A) i a
    rw [e, (pi v).2, (pi u).2] at c
    exact ⟨v, fun x => (AlgEquiv.congr_fun e (s x)).symm.trans (congrArg (fun y => s (u.1 y)) (s.symm_apply_apply x)), c⟩⟩
  have ni := normal_range_conj (Q := Q)
  have iv : ∀ z : MulAut Q, (∀ n ∈ N, z * n * z⁻¹ * n⁻¹ ∈ MulAut.conj.range) → ∀ n ∈ N, z⁻¹ * n * z⁻¹⁻¹ * n⁻¹ ∈ MulAut.conj.range := fun z c n m => by
    convert ni.conj_mem _ (inv_mem (c n m)) z⁻¹ using 1
    group
  have core : ∀ z : MulAut Q, Continuous z → (∀ n ∈ N, z * n * z⁻¹ * n⁻¹ ∈ MulAut.conj.range) → ∃ θ : Ω ≃ₐ[Qb p] Ω, CarriesHomTo θ (z ∘ h) h := fun z cz cm => by
    let A₁ : Cu X Q := ⟨t, B, _, z ∘ π, b Q z cz.continuousOn fun a _ b _ => map_mul z a b⟩
    have c1 : A₁.IsComposedWith A z.toMonoidHom := ⟨rfl, rfl, rfl, rfl⟩
    have n1 : A₁.CurveMapAuxCondition := by
      obtain ⟨x, y, n⟩ := na
      obtain ⟨x, rfl⟩ := G.2.2.1 x
      obtain ⟨y, rfl⟩ := G.2.2.1 y
      refine ⟨_, (pi x).1, _, (pi y).1, fun e => n (z.injective ?_)⟩
      rw [map_mul, map_mul, ← (pi x).2, ← (pi y).2]
      exact e
    have pa := pa_graph_conj_of_nearly_normalised hp ga tg cN cz cm nm'
    have ix : MulAut.conj.range.relIndex ((N.map ((MonoidHom.id _).prod (MulAut.conj z).toMonoidHom)).map (MonoidHom.snd _ _)) = 0 := by
      refine Subgroup.relIndex_eq_zero_of_le_right (fun n m => ⟨_, ⟨z⁻¹ * n * z⁻¹⁻¹, ?_, rfl⟩, by simp [mul_assoc]⟩) inf
      simpa using mul_mem (iN (iv z cm n m)) m
    obtain ⟨θ, hθ⟩ : ∃ θ, A₁.Im A θ := by
      rcases hy with ⟨n0, u⟩ | ⟨n0, c⟩ | n0
      · exact n0 p X hp Q A Q A A₁ _ tg tg c1 cz n1 (exists_unit_off_cusps_of_ut hp G rfl i u) _ pa ix
      · exact n0 p X hp Q A Q A A₁ _ tg tg c1 cz n1 (exists_cusp_of_nu_ne G rfl i c) _ pa ix
      · exact n0 p X hp Q A Q A A₁ _ tg tg c1 cz n1 trivial _ pa ix
    refine ⟨θ, fun u => ?_⟩
    obtain ⟨s, m, e, f⟩ := hθ _ (pi u).1
    obtain ⟨v, rfl⟩ := exists_galois_elem_eq_of_mem_J (A := A) i m
    exact ⟨v, e, (pi v).2.symm.trans (f.trans (congrArg z (pi u).2))⟩
  have mem : ∀ (θ : Ω ≃ₐ[Qb p] Ω) (f : ProPGrothendieck.Ge M → Q), CarriesHomTo θ f h → ∀ x ∈ M, θ x ∈ M := fun θ f c x m => by
    have := isGalois_of_isAlgClosed_of_charZero M
    obtain ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) (θ x)).2 fun g => by
      obtain ⟨u, e⟩ := exists_geometric_element_eq_ringEquiv (X' := X) (M := M) g.toRingEquiv fun z m => g.commutes ⟨z, m⟩
      obtain ⟨v, o, -⟩ := c u
      exact (e _).symm.trans ((o x).trans (congrArg θ (v.1.commutes ⟨x, m⟩)))
    exact e ▸ y.2
  obtain ⟨θ, c⟩ := core z cz cm
  obtain ⟨θ', c'⟩ := core z⁻¹ (continuous_mulAut_inv₂ cz) (iv z cm)
  have one := ubp p (Qb p) Ω Q M C h hp ⟨RingHom.id _⟩ G na M h (θ'.trans θ) .refl G.1.1 (fun u => by
    obtain ⟨v, e, f⟩ := c u
    obtain ⟨w, e', f'⟩ := c' v
    exact ⟨w, fun x => (e _).trans (congrArg θ (e' x)), by simp [f', f]⟩) fun u => ⟨u, fun _ => rfl, rfl⟩
  refine ⟨θ, fun x => ⟨fun m => ?_, mem θ _ c x⟩, fun u u' e => ?_⟩
  · exact θ.injective (one (θ x) fun u _ => u.1.commutes ⟨_, m⟩) ▸ mem θ' _ c' _ m
  · obtain ⟨v, o, f⟩ := c u
    rw [show u' = v from Subtype.ext (AlgEquiv.ext fun x => θ.injective ((e x).symm.trans (o x))), f]
    rfl
end ProPGrothendieck.HyperbolicCurves
