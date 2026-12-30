import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CocompactLattices.SingleCosetForms
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Lift
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
open NumberField AutomorphicComparison UnitaryBaseChange UnitaryBaseChange.UClSd UnitaryBaseChange.AdelicMatching
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open scoped Classical
namespace ArtinSoluble.X.A12.NonemptyTowers
section
variable {G L : Type} [Group G] [Group L] {ρ σ : Rp L} {H : Subgroup L} {θ : L → ℂ}

def Eig (ρ : Rp L) (H : Subgroup L) (θ : L → ℂ) : Prop := ∃ y ≠ 0, ∀ h ∈ H, ρ.π h y = θ h • y

theorem Eig.iso : Eig ρ H θ → AutomorphicRepresentationsGL.IsIsomorphicRep ρ σ → Eig σ H θ :=
  fun ⟨y, y0, e⟩ ⟨f, hf⟩ => ⟨f y, by simpa, fun h m => by rw [← hf, e h m, map_smul]⟩

theorem Eig.fixes (h : Eig ρ H 1) : AutomorphicRepresentationsGL.Fixes ρ H := by simpa [Eig, AutomorphicRepresentationsGL.Fixes] using h

theorem eig_of [TopologicalSpace G] [TopologicalSpace L] {i : L →* G} {p} (s : LocA.Spl i p) {M : Rp G} {N} (hN : IsIrreducibleSubrepresentation M N)
    (o : LocA.OccursAlong i M N ρ) {y} (m : y ∈ N) (y0 : y ≠ 0) (e : ∀ h ∈ H, M.π (i h) y = θ h • y) : Eig ρ H θ := by
  obtain ⟨-, irr, j, j0, jN, hj⟩ := o
  let J (b : p.ker) := M.π b ∘ₗ j
  have hJ b a x : M.π (i a) (J b x) = J b (ρ.π a x) := by
    simp only [J, LinearMap.comp_apply, hj, ← Module.End.mul_apply, ← map_mul, s.comm a b b.2]
  have sup : ⨆ b, (J b).range = N := by
    refine (hN.2.2 _ (iSup_le fun b => by rintro _ ⟨x, rfl⟩; exact hN.2.1 _ _ (jN x)) fun g => ?_).resolve_left fun h =>
      j0 (by simpa [J, Module.End.one_eq_id] using LinearMap.range_eq_bot.1 (iSup_eq_bot.1 h 1))
    refine (iSup_le fun b => ?_ : ⨆ b, (J b).range ≤ (⨆ b, (J b).range).comap (M.π g))
    rintro _ ⟨x, rfl⟩
    refine Submodule.mem_iSup_of_mem (⟨g * b * (i (p (g * b)))⁻¹, by rw [MonoidHom.mem_ker, map_mul_inv, s.pj, mul_inv_cancel]⟩ : p.ker) ⟨ρ.π (p (g * b)) x, ?_⟩
    simp only [J, LinearMap.comp_apply, hj, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
  obtain ⟨t, m'⟩ := Submodule.mem_iSup_iff_exists_finset.1 (sup.ge m)
  clear m
  induction t using Finset.induction with
  | empty => simp [y0] at m'
  | insert b t _ ih =>
    rw [Finset.iSup_insert] at m'
    have st a : ⨆ b ∈ t, (J b).range ≤ (⨆ b ∈ t, (J b).range).comap (M.π (i a)) := iSup₂_le fun b hb => by
      rintro _ ⟨x, rfl⟩; exact le_biSup (fun b => (J b).range) hb ⟨_, (hJ b a x).symm⟩
    generalize ⨆ b ∈ t, (J b).range = W at m' st ih
    obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 m'
    by_cases hx : J b x ∈ W
    · exact ih (add_mem hx hw)
    have bot := (irr.2 (W.comap (J b)) fun a x h => by rw [Submodule.mem_comap, ← hJ]; exact st a h).resolve_right fun h => hx (h.ge trivial)
    refine ⟨x, fun z => hx (by simp [z]), fun a ha => sub_eq_zero.1 (bot.le ?_)⟩
    have := e a ha
    rw [map_add, hJ, ← eq_sub_iff_add_eq] at this
    rw [Submodule.mem_comap, map_sub, map_smul, this, smul_add, sub_right_comm, add_sub_cancel_left]
    exact sub_mem (W.smul_mem _ hw) (st a hw)

theorem exists_proj [TopologicalSpace G] {M : Rp G} (ss : UnitaryDescentAscent.IsSemisimpleRepresentation₂ M) {y : M.Y} (y0 : y ≠ 0) :
    ∃ N, IsIrreducibleSubrepresentation M N ∧ ∃ z ∈ N, z ≠ 0 ∧ ∀ g (c : ℂ), M.π g y = c • y → M.π g z = c • z := by
  let P := Submodule.span ℂ (Set.range (M.π · y))
  obtain ⟨N, le, hN⟩ := ss.2 P (fun g => (Submodule.span_le (p := P.comap (M.π g))).2
    (Set.range_subset_iff.2 fun x => Submodule.subset_span ⟨g * x, by simp⟩)) fun e => y0 (e.le (Submodule.subset_span ⟨1, by simp⟩))
  obtain ⟨p, e, m, id⟩ := ss.1 N hN.2.1
  refine ⟨N, hN, _, m y, fun z => hN.1 (eq_bot_iff.2 fun x hx => (id x hx).symm.trans ?_), fun g c h => by rw [← e, h, map_smul]⟩
  exact (Submodule.span_le (p := p.ker)).2 (Set.range_subset_iff.2 fun g => (e g y).trans (by rw [z, map_zero])) (le hx)
end

section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} (Z : Fr E n 𝔅) {w : Pl E} {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)}

theorem lj (w) : IsLevelMaximalAtPair Z (w := w) Z.K := by constructor <;> simp [Z.K_open]

theorem sX_mem_U0 (hc : cP w ≠ w) (hw) {k} (h : k ∈ SymplecticTransfer.IntegralGLSubgroup w _) : (sX Z hc hw k).1 ∈ U0 Z.K := mem_U0.2 fun u => by
  have : prW w (sX Z hc hw k).1 ∈ Z.K w := (Z.K_spl w hw _).2 (Set.mem_of_eq_of_mem (xG_sX_eq_self Z hc hw k) h)
  obtain rfl | a := eq_or_ne u w
  · exact this
  obtain rfl | b := eq_or_ne u (cP w)
  · rw [← LocB.uni_inv (sX Z hc hw k).2]; exact Z.K_star _ _ (by rw [map_inv]; exact inv_mem this)
  · rw [component_splitSection_of_ne Z hc hw k a b]; exact one_mem _

theorem image_mem_of_not_split {v} (hv : ¬ UnitaryLift.Split v) {k} (h : k ∈ UnitaryLift.OddUnitaryIntegralPoints n v) : (InertHeckeOperators.iG Z hv k).1 ∈ U0 Z.K := mem_U0.2 fun u => by
  rw [InertHeckeOperators.coe_iG_eq_iH_inG]
  by_cases m : u ∈ v.1
  · refine (Z.K_spl u (Z.nS hv u m) _).2 (Set.mem_of_eq_of_mem
      ((gl_prW_eq_ev_pr Z (Z.nS hv) ⟨u, m⟩ _).trans (congrArg _ (InertHeckeOperators.prI_iH_eq_self Z hv (inG k)))) ?_)
    refine Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 ((AdelicMatching.integralLevelSubgroup_eq_iInf v).le (x := inG k) ?_) ⟨u, m⟩)
    exact (UnitaryBaseChange.CocompactLatticeForms.mem_spherical_iff_inclusion_mem_integral hv k).1 h
  · rw [InertHeckeOperators.prW_iH_eq_one Z hv _ m]; exact one_mem _

theorem poincare (hs : ∀ i p, A.sg i p = 1) (sn : BoundedRationalElements A) {l : AlgebraicWeight A} {ι} (af : IsAlgebraicAutomorphicSpace l M ι) (U : Subgroup (FiniteAdelicUnitaryGroup₃ E 𝔅))
    (op : IsOpen (U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅))) {Q} (cp : IsCompact Q) (le : ∀ u ∈ U, u.1 ∈ Q) (neat : ∀ γ, rationalUnitaryInclusion γ ∈ U → γ = 1) (θ : FiniteAdelicUnitaryGroup₃ E 𝔅 → ℂ)
    (one : θ 1 = 1) (mul : ∀ g ∈ U, ∀ h ∈ U, θ (g * h) = θ g * θ h) (sm : ∀ᶠ g in nhds 1, θ g = 1) : Eig M U θ := by
  let F (g : FiniteAdelicUnitaryGroup₃ E 𝔅) : (∀ i, Fin (l.d i)) → ℂ := if g ∈ U then fun _ => θ g else 0
  have fs : PointwiseFiniteTranslates (rationalUnitaryInclusion (E := E)) F := fun g => (fin_rat hs sn (cp.image (continuous_mul_const g.1⁻¹))).subset fun γ h =>
    ⟨_, le _ (ite_ne_right_iff.1 h).1, mul_inv_cancel_right _ _⟩
  have eig (u) (hu : u ∈ U) g : pc rationalUnitaryInclusion l.ρ F (g * u) = θ u • pc rationalUnitaryInclusion l.ρ F g := by
    rw [← poincare_series_right_translate, show (fun x => F (x * u)) = θ u • F from ?_, poincareSeries_smul _ fs, Pi.smul_apply]
    ext x i
    by_cases h : x ∈ U
    · simp [F, mul_mem h hu, h, mul x h u hu, mul_comm]
    · simp [F, mul_mem_cancel_right hu, h]
  let S : Subgroup (FiniteAdelicUnitaryGroup₃ E 𝔅) :=
    { carrier := {u | ∀ g, pc rationalUnitaryInclusion l.ρ F (g * u) = pc rationalUnitaryInclusion l.ρ F g}
      one_mem' g := by rw [mul_one]
      mul_mem' a b g := by rw [← mul_assoc, b, a]
      inv_mem' a g := by rw [← a, inv_mul_cancel_right] }
  obtain ⟨y, e⟩ := (af.2.1 (pc rationalUnitaryInclusion l.ρ F)).2 ⟨poincare_series_left_mul fs, S, S.isOpen_of_mem_nhds (g := 1)
    ((sm.and (op.mem_nhds U.one_mem)).mono fun u h g => by rw [eig u h.2, h.1, one_smul]), fun _ h => h⟩
  refine ⟨y, fun z => ?_, fun u hu => af.1 (funext fun g => by rw [af.2.2, map_smul, e]; exact eig u hu g)⟩
  have := congrFun₂ e 1 fun i => (Function.ne_iff.1 (l.hw i).2.2.choose_spec.1).choose
  rw [poincareSeries_apply_one fun γ h => if_neg (mt (neat γ) h)] at this
  simp [z, F, one] at this

theorem eig_split (hc : cP w ≠ w) {hw σ N H θ} (hN : IsIrreducibleSubrepresentation M N) (o : IsSplitLocalComponent₂ M N w (Z.pull hw σ)) {y} (m : y ∈ N) (y0 : y ≠ 0)
    (e : ∀ h ∈ H, M.π (sX Z hc hw h) y = θ h • y) : Eig σ H θ := by
  obtain ⟨x, x0, k⟩ := eig_of (H := H.comap (Z.gl hw)) (θ := θ ∘ Z.gl hw) (LocB.localSplitting_unitary_split Z hc) hN ((LocB.localComponent_unitary_iff_occurs Z M N hc _).1 o) m y0 fun h m => by
    have := e (gH Z hw h) m
    rwa [sX_eq_jG_symm, ContinuousMulEquiv.symm_apply_apply] at this
  exact ⟨x, x0, (gH Z hw).surjective.forall.2 k⟩

theorem good_toL (hw) {N ρ} (h : IsSplitLocalComponent₂ M N w ρ) : (toL Z hw ρ).Good :=
  ⟨fun y => (h.1 y).preimage (gH Z hw).symm.continuous, h.2.1.1, fun W st => h.2.1.2 W ((gH Z hw).symm.surjective.forall.2 st)⟩

theorem sph_of {a N π} (R : IsBaseChangeOfConstituent Z a M N π) (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N) {y} (m : y ∈ N) (y0 : y ≠ 0)
    (e : ∀ g : FiniteAdelicUnitaryGroup₃ E 𝔅, g.1 ∈ U0 Z.K → prW w g.1 = 1 → M.π g y = (1 : ℂ) • y) {v} (hv : v ∉ Z.SB) (a : v ≠ w) (b : v ≠ cP w)
    (hc : cP w ≠ w) : (π.loc v).Sph := by
  by_cases c : cP v = v
  · obtain ⟨V, mem⟩ : ∃ V : UnitaryLift.V E, v ∈ V.1 := ⟨⟨_, v, rfl⟩, by simp⟩
    have i : ¬ UnitaryLift.Split V := fun h => h ⟨v, mem⟩ c
    have eq : (UnitaryLift.chosenPlaceAbove₂ V).1 = v := congrArg Subtype.val (UnitaryBaseChange.UnitaryLiftFromAscent.eq_chosenPlaceAbove_of_not_split i ⟨v, mem⟩).symm
    obtain ⟨σ, o, -⟩ := (LocA.occ (M := M) (N := N) hN (LocC.localSplitting_unitary_inert Z i) hM).1
    obtain ⟨z, -, h⟩ := R.unr _ i σ ((LocC.localComponent_inert_iff_occurs Z i M N σ).2 o)
      (eig_of (LocC.localSplitting_unitary_inert Z i) hN o m y0 fun k hk => e _ (image_mem_of_not_split Z i hk) (InertHeckeOperators.prW_iH_eq_one Z i _ (InertHeckeOperators.spl_not i hc))).fixes
    exact eq ▸ (h _ rfl).1
  · exact (eig_split Z c hN (R.split v hv c) m y0 fun k hk =>
      e _ (sX_mem_U0 Z c hv hk) (component_splitSection_of_ne Z c hv k a.symm fun h => b (by rw [h, LocB.conjPlace_conjPlace_eq_self]))).fixes
end

theorem exists_cusp (h : ClozelConjugateForm.Hy) {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] (hE : UnitaryLift.Unr E) {n : ℕ} (hn : 1 ≤ n) {w : Pl E} (hc : cP w ≠ w)
    {a : EmbeddingWeights E n} (ha : ClozelConjugateForm.IsDominantConjugateSelfDualWeight a) : ∃ S : Set (GLv (Fin (2 * n + 1)) w), S.Finite ∧ 1 ∉ S ∧
    ∀ (H : Subgroup (GLv (Fin (2 * n + 1)) w)) (θ : GLv (Fin (2 * n + 1)) w → ℂ), IsOpen (SetLike.coe H) → H ≤ SymplecticTransfer.IntegralGLSubgroup w _ → (∀ g ∈ S, g ∉ H) →
      (∀ᶠ g in nhds 1, θ g = 1) → (∀ g ∈ H, ∀ h ∈ H, θ (g * h) = θ g * θ h) → (∀ ρ, Rp.Good ρ → Eig ρ H θ → AutomorphicRepresentationsGL.SC ρ) →
      ∃ π, UnitaryBaseChange.Coh a π ∧ Eig (π.loc w) H θ ∧ ∀ v ≠ w, v ≠ cP w → (π.loc v).Sph := by
  obtain ⟨𝔅, _, _, _, _, _, A, Z, q, hs⟩ := h.definiteFrameExists₂ E n hE hn
  have nS w : w ∉ Z.SB := by simp [q.SB]
  obtain ⟨l, rfl⟩ := ClozelConjugateForm.exists_algebraicWeight_of_goodW A ha
  obtain ⟨M, i, MH, I, m, s, a₀, af, hM, pk, idn⟩ := ClozelConjugateForm.dat (Z := Z) h hE hn q hs hc l
  obtain ⟨-, -, -, -, -, -, -, -, -, sn⟩ := h.inp.1 E 𝔅 (2 * n + 1) A (by omega)
  have cx := continuous_splitProjection Z hc (nS w)
  refine ⟨_ \ {1}, ((fin_rat hs sn (lj Z w).cpt).image fun γ => xG Z (nS w) (rationalUnitaryInclusion γ)).diff, fun h => h.2 rfl, fun H θ op le out sm mul sc => ?_⟩
  obtain ⟨y, y0, e⟩ := poincare hs sn af ((U0 Z.K).subgroupOf _ ⊓ H.comap (xG Z (nS w)))
    (((lj Z w).open.preimage continuous_subtype_val).inter (op.preimage cx)) (lj Z w).cpt (fun _ h => h.1)
    (fun γ h => component_rational_ne w (by
      rw [component_eq_symm_splitProjection Z (nS w), show xG Z (nS w) (rationalUnitaryInclusion γ) = 1 from by_contra fun ne => out _ ⟨⟨γ, h.1, rfl⟩, ne⟩ h.2, map_one]))
    (fun g => θ (xG Z (nS w) g)) (by rw [map_one, sm.self_of_nhds]) (fun g a k b => by rw [map_mul]; exact mul _ a.2 _ b.2)
    ((cx.tendsto' 1 1 (map_one _)).eventually sm)
  obtain ⟨N, hN, z, zN, z0, ez⟩ := exists_proj (UnitaryDescentAscent.ss Sf.locallyProfinite_finAdelicUnitary hM) y0
  have eig {σ} (o : IsSplitLocalComponent₂ M N w (Z.pull (nS w) σ)) : Eig σ H θ := eig_split Z hc hN o zN z0 fun k hk => ez _ _ (by
    simpa only [xG_sX_eq_self] using e (sX Z hc (nS w) k) ⟨sX_mem_U0 Z hc (nS w) (le hk), Subgroup.mem_comap.2 (by rwa [xG_sX_eq_self])⟩)
  obtain ⟨⟨ρ, hρ, -⟩, -⟩ := ((h.loc h.inp.1 E n 𝔅 A Z hE hn).1 M N hM hN).1 w hc
  have o : IsSplitLocalComponent₂ M N w (Z.pull (nS w) (toL Z (nS w) ρ)) := by rwa [pull_toL]
  obtain ⟨π, R⟩ := h.up h.inp E n 𝔅 A Z {w} l.a M MH I a₀ m s hE hn idn pk N hN (fun v hv => by
    obtain rfl := Finset.mem_singleton.1 hv; exact ⟨nS v, _, sc _ (good_toL Z _ hρ) (eig o), o⟩) (.inl q.SB)
  exact ⟨π, R.coh, eig (R.split w _ hc), fun v a b => sph_of Z R hM hN zN z0 (fun g m one => ez _ _ (by
    have one : xG Z (nS w) g = 1 := by rw [xG_eq_gH_prW, one, map_one]
    simpa only [one, sm.self_of_nhds] using e g ⟨m, Subgroup.mem_comap.2 (one ▸ H.one_mem)⟩)) (nS v) a b hc⟩

end ArtinSoluble.X.A12.NonemptyTowers
