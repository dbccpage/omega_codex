import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.InducedLimitForms
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.Tr
open Filter Topology IsLocalRing Main.LayerFamilies
open Z (Form)
open DworkFamily.St (Gal)
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B)

theorem twist_triv {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {π : Form} (one : π.IsPadicAvatar B.ι 1) (le : π.G ≤ B.E) {χ k} (h : HasWt B π.G χ k) :
    (twist B π χ).G = π.G ∧ (twist B π χ).IsPadicAvatar B.ι χ ∧ ∀ g, (twist B π χ).wt g = {k g} := by
  have t := isTwist_twist le h
  have a : (twist B π χ).IsPadicAvatar B.ι χ := ⟨(twist_N le h).trans one.rank, t.field ▸ h.isChar, by
    rw [t.field]; filter_upwards [t.frob, one.frob] with v a b φ f; simp [a φ f, b φ f]⟩
  choose l hl using fun g => Finset.card_eq_one.1 ((Z.PartialLFunctionIdentity.card_wt _ g).trans a.rank)
  exact ⟨t.field, a, h.unique le ⟨_, t.field, a, hl⟩ ▸ hl⟩

theorem induced_of {p : ℕ} [Fact p.Prime] {D : Setting p} [IsIso D.B] (C) {H : Subgroup GQ} (mem : ∀ g, g ∈ RotationKernelField D ↔ toAbsoluteGalois p g ∈ H) {α k}
    (h : HasWt D.B H α k) (top : ∀ g, |k g| ≤ D.basic.top) (χ : Cl (RotationKernelField D).toSubgroup (pPlaces p) →* ℂ_[p]) (e : ∀ g, χ (toCl _ _ g) = α (toAbsoluteGalois p g))
    {π : ℕ → Form} (ind : ∀ᶠ m in NatHyperfilter, ∀ a : Form, a.G = H → a.IsPadicAvatar D.B.ι α → (∀ g, a.wt g = {k g}) → (π m).IsInd a) :
    Induced D C π fun g => algebraMap _ _ (χ g) := by
  have l := isLim_triv D.B (RotationKernelField D) C
  have o : IsOpen (H : Set GQ) := h.elim fun a h => h.1 ▸ a.isOpen
  have eG := Z.IsFieldSeq.unique (L := RotationKernelField D) (G := fun _ => H) (fun s => (mem _).trans (Z.toGQ_ofSeq_mem_iff_eventually ⟨H, o⟩ s)) l.field
  have : CompactSpace (RotationKernelField D).toSubgroup := isCompact_iff_compactSpace.1 (RotationKernelField D).isClosed.isCompact
  have cont : Continuous χ := (IsQuotientMap.of_surjective_continuous (toCl_surjective _ _) (toCl _ _).continuous).continuous_iff.2 <|
    (h.isChar.cont.comp_continuous ((toAbsoluteGalois p).continuous.comp continuous_subtype_val) fun g => (mem _).1 g.2).congr fun g => (e g).symm
  refine ⟨⟨χ.toHomUnits, .of_coeHom_comp cont⟩, _, k, fun _ => rfl, h.isLift ((eG.and l.basic).exists.elim fun _ b => b.1 ▸ b.2.le_E)
    fun g => ⟨(mem _).1 g.2, by rw [tw, one_mul]; exact (e g).symm⟩, top, ?_⟩
  filter_upwards [ind, eG, l.basic] with m ind eG b
  obtain ⟨f, a, w⟩ := twist_triv (isPadicAvatar_triv D.B (RotationKernelField D) C m) b.le_E (eG ▸ h)
  exact ind _ (f.trans eG) a w

variable (hF : Main.FamilyTheorems) (hM : AuxiliaryFamilyStatements) (inf : Arch) (form : ArtinGalois.Fam.DescentsToralLevelZero)
include hM

include hF inf form in
theorem axis_pt [IsIso M.setting.B] (f : Iwasawa M.Y.O M.S.W →+* PadicHodge.Qp J.p) (hO : ∀ o, f (algebraMap _ _ o) = (M.eO o).1) {n : ℕ}
    (pw : ∀ g, f (Iwasawa.of _ g) ^ J.p ^ n = 1) {C : Coef J.p} (mem : ∀ a, f a ∈ C.O) (y : G.fam.HeckeRingScalarExtension →+* Ultra ℂ_[J.p])
    (yT : ∀ t, y (G.fam.toW t) = algebraMap ℂ_[J.p] _ (f (M.Y.axis (M.e.symm t)))) (yW : ∀ w, y (CompletedScalarExtension.cst G w) = w.1) (C₀)
    (ψ : Cl (RotationKernelField M.setting).toSubgroup (pPlaces J.p) →* (Iwasawa M.Y.O M.S.W)ˣ) (eψ : ∀ g, ψ (toCl _ _ g) = M.Y.ind ⟨g.1, g.2.1⟩ 0 0) :
    y ∈ M.X.pts ∧ IsLim M.setting.B M.setting.basic M.setting.K (M.X.π y) M.X.S₀ C ∧
      Induced M.setting C₀ (M.X.π y) fun g => algebraMap ℂ_[J.p] _ (f (ψ g)) := by
  obtain ⟨η, e, ev, hη, eα, ind⟩ := model_axis M.toMain f hO n pw
  have fin : IsOfFinOrder η := isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos (J.p ^ n), MonoidHom.ext hη⟩
  obtain ⟨φ, hφ, -⟩ := hF.f10_4 J G.D G.A η G.seed.1.1 G.seed.1.2 G.seed.2.1 fin
  obtain ⟨hy, like⟩ := like_axis M hM fin ev hφ (y := y) ⟨fun t => (yT t).trans (congrArg (ArtinGalois.Fam.cstQ J.p) (eα t).symm), yW⟩
  have wt := eventually_wt_eq_weights_of_isPushedForward hM inf M.fake hy
  have fld := M.X.field y hy
  have unr := M.X.unr y hy
  refine ⟨hy, ?_⟩
  clear hy yT yW eα ev
  generalize M.X.π y = π at like wt fld unr ⊢
  have gr : ∀ {π}, Like φ π → π.G = Gal G.D.K ∧ π.N = J.p := by rintro _ ⟨_, ⟨_, _, _, _, _, _, rfl⟩, -⟩; exact ⟨rfl, rfl⟩
  have up : ∀ g ∈ Gal G.D.K, ∃ x : M.S.GK, toAbsoluteGalois J.p x = g := fun g h => ⟨⟨ofAbsGaloisRat J.p g, (M.fits.K _).2 (by rwa [toAbsGaloisRat_ofAbsGaloisRat])⟩, toAbsGaloisRat_ofAbsGaloisRat ..⟩
  refine ⟨⟨fld, ?_, M.X.level, unr, fun v nm => ?_, ⟨n, like.mono fun _ => axis_toral hM fin hφ form hη⟩, pro_p hM ‹_› hφ.1 hφ.2.1.1 like⟩, ?_⟩
  · filter_upwards [like, wt] with m l w
    refine ⟨(gr l).1.trans_le fun g h => ?_, (gr l).1.trans_le fun g h => ?_, (gr l).2.trans M.setting.N_eq.symm, w ▸ weights_eq⟩ <;>
      obtain ⟨x, rfl⟩ := up g h
    exacts [M.X.le_E _ x.2, M.kF_le (M.S.K_le_kF x.2)]
  · obtain ⟨U, s⟩ := fld.exists_setSeq M.X.level.1
    filter_upwards [like, (s.not_mem v).1 nm, isLev_seq M.X.level fld s] with m l nm lv
    refine axis_rat hM fin hφ M.base l (fun g h k => ?_) (mt (lv.2 _) nm)
    obtain ⟨x, rfl⟩ := up g h
    exact (ind x).trans (if_pos k) ▸ mem _
  obtain ⟨α, αG, av, ew, -⟩ := exists_avatar_with_weights (G' := G) B.toZ hη le_rfl
  choose k hk using fun g => Finset.card_eq_one.1 ((Z.PartialLFunctionIdentity.card_wt _ g).trans av.rank)
  simp only [hk] at ew
  refine induced_of (D := M.setting) C₀ (mem_rotationKernelField M) ⟨α, αG, av, hk⟩ (fun g => abs_le_top ((ew g _).2 ⟨1, one_mem _, by simp⟩))
    (((algebraMap _ ℂ_[J.p]).comp f).toMonoidHom.comp ((Units.coeHom _).comp ψ))
    (fun g => congrArg (algebraMap _ ℂ_[J.p]) ((congrArg f (eψ g)).trans ((ind _).trans (if_pos (toAbsoluteGalois_mem_grpM M g))))) ?_
  filter_upwards [like, wt] with m l w a aG av aw
  have sub : a.G ≤ (π m).G := by rw [aG, (gr l).1]; exact fun _ h => (Main.LayerFamilies.mem_sup.1 h).1
  refine ⟨sub, ind_frob (Bz := B.toZ) sub av (t := G.A.t) ?_ ?_ ?_ ?_, ?_⟩ <;> simp only [aG, (gr l).1, w, aw]
  · exact G.A.cos.1
  · exact G.A.cos.2.1
  · exact G.A.cos.2.2
  · filter_upwards [hasLog_baseChange (G' := G) hM M.fits M.base le_rfl hη fin hφ (M.Y.ind.map f) ind] with v ⟨r, hr, h⟩
    have d0 : Z.resDeg (Gal G.D.K) v / Z.resDeg (Gal G.D.K) v ≠ 0 := deg_ne (ovDeg le_rfl v)
    simp only [Nat.div_self (Nat.pos_of_ne_zero (Nat.div_ne_zero_iff.1 d0).1), pow_one, Multiset.map_id'] at h
    rwa [Form.H, l.euler hM (satAt hφ.1 hφ.2.1.1 hr)]
  · exact ew

end ArtinSoluble.L.Fam.Tr
