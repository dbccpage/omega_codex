import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
noncomputable section
namespace ArtinSoluble.Z.PadicHeckeCharacter
open Filter Topology
open AutomorphicRepresentationsGL (Hecke)
open C.Zeta (pl grp emb)
open PadicHodge (Γ Qp epsL σC)
open P (padicLogarithm toPadicComplex₂)
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K] {B : Base p} {j : Qp p ≃+* ℂ}
  {η : Hecke K} {χ : GQ → ℂ_[p]} {ν μ : GQ → Qp p} {G : Subgroup GQ} {S : Set QPlace} {k l : GQ → ℤ}

def HasSenWeights (B : Base p) (ν : GQ → Qp p) (k : GQ → ℤ) : Prop := ∀ g, P.HasWt (fun s => padicLogarithm (ν (B.loc g s))) 1 (k g)

theorem open_grp : IsOpen (grp K : Set GQ) := K.fixingSubgroup_isOpen

variable (B) in
theorem open_loc (o : IsOpen (G : Set GQ)) (g : GQ) : IsOpen (G.comap (B.locHom g).toMonoidHom : Set (Γ p)) :=
  o.preimage (B.locHom g).continuous

theorem hasSenWeights_of_log (o : IsOpen (G : Set GQ)) {f : GQ → Qp p} (e : ∀ g ∈ G, padicLogarithm (ν g) = f g)
    (h : ∀ g, P.HasWt (fun s => f (B.loc g s)) 1 (k g)) : HasSenWeights B ν k :=
  fun g => (h g).congr ((ClassFieldsTheory.LA.ev_open (open_loc B o g)).mono fun _ m => (e _ m).symm)

theorem HasSenWeights.all (h : HasSenWeights B ν k) (g s) : P.HasWt (fun s => padicLogarithm (ν (B.loc g s))) s (k (g * B.loc g s)) := by
  have := (h (g * B.loc g s)).conj s⁻¹
  simp only [B.loc_mul_left] at this
  simpa [B.loc_eq_res, mul_assoc] using this

theorem HasSenWeights.unique (h : HasSenWeights B ν k) (h' : HasSenWeights B ν l) : k = l := funext fun g => Int.cast_injective ((h g).unique (h' g))

theorem exists_units (h : IsChar G S ν) : ∃ μ : GQ → (Qp p)ˣ, ∀ g ∈ G, ν g = μ g := by
  choose! μ e using fun g (m : g ∈ G) => (char_ne h m).isUnit
  exact ⟨μ, fun g m => (e g m).symm⟩

theorem char_norm (o : IsOpen (G : Set GQ)) (h : IsChar G S ν) {g} (m : g ∈ G) : ‖ν g‖ = 1 := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen o).isCompact
  let f : G →* Qp p := ⟨⟨(ν ·), h.one⟩, fun a b => h.mul a a.2 b b.2⟩
  exact P.Log.norm_char ⟨f.toHomUnits, Continuous.of_coeHom_comp (f := f.toHomUnits) h.cont.restrict⟩ ⟨g, m⟩

variable (B) in
theorem char_loc {μ : GQ → (Qp p)ˣ} (h : IsChar G S fun g => (μ g : Qp p)) (g : GQ) :
    P.IsChar (G.comap (B.locHom g).toMonoidHom) (μ ∘ B.loc g) :=
  ⟨fun a x b y => Units.ext ((congrArg (fun g => (μ g : Qp p)) (map_mul (B.locHom g) a b)).trans (h.mul _ x _ y)),
    h.cont.comp (B.locHom g).continuous.continuousOn fun _ => id⟩

theorem locHom_eq (g : GQ) : (B.locHom g).toMonoidHom = PadicHodge.res (B.emb g) := DFunLike.ext' (B.loc_eq_res g)

theorem hasSenWeights_of_reciprocity (c : Compat B.ι j) {k : (K →+* ℂ) → ℤ} (al : LocalCoefficients.Alg η (-k)) (h : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke j η ν) :
    HasSenWeights B ν (k ∘ emb K) := by
  obtain ⟨ν', v⟩ := LocalCoefficients.rChar η _ al j
  obtain ⟨μ, e⟩ := exists_units (char_of_rc h)
  refine hasSenWeights_of_log open_grp (fun g m => congrArg padicLogarithm (e g m)) fun g => ?_
  have ht := ((LocalCoefficients.rChar_at_l v _ (B.inducedPlace g).isMaximal (LarsenPink.Ind.mem (B.ind_inducedPlace g))).1.2 _ (B.ind_inducedPlace g)).2
  rw [show PadicHodge.localGaloisComap _ K _ = (grp K).comap (B.locHom g).toMonoidHom from
    locHom_eq (B := B) g ▸ Subgroup.ext fun _ => LarsenPink.mem_localGaloisSubgroup_iff (B.ind_inducedPlace g)] at ht
  have ch := char_loc B (char_congr (char_of_rc h) e) g
  have w := ch.hasWt (open_loc B open_grp g) 1
  have q : j.toRingHom.comp ((B.emb g).comp (algebraMap K Qb)) = emb K g := RingHom.ext fun x =>
    j.eq_symm_apply.1 (toPadicComplex₂.injective ((B.coe_emb g x).trans (c _ (mem_algebraicClosure_iff'.2
      ((Algebra.IsIntegral.isIntegral (R := ℚ) (g x)).map Qb.toC.toRatAlgHom))).symm))
  rw [P.weight_eq_neg_of_hodgeTateWeight (open_loc B open_grp g) ch (fun s m => by
    rw [PadicHodge.localPullbackRep, LocalCoefficients.Gal.gen_r1, ← B.loc_eq_res]; exact (LocalCoefficients.Gal.rc_uniq v.rc h _ m).trans (e _ m)) ht, q,
    Pi.neg_apply, Int.cast_neg, neg_neg] at w
  exact w

open ClassFieldsTheory.LA in
theorem hb {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) {μ} (h : P.IsChar H μ) {s} {i : ℤ}
    (w : P.HasWt (P.logOf μ) s i) : PadicHodge.W.HasWeightEigenbasis₂ (fun g => Matrix.GeneralLinearGroup.scalar (Fin 1) (μ g)) s fun _ => -i := by
  obtain ⟨c, hc⟩ := P.PadicPeriodWeights.hasWt_iff.1 w
  obtain ⟨a, ha⟩ := (UniformSpace.Completion.denseRange_coe (α := Qp p)).exists_dist_lt c (p_pos (p := p))
  obtain ⟨u, nu, hu⟩ := exists_padicLog_eq₂ (y := toPadicComplex₂ a - c) (by rwa [dist_eq_norm'] at ha)
  have ch : Ch H fun g => μ g := ⟨congrArg Units.val (map_one (P.PadicPeriodWeights.hom h)), fun a ha b hb => by simp [h.1 a ha b hb], h.2⟩
  have t := ((ch.gal s⁻¹).tend o).mul ((Ch_holds_ep.tend o).zpow₀ (-i) (.inl one_ne_zero))
  rw [one_zpow, one_mul] at t
  obtain ⟨U, oU, hU⟩ := ex_open (P := fun g => toPadicComplex₂ (s⁻¹ (μ g) * (epsL g : Qp p) ^ (-i)) * σC g u = u) (by
    filter_upwards [ev_open o, tend_nr t (P.Log.norm_p_pos (p := p)), hc, ev_fix a] with g m nr e f
    have n1 := P.PadicPeriodWeights.norm_eq h o m
    have n2 := P.PadicPeriodWeights.norm_eq P.PadicPeriodWeights.isChar_eps o m
    have nr : Nr (toPadicComplex₂ (s⁻¹ (μ g) * (epsL g : Qp p) ^ (-i))) := P.nr_iff.2 nr
    refine eq_of_padicLog_eq₂ (nr.mul (nu.σ g)) nu ?_
    rw [padicLog_mul₃ nr (nu.σ g), ← sigmaC_lg_eq_lg_sigmaC nu, hu, ← P.toCp_padicLog_eq_lg nr,
      P.padicLogarithm_mul₂ (((PadicHodge.isometry_gal s⁻¹).norm_map_of_map_zero (map_zero _) _).trans n1) (by rw [norm_zpow, n2, one_zpow]),
      P.padicLogarithm_galois n1, P.padicLogarithm_zpow n2, map_sub, P.galois_toCp_comm, f]
    simp only [map_add, map_sub, map_mul, map_intCast, Int.cast_neg, map_neg, P.logOf] at e ⊢
    linear_combination e)
  refine ⟨U, Matrix.GeneralLinearGroup.scalar _ (.mk0 u nu.ne), oU, fun g m => ?_⟩
  ext a b
  obtain rfl := Fin.fin_one_eq_zero a
  obtain rfl := Fin.fin_one_eq_zero b
  simp only [Matrix.mul_apply, Fin.sum_univ_one]
  have := hU g m
  rw [map_mul, map_zpow₀, mul_right_comm] at this
  exact this

theorem isHodgeTateLocal_of_integer_weights {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) {μ} (h : P.IsChar H μ) {i : Γ p → ℤ}
    (w : ∀ s, P.HasWt (P.logOf μ) s (i s)) : PadicHodge.IsHodgeTateLocal H fun g => Matrix.GeneralLinearGroup.scalar (Fin 1) (μ g) := by
  have r : PadicHodge.IsRepL H fun s => Matrix.GeneralLinearGroup.scalar (Fin 1) (μ s) :=
    ⟨o, fun a x b y => by simp only [h.1 a x b y, map_mul], continuousOn_pi.2 fun a => continuousOn_pi.2 fun b =>
      h.2.congr fun g _ => by simp [Fin.fin_one_eq_zero]⟩
  exact ⟨r, fun s => ⟨_, by simp, (hb o h (w s)).has r⟩⟩

theorem HasSenWeights.htc (w : HasSenWeights B ν k) (h : IsChar (grp K) S ν) : LocalCoefficients.Lift.HodgeTateCharacter K ν := by
  obtain ⟨μ, e⟩ := exists_units h
  refine ⟨fun g => Matrix.GeneralLinearGroup.scalar (Fin 1) (μ g), fun g m => ?_, fun i => ?_⟩
  · rw [e g m]; exact Matrix.diagonal_apply_eq (fun _ : Fin 1 => (μ g : Qp p)) 0
  obtain ⟨g, rfl⟩ := B.emb_bijective.2 i
  have w' : HasSenWeights B (fun g => μ g) k :=
    hasSenWeights_of_log (f := fun g => padicLogarithm (ν g)) (open_grp (K := K)) (fun g m => by rw [e g m]) w
  have := isHodgeTateLocal_of_integer_weights (i := fun s => k (g * B.loc g s)) (open_loc B (open_grp (K := K)) g) (char_loc B (μ := μ) (char_congr h e) g)
    fun s => by unfold P.logOf; simp only [Function.comp_apply]; exact w'.all g s
  rw [B.loc_eq_res, locHom_eq] at this
  simp only [Function.comp_apply] at this
  exact this

theorem HasSenWeights.exists_hecke (w : HasSenWeights B ν k) (h : IsChar (grp K) S ν) :
    ∃ (η : Hecke K) (a : _), LocalCoefficients.Alg η (-a) ∧ k = a ∘ emb K ∧ IsPadicAvatar₂ B.ι η fun g => (ν g : ℂ_[p]) := by
  obtain ⟨j, c⟩ := exists_compatible_embedding B.ι
  have chr : AutomorphicRepresentationsGL.IsChr (CharactersWithLocalConditions.Gal K) ν := ⟨h.mul, h.one, h.cont⟩
  obtain ⟨η, a, A⟩ := LocalCoefficients.Lift.exists_algebraicHeckeChar j chr ((w.htc h).la chr)
  have al : LocalCoefficients.Alg η (- -a) := by rw [neg_neg]; exact LocalCoefficients.alg_of_wt A.wt
  exact ⟨η, -a, al, w.unique (hasSenWeights_of_reciprocity c al A.rc), .of_rc c al A.rc⟩

theorem isAlg_iff : C.IsAlg B G χ k ↔
    IsOpen (G : Set GQ) ∧ ∃ ν, IsChar G .univ ν ∧ HasSenWeights B ν k ∧ ∀ g ∈ G, toPadicComplex₂ (ν g) = χ g := by
  constructor
  · rintro ⟨π, rfl, a, w⟩
    obtain ⟨η, l, h, a⟩ := a.exists_hecke
    obtain ⟨j, c⟩ := exists_compatible_embedding B.ι
    obtain ⟨ν, r, e⟩ := a.exists_rChar c h.alg
    obtain rfl : k = l ∘ emb π.K := funext fun g => Finset.singleton_injective ((w g).symm.trans (h.weights _))
    exact ⟨open_grp, _, char_of_rc r.rc, hasSenWeights_of_reciprocity c h.alg r.rc, e⟩
  · rintro ⟨o, ν, h, w, e⟩
    obtain ⟨K, _, rfl⟩ := C.Zeta.exists_field o
    obtain ⟨η, a, al, rfl, av⟩ := w.exists_hecke h
    exact ⟨.ofHecke al, rfl, (Form.isHecke_ofHecke al).isPadicAvatar_iff.2 (av.congr e), fun _ => rfl⟩

theorem exists_twist (π : Form) (h : C.IsAlg B π.G χ k) :
    ∃ π', π.IsTwist B.ι χ π' ∧ π'.N = π.N ∧ ∀ g, π'.wt g = (π.wt g).image (· + k g) := by
  obtain ⟨-, ν, c, w, e⟩ := isAlg_iff.1 h
  obtain ⟨η, a, al, rfl, av⟩ := w.exists_hecke (K := π.K) c
  obtain ⟨π', hK, hN, hw, E⟩ := π.exists_tw al
  refine ⟨π', ⟨congrArg IntermediateField.fixingSubgroup hK, h.imp fun _ h => ⟨h.1, h.2.1⟩, ?_⟩, hN, hw⟩
  filter_upwards [(eventually_ne_atTop p).comap QPlace.char, tendsto_place_cofinite₃.eventually (BaseChangeAndInduction.eta_unr_ae η)] with v hv u φ f
  obtain ⟨m, n⟩ := frob_recip f
  rw [Form.H, E v u _ n, (av.congr e).loc v hv ⟨φ, m⟩, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X]; rfl

end ArtinSoluble.Z.PadicHeckeCharacter
