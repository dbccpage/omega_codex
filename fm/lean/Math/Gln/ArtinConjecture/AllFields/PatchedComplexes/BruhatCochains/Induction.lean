import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.SimpleRoot
import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.Naturality
noncomputable section
set_option linter.unusedSectionVars false
open scoped Topology Classical Pointwise TensorProduct
namespace ArtinAllFields.Cx.BruhatCochains
open Filter Ch Lc
open HeckeOperators (put)
open BorelIwasawa (borel₂ standardFlagStabilizer chi)
variable {p N n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) {S : Set (Pl K)} {v : Pl K}
  {i j : Fin N} {δ δ' : Fin N → (Af K)ˣ →* Rˣ} {A : Set (Pos K)} {I : Ideal R} {a : Fin (n + 1) → R} {c : R}

variable (S δ δ' A I a c) in
structure IsKosG (φ : Finset (Fin (n + 1)) → List (GA K N) → (GA K N → R) → R) : Prop where
  cap : ∀ J, X.IsSmoothCap S A (X.ps R S δ) (X.ps R S δ') (φ J)
  rel : ∀ J s f, cob (locCap S (φ J) · f) s = ∑ k ∈ Jᶜ, kos a J k • locCap S (φ (insert k J)) s f
  top : ∀ s f, locCap S (φ .univ) s f = 0
  res : ∀ g, ∀ f ∈ X.ps R S δ, ∀ x, locCap S (φ ∅) [g] f x - c * f x ∈ I
  hecke : ∀ J, ∀ w ∉ S, ∀ k s, ∀ f ∈ X.ps R S δ, locCap S (φ J) s (heckeP w k f) = heckeP w k (locCap S (φ J) s f)

theorem supp_mono (hA : X.IsSupp (S \ {v}) A) : X.IsSupp S A := fun I h I' s => hA I h I' fun w k => s w k.1

set_option maxHeartbeats 500000 in
theorem induce (hv : v ∈ S) (ij : i.1 + 1 = j) (ch : IsChar p S δ) (rf : IsReflect S δ δ' v i j) (hA : X.IsSupp (S \ {v}) A) {θ m}
    (h : IsKos ((Units.coeHom R).comp (epsAt p R v)⁻¹) θ (move (beta_lc (i := i) (j := j) X hv ch)) (atInf _) I a c m) :
    ∃ φ, IsKosG X S δ δ' A I a c φ := by
  have ne : i ≠ j := by omega
  obtain ⟨fr, cfr, efr⟩ := exists_frames v ij
  obtain ⟨L, φ, hL, hφ⟩ : ∃ (L : (GA K N → R) → GA K N → Line (beta i j X v δ)) (φ : _ → List (GA K N) → (GA K N → R) → R),
      (∀ f ∈ X.ps R S δ, ∀ x, L f x = line v ne f x) ∧ ∀ J s f x, locCap S (φ J) s f x = m J (L f x) (s.map fun g => fr (part S (x⁻¹ * g))) := by
    obtain ⟨L, hL⟩ := (Line (beta i j X v δ)).injective_subtype.hasLeftInverse
    refine ⟨fun f x => L (line v ne f x), fun J s f => m J (L (line v ne f 1)) (s.map fr),
      fun f hf x => congrArg Subtype.val (hL ⟨_, line_mem X hv ne ij hf x⟩), fun J s f x => ?_⟩
    simp only [locCap, line, List.map_map, Function.comp_def, one_mul, HeckeOperators.part_singleAt₂, if_pos hv, map_one, mul_one]
  have zero : ∀ J s, ∀ f ∈ X.ps R S δ, ∀ x, (∀ g, f (x * put v g) = 0) → locCap S (φ J) s f x = 0 := fun J s f hf x z => by
    rw [hφ, show L f x = 0 from Subtype.ext ((hL f hf x).trans (Prod.ext (funext fun _ => z _) (by simpa [line] using z 1))), map_zero]; rfl
  have eqv : ∀ J s, ∀ f ∈ X.ps R S δ, ∀ x (k : standardFlagStabilizer p N S), locCap S (φ J) s f (x * k) = chi X S δ' k • locCap S (φ J) s f x := fun J s f hf x k => by
    obtain ⟨r, b, hb, e1, e2⟩ := line_mul X hv ne ij rf hf k
    rw [hφ, hφ, show L f (x * k) = (r : R) • move (beta_lc X hv ch) (aff i j v b) (L f x) from Subtype.ext (by
      rw [hL f hf, e2, Submodule.coe_smul, move_val, hL f hf]; rfl), map_smul, (h.co J _).2, e1, mul_smul]
    simp only [Pi.smul_apply, Kron.EulerLocalisation.pull_apply, List.map_map, Function.comp_def, ← efr, ← hb, ← map_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    rfl
  have joint : ∀ J k, ∀ f ∈ X.ps R S δ, IsLocallyConstant fun z : (Fin k → GA K N) × GA K N => locCap S (φ J) (.ofFn z.1) f z.2 := fun J k f hf =>
    (IsLocallyConstant.iff_eventually_eq _).2 fun z₀ => by
      have lc : IsLocallyConstant (L f) := Ind.lc_of_smooth (hf.2.2.1.mono fun u e x => Subtype.ext (by simp only [hL f hf, line, mul_assoc, e]))
      filter_upwards [(lc.comp_continuous continuous_snd).eventually_eq z₀,
        (h.co J (L f z₀.2)).1 _ z₀ (.ofFn fun l => ⟨fun z => fr (part S (z.2⁻¹ * z.1 l)), by fun_prop⟩)] with z h1 h2
      simpa only [hφ, show L f z.2 = L f z₀.2 from h1, List.map_ofFn, Function.comp_def, ContinuousMap.coe_mk] using h2
  have cpt : ∀ f ∈ X.ps R S δ, ∃ C : Set (GA K N), IsCompact C ∧ ∀ x, (∀ J s, locCap S (φ J) s f x = 0) ∨ ∃ k : standardFlagStabilizer p N S, x * k ∈ C := fun f hf => by
    obtain ⟨C, hC, z⟩ := hf.2.2.2
    refine ⟨_, ((isCompact_cong (p := 1)).image (continuous_part S)).mul hC, fun x => (em' (part Sᶜ x ∈ C)).imp
      (fun k J s => zero J s f hf x fun g => z _ (by simpa [HeckeOperators.part_singleAt₂, hv] using k)) fun k => ?_⟩
    obtain ⟨b, hb, m⟩ := BorelIwasawa.iwasawa x
    exact ⟨⟨_, BorelIwasawa.part_mem_stb_of_mem_borel hb⟩, _, ⟨_, m, rfl⟩, _, k, ga_ext fun w => by by_cases k : w ∈ S <;> simp [k]⟩
  refine ⟨φ, fun J => ⟨fun s => ⟨fun f hf g hg => funext fun x => ?_, fun r f hf => funext fun x => ?_⟩, fun s f hf => ?_, fun k f hf => ?_,
    fun t s f hf z => ?_⟩, fun J s f => funext fun x => ?_, fun s f => funext fun x => by rw [hφ, h.top]; rfl, fun g f hf x => ?_,
    fun J w hw k s f hf => funext fun x => ?_⟩
  · simp only [Pi.add_apply, hφ, map_add, show L (f + g) x = L f x + L g x from Subtype.ext (by
      rw [Submodule.coe_add, hL _ (add_mem hf hg), hL f hf, hL g hg]; rfl)]
  · simp only [Pi.smul_apply, hφ, map_smul, show L (r • f) x = r • L f x from Subtype.ext (by
      rw [Submodule.coe_smul, hL _ (Submodule.smul_mem _ r hf), hL f hf]; rfl)]
  · obtain ⟨C, hC, z⟩ := cpt f hf
    obtain ⟨k, w, rfl⟩ : ∃ k, ∃ w : Fin k → _, .ofFn w = s := ⟨_, _, s.ofFn_get⟩
    have lc := (joint J k f hf).comp_continuous (Continuous.prodMk_right w)
    simp only [Function.comp_def] at lc
    exact (BorelIwasawa.mem_ps X).2 ⟨eqv J _ f hf, lc, C, hC, fun x n => (z x).resolve_left fun k => n (k _ _)⟩
  · obtain ⟨C, hC, z⟩ := cpt f hf
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w₀ => (hC.eventually_forall_of_forall_eventually
      (P := fun w x => locCap S (φ J) (.ofFn w) f x = locCap S (φ J) (.ofFn w₀) f x) fun x _ => ?_).mono fun w e => funext fun x => ?_
    · filter_upwards [(joint J k f hf).eventually_eq (w₀, x),
        ((joint J k f hf).comp_continuous ((continuous_const (y := w₀)).prodMk continuous_snd)).eventually_eq (w₀, x)] with z a b using a.trans b.symm
    · obtain z | ⟨u, hu⟩ := z x
      · rw [z, z]
      · simpa only [eqv J _ f hf, smul_left_cancel_iff] using e _ hu
  · simp only [mem_vanish] at z ⊢
    refine fun x hx => zero J s f hf x fun g => z _ fun F sh => (hx F sh).imp_right (Or.imp_right fun k => hA _ k _ fun w hw => ?_)
    rw [X.pos_tri F x fun r s lt => (congrArg (·.val r s) (HeckeOperators.evG_put_of_ne (g := g) hw.2)).trans (Matrix.one_apply_ne lt.ne')]; simp
  · have := congrFun (h.rel J (L f x)) (s.map fun g => fr (part S (x⁻¹ * g)))
    rw [← Pi.evalAddMonoidHom_apply (fun _ => R) x (cob (locCap S (φ J) · f) s), ArtinSoluble.Z.K.map_cob]
    simpa only [Kron.EulerLocalisation.D_apply, ArtinSoluble.Z.K.cob_map, Finset.sum_apply, Pi.smul_apply, Pi.evalAddMonoidHom_apply, hφ] using this
  · rw [hφ, ← show atInf _ (L f x) = f x from congrArg Prod.snd (hL f hf x)]; exact h.res _ _
  · obtain ⟨ι, T, y, z, hy, e⟩ : ∃ (ι : Type) (T : Finset ι) (y : ι → GA K N) (z : ℤ), (∀ l, part S (y l) = 1) ∧
        ∀ (f : GA K N → R) x, heckeP w k f x = z • ∑ l ∈ T, f (x * y l) := by
      refine ⟨_, _, _, _, fun l => ?_, fun f x => by rw [heckeP, Pi.smul_apply, HeckeOperators.heckeT_out]⟩
      obtain ⟨⟨_, u, _, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul ((cong 1 K N).map (part {w})) (put w (HeckeOperators.Dvr.rep l))
      rw [e]; simp [HeckeOperators.part_singleAt₂, ← HeckeOperators.put_evG_eq_part_singleton, hw]
    have cm := fun l => HeckeOperators.mul_singleAt_comm (v := v) (a := y l) (by simpa [hv] using congrArg (evG v) (hy l))
    have : L (heckeP w k f) x = z • ∑ l ∈ T, L f (x * y l) := Subtype.ext <| by
      rw [hL _ ((X.isMap_hecke ch.lev hw (supp_mono X hA) k).sub [⟨1, ∅, by simp⟩] (by simp) f hf)]
      ext <;> simp [hL f hf, line, e, Prod.fst_sum, Prod.snd_sum, mul_assoc, cm]
    simp only [e, hφ, this, map_zsmul, map_sum, Pi.smul_apply, Finset.sum_apply, map_mul, map_inv, hy, mul_one]

set_option maxHeartbeats 500000 in
variable {X} in
theorem IsKosG.chains [NeZero N] {φ} (h : IsKosG X S δ δ' A I a c φ) (ch : IsChar p S δ) (hA : X.IsSupp S A) (mem : ∀ k, a k ∈ I)
    (span : ∀ x ∈ I, c * x ∈ Ideal.span (Set.range a)) : ∃ M : _ → (X.ord S δ A R).Ch →ₗ[R] (X.ord S δ' A R).Ch,
    (∀ J k, ∀ x ∈ DifferentialGrading.X k, M J x = ((k + 1).negOnePow : ℤ) ^ Finset.card J • (X.ord S δ A R).cap (X.ord S δ' A R) id J.card (X.ratCap S (φ J)) x) ∧
    X.IsBruhat S A I a c M := by
  have V : (X.ord S δ A R).Valid := X.valid_sys
  have V' : (X.ord S δ' A R).Valid := X.valid_sys
  obtain ⟨sg, hsg⟩ : ∃ sg : ℕ → Module.End R (X.ord S δ A R).Ch, ∀ g k, ∀ x ∈ DifferentialGrading.X k, sg g x = ((k + 1).negOnePow : ℤ) ^ g • x :=
    ⟨fun g => Sys.scale _ fun k => (((k + 1).negOnePow : ℤ) ^ g : ℤ), fun g k x hx => by rw [Sys.scale_apply _ hx, Int.cast_smul_eq_zsmul]⟩
  have sof : ∀ g s f, sg g (Sys.of _ s f) = ((-1 : ℤ) ^ s.length) ^ g • Sys.of _ s f := fun g s f => by
    rw [hsg g (s.length - 1) _ (Sys.of_mem (by ring)), sub_add_cancel, Int.coe_negOnePow_natCast]
  have sd : ∀ g x, sg g (d x) = (-1 : ℤ) ^ g • d (sg g x) := fun g => V.isDifferentialGraded₂.induct (fun k x hx => by
    have : d x ∈ DifferentialGrading.X (k - 1) := by rw [← V.isDifferentialGraded₂.part_self hx, V.isDifferentialGraded₂.d_part]; exact V.isDifferentialGraded₂.part_mem _ _
    rw [hsg g _ _ this, hsg g _ _ hx, map_zsmul, smul_smul, ← mul_pow]; simp [Int.negOnePow_succ]) fun x y a b => by simp only [map_add, a, b, smul_add]
  have sdeg : ∀ g k, ∀ x ∈ DifferentialGrading.X k, sg g x ∈ DifferentialGrading.X k := fun g k x hx => by rw [hsg g k x hx]; exact zsmul_mem hx _
  have cof : ∀ J g s, ∀ f ∈ X.ps R S δ, (X.ord S δ A R).cap (X.ord S δ' A R) id g (X.ratCap S (φ J)) (Sys.of _ s f) =
      Sys.of _ (s.take (s.length - g)) (X.ratCap S (φ J) (s.drop (s.length - (g + 1))) f) := fun J g s f hf => by
    rw [((h.cap J).isCap g).cap_of V V' hf, List.map_id]
  refine ⟨fun J => (X.ord S δ A R).cap _ id J.card (X.ratCap S (φ J)) ∘ₗ sg J.card,
    fun J k x hx => by rw [LinearMap.comp_apply, hsg _ k x hx, map_zsmul], mem, span,
    fun J k x hx => ((h.cap J).isCap _).deg V V' (sdeg _ k x hx), fun J x => ?_, Sys.hom_ext fun s _ f hf => ?_, fun σ F hσ hF x => ?_,
    fun J w hw k => Sys.hom_ext fun s ne f hf => ?_, fun J hJ κ la hκ hla => ?_⟩
  · induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, smul_add, Finset.sum_add_distrib, ← a, ← b]; abel
    | of s f hf =>
    have e : ∀ t u, (X.ord S δ' A R).of t (cob (X.ratCap S (φ J) · f) u) =
        ∑ k ∈ Jᶜ, kos a J k • (X.ord S δ' A R).of t (X.ratCap S (φ (insert k J)) u f) := fun t u => by
      have := map_sum ((X.ord S δ' A R).isCo_of.lin t).lm (fun k => kos a J k • ⟨X.ratCap S (φ (insert k J)) u f, (h.cap _).mem _ f hf⟩) Jᶜ
      simp only [map_smul] at this
      refine Eq.trans (congrArg ((X.ord S δ' A R).of t) ?_) this
      rw [Submodule.coe_sum]
      exact (ArtinSoluble.Z.K.cob_map _ (locCap S (φ J) · f) u).symm.trans (h.rel J _ f)
    simp only [LinearMap.comp_apply, sd, sof, map_zsmul]
    rw [((h.cap J).isCap _).cap_d V V' hf, ← smul_sub, ← smul_sub, sub_sub_cancel_left, e, List.map_id, ← neg_smul]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [cof _ _ _ _ hf, Finset.card_insert_of_notMem (Finset.mem_compl.1 hk), smul_smul, smul_smul, smul_comm, ← kos]
    obtain l | l := le_total s.length (J.card + 1)
    · simp [Nat.sub_eq_zero_of_le l]
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le l
    congr 2
    rw [hr, Nat.add_sub_cancel_left]; ring
  · simp only [LinearMap.comp_apply, sof, map_zsmul, cof _ _ _ _ hf, Side.ratCap, h.top, Sys.of_zero, smul_zero, LinearMap.zero_apply]
  · induction x using Sys.Ch.ind with
    | add x y a b => rw [map_add, map_add, smul_add, add_sub_add_comm]; exact add_mem a b
    | of s f hf =>
    obtain rfl | ne := eq_or_ne s []
    · simp
    obtain ⟨g, hg⟩ : ∃ g, s.drop (s.length - 1) = [g] := ⟨_, List.drop_length_sub_one ne⟩
    obtain ⟨m, e⟩ := hF (X.ratCap S (φ ∅) [g] f) ((h.cap _).mem _ f hf)
    simp only [LinearMap.comp_apply, sof, Finset.card_empty, pow_zero, one_smul, cof _ _ _ _ hf, zero_add, hg, e, Nat.sub_zero, List.take_length]
    obtain ⟨E, hE⟩ := X.exists_tensor (W := R ⧸ I) ch hA
    rw [← Submodule.Quotient.eq]
    apply ((TensorProduct.quotTensorEquivQuotSMul _ I).symm.trans E).injective
    simp only [LinearEquiv.trans_apply, TensorProduct.quotTensorEquivQuotSMul_symm_mk]
    rw [← TensorProduct.smul_tmul, hE _ _ _ m, hE _ _ _ hf]
    refine congrArg _ (funext fun x => ?_)
    rw [smul_smul, mul_comm, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
    exact (Ideal.Quotient.eq.2 (hσ _)).trans (Ideal.Quotient.eq.2 (h.res _ f hf x))
  · have m := fun δ : Fin N → (Af K)ˣ →* Rˣ => X.isMap_hecke (π := X.principalSeriesAt R S δ) ch.lev hw hA k
    simp only [LinearMap.comp_apply, Cx.hecke, (m δ).map_of hf, List.map_id, sof, map_zsmul, cof _ _ _ _ hf, cof _ _ _ _ ((m δ).sub s ne f hf), Side.ratCap]
    rw [(m δ').map_of ((h.cap J).mem _ f hf), List.map_id, h.hecke J w hw k _ f hf]
  · have : Module.Projective R (X.ord S δ A R).Ch := V.projective fun s _ => have := (X.free_stalk ch hA hA s).1; inferInstance
    have z := Side.isStdZ ch.lev ch.nil hκ hla
    obtain ⟨H, dH, eH⟩ := (h.cap J).htpy_zeta z hA (fun s f _ => by
      rw [h.rel]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.eq_univ_of_card (insert k J) (by simp [Finset.mem_compl.1 hk, hJ]), h.top, smul_zero]) n
    have hZ : IsHom 0 (X.zeta S κ la (X.ord S δ A R)) := z.isHom (.sys _ _ hA)
    have sZ : ∀ x, sg n (X.zeta S κ la _ x) = X.zeta S κ la _ (sg n x) := V.isDifferentialGraded₂.induct (fun k x hx => by
      rw [hsg n _ _ (hZ.deg hx), hsg n k x hx, add_zero, map_zsmul]) fun x y a b => by simp only [map_add, a, b]
    refine ⟨(-1 : ℤ) ^ n • H ∘ₗ sg n, fun k x hx => zsmul_mem (dH (sdeg _ k x hx)) _, fun x => ?_⟩
    simp only [hJ, LinearMap.comp_apply, LinearMap.smul_apply, sZ, sd, map_zsmul, smul_smul, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul]
    exact (eH _).trans (add_comm _ _)
end ArtinAllFields.Cx.BruhatCochains
