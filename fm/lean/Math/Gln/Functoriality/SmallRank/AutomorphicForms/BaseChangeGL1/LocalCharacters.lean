import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.Defs
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CMCharacters
open NumberField Matrix Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.BaseChangeRankOne
open AutomorphicRepresentationsGL AdelicSymplecticBasics
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep Quo)
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {ι : Type} [Fintype ι] [DecidableEq ι]
def ActsByCharacterDet (ρ : Rp (GLv ι v)) (c : (Fv K v)ˣ → ℂ) : Prop := ∀ g y, ρ.π g y = c (GeneralLinearGroup.det g) • y
def One (ρ : Rp (GLv ι v)) (c : (Fv K v)ˣ →* ℂˣ) : Prop := ActsByCharacterDet ρ (fun x => c x) ∧ Module.finrank ℂ ρ.Y = 1
variable {ρ ρ' : Rp (GLv ι v)} {c c' : (Fv K v)ˣ →* ℂˣ}
theorem One.of_iso (h : One ρ c) : IsIsomorphicRep ρ ρ' → One ρ' c := fun ⟨e, he⟩ =>
  ⟨fun g y => by obtain ⟨y, rfl⟩ := e.surjective y; rw [← he, h.1, map_smul], e.finrank_eq ▸ h.2⟩
theorem One.act (h : One ρ c) (g y) : ρ.π g y = (c (GeneralLinearGroup.det g) : ℂ) • y := h.1 g y
theorem One.nt (h : One ρ c) : Nontrivial ρ.Y := Module.nontrivial_of_finrank_eq_succ h.2
theorem One.fd (h : One ρ c) : FiniteDimensional ℂ ρ.Y := Module.finite_of_finrank_eq_succ h.2
theorem One.iso (h : One ρ c) (h' : One ρ' c) : IsIsomorphicRep ρ ρ' := by
  have := h.fd; have := h'.fd
  exact ⟨LinearEquiv.ofFinrankEq _ _ (h.2.trans h'.2.symm), fun g y => by rw [h.1, h'.1, map_smul]⟩
theorem one_chr (c : (Fv K v)ˣ →* ℂˣ) : One (twC (triv (GLv ι v)) (c.comp GeneralLinearGroup.det)) c :=
  ⟨fun _ _ => rfl, Module.finrank_self ℂ⟩
theorem ker_open (hc : Continuous c) :
    IsOpen ((c.comp (GeneralLinearGroup.det (n := ι))).ker : Set (GLv ι v)) :=
  Subgroup.isOpen_of_mem_nhds (g := 1) _ ((Loc.char_open (c.comp GeneralLinearGroup.det)
    (hc.comp det_cont)).mono fun _ hg => Units.ext hg)
theorem One.good (h : One ρ c) (hc : Continuous c) : ρ.Good := by
  refine ⟨fun ξ => ?_, h.nt, fun V _ => (isSimpleModule_iff_finrank_eq_one.2 h.2).eq_bot_or_eq_top V⟩
  by_cases z : ξ = 0
  · subst z; simp
  · convert ker_open (ι := ι) hc using 1
    ext g
    rw [Set.mem_ofPred_eq, h.act]
    exact ⟨fun e => Units.ext (smul_left_injective ℂ z (e.trans (one_smul _ _).symm)),
      fun e => by rw [show c g.det = 1 from e]; simp⟩
theorem ActsByCharacterDet.uniq {a b : (Fv K v)ˣ → ℂ} {ρ : Rp (GLv (Fin 1) v)} [Nontrivial ρ.Y] (h : ActsByCharacterDet ρ a) (h' : ActsByCharacterDet ρ b) (x) :
    a x = b x := by
  obtain ⟨y, y0⟩ := exists_ne (0 : ρ.Y)
  have := (h (GeneralLinearGroup.scalar _ x) y).symm.trans (h' _ y)
  rw [det_scalar', Fintype.card_fin, pow_one] at this
  exact smul_left_injective ℂ y0 this
theorem One.reidx {ι' : Type} [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (h : One ρ c) : One (reidx e ρ) c :=
  ⟨fun g y => (h.act _ y).trans (congrArg (fun x => (c x : ℂ) • y) (Units.ext (det_reindexAlgEquiv (Fv K v) (Fv K v) e g.val))), h.2⟩
theorem one_loc (χ : Hecke K) (v) : One (χ.cusp.loc v) (χ.loc v) :=
  (one_chr _).of_iso ((LocalHarmonicAnalysis.locAll.1 _ _ _ v).2.2.1 _ (χ.isLoc v))
theorem ex_one {ρ : Rp (GLv (Fin 1) v)} (g : ρ.Good) : ∃ c : (Fv K v)ˣ →* ℂˣ, Continuous c ∧ One ρ c :=
  (Ld.exists_iso_character_twist_of_gl_one g).imp fun c h => ⟨h.1, (one_chr c).of_iso h.2⟩
theorem comm1 {A : Type} [CommRing A] (a b : GL (Fin 1) A) : a * b = b * a := Units.ext (by
  ext i j; simp [mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm])
theorem blocks1 (β : SymplecticTransfer.Blocks 1) : β = borel 1 := by
  obtain ⟨r, b, m, s⟩ := β
  obtain rfl : r = 1 := le_antisymm (by simpa using Fintype.card_le_of_surjective b s) (b 0).pos
  obtain rfl : b = id := Subsingleton.elim _ _
  rfl
instance uB (i) : Unique ((borel 1).B i) := ⟨⟨⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩, fun _ => Subsingleton.elim _ _⟩
instance uF : Unique (Fin (borel 1).r) := inferInstanceAs (Unique (Fin 1))
theorem borel_one_rho_eq_zero (i) : (borel 1).rho i = 0 := by
  rw [SymplecticTransfer.Blocks.rho, Finset.filter_false_of_mem fun a _ h => h.ne (Subsingleton.elim _ _),
    Finset.filter_false_of_mem fun a _ h => h.ne (Subsingleton.elim _ _)]; simp
theorem det_eq_of_inQ_borel_one {l} {p : GLv (Fin 1) v} (h : (borel 1).HasLeviComponent l p) (i) : (l i).det = p.det := Units.ext (by
  simp only [GeneralLinearGroup.val_det_apply, det_unique]; exact (h.2 i default default).symm)
theorem exists_inQ_borel_one (p : GLv (Fin 1) v) : ∃ l, (borel 1).HasLeviComponent l p :=
  ⟨fun _ => GeneralLinearGroup.scalar _ p.det, fun _ _ h => (h.ne (Subsingleton.elim _ _)).elim, fun i a b => by
    rw [Subsingleton.elim a b, Subsingleton.elim b.1 0]; simp [GeneralLinearGroup.scalar]⟩
variable {π : ∀ i, Rp (GLv ((borel 1).B i) v)} {z : Fin (borel 1).r → ℂ} {a : (Fv K v)ˣ → ℂ}
theorem inducing_action_borel_one (h : ActsByCharacterDet (π default) a) {l p} (q : (borel 1).HasLeviComponent l p) (y : ⨂[ℂ] i, (π i).Y) :
    (∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ (z i + (borel 1).rho i)) • (PiTensorProduct.map fun i => (π i).π (l i)) y =
      (a p.det * (‖p.det.val‖ : ℂ) ^ z default) • y := by
  rw [Fintype.prod_unique, borel_one_rho_eq_zero, add_zero, ← det_eq_of_inQ_borel_one q default, mul_comm, mul_smul]
  congr 1
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, PiTensorProduct.map_tprod, smul_comm, ← Fintype.prod_unique (fun _ : Fin (borel 1).r => a _),
      ← MultilinearMap.map_smul_univ]
    congr 2; funext i; rw [Subsingleton.elim i default]; exact h _ _
  | add x y p q => rw [map_add, p, q, smul_add]
theorem rightTranslate_indS_borel_one (h : ActsByCharacterDet (π default) a) {f} (hf : f ∈ ParabolicInducedSpace (borel 1) π z) (g) :
    SymplecticTransfer.rt g f = (a g.det * (‖g.det.val‖ : ℂ) ^ z default) • f := by
  induction hf using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨l, q⟩ := exists_inQ_borel_one g
    funext x
    rw [SymplecticTransfer.rt, comm1, hφ.2 l g x q]; exact inducing_action_borel_one h q _
  | zero => funext x; simp [SymplecticTransfer.rt]
  | add x y _ _ p q => rw [smul_add, ← p, ← q]; rfl
  | smul c x _ p => rw [smul_comm, ← p]; rfl
theorem actsByCharacterDet_of_subQ_indS (h : ActsByCharacterDet (π default) a) {τ} : IsSubquotientRep (ParabolicInducedSpace (borel 1) π z) τ →
    ActsByCharacterDet τ fun x => a x * (‖x.val‖ : ℂ) ^ z default := fun ⟨A, le, _, T, t1, t2⟩ g y => by
  obtain ⟨f, hf, rfl⟩ : y ∈ A.map T := t1 ▸ trivial
  rw [← t2 g f hf, rightTranslate_indS_borel_one h (le hf), map_smul]
theorem fsm {H X : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (f : H → X) (U : Subgroup H)
    (o : IsOpen (U : Set H)) (h : ∀ k ∈ U, SymplecticTransfer.rt k f = f) : SymplecticTransfer.FSmooth f := by
  refine Subgroup.isOpen_mono (H₁ := U)
    (H₂ := ⟨⟨⟨{h | SymplecticTransfer.rt h f = f}, fun {s t} p q => ?_⟩, ?_⟩, fun {s} p => ?_⟩) h o
  · funext x; exact ((congrArg f (mul_assoc x s t).symm).trans (congrFun q (x * s))).trans (congrFun p x)
  · funext x; simp [SymplecticTransfer.rt]
  · funext x; exact (congrFun p _).symm.trans (by simp [SymplecticTransfer.rt])
theorem ind_one (h : One (π default) c) (hc : Continuous c') (e : ∀ x, (c' x : ℂ) = c x * (‖x.val‖ : ℂ) ^ z default) :
    One (AutomorphicComparison.invariantSubrepresentation (ParabolicInducedSpace (borel 1) π z) (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)) c' := by
  refine ⟨fun g f => Subtype.ext ((rightTranslate_indS_borel_one h.1 f.2 g).trans (congrArg (· • f.1) (e _).symm)), ?_⟩
  let E : ParabolicInducedSpace (borel 1) π z →ₗ[ℂ] ⨂[ℂ] i, (π i).Y := (LinearMap.proj 1).comp (Submodule.subtype _)
  have b : Function.Bijective E := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun g => ?_), fun y => ?_⟩
    · have := congrFun (rightTranslate_indS_borel_one h.1 f.2 g) 1
      rw [SymplecticTransfer.rt, one_mul, Pi.smul_apply, show f.1 1 = 0 from hf, smul_zero] at this
      exact this
    · refine ⟨⟨fun g => (c' g.det : ℂ) • y, Submodule.subset_span ⟨?_, fun l p g q => ?_⟩⟩, by simp [E]⟩
      · refine fsm _ _ (ker_open hc) fun k hk => funext fun x => ?_
        rw [SymplecticTransfer.rt, map_mul, map_mul, show c' k.det = 1 from hk, mul_one]
      · rw [inducing_action_borel_one h.1 q, ← e, smul_smul, ← Units.val_mul, ← map_mul, ← map_mul]
  exact (LinearEquiv.ofBijective E b).finrank_eq.trans
    ((PiTensorProduct.subsingletonEquiv default).finrank_eq.trans h.2)
theorem subQ_indS_of_one (h : One (π default) c) (hc : Continuous c') (e : ∀ x, (c' x : ℂ) = c x * (‖x.val‖ : ℂ) ^ z default)
    {τ} (t : One τ c') : IsSubquotientRep (ParabolicInducedSpace (borel 1) π z) τ := by
  obtain ⟨E, hE⟩ := (ind_one h hc e).iso t
  exact ⟨_, le_rfl, AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _, AutomorphicComparison.quo_of _ E.toLinearMap E.surjective hE⟩
def IsUnramifiedLocalChar (c : (Fv K v)ˣ →* ℂˣ) : Prop := ∀ u, ‖u.val‖ = 1 → c u = 1
theorem One.sph {ρ : Rp (GLv (Fin 1) v)} (h : One ρ c) : ρ.Sph ↔ IsUnramifiedLocalChar c := by
  refine ⟨fun ⟨y, y0, hy⟩ u hu => Units.ext (smul_left_injective ℂ y0 ?_), fun H => ?_⟩
  · have := hy (GeneralLinearGroup.scalar _ u) (SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => by
      rw [Subsingleton.elim i j]; exact (congrArg _ (diagonal_apply_eq _ _)).trans_le hu.le,
      (congrArg _ ((det_unique _).trans (diagonal_apply_eq _ _))).trans hu⟩)
    rw [h.act, det_scalar', Fintype.card_fin, pow_one] at this
    exact this.trans (one_smul _ _).symm
  · have := h.nt
    obtain ⟨y, y0⟩ := exists_ne (0 : ρ.Y)
    exact ⟨y, y0, fun k hk => by
      rw [h.act, H k.det (by rw [GeneralLinearGroup.val_det_apply]; exact (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hk).2), Units.val_one, one_smul]⟩
theorem residueCard_zpow_cpow (v : Pl K) (k : ℤ) (z : ℂ) : ((SymplecticTransfer.qv v ^ k : ℝ) : ℂ) ^ z = ((SymplecticTransfer.qv v : ℂ) ^ z) ^ k := by
  rw [Lc.zpow_cpow (SymplecticTransfer.residueCard_pos₃ v), Complex.cpow_int_mul]
theorem IsUnramifiedLocalChar.val (h : IsUnramifiedLocalChar c) {x : (Fv K v)ˣ} {k : ℤ} (e : ‖x.val‖ = SymplecticTransfer.qv v ^ (-k)) : c x = c (SymplecticTransfer.unif v) ^ k := by
  have : ‖(x * (SymplecticTransfer.unif v ^ k)⁻¹).val‖ = 1 := by
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, SymplecticTransfer.norm_unif_zpow, e,
      mul_inv_cancel₀ (zpow_ne_zero _ (SymplecticTransfer.residueCard_ne_zero₄ v))]
  have := h _ this
  rwa [map_mul, map_inv, map_zpow, mul_inv_eq_one] at this
theorem IsUnramifiedLocalChar.ext (h : IsUnramifiedLocalChar c) (h' : IsUnramifiedLocalChar c') (e : c (SymplecticTransfer.unif v) = c' (SymplecticTransfer.unif v)) : c = c' := MonoidHom.ext fun x => by
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow x.ne_zero
  rw [← neg_neg k] at hk
  rw [h.val hk, h'.val hk, e]
theorem One.hecke {ρ : Rp (GLv (Fin 1) v)} (h : One ρ c) (hc : Continuous c) (t) :
    HeckeM ρ t ↔ IsUnramifiedLocalChar c ∧ t 0 = c (SymplecticTransfer.unif v) := by
  have := h.nt
  have o : One (triv (GLv ((borel 1).B default) v)) 1 := ⟨fun _ _ => by simp [triv], Module.finrank_self ℂ⟩
  refine and_congr h.sph Iff.rfl |>.trans (and_congr_right fun u => ⟨fun ⟨z, q, e⟩ => ?_, fun e => ?_⟩)
  · have := h.1.uniq (actsByCharacterDet_of_subQ_indS (π := fun _ => triv _) o.1 q) (SymplecticTransfer.unif v)
    rw [this, e, SymplecticTransfer.norm_unif, ← _root_.zpow_neg_one, residueCard_zpow_cpow, Complex.cpow_neg]; simp
  · have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ v)
    have l0 : Complex.log (SymplecticTransfer.qv v) ≠ 0 := by
      rw [← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ v).le]; exact Complex.ofReal_ne_zero.2 (Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ v)).ne'
    let z : ℂ := -(Complex.log (c (SymplecticTransfer.unif v)) / Complex.log (SymplecticTransfer.qv v))
    have hz : (SymplecticTransfer.qv v : ℂ) ^ (-z) = c (SymplecticTransfer.unif v) := by
      rw [Complex.cpow_def_of_ne_zero q0, neg_neg, mul_div_cancel₀ _ l0, Complex.exp_log (Units.ne_zero _)]
    refine ⟨fun _ => z, subQ_indS_of_one (π := fun _ => triv _) o hc (fun x => ?_) h, fun a => ?_⟩
    · obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow x.ne_zero
      rw [u.val (k := -k) (by rwa [neg_neg]), hk, residueCard_zpow_cpow, Units.val_zpow_eq_zpow_val, ← hz, Complex.cpow_neg]; simp
    · rw [Subsingleton.elim a 0, e, hz]
end LocalCoefficients.BaseChangeRankOne
