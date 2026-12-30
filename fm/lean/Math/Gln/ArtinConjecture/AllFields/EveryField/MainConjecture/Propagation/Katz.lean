import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.KatzInitial
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.KatzLowering
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Word
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.LargeLevels
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {W A C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (𝒪 : OrdTh E W) [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing C] [ArtinSoluble.CA.IsCNL C] [Algebra A C] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* A}
variable {D 𝒪} {y : Datum (n + 1 + 1) (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1 + 1)) A} {𝒯 : Set (D.Ops (n + 1 + 1) S R × C)} {𝔭 𝔦 : Ideal C} [𝔭.IsPrime] [𝔦.IsPrime]

theorem AtSeed.init (h : AtSeed C x y δ) : AtSeed C x (sub y Fin.castSucc) (δ.pull (S.trunc _)) :=
  { h with
    ok := KatzOperator.sub_datum_valid h.ok _
    nb := KatzOperator.numbered_sub h.nb _
    under := KatzOperator.sub_under h.under fun _ _ => Fld.Lev.trunc_emb ..
    seed := h.seed.trunc
    chain := fun i j e => (Fld.Lev.ratios_trunc (δ.map (algebraMap A C)).centre i j).ge (h.chain i.castSucc j.castSucc e)
    disc := isUnit_of_dvd_unit (map_dvd _ (map_dvd x (KatzOperator.sub_disc Fin.castSuccEmb))) h.disc
    tf := KatzOperator.tors_pull h.tf _
    flat := KatzOperator.flat_pull h.tf h.flat (S.trunc _) (MonoidHom.pi fun i => Pi.evalMonoidHom _ i.castSucc) fun _ => funext fun _ => Fin.snoc_castSucc (α := fun _ => S.H) .. }

theorem HeckeLike.lower (k : HeckeLike D δ 𝒯) (h : AtSeed C x y δ) (b) (𝒪 : OrdTh E W := by assumption) : HeckeLike D (δ.pull (S.trunc _)) (span x (lower D b y 𝒯)) := by
  intro v fx hv j
  obtain ⟨ψ, s⟩ := KatzOperator.exists_sec D h.ok (Fin.last _)
  obtain ⟨l₀, l₁⟩ := s.lowers_hecke h.ok h.large.1 b (fun i => (KatzOperator.exists_zetaKernel_eq_of_isNilpotent (D.kr 𝒪 0) (h.ok.ring i.1).nil).choose) hv
  replace k := k v fx hv
  have e (i g) : (δ.pull (S.trunc _)).chr (S.glob i g) = δ.chr (S.glob i.castSucc g) := (δ.chr_pull _ _).trans (congrArg δ.chr (Fld.Lev.trunc_emb ..))
  rw [Fin.prod_univ_castSucc, ← s.frob h.lim h.under hv] at k
  simp only [e]
  generalize (∏ i : Fin (n + 1), _ : Polynomial A) = P at k ⊢
  rw [mul_sub, mul_one, ← mul_assoc] at k
  induction j with
  | zero => exact (k 0).imp fun t m => ⟨subset_span ⟨_, m.1, l₀⟩, by simpa only [Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, sub_zero] using m.2⟩
  | succ j ih =>
    obtain ⟨u, a, c⟩ := ih
    obtain ⟨t, m, d⟩ := k (j + 1)
    have := InSpan.add (𝒯 := MainConjecturePropagation.lower D b y 𝒯) (fun i => (ψ i (unif (D.pl v i.2))).val) (.mem (t := t) ⟨_, m, l₁ j⟩) a
    simp only [sub_add_cancel] at this
    refine ⟨_, this, ?_⟩
    convert add_mem d (Ideal.mul_mem_left _ (algebraMap A C (x fun i => (ψ i (unif (D.pl v i.2))).val)) c) using 1
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, RingHom.map_sub, RingHom.map_mul]; ring

theorem KatzLike.mono {δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1)) A} {𝒯 𝒯' : Set (D.Ops (n + 1) S R × C)} (k : KatzLike D 𝒪 x δ 𝒯) (le : 𝒯 ⊆ 𝒯') : KatzLike D 𝒪 x δ 𝒯' :=
  fun l h ne => let ⟨la, t, a, m, u⟩ := k l h ne; ⟨la, t, a, le m, u⟩

theorem KatzLike.lower (k : KatzLike D 𝒪 x δ 𝒯) (h : AtSeed C x y δ) (b) : KatzLike D 𝒪 x (δ.pull (S.trunc _)) (lower D b y 𝒯) := by
  intro l hl ne
  obtain ⟨ψ, s⟩ := KatzOperator.exists_sec D h.ok (Fin.last _)
  choose κ hκ using fun i : StageIndex₂ => KatzOperator.exists_zetaKernel_eq_of_isNilpotent (D.kr 𝒪 i.2) (h.ok.ring i.1).nil
  obtain ⟨w, low⟩ := s.lowers_katz h.ok h.large.1 b hκ
  obtain ⟨c, hc⟩ : ∃ c : (S.𝔸 (OO W) (n + 1 + 1))ˣ, δ c = x fun i => algebraMap W _ (w i.2) := by
    obtain ⟨φ, -, e⟩ := h.under
    obtain ⟨c, hc⟩ := (Pi.isUnit_iff.2 fun i : StageIndex₂ => (w i.2).isUnit.map (algebraMap W (Pat.StageRing W (S.Tor (n + 1 + 1)) i.1))).map (Pat.lim W (S.Tor (n + 1 + 1)))
    exact ⟨c, by simp only [hc, e, AlgHom.commutes]⟩
  have hp := CyclicPatchedModules.PolarWords.letter_push (φ := S.trunc (n + 1)) hl
  obtain ⟨f, hf, e⟩ := 𝒪.real.imports.exists_up h.large.1.ample h.large.2.hypP (S.glob (Fin.last _)) (hp.smul c⁻¹.val)
  obtain ⟨la, t, ap, m, u⟩ := k f hf (by
    have : (Pat.real 𝒪.κ).tail (.id (S.Tor (n + 1 + 1))) le_rfl 0 = CyclicPatchedModules.shift (S.glob (Fin.last _)) ((Pat.real 𝒪.κ).katz S) * (Pat.real 𝒪.κ).tail ((S.trunc _).comp (.id _)) le_rfl 0 := by
      rw [CyclicPatchedModules.PolarWords.tail_succ _ _ _ (Nat.zero_le _), CyclicPatchedModules.PolarWords.comp_lower, mul_comm]; rfl
    rw [this, ← hf.integ_conv, e, hp.integ_smul, ← CyclicPatchedModules.PolarWords.map_tail, CyclicPatchedModules.PolarWords.integ_push (φ := S.trunc _) hl, Ideal.unit_mul_mem_iff_mem _ c⁻¹.isUnit]
    exact ne)
  have d := s.approx_down h.lim h.under (D.exists_isEventuallySameKernel 𝒪.κ).choose_spec hκ hf ap
  refine ⟨_, t, ?_, ⟨_, m, low la ap.cls⟩, u⟩
  refine ⟨fun i => Pat.cls_comp (d.cls i) (_ * ·), fun a => ?_⟩
  rw [← Pi.mul_def, x.map_mul, d.lim, ← hc, e]
  exact (δ.map_mul _ _).symm.trans (congrArg δ (c.mul_inv_cancel_left _))

end ArtinAllFields.EF.MC.MainConjecturePropagation
