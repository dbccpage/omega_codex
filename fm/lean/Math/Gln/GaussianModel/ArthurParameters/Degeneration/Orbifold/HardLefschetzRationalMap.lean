import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.LaminationPullback
import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.Averaging
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Main
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.GenericFibre

noncomputable section
namespace ArthurParameters.Cut.Orbifold₂
open RamanujanBound Variety Covering Function MvPolynomial Average RamanujanBound.Hyper
variable {k : Type} [Field k] {X V : Variety k} {Γ κ τ : Type} [Group Γ] {C : X.Covering Γ} {D : V.Covering Γ} (r : Pre X V)

def Pre.toMap : Map V (X.withIrr ⊤ (Ideal.fg_top _)) := ⟨r.ring.toRingHom, r.deg, r.map_mem, le_top.trans ((Ideal.map_top _).ge.trans Ideal.le_radical)⟩

instance : r.toMap.Linear := ⟨r.ring.commutes⟩

theorem Pre.dominant [V.Integral] [IsDomain V.A] [Fintype κ] [Fintype τ] (S : V.System (Option (κ ⊕ τ))) {L : τ → V.A}
    (free : ∀ G : MvPolynomial τ X.A, G.eval₂ r.ring L = 0 → G = 0) (zero : ∑ i, S.val (some (.inr i)) * L i = 0) {i} (n : S.val (some (.inr i)) ≠ 0) :
    (S.params (.empty V)).Dominant (r.comp S.hyperMap).toMap := by
  have : Nonempty τ := ⟨i⟩
  have a : Free r.toMap (fun _ => (.inr () : Empty ⊕ Unit)) L := fun _ _ G _ _ t m => by
    rw [show G = 0 from free G (V.generic_eq_bot.le (V.generic_ideal.ge t))]; exact zero_mem _
  replace a : Free r.toMap (fun _ => (.inr () : Empty ⊕ Unit)) (Sum.elim Empty.elim L) :=
    a.comp (Sum.elim Empty.elim id) (by simp [Injective]) (by simp)
  let e : Option κ ⊕ τ ≃ Option (κ ⊕ τ) := ⟨Sum.elim (Option.map .inl) fun i => some (.inr i),
    fun | none => .inl none | some i => i.map some id, by rintro ((_ | _) | _) <;> rfl, by rintro (_ | _ | _) <;> rfl⟩
  exact (a.hyper S e zero (i := i) (V.generic_eq_bot ▸ n) fun _ => .inr ()).comp (ν' := (Empty ⊕ Unit) ⊕ Empty ⊕ κ ⊕ τ)
    (Sum.elim (fun _ => .inl none) (Sum.elim Empty.elim (Sum.map some .inr)))
    (by simp [Injective]) (by rintro ((⟨⟨⟩⟩ | _) | ⟨⟨⟩⟩ | _ | _) <;> exact ⟨rfl, rfl⟩)

variable [IsAlgClosed k] [IsDomain X.A] [V.Projective] [V.Integral] {r}

theorem Pre.Covers.good [X.Projective] [X.Integral] [D.Smooth] (c : r.Covers C D) {B : V.Params} (h : B.Dominant r.toMap) (w : X.WeakLefschetz₃ C.I) :
    B.Good D.I := by
  have : IsDomain (X.withIrr ⊤ (Ideal.fg_top _)).A := ‹_›
  have : (X.withIrr ⊤ (Ideal.fg_top _)).Integral := .of_isDomain top_ne_bot
  suffices ∀ {K : Type} [Field K] [Algebra k K] {a : B.τ → K}, IsGeneric k a → ((family B).fibre a).WeakLefschetz₃ (D.I.map ((family B).fibreMap a).ring) from
    ⟨Smooth.out, h.integral_fibre isGeneric, this isGeneric⟩
  intro K _ _ a ha
  have := h.integral_fibre ha
  obtain ⟨R, comm⟩ : ∃ R : Pre (X.extend K) ((family B).fibre a), ∀ s, R.ring ((X.extendMap K).ring s) = ((family B).fibreMap a).ring (r.ring s) :=
    ⟨⟨((family B).fibreTo a r.toMap).alg, r.deg, ((family B).fibreTo a r.toMap).map_mem⟩, (family B).fibreTo_extendMap r.toMap⟩
  refine R.weakLefschetz_of_birational (fun s hs => ?_) (fun q => (D.hom _).mem_Z.trans ((c.mem_Z (q.map _ _ comm)).trans (C.hom _).mem_Z.symm)) (w.extend K)
  obtain ⟨y, hy⟩ := ((family B).range_pt_fibre ha.1).superset h.horizontal
  obtain ⟨q, p, n, hp, e⟩ := ha.exists_numerator s.mem
  let π := (Ideal.Quotient.mk y.ideal).comp R.ring.toRingHom
  have := h.coeff_mem ((Ideal.Quotient.mk y.ideal).comp ((family B).fibreMap a).ring) (a := fun v => π (algebraMap K _ (a v)))
    (fun c z => by rw [← generic_ideal, ← hy, Family.mem_pt_fibre]; exact Ideal.Quotient.eq_zero_iff_mem.1 z) (fun v => ?_) (p := p) hp ?_
  · rw [show p = 0 from MvPolynomial.ext _ _ fun m => (this m 1 trivial).elim fun _ e => by rwa [one_pow, one_smul] at e, eval₂_zero, eq_comm] at e
    exact (smul_eq_zero.1 e).resolve_left n ▸ zero_mem _
  · simp only [π, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, ← map_mul]
    exact congrArg _ ((family B).fibre_num a v)
  · have : ((Ideal.Quotient.mk y.ideal).comp ((family B).fibreMap a).ring).comp r.ring.toRingHom = π.comp (X.extendMap K).ring :=
      RingHom.ext fun s => congrArg (Ideal.Quotient.mk y.ideal) (comm s).symm
    refine (congrArg (eval₂ · (fun v => π (algebraMap K _ (a v))) p) this).trans ((eval₂_comp_left π (X.extendMap K).ring _ p).symm.trans ?_)
    rw [e, Algebra.smul_def, map_mul, show π s.val = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (generic_le y hs), mul_zero]

variable (C) in
def HardFree {H : Type} [AddCommGroup H] [Module ℂ H] (ρ : Representation ℂ Γ H) : Prop :=
  ∀ {V : Variety k} [V.Projective] [V.Integral] [IsDomain V.A] {D : V.Covering Γ} [D.Smooth] [D.Small] {r : Pre X V}, r.Covers C D →
    ∀ {κ τ : Type} [Fintype κ] [Fintype τ] (S : V.System (Option (κ ⊕ τ))) (L : τ → V.A), (∀ G : MvPolynomial τ X.A, G.eval₂ r.ring L = 0 → G = 0) →
    ∑ i, S.val (some (.inr i)) * L i = 0 → ∀ i, S.val (some (.inr i)) ≠ 0 → ∀ z ∈ D.Z, V.IsLocalCompleteIntersection z.ideal → S.val none ∈ z.ideal →
    (∀ y, z ≤ y → ∀ b ∉ y.ideal, b * S.val none ∉ y.ideal * z.ideal) → ∀ φ : D.Test ρ, Test.twist S.deg φ = φ → D.against ρ z φ = 0

theorem hardFree [GoodAveraging] [Countable k] (p : ℕ) [Fact p.Prime] [CharP k p] [Formal.IsLocallyFinite k p] {Ω H : Type} [MeasurableSpace Ω]
    [MulAction Γ Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {𝒞 : Colours Ω} [𝒞.Invariant Γ] [Λ : C.IsLamination 𝒞] [IsSymmetric 𝒞 Γ]
    {ρ : Representation ℂ Γ H} (weak : WeaklyContained 𝒞 ρ) : HardFree C ρ := by
  intro V _ _ _ D _ _ r c κ τ _ _ S L free zero i n z hz lci m special φ h
  have := Λ.projective
  have := Λ.integral
  have : Nonempty τ := ⟨i⟩
  have := c.isLamination (𝒞 := 𝒞) ((injective_iff_map_eq_zero _).2 fun a e => by simpa using free (.C a) (by simpa))
  let E := D.comap S.hyperMap
  let π : E.Hom D := D.hom _
  have : E.Smooth := ⟨S.smoothAlong_hyper Smooth.out⟩
  have : E.IsLamination 𝒞 := .of_hom 𝒞 π <| S.hyperMap.surjective_of_le fun x => by
    obtain ⟨s, hs, n⟩ := x.exists_form
    obtain ⟨j, n'⟩ := S.exists_val_notMem x
    obtain ⟨η, H⟩ := S.exists_point (algebraMap _ x.ideal.ResidueField) (i := j) (by simpa) hs (by simpa)
    refine ⟨η, fun a m => ?_⟩
    simpa [linear] using map_dvd constantCoeff (H (.C a) (S.toHyper_C a ▸ S.mem_pt_hyper.1 m))
  have := (c.comp S.hyperMap).good (r.dominant S free zero n) Λ.weakLef
  obtain ⟨i, _, e, ideal⟩ := S.exists_lift m
  have pt y : π.pt (i.pt y) = (V.cutMap z.ideal).pt y := by rw [← e, Map.pt_comp S.hyperMap]
  let j : (D.comap (V.cutMap z.ideal)).Hom E := ⟨i, fun {y} => by rw [π.mem_Z, pt]; exact (D.hom _).mem_Z,
    fun _ _ => (congrArg₂ D.move (pt _) (pt _)).symm⟩
  have gen : generic _ ∈ (D.comap (V.cutMap z.ideal)).Z := (D.hom _).mem_Z.2 (by simpa using hz)
  have : IsDomain (V.cut z.ideal).A := Ideal.Quotient.isDomain _
  rw [against, LinearMap.comp_apply, ← show π.comp j = D.hom _ from Hom.ext congr(($e).ring) congr(($e).deg), Hom.pull_comp,
    j.degreeOn_pull (.of_comp (f := S.hyperMap) (g := i) ((congrArg Map.Embeds e).mpr (Map.embeds_cut _))) gen]
  have bot : (Params.empty V).ideal = ⊥ := by simp [Params.ideal]
  have : (V.cut (Params.empty V).ideal).Integral := by
    convert (inferInstance : (V.cut V.generic.ideal).Integral); rw [bot, generic_eq_bot]
  refine GoodAveraging.out p E 𝒞 weak (S.params (.empty V)) (S.regular_params (Params.Regular.snoc (z := z) (by simp [Params.Regular, RegularSeq])
    fun b n m => special z le_rfl b n (bot.trans_le bot_le m))) _ (j.mem_Z.1 gen) (fun y hy => ?_) _ ?_
  · have l : z ≤ π.pt y := π.le_pt.2 (le_sup_left.trans (ideal.ge.trans hy))
    obtain ⟨_, Q⟩ := lci _ l
    obtain ⟨l, Q, -⟩ := Q.exchange l (t := S.form none) m (special _ l)
    exact ⟨_, ideal ▸ S.equations_params (l := l) (ideal.ge.trans hy) (by rwa [Params.forms_empty])⟩
  rw [Params.theta_sum, Params.theta_comm, Params.theta_single, ← Params.pull_theta _ π, Params.theta_empty]
  simpa only [Fintype.card_option, Nat.add_sub_cancel, Module.End.one_apply] using S.chern_pow_hyper (η := π.pull φ)
    (by rw [← π.pull_chern, Test.chern_eq_zero_iff.2 h, map_zero])

end ArthurParameters.Cut.Orbifold₂
