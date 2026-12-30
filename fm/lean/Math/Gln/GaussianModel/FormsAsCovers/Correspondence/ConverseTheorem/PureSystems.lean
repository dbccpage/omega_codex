import Gln.GaussianModel.LanglandsGroup.TransferCountabilityGerms
import Gln.GaussianModel.LanglandsGroup.Models.Main

namespace FormsAsCovers.Close.Converse

open NumberField IsDedekindDomain Filter Topology GaussianFoundations.SlidingFunctions Weights.Statement
open SteinbergRankThree.Full (Copy)

variable (K : Type) [Field K] [NumberField K]

theorem exists_copy : ∃ (c : Copy K) (e : c.k ≃+* K), ∀ v, (c.place v).asIdeal = v.asIdeal.comap (RingOfIntegers.mapRingHom e.toRingHom) := by
  let Ω := AlgebraicClosure K
  have E : Ω ≃+* Qbar :=
    have : IsAlgClosure ℚ Qbar := AlgebraicClosure.instIsAlgClosure ℚ
    have : IsAlgClosure ℚ Ω := ⟨inferInstance, .trans ℚ K Ω⟩
    (IsAlgClosure.equiv ℚ Ω Qbar).toRingEquiv
  obtain ⟨k, e, val⟩ : ∃ (k : IntermediateField ℚ Qbar) (e : K ≃+* k), ∀ x, e x = E (algebraMap K Ω x) :=
    let i := (E.toRingHom.comp (algebraMap K Ω)).toRatAlgHom
    ⟨i.fieldRange, (AlgEquiv.ofInjectiveField i).toRingEquiv, fun _ => rfl⟩
  have : NumberField k := .of_ringEquiv K _ e
  let r : k.fixingSubgroup →* NumberFieldGaloisGroup K := .mk' (fun σ => .ofRingEquiv (f := E.trans (σ.1.toRingEquiv.trans E.symm)) fun x =>
    E.symm_apply_eq.2 (by change σ.1 (E _) = _; rw [← val]; exact σ.2 (e x))) fun σ τ => AlgEquiv.ext fun _ =>
      congrArg (E.symm <| σ.1 ·) (E.apply_symm_apply _).symm
  have app σ x : E (r σ x) = σ.1 (E x) := E.apply_symm_apply _
  let o := RingOfIntegers.mapRingEquiv e
  let O := RingOfIntegers.mapRingEquiv E
  let t := HeightOneSpectrum.equivOfRingEquiv o
  have norm v : normOf (t v) = ResidueFieldSize v :=
    (Nat.card_congr (Ideal.quotientEquiv v.asIdeal (t v).asIdeal o (Ideal.map_comap_of_equiv _).symm).toEquiv).symm
  have smul (σ : k.fixingSubgroup) x : O (r σ • x) = σ.1 • O x := RingOfIntegers.ext (app σ x)
  have lies {v} {𝔓 : Ideal (𝓞 Qbar)} (h : 𝔓.LiesOver (t v).asIdeal) : (𝔓.comap O).LiesOver v.asIdeal := ⟨Ideal.ext fun x => by
    have : O (algebraMap _ _ x) = algebraMap _ _ (o x) := RingOfIntegers.ext (val x).symm
    rw [Ideal.mem_comap, Ideal.mem_comap, this, ← Ideal.mem_comap, ← Ideal.under_def, ← h.over]
    exact iff_of_eq (congrArg (· ∈ v.asIdeal) (o.symm_apply_apply x).symm)⟩
  suffices c : ContinuousAt r 1 from ⟨⟨k, e.toAddEquiv.toLinearEquiv (map_rat_smul e) |>.finrank_eq.symm, t, norm, ⟨r, continuous_of_continuousAt_one r c⟩,
    fun ⟨𝔓, _, l, h⟩ => ⟨_, inferInstance, lies l, fun x => show O (r _ • x - _) ∈ 𝔓 by simpa [smul, norm] using h (O x)⟩,
    fun ⟨𝔓, _, l, h⟩ => ⟨_, inferInstance, lies l, fun x => show O (r _ • x - _) ∈ 𝔓 by simpa [smul] using h (O x)⟩⟩, e.symm, fun _ => rfl⟩
  rw [ContinuousAt, map_one]
  intro U m
  obtain ⟨F, _, sub⟩ := (krullTopology_mem_nhds_one_iff K Ω U).1 m
  let b := Module.finBasis K F
  have : ∀ᶠ σ : k.fixingSubgroup in 𝓝 1, ∀ i, σ.1 (E (b i)) = E (b i) := eventually_all.2 fun i =>
    have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
    ((stabilizer_isOpen_of_isIntegral (K := ℚ) (E (b i))).preimage continuous_subtype_val).mem_nhds rfl
  refine mem_map.2 (this.mono fun σ h => ?_)
  have : (r σ).toLinearMap ∘ₗ F.val.toLinearMap = F.val.toLinearMap := b.ext fun i => E.injective ((app ..).trans (h i))
  exact sub fun x => congr($this x)

variable {K} {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (h : LanglandsGroupTheory.Equipped L) (Θ : GaussianFoundations.Integers.Theta L)
include h

open GaussianFoundations.SlidingFunctions.Systems in
theorem represents_pure {d} {α : Place K → Multiset ℂ} : SteinbergRankThree.Full.IsPure d α → LanglandsGroupTheory.Represents Θ α := by
  rintro ⟨unit, M, _, _, Q, ρ, e, w, sys, roots⟩
  obtain ⟨c, i, under⟩ := exists_copy K
  obtain ⟨ι, x, char, -, mot, eig⟩ := SteinbergRankThree.Full.exists_motives c sys e
  have key (s : Multiset (_ → ℂ)) (mot : ∀ u ∈ s, IsMotive ι c.k.fixingSubgroup u) :
      LanglandsGroupTheory.Represents Θ fun v : Place K => (s.bind (eigen · (frobAt (c.place v)).1)).map fun z : ℂ => z / ‖z‖ := by
    induction s using Multiset.induction with
    | empty =>
      obtain ⟨_, _, Λ, -⟩ := h.character (E := K) Θ ⟨1, rfl⟩
      exact ⟨_, _, Λ, LanglandsGroupTheory.Forms.represents_iff.2 ⟨_, LanglandsGroupTheory.Forms.isSpectrum_zero, by simp⟩⟩
    | cons u s ih =>
      obtain ⟨⟨_, sys, m⟩, rest⟩ := Multiset.forall_mem_cons.1 mot
      obtain ⟨S, rfl⟩ := sys.exists_system rfl
      obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
      simp only [Multiset.cons_bind, Multiset.map_add]
      refine .add (h.of_origins Θ fun O => LanglandsGroupTheory.Motivic.represents O.codes i U fun w weight => ?_) (ih rest)
      filter_upwards [c.place.injective.tendsto_cofinite.eventually S.eventually_goodAt] with v good σ frob
      rw [← show c.place v = SteinbergRankThree.primeUnder i.toRingHom v from HeightOneSpectrum.ext (under v)] at frob
      refine Multiset.map_congr (.trans (eigen_congr ((((System.goodAt_iff.1 good).isGood ι).of_mem (S.isChar ι) U.char_mem).frobAt_pow
        U.isMotive.isChar.mem_classes (Ideals.isFrobAt_frobAt _) frob)) (eigen_char U.ρ σ)) fun z m => ?_
      rw [weight _ σ good frob z m, c.normOf_eq]; rfl
  refine (key _ mot).congr ?_
  filter_upwards [eig, roots, unit] with v eig roots unit
  rw [← char.eigen_eq_bind (frobAt _).2, eig _ (Ideals.isFrobAt_frobAt _), roots, Multiset.map_map]
  have : ResidueFieldSize v ≠ 0 := (GaussianFoundations.Ideles.one_lt_pnorm v).ne_bot
  exact (Multiset.map_congr rfl fun z m => by simp [unit z m, abs_of_nonneg, this]).trans (Multiset.map_id _)

end FormsAsCovers.Close.Converse
