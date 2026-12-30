import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.SplitLines
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.Jacobi
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.Norm
open Matrix Function
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineAscent
open Lines
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {S' : Site p C A ν} {X : Geo S} {X' : Geo S'} (E : X.Step X') {χ : S.X} {R n : Type} [NormedCommRing R] [Fintype n] [DecidableEq n]
  {Q : n → Marked p} {ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A} {B : S.Blocks} {B' : S'.Blocks} {Δ : X.Kur B} {Δ' : X'.Kur B'} {M : S.Comp ρ} {M' : S'.Comp ρ}

def tilt (o : n) (a : R) : n → R × R := update (fun _ => (1, 0)) o (a, 1)

theorem isLineMat_cj {W : MatRep X.K.toSubgroup ν R} {g l} (h : IsLineMat 1 (W (inc E g)) l 0 0) (a) :
    IsLineMat 1 (W.pull (inc E) (cj E a g)) (l ᵥ* W a⁻¹) 0 0 := by simpa [inc_cj_eq_mul_mul_inv] using h.conj (inv_mul W a)

theorem pull_dual {G G' : Type} [Group G] [Group G'] (W : MatRep G ν R) (ε) (f : G' →* G) :
    (W.dual.twist ε).pull f = (W.pull f).dual.twist (ε.comp f) := by ext; simp

variable {E}

theorem exists_line {γ η} (v : IsSplitPivot E (inc E γ)) (ls : IsSplitLineFamily E (inc E γ) Q) (m : η ∈ core X'.τ) {P : _ → Prop} (h : ∀ᶠ g in D.nd (η * γ), P g) :
    ∃ q, IsSplitLineFamily E (inc E γ) (snoc Q q) ∧ P (inK _ q.φ) := by
  have : ContinuousAt (inK X'.K.toSubgroup) (η * γ).1 :=
    (Topology.IsOpenEmbedding.continuousAt_iff (f := (Subtype.val : X'.K.toSubgroup → _)) X'.K.isOpen.isOpenEmbedding_subtypeVal).1
      (continuous_id.congr (by simp)).continuousAt
  have := (D.tendsto_countableNhds this).comp (D.near_φ (K := X.K))
  rw [inK_coe] at this
  obtain ⟨q, l, h, ne⟩ := ((v.frequently_isSplitLine (map_core (inc E) m)).and_eventually ((this.eventually h).and
    ((D.fresh_ne (Finset.univ.image Q)).filter_mono D.near_le_fresh))).exists
  refine ⟨q, ⟨Sum.forall.2 ⟨ls.ln, fun _ => l⟩, ?_⟩, h⟩
  rintro (i | i) (j | j) g m e
  · rw [ls.inj i j g m e]
  · exact (ne (Q i) (by simp) (by simpa using congrArg Place.char e)).elim
  · exact (ne (Q j) (by simp) (by simpa using congrArg Place.char e.symm)).elim
  · rfl

theorem jacobi_up {γ x' Z l e} (v : IsSplitPivot E γ) (a : Base X' (χ.comp E.φ) (E.above Q) x') (L : B'.Laws) (t : Δ'.IsSelmerProportional M')
    (zero : form (Δ'.D (E.above Q) (χ.comp E.φ) x') Z = 0) (ln : IsLineMat 1 (twr X X.ι χ γ) l 0 0) (he : l ⬝ᵥ e = 1 ∧ twr X X.ι χ γ *ᵥ e = e) :
    ∃ (k b : n × Fin p → _) (c : Fin p → n × Fin p → ν → A),
    (∀ i, k i ∈ sel X' (twr X' X'.ι (χ.comp E.φ)) (X'.T ∪ primes X'.K (E.above Q)) (M'.m (χ.comp E.φ) ∘ S'.vec x') ∧
      ∀ j, slope X' (E.above Q) X'.ι (Z j) j (k i) = 0) ∧
    (∀ i, Continuous (b i) ∧ b i ∈ Coc (((twr X X.ι χ).pull (inc E)).tate (PointedIwasawaAlgebra X' (χ.comp E.φ)))) ∧
    ∀ q, IsSplitLineFamily E γ (snoc Q q) → ∀ j, form (fun J => Δ'.D (E.above (snoc Q q)) (χ.comp E.φ) x' (J.map (new j))) (snoc Z (1, 0)) =
      ∑ i, l ⬝ᵥ tr E (twr X X.ι χ) (sg E ^ j.1) (k i) (inK _ q.φ) * c j i ⬝ᵥ b i (cj E (sg E ^ j.1) (inK _ q.φ)) := by
  obtain ⟨κ, k, b, hk, hb, eq⟩ := a.jacobi L t zero
  rw [twr_comp_eq_pull] at hb eq
  choose u hu using fun j : Fin p => ((eps p (sg E ^ j.1).1).isUnit.map κ).exists_left_inv
  refine ⟨k, b, fun j i => (-u j * (Z i).2) • twr X X.ι χ (sg E ^ j.1) *ᵥ e, fun i => ⟨(hk i).1, (hk i).2.1⟩, fun i => ⟨(hb i).1, (hb i).2.1⟩, fun q ls j => ?_⟩
  have lq : IsSplitLine E γ q := ls.ln (.inr ())
  have s : E.above (snoc Q q) ∘ new j = snoc (E.above Q) ((sg E ^ j.1).1 • q) := funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)
  have al : X'.AreLines (E.above (snoc Q q) ∘ new j) := ⟨ls.above.toIsNew.comp _, fun _ => ls.above.unr _, fun _ => ls.above.frob _⟩
  have eq := eq _ (s ▸ al)
  rw [Marked.smul_φ, inK_conj E lq.φ_mem, Marked.smul_w, Marked.smul_τ, Place.tame_smul,
    Place.tame_conj _ _ (Place.eps_eq_one_of_mem_I lq.std.moving.not_mem_pPlaces lq.std.isTau.1.1), lq.std.tame, mul_one] at eq
  rw [← lq.twr_inK_eq_of_isSplitPivot v, ← inc_inK E lq.φ_mem] at ln he
  rw [← funext (Δ'.sub _ (new j) ls.above _ a.gen x' a.mem), s, ← one_mul (form _ _)]
  nth_rw 1 [← hu j]
  rw [mul_assoc, eq _ (twr X X.ι χ (sg E ^ j.1) *ᵥ e) (isLineMat_cj E ln _) ⟨by rw [← dotProduct_mulVec, mulVec_mulVec, inv_mul, one_mulVec, he.1], by
    rw [MatRep.pull_apply, inc_cj_eq_mul_mul_inv, mulVec_mulVec, ← map_mul, inv_mul_cancel_right, map_mul, ← mulVec_mulVec, he.2]⟩, ← neg_mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dotProduct_mulVec, tr_apply, smul_dotProduct, smul_eq_mul]; ring

theorem relation (F : E.Fine χ) {γ} (v : IsSplitPivot E γ) (ls : IsSplitLineFamily E γ Q) (L : B.Laws) (L' : B'.Laws) (t : Δ.IsSelmerProportional M) (t' : Δ'.IsSelmerProportional M')
    {x y : S.Pos A} {x' y' : S'.Pos A} (a : Base X χ Q x) (a' : Base X' (χ.comp E.φ) (E.above Q) x') (hy : ∀ k, y k ∈ S.Z k.1 χ)
    (hy' : ∀ k, y' k ∈ S'.Z k.1 (χ.comp E.φ)) (art : ∀ Q : n ⊕ Unit → _, X.AreLines Q → X'.AreLines (E.above Q) → ∀ t : _ → A,
      (∑ J, Δ'.D (E.above Q) (χ.comp E.φ) x' J * ∏ i ∈ J, t i.1) * ∑ J, Δ.D Q χ y J * ∏ i ∈ J, t i =
      (∑ J, Δ'.D (E.above Q) (χ.comp E.φ) y' J * ∏ i ∈ J, t i.1) * ∑ J, Δ.D Q χ x J * ∏ i ∈ J, t i)
    {o z} (zero : form (Δ.D Q χ x) (tilt o z) = 0) (u : IsUnit (form (Δ.D Q χ y) (tilt o z)))
    (u' : IsUnit (form (Δ'.D (E.above Q) (χ.comp E.φ) y') (tilt o z ·.1))) :
    ∃ h ∈ sel X (twr X X.ι χ) (X.T ∪ primes X.K Q) (M.m χ ∘ S.vec x), (∀ i, slope X Q X.ι (tilt o z i) i h = 0) ∧
      IsUnit (sf _ Q (X.rows X.ι Q) h (.inr o)) ∧ ∃ k : Fin p → _,
      (∀ j, k j ∈ sel X' (twr X' X'.ι (χ.comp E.φ)) (X'.T ∪ primes X'.K (E.above Q)) (M'.m (χ.comp E.φ) ∘ S'.vec x') ∧
        ∀ i, slope X' (E.above Q) X'.ι (tilt o z i.1) i (k j) = 0) ∧
      ∑ j, tr E (twr X X.ι χ) (sg E ^ j.1) (k j) - h ∘ inc E ∈ Cob ((twr X X.ι χ).pull (inc E)) := by
  obtain ⟨d, hd⟩ := u'.dvd (a := form (Δ.D Q χ y) (tilt o z))
  have der (q) (l : IsSplitLineFamily E γ (snoc Q q)) : form (Δ'.D (E.above Q) (χ.comp E.φ) x') (tilt o z ·.1) = 0 ∧
      form (Δ.D (snoc Q q) χ x) (snoc (tilt o z) (1, 0)) =
        d * ∑ j, form (fun J => Δ'.D (E.above (snoc Q q)) (χ.comp E.φ) x' (J.map (new j))) (snoc (tilt o z ·.1) (1, 0)) := by
    have s (x m) : Δ.D Q χ x = _ := funext (Δ.sub _ .inl l.lines χ F.gen x m)
    have s' (x m) : Δ'.D (E.above Q) _ x = _ := funext (Δ'.sub _ old l.above _ F.gen' x m)
    have un (a : A) : ∀ᶠ z : C in .cofinite, IsUnit (a + z • 1) := (Filter.eventually_cofinite_ne (-IsJet.r (C := C) a)).mono fun z ne =>
      (CrystallineBlocks.isUnit_iff C).2 (by simpa [add_eq_zero_iff_eq_neg'])
    have := letI := FoxCalculus₃.nontriv p C; artin_deriv C un (art _ l.lines l.above) (tilt o z)
    rw [← s x a.mem, ← s y hy, ← s' x' a'.mem, ← s' y' hy'] at this
    exact (this zero u).imp_right fun e => u'.mul_left_cancel (by rw [← e, hd]; ring)
  obtain ⟨γ, rfl⟩ := exists_inc E v.ω
  have ln := twistedRep_isLineMat X X.ι χ v.1
  generalize X.ι ∘ X.ℓ _ = l at ln
  obtain ⟨e, he⟩ := ln.exists_fixed
  obtain ⟨κ, h, b, hh, hb, eq⟩ := a.jacobi L t zero
  obtain ⟨k, b', c, hk, hb', eq'⟩ := jacobi_up v a' L' t'
    ((exists_line v ls (one_mem _) (Filter.eventually_true _)).elim fun q h => (der q h.1).1) ln he
  obtain ⟨mh, sl, f⟩ := hh o
  obtain ⟨cb, mb, e', fix, un⟩ := hb o
  refine ⟨h o, mh, sl, by simpa [f, tilt, form, Finset.prod_boole, ← Finset.eq_univ_iff_forall] using a.isUnit Δ L, ?_⟩
  let ζ : Aˣ := (χ (X.tor (inc E X'.τ))).map (algebraMap C A)
  have hz : (twr X X.ι χ).pull (inc E) X'.τ = ζ.1 • 1 := twistedRep_inertia_eq_scalar X (inc_τ E)
  have ez := eps_τ X' X'.τ_mem
  have eφ := epsChar_eq_one (A := PointedIwasawaAlgebra X χ) (R := A) (X.pivot_triv _ (ls.ln o).pv.1).2
  rw [← inc_inK E (ls.ln o).φ_mem] at fix un eφ
  have res {W : MatRep _ ν A} {h} (c : h ∈ Coc W) : h ∘ inc E ∈ Coc (W.pull (inc E)) := fun x y => c (inc E x) (inc E y)
  have uζ : IsUnit (ζ.1 - (ζ⁻¹).1) := (CrystallineBlocks.isUnit_iff C).2 (by simpa [ζ, sub_eq_zero] using τ_ne F)
  clear_value ζ
  have spans := span_range_twistedRep_eq_top X' (χ.comp E.φ)
  have ck (i : _) : k i ∈ Coc (twr X' X'.ι (χ.comp E.φ)) := (hk i).1.1.1.2
  rw [twr_comp_eq_pull] at spans ck
  have ch : h o ∈ Coc (twr X X.ι χ) := mh.1.1.2
  have sc (s : _) : ((twr X X.ι χ).pull (inc E)).tate (PointedIwasawaAlgebra X' (χ.comp E.φ)) (cj E s X'.τ) = (ζ⁻¹).1 • 1 := tate_scalar
    (by rw [MatRep.pull_apply] at hz ⊢; rw [inc_cj_eq_mul_mul_inv, map_mul, map_mul, hz, Matrix.mul_smul, mul_one, Matrix.smul_mul, mul_inv])
    (by rw [show (cj E s X'.τ).1 = s.1 * X'.τ * s.1⁻¹ from rfl]; simp [ez]) ζ.inv_mul
  have eτ := epsChar_eq_one (A := PointedIwasawaAlgebra X χ) (R := A) (eps_τ X (inc_τ E))
  have mb := res mb
  rw [← MonoidHom.comp_apply] at eτ eφ
  rw [MatRep.tate, pull_dual] at mb
  have := CrystallineBlocks.isLocalRing C A
  have key := absorb (m := Fin p × n × Fin p) (γ := γ) hz eτ uζ spans he.1 (res ch) (fun i => tr_mem_cocycles E (ck i.2) (sg E ^ i.1.1)) mb eφ fix un
    fun i => (aff (hb' i.2).2 (cj E (sg E ^ i.1.1)) (sc _) (c i.1 i.2) γ).smul (-d)
  obtain ⟨w, hw⟩ := key fun η m => by
    have ci : Continuous (inc E) := continuous_subtype_val.subtype_mk _
    have cc (a : _) : Continuous (cj E a) := ((IsTopologicalGroup.continuous_conj a).comp ci).subtype_val.subtype_mk _
    obtain ⟨q, lq, e1, e2⟩ := exists_line v ls m ((D.eventually_eq ((mh.1.1.1.prodMk cb).comp ci).continuousAt).and
      (Filter.eventually_all.2 fun j : Fin p => Filter.eventually_all.2 fun i =>
        D.eventually_eq (((hk i).1.1.1.1.prodMk (hb' i).1).comp (cc (sg E ^ j.1))).continuousAt))
    have l1 : IsSplitLine E _ q := lq.ln (.inr ())
    simp only [Function.comp, Prod.mk.injEq, inc_inK E l1.φ_mem] at e1 e2
    rw [← l1.twr_inK_eq_of_isSplitPivot v] at ln he
    have := eq q lq.lines l e ln he
    rw [Fintype.sum_eq_single o fun i ne => by simp [tilt, ne], l1.std.tame, (der q lq).2, ← neg_eq_iff_eq_neg] at this
    simp only [eq' q lq, tr_apply, e1, e2, map_one, show (tilt o z o).2 = 1 by simp [tilt], one_mul] at this
    refine this.symm.trans ?_
    rw [Fintype.sum_prod_type (α₁ := Fin p), ← neg_mul]
    simp only [Finset.mul_sum, tr_apply, mul_left_comm (-d)]
  refine ⟨fun j => ∑ i, w (j, i) • k i, fun j => ⟨sum_mem fun i _ => Submodule.smul_mem _ _ (hk i).1, fun i => by simp [(hk _).2]⟩, ?_⟩
  rw [Fintype.sum_prod_type] at hw
  simpa only [map_sum, map_smul] using hw

end ArtinSoluble.L.Crys.CrystallineAscent
