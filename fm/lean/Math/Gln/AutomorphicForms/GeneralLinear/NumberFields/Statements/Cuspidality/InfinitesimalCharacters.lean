import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Cuspidality.Criteria
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.MainStatements₂.CuspA
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Cuspidal GeneralLinearForms.Cuspidal.Mem GeneralLinearForms.MainStatements₂.Cusps GeneralLinearForms.Main.Top
open GoodField₂ (formProperties_of_good)
open Cusps2 (torus sums)
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

theorem torus_eq (l ζ) : torus l ζ = l.map (ex · ζ) := Multiset.map_congr rfl fun z _ => congrArg Complex.exp (Complex.ext (by simp) (by simp; ring))
theorem torus_inj {l l' : Multiset ℂ} (h : ∀ ζ, (torus l ζ).sum = (torus l' ζ).sum) : l = l' := s_ex.auxiliaryMapInjective (funext fun ζ => by simpa only [torus_eq, tx] using h ζ)
theorem card_eig {d : ℕ} (U : ComplexUnitaryGroup₂ d) : (unitaryMatrixEigenvalues U).card = d := by rw [unitaryMatrixEigenvalues, IsAlgClosed.card_roots_eq_natDegree]; simp
theorem ex_eig {d : ℕ} (l : Multiset ℂ) (h : l.card = d) (ζ) : ∃ U : ComplexUnitaryGroup₂ d, unitaryMatrixEigenvalues U = torus l ζ := by
  obtain ⟨L, rfl⟩ : ∃ L : List ℂ, (L : Multiset ℂ) = l := ⟨l.toList, l.coe_toList⟩
  obtain rfl : L.length = d := h
  refine ⟨⟨diagonal fun i => ex (L.get i) ζ, mem_unitaryGroup_iff.2 ?_⟩, ?_⟩
  · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp [Complex.mul_conj', s_ex.norm]
  · have := roots_conj (V := 1) (by simp) fun i => ex (L.get i) ζ
    rw [conjTranspose_one, one_mul, mul_one] at this
    rw [unitaryMatrixEigenvalues, this, torus_eq, Fin.univ_val_map, Multiset.map_coe]
    exact congrArg _ (List.ext_getElem (by simp) (by simp))
theorem card_exp (P : Isobaric K) (τ) : (P.exponents τ).card = P.rank :=
  (Multiset.card_bind ..).trans (congrArg _ (Multiset.map_congr rfl fun π _ => GeneralLinearForms.Proofs₂.InfinitesimalCharacterCardinality.card_inf τ _ _ ((s_form K).inf π τ)))
theorem exp_add (P Q : Isobaric K) (τ) : (P + Q).exponents τ = P.exponents τ + Q.exponents τ := Multiset.add_bind ..

variable (G : Good K)
include G
theorem exp_eq [Footing] {P : Isobaric K} {γ L} (h : P.roots =ᶠ[cofinite] γ) (k : ExactTransfers.HasIsobaricInfinitesimalCharacter₂ γ L) : P.exponents = L := (exact_transfers_aux_one K).1 _ _ _ _ (hl G P) k h
theorem hl' [Footing] {P : Isobaric K} {γ} (h : P.roots =ᶠ[cofinite] γ) : ExactTransfers.HasIsobaricInfinitesimalCharacter₂ γ P.exponents := (exact_transfers_aux_one K).2.1 _ _ _ (hl G P) h
theorem glob [Footing] : Fields.GlobalAt K := (Footing.fields.1.2.2.2.2 K G).1
theorem lift_inf [Footing] {s m : ℕ} (π : Fin s → CuspidalRep K) (r : UnitaryRep (Compact π) m) (P : Isobaric K) (h : ∀ᶠ v in cofinite, ∀ U : Compact π, (∀ i, Satake {π i} v (unitaryMatrixEigenvalues (U i))) → Satake P v (unitaryMatrixEigenvalues (r U)))
    (τ ζ) (U : Compact π) (e : ∀ i, unitaryMatrixEigenvalues (U i) = torus ((π i).exponents τ) ζ) : unitaryMatrixEigenvalues (r U) = torus (P.exponents τ) ζ := by
  have k := formProperties_of_good G
  simp only [torus_eq] at e ⊢
  refine (glob G).functoriality.2 s (fun i => (π i).form) (fun i => Lifts.eigen k.sum k.level _) m r P.toIsobaricSumUnshifted
    (h.mono fun v h V c => (k.sum.sat ..).2 (h V fun i => (Lifts.sat k.level ..).1 (c i))) τ _ _ (fun i => k.form.inf _ τ) ((k.shift.inf ..).2 ?_) ζ U e
  simp [Isobaric.exponents, Multiset.bind_map]
theorem functor [Footing] {Φ} (f : LanglandsGroupTheory.Forms.IsFunctor Φ) (π : CuspidalRep K) {Q : Isobaric K} (h : Q.roots =ᶠ[cofinite] fun v => Φ (π.roots v)) (τ ζ) :
    torus (Q.exponents τ) ζ = Φ (torus (π.exponents τ) ζ) := by
  obtain ⟨m, r, e⟩ := (s_char (Compact fun _ : Fin 1 => π)).functor π.n ⟨Pi.evalMonoidHom _ 0, continuous_apply 0⟩ Φ f
  obtain ⟨U, hU⟩ := ex_eig (d := π.n) (π.exponents τ) (GeneralLinearForms.Proofs₂.InfinitesimalCharacterCardinality.card_inf τ _ _ ((s_form K).inf π τ)) ζ
  rw [← lift_inf G (fun _ : Fin 1 => π) r Q ?_ τ ζ (fun _ => U) fun _ => hU, ← hU]
  · exact e _
  · filter_upwards [h, Cusps.good (formProperties_of_good G).sum Q] with v h g V c
    exact ⟨g.1, h.trans ((congrArg Φ (single π ▸ (c 0).2)).trans (e V).symm)⟩

theorem infinity [Footing] : Cusps2.Infinity K := by
  have k := formProperties_of_good G
  obtain ⟨τ₀⟩ : Nonempty (K →+* ℂ) := inferInstance
  have cπ (π : CuspidalRep K) (τ) : (π.exponents τ).card = π.n := GeneralLinearForms.Proofs₂.InfinitesimalCharacterCardinality.card_inf τ _ _ ((s_form K).inf π τ)
  refine ⟨card_exp, ?_, fun P => ?_, fun P Q => ?_, fun s m π r P h => ?_, fun π j => ?_, fun π j => ?_⟩
  · have e : unitaryMatrixEigenvalues (1 : ComplexUnitaryGroup₂ 1) = {1} := by simp [unitaryMatrixEigenvalues, charpoly_one, ← Polynomial.C_1, - map_one]
    have this (τ) : (one K).exponents τ = {0} := torus_inj fun ζ => by
      rw [← lift_inf G Fin.elim0 (1 : UnitaryRep _ 1) (one K) (.of_forall fun v _ _ => e ▸ k.lifts.of_one v) τ ζ 1 (·.elim0)]
      exact (congrArg _ e).trans (by simp [torus])
    exact ⟨by rw [← card_exp _ τ₀, this]; rfl, this⟩
  · suffices h : (dual P).card = P.card ∧ ∀ τ, (dual P).exponents τ = (P.exponents τ).map (-·) from ⟨by rw [← card_exp _ τ₀, h.2, Multiset.card_map, card_exp], h⟩
    induction P using Multiset.induction_on with
    | empty =>
      have : dual (0 : Isobaric K) = 0 := (eqv G (dual_ae G 0) .rfl).2 .rfl
      exact this.symm ▸ ⟨rfl, fun _ => rfl⟩
    | cons π P ih =>
      have : dual ({π} + P) = dual {π} + dual P := (eqv G (dual_ae G _) (roots_add (dual {π}) (dual P) ▸ (dual_ae G {π}).add (dual_ae G P) :)).2 (.of_forall fun v => by rw [roots_add]; simp [cj])
      have w := wa_of_cuspidal (cc G π)
      have w' := NoTransfers.weaklyAutomorphic_conj w
      have d := single π ▸ dual_ae G {π}
      rw [← Multiset.singleton_add, this, Multiset.card_add, Multiset.card_add, ih.1]
      refine ⟨congrArg (· + _) ((cd G d).2 ((isCuspidalSystem_iff_pairing_eq_one w').2 ((pairing_eq_of_tr_mul_conj_eq w' w' (.of_forall fun v => ?_)).trans (pairing_self_of_cuspidal (cc G π))))), fun τ => ?_⟩
      · simp [LanglandsGroupStatements.tr, cj, ← map_multiset_sum, mul_comm]
      · rw [exp_add, exp_add, ih.2, Multiset.map_add, single_exp]
        refine congrArg (· + _) (torus_inj fun ζ => ?_)
        rw [functor G Lifts.isFunctor_conj π d]
        simp [torus, ← Complex.exp_conj, neg_add_eq_sub]
  · obtain ⟨L, h, e⟩ := s_ExactTransfers_St_hlP K (glob G).products.1 _ _ _ _ (hl G P) (hl G Q)
    have this (τ) : (tensor P Q).exponents τ = sums (P.exponents τ) (Q.exponents τ) := exp_eq G (tensor_ae k.sum k.lifts .rfl .rfl) h ▸ e (glob G).products.2 τ
    exact ⟨by rw [← card_exp _ τ₀, this]; simp [sums, card_exp], this⟩
  · have := lift_inf G π r P (.of_forall h)
    choose U hU using fun i => ex_eig _ (cπ (π i) τ₀) 0
    exact ⟨by rw [← card_exp _ τ₀, ← card_eig (r U), this τ₀ 0 U hU, torus, Multiset.card_map], this⟩
  · have := functor G (LanglandsGroupTheory.Forms.isFunctor_symmetric j) π (sym_ae k.sum k.lifts j π)
    refine ⟨?_, this⟩
    have := congrArg Multiset.card (this τ₀ 0)
    rw [torus, Multiset.card_map, card_exp] at this
    rw [this]
    change (symmetric j _).card = _
    rw [symmetric, Multiset.card_map, Finset.card_val, Finset.card_univ, Sym.card_sym_eq_choose, Multiset.card_coe, torus, Multiset.card_map, cπ]
  · have this (τ) : (altPow j π).exponents τ = ((π.exponents τ).powersetCard j).map Multiset.sum := torus_inj fun ζ => by
      rw [functor G (LanglandsGroupTheory.Forms.isFunctor_exterior j) π (alt_ae k.sum k.lifts j π)]
      change (exterior j _).sum = _
      simp only [exterior, torus_eq, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def]
      refine congrArg _ (Multiset.map_congr rfl fun a h => ?_)
      clear h
      induction a using Multiset.induction_on with
      | empty => simp [ex]
      | cons z a ih => simp [s_ex.add_l, *]
    exact ⟨by rw [← card_exp _ τ₀, this]; simp [cπ], this⟩

theorem infinityAlong [Footing] [Algebra K E] (GE : Good E) : Cusps2.InfinityAlong K E := by
  obtain ⟨-, R, A, -, h⟩ := Footing.fields
  obtain ⟨l, a⟩ := h K G
  obtain ⟨⟨i, b⟩, -⟩ := a.transfers E GE
  obtain ⟨τ₀⟩ : Nonempty (E →+* ℂ) := inferInstance
  have k := formProperties_of_good G
  have k' := formProperties_of_good GE
  refine ⟨fun P => ?_, fun P => ?_, fun P Q h τ ζ => ?_, fun c P s Q two ne hs h => ?_⟩
  · obtain ⟨L, h, e⟩ := s_ExactTransfers_St_hlR K E b _ _ (hl G P)
    have this (τ) : (baseChange E P).exponents τ = P.exponents (τ.comp (algebraMap K E)) := exp_eq GE (roots_baseChange_eventuallyEq G GE .rfl) h ▸ e (glob G).products.1 (glob G).products.2 i τ
    exact ⟨by rw [← card_exp _ τ₀, this, card_exp], this⟩
  · have := congrFun (exp_eq G (ind_ae G GE .rfl) (s_ExactTransfers_St_hlI K E i _ _ (hl GE P)))
    refine ⟨?_, this⟩
    have s := Finset.sum_congr rfl fun τ (_ : τ ∈ Finset.univ) => congrArg Multiset.card (this τ)
    simp only [Multiset.card_sum, card_exp] at s
    replace s : ∑ _x : K →+* ℂ, (induce K P).rank = ∑ _x : E →+* ℂ, P.rank := s.trans (by convert Finset.sum_fiberwise Finset.univ (fun x : E →+* ℂ => x.comp (algebraMap K E)) fun _ => P.rank)
    simp only [Finset.sum_const, Finset.card_univ, Embeddings.card, smul_eq_mul] at s
    rw [← Module.finrank_mul_finrank ℚ K E, mul_assoc] at s
    rw [Nat.eq_of_mul_eq_mul_left Module.finrank_pos s, mul_comm]
  · obtain ⟨Y, γ, ⟨y, -, s, t, -⟩, -⟩ := l.asai.1 E _ _ (k'.sum.has P).1 (.inl GE)
    simp only [torus_eq]
    refine t _ _ (hl GE P) (hl' G ?_) τ ζ
    filter_upwards [h, y.2, Extension.up (k'.sum.has P).1.2] with v h u w
    obtain ⟨β, x, e⟩ := s v _ w
    have z := ((artin G).1.sat Y γ y).2 v
    exact (Local.Rules.ps_inj fun j => (h j).trans (e j).symm).trans ((z _ x).symm.trans (z _ u))
  · obtain ⟨Y, γ, ⟨y, -, s, t, -⟩, -⟩ := l.asai.2 E c two ne _ _ s (k'.sum.has P).1 (.inl GE) hs
    refine t _ _ (hl GE P) (hl' G ?_)
    filter_upwards [ev_down h, y.2, Extension.up (k'.sum.has P).1.2] with v h u x
    have z := ((artin G).1.sat Y γ y).2 v
    obtain ⟨T, hT, n, -⟩ := s_GodementJacquet_St_fib K E v
    obtain ⟨w, hw⟩ : T.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => by simp [e, two] at n
    obtain rfl := (hT w).1 hw
    refine Eq.trans ?_ (z _ u)
    by_cases o : ∃ w' ≠ w, w' ∈ T
    · obtain ⟨w', d, m⟩ := o
      exact ((h w rfl).1 w' d ((hT w').1 m)).trans (z _ ((s w _ (x w rfl).2).1 w' _ d ((hT w').1 m) (x w' ((hT w').1 m)).2)).symm
    · have : T = {w} := Finset.eq_singleton_iff_unique_mem.2 ⟨hw, fun w' m => by_contra fun d => o ⟨w', d, m⟩⟩
      rw [this, Finset.sum_singleton, (x w rfl).1, one_mul, two] at n
      exact ((h w rfl).2 n).trans (z _ ((s w _ (x w rfl).2).2.1 n)).symm
end GeneralLinearForms.MainStatements₂.CuspA
