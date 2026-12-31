import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.ConstantPolynomialDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.TraitChoice
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Letters
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.Measures
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.LetterPolynomials
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open ArtinSoluble Iwasawa Sh IsLocalRing
variable {p n M : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W A O L N 𝔄 𝔅 ι : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] {C : Ctx F W} {𝔯 : Rings p W}
  [CommRing A] [CommRing O] [Field L] [CharZero L] [AddCommGroup N] [Module O N] [Ring 𝔅] [Algebra O 𝔅] [Ring 𝔄] [Algebra O 𝔄]

namespace ConstantLetters

theorem algHom_map_evp (φ : 𝔄 →ₐ[O] 𝔅) (f : A → O) (v : ι → 𝔄) (Q) : φ (evalWords f v Q) = evalWords f (fun i => φ (v i)) Q := Dv.ringHom_map_evp v Q φ.toRingHom f f fun _ => φ.commutes _

theorem mem_adjoin {v : ι → 𝔅} {b} : b ∈ Algebra.adjoin O (.range v) ↔ ∃ Q, evalWords (RingHom.id O) v Q = b := by
  refine ⟨fun h => ?_, ?_⟩
  · refine Algebra.adjoin_induction ?_ (fun r => ⟨.single [] r, by simp [evalWords, Algebra.smul_def]⟩) ?_ ?_ h
    · rintro _ ⟨i, rfl⟩; exact ⟨.single [i] 1, by simp [evalWords]⟩
    · rintro _ _ - - ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, Finsupp.sum_add_index' (by simp) (by simp [add_smul])⟩
    · rintro _ _ - - ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, Dv.evalPoly_pmul _ v a b⟩
  · rintro ⟨Q, rfl⟩
    exact Subalgebra.sum_mem _ fun _ _ => Subalgebra.smul_mem _ (list_prod_mem (List.forall_mem_map.2 fun i _ => Algebra.subset_adjoin (Set.mem_range_self i))) _

theorem span_letters [CA.IsCNL A] [CA.IsCNL O] {T : F.Lev} (f : A →+* O) [IsLocalHom f] (Φ : (ClassGroupModTorsion T → A) → N)
    (lin : ∀ a l l', CyclicPatchedModules.IsLetter l → CyclicPatchedModules.IsLetter l' → Φ (a • l + l') = f a • Φ l + Φ l') {V : Submodule O N} (fg : V.FG) (mem : ∀ l, CyclicPatchedModules.IsLetter l → Φ l ∈ V)
    {l} (h : CyclicPatchedModules.IsLetter l) : Φ l ∈ Submodule.span O (.range fun φ : LocallyConstant (ClassGroupModTorsion T) ℤ => Φ fun g => φ g) := by
  let 𝓛 : Submodule A (ClassGroupModTorsion T → A) := ⟨⟨⟨{l | CyclicPatchedModules.IsLetter l}, CyclicPatchedModules.IsLetter.add⟩, CyclicPatchedModules.isLetter_const 0⟩, fun c _ h => CyclicPatchedModules.IsLetter.smul h c⟩
  have z : Φ 0 = 0 := by simpa using lin 1 0 0 𝓛.zero_mem 𝓛.zero_mem
  let Ψ : 𝓛 →ₛₗ[f] N := ⟨⟨fun l => Φ l, fun a b => by simpa using lin 1 a b a.2 b.2⟩, fun c a => by simpa [z] using lin c a 0 a.2 𝓛.zero_mem⟩
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (N' := .span O (.range Ψ)) (fg.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun l => mem l l.2)))
    (maximalIdeal_le_jacobson _) (Submodule.span_le.2 (Set.range_subset_iff.2 fun l => ?_)) (Submodule.subset_span ⟨⟨l, h⟩, rfl⟩)
  obtain ⟨r, a, e : Ideal.span _ = _⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal A))
  obtain ⟨U, u⟩ := CyclicPatchedModules.LetterLinearForms.exists_openSubgroup_sub_mem_pow l.2 1
  rw [pow_one, ← e] at u
  obtain ⟨k, hk, s⟩ := (CyclicPatchedModules.LetterLinearForms.sub l.2 (CyclicPatchedModules.LetterLinearForms.step (U := U) fun g => l.1 (Quotient.out g))).exists_sum a u
  have := Fintype.ofFinite (ClassGroupModTorsion T ⧸ U.toSubgroup)
  have : l = ∑ g : ClassGroupModTorsion T ⧸ U.toSubgroup, l.1 (Quotient.out g) • (⟨fun h => Integral.ind U g h, (Dv.letter_int (O := A) (Integral.ind U g)).1⟩ : 𝓛) + ∑ i, a i • (⟨k i, hk i⟩ : 𝓛) := by
    ext g; simpa [Integral.ind] using eq_add_of_sub_eq' (congrFun s g)
  rw [this]; simp only [map_add, map_sum, LinearMap.map_smulₛₗ]
  exact Submodule.add_mem_sup (sum_mem fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Integral.ind U g, rfl⟩))
    (sum_mem fun i _ => Submodule.smul_mem_smul (map_nonunit f _ (e.le (Ideal.subset_span ⟨i, rfl⟩))) (Submodule.subset_span ⟨_, rfl⟩))

theorem exists_lin {X : Type*} [Monoid X] (f : A →+* O) (T : ι → X) (Q : List ι →₀ A) : ∃ w : X →₀ O, ∀ {𝔅 : Type} [Semiring 𝔅] [Module O 𝔅] (m : X →* 𝔅),
    evalLetters id m w = evalWords f (fun i => m (T i)) Q := ⟨Q.sum fun w c => .single (w.map T).prod (f c), fun m =>
  (map_finsuppSum (Finsupp.linearCombination O m) ..).trans (by simp [evalWords, map_list_prod, Function.comp_def])⟩

end ConstantLetters

variable (P : Step C 𝔯 n M) (x : 𝔯.Λ →+* L) (disc : (P.at_ x).disc ≠ 0)
include disc

theorem Step.exists_matrices : ∃ (h : ℕ) (K : ∀ T : F.Lev, (ClassGroupModTorsion T → 𝔯.Λ) → Matrix (Fin h) (Fin h) L),
    (∀ T ≥ C.S, ∀ a l l', CyclicPatchedModules.IsLetter l → CyclicPatchedModules.IsLetter l' → K T (a • l + l') = x a • K T l + K T l') ∧ (∃ c, x c ≠ 0 ∧ ∀ T l i j, x c * K T l i j ∈ x.range) ∧
    ∀ {ι : Type} (T : ι → F.Lev) (l : ∀ i, ClassGroupModTorsion (T i) → 𝔯.Λ) Q, P.Drops x (evalWords x (fun i => P.op x ⊥ (C.katz 𝔯 _ (l i))) Q) ↔ evalWords x (fun i => K _ (l i)) Q = 0 := by
  obtain ⟨h, m, sm, ⟨c, c0, hc⟩, H⟩ := P.exists_inner x disc
  replace H (w : _ →₀ L) : P.Drops x (evalLetters id (P.op x ⊥) w) ↔ evalLetters id m w = 0 := H L (.id L) w
  have same {U V} (s : C.Same U V) : m U = m V := by
    have e : P.op x ⊥ U = P.op x ⊥ V := CategoryTheory.congr_app (s.blockOperator_congr x _ _ _) _
    generalize P.op x ⊥ = o at e H
    have k (w) : P.Drops x (Finsupp.linearCombination L o w) ↔ Finsupp.linearCombination L m w = 0 := H w
    have := (k (.single U 1 - .single V 1)).1 (by
      rw [LinearMap.map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, e, sub_self]; exact (H 0).2 rfl)
    simpa [sub_eq_zero] using this
  refine ⟨h, fun T l => m (C.katz 𝔯 _ l), fun T le => 𝔯.lim.surj.forall.2 fun a l l' h h' => ?_, ⟨c, c0, fun _ _ => hc _⟩, fun T l Q => ?_⟩
  · exact (same (C.katz_linear le h h' a)).trans ((m.map_add (fun i => a i • C.katz 𝔯 _ l i) _).trans (by rw [sm]))
  · obtain ⟨w, e⟩ := ConstantLetters.exists_lin x (fun i => C.katz 𝔯 (n + 1) (l i)) Q
    let o : C.D.Ops (n + 1) C.S 𝔯.R →* CategoryTheory.End (P.cx x ⊥) :=
      ⟨⟨P.op x ⊥, CategoryTheory.congr_app (patchOp_one _ _ _ _ _ fun _ _ h => h.elim) _⟩, fun _ _ => CategoryTheory.congr_app (patchOp_mul ..) _⟩
    exact (iff_of_eq (congrArg (P.Drops x) (e o).symm)).trans ((H w).trans (e m.toMonoidHom).congr_left)

theorem Step.dropping_mul {a} (h : a ∈ P.dropping x) (b) : Dv.pmul a b ∈ P.dropping x ∧ Dv.pmul b a ∈ P.dropping x := by
  obtain ⟨_, K, -, -, H⟩ := P.exists_matrices x disc
  have k (a) : a ∈ P.dropping x ↔ _ := H (fun ν : Name C.S => ν.T) (fun ν g => ν.l g) a
  simp only [k, Dv.evalPoly_pmul, (k a).1 h, zero_mul, mul_zero, and_self]

theorem Step.exists_constant_letters [CA.IsCNL O] (f : 𝔯.Λ →+* O) [IsLocalHom f] {v : Name C.S → 𝔅} (kill : ∀ z ∈ P.dropping x, evalWords f v z = 0) :
    (Submodule.span O (.range v)).FG ∧ ∃ w : DeepModulusLetter C.S 𝔯.Λ → 𝔅, P.Inner x x f w ∧ ∀ (ν : DeepModulusLetter C.S 𝔯.Λ) (μ : Iwasawa O (ClassGroupModTorsion ν.T)), ∃ g : LocallyConstant (ClassGroupModTorsion ν.T) ℤ →₀ O,
      w ν = evalLetters id (fun l => v ⟨ν.T, ν.mdl, l⟩) g ∧ CyclicPatchedModules.integ μ (f ∘ ν.l) = evalLetters id (integral μ) g := by
  obtain ⟨h, K, lin, ⟨c, c0, hc⟩, H⟩ := P.exists_matrices x disc
  let _ := x.toAlgebra
  let _ := f.toAlgebra
  let _ := Algebra.compHom 𝔅 f
  have : IsScalarTower 𝔯.Λ O 𝔅 := .of_algebraMap_eq' rfl
  obtain ⟨V, fg, mem⟩ : ∃ V : Submodule 𝔯.Λ (Matrix (Fin h) (Fin h) L), V.FG ∧ ∀ T l, K T l ∈ V := by
    choose a e using hc
    exact ⟨LinearMap.range ((x c)⁻¹ • Algebra.linearMap 𝔯.Λ L).mapMatrix, Submodule.fg_range _, fun T l => ⟨a T l, Matrix.ext fun i j =>
      (inv_mul_eq_iff_eq_mul₀ c0).2 (e T l i j)⟩⟩
  let u (ν : Name C.S) := (K ν.T fun g => ν.l g, v ν)
  have zero : ∀ z ∈ Algebra.adjoin 𝔯.Λ (.range u), z.1 = 0 → z.2 = 0 := fun z m e => by
    obtain ⟨Q, rfl⟩ := ConstantLetters.mem_adjoin.1 m
    exact (ConstantLetters.algHom_map_evp (.snd 𝔯.Λ _ _) _ u Q).trans (kill Q ((H (fun ν : Name C.S => ν.T) _ Q).2 ((ConstantLetters.algHom_map_evp (.fst 𝔯.Λ _ _) _ u Q).symm.trans e)))
  let 𝔊 := Submodule.span 𝔯.Λ (.range u)
  have uniq {a b} (s : a ∈ 𝔊) (t : b ∈ 𝔊) (e : a.1 = b.1) : a.2 = b.2 := sub_eq_zero.1 (zero _ (Algebra.span_le_adjoin _ _ (𝔊.sub_mem s t)) (sub_eq_zero.2 e))
  have ex (T) (m : IsDeepModulus C.S T) (l) (h : CyclicPatchedModules.IsLetter l) : ∃ b, (K T l, b) ∈ 𝔊 := by
    obtain ⟨z, m, e⟩ := (Submodule.span_le (p := 𝔊.map (.fst ..))).2 (Set.range_subset_iff.2 fun φ => ⟨u ⟨T, m, φ⟩, Submodule.subset_span ⟨_, rfl⟩, rfl⟩)
      (ConstantLetters.span_letters (.id _) (K T) (lin T m.le) fg (fun _ _ => mem ..) h)
    exact ⟨z.2, e ▸ m⟩
  choose! w hw using ex
  have fg' : 𝔊.FG := Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.fst 𝔯.Λ (Matrix (Fin h) (Fin h) L) 𝔅) (fg.of_le ((Submodule.map_span_le ..).2 (Set.forall_mem_range.2 fun _ => mem ..)))
    (Submodule.fg_bot.of_le fun z h => Prod.ext h.2 (uniq h.1 𝔊.zero_mem h.2))
  have fg' := (fg'.map (.snd ..)).span (A := O)
  refine ⟨fg'.of_le (Submodule.span_mono (Set.range_subset_iff.2 fun ν => ⟨u ν, Submodule.subset_span ⟨_, rfl⟩, rfl⟩)), fun ν => w ν.T ν.l, fun Q d => ?_, fun ν μ => ?_⟩
  · let u' (ν : DeepModulusLetter C.S 𝔯.Λ) := (K ν.T ν.l, w ν.T ν.l)
    exact (ConstantLetters.algHom_map_evp (.snd 𝔯.Λ _ _) _ u' Q).symm.trans (zero _ (Algebra.adjoin_le (s := .range u') (Set.range_subset_iff.2 fun ν => Algebra.span_le_adjoin _ _ (hw _ ν.mdl _ ν.letter))
      (ConstantLetters.mem_adjoin.2 ⟨Q, rfl⟩)) ((ConstantLetters.algHom_map_evp (.fst 𝔯.Λ _ _) _ u' Q).trans ((H (fun ν : DeepModulusLetter C.S 𝔯.Λ => ν.T) _ Q).1 d)))
  replace hw := hw _ ν.mdl
  have := ConstantLetters.span_letters f (fun l => (w ν.T l, CyclicPatchedModules.integ μ (f ∘ l))) (fun a l l' h h' => Prod.ext
      (uniq (hw _ ((h.smul a).add h')) (𝔊.add_mem (𝔊.smul_mem a (hw _ h)) (hw _ h')) (lin _ ν.mdl.le a l l' h h')) (by
      rw [show f ∘ (a • l + l') = f a • f ∘ l + f ∘ l' from funext fun _ => by simp, ((h.map f).smul _).integ_add _ (h'.map f), (h.map f).integ_smul]; rfl))
    (fg'.prod Module.Finite.fg_top) (fun l h => ⟨Submodule.subset_span ⟨_, hw l h, rfl⟩, trivial⟩) ν.letter
  have k (φ : LocallyConstant (ClassGroupModTorsion ν.T) ℤ) : w ν.T (fun g => φ g) = v ⟨_, ν.mdl, φ⟩ := uniq (hw _ (Dv.letter_int φ).1) (Submodule.subset_span ⟨⟨_, ν.mdl, φ⟩, rfl⟩) rfl
  simp only [k, Function.comp_def, map_intCast, fun φ => (Dv.letter_int φ).2 μ] at this
  obtain ⟨g, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 this
  exact ⟨g, (congrArg Prod.fst e).symm.trans Prod.fst_sum, (congrArg Prod.snd e).symm.trans Prod.snd_sum⟩

end ArtinAllFields.EF.BlockStep₂
