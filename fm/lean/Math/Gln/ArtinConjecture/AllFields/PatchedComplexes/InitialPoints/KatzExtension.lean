import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Main
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Ends.ModulesToSheet
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Statement
set_option maxHeartbeats 400000
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}

theorem val_close {A : Type} [CommRing A] {x : A →+* R} {Y : Cx A} {z : End Y} {j} (h : OperatorCalculus.Cuts x z j) (bot : OperatorCalculus.ideal x z j = ⊥) :
    ∃ c, IsUnit (x c) ∧ ∀ {𝔟 : Ideal A} {f g : Y ⟶ Y} {r s}, f - g ∈ 𝔟 • (⊤ : Submodule A (Y ⟶ Y)) → OperatorCalculus.Val x z j f r → OperatorCalculus.Val x z j g s →
      ∃ b ∈ 𝔟, x c * (r - s) = x b := by
  obtain ⟨c, u, y, φ, e, v⟩ := h.exists_coeff
  refine ⟨c, .of_mul_eq_one_right u e, fun {𝔟 f g r s} m a b => ⟨φ ((f.f j).hom y - (g.f j).hom y),
    (Ideal.mul_top 𝔟).le ((OperatorCalculus.Mod.Sm.map m ⟨⟨fun f => (f.f j).hom y, fun _ _ => rfl⟩, fun _ _ => rfl⟩).map φ), ?_⟩⟩
  rw [val_unique a (v f) bot, val_unique b (v g) bot, ← mul_sub, mul_left_comm, ← mul_assoc, e, one_mul, map_sub, map_sub]

theorem eq_zero_of_close {A : Type} [CommRing A] [IsCNL A] (x : A →+* R) {r : R} (h : ∀ k : ℕ, ∃ b ∈ maximalIdeal A ^ k, r = x b) : r = 0 := by
  obtain ⟨a, -, rfl⟩ := h 0
  refine AdicCompletionLimits.mem_of_forall (J := RingHom.ker x) (maximalIdeal_le_jacobson _) fun k => ?_
  obtain ⟨b, m, e⟩ := h k
  exact Submodule.mem_sup.2 ⟨_, (RingHom.sub_mem_ker_iff x).2 e, b, m, sub_add_cancel _ _⟩

theorem exists_dense (δ : S.Tor N →ₜ* Γ) {l : T.LevelClassGroup → Iwasawa O Γ} (h : IsLetter l) (k : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (b : ι → Iwasawa O Γ)
    (m : ι → T.LevelClassGroup → S.𝔸 O N), (∀ i, IsLetter (m i)) ∧ ∀ g, l g - ∑ i, b i * (push O δ ∘ m i) g ∈ maximalIdeal _ ^ k := by
  classical
  obtain ⟨U, e⟩ := h k
  refine ⟨T.LevelClassGroup ⧸ U.toSubgroup, .ofFinite _, fun a => l a.out, fun a g => if QuotientGroup.mk g = a then 1 else 0,
    fun a _ => ⟨U, fun g u m => by simp only [QuotientGroup.mk_mul_of_mem (s := U.toSubgroup) g m, sub_self, zero_mem]⟩, fun g => ?_⟩
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
  simpa [apply_ite (push O δ), hu] using sub_mem_comm_iff.1 (e g u u.2)

variable (H : Pa.Imports) (hS : S.Large) {𝔰 : Ideal (S.𝔸 O (n + 1))}
include H hS

theorem katz_raise {z} {θ : S.BoundedMeasures 𝔰} (h : Pa.IsSeedWord (.id _) 𝔰 z) (k : Pa.IsKatzOf (fun _ => true) z θ) (hT : T.Large) (le : S ≤ T)
    {V : F.Lev} (hV : T ≤ V) [IsLocalRing R] [IsArtinianRing R] {δ : T.Tor (n + 1) →ₜ* Γ} (χ : V.LevelClassGroup →ₜ* Γ) {y : Pt O Γ R}
    (o : Pa.toEnds.IsPointOfLocus (fun _ => true) (y.pull δ)) (unr : T.Unr S (y.pull δ)) (reg : T.IsRegularPt (y.pull δ).centre)
    {ι} (hι : ι = S.toTor T (n + 1) le_rfl) (o₀ : Pa.toEnds.IsPointOfLocus (fun _ => true) ((y.pull δ).pull ι)) (c : ((y.pull δ).pull ι).centre ≤ 𝔰)
    (roots : ∀ w ∈ T, w ∉ S → ∀ φ, w.IsFrob F.G φ →
      Pa.toEnds.hecke ((y.pull δ).pull ι) (F.prime w) = ∏ i, (1 - Polynomial.C ((y.pull δ).chr (T.emb i (T.loc w φ)) : R) * Polynomial.X)) :
    ∃ θ' : T.BoundedMeasures (y.pull δ).centre, Pa.toEnds.IsKatz θ' ∧ Associated (θ'.val V (y.pull (δ.coprod χ))) (θ.val V (y.pull ((δ.comp ι).coprod χ))) := by
  have w := word_push h (δ := ι) (by rw [hι]; exact par_toTor le par_id) o₀.1.1 c
  obtain ⟨z', h', t⟩ := raise H hS hT le (δ := .id _) (δ₀ := ι) (x := y.pull δ) par_id hι (by rwa [Pt.pull_id]) (by rwa [Pt.pull_id])
    (by rwa [Pt.pull_id]) o₀ roots w
  obtain ⟨u, un, t⟩ := t V hV
  obtain ⟨θ', k'⟩ := exists_katzOf H hT h' fun _ => true
  refine ⟨θ', isKatz H hT h' k', .trans (.of_eq ?_) (associated_unit_mul_left _ _ un)⟩
  have n₀ := IsEisensteinNeighbourhoodPoint.of_le o₀.1 c
  choose v hv using (cuts_push H hS.polar h (fun _ => true) n₀).exists_val
  rw [Pt.pull_pull] at n₀
  have n₁ := IsEisensteinNeighbourhoodPoint.of_le o.1 le_rfl
  obtain ⟨i₀, p₀⟩ := val_push H hS.polar h (fun _ => true) δ rfl n₀
  obtain ⟨i₁, p₁⟩ := val_push H hT.polar h' (fun _ => true) δ (δ := .id _) (δ' := δ) rfl n₁
  rw [pushWord_id] at i₁ p₁
  rw [ideal_on_topDeg_eq_T_pull H hS.polar (ad_of_word w), o₀.2] at i₀
  rw [ideal_on_topDeg_eq_T_pull H hT.polar (ad_of_word h'), Pt.pull_id, o.2] at i₁
  obtain ⟨c₀, u₀, k₀⟩ := val_close (cuts_push H hS.polar h _ n₀) i₀
  obtain ⟨c₁, u₁, k₁⟩ := val_close (cuts_push H hT.polar h' _ n₁) i₁
  refine sub_eq_zero.1 ((u₀.mul u₁).mul_right_eq_zero.1 (eq_zero_of_close y fun j => ?_))
  have lt := letter_of (O := O) χ
  have sv := le.trans hV
  obtain ⟨κ, _, b, m, hm, d⟩ := exists_dense δ lt j
  have v₂ (i) := hv ((Pa.ch ι).Z _ V (m i))
  obtain ⟨l₀, v₀⟩ := val_sum H hS sv .univ b (fun i => PolarWords.letter_push (φ := δ) (hm i)) (fun i => p₀ V sv (hm i) (v₂ i)) fun _ => rfl
  obtain ⟨-, v₁⟩ := val_sum H hT hV .univ b (fun i => PolarWords.letter_push (φ := δ) (hm i)) (fun i => p₁ V hV (hm i) (t (hm i) (v₂ i))) fun _ => rfl
  obtain ⟨b₀, m₀, e₀⟩ := k₀ (H.Z_sub_mem hS.1.ample (isSupport_ends _) sv lt l₀ d) (val_of H hS h k sv n₀ χ) v₀
  obtain ⟨b₁, m₁, e₁⟩ := k₁ (H.Z_sub_mem hT.1.ample (isSupport_ends _) hV lt l₀ d) (val_of H hT h' k' hV n₁ χ) v₁
  refine ⟨_, sub_mem (Ideal.mul_mem_left _ c₀ m₁) (Ideal.mul_mem_left _ (c₁ * push O δ u) m₀), ?_⟩
  simp only [map_sub, map_mul, ← e₀, ← e₁, Pt.pull_apply, mul_left_comm (y (b _)), ← Finset.mul_sum]; ring

theorem extends_of_agree {z} {θ θ₁ : S.BoundedMeasures 𝔰} (h : Pa.IsSeedWord (.id _) 𝔰 z) (k : Pa.IsKatzOf (fun _ => true) z θ) (A : AdicCompletionLimits.Agree Pa.toEnds θ θ₁) :
    Pa.toEnds.theory.Extends θ₁ := by
  rintro T d hT V dV R _ _ _ y o unr reg _ rfl o₀ reg₀ le
  have P := partI H
  have t := AdicCompletionLimits.onT (P.atLevel hT n) o
  have t₀ := AdicCompletionLimits.onT (P.atLevel hS n) o₀
  have on {S : F.Lev} (hS : S.Large) {x : Pt O (S.Tor (n + 1)) R} (t : AdicCompletionLimits.IsPointOfTheory Pa.toEnds x) : Pa.toEnds.IsPointOfLocus (fun _ => true) x :=
    ⟨AdicCompletionLimits.nil_of_isArtinianRing t.1.2, (P.gives.T_eq hS x (AdicCompletionLimits.nil_of_isArtinianRing t.1.2)).symm.trans t.2⟩
  have r := ((P.theory.level hS hT d.le _ o.1 unr _ rfl o₀.1 reg reg₀).on_iff.1 o).2
  obtain ⟨θ', K, a⟩ := katz_raise H hS h k hT d.le dV.le (δ := .inl _ V.LevelClassGroup) (y := y) (.inr _ _) (on hT t) unr reg rfl (on hS t₀) le
    fun w a b φ c => (P.gives.hecke_eq hS _ (on hS t₀) w b).symm.trans (r w a b φ c)
  obtain ⟨θ₂, K, A'⟩ := AdicCompletionLimits.exists_katz P hT K
  refine ⟨θ₂, K, .trans (.of_eq ((A'.eq rfl t le_rfl).trans (congrArg _ ?_))) (a.trans (.of_eq (.trans (congrArg _ ?_) (A.eq (AdicCompletionLimits.fst_prodMap ..) t₀ le).symm)))⟩
  · exact y.pull_id.symm.trans (congrArg _ (ContinuousMonoidHom.ext fun _ => by simp))
  · exact congrArg _ (ContinuousMonoidHom.ext fun _ => by simp)

theorem exists_extends (s : S.IsSeedPt 𝔰) : ∃ θ : S.BoundedMeasures 𝔰, Pa.toEnds.theory.IsKatz θ ∧ Pa.toEnds.theory.Extends θ := by
  have h := seedWord_spec H hS.polar s
  obtain ⟨θ, k⟩ := exists_katzOf H hS h fun _ => true
  exact (AdicCompletionLimits.exists_katz (partI H) hS (isKatz H hS h k)).imp fun _ => And.imp_right (extends_of_agree H hS h k)

end ArtinAllFields.CyclicPatchedModules.Sd
