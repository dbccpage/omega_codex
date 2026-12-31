import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.DividedDifferences
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Derivations
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Reflection
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LiftingObstruction
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}
  {v : S.primes}
open Fld.Lev BaseChange₃.UnitsAndCharacters

variable (v) in
structure Bases where
  h : ℕ
  η : Fin h → S.U₀
  u : Fin h → S.U
  g : Fin h → Dec v.1
  loc : ∀ i, S.part {v} (u i) = S.loc v.1.place (g i : F.G)
  dual : ∀ i l, S.kummerClass (η i) (g l) = if i = l then 1 else 0
  gen : ∀ M : Subgroup S.H, IsClosed (M : Set S.H) → (∀ x, IsOfFinOrder x → x ∈ M) → (∀ i, S.part {v} (u i) ∈ M) → ∀ x, S.incl v.1 x ∈ M

theorem kummer_eq_zero_of_proj_eq_one (hU : S.HasSplitArtinAndInjectiveUnits) {a} (ha : a ∈ S.U) (h : S.proj v a = 1) {g} (hg : g ∈ Dec v.1) : S.kummerClass a g = 0 :=
  (BaseChange₃.van_kummerClass_iff_of_hypU hU ha v).2 ⟨1, by simp [h]⟩ g hg

theorem exists_unit_proj (l1 : S.L1) {A} (base : F.IsBase (n + 1) A) (wild : Wild v.1) (x : v.1.H) : ∃ a : S.U, S.proj v a = x := by
  obtain ⟨y, e⟩ := surjective_of_chars (p := p) (S.art.comp (S.part {v}ᶜ)).toMonoidHom (fun ξ c z => by
    have van (w) (hw : w ∈ S) (ne : v.1 ≠ F.prime w) (g : F.G) (hg : ↑g ∈ w.D) : ξ (S.toCl g) = 0 := by
      have : S.part {v}ᶜ (S.loc w g) = S.loc w g := S.ext_proj fun u => by
        rcases eq_or_ne u v with rfl | h
        · simp [S.proj_part, loc, S.proj_incl_of_ne ne]
        · simp [S.proj_part, h]
      rw [← S.artin_loc hw g hg, ← this]; exact z _
    obtain ⟨k, e⟩ := l1 _ (comp_mem_homs c) fun w hw d => van w hw fun e =>
      Deep.not_wild (by rw [Deep, e, ← F.mover_smul]; exact d.smul (F.mover_mem w)) wild
    obtain ⟨u, w, ne, -⟩ := (Pres.exists_primes base wild).2
    obtain ⟨g, hg, s⟩ := base.f1 _ w
    obtain rfl : k = 0 := (mul_eq_zero.1 ((congrFun e g).symm.trans (van _ (S.isLevel.2 w) (by simpa using ne.symm) g hg))).resolve_right s
    exact (toCl_surjective _ _).forall.2 fun g => (congrFun e g).trans (zero_mul _)) (S.art (S.incl v.1 x))
  exact ⟨⟨S.incl v.1 x / S.part {v}ᶜ y, S.mem_U.2 (by rw [map_div]; exact div_eq_one.2 e.symm)⟩, by simp [S.proj_part]⟩

theorem nonempty_bases (hS : S.Full) {A} (base : F.IsBase (n + 1) A) (wild : Wild v.1) : Nonempty (Bases v) := by
  obtain ⟨h, q, a, -, -, dual, gen⟩ := Sheet.exists_basis (p := p) v.1.H
  choose u hu using exists_unit_proj hS.l1 base wild
  choose g hg e using fun i => BaseChange₃.ZetaIdealMembership.exists_loc (a i)
  choose η hη using fun i => show ∃ η : S.U₀, ∀ l, S.kummerClass η (g l) = if i = l then 1 else 0 by
    obtain ⟨η, m, k⟩ := BaseChange₃.exists_hom (S := S) (V := {w | w ∈ S ∧ w.IsDeep F.G}) (fun g hg w h => ⟨S.isLevel.1.1 g hg w h.1, h.2.smul hg⟩) (fun _ => id)
      (fun η m z => hS.l1 η m fun w a b => z w ⟨a, b⟩) ((Pi.evalAddMonoidHom _ i).toMultiplicative.comp (q.comp (S.proj v).toMonoidHom))
    refine (SelmerMatrixPencil.exists_unit (BaseChange₃.hypU_of_full hS) m).imp fun x hx l => ?_
    rw [hx, k _ (S.mem_primes.1 v.2) (fun h => Deep.not_wild h.2 wild) _ (hg l), ← e]
    by_cases c : i = l <;> simp [dual, c]
  exact ⟨h, η, fun i => u (a i), fun i => ⟨g i, hg i⟩, fun i => by rw [part_eq, hu, e], hη, fun M c t m =>
    gen (M.comap (S.incl v.1).toMonoidHom) (c.preimage (S.incl v.1).continuous) (fun _ h => t _ (MonoidHom.isOfFinOrder _ h))
      fun i => by have := m i; rwa [part_eq, hu] at this⟩

theorem Bases.kum_eq_sum_dual_bases (β : Bases v) (hU : S.HasSplitArtinAndInjectiveUnits) {a} (ha : a ∈ S.U₀) {x} (hx : x ∈ Dec v.1) : S.kummerClass a x = ∑ i, S.kummerClass a (β.g i) * S.kummerClass (β.η i) x := by
  obtain ⟨ξ, c, e⟩ := exists_additiveCharacter_comp_toCl (S := S) (η := S.kummerClass a - ∑ i, S.kummerClass a (β.g i) • S.kummerClass (β.η i))
    (sub_mem (BaseChange₃.isKummer_kummerClass_of_hypU hU ha.1).1 (sum_mem fun i _ => Submodule.smul_mem _ _ (BaseChange₃.isKummer_kummerClass_of_hypU hU (β.η i).2.1).1))
  let f := (additiveCharacterHom c).comp S.art.toMonoidHom
  have key {y g} (h : S.art y = S.toCl g) : y ∈ f.ker ↔ S.kummerClass a g = ∑ i, S.kummerClass a (β.g i) * S.kummerClass (β.η i) g := by
    change ξ (S.art y) = 0 ↔ _
    rw [h, ← Function.comp_apply (f := ξ) (g := S.toCl), ← e]; simp [sub_eq_zero]
  have al := S.artin_loc (S.mem_primes.1 v.2)
  have : IsFiniteZpModule p (Multiplicative (ZMod p)) := .of_isPGroup (.of_card (n := 1) (by simp))
  rw [← key (al x hx), S.loc_place]
  refine β.gen f.ker (isClosed_singleton.preimage (IsFiniteZpModule.continuous (p := p) f)) (fun y o => ?_) (fun i => ?_) _
  · have o : IsOfFinOrder (S.toCl (S.out (S.art y))) := by rw [S.toCl_out]; exact S.art.toMonoidHom.isOfFinOrder o
    rw [key (S.toCl_out _).symm]; simp [ha.2 _ o, (β.η _).2.2 _ o]
  · rw [β.loc, key (al _ (β.g i).2)]; simp [β.dual]

end ArtinAllFields.EisensteinContinuation₃.WildCollision
