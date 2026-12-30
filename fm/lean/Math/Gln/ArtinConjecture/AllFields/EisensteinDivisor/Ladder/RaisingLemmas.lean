import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolVanishingDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.DescentAlgebra
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Level
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinLadder.Desc
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} [IsLocalRing R] {x : Pt O (S.Tor (n + 1)) R} {z : Sd F O n}

theorem famIdeal_eq_bot {R : Type} [CommRing R] {x : Pt O (S.Tor (n + 1)) R} {I : Finset (Fin (n + 1))} :
    (S.famIdeal O fun _ => I).map x = ⊥ ↔ ∀ a ∈ S.U, ∏ i ∈ I, x.chr (S.emb i a) = 1 := by
  have (a : S.H) : S.torusElementOfFamily (fun _ => I) a = ∏ i ∈ I, S.emb i a := by
    rw [torusElementOfFamily_const]; ext j; simp [Fld.Lev.Sd.emb_apply]
  rw [Ideal.map_eq_bot_iff_le_ker, famIdeal, Pt.augIdeal_le_ker, Set.forall_mem_image]
  simp only [this, map_prod]; rfl

section
variable (P : Th.ComplexesTheorems) (hS : S.Large) (h : S.IsChart x)
include P hS h

theorem not_le (j : Fin n) : ¬ (S.famIdeal O fun _ => Finset.Ici j.succ).map x ≤ Th.sheet x := by
  intro le
  choose a _ ha using fun j : Fin n => h.near.seed.exists_isT hS j.succ
  refine (P.regular hS h ha (Set.Ioi j.succ)).2 j.succ (by simp) (Ideal.mem_sup_left ?_)
  set J := Th.sheet x ⊔ Ideal.span ((Fin.cons (p : R) fun j => (x.chr (S.emb j.succ (a j)) : R) - 1 : Fin (n + 1) → R) '' Set.Ioi j.succ)
  have k {I : Ideal (S.𝔸 O (n + 1))} (l : I.map x ≤ J) : I ≤ RingHom.ker (x.map (Ideal.Quotient.mk J)) :=
    fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (l (Ideal.mem_map_of_mem _ m))
  have := famIdeal_eq_bot.1 ((Ideal.map_eq_bot_iff_le_ker _).2 (k (le.trans le_sup_left))) _ (ha j).1
  rw [Finset.prod_eq_single_of_mem j.succ (by simp)] at this
  · rw [Fin.cons_succ, ← Ideal.Quotient.eq]; exact congrArg Units.val this
  · refine fun i m ne => IU_le_ker_iff.1 (k ((P.globalCharacterIdeal_le_sup_span hS h.near ha i).trans (sup_le_sup_left (Ideal.span_mono ?_) _))) _ (ha j).1
    rintro _ ⟨l, m', rfl⟩
    exact ⟨l.succ, (lt_of_le_of_ne (Finset.mem_Ici.1 m) ne.symm).trans_le m', by simp⟩

theorem primary {c : R} (hc : c ∉ Th.sheet x ⊔ (S.eis O _).map x) (k : ℕ) : RegMod c (Th.sheet x ⊔ (S.eis O _).map x ^ k) := by
  choose a _ ha using fun j : Fin n => h.near.seed.exists_isT hS j.succ
  have := h.noetherian
  have reg := (P.regular hS h ha .univ).1
  have seq := P.mem_of_mul_mem hS h.near h.flat ha
  set t : Fin (n + 1) → R := Fin.cons (p : R) fun j => (x.chr (S.emb j.succ (a j)) : R) - 1
  have e : Th.sheet x ⊔ (S.eis O _).map x = Th.sheet x ⊔ Ideal.span (t '' .univ) := by
    refine le_antisymm (sup_le le_sup_left (Ideal.map_le_iff_le_comap.2 (sup_le ?_ (iSup_le fun i => ?_)))) (sup_le_sup_left (Ideal.span_le.2 ?_) _)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨0, trivial, by simp [t]⟩)
    · refine Ideal.map_le_iff_le_comap.1 ((P.globalCharacterIdeal_le_sup_span hS h.near ha i).trans (sup_le_sup_left (Ideal.span_mono ?_) _))
      rintro _ ⟨l, -, rfl⟩; exact ⟨l.succ, trivial, by simp [t]⟩
    · have := eis_le_iff.1 (Ideal.le_comap_map (I := S.eis O (n + 1)) (f := x))
      rintro _ ⟨i, -, rfl⟩
      induction i using Fin.cases with
      | zero => simpa [t] using this.1
      | succ j => simpa [t, Pt.coe_chr] using this.2 j.succ _ (ha j).1
  have e' : Th.sheet x ⊔ (S.eis O _).map x ^ k = Th.sheet x ⊔ Ideal.span (t '' .univ) ^ k := by
    have := congrArg (Ideal.map (Ideal.Quotient.mk (Th.sheet x))) e
    simp only [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq] at this
    rw [← Ideal.comap_map_quotientMk, ← Ideal.comap_map_quotientMk, Ideal.map_pow, Ideal.map_pow, this]
  rw [e']; rw [e] at hc
  have pr := (Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocalRings.isDomain (R ⧸ Th.sheet x ⊔ Ideal.span (t '' .univ)))
  exact regMod_pow seq (fun b m => (pr.mem_or_mem m).resolve_left hc) k

theorem mem_of_flat {B : Type} [CommRing B] [IsLocalRing B] {g : R →+* B} (hg : g.Flat) (h' : S.Near (x.map g)) {k : ℕ} {b}
    (m : g b ∈ Th.sheet (x.map g) ⊔ (S.eis O _).map (x.map g) ^ k) : b ∈ Th.sheet x ⊔ (S.eis O _).map x ^ k := by
  have e (k : ℕ) : Th.sheet (x.map g) ⊔ (S.eis O _).map (x.map g) ^ k = (Th.sheet x ⊔ (S.eis O _).map x ^ k).map g := by
    rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_map, (P.atLevel hS n).sheet_map x g h.near h']; rfl
  by_contra nb
  let _ := g.toAlgebra
  have : Module.Flat R B := hg
  have : (1 : B) ∈ (Th.sheet x ⊔ (S.eis O _).map x ^ 1).map g := FlatColon.mem (I := Th.sheet x ⊔ (S.eis O _).map x ^ k) (a := b)
    (fun c m => by rw [pow_one]; by_contra hc; exact nb (primary P hS h hc k b (mul_comm b c ▸ m))) (by rw [mul_one]; exact (e k).le m)
  rw [← e, pow_one] at this
  exact (maximalIdeal B).one_notMem (sup_le (le_maximalIdeal (P.sheet_ne_top hS h')) (Ideal.map_le_iff_le_comap.2 h'.seed.eis_le) this)

end

theorem small (h : ∀ i, S.Has (z.χ i)) : Pt.Small p (S.sum z.χ) := ⟨maximalIdeal z.B, inferInstance, by simp, sum_sub_one_mem h z.one⟩

theorem pt_comap {S' : F'.Lev} (h : ∀ i, S.Has (z.χ i)) (le : F' ≤ F) (e : S.set ⊆ S'.set) (f : S'.H →ₜ* S.H)
    (hf : ∀ a, S.art (f a) = Cl.map (K := F.G) (L := F'.G) le e (S'.art a)) : (z.res le).pt S' = (z.pt S).comap (push O (torMap _ f)) := by
  have c (g) : Cl.map (K := F.G) (L := F'.G) le e (S'.toCl g) = S.toCl (Fld.res le g) := congrArg S.toCl (Subtype.ext (by simp; rfl))
  have h' (i) : S'.Has ((z.res le).χ i) := fun g m => h i _ ((QuotientGroup.eq_one_iff _).1 (by
    have : S'.toCl g = 1 := (QuotientGroup.eq_one_iff _).2 m
    exact (c g).symm.trans (by rw [this, map_one]; rfl)))
  have : S'.sum (z.res le).χ = (S.sum z.χ).comp (torMap _ f).toMonoidHom := MonoidHom.ext fun t => by
    rw [MonoidHom.comp_apply, Fld.Lev.Sd.sum_apply, Fld.Lev.Sd.sum_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨g, hg⟩ : ∃ g, S'.toCl g = S'.art (t i) := toCl_surjective _ _ _
    change _ = S.desc _ (S.art (f (t i)))
    rw [hf, ← hg, c, S.desc_toCl (h i), S'.desc_toCl (h' i)]; rfl
  unfold Sd.pt
  rw [this]
  exact congrArg RingHom.ker (Pt.ofChr_pull (torMap _ f) z.ι (small h)).symm

theorem exists_distinct (h : ∀ i, S.Has (z.χ i)) (hc : x.centre = z.pt S) {w : Place p} (hw : w ∈ S) {g : F.G} (hg : ↑g ∈ w.D)
    (inj : Function.Injective fun i => z.χ i g) : Function.Injective fun i => (x.chr (S.emb i (S.loc w g)) : R) := by
  intro i j e
  have : of O (S.emb i (S.loc w g)) - of O (S.emb j (S.loc w g)) ∈ z.pt S := by
    rw [← hc, Ideal.mem_comap, map_sub]; exact (sub_eq_zero.2 e : x _ - x _ = 0) ▸ zero_mem _
  rw [Sd.pt, RingHom.sub_mem_ker_iff] at this
  simp only [Pt.ofChr_of _ (small h), sum_emb, S.artin_loc hw g hg, S.desc_toCl (h _)] at this
  exact inj (Units.ext this)

end ArtinAllFields.EisensteinLadder.Desc
