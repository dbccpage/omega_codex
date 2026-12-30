import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.MeanOverOrders
import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Main
import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.WordRing

noncomputable section

namespace FormsAsCovers.Summit.Far.Orders

open FormsAsCovers.Bound.Field GaussianFoundations.Laurent Filter Set CategoryTheory
open FreeRing (of)
open GaussianFoundations (Site)
open QuaternionForms (NRing)

@[ext] structure Spot (A : Type) where
  site : Site
  letter : A

instance {A : Type} : MulAction GaussianFoundations.Laurent.Sym (Spot A) where
  smul g x := ⟨g x.1, x.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem Spot.lies_iff {A : Type} {S} {x : Spot A} : Lies S x ↔ x.1 ∈ S := by
  classical
  refine ⟨fun ⟨T, l, c, e⟩ => l (by_contra fun n => ?_), fun m => ⟨{x.1}, by simpa, by simp, fun g e => Spot.ext (e _ rfl) rfl⟩⟩
  obtain ⟨u, -, new⟩ := Site.exists_new Unit (c.insert x.1)
  exact new () (.inl ((Equiv.swap_apply_left ..).symm.trans congr($(e (.swap x.1 (u ())) fun s m =>
    Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem m n) fun e => new () (.inr (e ▸ m))).1)))

instance {A : Type} : Nominal (Spot A) := ⟨fun _ => Spot.lies_iff.2 trivial⟩

variable {K J I 𝔄 Ω Ω' : Type} [OpField K] [NRing 𝔄] [Ring Ω] [Ring Ω'] {T : Set I} {Q : Set Site}

structure Spans (ρ : FreeRing (Gen K J Site I) →+* Ω) (T : Set I) (σ : 𝔄 →+* Ω) : Prop where
  poly {Q : Set Site} {a : 𝔄} : Q.Countable → Lies Qᶜ a → ∃ f ∈ polys (gens {a | Lies Qᶜ a} False (Qᶜ ×ˢ T)), ∀ g : GaussianFoundations.Laurent.Sym, σ (g • a) = ρ (rename g g f)
  word {S : Set Site} {f} : f ∈ polys (gens {a | Lies S a} False (S ×ˢ T)) → ∃ a, Lies S a ∧ ∀ g : GaussianFoundations.Laurent.Sym, σ (g • a) = ρ (rename g g f)

@[simp] theorem rename_one {L : Type} (f : FreeRing (Gen K J L I)) : rename 1 id f = f := hom_congr (g := .id _) (mem_polys f) (by simp)

theorem mem_on {f : FreeRing (Gen K J Site I)} (m : f ∈ polys (gens {a | Lies Q a} False (Q ×ˢ T))) : f ∈ polys (on Q False Q) :=
  polys_mono (by rintro (c | j | x) m; exacts [m, m, m.1]) m

theorem mem_letters {f : FreeRing (Gen K J Site I)} (m : f ∈ polys (gens {a | Lies Q a} False (Q ×ˢ T))) : f ∈ polys (letters T) :=
  polys_mono (by rintro (c | j | x) m; exacts [trivial, trivial, m.2]) m

theorem eq_of_copies {ρ : FreeRing (Gen K J Site I) →+* Ω} {σ : 𝔄 →+* Ω} {a f} (h : ∀ g : GaussianFoundations.Laurent.Sym, σ (g • a) = ρ (rename g g f)) : σ a = ρ f := by
  simpa only [one_smul, Equiv.Perm.coe_one, rename_one] using h 1

theorem Spans.comp {ρ : FreeRing (Gen K J Site I) →+* Ω} {σ : 𝔄 →+* Ω} (h : Spans ρ T σ) (φ : Ω →+* Ω') : Spans (φ.comp ρ) T (φ.comp σ) :=
  ⟨fun c o => (h.poly c o).imp (by simp +contextual), fun m => (h.word m).imp (by simp +contextual)⟩

theorem IsWord.exists_spans {ρ : FreeRing (Gen K J Site I) →+* Ω} (h : IsWord ρ) (symm : ∀ (g : GaussianFoundations.Laurent.Sym) f, ρ f = 0 → ρ (rename g g f) = 0) (T : Set I) :
    ∃ (𝔄 : Type) (_ : NRing 𝔄) (_ : Words K 𝔄) (σ : 𝔄 →+* Ω), Spans ρ T σ := by
  classical
  obtain ⟨c, hc⟩ := h.hom
  let e : K ⊕ Spot T → Gen K J Site I := Sum.map id fun x => .inr (x.1, x.2)
  let op (x : Spot T) := ρ (of (e (.inr x)))
  have lift (g : GaussianFoundations.Laurent.Sym) (f) : FreeRing.lift (fun x => Sum.elim c op (g • x)) f = ρ (rename g g (FreeRing.map e f)) :=
    hom_congr (g := ρ.comp ((rename g g).comp (FreeRing.map e))) (mem_polys f) (by rintro (a | x) - <;> simp [e, hc, op]; rfl)
  have lift₁ (f) : FreeRing.lift (Sum.elim c op) f = ρ (FreeRing.map e f) := by simpa only [one_smul, Equiv.Perm.coe_one, rename_one] using lift 1 f
  let O : Operators K (Spot T) Ω := ⟨c, op, fun _ => hc _ ▸ h.const ..,
    fun ⟨_, a, b⟩ => h.copies (ne_of_mem_of_not_mem (Spot.lies_iff.1 a) (Spot.lies_iff.1 b)), fun g _ z => (lift ..).trans (symm g _ (lift₁ _ ▸ z)),
    fun t => ⟨t.toRight.image (·.1), fun g U cU sub fix => by
      obtain ⟨f, all⟩ := countable_iff_exists_subset_range.1 t.toLeft.countable_toSet
      obtain ⟨θ, u, o, swap⟩ := OpField.swaps g U f cU fix
      refine ⟨θ, u, o, ?_⟩
      rintro (a | x) m
      · obtain ⟨n, rfl⟩ := all (Finset.mem_toLeft.2 m); exact SemiconjBy.map (swap n) c
      · rw [Sum.smul_inr, (Spot.lies_iff.2 (sub (Finset.mem_image_of_mem _ (Finset.mem_toRight.2 m)))).fixed fix]; exact hc _ ▸ h.const ..⟩⟩
  obtain ⟨𝔄, _, W, σ, π, -, onto, val, smul, -⟩ := O.exists_words
  have copies (f) (g : GaussianFoundations.Laurent.Sym) : σ (g • π f) = ρ (rename g g (FreeRing.map e f)) := by
    rw [smul, val, ← lift]; exact hom_congr (f := (FreeRing.lift _).comp _) (mem_polys f) (by simp [O])
  refine ⟨𝔄, _, W, σ, fun {Q a} cQ o => ?_, fun {S f} m => ?_⟩
  · obtain ⟨f, rfl⟩ := onto a
    obtain ⟨s, -, m⟩ := exists_finset (mem_polys f)
    obtain ⟨g, fix, off⟩ := o.exists_copy cQ (Nominal.lies (fun a : s.toLeft => a.1, fun a : s.toRight => a.1))
    rw [← fix, smul]
    refine ⟨_, map_mem (S := e ⁻¹' _) (map_mem m ?_) (mapsTo_preimage ..), copies _⟩
    rintro (a | x) m
    exacts [(lies_prod.1 off).1.apply ⟨a, by simpa⟩, ⟨Spot.lies_iff.1 ((lies_prod.1 off).2.apply ⟨x, by simpa⟩), x.2.2⟩]
  let P : Subring 𝔄 := ⟨⟨⟨⟨{a | Lies S a}, QuaternionForms.lies_mul⟩, .of_fixed smul_one⟩, QuaternionForms.lies_add, .of_fixed smul_zero⟩, fun h => Lies.of h (by simp)⟩
  obtain ⟨f, o, rfl⟩ := polys_le (P := (P.comap π).map (FreeRing.map e)) (by
    rintro (a | j | x) m
    · exact ⟨of (.inl a), Lies.of m fun g k => by simp [smul, k], by simp [e]⟩
    · exact m.elim
    · exact ⟨of (.inr ⟨x.1, x.2, m.2⟩), (Spot.lies_iff (x := ⟨x.1, (⟨x.2, m.2⟩ : T)⟩) |>.2 m.1).of fun g k => by simp [smul, k], by simp [e]⟩) m
  exact ⟨_, o, copies f⟩

variable {D : Type} [SmallCategory D] [Abelian D] [RamanujanBound.Length D] {X : D} {ρ : FreeRing (Gen K J Site I) →+* End X} {σ : 𝔄 →+* End X} (h : IsMixed ρ T)
include h

theorem IsMixed.zero (g : GaussianFoundations.Laurent.Sym) (f) (z : ρ f = 0) : ρ (rename g g f) = 0 := RamanujanBound.rank_eq_zero_iff.1 ((h.symm g f).trans (RamanujanBound.rank_eq_zero_iff.2 z))

variable (s : Spans ρ T σ)
include s

theorem IsMixed.exactOff (c : Q.Countable) {f} (m : f ∈ polys (on Q True Q)) : ExactOff σ Q (ρ f) := fun _ o =>
  let ⟨_, n, e⟩ := s.poly c o; eq_of_copies e ▸ ⟨h.commute m (mem_on n), (h.exact m (mem_on n) (mem_letters n)).1⟩

theorem IsMixed.isMixture : IsMixture σ := by
  have key {x y : 𝔄} (d : x ⫫ y) : RightExact (σ x) (σ y) ∧ LeftExact (σ x) (σ y) := by
    obtain ⟨Q, c, oy, ox⟩ := d.symm.exists_countable
    obtain ⟨f, m, e⟩ := s.poly c oy
    obtain ⟨S, l, c, F, k, m⟩ := exists_small (mem_on m)
    obtain ⟨f', m', e'⟩ := s.poly (c.union F.countable_toSet) (ox.mono (subset_compl_comm.1 (union_subset l k)))
    rw [eq_of_copies e, eq_of_copies e']
    exact h.exact (polys_mono (by rintro (c | j | x) m; exacts [Lies.mono m subset_union_left, trivial, .inr m]) m) (mem_on m') (mem_letters m')
  refine ⟨fun g x => ?_, fun d => (key d).1, fun d => (key d).2⟩
  obtain ⟨f, -, e⟩ := s.poly (a := x) countable_empty (by simp [Nominal.lies])
  exact (congrArg size (e g)).trans ((h.symm g f).trans (congrArg size (eq_of_copies e).symm))

end FormsAsCovers.Summit.Far.Orders
