import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Exactness
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Occurrence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.PieceMaps
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.LocalValuation
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.RieszTower.InductionTower
noncomputable section
open scoped Classical Polynomial TensorProduct
namespace ArtinAllFields.EF.An.Find.GradedPieceDevissage
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory CochainComplex Sh Function
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Sh.Num F} {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {V : An.Places p D.K} {P : Sh.Tower N D.K R → Prop} {r : V.ι → Fin N → StageRingProduct R} {Z A B C : LocalModuleFamily N R V}

variable (A) in
structure Fine : Prop where
  good : ∀ i, V.Good (A i)
  free : ∀ (i : StageIndex₂) u, Module.Free (R i.1) (A i u).M

variable (r) in
theorem Fine.tower (h : Fine A) : IsTower V.set (test A r) := by
  have k {ι : Type} [Fintype ι] (Z : ∀ i : StageIndex₂, Kos ι (Rep.{0} (R i.1) (ArtinAllFields.Cx.GA D.K N))) (h : IsTower V.set fun i => (Z i).C) : IsTower V.set fun i => kos.obj (Z i) := by
    suffices ∀ l, IsTower V.set fun i => ((Kos.cones l).obj (Z i)).C from this _
    intro l
    induction l with
    | nil => exact h
    | cons a l h => exact RankInduction₂.InductionComplexes.isTower_cone h h fun i => ((Kos.cones l).obj (Z i)).U a
  exact k (fun i => V.ops (A i) 0 (r · · i)) (ArtinAllFieldsProofs.RieszInductionTower.isTower_ind V A h.1 h.2)

variable (A B) in
structure Mor where
  f : ∀ (i : StageIndex₂) u, (A i u).M →ₗ[R i.1] (B i u).M
  src : Fine A
  tgt : Fine B
  act : ∀ i u, ∀ g ∈ An.mon _ N, f i u ∘ₗ (A i u).A g = (B i u).A g ∘ₗ f i u

attribute [local irreducible] An.Places.test An.Places.map

theorem Mor.isMap (a : Mor A B) (i) : IsMap (a.f i) := ⟨a.src.1 i, a.tgt.1 i, a.act i⟩

variable (r) in
def Mor.map (a : Mor A B) (i) : test A r i ⟶ test B r i := V.map 0 (r · · i) (a.f i)

theorem Mor.tower (a : Mor A B) : IsTower V.set (cone (a.map r)) := RankInduction₂.InductionComplexes.isTower_cone (a.src.tower r) (a.tgt.tower r) _

theorem Mor.comp {a : Mor Z A} {f : Mor A B} {b : Mor Z B} (e : ∀ i u, f.f i u ∘ₗ a.f i u = b.f i u) (i) : a.map r i ≫ f.map r i = b.map r i :=
  (a.isMap i).comp (f.isMap i) (b.isMap i) (e i) _

def Mor.IsIsogeny₂ (f : Mor A B) : Prop := ∀ u, ∃ e : ℕ, ∀ i : StageIndex₂, ∃ s : (B i u).M →ₗ[R i.1] (A i u).M,
  (∀ x, s (f.f i u x) = ((p ^ e : ℕ) : R i.1) • x) ∧ ∀ x, f.f i u (s x) = ((p ^ e : ℕ) : R i.1) • x

variable (r) in
theorem Mor.IsIsogeny₂.ex {f : Mor A B} (h : f.IsIsogeny₂) : ∃ (c : ℕ) (g : Mor B B), ∀ i, ComplexExactUpToScalars ((p : R i.1) ^ c) 0 (f.map r i) (g.map r i) := by
  choose e h using h
  have g : Mor B B := ⟨fun _ _ => .id, f.tgt, f.tgt, fun _ _ _ _ => rfl⟩
  refine ⟨∑ u, e u, g, fun i => ExactUpToScalars.test ?_ (f.isMap i) (g.isMap i) _⟩
  simpa only [Nat.cast_pow, Finset.prod_pow_eq_pow_sum] using ex_isog (f.f i) (g.f i) _ (h · i)

variable (th : Thick p V.set P)
include th

theorem Thick.base {f : Mor A B} (h : f.IsIsogeny₂) : ¬ P (cone (f.map r)) := by
  obtain ⟨c, g, h⟩ := h.ex r
  exact (th.isog (f.src.tower r) (f.tgt.tower r) _ (c * 2) fun i => by rw [pow_mul]; exact qIsog_of (h i).1).2

theorem Thick.bij {a : Mor Z A} {b : Mor Z B} (f : Mor A B) (e : ∀ i u, f.f i u ∘ₗ a.f i u = b.f i u) (h : ∀ i u, Bijective (f.f i u)) : P (cone (a.map r)) → P (cone (b.map r)) := by
  obtain ⟨c, g, h⟩ := Mor.IsIsogeny₂.ex r (f := f) fun u => ⟨0, fun i => ⟨(LinearEquiv.ofBijective _ (h i u)).symm, by simp⟩⟩
  choose q k using fun i => (h i).under₀ _ (Mor.comp e i)
  exact (th.isog a.tower b.tower q (c * 2) fun i => by rw [pow_mul]; exact k i).1

theorem Thick.or_of_shortExact_towers {α β γ : Sh.Tower N D.K R} (a : IsTower V.set α) (b : IsTower V.set β) (c : IsTower V.set γ) (h : ∀ i, ∃ (f : α i ⟶ β i) (g : β i ⟶ γ i), ComplexExactUpToScalars (1 : R i.1) 1 f g) (m : P β) :
    P α ∨ P γ := by
  choose f g h using h
  choose q k using fun i => (h i).desc
  exact (th.tri f m).imp_right (th.isog (RankInduction₂.InductionComplexes.isTower_cone a b f) c q 0 fun i => by rw [pow_zero]; exact k i).1

theorem Thick.step {a : Mor Z A} {b : Mor Z B} (f : Mor A B) (g : Mor B C) (e : ∀ i u, f.f i u ∘ₗ a.f i u = b.f i u) (u) (ex : ∀ i, Function.Injective (f.f i u) ∧ Exact (f.f i u) (g.f i u))
    (su : ∀ i u, Surjective (g.f i u)) (off : ∀ i, ∀ v ≠ u, Bijective (f.f i v) ∧ Bijective (g.f i v)) : P (cone (b.map r)) → P (cone (a.map r)) ∨ P (test C r) :=
  th.or_of_shortExact_towers a.tower b.tower (g.tgt.tower r) fun i =>
    have : ComplexExactUpToScalars (1 : R i.1) 1 (f.map r i) (g.map r i) := (ex_tensor (f.f i) (g.f i) (g.tgt.2 i) u (fun v => (eq_or_ne v u).elim (· ▸ (ex i).1) (off i v · |>.1.1)) (su i) (ex i).2
      fun v n => ⟨(off i v n).1.2, (off i v n).2.1⟩).test (f.isMap i) (g.isMap i) _
    this.under _ (Mor.comp e i)

omit th
variable {𝒱 : Weight N} (k : V.ι → ℤ) (j : ∀ (i : StageIndex₂) u, NormalClosureIntegers (V.𝒦 u) →+* R i.1) (Q : ∀ u, Piece (V.𝒦 u) (V.s u) 𝒱)

abbrev pieceModuleFamily : LocalModuleFamily N R V := fun i u => .of (Q u).ρ (k u) (j i u) 0
def Kills : Prop := ∀ u (f : Crit (V.𝒦 u) (V.s u) 𝒱), (.X : (NormalClosureIntegers (V.𝒦 u))[X]) • f ∈ (Q u).lo

structure IsFil (S : ∀ u, Finset (Emb p (V.𝒦 u))) : Prop where
  hi : ∀ u, (Q u).hi = Crit.fil _ 𝒱 (S u)
  lo : ∀ u f, f ∈ (Q u).lo ↔ ∃ g, f = (.X : (NormalClosureIntegers (V.𝒦 u))[X]) • g

variable (𝒱) in
theorem exists_isFil (S) : ∃ Q, IsFil (V := V) (𝒱 := 𝒱) Q S := by
  choose A _ a using fun u => Piece.exists_rows (V.𝒦 u) (V.s u) 𝒱
  choose B b _ using fun u => Piece.exists_fil (V.𝒦 u) (V.s u) 𝒱 (subset_refl (S u))
  refine ⟨fun u => ⟨(A u).lo, (B u).hi, fun f m => ?_, (A u).act_lo, (B u).act_hi, (A u).sat,
    List.forall_mem_cons.2 ⟨(A u).closed _ List.mem_cons_self, (List.forall_mem_cons.1 (B u).closed).2⟩, (B u).bdd⟩, b, a⟩
  obtain ⟨g, rfl⟩ := (a u f).1 m
  rw [b]; exact Crit.X_mem_fil

variable {k j Q} {S : ∀ u, Finset (Emb p (V.𝒦 u))}

theorem IsFil.kills (h : IsFil Q S) : Kills Q := fun u f => (h.lo u _).2 ⟨f, rfl⟩
theorem IsFil.mem (h : IsFil Q S) (u r) : Crit.ofRow (V.s u) 𝒱 r ∈ (Q u).hi := by rw [h.hi]; exact Crit.fil_mono (Finset.empty_subset _) (Crit.ofRow_mem _ _ _ two_lt r)

variable (fa : Fine (V := V) fun i u => .rows 𝒱 (k u) (j i u)) (fp : ∀ Q, Kills (𝒱 := 𝒱) Q → Fine (pieceModuleFamily k j Q))

def IsFil.mor (h : IsFil Q S) : Mor (fun i u => .rows 𝒱 (k u) (j i u)) (pieceModuleFamily k j Q) :=
  ⟨fun i u => row (k u) (j i u) (Q u).ρ (gens (h.mem u)), fa, fp Q h.kills, fun _ u _ m => row_act (gens_act _ (h.lo u) m)⟩

variable (P r 𝒱 k j) in
def Goal : Prop := ∃ (Q : ∀ u, Piece (V.𝒦 u) (V.s u) 𝒱) (u 𝔰 T : _), Kills Q ∧ (∀ u, ∃ T, (Q u).hi = Crit.fil _ 𝒱 T) ∧ insert 𝔰 T ⊆ (cmType (V.𝒦 u) !V.s u) ∧
  (Q u).hi = Crit.fil _ 𝒱 (insert 𝔰 T) ∧ (Q u).lo = Crit.fil _ 𝒱 T ∧ P (test (pieceModuleFamily k j Q) r)

include th

set_option maxHeartbeats 800000 in
theorem Thick.fil (h : IsFil Q S) (le : ∀ u, S u ⊆ cmType _ !V.s u) (m : P (cone ((h.mor fa fp).map r))) : Goal P r 𝒱 k j := by
  induction S using WellFoundedLT.induction generalizing Q with | ind S ih => ?_
  by_cases! z : ∀ u, S u = ∅
  · exact (th.base (f := h.mor fa fp) (fun u => (gens_onto (h.mem u) (h.lo u) (z u ▸ h.hi u)).imp fun e o i => row_isog (piece_X (h.kills u)) (gens_inj _ (h.lo u)) o) m).elim
  obtain ⟨u, 𝔰, z⟩ := z
  obtain ⟨S', lt, ins, off⟩ : ∃ S' < S, insert 𝔰 (S' u) = S u ∧ ∀ v ≠ u, S' v = S v :=
    ⟨update S u ((S u).erase 𝔰), update_lt_self_iff.2 (Finset.erase_ssubset z), by rw [update_self, Finset.insert_erase z], fun v n => update_of_ne n ..⟩
  obtain ⟨Q', h'⟩ := exists_isFil 𝒱 S'
  obtain ⟨G, hi, kl, lo, eq⟩ : ∃ G : ∀ u, Piece (V.𝒦 u) (V.s u) 𝒱, (∀ v, (G v).hi = (Q v).hi) ∧ Kills G ∧ (G u).lo = Crit.fil _ 𝒱 (S' u) ∧ ∀ v ≠ u, G v = Q v := by
    obtain ⟨G, a, b⟩ := Piece.exists_fil (V.𝒦 u) (V.s u) 𝒱 (lt.le u)
    refine ⟨update Q u G, fun v => ?_, fun v f => ?_, by rwa [update_self], fun v n => update_of_ne n ..⟩ <;> obtain rfl | n := eq_or_ne v u
    · rw [update_self, a, h.hi]
    · rw [update_of_ne n]
    · rw [update_self, b]; exact Crit.X_mem_fil
    · rw [update_of_ne n]; exact h.kills v f
  have a (v) : (Q' v).hi ≤ (Q v).hi := by rw [h.hi, h'.hi]; exact Crit.fil_mono (lt.le v)
  have b (v) : (Q' v).lo = (Q v).lo := SetLike.ext fun f => (h'.lo v f).trans (h.lo v f).symm
  have c (v) : (Q v).lo ≤ (G v).lo := fun f m => by obtain ⟨g, rfl⟩ := (h.lo v f).1 m; exact kl v g
  have ex {Q Q' : ∀ u, Piece (V.𝒦 u) (V.s u) 𝒱} (x : Kills (𝒱 := 𝒱) Q) (y : Kills Q') (a : ∀ v : V.ι, (Q v).hi ≤ (Q' v).hi) (b : ∀ v, (Q v).lo ≤ (Q' v).lo) :
      ∃ f : Mor (pieceModuleFamily k j Q) (pieceModuleFamily k j Q'), ∀ i v, f.f i v = bc (k v) (j i v) (Q v).ρ (Q' v).ρ (pto (a v) (b v)) :=
    ⟨⟨_, fp _ x, fp _ y, fun _ v _ m => baseChange_comp_act (pieceMap_act (a v) (b v) m)⟩, fun _ _ => rfl⟩
  obtain ⟨f, ef⟩ := ex h'.kills h.kills a (b · |>.le)
  obtain ⟨g, eg⟩ := ex h.kills kl (hi · |>.ge) c
  refine (th.step (a := h'.mor fa fp) f g (fun i v => ?_) u (fun i => ?_) (fun i v => ?_) (fun i v n => ?_) m).elim (ih S' lt h' fun v => subset_trans (lt.le v) (le v))
    fun m => ⟨G, u, 𝔰, S' u, kl, fun v => ⟨_, (hi v).trans (h.hi v)⟩, ins ▸ le u, by rw [ins, hi, h.hi], lo, m⟩
  · rw [ef]; exact bc_comp_row.trans (congrArg _ (pieceMap_comp_gens _ _ _ (h.mem v)))
  · rw [ef, eg]; exact baseChange_injective_and_exact _ (piece_reg _) (piece_X (h.kills u)) (pieceMap_injective _ _ (b u).ge) (pieceMap_surjective _ _ (hi u).le) (pieceMap_exact _ _ _ _ ((h'.hi u).trans lo.symm))
  · rw [eg]; exact bc_surjective (pieceMap_surjective _ _ (hi v).le)
  · rw [ef, eg]; exact ⟨baseChange_bijective₂ ⟨pieceMap_injective _ _ (b v).ge, pieceMap_surjective _ _ (by rw [h.hi, h'.hi, off v n])⟩, baseChange_bijective₂ ⟨pieceMap_injective _ _ (by rw [eq v n]), pieceMap_surjective _ _ (hi v).le⟩⟩

include fp in
theorem Thick.goal (nil : ∀ j, IsNilpotent (p : R j)) (m : P fun i => mappingCone (V.toCrit 0 (r · · i) 𝒱 k (j i))) : Goal P r 𝒱 k j := by
  have fa : Fine (V := V) fun i u => .rows 𝒱 (k u) (j i u) :=
    ⟨fun i => V.good_alg 𝒱 k (j i) (nil _), fun i u => inferInstanceAs (Module.Free (R i.1) ((Emb p (V.𝒦 u) → 𝒱.d) → R i.1))⟩
  have fc : Fine (V := V) fun i u => .of (Crit.act (V.s u) 𝒱) (k u) (j i u) 0 := ⟨fun i => V.good_crit 𝒱 k (j i) two_lt (nil _) 0, fun i u =>
    (LocalMonoidModule.exists_baseChange_critical_action 𝒱 (k u) (j i u) 0 two_lt (nil _) (V.s u) (.id _) rfl).elim fun b _ => b.2.elim fun _ ⟨b, _⟩ => .of_basis b⟩
  obtain ⟨Q, h⟩ := exists_isFil (V := V) 𝒱 fun u => cmType _ !V.s u
  choose f b e a using fun i u => exists_crit (k u) (j i u) (h.mem u) (h.lo u) ((h.hi u).trans Crit.fil_top)
  exact th.fil fa fp h (fun _ => subset_rfl) (th.bij (a := ⟨fun i u => LocalMonoidModule.ofRow (V.s u) 𝒱 (k u) (j i u), fa, fc, fun _ _ _ => LocalMonoidModule.ofRow_act _ _ _ two_lt _⟩)
    ⟨f, fc, fp Q h.kills, a⟩ e b m)

end ArtinAllFields.EF.An.Find.GradedPieceDevissage
