import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.FreenessAtPoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.FreenessAtPrimes
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {𝔭 𝔮 : Ideal (PlainUniversalRing O D J n)}
  {I : Set (Fin (n + 1))}

abbrev FreeAt (d : Exp J n) (H : Subgroup (𝔾 p)) (S : D.K.Lev) (𝔭 : Ideal (PlainUniversalRing O D J n)) : Prop := (atP 𝔭).Free d H (PlainUniversalRing O D J n ⧸ 𝔭) S .univ
abbrev FreeAcross (d : Exp J n) (H : Subgroup (𝔾 p)) (S : D.K.Lev) (I : Set (Fin (n + 1))) (𝔭 : Ideal (PlainUniversalRing O D J n)) : Prop := (atP 𝔭).Free d H (PlainUniversalRing O D J n ⧸ 𝔭) S (across I)

theorem IsBig.mono (b : IsBig d A 𝔭) (q : 𝔮.IsPrime) (l : 𝔮 ≤ 𝔭) : IsBig d A 𝔮 := by
  obtain ⟨u, nu, sp⟩ := TwistedMatrixFreeness.spans_nakayama b.prime b.spans
  refine ⟨q, ⟨u, fun m => nu (l m), fun y _ => Submodule.mem_sup_left (sp y)⟩, fun v a => ?_⟩
  let P := (uP O D J n).charpoly d (frob v)
  have key (𝔭 : Ideal (PlainUniversalRing O D J n)) (_ : 𝔭.IsPrime) : ((atP 𝔭).charpoly d (frob v)).Separable ↔ P.resultant P.derivative ∉ 𝔭 := by
    rw [← show P.map (TwistedMatrixFreeness.toFrac 𝔭) = (atP 𝔭).charpoly d (frob v) from TwistedMatrixFreeness.map_charpoly ..]
    exact (TwistedMatrixFreeness.sep_iff (Matrix.charpoly_monic _) (TwistedMatrixFreeness.toFrac 𝔭)).trans TwistedMatrixFreeness.toFrac_eq_zero.not
  exact (key 𝔮 q).2 fun m => (key 𝔭 b.prime).1 (b.sep v a) (l m)

theorem IsBig.span_atP_eq_top (b : IsBig d A 𝔭) : Submodule.span (FractionRing (_ ⧸ 𝔭)) (Set.range fun g : D.Γ => (atP 𝔭).r g) = ⊤ :=
  have := b.prime
  TwistedMatrixFreeness.spans_field this b.spans (TwistedMatrixFreeness.toFrac 𝔭) fun _ => TwistedMatrixFreeness.toFrac_eq_zero.1

variable (h : Std D d H) (lev : D.IsLevel A.set S) (b : IsBig d A 𝔭) (l : plainSolutionIdeal O d H S ≤ 𝔭) (char : H = D.K.G → (p : PlainUniversalRing O D J n) ∉ 𝔭)
include h lev b l char

theorem IsBig.free : ∀ᶠ T in far A, FreeAt d H T 𝔭 := by
  have q := b.prime
  obtain ⟨Λ, _, _, π, -, -, F, pt⟩ := TwistedMatrixFreeness.exists_fam h l q.ne_top
  obtain ⟨_, ne, e, fr⟩ := pt 𝔭 q le_rfl
  have := F.far_whole (κ := FractionRing (_ ⧸ 𝔭)) lev fun c => by simpa only [map_natCast] using (ne _).2 (char c)
  rw [e] at this
  exact (this b.span_atP_eq_top).mono fun _ => (fr _ _).1

theorem FreeAt.isOpen (f : FreeAt d H S 𝔭) : ∃ u ∉ 𝔭, ∀ 𝔮 : Ideal _, 𝔮.IsPrime → plainSolutionIdeal O d H S ≤ 𝔮 → u ∉ 𝔮 → FreeAt d H S 𝔮 := by
  have q := b.prime
  obtain ⟨Λ, _, _, π, onto, -, F, pt⟩ := TwistedMatrixFreeness.exists_fam h le_rfl (ne_top_of_le_ne_top q.ne_top l)
  obtain ⟨_, ne, e, fr⟩ := pt 𝔭 q l
  have := F.open_whole (κ := FractionRing (_ ⧸ 𝔭)) lev
  rw [e, fr] at this
  obtain ⟨u, u0, op⟩ := onto.exists.1 (this b.sep f)
  refine ⟨u, (ne u).1 u0, fun 𝔮 q l nu => ?_⟩
  obtain ⟨_, ne, e, fr⟩ := pt 𝔮 q l
  have := op (FractionRing (_ ⧸ 𝔮)) ((ne u).2 nu)
  rwa [e, fr] at this

theorem IsBig.freeAcross (s : (atP 𝔭).Splits d I) (nil : ∀ i k, i ≠ k → (atP 𝔭).mul d (.single i k 1) (.single k i 1) = 0)
    (sq : H = D.K.G → ∀ i m k, i ≠ m → m ≠ k → (atP 𝔭).mul d (.single i m 1) (.single m k 1) = 0)
    (ind : ∃ g ∈ D.Γ, Function.Injective fun a : Fin (n + 1) → ℕ => ∏ i, (atP 𝔭).r g i i ^ a i)
    (z : H = D.K.G → ∃ z ∈ D.K.G, eps p z ≠ 1 ∧ ∀ i, (atP 𝔭).r z i i = 1) :
    ∀ᶠ T in far A, ∃ u ∉ 𝔭, ∀ 𝔮 : Ideal _, 𝔮.IsPrime → plainSolutionIdeal O d H T ≤ 𝔮 → u ∉ 𝔮 → (atP 𝔮).Splits d I → FreeAcross d H T I 𝔮 := by
  have q := b.prime
  rcases I.eq_empty_or_nonempty with rfl | ⟨o, mo⟩
  · refine .of_forall fun T => ⟨1, q.one_notMem, fun 𝔮 _ _ _ _ y _ _ => ⟨0, fun m ⟨a, e⟩ g => ?_⟩⟩
    rw [show m = 0 from Matrix.ext fun i k => (e i k .rfl).trans (if_neg (·.2)), map_zero, Pl.coadjointTateDual, LinearMap.zero_apply, mul_zero, map_zero, sub_self]
  have nil (i k ne) := TwistedMatrixFreeness.scaledStructureConst_zero h.1 (nil i k ne)
  have sq (c i m k a b) := TwistedMatrixFreeness.scaledStructureConst_zero h.1 (sq c i m k a b)
  have sp := b.span_atP_eq_top; have sep := b.sep
  have : ∀ᶠ T in far A, FreeAcross d H T I 𝔭 := by
    obtain ⟨Λ, _, _, π, -, -, F, pt⟩ := TwistedMatrixFreeness.exists_fam h l q.ne_top
    obtain ⟨_, ne, e, fr⟩ := pt 𝔭 q le_rfl
    rw [← e] at sp s nil sq ind z
    have := F.far_part (κ := FractionRing (_ ⧸ 𝔭)) lev (fun c => by simpa only [map_natCast] using (ne _).2 (char c)) sp ⟨o, mo⟩ s nil sq ind z
    rw [e] at this
    exact this.mono fun _ => (fr _ _).1
  filter_upwards [this, far_isLevel, far_ge lev] with T f lev le
  let X := {𝔮 : Ideal (PlainUniversalRing O D J n) | plainSolutionIdeal O d H T ≤ 𝔮 ∧ (atP 𝔮).Splits d I}
  have l : sInf X ≤ 𝔭 := sInf_le ⟨(h.anti le).trans l, s⟩
  obtain ⟨Λ, _, _, π, onto, ker, F, pt⟩ := TwistedMatrixFreeness.exists_fam h (le_sInf (s := X) fun _ m => m.1) (ne_top_of_le_ne_top q.ne_top l)
  obtain ⟨_, ne, e, fr⟩ := pt 𝔭 q l
  have f := (fr _ _).2 f
  rw [← e] at sep s nil f
  obtain ⟨u, u0, op⟩ := onto.exists.1 <| F.open_part (κ := FractionRing (_ ⧸ 𝔭)) lev.1 sep ⟨o, mo⟩ (fun i m k a c =>
    (TwistedMatrixFreeness.map_scaledStructureConst (d := d) π (uP O D J n) i m k).symm.trans <| ker _ <| Ideal.mem_sInf.2 fun 𝔮 x =>
      TwistedMatrixFreeness.toFrac_eq_zero.1 ((TwistedMatrixFreeness.map_scaledStructureConst ..).trans (TwistedMatrixFreeness.scaledStructureConst_zero h.1 (x.2 i m k a c)))) nil s f
  refine ⟨u, (ne u).1 u0, fun 𝔮 q l nu s => ?_⟩
  obtain ⟨_, ne, e, fr⟩ := pt 𝔮 q (sInf_le ⟨l, s⟩)
  have := op (FractionRing (_ ⧸ 𝔮)) ((ne u).2 nu)
  rw [e, fr] at this
  exact this s

end ArtinAllFields.EF.LocalAtP
