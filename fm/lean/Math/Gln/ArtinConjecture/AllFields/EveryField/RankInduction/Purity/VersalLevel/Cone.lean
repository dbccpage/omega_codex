import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.VersalLevel.Codimension
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.WildCharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Clear
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.VersalLevel
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ} {S T : D.K.Lev}
  {𝔶 𝔰 x : Ideal (𝒰 O D.K n)} {Z Z' : Set ℕ} {P P' : Prop}

variable (D b Z P) in
noncomputable def cone : Cond D.K := { blk D b with zero := Z, modp := P }

theorem std_cone : (cone D b Z P).Std n b := ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩

theorem cone_mono (z : Z ⊆ Z') (m : P → P') (l : S ≤ T) : (cone D b Z P).all O n T ≤ (cone D b Z' P').all O n S :=
  (sup_le_sup_right (sols_anti l) _).trans (ClearPoints.all_mono (𝔠 := cone D b Z P) (𝔠' := cone D b Z' P') (fun _ _ _ => id) (fun _ a => z a) le_rfl le_rfl m)

theorem cone_le (q : x.IsPrime) (l : (cone D b Z P).all O n S ≤ x) (t : ∀ j : Fin n, j.1 ∈ Z' → j.1 ∉ Z → (uS O D.K n).t j ∈ x)
    (m : P' → ¬ P → (p : 𝒰 O D.K n) ∈ x) : (cone D b Z' P').all O n S ≤ x := by
  have k {r} (h : (cone D b Z P).Eqn O (uS O D.K n).toLoc r) : r ∈ x := l (Ideal.mem_sup_right h.mem)
  refine sup_le (le_sup_left.trans l) (Ideal.span_le.2 fun r (h : Cond.Eqn O _ _ r) => ?_)
  induction h with
  | w => exact k .w
  | tri v g i j h => exact k (.tri v g i j h)
  | chr v g i => exact k (.chr v g i)
  | tors v g j h => exact k (.tors v g j h)
  | wt v g i h a b => exact k (.wt v g i h a b)
  | zero j h => exact by_cases (fun a => k (.zero j a)) (t j h)
  | cut v g i j h => exact k (.cut v g i j h)
  | half v g i j a b => exact a.elim
  | tie v g i j a => exact a.elim
  | modp a h u =>
    refine by_cases (fun h : P => k (.modp a h u)) fun no => ?_
    have : (x.comap (algebraMap O _)).IsMaximal := Ideal.IsPrime.isMaximal inferInstance
      ((Submodule.ne_bot_iff _).2 ⟨p, by rw [Ideal.mem_comap, map_natCast]; exact m h no, Nat.cast_ne_zero.2 (NeZero.ne p)⟩)
    exact (eq_maximalIdeal this).ge u

theorem clear_btw (h : Clear b 𝔶 S 𝔰) : Btw ((cone D b Z P).all O n S) 𝔰 𝔰 :=
  ⟨h.prime, (cone_mono Z.subset_univ (fun _ => trivial) le_rfl).trans (FlaggedLoci.all_le.trans h.ge), le_rfl⟩

variable (h : Clear b 𝔶 S 𝔰) (U : IsUnobstructed₃ 𝔶 S) (w : Btw ((cone D b Z P).all O n S) x 𝔰)
include h U w

theorem generic : Btw ((cone D b Z P).all O n S) ((cone D b Z P).locus 𝔶 S) x :=
  have N := U.nice (U.at_of_std (std_cone (b := b) (Z := Z) (P := P)))
  ⟨N.prime, N.ge, h.locus_le U std_cone.valid w⟩

theorem le_clear (c : codim ((cone D b Z P).all O n S) x ≤ 1) (H : ¬ P ∧ (p : 𝒰 O D.K n) ∈ x ∨ ∃ j : Fin n, j.1 ∉ Z ∧ (uS O D.K n).t j ∈ x)
    {𝔰₀} (h₀ : Clear b 𝔶 S 𝔰₀) : x ≤ 𝔰₀ := by
  obtain ⟨Z', P', z, m, l, ne⟩ : ∃ (Z' : Set ℕ) (P' : Prop), Z ⊆ Z' ∧ (P → P') ∧ (cone D b Z' P').all O n S ≤ x ∧ (cone D b Z P).locus 𝔶 S ≠ (cone D b Z' P').locus 𝔶 S := by
    obtain ⟨no, m⟩ | ⟨j, no, m⟩ := H
    · exact ⟨Z, True, le_rfl, fun _ => trivial, cone_le w.prime w.ge (fun _ => absurd) fun _ _ => m,
        fun e => no ((U.p_mem (U.at_of_std std_cone)).1 (e.ge ((U.p_mem (U.at_of_std std_cone)).2 trivial)))⟩
    · exact ⟨insert j.1 Z, P, Set.subset_insert .., id, cone_le w.prime w.ge (fun i a b => by rwa [Fin.ext (a.resolve_right b)]) absurd,
        fun e => no ((U.t_mem (U.at_of_std std_cone) j).1 (e.ge ((U.t_mem (U.at_of_std std_cone) j).2 (.inl rfl))))⟩
  have g := generic h U ⟨w.prime, l, w.le⟩
  have ge := (cone_mono z m le_rfl).trans g.ge
  rw [← eq_of_codim (generic h U ⟨g.prime, ge, g.le.trans w.le⟩) ⟨g.prime, ge, g.le⟩ w.prime ne c]
  exact (generic h₀ U (clear_btw h₀)).le

end ArtinAllFields.EF.RankInduction₂.Purity₃.VersalLevel
