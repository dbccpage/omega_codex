import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalSpaces
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ} {𝔠 𝔠' : Cond F} {S : F.Lev}
  {R R' : Type} [CommRing R] [Algebra O R] [CommRing R'] [Algebra O R'] {P : Loc F n R}

theorem Cond.Eqn.mem {r} (h : 𝔠.Eqn O P r) : r ∈ 𝔠.ideal O P := Ideal.subset_span h

namespace FlaggedLoci
theorem across_ne {Z i k} (h : Across Z i k) : i ≠ k := by obtain ⟨j, -, h⟩ := h; omega
theorem across_univ {i k} (h : i ≠ k) : Across .univ i k := ⟨min i k, trivial, by omega⟩
theorem sh_val {c k} (i : Fin (k + 1)) (h : c + k ≤ n) : (sh c i : Fin (n + 1)).1 = c + i := Nat.mod_eq_of_lt (by omega)

theorem diag_ideal : 𝔠.diag.ideal O P = 𝔠.ideal O P ⊔ .span {r | ∃ v g i k, i ≠ k ∧ r = (P.c v g).y i k} := by
  refine le_antisymm (Ideal.span_le.2 fun r h => ?_) (sup_le (Ideal.span_mono fun r h => ?_) (Ideal.span_mono ?_))
  · have l {r} (h : 𝔠.Eqn O P r) {J} : r ∈ 𝔠.ideal O P ⊔ J := Ideal.mem_sup_left h.mem
    cases h with
    | w => exact l .w
    | tri v g i k h => exact l (.tri v g i k h)
    | chr v g i => exact l (.chr v g i)
    | tors v g j h => exact l (.tors v g j h)
    | wt v g i h a b => exact l (.wt v g i h a b)
    | zero j h => exact l (.zero j h)
    | cut v g i k h => exact Ideal.mem_sup_right (Ideal.subset_span ⟨v, g, i, k, fun e => across_ne h (by rw [e]), rfl⟩)
    | half v g i k a b => exact l (.half v g i k a b)
    | tie v g i k a => exact l (.tie v g i k a)
    | modp a b c => exact l (.modp a b c)
  · cases h with
    | w => exact .w
    | tri v g i k h => exact .tri v g i k h
    | chr v g i => exact .chr v g i
    | tors v g j h => exact .tors v g j h
    | wt v g i h a b => exact .wt v g i h a b
    | zero j h => exact .zero j h
    | cut v g i k h => exact .cut v g i k (across_univ (across_ne h))
    | half v g i k a b => exact .half v g i k a b
    | tie v g i k a => exact .tie v g i k a
    | modp a b c => exact .modp a b c
  · rintro _ ⟨v, g, i, k, h, rfl⟩
    exact .cut v g i k (across_univ (Fin.val_ne_of_ne h))

theorem loc_le : 𝔠.loc O n ≤ 𝔠.diag.loc O n := sup_le_sup_left (le_sup_left.trans diag_ideal.ge) _
theorem all_le : 𝔠.all O n S ≤ 𝔠.diag.all O n S := sup_le_sup_left (le_sup_left.trans diag_ideal.ge) _
theorem map_ideal : (𝔠.ideal O (uL O F n)).map (toLoc O F n) = 𝔠.ideal O (uS O F n).toLoc := by rw [Cond.map_ideal, map_toLoc]

@[simp] theorem toLoc_t (j) : toLoc O F n ((uL O F n).t j) = (uS O F n).t j := congrArg (·.t j) (map_toLoc (O := O) (F := F) (n := n))
@[simp] theorem toLoc_δ (v g i) : toLoc O F n ((uL O F n).δ v g i) = (uS O F n).δ v g i :=
  congrArg (·.δ v g i) (map_toLoc (O := O) (F := F) (n := n))
@[simp] theorem toLoc_y (v g i k) : toLoc O F n (((uL O F n).c v g).y i k) = ((uS O F n).c v g).y i k :=
  congrArg (fun P => (P.c v g).y i k) (map_toLoc (O := O) (F := F) (n := n))
@[simp] theorem map_epow (f : R →ₐ[O] R') (g : F.G) (h) : f (epow O g h) = epow O g h := f.commutes _

theorem avoids_comap {𝔭 : Ideal (𝒰 O F n)} {h} : (uL O F n).Avoids O h (𝔭.comap (toLoc O F n)) ↔ (uS O F n).Avoids O h 𝔭 := by
  simp only [Par.Avoids, Ideal.mem_comap, map_sub, map_mul, toLoc_δ, map_epow]

theorem eps_mem (g : F.G) (h : ℤ) : padicIntHom p O ↑(F.ε g ^ h) - 1 ∈ maximalIdeal O := by
  rw [← map_zpow, ← (padicIntHom p O).map_one, ← map_sub]
  refine Ideal.mem_of_dvd _ (map_dvd _ (F.mu _ (g ^ h).2)) ?_
  rw [map_natCast]; exact IsScal.p_mem

omit [Fact p.Prime] in
theorem noeth {I J : Ideal R} (l : I ≤ J) (h : IsNoetherianRing (R ⧸ I)) : IsNoetherianRing (R ⧸ J) :=
  isNoetherianRing_of_surjective _ _ (factor l) (factor_surjective l)

theorem exists_denom {I 𝔭 : Ideal R} (q : 𝔭.IsPrime) (h : IsNoetherianRing (R ⧸ I)) : ∃ u ∉ 𝔭, ∀ r ∈ sat I 𝔭, u * r ∈ I := by
  have (J : Ideal (R ⧸ I)) (fg : J.FG) : J ≤ (sat I 𝔭).map (mk I) → ∃ u ∉ 𝔭, ∀ r ∈ J, mk I u * r = 0 := by
    induction J, fg using Submodule.fg_induction with
    | singleton x =>
      intro l
      obtain ⟨r, m, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ mk_surjective).1 (l (Submodule.mem_span_singleton_self x))
      obtain ⟨u, a, b⟩ := (mem_sat q).1 m
      refine ⟨u, a, fun s m => ?_⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 m
      rw [← mul_assoc, ← map_mul, eq_zero_iff_mem.2 b, zero_mul]
    | sup J K _ _ a b =>
      intro l
      obtain ⟨u, a, a'⟩ := a (le_sup_left.trans l)
      obtain ⟨w, b, b'⟩ := b (le_sup_right.trans l)
      refine ⟨u * w, q.mul_notMem a b, fun r m => ?_⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 m
      rw [map_mul]; linear_combination mk I w * a' x hx + mk I u * b' y hy
  obtain ⟨u, a, b⟩ := this _ (Ideal.fg_of_isNoetherianRing _) le_rfl
  exact ⟨u, a, fun r m => eq_zero_iff_mem.1 (b _ (Ideal.mem_map_of_mem _ m))⟩

theorem coef_pos (h : 𝔠.modp) : 𝔠.coef O = maximalIdeal O := by
  simp only [Cond.coef, h, true_and]; exact Ideal.span_eq (maximalIdeal O)
theorem coef_neg (h : ¬ 𝔠.modp) : 𝔠.coef O = ⊥ := by simp [Cond.coef, h]
theorem reg_coef : IsRegularLocalRing (O ⧸ 𝔠.coef O) := by
  by_cases h : 𝔠.modp
  · rw [coef_pos h]; exact inferInstanceAs (IsRegularLocalRing (ResidueField O))
  · rw [coef_neg h]; exact .of_ringEquiv (RingEquiv.quotientBot O).symm

end FlaggedLoci
end ArtinAllFields.EF.RankInduction₂
