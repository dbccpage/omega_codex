import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LinkedSums
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DualNumberSmoothLocus
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n c k : ℕ}
  {R R' B : Type} [CommRing R] [CommRing R'] [CommRing B] [Algebra O B]

omit [Fact p.Prime] in
theorem local_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra O A] [Algebra O B] [Algebra O C]
    (g : B →ₐ[O] C) (f : A →ₐ[O] B) [hg : IsLocalHom g] [hf : IsLocalHom f] : IsLocalHom (g.comp f) :=
  ⟨fun a u => hf.map_nonunit a (hg.map_nonunit _ u)⟩

theorem co_map (f : R →+* R') (P : Loc F n R) (a) : (P.map f).co a = f (P.co a) := by
  rcases a with (_ | ⟨v, g, i⟩) | j | ⟨v, g, (⟨i, l⟩ | j)⟩ <;>
    simp [Loc.co, Par.co, ElementCoordinate.val, Matrix.one_apply, apply_ite f]

theorem univLocal_coord_eq_X (a) : (uL O F n).co a = Ser.X O a := by
  rcases a with (_ | ⟨v, g, i⟩) | j | ⟨v, g, (⟨i, l⟩ | j)⟩ <;>
    simp [uL, Loc.of, Par.of, ElementCoordinate.of, Loc.co, Par.co, ElementCoordinate.val]

theorem uL_co_mem_maximalIdeal (a) : (uL O F n).co a ∈ maximalIdeal (𝕃 O F n) := by rw [univLocal_coord_eq_X]; exact Ser.X_mem a

theorem co_mem [IsLocalRing B] (f : 𝕃 O F n →ₐ[O] B) [IsLocalHom f] (a) : ((uL O F n).map f).co a ∈ maximalIdeal B := by
  have h : ((uL O F n).map f).co a = f ((uL O F n).co a) := co_map f.toRingHom _ a
  rw [h]
  exact fun u => uL_co_mem_maximalIdeal a (u.of_map f)

theorem hom_eq [IsLocalRing B] [AnalyticLocalRing O B] (f g : 𝕃 O F n →ₐ[O] B) [IsLocalHom f] [IsLocalHom g]
    (h : (uL O F n).map f = (uL O F n).map g) : f = g := by
  rw [← Loc.hom_map f, ← Loc.hom_map g, h]

theorem sh_val (l : c + k ≤ n) (i : Fin (k + 1)) : (sh c i : Fin (n + 1)).1 = c + i := FlaggedLoci.sh_val i l

theorem sh_inj (l : c + k ≤ n) : Function.Injective (sh c : Fin (k + 1) → Fin (n + 1)) := fun i j h => by
  have := congrArg Fin.val h
  rw [sh_val l, sh_val l] at this
  exact Fin.ext (by omega)

theorem unit_minor [IsLocalRing R] {P : Loc F n R} (h : ∀ a, P.co a ∈ maximalIdeal R) (v g) (j : Fin n) :
    IsUnit (minor P.t j (P.c v g).y) := by
  rw [← isUnit_map_iff (residue R), map_minor,
    show (P.c v g).y.map (residue R) = 1 by
      ext i l
      have e : residue R (((P.c v g).y - 1) i l) = 0 := (residue_eq_zero_iff _).2 (h (.c v g (.y i l)))
      rw [Matrix.sub_apply, map_sub, sub_eq_zero] at e
      rw [Matrix.map_apply, e, Matrix.one_apply, apply_ite (residue R), map_one, map_zero, Matrix.one_apply],
    minor_one]
  exact isUnit_one

theorem co_sub_mem [IsLocalRing R] {P : Loc F n R} (h : ∀ a, P.co a ∈ maximalIdeal R) (l : c + k ≤ n) (a) :
    (P.sub c k).co a ∈ maximalIdeal R := by
  rcases a with (_ | ⟨v, g, i⟩) | j | ⟨v, g, (⟨i, m⟩ | j)⟩
  · exact h (.par .w)
  · exact h (.par (.δ v g (sh c i)))
  · simp only [Loc.co, Loc.sub, blockParameter₂]
    split_ifs with hj
    exacts [h (.t ⟨_, hj⟩), zero_mem _]
  · have := h (.c v g (.y (sh c i) (sh c m)))
    simpa [Loc.co, ElementCoordinate.val, Loc.sub, submatrixElement, Matrix.one_apply, (sh_inj l).eq_iff] using this
  · simp only [Loc.co, ElementCoordinate.val, Loc.sub, submatrixElement]
    refine Ideal.mul_mem_right _ _ ?_
    simp only [blockParameter₂]
    split_ifs with hj
    exacts [h (.c v g (.e ⟨_, hj⟩)), zero_mem _]

theorem map_sub [IsLocalRing R] {P : Loc F n R} (h : ∀ a, P.co a ∈ maximalIdeal R) (f : R →+* R') :
    (P.sub c k).map f = (P.map f).sub c k := by
  ext v g
  · rfl
  · rfl
  · simp only [Loc.map_t, Loc.sub, Function.comp, blockParameter₂]
    split_ifs <;> simp
  · rfl
  · simp only [Loc.map_c, Loc.sub, El.map_e, submatrixElement, Function.comp, map_mul]
    congr 1
    · simp only [blockParameter₂]
      split_ifs <;> simp
    · split_ifs with hc
      · obtain ⟨u, e⟩ := unit_minor h v g ⟨c + k, hc⟩
        rw [show minor (P.map f).t ⟨c + k, hc⟩ ((P.c v g).map f).y = f (minor P.t ⟨c + k, hc⟩ (P.c v g).y) from
          (map_minor _ f _ _).symm, ← e, Ring.inverse_unit, ← MonoidHom.coe_coe, ← Units.coe_map_inv]
        exact (Ring.inverse_unit _).symm
      · exact map_one f

variable (O F n c k) in
def subLoc : 𝕃 O F k →ₐ[O] 𝕃 O F n := ((uL O F n).sub c k).hom O

theorem map_subLoc (l : c + k ≤ n) : (uL O F k).map (subLoc O F n c k) = (uL O F n).sub c k :=
  Loc.map_hom (co_sub_mem uL_co_mem_maximalIdeal l)

theorem map_comp_subLoc (l : c + k ≤ n) (f : 𝕃 O F n →ₐ[O] B) :
    (uL O F k).map (f.comp (subLoc O F n c k)) = ((uL O F n).map f).sub c k := by
  have : (uL O F k).map (f.comp (subLoc O F n c k)) = ((uL O F k).map (subLoc O F n c k)).map f := rfl
  rw [this, map_subLoc l]
  exact map_sub uL_co_mem_maximalIdeal f.toRingHom

theorem eqn_zero {𝔠 : Cond F} (f : 𝕃 O F n →ₐ[O] B) (h : 𝔠.loc O n ≤ RingHom.ker f) {r}
    (e : 𝔠.Eqn O ((uL O F n).map f) r) : r = 0 := by
  have m := FlaggedLoci.map_ideal (𝔠 := 𝔠) (O := O) (F := F) (n := n)
  have : r ∈ (𝔠.ideal O (uL O F n)).map f := by rw [Cond.map_ideal]; exact Cond.Eqn.mem e
  have l : (𝔠.ideal O (uL O F n)).map f ≤ ⊥ :=
    Ideal.map_le_iff_le_comap.2 fun x m => (h (Ideal.mem_sup_right m) :)
  simpa using l this

theorem across_of (l : c + k ≤ n) {Z : Set ℕ} (hz : ∀ j < n, j ∈ ends c k → j ∈ Z) {i m : Fin (n + 1)}
    (hi : c ≤ i.1 ∧ i.1 ≤ c + k) (hm : ¬ (c ≤ m.1 ∧ m.1 ≤ c + k)) : Across Z i m ∧ Across Z m i := by
  by_cases e : m.1 < c
  · have : c - 1 ∈ Z := hz _ (by omega) (Or.inl (by omega))
    exact ⟨⟨_, this, by omega⟩, ⟨_, this, by omega⟩⟩
  · have : c + k ∈ Z := hz _ (by omega) (Or.inr rfl)
    exact ⟨⟨_, this, by omega⟩, ⟨_, this, by omega⟩⟩

end ArtinAllFieldsProofs.DualNumberSmoothLocus
