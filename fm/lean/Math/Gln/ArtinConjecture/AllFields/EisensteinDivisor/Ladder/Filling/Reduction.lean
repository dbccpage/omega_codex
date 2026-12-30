import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Arithmetic
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FlagFilling
open ArtinSoluble Gal IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R R' : Type} [CommRing O] [IsCoef p O] [CommRing A]
  [CommRing R] [IsLocalRing R] [Algebra A R] [CommRing R'] [IsLocalRing R'] [Algebra A R'] {n : ℕ} {S : F.Lev}
  {x x' : Pt O (S.Tor (n + 1)) R} {γ : Fin (n + 1) → Fin (n + 1) → F.G} {w : Bool → S.primes}
  [CA.IsCNL A] [IsArtinianRing R] {P : GPt F n R}

theorem exists_sides (S : F.Lev) : ∃ w : Bool → S.primes, ∀ s, sd (w s).1 = s := by
  have k {B} (a : IsPrimeSet F.K B) (b : B.Nonempty) (c : B ⊆ pPlaces p) : ∃ v : S.primes, Wild v.1 ∧ v.1.place ∈ B := by
    obtain ⟨w, m⟩ := b
    have := F.mover_smul w ▸ a.stable _ (F.mover_mem w) w m
    exact ⟨⟨_, S.mem_primes.2 (S.isLevel.2 (c this))⟩, c this, this⟩
  obtain ⟨v, a, b⟩ := k (E.isPrimeSet_P F.le) E.P_nonempty E.P_subset
  obtain ⟨v', a', -, b'⟩ := k (E.isPrimeSet_conjugatePlaces F.le) E.nonempty_Pbar E.Pbar_subset_pPlaces
  exact ⟨fun s => bif s then v else v', by simp [sd, up, *]⟩

theorem exists_arrow (f : IsFlagged S A P) (a : P.Above x) {i l} (adj : Adj i l) : ∃ g, S.toCl g = 1 ∧ IsUnit ((P.x g).y i l) := by
  have ne : i ≠ l := by unfold Adj at adj; omega
  have d (g i) : residue R ((P.x g).y i i) = residue R (x.chr (S.glob i (S.toCl g))) := Ideal.Quotient.eq.2 (a.diag g i)
  have sp (r s) (h : ∀ g, r * (residue R ((P.x g).y i i) - residue R ((P.x g).y l l)) = s * residue R ((P.x g).y i l)) (y : Mat n R) :
      r * (residue R (y i i) - residue R (y l l)) = s * residue R (y i l) := by
    induction a.span.ge (Submodule.mem_top (x := y)) using Submodule.span_induction with
    | mem _ m => obtain ⟨g, rfl⟩ := m; exact h g
    | zero => simp
    | add _ _ _ _ a b => simp only [Matrix.add_apply, map_add]; linear_combination a + b
    | smul c _ _ a => simp only [Matrix.smul_apply, smul_eq_mul, map_mul]; linear_combination residue R c * a
  have m (g h) : residue R ((P.x (g * h)).y i l) =
      residue R ((P.x g).y i i) * residue R ((P.x h).y i l) + residue R ((P.x g).y i l) * residue R ((P.x h).y l l) := by
    simp [f.mul, residue_omul a.t_mem, omul_zero_adjacent adj]
  simp only [← residue_ne_zero_iff_isUnit]
  by_contra! z
  have k (h) : residue R ((P.x h).y i l) = 0 := by
    have := sp (residue R ((P.x h).y i l)) (residue R ((P.x h).y i i) - residue R ((P.x h).y l l)) (fun g => by
      have c : S.toCl (g * h / (h * g)) = 1 := by simp [mul_comm]
      have := m (g * h / (h * g)) (h * g)
      rw [div_mul_cancel, z _ c, d _ i, c, map_one, map_one, Units.val_one, map_one, m, m] at this
      linear_combination this) (Matrix.single i i 1)
    simpa [ne] using this
  simpa using sp 0 1 (by simp [k]) (Matrix.single i l 1)

theorem exists_def (h : IsChainPt x.centre) (hA : x.ContOver A) (f : IsFlagged S A P) (a : P.Above x) :
    ∃ γ k θ, IsDef A x γ ⟨P.t, P.x, k, θ⟩ := by
  choose! γ hγ using fun i l => exists_arrow f a (i := i) (l := l)
  have (v : S.primes) : ∃ k, IsUni (!sd v.1) k ∧ (Wild v.1 → k = P.k v) ∧ ∀ g ∈ Dec v.1,
      (unipotentConj P.t k (P.x g)).y ∈ tri n R (sd v.1) ∧ ∀ i, (unipotentConj P.t k (P.x g)).y i i = ch x i (S.loc v.1.place g) := by
    unfold sd; split_ifs with c
    · exact ⟨_, f.uni v, fun _ => rfl, fun g m => ⟨f.tri v c g m, a.wild v c g m⟩⟩
    · exact (a.tame v v.2 c).imp fun k h => ⟨h.1, (absurd · c), h.2⟩
  choose k uni wild tr di using this
  have co : HasContinuousEntries A P.x := ⟨f.cont_y, f.cont_e⟩
  have un (j a) : IsUnit (cut x j a) := (Group.isUnit a).map _
  obtain ⟨m, nil⟩ := exists_nil R
  have (j) (v : S.primes) : ∃ φ : v.1.H →* CentreCoordinate (P.t j), ∀ g ∈ Dec v.1,
      (unipotentConj P.t (k v) (P.x g)).e j = cut x j (S.loc v.1.place g) * (φ (cl _ _ g)).1 := by
    let ι : v.1.D →* F.G := Subgroup.inclusion inf_le_right
    choose θ e using fun g : v.1.D => (un j (S.locHom v.1.place g)).dvd (a := (unipotentConj P.t (k v) (P.x (ι g))).e j)
    have mi (g : v.1.D) : minor P.t j (unipotentConj P.t (k v) (P.x (ι g))).y = cut x j (S.locHom v.1.place g) := by
      simp only [minor_tri P.t (tr v (ι g) g.2.1), di v (ι g) g.2.1]; rfl
    let Θ : v.1.D →* CentreCoordinate (P.t j) := ⟨⟨fun g => ⟨θ g⟩, CentreCoordinate.ext (by simpa [f.one, (uni v).uconj_one, -locHom_apply] using (e 1).symm)⟩, fun g g' =>
      CentreCoordinate.ext ((un j _).mul_left_cancel ((e _).symm.trans (by
        simp only [map_mul, f.mul, (uni v).uconj_gmul_distrib]
        simp only [groupLaw₂, mi, e, defect_tri P.t (tr v (ι g) g.2.1) (tr v (ι g') g'.2.1), CentreCoordinate.val_mul]; ring)))⟩
    have c : IsCont A fun g => (unipotentConj P.t (k v) (P.x (ι g))).e j :=
      ((((HasContinuousEntries.const _).hasContinuousEntries_gmul co _).hasContinuousEntries_gmul (.const _) _).e j).comp (f := ι) (continuous_subtype_val.subtype_mk _)
    obtain ⟨φ, hφ⟩ := exists_desc (K := v.1.D) (v.1.place.isClosed_D.inter F.K.isClosed) (T := Set.univ) Θ
      (by convert c.isClosed_zero using 3; rw [e, (un _ _).mul_right_eq_zero]; exact CentreCoordinate.ext_iff)
      (fun g => CentreCoordinate.ext (nil _ (CentreCoordinate.pow_mem (p_mem h) (a.t_mem j) _ m))) fun _ ⟨_, k, _⟩ => (k trivial).elim
    refine ⟨φ, fun g m => ?_⟩
    rw [show cl v.1.D Set.univ g = ArtinSoluble.toCl v.1.D Set.univ ⟨g, m, g.2⟩ from dif_pos _, hφ]; exact e ⟨g, m, g.2⟩
  have this (j) : ∃ θ : S.H →* CentreCoordinate (P.t j), ∀ v, ∀ g ∈ Dec v.1,
      (unipotentConj P.t (k v) (P.x g)).e j = cut x j (S.loc v.1.place g) * (θ (S.loc v.1.place g)).1 := by
    choose φ e using this j
    refine ⟨∏ v, (φ v).comp (S.proj v).toMonoidHom, fun v g m => ?_⟩
    rw [e v g m, S.loc_place, MonoidHom.finset_prod_apply, Fintype.prod_eq_single v fun u ne => by
      simp [S.proj_incl_of_ne (Subtype.coe_injective.ne ne)]]
    simp
  choose θ e using this
  refine ⟨γ, k, fun a j => (θ j a).1, h, hA, a.t_mem, f.one, f.mul, co, f.unr, a.diag, hγ, uni,
    fun v g m => ⟨tr v g m, di v g m, fun j => e j v g m⟩, by simp, fun b o j => ?_, fun b o i => ?_⟩
  · refine congrArg CentreCoordinate.val (torsion_mem h.deep o (MonoidHom.mker (θ j)) fun v c g m => CentreCoordinate.ext ?_)
    refine (un j _).mul_right_eq_zero.1 ((e j ⟨v, S.mem_primes.2 (S.isLevel.2 c)⟩ g m.1).symm.trans ?_)
    rw [wild _ c]; exact congrFun (f.tors v c g m).2 j
  · exact torsion_mem h.deep o (MonoidHom.mker (ch x i)) fun v c g m => (a.wild v c g m.1 i).symm.trans ((f.tors v c g m).1 i)

end ArtinAllFields.EisensteinLadder.FlagFilling
