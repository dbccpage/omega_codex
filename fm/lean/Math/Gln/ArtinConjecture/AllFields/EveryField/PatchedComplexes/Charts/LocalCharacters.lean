import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts.Flag
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.MultiplicityDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.ChartCharacters
open _root_.ArtinAllFields.Gal Polynomial IsLocalRing ArtinSoluble.CA
variable {p n N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {Λ Z R O : Type} [CommRing Λ] [CommRing Z] [CommRing R] [CommRing O]
variable {P : GPt F n Λ} {f : Λ →+* R} {ψ ψ' : Fin (n + 1) → S.H →* R}

variable (P) in
abbrev Poly (v : Tame S) (g : F.G) (q : Λ[X]) : Prop := pol P.t (P.x (frob v.1.1)).y q = (P.x g).y

theorem Poly.map {v : Tame S} {g q} (h : Poly P v g q) (f : Λ →+* R) : Poly (P.map f) v g (q.map f) := (map_pol f).symm.trans (congrArg (Matrix.map · f) h)

variable (P f ψ) in
structure Chars : Prop where
  wild : ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i, ψ i (S.loc v.place g) = f (P.δ v i g)
  tame : ∀ v : Tame S, ∀ g ∈ Dec v.1.1, ∀ q, Poly P v g q → ∀ i, ψ i (S.loc v.1.1.place g) = q.eval₂ f (ψ i v.φ)
  roots : ∀ v : Tame S, (P.mat (frob v.1.1)).charpoly.map f = ∏ i, (X - C (ψ i v.φ))

theorem Chars.map (c : Chars P f ψ) (u : R →+* Z) : Chars P (u.comp f) fun i => u.toMonoidHom.comp (ψ i) :=
  ⟨fun v w g m i => congrArg u (c.wild v w g m i), fun v g m q e i => (congrArg u (c.tame v g m q e i)).trans (hom_eval₂ ..),
    fun v => by simp [← Polynomial.map_map, c.roots, Polynomial.map_prod]⟩

theorem wild_mem {v : F.Prime} (w : Wild v) : v ∈ S.primes := S.mem_primes.2 (S.isLevel.2 w)

theorem part_loc (V) (v : S.primes) (g) : S.part V (S.loc v.1.place g) = if v ∈ V then S.loc v.1.place g else 1 := S.ext_proj fun u => by
  rw [S.proj_part, apply_ite (S.proj u), map_one]
  obtain rfl | ne := eq_or_ne u v
  · congr
  · simp [S.loc_place, S.proj_incl_of_ne (Subtype.coe_ne_coe.2 ne)]

def Good [IsLocalRing R] {v : F.Prime} (χ : Dec v →* R) : Prop := (∀ g, residue R (χ g) = 1) ∧ ∀ J : Ideal R, IsClosed {g | χ g - 1 ∈ J}

theorem res_one [IsLocalRing R] {x : R} : residue R x = 1 ↔ x - 1 ∈ maximalIdeal R := Ideal.Quotient.mk_eq_one_iff_sub_mem x

theorem krull [IsCNL R] {x : R} (h : ∀ k : ℕ, x ∈ maximalIdeal R ^ k) : x = 0 :=
  (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top).le (Ideal.mem_iInf.2 h)

theorem glue [IsCNL R] (hp : ¬ IsUnit (p : R)) {χ : ∀ v : S.primes, Dec v.1 →* R} (h : ∀ v, Good (χ v)) :
    ∃ ψ : S.H →* R, (∀ a, ψ a - 1 ∈ maximalIdeal R) ∧ ∀ (v : S.primes) (g : F.G) m, ψ (S.loc v.1.place g) = χ v ⟨g, m⟩ := by
  have H (v : S.primes) : ∃ φ : v.1.H →* R, ∀ (g : F.G) m, φ (ArtinSoluble.cl _ _ g) = χ v ⟨g, m⟩ := by
    let ι : v.1.D →* Dec v.1 := .mk' (fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩) fun _ _ => rfl
    have le : (ArtinSoluble.toCl v.1.D .univ).toMonoidHom.ker ≤ ((χ v).comp ι).toHomUnits.ker := fun g (z : ArtinSoluble.toCl _ _ g = 1) =>
      Units.ext <| sub_eq_zero.1 <| krull fun k => (Ideal.Quotient.mk_eq_one_iff_sub_mem _).1 <| by
        obtain ⟨φ, e⟩ := EisensteinLadder.FlagFilling.exists_desc (K := v.1.D) (v.1.place.isClosed_D.inter F.K.isClosed) (T := .univ) (m := k)
          ((Ideal.Quotient.mk (maximalIdeal R ^ k)).toMonoidHom.comp ((χ v).comp ι))
          (by convert ((h v).2 (maximalIdeal R ^ k)).preimage (f := ι) ((continuous_subtype_val.subtype_mk _).subtype_mk _) using 1
              exact Set.ext fun _ => Ideal.Quotient.mk_eq_one_iff_sub_mem _)
          (fun g => (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (ArtinSoluble.Iwasawa.pow_pow_sub_one_mem (J := maximalIdeal R) hp (res_one.1 ((h v).1 (ι g))) k))
          fun _ ⟨_, a, _⟩ => (a trivial).elim
        exact (e g).symm.trans (by rw [z, map_one])
    obtain ⟨φ, e⟩ : ∃ φ : ArtinSoluble.Cl v.1.D .univ →* Rˣ, ∀ g, φ (ArtinSoluble.toCl v.1.D .univ g) = ((χ v).comp ι).toHomUnits g :=
      ⟨_, (ArtinSoluble.toCl v.1.D .univ).toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv (ArtinSoluble.toCl_surjective _ _)) ⟨_, le⟩⟩
    exact ⟨(Units.coeHom R).comp φ, fun g m => by rw [ArtinSoluble.cl_of_mem (K := v.1.D) (g := g.1) ⟨m, g.2⟩]; exact congrArg Units.val (e _)⟩
  choose φ e using H
  obtain ⟨ψ, k⟩ : ∃ ψ : S.H →* R, ∀ (v : S.primes) (g : F.G) m, ψ (S.loc v.1.place g) = χ v ⟨g, m⟩ := by
    refine ⟨∏ v, (φ v).comp (S.proj v).toMonoidHom, fun v g m => ?_⟩
    rw [MonoidHom.finset_prod_apply, S.loc_place, Fintype.prod_eq_single v fun u ne => ?_]
    · exact (congrArg (φ v) (S.proj_incl v _)).trans (e v g m)
    · exact (congrArg (φ u) (S.proj_incl_of_ne (Subtype.coe_ne_coe.2 ne) _)).trans (map_one _)
  exact ⟨ψ, fun a => res_one.1 (EisensteinLadder.FlagFilling.hom_ext (f := (residue R).toMonoidHom.comp ψ) (f' := 1) (fun v g m => (congrArg _ (k v g m)).trans ((h v).1 _)) a), k⟩

variable (S P) in
structure _root_.ArtinAllFields.EF.Sh.IsRep : Prop where
  repIsFlagged : IsFlagged S Λ P
  chart : ∀ v : Tame S, (P.x (tau v.1.1)).y = 1 + orderPolyShift P.t (P.η v) (P.x (frob v.1.1)).y
  p_mem : ¬ IsUnit (p : Λ)
  y_mem : ∀ g i k, ¬ IsUnit (((P.x g).y - 1) i k)
  η_mem : ∀ v i, ¬ IsUnit (P.η v i)

variable [IsCNL Λ] (h : IsRep S P)
include h

theorem res_y [IsLocalRing R] (f : Λ →+* R) [IsLocalHom f] (g) : (P.x g).y.map ((residue R).comp f) = 1 := by
  rw [← ((residue R).comp f).mapMatrix.map_one, ← RingHom.mapMatrix_apply, ← sub_eq_zero, ← map_sub]
  exact Matrix.ext fun i k => (residue_eq_zero_iff _).2 (map_nonunit f _ (h.y_mem g i k))

theorem cont_y : ArtinSoluble.IsCont Λ fun g => (P.x g).y := ArtinSoluble.IsCont.pi fun i => .pi (h.repIsFlagged.cont_y i)

theorem poly_tau (v : Tame S) : Poly P v (tau v.1.1) (1 + ∑ i, P.η v i • (X - 1) ^ i.1) := by
  rw [Poly, h.chart]; simp [pol, orderPolyShift, opow]

theorem exists_poly (dp : S.IsDeep) (v : Tame S) {g} (m : g ∈ Dec v.1.1) : ∃ q, Poly P v g q := by
  have : CompactSpace F.G := isCompact_iff_compactSpace.1 F.K.isClosed.isCompact
  let M : Submonoid F.G := ⟨⟨{g | ∃ q, Poly P v g q}, fun ⟨q, a⟩ ⟨r, b⟩ => ⟨q * r, by rw [Poly, pol_mul, a, b, h.repIsFlagged.mul]; rfl⟩⟩, 1, by simp [Poly, h.repIsFlagged.one]⟩
  have c : IsClosed (M : Set F.G) := (cont_y h).isClosed_mem (LinearMap.range (pol _ _))
  let G : Subgroup F.G := ⟨M, fun {g} m => c.mem_of_mapClusterPt (mapClusterPt_inv_atTop_pow.2 (mapClusterPt_self_atTop_pow g)) (.of_forall (M.pow_mem m))⟩
  obtain ⟨x, k, e⟩ := (Top.Gen.deep_of dp v.1.2 v.2).marked.toIsOver.D_le (K := F.K) (show IsClosed (G.map F.G.subtype : Set (ArtinSoluble.𝔾 p)) from
    F.K.isClosed.isClosedMap_subtype_val _ c) ⟨_, ⟨_, poly_tau h v⟩, rfl⟩ ⟨frob v.1.1, ⟨X, pol_X⟩, rfl⟩ (x := g.1) ⟨m, g.2⟩
  rwa [← Subtype.ext e]

variable [IsCNL R] (f) [IsLocalHom f]

theorem wild_char {v} (w : Wild v) (i) : ∃ χ : Dec v →* R, Good χ ∧ ∀ g, χ g = f (P.δ v i g) := by
  have u := h.repIsFlagged.uni v
  refine ⟨f.toMonoidHom.comp ⟨⟨fun g => P.δ v i g, by simp [GPt.δ, GPt.loc, h.repIsFlagged.one, u.uconj_one]⟩, fun a b => ?_⟩, ⟨fun g => ?_, fun J => ?_⟩, fun _ => rfl⟩
  · refine .trans ?_ ((triangularAlgebraMul_mem_triangular P.t (h.repIsFlagged.tri v w a a.2) (h.repIsFlagged.tri v w b b.2)).2 i)
    simp [GPt.δ, GPt.loc, h.repIsFlagged.mul, u.uconj_gmul_distrib]
  · refine (P.δ_map ((residue R).comp f) v i g).symm.trans ?_
    rw [GPt.δ, GPt.loc, uconj_of_one (u := !up v), Matrix.one_apply_eq]
    exacts [⟨fun i k o => by simp [u.1 i k o], by simp [u.2]⟩, res_y h f g]
  · have c := ((EisensteinLadder.FlagFilling.HasContinuousEntries.const ⟨uinv P.t (P.k v), 0⟩).hasContinuousEntries_gmul ⟨h.repIsFlagged.cont_y, h.repIsFlagged.cont_e⟩ P.t).hasContinuousEntries_gmul (.const ⟨P.k v, 0⟩) P.t
    convert (((c.y i i).sub (.const 1)).isClosed_mem (J.comap f)).preimage (continuous_subtype_val (p := (· ∈ Dec v))) using 1
    ext; simp [GPt.δ, GPt.loc, unipotentConj]

theorem exists_chars (dp : S.IsDeep) {r : Tame S → Fin (n + 1) → R} (one : ∀ v i, residue R (r v i) = 1)
    (ev : ∀ (v : Tame S) q q', pol P.t (P.x (frob v.1.1)).y q = pol P.t (P.x (frob v.1.1)).y q' → ∀ i, q.eval₂ f (r v i) = q'.eval₂ f (r v i))
    (rt : ∀ v : Tame S, (P.mat (frob v.1.1)).charpoly.map f = ∏ i, (X - C (r v i))) :
    ∃ ψ, Chars P f ψ ∧ (∀ i a, ψ i a - 1 ∈ maximalIdeal R) ∧ ∀ (v : Tame S) i, ψ i v.φ = r v i := by
  have T (v : Tame S) (i) : ∃ χ : Dec v.1.1 →* R, Good χ ∧ ∀ g q, Poly P v g.1 q → χ g = q.eval₂ f (r v i) := by
    choose Q hQ using fun g : Dec v.1.1 => exists_poly h dp v g.2
    have k (g : Dec v.1.1) (q) (e : Poly P v g.1 q) := ev v _ _ ((hQ g).trans e.symm) i
    refine ⟨⟨⟨fun g => (Q g).eval₂ f (r v i), (k 1 1 (by simp [Poly, h.repIsFlagged.one])).trans (eval₂_one ..)⟩,
      fun a b => (k _ (Q a * Q b) (by rw [Poly, pol_mul, hQ, hQ]; simp [h.repIsFlagged.mul])).trans (eval₂_mul ..)⟩, ⟨fun g => ?_, fun J => ?_⟩, k⟩
    · have e := congrArg (Matrix.map · ((residue R).comp f) 0 0) (hQ g)
      simp only [map_pol, res_y h, Matrix.one_apply_eq] at e
      refine (hom_eval₂ ..).trans (.trans ?_ e)
      rw [one, ← eval_map]
      induction (Q g).map ((residue R).comp f) using poly_ind with
      | c a => simp
      | add _ _ a b => simp [a, b]
      | x _ a => simp [pol_mul, a]
    let _ := f.toAlgebra
    convert (((cont_y h).sub (.const 1)).isClosed_mem (((J.restrictScalars Λ).comap (aeval (r v i)).toLinearMap).map (pol P.t (P.x (frob v.1.1)).y))).preimage
      (continuous_subtype_val (p := (· ∈ Dec v.1.1))) using 1
    refine Set.ext fun g => ⟨fun m => ⟨Q g - 1, show eval₂ f (r v i) _ ∈ J by simpa using m, by rw [map_sub, hQ, pol_one]⟩, fun ⟨q, m, e⟩ => ?_⟩
    change (Q g).eval₂ f _ - 1 ∈ J
    rwa [k g (q + 1) (by simp [Poly, e]), eval₂_add, eval₂_one, add_sub_cancel_right]
  have H (i) (v : S.primes) : ∃ χ : Dec v.1 →* R, Good χ ∧ (Wild v.1 → ∀ g, χ g = f (P.δ v i g)) ∧
      ∀ w (g : Dec v.1) q, Poly P ⟨v, w⟩ g.1 q → χ g = q.eval₂ f (r ⟨v, w⟩ i) := (em (Wild v.1)).elim
    (fun w => (wild_char f h w i).imp fun _ a => ⟨a.1, fun _ => a.2, fun n => (n w).elim⟩) fun w => (T ⟨v, w⟩ i).imp fun _ a => ⟨a.1, w.elim, fun _ => a.2⟩
  choose χ gd a b using H
  choose ψ sm e using fun i => glue (by rw [← map_natCast f]; exact map_nonunit f _ h.p_mem) (gd i)
  have fr (v : Tame S) (i) : ψ i v.φ = r v i := (e i v.1 _ (frob_mem _)).trans ((b i v.1 v.2 _ X pol_X).trans (eval₂_X ..))
  exact ⟨ψ, ⟨fun v w g m i => (e i ⟨v, wild_mem w⟩ g m).trans (a i ⟨v, _⟩ w _), fun v g m q k i => by rw [fr, e i v.1 g m]; exact b i v.1 v.2 _ q k,
    by simpa only [fr] using rt⟩, sm, fr⟩

theorem exists_eig : ∃ e : Eig (n + 1) S Λ, e.BelongsTo₂ P := by
  have H (i) (v : S.primes) : ∃ χ : Dec v.1 →* Λ, Good χ ∧ (Wild v.1 → ∀ g, χ g = P.δ v i g) := (em (Wild v.1)).elim
    (fun w => (wild_char (.id Λ) h w i).imp fun _ a => ⟨a.1, fun _ => a.2⟩) fun w => ⟨1, by simp [Good], w.elim⟩
  choose χ gd a using H
  choose ψ sm e using fun i => glue h.p_mem (gd i)
  exact ⟨⟨⟨fun i => (ψ i).toHomUnits, fun v => P.η v, _⟩, fun v => (P.mat (frob v)).charpolyRev⟩, ⟨sm, fun _ => h.η_mem _⟩,
    fun v w g m i => (e i ⟨v, wild_mem w⟩ g m).trans (a i ⟨v, _⟩ w _), fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end ArtinAllFields.EF.Sh.ChartCharacters
