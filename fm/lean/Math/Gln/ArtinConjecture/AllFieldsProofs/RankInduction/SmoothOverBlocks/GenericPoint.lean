import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TangentVectors
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SmoothOverBlocks.Smooth
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.LocalDataOverBlocks
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.Smo
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem std_blk {n b : ℕ} : (blk D b).Std n b := ⟨fun _ _ _ => rfl, fun _ m => m.elim⟩

theorem exists_retract' {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (f : 𝕃 O D.K (2 * D.b) →ₐ[O] B) [IsLocalHom f]
    (l : (FlaggedLoci.𝔡 D.K).loc O (2 * D.b) ≤ RingHom.ker f) {I : Ideal B}
    (hI : FlaggedLoci.triv (DistinguishedWildPrimes D) (uL O D.K (2 * D.b)).toPar ≤ I.comap f) :
    ∃ φ : 𝕃 O D.K (2 * D.b) →ₐ[O] B, (FlaggedLoci.𝔡 D.K).loc O (2 * D.b) ≤ RingHom.ker φ ∧ FlaggedLoci.triv (DistinguishedWildPrimes D) (uL O D.K (2 * D.b)).toPar ≤ RingHom.ker φ ∧
      (∀ r, f r - φ r ∈ I) ∧ ∀ v ∉ DistinguishedWildPrimes D, ∀ g i, φ ((uL O D.K (2 * D.b)).δ v g i) = f ((uL O D.K (2 * D.b)).δ v g i) := by
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  let P := (uL O D.K (2 * D.b)).map f
  have H : IsFlaggedData P := flag_of f l
  have G : Good {v : WildPrime D.K | v ∈ DistinguishedWildPrimes D} (fun _ _ _ => (1 : B)) (fun _ _ => (1 : Mat (2 * D.b) B)) :=
    ⟨fun _ _ _ => ⟨fun _ _ => (one_mul 1).symm, .const 1, fun _ _ => rfl⟩, fun _ _ _ i k o => Matrix.one_apply_ne fun e => by subst e; simp [Out] at o,
      fun _ _ _ _ => Matrix.one_apply_eq _, fun _ _ => rfl, fun _ _ _ _ => (one_mul 1).symm, fun _ _ _ _ => .const _⟩
  let Q := repl P {v : WildPrime D.K | v ∈ DistinguishedWildPrimes D} (fun _ _ _ => (1 : B)) (fun _ _ => (1 : Mat (2 * D.b) B))
  have off (v g) {i k : Fin (2 * D.b + 1)} (e : i ≠ k) : (P.c v g).y i k = 0 := FlaggedLoci.eqn l (.cut v g i k (FlaggedLoci.across_univ (Fin.val_ne_of_ne e)))
  have δ1 {v} (m : v ∈ DistinguishedWildPrimes D) (g i) : Ideal.Quotient.mk I (P.δ v g i) = 1 :=
    Ideal.Quotient.eq.2 (by simpa [P] using hI (Ideal.subset_span ⟨v, m, g, i, rfl⟩))
  have near (a) : f (Ser.X O a) - Q.co a ∈ I := by
    rw [← FlaggedLoci.co_map, ← Ideal.Quotient.eq]
    rcases a with (_ | ⟨v, g, i⟩) | _ | ⟨v, g, a⟩
    · rfl
    · by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [Loc.co, Par.co, Q, repl, P, m] <;> simpa [P, sub_eq_zero] using δ1 m g i
    · rfl
    by_cases m : v ∈ DistinguishedWildPrimes D
    swap; · simp [Loc.co, Q, repl, P, m]
    rcases a with ⟨i, k⟩ | j
    · by_cases e : i = k
      · subst e; simpa [Loc.co, ElementCoordinate.val, Q, repl, P, m, FlaggedLoci.y_diag l, sub_eq_zero] using δ1 m g i
      · simpa [Loc.co, ElementCoordinate.val, Q, repl, P, m, e] using congrArg (Ideal.Quotient.mk I) (off v g e)
    · simp [Loc.co, ElementCoordinate.val, Q, repl, P, ratio, m]
      rw [Finset.prod_eq_one fun i _ => by simpa [P] using δ1 m g⁻¹ i, mul_one]
  have mem (a) : Q.co a ∈ maximalIdeal B := fun u => by
    have r := map_mem_maximalIdeal_of_isLocalHom f (Ser.X_mem a)
    rcases a with (_ | ⟨v, g, i⟩) | _ | ⟨v, g, ⟨i, k⟩ | j⟩ <;> rw [← FlaggedLoci.co_map] at r
    · exact r u
    · by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [Loc.co, Par.co, Q, repl, P, m] at u r
      exact r u
    · exact r u
    · by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [Loc.co, ElementCoordinate.val, Q, repl, P, m] at u r
      exact r u
    · by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [Loc.co, ElementCoordinate.val, Q, repl, P, m, IsUnit.mul_iff] at u r
      · exact r u.1
      · exact r u
  have X (a) : Q.hom O (Ser.X O a) = Q.co a := Ser.ev_X mem a
  have : IsLocalHom (Q.hom O) := (Ser.isLocalHom_iff _).2 fun a => by rw [X]; exact mem a
  have e := Loc.map_hom (O := O) mem
  have F' := H.repl G
  refine ⟨Q.hom O, F'.le_ker _ e (fun j _ => FlaggedLoci.eqn l (.zero j trivial)) (fun v g i k a => ?_) rfl
      (fun _ a ha => (f.commutes a).symm.trans (FlaggedLoci.eqn l (.modp a trivial ha))) (FlaggedLoci.eqn l .w) (fun v g i h a => by simp [Cond.diag] at a),
    Ideal.span_le.2 ?_, Ser.sub_mem _ _ fun a => by rw [X]; exact near a, fun v m g i => (congrArg (·.δ v g i) e).trans (δ_not m g i)⟩
  · have ne : i ≠ k := Fin.ne_of_val_ne (FlaggedLoci.across_ne a)
    by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [repl, m, ne]
    exact off v g ne
  · rintro _ ⟨v, m, g, i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    exact (congrArg (·.δ v g i) e).trans (replace_delta_of_mem m g i)

theorem core_apart {S : D.K.Lev} {𝔶 : Ideal (𝒰 O D.K (2 * D.b))} (U : IsUnobstructed₃ 𝔶 S)
    {v : WildPrime D.K} (hv : v ∉ DistinguishedWildPrimes D) {i k : Fin (2 * D.b + 1)} (ne : i ≠ k) :
    ∃ g, (uS O D.K (2 * D.b)).δ v g i - epow O g.1 1 * (uS O D.K (2 * D.b)).δ v g k ∉ sat (core O (2 * D.b) D S) 𝔶 := by
  have q := U.smooth.prime
  have dv : Cond.Valid ({ zero := .univ, modp := True } : Cond D.K) (2 * D.b) := ⟨by simp, by simp⟩
  have s₀ := dv.smooth_diag (O := O) D.f1
  have c₀ := s₀.isCompleteNoetherianLocal_quotient₄
  let f := Ideal.Quotient.mkₐ O ((FlaggedLoci.𝔡 D.K).loc O (2 * D.b))
  have lf : IsLocalHom f := FlaggedLoci.local_mk _
  have le : (FlaggedLoci.triv (DistinguishedWildPrimes D) (uL O D.K (2 * D.b)).toPar).map f ≤ maximalIdeal _ :=
    Ideal.map_le_iff_le_comap.2 fun r m => map_mem_maximalIdeal_of_isLocalHom f (a := r) (FlaggedLoci.triv_le (O := O) _ m)
  obtain ⟨φ, k₁, k₂, near, φδ⟩ := exists_retract' f (fun _ => Ideal.Quotient.eq_zero_iff_mem.2) (I := (FlaggedLoci.triv (DistinguishedWildPrimes D) (uL O D.K (2 * D.b)).toPar).map f) fun r h => Ideal.mem_map_of_mem _ h
  have hφ : (FlaggedLoci.𝔡 D.K).loc O (2 * D.b) ⊔ FlaggedLoci.triv (DistinguishedWildPrimes D) (uL O D.K (2 * D.b)).toPar ≤ RingHom.ker φ := sup_le k₁ k₂
  obtain ⟨g, hg⟩ := dv.avoids (O := O) D.f1 v ne
  refine ⟨g, fun z => ?_⟩
  have s : SmoothAt (toLoc O D.K (2 * D.b)) ((FlaggedLoci.𝔡 D.K).loc O (2 * D.b) ⊔ FlaggedLoci.triv (DistinguishedWildPrimes D) (uL O D.K (2 * D.b)).toPar) (core O (2 * D.b) D S) 𝔶 := by
    have l : (FlaggedLoci.𝔡 D.K).all O (2 * D.b) S ⊔ FlaggedLoci.triv (DistinguishedWildPrimes D) (uS O D.K (2 * D.b)).toPar ≤ 𝔶 := U.ge
    rw [← FlaggedLoci.map_triv, sup_le_iff, Ideal.map_le_iff_le_comap] at l
    have := (U.smooth_loc q l.1 le_rfl).sup l.2
    rwa [FlaggedLoci.map_triv] at this
  have z' : (uL O D.K (2 * D.b)).δ v g i - epow O g.1 1 * (uL O D.K (2 * D.b)).δ v g k ∈
      (sat (core O (2 * D.b) D S) 𝔶).comap (toLoc O D.K (2 * D.b)) := by
    have e (j) : toLoc O D.K (2 * D.b) ((uL O D.K (2 * D.b)).δ v g j) = (uS O D.K (2 * D.b)).δ v g j :=
      congrArg (fun P : Loc D.K (2 * D.b) (𝒰 O D.K (2 * D.b)) => P.δ v g j) map_toLoc
    rw [Ideal.mem_comap, map_sub, map_mul, e, e, epow, AlgHom.commutes]
    exact z
  rw [s.comap_sat] at z'
  have := q.comap (toLoc O D.K (2 * D.b))
  obtain ⟨w, hw, m⟩ := Smo.sat_iff.1 z'
  have m : φ w * φ _ = 0 := (map_mul φ _ _).symm.trans (hφ m)
  have w0 : φ w ≠ 0 := fun e => hw <| by
    have := near w
    rw [e, sub_zero] at this
    have h : w ∈ (FlaggedLoci.triv (DistinguishedWildPrimes D) (uL O D.K (2 * D.b)).toPar ⊔ (FlaggedLoci.𝔡 D.K).loc O (2 * D.b)) := by
      rw [← Ideal.mk_ker (I := (FlaggedLoci.𝔡 D.K).loc O (2 * D.b)), RingHom.ker_eq_comap_bot, ← Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
      exact this
    exact sup_le (le_sup_right.trans (s.le.trans (Ideal.comap_mono s.mem))) (le_sup_left.trans (s.le.trans (Ideal.comap_mono s.mem))) h
  have dom := (Ideal.Quotient.isDomain_iff_prime _).2 (dv.prime_diag (O := O) D.f1)
  refine hg (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  have := (mul_eq_zero.1 m).resolve_left w0
  rw [map_sub, map_mul, φδ v hv, φδ v hv] at this
  rw [epow, AlgHom.commutes] at this
  rw [map_sub, map_mul, epow]
  exact this

theorem smooth_blockMap {S : D.K.Lev} {𝔶 : Ideal (𝒰 O D.K (2 * D.b))} (U : IsUnobstructed₃ 𝔶 S) :
    SmoothAt (blockMap O D (2 * D.b) 0) (ordinaryBlockIdeal O D) ((blk D 0).all O (2 * D.b) S) (sat (core O (2 * D.b) D S) 𝔶) := by
  have q := U.regAt_core.isPrime_sat
  have cp : core O (2 * D.b) D S ≤ sat (core O (2 * D.b) D S) 𝔶 := le_sat U.smooth.prime
  have py : sat (core O (2 * D.b) D S) 𝔶 ≤ 𝔶 := sat_le U.smooth.prime U.ge le_rfl
  have l : (blk D 0).all O (2 * D.b) S ≤ sat (core O (2 * D.b) D S) 𝔶 :=
    sup_le (le_trans (le_trans le_sup_left le_sup_left) cp) (std_blk.le_core.trans cp)
  have s := U.smooth_loc q l py
  have s' := smoothAt_local_over_triangularBlocks (q.comap _) (s.le.trans (Ideal.comap_mono s.mem))
    (fun a ha => by rw [Ideal.mem_comap, AlgHom.commutes]; exact cp (FlaggedLoci.mem_core (.modp a trivial ha)))
    (fun v m i k ne => by
      obtain ⟨g, hg⟩ := core_apart U m ne
      refine ⟨g, fun z => hg ?_⟩
      have e (j) : toLoc O D.K (2 * D.b) ((uL O D.K (2 * D.b)).δ v g j) = (uS O D.K (2 * D.b)).δ v g j := congrArg (fun P : Loc D.K (2 * D.b) (𝒰 O D.K (2 * D.b)) => P.δ v g j) map_toLoc
      rw [Ideal.mem_comap, map_sub, map_mul, e, e, epow, AlgHom.commutes] at z
      exact z)
    (by
      obtain ⟨v, m⟩ := exists_off (D := D)
      have := D.two_le
      obtain ⟨g, hg⟩ := core_apart U m (i := 0) (k := 1) (by simp [Fin.ext_iff]; omega)
      by_contra! c
      refine hg ?_
      have e (j) : (uS O D.K (2 * D.b)).δ v g j - 1 ∈ sat (core O (2 * D.b) D S) 𝔶 := by
        have := c v m g j
        rw [Ideal.mem_comap, map_sub, map_one] at this
        rwa [show toLoc O D.K (2 * D.b) ((uL O D.K (2 * D.b)).δ v g j) = _ from congrArg (fun P : Loc D.K (2 * D.b) (𝒰 O D.K (2 * D.b)) => P.δ v g j) map_toLoc] at this
      have ε : epow O g.1 1 - 1 ∈ sat (core O (2 * D.b) D S) 𝔶 := by
        have := cp (FlaggedLoci.mem_core (n := 2 * D.b) (S := S) (.modp _ trivial (FlaggedLoci.eps_mem (O := O) g.1 1)))
        rwa [map_sub, map_one] at this
      convert sub_mem (sub_mem (e 0) (Ideal.mul_mem_right ((uS O D.K (2 * D.b)).δ v g 1) _ ε)) (e 1) using 1
      ring)
  exact toLoc_comp_eq_blockMap (O := O) (D := D) ▸ s.comp s'

theorem comap_max {S : D.K.Lev} {𝔶 : Ideal (𝒰 O D.K (2 * D.b))} (U : IsUnobstructed₃ 𝔶 S) :
    (sat (core O (2 * D.b) D S) 𝔶).comap (blockMap O D (2 * D.b) 0) = maximalIdeal _ := by
  have q := U.regAt_core.isPrime_sat
  have cp : core O (2 * D.b) D S ≤ sat (core O (2 * D.b) D S) 𝔶 := le_sat U.smooth.prime
  refine le_antisymm (le_maximalIdeal (q.comap _).ne_top) fun r hr => ?_
  have hX (a) : blockMap O D (2 * D.b) 0 (Ser.X O a) ∈ sat (core O (2 * D.b) D S) 𝔶 := by
    have e : blockMap O D (2 * D.b) 0 (Ser.X O a) = ((uS O D.K (2 * D.b)).block D 0).co a :=
      Ser.ev_X (Rep.block_mem D (P := (uS O D.K (2 * D.b)).toLoc) (fun a => Rep.universalSolution_coord_mem_maximalIdeal (.loc a)) (by omega)) a
    rw [e]
    have d {v} (m : v ∈ DistinguishedWildPrimes D) (g i) : (uS O D.K (2 * D.b)).δ v g i - 1 ∈ core O (2 * D.b) D S :=
      Ideal.mem_sup_right (Ideal.subset_span ⟨v, m, g, i, rfl⟩)
    refine cp ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have tri (v : WildPrime D.K) (g) : ((uS O D.K (2 * D.b)).c v g).y.map (Ideal.Quotient.mk (core O (2 * D.b) D S)) = Matrix.diagonal fun i => Ideal.Quotient.mk _ ((uS O D.K (2 * D.b)).δ v g i) := by
      ext i k
      by_cases e : i = k
      · subst e; simpa [sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.2 (FlaggedLoci.mem_core (n := 2 * D.b) (S := S) (.chr v g i))
      · simpa [e, Ideal.Quotient.eq_zero_iff_mem] using FlaggedLoci.mem_core (n := 2 * D.b) (S := S) (.cut v g i k (FlaggedLoci.across_univ (Fin.val_ne_of_ne e)))
    cases a with
    | w => exact Ideal.Quotient.eq_zero_iff_mem.2 (FlaggedLoci.mem_core .w)
    | δ v g i => simpa [Blk.co, Loc.block, Par.δ, sh_zero, sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.2 (d v.2 g i)
    | c v g i k =>
      have one : ((uS O D.K (2 * D.b)).c v.1 g).y.map (Ideal.Quotient.mk (core O (2 * D.b) D S)) = 1 := by
        rw [tri, ← Matrix.diagonal_one]; congr 1; funext i
        simpa [sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.2 (d v.2 g i)
      have : (((uS O D.K (2 * D.b)).block D 0).c v g).map (Ideal.Quotient.mk (core O (2 * D.b) D S)) = 1 := by
        have := congrArg (fun P => Blk.c P v g) (map_block (Ideal.Quotient.mk (core O (2 * D.b) D S)) (uS O D.K (2 * D.b)).toLoc)
        refine this.symm.trans ?_
        rw [block_c _ _ _ (by intro i k o; simpa [show i ≠ k by rintro rfl; simp [Out] at o] using congrFun₂ (tri v.1 g) i k)]
        exact one
      rcases eq_or_ne i k with e | e
      · subst e; simpa [Blk.co, sub_eq_zero] using congrFun₂ this i i
      · simpa [Blk.co, e] using congrFun₂ this i k
  rw [Ideal.mem_comap, ← sub_add_cancel r (algebraMap O _ (Ser.const O r)), map_add, AlgHom.commutes]
  refine add_mem ?_ (cp (FlaggedLoci.mem_core (.modp _ trivial (Ser.mem_max_iff.1 hr))))
  exact (Ideal.span_le (I := (sat (core O (2 * D.b) D S) 𝔶).comap (blockMap O D (2 * D.b) 0))).2 (Set.range_subset_iff.2 hX) (Ser.sub_const_mem r)

theorem p_notMem {S : D.K.Lev} {𝔶 : Ideal (𝒰 O D.K (2 * D.b))} (U : IsUnobstructed₃ 𝔶 S) {𝔠 : Cond D.K} (h : 𝔠.At 𝔶) (h0 : ¬ 𝔠.modp) :
    (p : 𝒰 O D.K (2 * D.b)) ∉ sat (𝔠.diag.all O (2 * D.b) S) 𝔶 := fun z => by
  have s := h.toValid.smooth_diag (O := O) D.f1
  have z' : (p : 𝕃 O D.K (2 * D.b)) ∈ 𝔠.diag.loc O (2 * D.b) := by
    rw [← U.comap_diag h, Ideal.mem_comap, map_natCast]; exact z
  have z'' : (p : O) ∈ sat (𝔠.coef O) ((maximalIdeal _).comap (Algebra.ofId O (𝕃 O D.K (2 * D.b)))) := by
    rw [← s.comap_sat, Ideal.mem_comap, map_natCast]; exact le_sat s.prime z'
  have := s.prime.comap (Algebra.ofId O (𝕃 O D.K (2 * D.b)))
  obtain ⟨u, hu, m⟩ := Smo.sat_iff.1 z''
  have c : 𝔠.coef O = ⊥ := Ideal.span_eq_bot.2 fun r h => (h0 h.1).elim
  rw [c, Ideal.mem_bot] at m
  rcases mul_eq_zero.1 m with e | e
  · exact hu (e ▸ zero_mem _)
  · exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast e)

end ArtinAllFieldsProofs.LocalDataOverBlocks
