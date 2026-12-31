import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.TangentVectors
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.FlaggedLoci
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ} {𝔠 : Cond F}
  {R B : Type} [CommRing R] [CommRing B] [Algebra O B]

theorem reg_retract [IsRegularLocalRing R] {I : Ideal R} (le : I ≤ maximalIdeal R) (φ : R →+* R) (k : I ≤ RingHom.ker φ) (h : ∀ r, r - φ r ∈ I) :
    IsRegularLocalRing (R ⧸ I) := by
  classical
  obtain ⟨s, hs, min⟩ := exists_minimal_of_wellFoundedLT (fun s : Finset R => Ideal.span s = I) I.fg_of_isNoetherianRing
  have e : Ideal.span (Set.range (Subtype.val : s → R)) = I := by simpa using hs
  have m (i : s) : i.1 ∈ I := e.le (Ideal.subset_span ⟨i, rfl⟩)
  rw [← e]
  refine RegularLocalRings.Indep.quotient ⟨fun i => le (m i), fun c sq i => ?_⟩
  have key {r} (hr : r ∈ maximalIdeal R ^ 2) : r - φ r ∈ maximalIdeal R * I := by
    rw [pow_two] at hr
    refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) fun a b x y => ?_
    · convert add_mem (Ideal.mul_mem_mul ha (h b)) (Ideal.mul_mem_mul (sub_mem hb (le (h b))) (h a)) using 1
      rw [map_mul]; ring
    · rw [map_add, add_sub_add_comm]; exact add_mem x y
  replace sq := key sq
  rw [show φ (∑ i, c i * i.1) = 0 from k (sum_mem fun i _ => I.mul_mem_left _ (m i)), sub_zero, ← e] at sq
  obtain ⟨a, ha, q⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 sq
  rw [Finsupp.sum_fintype _ _ (by simp)] at q
  refine (Submodule.sub_mem_iff_left _ (ha i)).1 fun u => Finset.notMem_erase i.1 s (min ?_ (s.erase_subset i.1) i.2)
  have z : ∑ j, (c j - a j) * j.1 = 0 := by simp [sub_mul, ← q, -Finset.univ_eq_attach]
  rw [Fintype.sum_eq_add_sum_compl i, ← eq_neg_iff_add_eq_zero] at z
  have : i.1 ∈ Ideal.span (s.erase i.1 : Set R) := by
    rw [← Ideal.unit_mul_mem_iff_mem _ u, z]
    exact neg_mem (sum_mem fun j hj => Ideal.mul_mem_left _ _ (Ideal.subset_span (by simpa using hj)))
  refine (Submodule.span_insert_eq_span this).symm.trans ?_
  rwa [← Finset.coe_insert, Finset.insert_erase i.2]

variable (F) in
abbrev 𝔡 : Cond F := .diag { zero := .univ, modp := True }
def triv (V : Set (WildPrime F)) (P : Par F n R) : Ideal R := .span {r | ∃ v ∈ V, ∃ g i, r = P.δ v g i - 1}
variable (V : Set (WildPrime F))

theorem triv_le : triv V (uL O F n).toPar ≤ maximalIdeal _ := Ideal.span_le.2 <| by
  rintro _ ⟨v, -, g, i, rfl⟩
  simpa only [uL, Loc.of, Par.of, add_sub_cancel_left, SetLike.mem_coe] using Ser.X_mem _

theorem map_triv : (triv V (uL O F n).toPar).map (toLoc O F n) = triv V (uS O F n).toPar := by
  rw [triv, Ideal.map_span, triv]
  congr 1; ext r; constructor
  · rintro ⟨_, ⟨v, m, g, i, rfl⟩, rfl⟩; exact ⟨v, m, g, i, by simp⟩
  · rintro ⟨v, m, g, i, rfl⟩; exact ⟨_, ⟨v, m, g, i, rfl⟩, by simp⟩

theorem co_map (f : 𝕃 O F n →ₐ[O] B) (a) : ((uL O F n).map f).co a = f (Ser.X O a) := by
  rcases a with (_ | _) | _ | ⟨v, g, _ | _⟩ <;> simp [Loc.co, Par.co, ElementCoordinate.val, uL, Loc.of, Par.of, ElementCoordinate.of, Matrix.one_apply]

theorem exists_retract [IsCNL B] (f : 𝕃 O F n →ₐ[O] B) [IsLocalHom f] (l : (𝔡 F).loc O n ≤ RingHom.ker f) {I : Ideal B} (le : I ≤ maximalIdeal B)
    (hI : triv V (uL O F n).toPar ≤ I.comap f) :
    ∃ φ : 𝕃 O F n →ₐ[O] B, (𝔡 F).loc O n ≤ RingHom.ker φ ∧ triv V (uL O F n).toPar ≤ RingHom.ker φ ∧ ∀ r, f r - φ r ∈ I := by
  classical
  have := analyticLocalRing_of_isLocalHom f
  have H := isLoc l
  have t0 (j) : f ((uL O F n).t j) = 0 := eqn l (.zero j trivial)
  have off (v g) {i k : Fin (n + 1)} (e : i ≠ k) : f (((uL O F n).c v g).y i k) = 0 := eqn l (.cut v g i k (across_univ (Fin.val_ne_of_ne e)))
  have δ1 {v} (m : v ∈ V) (g i) : Ideal.Quotient.mk I (f ((uL O F n).δ v g i)) = 1 :=
    Ideal.Quotient.eq.2 (by simpa using hI (Ideal.subset_span ⟨v, m, g, i, rfl⟩))
  obtain ⟨μ, hμ⟩ : ∃ μ : ∀ v : WildPrime F, Fin n → Dec v.1 →* B, ∀ v j g, μ v j g = ∏ i : Fin (n + 1) with j.1 < i.1, f ((uL O F n).δ v g i) :=
    ⟨fun v j => ∏ i : Fin (n + 1) with j.1 < i.1, chr l v i, by simp [chr_apply]⟩
  let Q : Loc F n B := ⟨⟨f (uL O F n).w, fun v g i => if v ∈ V then 1 else f ((uL O F n).δ v g i)⟩, f ∘ (uL O F n).t,
    fun v g => if v ∈ V then ⟨1, fun j => f (((uL O F n).c v g).e j) * μ v j g⁻¹⟩ else ((uL O F n).c v g).map f⟩
  have near (a) : f (Ser.X O a) - Q.co a ∈ I := by
    rw [← co_map, ← Ideal.Quotient.eq]
    rcases a with (_ | ⟨v, g, i⟩) | _ | ⟨v, g, a⟩
    · rfl
    · by_cases m : v ∈ V <;> simp [Loc.co, Par.co, Q, m, δ1]
    · rfl
    by_cases m : v ∈ V
    swap; · simp [Loc.co, Q, m]
    rcases a with ⟨i, k⟩ | j
    · by_cases e : i = k
      · simp [Loc.co, ElementCoordinate.val, Q, m, e, y_diag l, δ1 m]
      · simp [Loc.co, ElementCoordinate.val, Q, m, e, off v g e]
    · simp [Loc.co, ElementCoordinate.val, Q, m, hμ, δ1 m]
  have mem (a) : Q.co a ∈ maximalIdeal B := (Submodule.sub_mem_iff_right _ ((Ser.isLocalHom_iff f).1 ‹_› a)).1 (le (near a))
  have X (a) : Q.hom O (Ser.X O a) = Q.co a := Ser.ev_X mem a
  have : IsLocalHom (Q.hom O) := (Ser.isLocalHom_iff _).2 fun a => by rw [X]; exact mem a
  have e := Loc.map_hom (O := O) mem
  refine ⟨Q.hom O, sup_le ?_ ?_, Ideal.span_le.2 ?_, Ser.sub_mem _ _ fun a => by rw [X]; exact near a⟩
  · rw [locs_le_ker_iff_isLoc, e]
    refine ⟨fun v i => ?_, fun v => ?_, fun v g h => ?_⟩ <;> by_cases m : v ∈ V <;> simp only [Q, m, if_true, if_false]
    · exact ⟨by simp, .const 1, fun _ _ => rfl⟩
    · exact H.chr v i
    · refine ⟨El.ext rfl (funext fun j => mul_eq_zero_of_left (congrArg (·.e j) (H.comp v).one) _), fun g h => El.ext (by simp) (funext fun j => ?_), ?_⟩
      · have one : (1 : Mat n B) ∈ tri n B true := fun i k o => Matrix.one_apply_ne (ne_of_gt o)
        have q := congrArg (·.e j) ((H.comp v).mul g h)
        have inv (g) : μ v j g * μ v j g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        simp only [groupLaw₂, Loc.map_c, Loc.map_t, El.map_y, El.map_e, Function.comp_apply, defect_tri _ (y_tri l v g) (y_tri l v h),
          minor_tri _ (y_tri l v _), Matrix.map_apply, y_diag l, ← hμ, t0] at q
        simp only [groupLaw₂, defect_tri _ one one, minor_one, Function.comp_apply, t0, q, mul_inv_rev, map_mul]
        linear_combination f (((uL O F n).c v h).e j) * μ v j h⁻¹ * inv g + f (((uL O F n).c v g).e j) * μ v j g⁻¹ * inv h
      · rintro (⟨i, k⟩ | j) <;> simp only [ElementCoordinate.val, hμ]
        · exact .const _
        · exact ((H.comp v).cont (.e j)).mul (.prod _ fun i _ => (H.chr v i).cont.comp continuous_inv)
    · exact H.comp v
    · simp [El.a, t0]
    · exact H.tors v g h
  · rw [← Ideal.map_eq_bot_iff_le_ker, Cond.map_ideal, e, Cond.ideal, Ideal.span_eq_bot]
    have o (v g) {i k : Fin (n + 1)} (e : i ≠ k) : (Q.c v g).y i k = 0 := by by_cases m : v ∈ V <;> simp [Q, m, e, off v g e]
    intro r h
    cases h with
    | w => exact eqn l .w
    | tri v g i k a => exact o v g (by rintro rfl; simp [Out] at a)
    | chr v g i => by_cases m : v ∈ V <;> simp [Q, m, y_diag l]
    | tors v g j a => by_cases m : v ∈ V <;> simp [Q, m, eqn l (.tors v g j a)]
    | wt v g i h a _ => cases a
    | zero j _ => exact t0 j
    | cut v g i k a => exact o v g (Fin.ne_of_val_ne (across_ne a))
    | half v g i k a _ => exact a.elim
    | tie v g i k a => exact a.elim
    | modp a b c => exact (f.commutes a).symm.trans (eqn l (.modp a b c))
  · rintro _ ⟨v, m, g, i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    exact (congrArg (·.δ v g i) e).trans (if_pos m)

theorem reg_of_regAt [IsLocalRing R] {I : Ideal R} (h : RegAt I (maximalIdeal R)) : IsRegularLocalRing (R ⧸ I) := by
  obtain ⟨_, h⟩ := h
  let e := IsLocalization.atUnits R (maximalIdeal R).primeCompl (S := Localization.AtPrime (maximalIdeal R)) fun x h => not_not.1 h
  exact .of_ringEquiv (Ideal.quotientEquiv I (I.map (algebraMap R _)) e.toRingEquiv rfl).symm

theorem reg_core (f1 : F.F1) : IsRegularLocalRing (𝕃 O F n ⧸ (𝔡 F).loc O n ⊔ triv V (uL O F n).toPar) := by
  have v : Cond.Valid ({ zero := .univ, modp := True } : Cond F) n := ⟨by simp, by simp⟩
  have s := v.smooth_diag (O := O) f1
  have c : IsCNL (𝕃 O F n ⧸ (𝔡 F).loc O n) := s.isCompleteNoetherianLocal_quotient₄
  have r : IsRegularLocalRing (𝕃 O F n ⧸ (𝔡 F).loc O n) := reg_of_regAt (s.regAt reg_coef)
  have loc := local_mk (O := O) ((𝔡 F).loc O n)
  have le : (triv V (uL O F n).toPar).map (Ideal.Quotient.mk ((𝔡 F).loc O n)) ≤ maximalIdeal _ :=
    Ideal.map_le_iff_le_comap.2 fun r m u => triv_le V m (loc.1 r u)
  obtain ⟨φ, a, b, c⟩ := exists_retract V (mkₐ O ((𝔡 F).loc O n)) (fun _ => eq_zero_iff_mem.2) le fun _ => Ideal.mem_map_of_mem _
  have := reg_retract le (lift _ φ.toRingHom a) (Ideal.map_le_iff_le_comap.2 b) (mk_surjective.forall.2 c)
  exact .of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup ..)

end ArtinAllFields.EF.RankInduction₂.FlaggedLoci
