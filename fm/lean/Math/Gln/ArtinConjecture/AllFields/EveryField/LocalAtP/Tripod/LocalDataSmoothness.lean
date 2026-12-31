import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Jet
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Lo.K
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O R Λ : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {S : D.K.Lev} {𝔠 : Cond D.K}
  [CommRing R] [CommRing Λ] [Algebra O R] [Algebra Λ R] {P : Loc D.K n R} {l : Empty → R}

theorem std_zero_exponent : Std D (0 : Exp Empty n) D.K.G := ⟨isAssociativeExponents_zero, .inl rfl⟩

theorem toFlag (h : IsPlainLocalData 0 D.K.G Λ P l) (z : 𝔠.ideal O P = ⊥) : Flag 𝔠 O Λ P.t (ys P) ∧ flag P.t (ys P) = P :=
  have e {r} (m : 𝔠.Eqn O P r) : r = 0 := Ideal.span_eq_bot.1 z r m
  ⟨flag_of z h.c_one (fun v g k => by rw [h.c_mul, dmul_zero_exp_eq_omul]) h.c_cont h.δ_tors,
    Loc.ext (e .w).symm (funext₃ fun v g i => sub_eq_zero.1 (e (.chr v g i))) rfl (funext₂ fun v g => El.ext rfl (h.c_e v g).symm)⟩

theorem ofFlag {t} {y : TriangularComponentFamily D n R} (h : Flag 𝔠 O Λ t y) : IsPlainLocalData 0 D.K.G Λ (flag t y) l := by
  refine ⟨fun v => (h.loc v).diag, fun v i => (h.loc v).cont i i, fun v => (h.loc v).tors, fun _ _ => rfl, fun v => (h.loc v).one,
    fun v a b => by rw [dmul_zero_exp_eq_omul]; exact (h.loc v).map_mul_eq_omul _ a b, fun v => (h.loc v).cont, fun v m => ?_⟩
  have b := base_eq_of_carry m
  have u := up_base v
  rw [show carry D v = 1 from if_pos b]
  generalize base D v = w at b u
  subst b
  intro g h e
  obtain rfl : g = h := Subtype.ext (Subtype.ext (by rwa [mul_one, one_mul] at e))
  exact ⟨(star_of_mem (one_mem _)).symm, by rw [if_pos u]⟩

variable (O n 𝔠) in
abbrev plainConditionIdeal : Ideal (PlainLocalUniversalRing O D Empty n) := plainLocalIdeal O D 0 D.K.G ⊔ 𝔠.ideal O (uQ O D Empty n)

theorem exists_flag_of_kloc_le_ker [IsCNL R] (f : PlainLocalUniversalRing O D Empty n →ₐ[O] R) [IsLocalHom f] (h : plainConditionIdeal O n 𝔠 ≤ RingHom.ker f) : ∃ t y, Flag 𝔠 O R t y ∧ flag t y = (uQ O D Empty n).map f :=
  ⟨_, _, toFlag ((std_zero_exponent.plainLocalIdeal_le f).1 (le_sup_left.trans h)) ((ideal_le_ker f).1 (le_sup_right.trans h))⟩
theorem isNoetherianRing_quotient_kloc : IsNoetherianRing (_ ⧸ plainConditionIdeal O n 𝔠) := FlaggedLoci.noeth le_sup_left (have := (std_zero_exponent (D := D) (n := n)).isCNL_quotient_plainLocalIdeal (O := O); inferInstance)

theorem loc_le_comap_kloc : 𝔠.loc O n ≤ (plainConditionIdeal O n 𝔠).comap (inc O D n) := fun r hr => Ideal.mem_comap.2 <| mem_of_forall_isLocalHom_eq_zero isNoetherianRing_quotient_kloc fun B _ _ _ f _ l => by
  obtain ⟨t, y, h, e⟩ := exists_flag_of_kloc_le_ker f l
  rw [← map_inc, ← map_comp] at e
  exact sup_le ((locs_le_ker_iff_isLoc (f.comp (inc O D n))).2 (e ▸ h.isLoc)) ((ideal_le_ker (P := uL O D.K n) (𝔠 := 𝔠) _).2 (e ▸ h.ideal)) hr

theorem flag_mem {I : Ideal R} (m : ∀ a, P.co a ∈ I) : ∀ a, (flag P.t (ys P)).co a ∈ I := by
  have k (v g i k) : (ys P v g - 1) i k ∈ I := m (.c v g (.y i k))
  rintro ((_ | ⟨v, g, i⟩) | j | ⟨v, g, ⟨i, j⟩ | _⟩)
  exacts [zero_mem _, by have := k v g i i; rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this, m (.t j), k v g i j, zero_mem _]

theorem smoothAt_kloc_of_avoids (c : 𝔠.Valid n) {𝔮 : Ideal (PlainLocalUniversalRing O D Empty n)} (q : 𝔮.IsPrime) (l : plainConditionIdeal O n 𝔠 ≤ 𝔮) (av : (uQ O D Empty n).Avoids O 1 𝔮) :
    SmoothAt (Algebra.ofId O _) (𝔠.coef O) (plainConditionIdeal O n 𝔠) 𝔮 := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : _ →ₐ[O] _, (uQ O D Empty n).map ρ = flag (uL O D.K n).t (ys (uL O D.K n)) :=
    ⟨_, map_ev (flag_mem fun a => by rw [uL, co_of]; exact Ser.X_mem a) Empty.elim⟩
  have le : plainConditionIdeal O n 𝔠 ≤ (𝔠.loc O n).comap ρ := fun r hr => Ideal.mem_comap.2 <|
    mem_of_forall_isLocalHom_eq_zero (FlaggedLoci.noeth (I := locs O D.K n) le_sup_left inferInstance) fun B _ _ _ f _ l => by
      have h := of_isLoc ((locs_le_ker_iff_isLoc f).1 (le_sup_left.trans l)) ((ideal_le_ker f).1 (le_sup_right.trans l))
      refine (?_ : plainConditionIdeal O n 𝔠 ≤ RingHom.ker (f.comp ρ)) hr
      rw [sup_le_iff, std_zero_exponent.plainLocalIdeal_le, ideal_le_ker, map_comp, hρ, flag_map _ (map_zero f)]
      exact ⟨ofFlag h, h.ideal⟩
  refine retract le loc_le_comap_kloc (fun r => mem_of_forall_isLocalHom_eq_zero isNoetherianRing_quotient_kloc fun B _ _ _ f _ l => ?_) q l
    (c.smooth D.f1 (q.comap _) (loc_le_comap_kloc.trans (Ideal.comap_mono l)) ((avoids_comap map_inc).2 av))
  obtain ⟨t, y, -, e⟩ := exists_flag_of_kloc_le_ker f l
  have : IsLocalHom (algebraMap O B) := ⟨fun a u => (AnalyticLocalRing.loc (O := O) (B := PlainLocalUniversalRing O D Empty n)).1 a (.of_map f _ (by rwa [f.commutes]))⟩
  have : (uQ O D Empty n).map ((f.comp (inc O D n)).comp ρ) = (uQ O D Empty n).map f := by
    rw [map_comp, hρ, flag_map _ (map_zero _)]
    rw [← map_inc] at e ⊢
    exact (congrArg (fun P : Loc D.K n B => flag P.t (ys P)) e).symm.trans e
  rw [map_sub, sub_eq_zero]
  exact AlgHom.congr_fun (Ser.hom_ext ((f.comp (inc O D n)).comp ρ) f (Sum.forall.2 ⟨X_eq this, nofun⟩)) r

theorem regAt_pall_of_avoids (c : 𝔠.Valid n) (ch : ¬ 𝔠.modp) {𝔭} (s : SmoothAt (plainLocalToUniversal O D Empty n) (plainLocalIdeal O D 0 D.K.G) (plainSolutionIdeal O 0 D.K.G S) 𝔭)
    (l : 𝔠.ideal O (uP O D Empty n).toLoc ≤ 𝔭) (av : (uP O D Empty n).Avoids O 1 𝔭) : RegAt (conditionSolutionIdeal O 0 D.K.G 𝔠 S) 𝔭 := by
  rw [conditionSolutionIdeal]; rw [← map_plainLocalToUniversal, ← Cond.map_ideal] at l ⊢
  have s := s.sup (Ideal.map_le_iff_le_comap.1 l)
  have s := s.comp (smoothAt_kloc_of_avoids c (s.prime.comap _) (s.le.trans (Ideal.comap_mono s.mem)) ((avoids_comap map_plainLocalToUniversal).2 av))
  rw [show 𝔠.coef O = ⊥ from Ideal.span_eq_bot.2 fun _ h => (ch h.1).elim] at s
  exact s.regAt' (.of_ringEquiv (RingEquiv.quotientBot O).symm)

theorem lift {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} (c : 𝔠.Valid n) (ch : ¬ 𝔠.modp) {f : R →ₐ[E.κ] R'} (onto : Function.Surjective f) {y : TriangularComponentFamily D n R'} (h : ∀ v, At 𝔠 v O E.Λ (y v))
    {y₀ : TriangularComponentFamily D n E.Λ} (r : ∀ v g i k, R'.r (y v g i k) = algebraMap _ _ (y₀ v g i k)) (m : ∀ v g i k, (y₀ v g - 1) i k ∈ maximalIdeal _)
    (av : (flag 0 y₀).Avoids O 1 ⊥) : ∃ Y : TriangularComponentFamily D n R, (∀ v, At 𝔠 v O E.Λ (Y v)) ∧ ∀ v g i k, f (Y v g i k) = y v g i k := by
  have F : Flag 𝔠 O E.Λ 0 y := ⟨fun _ _ => rfl, fun _ a => (ch a).elim, h⟩
  have m : ∀ a, Sum.elim (flag 0 y₀).co Empty.elim a ∈ maximalIdeal _ := by
    rintro (((_ | ⟨v, g, i⟩) | j | ⟨v, g, ⟨i, j⟩ | _⟩) | ⟨⟨⟩⟩)
    exacts [zero_mem _, by have := m v g i i; rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this, zero_mem _, m v g i j, zero_mem _]
  obtain ⟨z, zX⟩ : ∃ z : PlainLocalUniversalRing O D Empty n →ₐ[O] E.Λ, ∀ a, z (Ser.X O a) = Sum.elim (flag 0 y₀).co Empty.elim a := ⟨_, Ser.ev_X m⟩
  have loc : IsLocalHom z := (Ser.isLocalHom_iff z).2 fun a => zX a ▸ m a
  have ez : (uQ O D Empty n).map z = flag 0 y₀ := by simp only [uQ, map_of, zX, Sum.elim_inl, of_co]
  have r : (flag 0 y).map R'.r = (flag 0 y₀).map (algebraMap _ _) := by ext <;> simp [flag, r]
  obtain ⟨x, ⟨rfl, k⟩, -⟩ := Tay.existsUnique z (Sum.forall.2 ⟨fun a => by
    have := congrArg (·.co a) r
    simp only [Rep.loc_co_map] at this; rw [zX]; exact this, nofun⟩) (ofFlag (l := Empty.elim) F).fg
  have e : (uQ O D Empty n).map x.f = flag 0 y := by simp only [uQ, map_of, k, Sum.elim_inl, of_co]
  have le : plainConditionIdeal O n 𝔠 ≤ x.ker := sup_le ((std_zero_exponent.jet_loc_iff x).2 (e ▸ ofFlag F)) ((ideal_le_ker _).2 (e ▸ F.ideal))
  have s := smoothAt_kloc_of_avoids c (RingHom.ker_isPrime x.pt) (fun a m => by simpa [x.res] using congrArg R'.r (RingHom.mem_ker.1 (le m))) ((avoids_comap ez).2 av)
  obtain ⟨w, l, rfl, -⟩ := x.lift s le onto (y := cj R (Algebra.ofId O _)) (Ideal.span_le.2 fun _ h => (ch h.1).elim) (Tay.ext (Subsingleton.elim ..) (Subsingleton.elim ..))
  have : IsLocalHom w.pt := loc
  exact ⟨_, (toFlag ((std_zero_exponent.jet_loc_iff w).1 (le_sup_left.trans l)) ((ideal_le_ker _).1 (le_sup_right.trans l))).1.loc, fun v g i k => congrArg (fun P => (P.c v g).y i k) e⟩

end ArtinAllFields.EF.LocalAtP.Lo.K
