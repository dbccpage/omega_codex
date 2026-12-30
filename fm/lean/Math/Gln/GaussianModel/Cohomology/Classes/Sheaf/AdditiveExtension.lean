import Gln.GaussianModel.Cohomology.Classes.Sheaf.Koszul

namespace RamanujanBound.Variety.Rep
open CategoryTheory Function GaussianCohomology Filter

variable {B : Type*} [AddCommGroup B]

structure Exactness {α : Type*} (S : α → α → α → Prop) : Prop where
  schanuel {K L K' L' E} : S K L E → S K' L' E → ∃ M, S K M L' ∧ S K' M L
  noether {K L E A C} : S K L E → S A E C → ∃ M, S M L C ∧ S K M A

theorem Exactness.extend {α : Type*} {S : α → α → α → Prop} (H : Exactness S) (P : ℕ → α → Prop) (mono : ∀ n E, P 0 E → P n E)
    (ext : ∀ {n K L E}, S K L E → P n K → P n E → P n L) (cover : ∀ n E, P n E → ∃ K L, S K L E ∧ P 0 L)
    (ker : ∀ {n K L E}, S K L E → P n L → P (n + 1) E → P n K) {μ : α → B} (a : ∀ ⦃K L E⦄, S K L E → P 0 K → P 0 L → P 0 E → μ L = μ K + μ E) (n : ℕ) :
    ∃ ν : α → B, (∀ ⦃K L E⦄, S K L E → P n K → P n L → P n E → ν L = ν K + ν E) ∧ ∀ E, P 0 E → ν E = μ E := by
  induction n with
  | zero => exact ⟨μ, a, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ν, a, e⟩ := ih
    choose! K L s l using cover (n + 1)
    have key {K' L' E} (t : S K' L' E) (p : P n L') (q : P (n + 1) E) : ν (L E) - ν (K E) = ν L' - ν K' := by
      obtain ⟨M, x, y⟩ := H.schanuel (s E q) t
      have l := mono n _ (l E q)
      have m := ext y (ker t p q) l
      rw [sub_eq_sub_iff_add_eq_add, add_comm, ← a y (ker t p q) m l, a x (ker (s E q) l q) m p, add_comm]
    refine ⟨fun E => ν (L E) - ν (K E), fun A E C t x y z => ?_, fun E p => ?_⟩ <;> dsimp only
    · obtain ⟨M, b, c⟩ := H.noether (s E y) t
      have l := mono n _ (l E y)
      rw [key b l z, key c (ker b l z) x]; abel
    · have q := mono (n + 1) E p
      have l := mono n _ (l E q)
      rw [a (s E q) (ker (s E q) l q) l (mono n E p), e E p]; abel

variable {k : Type} [Field k] {X : Variety k} {R : Type} [Ring R] [Algebra k R] {A E K L M : X.Rep R} {g h g' h' : X.G}

theorem like_ker {u : K ⟶ L} {v : L ⟶ E} (i : Injective u.hom) (e : Exact u.hom v.hom) : K.Like (ker v) :=
  like_of_bijective (lift u e.apply_apply_eq_zero) ⟨fun _ _ h => i (congrArg Subtype.val h), fun m => ((e m.1).1 m.2).imp fun _ => Subtype.ext⟩

theorem exists_pullback (v : L ⟶ E) (w : A ⟶ E) : ∃ (M : X.Rep R) (p : M ⟶ L) (q : M ⟶ A),
    (∀ m, p m = 0 → q m = 0 → m = 0) ∧ ∀ l a, v l = w a ↔ ∃ m, p m = l ∧ q m = a := by
  refine ⟨ker (copair v (-w)), fromKer _ ≫ L.fst A, fromKer _ ≫ L.snd A, fun _ a b => Subtype.ext (Prod.ext a b), fun l a =>
    ⟨fun e => ⟨⟨(l, a), add_neg_eq_zero.2 e⟩, rfl, rfl⟩, ?_⟩⟩
  rintro ⟨m, rfl, rfl⟩
  exact add_neg_eq_zero.1 m.2

theorem short_pullback {u : K ⟶ L} {v : L ⟶ E} {w : A ⟶ E} {p : M ⟶ L} {q : M ⟶ A} (s : Injective u.hom ∧ Exact u.hom v.hom ∧ X.SurjOn .univ v.hom)
    (inj : ∀ m, p m = 0 → q m = 0 → m = 0) (H : ∀ l a, v l = w a ↔ ∃ m, p m = l ∧ q m = a) : K.Short M A := by
  refine (short_ker q (surjOn_iff.2 fun x hx m => ?_)).congr ((like_ker (u := fromKer q ≫ p) ?_ fun l => ?_).trans (like_ker s.1 s.2.1).symm) (.refl _) (.refl _)
  · obtain ⟨a, n, l, e⟩ := surjOn_iff.1 s.2.2 x hx (w m)
    exact ⟨a, n, ((H l (a • m)).1 (by rwa [map_smul])).imp fun _ => And.right⟩
  · exact (injective_iff_map_eq_zero _).2 fun m z => Subtype.ext (inj _ z m.2)
  · have := H l 0
    rw [map_zero] at this
    exact this.trans ⟨fun ⟨m, a, b⟩ => ⟨⟨m, b⟩, a⟩, fun ⟨m, a⟩ => ⟨m.1, a, m.2⟩⟩

theorem exactness : Exactness (Short (X := X) (Λ := R)) where
  schanuel s t := by
    obtain ⟨u, v, s⟩ := s.exists_exact
    obtain ⟨u', w, t⟩ := t.exists_exact
    obtain ⟨M, p, q, i, H⟩ := exists_pullback v w
    exact ⟨M, (short_pullback s i H).congr (like_H _).symm (.refl _) (like_H _).symm,
      (short_pullback (w := v) t (fun m a b => i m b a) fun _ _ => eq_comm.trans ((H ..).trans (exists_congr fun _ => and_comm))).congr
        (like_H _).symm (.refl _) (like_H _).symm⟩
  noether s t := by
    obtain ⟨u, v, s⟩ := s.exists_exact
    obtain ⟨w, z, inj, e, t⟩ := t.exists_exact
    obtain ⟨M, p, q, i, H⟩ := exists_pullback v w
    refine ⟨M, (Short.of_on p (v ≫ z) (.of_injective ((injective_iff_map_eq_zero _).2 fun m a => i m a (inj ?_))) (.of_exact fun l => (e _).trans ?_)
      (t.comp s.2.2)).congr (.refl _) (like_H _).symm (like_H _).symm, (short_pullback s i H).congr (like_H _).symm (.refl _) (like_H _).symm⟩
    · exact ((H ..).2 ⟨m, a, rfl⟩).symm.trans (by simp only [map_zero])
    · exact ⟨fun ⟨a, e⟩ => ((H l a).1 e.symm).imp fun _ => And.left, fun ⟨m, e⟩ => ⟨_, ((H ..).2 ⟨m, e, rfl⟩).symm⟩⟩

theorem toCoker_eq_zero (u : E ⟶ L) {l : L} : toCoker u l = 0 ↔ ∃ e, u e = l := Submodule.Quotient.mk_eq_zero _
theorem toCoker_surjective (u : E ⟶ L) : Surjective (toCoker u).hom := Submodule.mkQ_surjective _

theorem short_pushout {u : E ⟶ L} {w : E ⟶ A} {p : L ⟶ M} {q : A ⟶ M} (i : Injective u.hom)
    (surj : ∀ m, ∃ l a, p l + q a = m) (H : ∀ l a, p l = q a ↔ ∃ e, u e = l ∧ w e = a) : A.Short M (coker u) := by
  refine (short_coker q (.of_injective ((injective_iff_map_eq_zero _).2 fun a z => ?_))).congr (.refl _) (.refl _)
    (like_coker (v := p ≫ toCoker q) (.of_exact i (fun l => (toCoker_eq_zero q).trans ?_) ((toCoker_surjective q).forall.2 fun m => ?_))).symm
  · obtain ⟨e, h, rfl⟩ := (H 0 a).1 ((map_zero _).trans z.symm)
    rw [(map_eq_zero_iff _ i).1 h, map_zero]
  · exact ⟨fun ⟨a, e⟩ => ((H l a).1 e.symm).imp fun _ => And.left, fun ⟨m, e⟩ => ⟨_, ((H ..).2 ⟨m, e, rfl⟩).symm⟩⟩
  · obtain ⟨l, a, rfl⟩ := surj m
    exact ⟨l, by rw [map_add, (toCoker_eq_zero q).2 ⟨a, rfl⟩, add_zero]; rfl⟩

theorem Short.exists_injective (s : E.Short L K) : ∃ u : E.H 0 ⟶ L.H 0, Injective u.hom ∧ (coker u).Like K :=
  let ⟨u, v, i, e, s⟩ := s.exists_exact
  ⟨u, i, (like_coker (v := v) (.of_on (f := u.mod) (g := v.mod) (.of_injective i) (.of_exact e) s)).trans K.like_H.symm⟩

theorem exists_pushout {u : E ⟶ L} {w : E ⟶ A} (i : Injective u.hom) (j : Injective w.hom) : ∃ M, A.Short M (coker u) ∧ L.Short M (coker w) := by
  let c := toCoker (pair u (-w))
  have surj (m) : ∃ l a, (L.inl A ≫ c) l + (L.inr A ≫ c) a = m := by
    obtain ⟨m, rfl⟩ := toCoker_surjective _ m
    exact ⟨m.1, m.2, (map_add c.hom _ _).symm.trans (congrArg _ m.fst_add_snd)⟩
  have H (l a) : (L.inl A ≫ c) l = (L.inr A ≫ c) a ↔ ∃ e, u e = l ∧ w e = a := (Submodule.Quotient.eq _).trans (exists_congr fun _ => by simp)
  exact ⟨_, short_pushout i surj H, short_pushout (w := u) (p := L.inr A ≫ c) (q := L.inl A ≫ c) j
    (fun m => let ⟨l, a, e⟩ := surj m; ⟨a, l, (add_comm ..).trans e⟩) fun _ _ => eq_comm.trans ((H ..).trans (exists_congr fun _ => and_comm))⟩

theorem short_cokers (u : A ⟶ E) {w : E ⟶ L} (i : Injective w.hom) : (coker u).Short (coker (u ≫ w)) (coker w) := by
  refine .of_exact (desc (w ≫ toCoker _) fun _ ⟨a, e⟩ => (toCoker_eq_zero (u ≫ w)).2 ⟨a, congrArg w.hom e⟩)
    (desc (toCoker w) fun _ ⟨a, e⟩ => (toCoker_eq_zero w).2 ⟨_, e⟩) ((injective_iff_map_eq_zero _).2 ((toCoker_surjective u).forall.2 fun m z => ?_))
    ((toCoker_surjective _).forall.2 fun l => (toCoker_eq_zero w).trans ⟨fun ⟨e, h⟩ => ⟨toCoker u e, congrArg (toCoker (u ≫ w)).hom h⟩, ?_⟩)
    (.of_comp (g := (toCoker (u ≫ w)).hom) (toCoker_surjective w))
  · exact (toCoker_eq_zero u).2 (((toCoker_eq_zero (u ≫ w)).1 z).imp fun _ e => i e)
  · rintro ⟨e, h⟩
    obtain ⟨e, rfl⟩ := toCoker_surjective u e
    obtain ⟨a, h : w (u a) = w e - l⟩ := (Submodule.Quotient.eq _).1 h
    exact ⟨e - u a, by simp [h]⟩

theorem exactness_op : Exactness fun K L E : X.Rep R => E.Short L K where
  schanuel s t :=
    let ⟨_, i, a⟩ := s.exists_injective; let ⟨_, j, b⟩ := t.exists_injective; let ⟨M, x, y⟩ := exists_pushout i j
    ⟨M, x.congr (like_H _).symm (.refl _) a, y.congr (like_H _).symm (.refl _) b⟩
  noether s t :=
    let ⟨w, i, a⟩ := s.exists_injective; let ⟨u, j, b⟩ := t.exists_injective
    ⟨_, (short_coker (u ≫ w) (.of_injective (i.comp j))).congr (like_H _).symm (like_H _).symm (.refl _), (short_cokers u i).congr b (.refl _) a⟩

variable [X.Projective] [RegularRing R] {μ ν : X.Rep R → B}

omit [X.Projective] in
theorem Fine.pi {ι : Type} [Finite ι] {L : ι → X.Rep R} (s : ∀ i, (L i).Fine g) : (pi L).Fine g := by
  classical
  have := Fintype.ofFinite ι
  exact pi_induction L (fun _ E => E.Fine g) (fun _ n => fine_of_null n g) fun _ i _ _ _ t a => t.fine₂ a (s i)

theorem IsSheaf.exists_short (s : E.IsSheaf) (hh : X.Generated h ∨ X.Ample h) (hh' : X.Generated h' ∨ X.Ample h') (g g' : X.G) :
    ∃ L Q : X.Rep R, E.Short L Q ∧ L.IsSheaf ∧ L.RegularFrom h g ∧ L.RegularFrom h' g' := by
  obtain ⟨n, gen, a, b⟩ := (X.ample_pol.generated.and ((s.eventually_ray X.ample_pol hh g).and (s.eventually_ray X.ample_pol hh' g'))).exists
  obtain ⟨w, Q, t⟩ := E.exists_short_twist gen
  exact ⟨_, Q, t, .pi fun _ => s.twist _, fun m => .pi fun _ => regularFrom_twist.2 a m, fun m => .pi fun _ => regularFrom_twist.2 b m⟩

theorem AdditiveOn.extend (a : AdditiveOn (fun E => E.IsSheaf ∧ E.RegularFrom h g) μ) (hh : X.Generated h ∨ X.Ample h) :
    ∃ ν : X.Rep R → B, Additive ν ∧ ∀ E : X.Rep R, E.IsSheaf ∧ E.RegularFrom h g → ν E = μ E := by
  let P (j : ℕ) (E : X.Rep R) := E.IsSheaf ∧ ∀ n : ℕ, ∀ i ≥ j, E.cohomologyDegreePart (i + 1) (g + n • h) = ⊥
  have zero {E : X.Rep R} : P 0 E ↔ E.IsSheaf ∧ E.RegularFrom h g :=
    and_congr_right fun s => ⟨fun z n => s.fine fun i => z n i i.zero_le, fun r n i _ => (r n).higher i⟩
  obtain ⟨ν, a, e⟩ := exactness_op.extend P (fun _ _ p => ⟨p.1, fun n i _ => p.2 n i i.zero_le⟩)
    (fun s x y => ⟨s.isSheaf₂ y.1 x.1, fun n i l => s.bot₂ (y.2 n i l) (x.2 n i l)⟩)
    (fun _ _ p => let ⟨L, Q, s, l, r, _⟩ := p.1.exists_short hh hh g g; ⟨Q, L, s, zero.2 ⟨l, r⟩⟩)
    (fun s x y => ⟨s.isSheaf₃ y.1 x.1, fun n i l => s.bot₃ (x.2 n i l) (y.2 n _ (by omega))⟩) (μ := μ)
    (fun _ _ _ s x y z => (a s (zero.1 z) (zero.1 y) (zero.1 x)).trans (add_comm ..)) X.width
  have top {E : X.Rep R} (s : E.IsSheaf) : P X.width E := ⟨s, fun _ _ _ => E.degreeCohomology_eq_bot_of_width_le (by omega) _⟩
  exact ⟨ν, fun _ _ _ s x y z => (a s (top z) (top y) (top x)).trans (add_comm ..), fun E p => e E (zero.2 p)⟩

theorem AdditiveOn.eq (a : AdditiveOn (fun E => E.IsSheaf ∧ E.RegularFrom h g) μ) (b : Additive ν) (hh : X.Generated h ∨ X.Ample h)
    (hh' : X.Generated h' ∨ X.Ample h') (H : ∀ E : X.Rep R, E.IsSheaf → E.RegularFrom h g → E.RegularFrom h' g' → ν E = μ E)
    (s : E.IsSheaf) (r : E.RegularFrom h g) : ν E = μ E := by
  obtain ⟨j, z⟩ : ∃ j, ∀ n : ℕ, ∀ i ≥ j, E.cohomologyDegreePart (i + 1) (g' + n • h') = ⊥ := ⟨X.width, fun _ _ _ => E.degreeCohomology_eq_bot_of_width_le (by omega) _⟩
  induction j generalizing E with
  | zero => exact H E s r fun n => s.fine fun i => z n i i.zero_le
  | succ j ih =>
    obtain ⟨L, Q, t, l, x, y⟩ := s.exists_short hh hh' g g'
    have q : Q.IsSheaf ∧ Q.RegularFrom h g := ⟨t.isSheaf₃ s l, fun n => t.fine₃ (r n) (x n)⟩
    have := H L l x y
    rwa [a t ⟨s, r⟩ ⟨l, x⟩ q, b t s l q.1, ih q.1 q.2 fun n i _ => t.bot₃ ((y n).higher i) (z n _ (by omega)), add_left_inj] at this

end RamanujanBound.Variety.Rep
