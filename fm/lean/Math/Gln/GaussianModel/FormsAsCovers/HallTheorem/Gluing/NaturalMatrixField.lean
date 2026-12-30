import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.SequenceSubring

namespace FormsAsCovers.Hall.Glue

open GaussianFoundations GaussianFoundations.Laurent Filter Tuples.Stab
open RamanujanBound (copyAlong)

noncomputable section

variable {R₀ R : Type} [OpField R₀] [OpField R] {F F' : Finset Site} {s : Site} {x : R}

theorem map_copyAlong (i : R₀ →ₒ R) (e) (x : R₀) : i (copyAlong e x) = copyAlong e (i x) := by
  obtain ⟨S, c, l⟩ := exists_lies x
  obtain ⟨k, eq⟩ := Site.exists_extend c e.injective.injOn
  rw [RamanujanBound.copyAlong_eq l eq, RamanujanBound.copyAlong_eq (i.lies_iff.2 l) eq, map_smul]

def atLabel (s : Site) : R →+* R := copyAlong ⟨fun t => code (.inr (some t), s), fun _ _ => by simp⟩

theorem lies_atLabel (s) (x : R) : Lies (zone ∅ ∅ {s}) (atLabel s x) := (RamanujanBound.lies_copyAlong ..).mono (by rintro _ ⟨t, rfl⟩; exact label_mem.2 rfl)

def spread (F : Finset Site) (x : R) : R := F.noncommProd (atLabel · x) fun s _ t _ n => (apart_zone (lies_atLabel s x) (lies_atLabel t x) (c := by simpa)).commute

@[simp] theorem spread_empty : spread ∅ x = 1 := rfl

theorem spread_insert (h : s ∉ F) : spread (insert s F) x = atLabel s x * spread F x := Finset.noncommProd_insert_of_notMem _ _ _ _ h

theorem spread_union (h : Disjoint F F') : spread (F ∪ F') x = spread F x * spread F' x := Finset.noncommProd_union_of_disjoint h ..

theorem lies_spread (F : Finset Site) (x : R) : Lies (zone ∅ ∅ F) (spread F x) :=
  (lying R _).toSubmonoid.noncommProd_mem _ _ _ fun s m => widen (lies_atLabel s x) (c := by simpa)

theorem spread_mul (x y : R) : spread F (x * y) = spread F x * spread F y := by
  induction F using Finset.induction with
  | empty => simp
  | insert s F h k => simp only [spread_insert h, k, map_mul, (apart_zone (lies_atLabel s y) (lies_spread F x) (c := by simpa)).commute.mul_mul_mul_comm]

@[simp] theorem spread_one : spread F (1 : R) = 1 := by induction F using Finset.induction <;> simp [spread_insert, *]

structure IsTwist (i : R₀ →ₒ R) (N : ℕ) (t : Finset Site → R →+* R) : Prop where
  smul (g π : Laurent.Sym) (F : Finset Site) (x : R) : mv g π • t F x = t (F.image π) (mv g π • x)
  mono {H : Set Hid} {S : Set Site} {F F' : Finset Site} {x : R} : Lies (zone H S F) x → F ⊆ F' → t F' x = t F x
  empty (x : R) : t ∅ x = x
  map_miss (u : Fin (N + 1)) (F : Finset Site) : t F (i (miss R₀ u F)) = miss R u F
  lies {H : Set Hid} {S : Set Site} {F : Finset Site} {x : R} : Lies (zone H S F) x → Lies (zone H S F) (t F x)

theorem exists_twist (i : R₀ →ₒ R) (N : ℕ) : ∃ t, IsTwist i N t := by
  obtain ⟨w, hw⟩ : ∃ w : Rˣ, ∀ u, w * i ((exists_matrix_units R₀ (Fin (N + 1))).choose u u) * w⁻¹.1 = (exists_matrix_units R (Fin (N + 1))).choose u u := by
    obtain ⟨m, e, r⟩ := (exists_matrix_units R (Fin (N + 1))).choose_spec
    obtain ⟨m₀, e₀, r₀⟩ := (exists_matrix_units R₀ (Fin (N + 1))).choose_spec
    generalize (exists_matrix_units R (Fin (N + 1))).choose = E at *
    generalize (exists_matrix_units R₀ (Fin (N + 1))).choose = E₀ at *
    obtain ⟨a, b, ab, ba, ea, af, fb, be⟩ := exists_equivalent (e := E 0 0) (f := i (E₀ 0 0)) (by simp [m]) (by simp [← map_mul, m₀]) (by simp [r, r₀])
    have k (p q u v) (x : R) : E p q * (E u v * x) = if q = u then E p v * x else 0 := by simp [← mul_assoc, m]
    have k₁ (p q u v) : i (E₀ p q) * i (E₀ u v) = if q = u then i (E₀ p v) else 0 := by simp [← map_mul, m₀, apply_ite i]
    have k₀ (p q u v) (x : R) : i (E₀ p q) * (i (E₀ u v) * x) = if q = u then i (E₀ p v) * x else 0 := by simp [← mul_assoc, k₁]
    have ab' (x) : a * (i (E₀ 0 0) * (b * x)) = E 0 0 * x := by rw [← mul_assoc, af, ← mul_assoc, ab]
    have ba' (x) : b * (E 0 0 * (a * x)) = i (E₀ 0 0) * x := by rw [← mul_assoc, be, ← mul_assoc, ba]
    refine ⟨⟨∑ u, E u 0 * a * i (E₀ 0 u), ∑ u, i (E₀ u 0) * b * E 0 u, ?_, ?_⟩, ?_⟩ <;>
      simp [Finset.sum_mul, Finset.mul_sum, mul_assoc, k, k₀, k₁, m, ab', ba', e, ← map_sum, e₀]
  obtain ⟨t, e⟩ : ∃ t : Finset Site → R →+* R, ∀ F x, t F x = spread F w.1 * x * spread F w⁻¹.1 := ⟨fun F => MulSemiringAction.toRingHom (ConjAct Rˣ) R
    (ConjAct.toConjAct (Units.map ⟨⟨spread F, spread_one⟩, spread_mul⟩ w)), fun _ _ => rfl⟩
  have a (g π F) (x : R) : mv g π • spread F x = spread (F.image π) x := by
    have this (s : Site) : mv g π • atLabel s x = atLabel (π s) x := (smul_copyAlong (π := 1) (by exact fun _ => mv_label) _).trans (congrArg _ (one_smul ..))
    induction F using Finset.induction with
    | empty => simp
    | insert s F h k => rw [Finset.image_insert, spread_insert h, spread_insert (by simpa), smul_mul', k, this]
  refine ⟨t, by simp [e, a], fun {_ _ F F' x} l sub => ?_, by simp [e], fun u F => ?_,
    fun l => e .. ▸ (lying R _).mul_mem (mul_mem (widen (lies_spread ..)) l) (widen (lies_spread ..))⟩
  · have c := (apart_zone (lies_spread (F' \ F) w.1) l (c := by simp [Set.disjoint_sdiff_left])).commute
    rw [e, e]; nth_rw 1 [← Finset.union_sdiff_of_subset sub]; nth_rw 2 [← Finset.sdiff_union_of_subset sub]
    rw [spread_union Finset.disjoint_sdiff, spread_union Finset.sdiff_disjoint, mul_assoc _ _ x, c.eq]
    simp only [mul_assoc, ← mul_assoc (spread (F' \ F) w.1), ← spread_mul, Units.mul_inv, spread_one, one_mul]
  · have b (x) : i (spread F x) = spread F (i x) := by induction F using Finset.induction <;> simp [spread_insert, atLabel, map_copyAlong, *]
    have c (R : Type) [OpField R] : miss R u F = spread F (1 - (exists_matrix_units R (Fin (N + 1))).choose u u) :=
      Finset.noncommProd_congr rfl (fun _ _ => by rw [map_sub, map_one]; rfl) _
    rw [c, c, b, e, ← spread_mul, ← spread_mul, ← hw]; simp [mul_sub, sub_mul]

structure Patterns (R₀ R P : Type) [OpField R₀] [OpField R] where
  i : R₀ →ₒ R
  Z : Hidden R
  o : P
  letters : Set (P → R)
  lies {f} : f ∈ letters → ∀ π, Lies (zone .univ ∅ ∅) (f π)
  same {f} : f ∈ Subring.closure ((fun c _ => i c) '' lying R₀ (zone ∅ .univ .univ) ∪ letters) → ∀ π, ‖f π‖ = ‖f o‖

namespace Patterns

variable {P : Type} (A : Patterns R₀ R P) {f : P → R}

def made : Subring (P → R) := .closure ((fun c _ => A.i c) '' lying R₀ (zone ∅ .univ .univ) ∪ A.letters)

def t (N : ℕ) := (exists_twist A.i N).choose

theorem twist (N) : IsTwist A.i N (A.t N) := (exists_twist A.i N).choose_spec

theorem t_eq {H S} (l : Lies (zone H S ∅) x) (N F) : A.t N F x = x := ((A.twist N).mono (F := ∅) (H := H) (S := S) (by simpa) (by simp)).trans ((A.twist N).empty x)

variable {A}

theorem const_made {c : R₀} {S T} (l : Lies (zone ∅ S T) c) : (fun _ => A.i c) ∈ A.made := Subring.subset_closure (.inl ⟨c, widen l, rfl⟩)

theorem mv_letter (m : f ∈ A.letters) (g h π) : mv g h • f π = f π := (mv_congr (g' := 1) (π' := 1) (A.lies m π) nofun nofun).trans (by simp)

theorem mv_made (m : f ∈ A.made) (g h) : mv g h • f ∈ A.made := by
  refine (Subring.closure_le (t := A.made.comap ((MulSemiringAction.toRingHom _ R (mv g h)).compLeft P))).2 ?_ m
  rintro f (⟨c, l, rfl⟩ | m)
  · have := const_made (A := A) (lies_mv l g h); rwa [map_smul] at this
  · exact Subring.subset_closure (.inr (by rwa [← show mv g h • f = f from funext (mv_letter m g h)] at m))

theorem carry (m : f ∈ A.made) (g h) : ∀ᶠ G : Finset R₀ in atTop, ∀ θ, Lies (zone ∅ .univ .univ) θ → (∀ c ∈ G, θ * c = mv g h • c * θ) →
    SemiconjBy (A.i θ) (f A.o) (mv g h • f A.o) := by
  induction m using Subring.closure_induction with
  | mem f m =>
    obtain ⟨c, -, rfl⟩ | m := m
    · exact (eventually_ge_atTop {c}).mono fun G l θ _ e => by simpa using! congrArg A.i (e c (by simpa using l))
    · exact .of_forall fun _ θ l _ => by rw [mv_letter m]; exact (apart_zone (A.i.lies_iff.2 l) (A.lies m _)).commute
  | zero => simp
  | one => simp
  | neg _ _ a => simpa using a
  | add _ _ _ _ a b => filter_upwards [a, b] with _ a b θ l e using by simpa using (a θ l e).add_right (b θ l e)
  | mul _ _ _ _ a b => filter_upwards [a, b] with _ a b θ l e using by simpa using (a θ l e).mul_right (b θ l e)

variable (A)

def ring : Subring (P → ℕ → R) where
  carrier := {f | f A.o ∈ A.Z.ops .univ ∧ ∀ᶠ F in atTop, ∀ N, (f · N) ∈ A.made.map ((A.t N F).compLeft P)}
  mul_mem' a b := ⟨mul_mem a.1 b.1, (a.2.and b.2).mono fun _ h N => Subring.mul_mem _ (h.1 N) (h.2 N)⟩
  add_mem' a b := ⟨add_mem a.1 b.1, (a.2.and b.2).mono fun _ h N => Subring.add_mem _ (h.1 N) (h.2 N)⟩
  one_mem' := ⟨one_mem _, .of_forall fun _ _ => Subring.one_mem _⟩
  zero_mem' := ⟨zero_mem _, .of_forall fun _ _ => Subring.zero_mem _⟩
  neg_mem' a := ⟨neg_mem a.1, a.2.mono fun _ h N => Subring.neg_mem _ (h N)⟩

instance : MulSemiringAction Laurent.Sym A.ring where
  smul g f := ⟨mv g g • f.1, Hidden.ops_mono (Set.subset_univ _) (Hidden.copy_mem f.2.1 g), by
    obtain ⟨F, h⟩ := eventually_atTop.1 f.2.2
    refine (eventually_ge_atTop (F.image g)).mono fun F' l N => ?_
    obtain ⟨φ, m, e⟩ := h (F'.image g.symm) (fun s m => Finset.mem_image.2 ⟨g s, l (by simpa), by simp⟩) N
    refine ⟨_, mv_made m g g, funext fun π => .symm (.trans (congrArg (mv g g • · π) e.symm) (((A.twist N).smul ..).trans ?_))⟩
    simp [Finset.image_image]⟩
  one_smul f := Subtype.ext (show mv 1 1 • f.1 = f.1 by simp)
  mul_smul g h f := Subtype.ext (show mv _ _ • f.1 = mv g g • mv h h • f.1 by rw [← mv_mul, mul_smul])
  smul_zero g := Subtype.ext (smul_zero (mv g g))
  smul_add g x y := Subtype.ext (smul_add (mv g g) x.1 y.1)
  smul_one g := Subtype.ext (smul_one (mv g g))
  smul_mul g x y := Subtype.ext (smul_mul' (mv g g) x.1 y.1)

def proj : A.ring →+* A.Z.B := (Pi.evalRingHom _ A.o).restrict _ _ fun _ m => m.1

def const : R₀ →+* A.ring := ((Pi.constRingHom P _).comp ((Subring.subtype _).comp (A.Z.const.comp A.i.toRingHom))).codRestrict _ fun c =>
  ⟨(A.Z.const _).2, .of_forall fun F N => ⟨_, const_made (lies_con (Nominal.lies c)), funext fun _ =>
    (A.t_eq (A.i.lies_iff.2 (lies_con (Nominal.lies c))) N F).trans (map_copyAlong ..)⟩⟩

variable {A}

theorem norm_eq (f : A.ring) (π N) : ‖f.1 π N‖ = ‖f.1 A.o N‖ := by
  obtain ⟨F, h⟩ := f.2.2.exists
  obtain ⟨φ, m, e⟩ := h N
  have this (π : P) : f.1 π N = A.t N F (φ π) := congrFun e.symm π
  simpa [this] using A.same m π

theorem proj_injective : Function.Injective A.proj := (injective_iff_map_eq_zero _).2 fun f h => Subtype.ext <| funext₂ fun π N =>
  norm_eq_zero.1 ((norm_eq f π N).trans (norm_eq_zero.2 (congrArg (·.1 N) h)))

theorem letter_mem {x : ℕ → P → R} (m : ∀ v, x v ∈ A.letters) (h : (fun N => ∑ v : Fin (N + 1), lab R v s * x v A.o) ∈ A.Z.ops {s}) :
    (fun π N => ∑ v : Fin (N + 1), lab R v s * x v π) ∈ A.ring := by
  refine ⟨Hidden.ops_mono (Set.subset_univ _) h, (eventually_ge_atTop {s}).mono fun F l N => ⟨_, A.made.sum_mem (t := .univ) fun (v : Fin (N + 1)) _ =>
    mul_mem (const_made (lies_zone_labelIdempotent v s)) (Subring.subset_closure (.inr (m v))), funext fun π => ?_⟩⟩
  have this (v : Fin (N + 1)) : A.t N F (A.i (lab R₀ v s)) = lab R v s :=
    ((A.twist N).mono (H := ∅) (S := ∅) (by simpa using lies_zone_labelIdempotent v s) l).trans (by simpa using (A.twist N).map_miss v {s})
  simp [this, fun v => A.t_eq (A.lies (m v) π)]

theorem exists_inner (g : Laurent.Sym) {T : Set Site} (E : Finset A.ring) (c : T.Countable) (fix : ∀ s ∈ T, g s = s) :
    ∃ θ : A.ring, IsUnit θ ∧ θ.1 A.o ∈ A.Z.ops Tᶜ ∧ ∀ b ∈ E, θ * b = g • b * θ := by
  choose F _ m using fun b : A.ring => b.2.1
  obtain ⟨π, fin, sub, eq⟩ := RamanujanBound.DeFinettiTheory.exists_finitary g (E.biUnion F)
  obtain ⟨F', big, h⟩ := ((eventually_ge_atTop fin.toFinset).and (eventually_all.2 fun b : E => b.1.2.2)).exists
  choose φ made e using h
  choose G hG using fun b N => (carry (made b N) g π).exists
  obtain ⟨θ, l, l', q⟩ := exists_swap (g := mv g π) (V := zone ∅ Tᶜ fin.toFinset)
    (fun h => Set.not_countable_univ (((h.preimage (f := fun s => code (.inr none, s)) fun _ _ => by simp).union c).mono fun s _ => by simp [em']))
    (forall_site.2 (by simpa [RamanujanBound.DeFinettiTheory.moved])) (Sum.elim (fun p : Σ b N, G b N => p.2.2.1) fun u : Σ N, Fin (N + 1) => miss R₀ u.2 fin.toFinset)
  have im {F : Finset Site} (h : fin.toFinset ⊆ F) : F.image π = F := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun s m =>
    if e : π s = s then e.symm ▸ m else h (by simpa [RamanujanBound.DeFinettiTheory.moved])) (Finset.card_image_of_injective _ π.injective).ge
  have comm (N) (u : Fin (N + 1)) : Commute θ.1 (miss R₀ u fin.toFinset) := by simpa [mv_miss, im le_rfl] using! q (.inr ⟨N, u⟩)
  have mem {x} (l : Lies (zone ∅ Tᶜ fin.toFinset) x) (c : ∀ N (u : Fin (N + 1)), Commute x (miss R₀ u fin.toFinset)) :
      ∃ b : A.ring, b.1 A.o ∈ A.Z.ops Tᶜ ∧ ∀ p N, b.1 p N = A.t N F' (A.i x) := by
    have k := A.i.lies_iff.2 l
    have : (fun N => A.t N fin.toFinset (A.i x)) ∈ A.Z.ops Tᶜ := ⟨fin.toFinset, fun s m t => sub (fin.mem_toFinset.1 m) (fix s t), fun N =>
      have k := (A.twist N).lies k
      ⟨(A.Z.stage N).mem (widen k), widen k, mem_chosen k fun u => (A.twist N).map_miss u _ ▸ ((c N u).map A.i).map _⟩⟩
    exact ⟨⟨fun _ N => A.t N fin.toFinset (A.i x), Hidden.ops_mono (Set.subset_univ _) this, (eventually_ge_atTop fin.toFinset).mono fun F s N =>
      ⟨_, const_made l, funext fun _ => (A.twist N).mono k s⟩⟩, this, fun _ N => ((A.twist N).mono k big).symm⟩
  obtain ⟨a, ops, ha⟩ := mem l comm
  obtain ⟨a', -, ha'⟩ := mem l' fun N u => (comm N u).units_inv_left
  refine ⟨a, isUnit_iff_exists.2 ⟨a', by ext; simp [ha, ha', ← map_mul], by ext; simp [ha, ha', ← map_mul]⟩, ops,
    fun b n => proj_injective (Subtype.ext (funext fun N => ?_))⟩
  change a.1 A.o N * b.1 A.o N = mv g g • b.1 A.o N * a.1 A.o N
  rw [← mv_congr (π := π) (m b N).2.1 (fun _ _ => rfl) fun s m => eq s (Finset.mem_biUnion.2 ⟨b, n, m⟩), ha,
    ← show A.t N F' (φ ⟨b, n⟩ N A.o) = b.1 A.o N from congrFun (e ⟨b, n⟩ N) A.o, (A.twist N).smul, im big]
  exact (hG ⟨b, n⟩ N θ (widen l) fun c m => q (.inl ⟨_, _, c, m⟩)).map (A.t N F')

variable (A) in
def register : Register R₀ A.ring where
  ops S := (A.Z.register.ops S).comap A.proj
  mono _ _ l _ m := A.Z.register.mono l m
  exists_ops b := A.Z.register.exists_ops (A.proj b)
  copy g m := A.Z.register.copy g m
  fixed m f := proj_injective (A.Z.register.fixed m f)
  const := A.const
  const_smul g x := proj_injective ((congrArg A.Z.const (map_smul A.i g x)).trans (A.Z.register.const_smul g _))
  const_comm m l := proj_injective (A.Z.register.const_comm m (A.i.lies_iff.2 l))
  inner g _ E c f := (exists_inner g E c f).imp fun _ h => ⟨h.1, Hidden.exists_countable h.2.1, h.2.2⟩
  r b := A.Z.rank (A.proj b)
  r_const x := (A.Z.register.r_const (A.i x)).trans (A.i.rank_map x)
  r_mul {S T x y} d a b := by simp only [map_sub, map_mul]; exact A.Z.register.r_mul (x := A.proj x) (y := A.proj y) d a b
  r_line {S T x y} E d a b l := by
    simp only [map_add, map_mul, show ∀ c, A.proj (A.const c) = A.Z.const (A.i c) from fun _ => rfl]
    exact A.Z.register.r_line (x := A.proj x) (y := A.proj y) (E.map A.i.toRingHom) d a b fun i j => A.i.lies_iff.2 (l i j)

end Patterns

end

end FormsAsCovers.Hall.Glue
