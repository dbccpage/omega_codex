import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.ProportionalRanks

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory Limits RamanujanBound Finset GenericFibreTheory.Rational FormsAsCovers.Summit.Far.Line
open Grand.Limit (Divisors)
open FormsAsCovers.Bound.Flat (Values)
open GaussianFoundations.Laurent (OpField)
open Words (Pair length)
open Lift (numbers Frac)

section
variable {N A B : Type} {𝒱 : Values} [AddCommGroup N] [Module 𝒱.R N] [AddCommGroup A] [Module 𝒱.R A] [AddCommGroup B] [Module 𝒱.R B] {U Y Z : Submodule 𝒱.R N}
  {P : Pair N 𝒱} {Q : Pair A 𝒱} {S : Pair B 𝒱} {f f' : N →ₗ[𝒱.R] A} {g : N →ₗ[𝒱.R] B} {e : NNReal}

theorem length_on (l : ∀ x ∈ U, x ∈ Y → x ∈ Z) : length 𝒱 U Z ≤ length 𝒱 U Y := by
  rw [← U.map_subtype_top, (length 𝒱).map_left, (length 𝒱).map_left]; exact (length 𝒱).anti_right fun x => l x x.2

theorem length_split (l : Y ≤ Z) : length 𝒱 U Y = length 𝒱 (U ⊓ Z) Y + length 𝒱 U Z := by
  conv_lhs => rw [← sup_eq_right.2 (inf_le_left (a := U) (b := Z)), (length 𝒱).sup_left]
  exact congrArg _ (le_antisymm (length_on fun _ a b => Submodule.mem_sup_left ⟨a, b⟩) ((length 𝒱).anti_right (sup_le inf_le_right l)))

theorem real_split (fin : length 𝒱 U Y ≠ ⊤) (l : Y ≤ Z) : (length 𝒱 U Y).toReal = (length 𝒱 (U ⊓ Z) Y).toReal + (length 𝒱 U Z).toReal := by
  rw [length_split l] at fin ⊢; exact ENNReal.toReal_add (ENNReal.add_ne_top.1 fin).1 (ENNReal.add_ne_top.1 fin).2

theorem real_eq_sub (fin : length 𝒱 U ⊥ ≠ ⊤) : (length 𝒱).real U Z = (length 𝒱 U ⊥).toReal - (length 𝒱 (U ⊓ Z) ⊥).toReal := eq_sub_of_add_eq' (real_split fin bot_le).symm

theorem sends_id {P' : Pair N 𝒱} (a : P.hi ≤ P'.hi) (b : P.lo ≤ P'.lo) : Sends P P' .id := ⟨a, b⟩

theorem rank_pairs (s : Sends P Q f) : rank (onPairs P Q f) = (length 𝒱 P.hi (Q.lo.comap f)).toReal := s.rank_eq.trans (congrArg _ ((length 𝒱).map_left ..))

theorem len_pair (P : Pair N 𝒱) : len (spaceOf P) = (length 𝒱 P.hi P.lo).toReal := by
  rw [← rank_id, ← onPairs_id (sends_id le_rfl le_rfl) (by simp), rank_pairs (sends_id le_rfl le_rfl)]; rfl

theorem beyond_pairs (s : Sends P Q f) (t : Sends P S g) (l : length 𝒱 (P.hi ⊓ Q.lo.comap f) (S.lo.comap g) ≤ e) : beyond (onPairs P Q f) (onPairs P S g) ≤ e := by
  let K : Pair N 𝒱 := ⟨P.hi ⊓ Q.lo.comap f, P.lo, ne_top_of_le_ne_top P.finite ((length 𝒱).mono_left inf_le_left)⟩
  have k : Sends K P .id := sends_id inf_le_left le_rfl
  obtain ⟨_, p, _, x, eq⟩ := ((exact_iff_len (.mk _ _ ((k.comp_eq s).trans (onPairs_zero (k.comp s) inf_le_right)))).2
    (by dsimp only; rw [len_pair, rank_pairs k, rank_pairs s]; exact real_split P.finite s.lo)).exact_up_to_refinements _ (kernel.condition (onPairs P Q f))
  grw [beyond, ← rank_epi_comp p, reassoc_of% eq, rank_comp_le_right, k.comp_eq t, rank_pairs (k.comp t)]
  exact ENNReal.toReal_le_coe_of_le_coe l

theorem len_coker (s : Sends P Q f) : len (spaceOf Q) = rank (onPairs P Q f) + (length 𝒱 Q.hi (P.hi.map f ⊔ Q.lo)).toReal := by
  have eq := (length 𝒱).sup_left (P.hi.map f) Q.hi Q.lo
  rw [sup_eq_right.2 (Submodule.map_le_iff_le_comap.2 s.hi)] at eq
  have fin := ENNReal.add_ne_top.1 (eq.symm.trans_ne Q.finite)
  rw [len_pair, eq, s.rank_eq]; exact ENNReal.toReal_add fin.1 fin.2

theorem exact_pairs {K : Pair A 𝒱} (t : Sends P Q f) (a : Q.hi ≤ K.hi) (b : P.hi.map f ⊔ Q.lo = K.lo) : ∃ z, (ShortComplex.mk (onPairs P Q f) (onPairs Q K .id) z).Exact :=
  have k : Sends Q K .id := sends_id a (le_sup_right.trans b.le)
  ⟨(t.comp_eq k).trans (onPairs_zero (t.comp k) fun v m => b.le (Submodule.mem_sup_left ⟨v, m, rfl⟩)),
    (exact_iff_len _).2 ((len_coker t).trans (congrArg _ (b ▸ rank_pairs k).symm))⟩

theorem exists_refine (s : Sends P Q f) (t : Sends P Q f') (l : length 𝒱 P.hi ((P.hi.map f' ⊔ Q.lo).comap f) = 0) :
    ∃ (T : _) (a b : T ⟶ _), Epi a ∧ b ≫ onPairs P Q f' = a ≫ onPairs P Q f := by
  let K : Pair A 𝒱 := ⟨Q.hi, P.hi.map f' ⊔ Q.lo, ne_top_of_le_ne_top Q.finite ((length 𝒱).anti_right le_sup_right)⟩
  have k : Sends Q K .id := sends_id le_rfl le_sup_right
  obtain ⟨_, a, epi, b, eq⟩ := (exact_pairs (K := K) t le_rfl rfl).2.exact_up_to_refinements (onPairs P Q f)
      (RamanujanBound.rank_eq_zero_iff.1 (by dsimp only; rw [s.comp_eq k, rank_pairs (s.comp k)]; exact congrArg ENNReal.toReal l))
  exact ⟨_, a, b, epi, eq.symm⟩

def prodPair (P : Pair N 𝒱) (Q : Pair A 𝒱) : Pair (N × A) 𝒱 := ⟨P.hi.prod Q.hi, P.lo.prod Q.lo, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨P.finite, Q.finite⟩) <| by
  change length 𝒱 _ _ ≤ length 𝒱 _ _ + length 𝒱 _ _
  grw [LinearMap.prod_eq_sup_map P.hi, (length 𝒱).sup_le_add, (length 𝒱).map_left, (length 𝒱).map_left]; simp⟩

theorem sends_prod (s : Sends P Q f) (t : Sends P S g) : Sends P (prodPair Q S) (f.prod g) := ⟨fun _ m => ⟨s.hi m, t.hi m⟩, fun _ m => ⟨s.lo m, t.lo m⟩⟩
theorem sends_fst : Sends (prodPair P Q) P (.fst ..) := ⟨fun _ => And.left, fun _ => And.left⟩
theorem sends_snd : Sends (prodPair P Q) Q (.snd ..) := ⟨fun _ => And.right, fun _ => And.right⟩

theorem null_prod {a x : Module.End 𝒱.R N} {V} (keeps : Y ≤ Y.comap x) (null : length 𝒱 (U.map (x.prodMap .id ∘ₗ a.prod f)) (U.map (a.prod f') ⊔ V) = 0) :
    length 𝒱 (U.prod Y) (((U.prod Y).map ((a.coprod .id).prod (f' ∘ₗ .fst ..)) ⊔ V).comap ((x ∘ₗ a.coprod .id).prod (f ∘ₗ .fst ..))) = 0 := by
  nth_rw 1 [LinearMap.prod_eq_sup_map]
  refine bot_unique (((length 𝒱).sup_le_add ..).trans (add_nonpos (le_trans ?_ null.le) ((length 𝒱).eq_zero ?_).le))
  · rw [(length 𝒱).map_left, (length 𝒱).map_left]
    refine (length 𝒱).anti_right fun v m => ?_
    obtain ⟨_, ⟨w, i, rfl⟩, z, j, sum⟩ := Submodule.mem_sup.1 m
    exact Submodule.mem_sup.2 ⟨_, ⟨(w, 0), ⟨i, zero_mem _⟩, rfl⟩, z, j, by simpa using sum⟩
  rintro _ ⟨v, m, rfl⟩; exact Submodule.mem_sup_left ⟨(0, _), ⟨zero_mem _, keeps m⟩, by simp⟩

abbrev divide (P : Pair N 𝒱) (Z : Submodule 𝒱.R N) : Pair N 𝒱 := ⟨P.hi, Z ⊔ P.lo, ne_top_of_le_ne_top P.finite ((length 𝒱).anti_right le_sup_right)⟩

theorem epi_pairs {P' : Pair N 𝒱} (a : P.hi = P'.hi) (b : P.lo ≤ P'.lo) : Epi (onPairs P P' .id) :=
  Preadditive.epi_of_isZero_cokernel _ (len_eq_zero_iff.1 (by rw [len_cokernel, rank_pairs (sends_id a.le b), len_pair, a]; exact sub_self _))

end

variable {P P' ι V K Φ N A : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {Λ : Degrees K Φ} {deg : V → Deg H} {𝒱 : Values} [AddCommGroup N] [Module 𝒱.R N] [AddCommGroup A] [Module 𝒱.R A] {h : Deg H'} {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)}
  (ρ : Ray n deg (k.mid h) F) (φ : Φ →+* Module.End 𝒱.R N) (W : Pair N 𝒱) (𝒰 : Set (Lift.Chart (X'.self.all.rich H'))) (ξ : Frac (X'.self.all.rich H') → Submonoid.center Φ)
  (L : ℕ) (e : NNReal) (I I' : Submodule 𝒱.R N) (M : Sheet A X H 𝒱)

structure Codes where
  U : Submodule 𝒱.R N
  den : Module.End 𝒱.R N
  coord : ℕ → N →ₗ[𝒱.R] A
  finite : length 𝒱 U ⊥ ≠ ⊤
  le : I ⊔ U.map den ≤ I' ∧ I' ≤ W.hi
  inside : ∀ j ∈ Icc 1 L, U ≤ (M.row (k.mid (j • h))).hi.comap (coord j)
  acts {i j : ℕ} {s} : i ∈ Icc 1 L → j ∈ Icc 1 L → s ∈ sectionsOfDegree X H (k.mid (j • h) - k.mid (i • h)) → letI a := φ (F.act (ρ.row i) (ρ.row j) s)
    U ≤ U.comap a ∧ I ≤ I.comap a ∧ Commute den a ∧ ∀ x, coord j (a x) = M.u s (coord i x)
  fracs {q : Frac (X'.self.all.rich H')} : q.1 ∈ 𝒰 → letI a s := den.prod (M.u (f.low H' s) ∘ₗ coord (d' + 1))
    (∀ c, Commute (f.low H' q.1.u.x) c ∧ Commute (f.low H' (q.1.s q.2).x) c) ∧ Sends W W (φ (ξ q)) ∧ I ≤ I.comap (φ (ξ q)) ∧
      length 𝒱 (U.map ((φ (ξ q)).prodMap .id ∘ₗ a (q.1.s q.2).x)) (U.map (a q.1.u.x) ⊔ W.lo.prod (M.row (k.mid ((d' + 1) • h + q.1.u.g))).lo) = 0
  fills : length 𝒱 I' (U.map den ⊔ (I ⊔ W.lo)) ≤ e
  onto : ∀ j ∈ Icc 1 L, length 𝒱 (M.row (k.mid (j • h))).hi (U.map (coord j) ⊔ (M.row (k.mid (j • h))).lo) ≤ e
  sound : ∀ j ∈ Icc 1 L, length 𝒱 (U ⊓ (I ⊔ W.lo).comap (φ (F.act (ρ.row j) (ρ.row j) 1) * den)) ((M.row (k.mid (j • h))).lo.comap (coord j)) ≤ e
  complete : ∀ j ∈ Icc 1 L, length 𝒱 (U ⊓ (M.row (k.mid (j • h))).lo.comap (coord j)) ((I ⊔ W.lo).comap (φ (F.act (ρ.row j) (ρ.row j) 1) * den)) ≤ e

variable {ρ φ W 𝒰 ξ L e I I' M}

set_option maxHeartbeats 1000000 in
theorem Codes.encodes (c : Codes ρ φ W 𝒰 ξ L e I I' M) (w : IsWord F φ W) (le : L ≤ n) (mem : d' + 1 ∈ Icc 1 L ∧ (numbers d').b ∈ Icc 1 L) :
    Nonempty (Encodes ρ φ W 𝒰 ξ L e (onPairs W (divide W I) .id) (onPairs _ (divide W I') .id) M.mod) := by
  have on {j} (m : j ∈ Icc 1 L) : Ray.IsAt n (k.mid h) j (k.mid (j • h)) := Ray.isAt ((mem_Icc.1 m).2.trans le)
  obtain ⟨sub, image⟩ := sup_le_iff.1 c.le.1
  let T₀ : Pair N 𝒱 := ⟨I, W.lo, ne_top_of_le_ne_top W.finite ((length 𝒱).mono_left (sub.trans c.le.2))⟩
  let T := prodPair ⟨c.U, ⊥, c.finite⟩ T₀; let β := c.den.coprod .id
  have range : T.hi.map β = c.U.map c.den ⊔ I := (LinearMap.map_coprod_prod ..).trans (by simp [T₀])
  have sβ : Sends T W β := ⟨Submodule.map_le_iff_le_comap.1 (range.trans_le ((sup_le image sub).trans c.le.2)), fun x m => by simpa [β, show x.1 = 0 from m.1] using m.2⟩
  have si : Sends T₀ T (.inr ..) := ⟨fun _ m => ⟨zero_mem _, m⟩, fun _ m => ⟨zero_mem _, m⟩⟩
  have sv {j} (m : j ∈ Icc 1 L) : Sends T (M.row (k.mid (j • h))) (c.coord j ∘ₗ .fst ..) := sends_fst.comp ⟨c.inside j m, bot_le⟩
  have p : Sends W (divide W I) .id := sends_id le_rfl le_sup_right
  have p' : Sends (divide W I) (divide W I') .id := sends_id le_rfl (sup_le_sup_right sub _)
  have one (j : ℕ) := w.keeps (F.mem (v := ρ.row j) (w := ρ.row j) ((sub_self (deg _)).symm ▸ ρ.one))
  have part {j x} (m : j ∈ Icc 1 L) (i : x ∈ T.hi) : φ (F.act (ρ.row j) (ρ.row j) 1) (β x) ∈ I ⊔ W.lo ↔ φ (F.act (ρ.row j) (ρ.row j) 1) (c.den x.1) ∈ I ⊔ W.lo := by
    rw [LinearMap.coprod_apply, map_add]; exact Submodule.add_mem_iff_left _ (Submodule.mem_sup_left ((c.acts m m ((sub_self (k.mid _)).symm ▸ ρ.one)).2.1 i.2))
  refine ⟨onPairs T₀ T (.inr ..), onPairs T W β, fun j => onPairs _ _ (c.coord j ∘ₗ .fst ..), fun {i j s} a b m => ?_, fun {q} m => ?_, ⟨?_, ?_, ?_⟩, ?_, ?_,
    fun j m => ?_, fun j m => ?_, ?_⟩
  · obtain ⟨x, y, comm, eq⟩ := c.acts a b m
    have z := w.keeps (F.mem (ρ.act_mem (on a) (on b) m))
    generalize φ (F.act (ρ.row i) (ρ.row j) s) = g at *
    have t : Sends T T (g.prodMap g) := ⟨fun _ m => ⟨x m.1, y m.2⟩, fun _ m => ⟨(congrArg g m.1).trans g.map_zero, z.lo m.2⟩⟩
    refine ⟨onPairs T T (g.prodMap g), ?_, ?_⟩
    · rw [t.comp_eq sβ, sβ.comp_eq z]
      exact congrArg (onPairs T W) (LinearMap.ext fun v => (congrArg (· + g v.2) (LinearMap.congr_fun comm v.1)).trans (g.map_add (c.den v.1) v.2).symm)
    rw [t.comp_eq (sv b), (sv a).comp_eq (M.sends m)]; exact congrArg (onPairs T _) (LinearMap.ext (eq ·.1))
  · obtain ⟨cen, x, y, null⟩ := c.fracs m
    have deg (s : Axes.Form (X'.self.all.deg H')) (e : s.g = q.1.u.g) := low_mem k (a := (d' + 1) • h) (b := (d' + 1) • h + q.1.u.g) (x := s.x)
      (by rw [add_sub_cancel_left, ← e]; exact s.mem)
    have s := sends_prod (sβ.comp x) ((sv mem.1).comp (M.sends (deg _ (q.1.deg q.2)))); have u := sends_prod sβ ((sv mem.1).comp (M.sends (deg _ rfl)))
    replace null := null_prod y null
    simp only [LinearMap.comp_assoc] at null
    obtain ⟨_, a, b, epi, eq⟩ := exists_refine s u (by simp only [T, T₀, β, prodPair]; exact null)
    have first := eq =≫ onPairs _ W (.fst ..); have second := eq =≫ onPairs _ (M.row (k.mid ((d' + 1) • h + q.1.u.g))) (.snd ..)
    rw [Category.assoc, Category.assoc, u.comp_eq sends_fst, s.comp_eq sends_fst] at first
    rw [Category.assoc, Category.assoc, u.comp_eq sends_snd, s.comp_eq sends_snd] at second
    refine ⟨_, a, b, epi, first.trans (a ≫= (sβ.comp_eq x).symm), fun t z => ?_⟩
    rw [(cen t).1, (cen t).2, M.mod.mul (deg _ rfl) (by rwa [sub_self]), M.mod.mul (deg _ (q.1.deg q.2)) (by rwa [sub_self])]
    exact (b ≫= (sv mem.1).comp_eq_assoc (M.sends (deg _ rfl)) _).trans (((reassoc_of% second) _).trans (a ≫= (sv mem.1).comp_eq_assoc (M.sends (deg _ (q.1.deg q.2))) _).symm)
  · exact (si.comp_eq (sv mem.2)).trans (onPairs_zero (si.comp (sv mem.2)) fun _ _ => by simp)
  · rw [si.comp_eq sβ, (si.comp sβ).comp_eq p]; exact onPairs_zero ((si.comp sβ).comp p) fun _ m => Submodule.mem_sup_left (by simpa [β])
  · rw [si.comp_eq sβ, len_coker (si.comp sβ), rank_pairs p]; simp [β, T₀]
  · rw [sβ.comp_eq p, (sβ.comp p).comp_eq p']; exact onPairs_zero ((sβ.comp p).comp p') fun x m => Submodule.mem_sup_left (sup_le image sub (range.le ⟨x, m, rfl⟩))
  · have := ENNReal.toReal_le_coe_of_le_coe (((length 𝒱).mono_left (inf_le_right (a := W.hi))).trans (((length 𝒱).sup_le_add ..).trans
      ((add_le_add c.fills ((length 𝒱).eq_zero (le_sup_of_le_right le_sup_right)).le).trans (add_zero _).le)))
    rw [sβ.comp_eq p, len_coker (sβ.comp p), rank_pairs p', LinearMap.id_comp, range, sup_assoc, sup_left_idem,
      real_split (divide (divide W I) _).finite (sup_le (le_sup_of_le_left image) (sup_le_sup_right sub _))]
    exact (add_le_add le_rfl (add_le_add this le_rfl)).trans_eq ((add_assoc ..).symm.trans (add_right_comm ..))
  · refine (len_coker (sv m)).trans_le (add_le_add le_rfl (ENNReal.toReal_le_coe_of_le_coe (((length 𝒱).anti_right (sup_le_sup_right ?_ _)).trans (c.onto j m))))
    exact fun _ ⟨v, m, e⟩ => ⟨(v, 0), ⟨m, zero_mem _⟩, e⟩
  · rw [sβ.comp_eq (one j)]
    refine beyond_pairs (sβ.comp (one j)) (sv m) (le_trans ?_ (c.sound j m))
    rw [Submodule.comap_comp (.fst ..), ← (length 𝒱).map_left]
    exact (length 𝒱).mono_left (Submodule.map_le_iff_le_comap.2 fun x i => ⟨i.1.1, (part m i.1).1 (Submodule.mem_sup_right i.2)⟩)
  rw [(one _).comp_eq p, sβ.comp_eq ((one _).comp p)]
  refine beyond_pairs (sv mem.2) (sβ.comp ((one _).comp p)) (le_trans ?_ (c.complete _ mem.2))
  refine le_trans ?_ ((length 𝒱).mono_left (Submodule.map_le_iff_le_comap (f := .fst 𝒱.R N N) (p := T.hi ⊓ .comap (c.coord (numbers d').b ∘ₗ .fst ..) _) |>.2 fun x i => ⟨i.1.1, i.2⟩))
  rw [(length 𝒱).map_left]; exact length_on fun x i => (part mem.2 i.1).2

end FormsAsCovers.Summit.Far.Subquotient₃
