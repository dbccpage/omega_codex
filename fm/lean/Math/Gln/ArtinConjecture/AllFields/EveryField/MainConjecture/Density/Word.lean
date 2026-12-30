import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {B : Type} [CommRing B] [IsCNL B] [PComplete p B] [Finite (ResidueField B)]
  {H : Subgroup (𝔾 p)} {T : Set (Place p)} {t : Fin n → B} {ι : Type} [Finite ι] {b : ι → 𝔾 p} {y : ι → Mat n B} {x c : 𝔾 p → Mat n B} {g : 𝔾 p} {Y : Mat n B}

namespace WordLimits
section
variable {G G' : Type} [Group G] [Group G'] {f : 𝔾 p → G} {H' : Subgroup (𝔾 p)}

def toHom (q : IsQuo H T f) : H →* G := .mk' (f ·) fun a b => q.mul _ a.2 _ b.2

theorem quo_one : IsQuo H T fun _ => (1 : G) := ⟨by simp, .const _, by simp⟩

theorem quo_map (q : IsQuo H T f) (π : G →* G') : IsQuo H T fun g => π (f g) :=
  ⟨fun g m k n => by rw [q.mul g m k n, map_mul], q.lc.comp π, fun w h g m => by rw [q.unr w h g m, map_one]⟩

theorem quo_prod {f' : 𝔾 p → G'} (q : IsQuo H T f) (q' : IsQuo H T f') : IsQuo H T fun g => (f g, f' g) :=
  ⟨fun g m k n => Prod.ext (q.mul g m k n) (q'.mul g m k n), q.lc.prodMk q'.lc, fun w h g m => Prod.ext (q.unr w h g m) (q'.unr w h g m)⟩

theorem quo_conj {T'} (q : IsQuo H T f) (k : 𝔾 p) (le : ∀ g ∈ H', k * g * k⁻¹ ∈ H) (st : ∀ w : Place p, k • w ∈ T → w ∈ T') : IsQuo H' T' fun g => f (k * g * k⁻¹) :=
  ⟨fun g m a n => by rw [← q.mul _ (le g m) _ (le a n), conj_mul],
    q.lc.comp_continuous (f := fun g : H' => (⟨_, le g g.2⟩ : H)) (((continuous_subtype_val.const_mul k).mul_const k⁻¹).subtype_mk _),
    fun w h g m => q.unr _ (mt (st w) h) _ ⟨Place.conj_mem_I_smul.2 m.1, le g m.2⟩⟩

theorem quo_le (q : IsQuo H T f) (le : H' ≤ H) : IsQuo H' .univ f := by
  simpa using quo_conj (H' := H') (T' := .univ) q 1 (fun g m => by simpa using le m) (by simp)

theorem pgroup_prod (h : IsPGroup p G) (h' : IsPGroup p G') : IsPGroup p (G × G') := fun g => by
  obtain ⟨a, e⟩ := h g.1
  obtain ⟨b, k⟩ := h' g.2
  exact ⟨a + b, Prod.ext (by simp [pow_add, pow_mul, e]) (by simp [pow_add, pow_mul', k])⟩

theorem gen_ext [Finite G] {s f'} (h : Generates H T s) (pg : IsPGroup p G) (q : IsQuo H T f) (q' : IsQuo H T f') (e : ∀ g ∈ s, f g = f' g) : ∀ g ∈ H, f g = f' g :=
  fun g m => (Submonoid.closure_le (S := (MonoidHom.fst G G).eqLocusM (.snd G G)) (s := (fun g => (f g, f' g)) '' s)).2 (Set.image_subset_iff.2 e)
    (h.gen _ _ (pgroup_prod pg pg) (quo_prod q q') g m)

theorem exists_char [Finite G] (pg : IsPGroup p G) {A : Subgroup G} (ne : A ≠ ⊤) : ∃ χ : G →* Multiplicative (ZMod p), A ≤ χ.ker ∧ ∃ g, χ g ≠ 1 := by
  have pr : p.Prime := Fact.out
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 pg
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 (pg.to_subgroup A)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 fun le : n ≤ a => ne (A.eq_top_of_le_card (by rw [hn, ha]; exact Nat.pow_le_pow_right pr.pos le)))
  obtain ⟨N, hN, le⟩ := Sylow.exists_subgroup_card_pow_prime_le p (m := a + k) ⟨p, hn⟩ A ha (by omega)
  have ix : N.index = p := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := N)) (by rw [N.card_mul_index, hn, hN, pow_succ])
  have : N.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [ix, hn, pr.pow_minFac (by omega)])
  have e : G ⧸ N ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq ix (by simp)
  exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' N), fun g m => by simpa using le m,
    (e.surjective.comp QuotientGroup.mk_surjective).exists.1 (exists_ne 1)⟩

variable (H T b) in
def Lifts (y : ι → G) (w : Place p) : Prop := ∀ (G' : Type) [Group G'] [Finite G'] (π : G →* G'), Function.Surjective π → ∀ f, IsQuo H T f →
  (∀ i, f (b i) = π (y i)) → ∃ l, IsQuo (w.D ⊓ H) .univ l ∧ ∀ g ∈ w.D ⊓ H, π (l g) = f g

theorem Lifts.smul {y : ι → G} {w} (h : Lifts D.k T b y w) {k} (m : k ∈ D.F.toSubgroup) (ex : ∀ (G' : Type) [Group G'] [Finite G'] (π : G →* G'), Function.Surjective π →
    ∀ f, IsQuo D.k T f → (∀ i, f (b i) = π (y i)) → IsQuo D.k T (fun g => f (k * g * k⁻¹)) ∧
      ∃ θ : G →* G, Function.Surjective θ ∧ ∀ i, f (k * b i * k⁻¹) = π (θ (y i))) : Lifts D.k T b y (k • w) := fun G' _ _ π s f q e => by
  obtain ⟨q, θ, s', e⟩ := ex G' π s f q e
  obtain ⟨l, q, e⟩ := h G' (π.comp θ) (s.comp s') _ q e
  have le (g) (a : g ∈ (k • w).D ⊓ D.k) : k⁻¹ * g * k⁻¹⁻¹ ∈ w.D ⊓ D.k := ⟨by rw [inv_inv]; exact Place.mem_D_smul.1 a.1, D.galois_k.conj_mem _ (inv_mem m) g a.2⟩
  exact ⟨_, quo_map (quo_conj q k⁻¹ le (by simp)) θ, fun g a => (e _ (le g a)).trans (by simp [mul_assoc])⟩

theorem climb {y : ι → G} (sol : Solves H T) (h : IsGens H T b) (pg : IsPGroup p G) (loc : ∀ w ∈ T, Lifts H T b y w) (Q : Type) [Group Q] [Finite Q] (π : G →* Q)
    (su : Function.Surjective π) : ∃ f, IsQuo H T f ∧ ∀ i, f (b i) = π (y i) := by
  obtain ⟨d, hd⟩ : ∃ d, Nat.card Q = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing Q with | _ d ih
  obtain _ | _ := subsingleton_or_nontrivial Q
  · exact ⟨_, quo_one, fun _ => Subsingleton.elim _ _⟩
  have pq := pg.of_surjective π su
  obtain ⟨N, le, cd⟩ : ∃ N ≤ Subgroup.center Q, Nat.card N = p := by
    have := pq.center_nontrivial
    obtain ⟨z, e⟩ := exists_prime_orderOf_dvd_card' p ((pq.to_subgroup (.center Q)).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
    exact ⟨.zpowers z.1, Subgroup.zpowers_le.2 z.2, by rw [Nat.card_zpowers, Subgroup.orderOf_coe, e]⟩
  have cm (g : Q) (z : N) : Commute g z := Subgroup.mem_center_iff.1 (le z.2) g
  have : N.Normal := ⟨fun z m g => by rwa [(cm g ⟨z, m⟩).mul_inv_cancel]⟩
  have s := QuotientGroup.mk'_surjective N
  obtain ⟨f, q, e⟩ := ih (Nat.card (Q ⧸ N)) (by
    rw [← hd, N.card_eq_card_quotient_mul_card_subgroup, cd]; exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out : p.Prime).one_lt)
    (Q ⧸ N) ((QuotientGroup.mk' N).comp π) (s.comp su) rfl
  obtain ⟨l, ql, el⟩ := sol Q _ _ pq s (by rwa [QuotientGroup.ker_mk']) f q fun w m =>
    let ⟨l, q, e⟩ := loc w m _ ((QuotientGroup.mk' N).comp π) (s.comp su) f q e; ⟨_, quo_map q π, e⟩
  have j : Multiplicative (ZMod p) ≃* N := mulEquivOfPrimeCardEq (by simp) cd
  obtain ⟨χ, qχ, eχ⟩ := h.surj fun i => j.symm ⟨(l (b i))⁻¹ * π (y i), QuotientGroup.eq.1 ((el _ (h.mem i)).trans (e i))⟩
  exact ⟨_, quo_map (quo_prod ql (quo_map qχ j.toMonoidHom)) ((MonoidHom.id Q).noncommCoprod N.subtype cm), fun i => by
    change l (b i) * j (χ (b i)) = _; simp [eχ]⟩
end

variable {e : ℕ} {u v : Mat n B}

variable (B) in
theorem finite_quot (e : ℕ) : Finite (B ⧸ maximalIdeal B ^ e) :=
  have : Finite (B ⧸ maximalIdeal B) := ‹Finite (ResidueField B)›
  Ideal.finite_quotient_pow (IsNoetherian.noetherian _) e

theorem exists_lim {α : Type} (U : Ultrafilter α) (a : α → B) : ∃ z, ∀ e : ℕ, ∀ᶠ l in U, z - a l ∈ maximalIdeal B ^ e := by
  have (e : ℕ) : ∃ z, ∀ᶠ l in U, z - a l ∈ maximalIdeal B ^ e := by
    have := finite_quot B e
    obtain ⟨z, h⟩ := U.eventually_exists_iff.1 (.of_forall fun l => (⟨_, rfl⟩ : ∃ z, z = Ideal.Quotient.mk (maximalIdeal B ^ e) (a l)))
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨z, h.mono fun _ => Ideal.Quotient.eq.1⟩
  choose z h using this
  have := IsPrecomplete.prec' (I := maximalIdeal B) z
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
  refine (this fun {i j} le => ?_).imp fun L k e => (h e).mono fun l m => by simpa using sub_mem m (k e)
  obtain ⟨l, a, b⟩ := ((h i).and (h j)).exists
  simpa using sub_mem a (Ideal.pow_le_pow_right le b)

theorem cont_iff {Z : Type} [TopologicalSpace Z] {f : Z → B} : IsCont B f ↔ ∀ (e : ℕ) z, ∀ᶠ a in nhds z, f a - f z ∈ maximalIdeal B ^ e := by
  rw [IsCont, ringJacobson_eq_maximalIdeal]
  exact ⟨fun ⟨N, _, _, h⟩ e z => (h e z).mono fun _ m => (Ideal.mul_le_inf m).1, fun h => ⟨⊤, Module.Finite.fg_top, by simp, by simpa using h⟩⟩

theorem cong_iff : Cong e u v ↔ u.map (Ideal.Quotient.mk (maximalIdeal B ^ e)) = v.map (Ideal.Quotient.mk _) := by
  simp only [Cong, ← Matrix.ext_iff, Matrix.map_apply, Ideal.Quotient.eq]

theorem eq_of_cong (h : ∀ e, Cong e u v) : u = v := Matrix.ext fun i k => sub_eq_zero.1 <|
  IsHausdorff.haus' (I := maximalIdeal B) _ fun e => by simpa [SModEq.zero] using h e i k

theorem near_iff : Near u ↔ u.map (residue B) = 1 := by
  rw [← Matrix.map_one (residue B) (map_zero _) (map_one _), ← Matrix.ext_iff]; exact forall₂_congr fun _ _ => Ideal.Quotient.eq.symm

theorem near_one : Near (1 : Mat n B) := by simp [Near]
theorem near_mul (h : Near u) (k : Near v) : Near (triangularAlgebraMul t u v) := by rw [near_iff] at *; rw [Gal.map_orderMul, h, k, Gal.one_orderMul]
theorem near_tr (h : Near u) : Near uᵀ := by rw [near_iff] at *; rw [Matrix.transpose_map, h, Matrix.transpose_one]
theorem near_pow (h : Near u) (k) : Near (opow t u k) := by induction k <;> simp [Gal.opow_succ, near_one, near_mul, *]
theorem near_list (h : ∀ i, Near (y i)) (l : List ι) : Near ((l.map y).foldr (triangularAlgebraMul t) 1) := by induction l; exacts [near_one, near_mul (h _) ‹_›]

theorem word_near (w : Word H T t b y g Y) (h : ∀ i, Near (y i)) : Near Y := fun i k => by
  obtain ⟨l, -, c⟩ := w.2 Unit _ (fun _ => ⟨0, rfl⟩) quo_one 1
  simpa only [Matrix.sub_apply, sub_add_sub_cancel] using add_mem ((pow_one (maximalIdeal B)).le (c i k)) (near_list (t := t) h l i k)

theorem cong_pow (h : Near u) (e) : Cong e (opow t u (p ^ e)) 1 := by
  induction e with
  | zero => simp [Cong]
  | succ e ih =>
    have : opow t u (p ^ (e + 1)) - 1 = triangularAlgebraMul t (opow t u (p ^ e) - 1) (∑ i ∈ .range p, opow t u (p ^ e * i)) := (Gal.Ot.of t).injective <| by
      simp only [Gal.Ot.of_algebraMul, map_sub, map_sum, Gal.Ot.of_opow, Gal.Ot.of_one, pow_succ, pow_mul, mul_geom_sum]
    intro i k
    rw [← Matrix.sub_apply, this, Gal.orderMul_apply, pow_succ]
    refine sum_mem fun m _ => Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (ih i m)) ?_
    have := add_mem (sum_mem (t := .range p) fun i _ => near_pow (t := t) h (p ^ e * i) m k) (Ideal.mul_mem_right ((1 : Mat n B) m k) _ (PComplete.mem_maximalIdeal p B))
    simpa [Matrix.sum_apply] using this

variable (p t e) in
structure Red where
  G : Type
  [group : Group G]
  [finite : Finite G]
  r : Mat n B → G
  pg : IsPGroup p G
  mul : ∀ {u v}, Near u → Near v → r (triangularAlgebraMul t u v) = r u * r v
  eq : ∀ {u v}, Near u → Near v → (r u = r v ↔ Cong e u v)
  surj : ∀ g, ∃ u, Near u ∧ r u = g

attribute [instance] Red.group Red.finite

variable (p t e) in
theorem exists_red : Nonempty (Red p t e) := by
  classical
  obtain ⟨A, _, _, ρ, one, mul, eq⟩ : ∃ (A : Type) (_ : Monoid A) (_ : Finite A) (ρ : Mat n B → A), ρ 1 = 1 ∧ (∀ u v, ρ (triangularAlgebraMul t u v) = ρ u * ρ v) ∧
      ∀ u v, ρ u = ρ v ↔ Cong e u v :=
    have := finite_quot B e
    ⟨Gal.Ot (Ideal.Quotient.mk (maximalIdeal B ^ e) ∘ t), inferInstance, .of_equiv _ (Gal.Ot.of _).toEquiv, fun u => Gal.Ot.of _ (u.map (Ideal.Quotient.mk _)),
      by simp, by simp [Gal.map_orderMul], by simp [cong_iff]⟩
  obtain ⟨M, hM⟩ : ∃ M : Submonoid A, ∀ a, a ∈ M ↔ ∃ u, Near u ∧ ρ u = a :=
    ⟨⟨⟨{a | ∃ u, Near u ∧ ρ u = a}, by rintro _ _ ⟨u, a, rfl⟩ ⟨v, b, rfl⟩; exact ⟨_, near_mul a b, mul u v⟩⟩, 1, near_one, one⟩, fun _ => .rfl⟩
  have pw (a : M) : a ^ p ^ e = 1 := Subtype.ext <| by
    obtain ⟨u, h, k⟩ := (hM _).1 a.2
    have st (i : ℕ) : ρ (opow t u i) = a.1 ^ i := by
      induction i with
      | zero => rw [Gal.opow_zero, one, pow_zero]
      | succ i ih => rw [Gal.opow_succ, mul, ih, k, pow_succ]
    exact (st _).symm.trans (((eq _ _).2 (cong_pow h e)).trans one)
  let _ : Group M := groupOfIsUnit fun a => .of_pow_eq_one (pw a) (NeZero.ne _)
  choose! r hr using fun u (h : Near u) => (⟨⟨_, (hM _).2 ⟨u, h, rfl⟩⟩, rfl⟩ : ∃ a : M, a.1 = ρ u)
  exact ⟨M, r, fun a => ⟨e, pw a⟩, fun a b => Subtype.ext (by rw [hr _ (near_mul a b), mul, ← hr _ a, ← hr _ b]; rfl),
    fun a b => by rw [Subtype.ext_iff, hr _ a, hr _ b, eq], fun a => ((hM _).1 a.2).imp fun u h => ⟨h.1, Subtype.ext ((hr u h.1).trans h.2)⟩⟩

variable (p t) in
theorem eq_of_red (a : Near u) (b : Near v) (h : ∀ e (R : Red p t e), R.r u = R.r v) : u = v :=
  eq_of_cong fun e => (exists_red p t e).elim fun R => (R.eq a b).1 (h e R)

namespace Red
variable (R : Red p t e)

theorem one : R.r 1 = 1 := by simpa using R.mul near_one near_one
theorem pow (h : Near u) (k) : R.r (opow t u k) = R.r u ^ k := by induction k <;> simp [Gal.opow_succ, R.one, R.mul (near_pow h _) h, pow_succ, *]

theorem isQuo (h : IsResiduallyTrivialRep H T t x) : IsQuo H T fun g => R.r (x g) :=
  ⟨fun g m k n => by rw [h.mul g m k n, R.mul (h.near g m) (h.near k n)], (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    (eventually_all.2 fun i => eventually_all.2 fun k => cont_iff.1 (h.cont i k) e g).mono fun a => (R.eq (h.near _ a.2) (h.near _ g.2)).2,
    fun w k g m => by rw [h.unr w k g m, R.one]⟩

theorem word {Q : Type} [Group Q] [Finite Q] {f : 𝔾 p → Q} (w : Word H T t b y g Y) (hy : ∀ i, Near (y i)) (pg : IsPGroup p Q) (π : R.G →* Q) (q : IsQuo H T f)
    (k : ∀ i, f (b i) = π (R.r (y i))) : f g = π (R.r Y) := by
  obtain ⟨l, a, c⟩ := w.2 Q f pg q e
  rw [a, (R.eq (word_near w hy) (near_list hy l)).2 c]
  clear a c
  induction l with
  | nil => simp [R.one]
  | cons i l ih => rw [List.map_cons, List.prod_cons, ih, k, ← map_mul, ← R.mul (hy i) (near_list hy l)]; rfl

theorem exists_aut : ∃ θ : R.G →* R.G, Function.Surjective θ ∧ ∀ u, Near u → θ (R.r u) = (R.r uᵀ)⁻¹ := by
  choose s a k using R.surj
  have tr (u) (h : Near u) : R.r (s (R.r u))ᵀ = R.r uᵀ := (R.eq (near_tr (a _)) (near_tr h)).2 fun i j => (R.eq (a _) h).1 (k _) j i
  refine ⟨.mk' (fun g => (R.r (s g)ᵀ)⁻¹) fun g h => ?_, fun g => ⟨R.r (s g⁻¹)ᵀ, ?_⟩, fun u h => congrArg _ (tr u h)⟩
  · rw [← mul_inv_rev, ← R.mul (near_tr (a h)) (near_tr (a g)), ← Gal.orderMul_transpose, ← tr _ (near_mul (a g) (a h)), R.mul (a g) (a h), k, k]
  · exact inv_eq_iff_eq_inv.2 ((tr _ (near_tr (a _))).trans (k _))

end WordLimits.Red
open WordLimits

theorem IsGens.generates (h : IsGens H T b) : Generates H T (.range b) := by
  refine ⟨Set.range_subset_iff.2 h.mem, fun G _ _ f pg q g m => ?_⟩
  let ρ := (toHom q).rangeRestrict
  suffices e : Subgroup.closure (.range fun i => ρ ⟨b i, h.mem i⟩) = ⊤ by
    rw [← Subgroup.closure_toSubmonoid_of_finite]
    exact (Subgroup.closure_le ((Subgroup.closure (f '' .range b)).comap (toHom q).range.subtype)).2
      (Set.range_subset_iff.2 fun i => Subgroup.subset_closure ⟨b i, ⟨i, rfl⟩, rfl⟩) (e.ge (Subgroup.mem_top (ρ ⟨g, m⟩)))
  by_contra ne
  obtain ⟨χ, le, z, nz⟩ := exists_char (pg.to_subgroup _) ne
  obtain ⟨z, rfl⟩ := (toHom q).rangeRestrict_surjective z
  obtain ⟨F, e⟩ : ∃ F : 𝔾 p → _, ∀ g : H, F g = χ (ρ g) := ⟨_, Subtype.val_injective.extend_apply (fun g : H => χ (ρ g)) 1⟩
  refine nz ((e z).symm.trans (h.inj F ⟨fun g m k n => ?_, ?_, fun w hw g m => ?_⟩ (fun i => (e ⟨_, h.mem i⟩).trans (le (Subgroup.subset_closure ⟨i, rfl⟩))) z z.2))
  · exact (e (⟨g, m⟩ * ⟨k, n⟩)).trans (by rw [map_mul, map_mul, ← e, ← e])
  · simp only [e]; exact (IsLocallyConstant.desc ρ Subtype.val q.lc Subtype.val_injective).comp χ
  · exact (e ⟨g, m.2⟩).trans (by rw [show ρ ⟨g, m.2⟩ = 1 from Subtype.ext (q.unr w hw g m), map_one])

theorem Generates.exists_word (h : Generates H T (.range b)) (hy : ∀ i, Near (y i)) (m : g ∈ H) : ∃ Y, Word H T t b y g Y := by
  let 𝓕 : Filter (List ι) := {
    sets := {s | ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : 𝔾 p → G), IsPGroup p G ∧ IsQuo H T f ∧ ∀ l : List ι, f g = (l.map fun i => f (b i)).prod → l ∈ s}
    univ_sets := ⟨Unit, inferInstance, inferInstance, _, fun _ => ⟨0, rfl⟩, quo_one, fun _ _ => trivial⟩
    sets_of_superset := fun ⟨G, i, j, f, a, q, k⟩ le => ⟨G, i, j, f, a, q, fun l e => le (k l e)⟩
    inter_sets := by
      rintro _ _ ⟨G, _, _, f, a, q, k⟩ ⟨G', _, _, f', a', q', k'⟩
      refine ⟨G × G', inferInstance, inferInstance, _, pgroup_prod a a', quo_prod q q', fun l e => ⟨k l ?_, k' l ?_⟩⟩
      · have := congrArg (MonoidHom.fst _ _) e; rwa [map_list_prod, List.map_map] at this
      · have := congrArg (MonoidHom.snd _ _) e; rwa [map_list_prod, List.map_map] at this }
  have : 𝓕.NeBot := forall_mem_nonempty_iff_neBot.1 <| by
    rintro s ⟨G, _, _, f, a, q, k⟩
    have := h.gen G f a q g m
    rw [← Set.range_comp, ← FreeMonoid.mrange_lift] at this
    obtain ⟨l, e⟩ := this
    exact ⟨l.toList, k _ (e.symm.trans (FreeMonoid.lift_apply _ l))⟩
  choose Y hY using fun i k => exists_lim (.of 𝓕) fun l => (l.map y).foldr (triangularAlgebraMul t) 1 i k
  refine ⟨Y, m, fun G _ _ f a q e => Eventually.exists (f := (Ultrafilter.of 𝓕).1) (.and ?_ ?_)⟩
  exacts [Ultrafilter.of_le 𝓕 ⟨G, ‹_›, ‹_›, f, a, q, fun _ => id⟩, eventually_all.2 fun i => eventually_all.2 fun k => hY i k e]

theorem WordLimits.exists_isResiduallyTrivialRep_of_forall_pow (h : Generates H T (.range b)) (hy : ∀ i, Near (y i)) (ex : ∀ e (R : Red p t e), ∃ f, IsQuo H T f ∧ ∀ i, f (b i) = R.r (y i)) :
    ∃ x, IsResiduallyTrivialRep H T t x ∧ ∀ i, x (b i) = y i := by
  choose! x w using fun g (m : g ∈ H) => h.exists_word (t := t) hy m
  have N (g m) := word_near (w g m) hy
  choose f q v using ex
  have E (e R g m) : f e R g = R.r (x g) := R.word (w g m) hy R.pg (.id _) (q e R) (v e R)
  refine ⟨x, ⟨N, fun g m k n => eq_of_red p t (N _ (mul_mem m n)) (near_mul (N g m) (N k n)) fun e R => ?_, fun i k => cont_iff.2 fun e g => ?_,
    fun w hw g m => eq_of_red p t (N g m.2) near_one fun e R => ?_⟩, fun i => eq_of_red p t (N _ (h.le ⟨i, rfl⟩)) (hy i) fun e R => ?_⟩
  · rw [R.mul (N g m) (N k n), ← E e R g m, ← E e R k n, ← E e R _ (mul_mem m n), (q e R).mul g m k n]
  · obtain ⟨R⟩ := exists_red p t e
    exact ((q e R).lc.eventually_eq g).mono fun a z => (R.eq (N _ a.2) (N _ g.2)).1 ((E e R _ a.2).symm.trans (z.trans (E e R _ g.2))) i k
  · rw [← E e R g m.2, (q e R).unr w hw g m, R.one]
  · rw [← E e R _ (h.le ⟨i, rfl⟩), v]

theorem Word.eq (w : Word H T t b y g Y) (m : ∀ i, b i ∈ H) (h : IsResiduallyTrivialRep H T t x) (e : ∀ i, x (b i) = y i) : x g = Y :=
  have hy (i) : Near (y i) := e i ▸ h.near _ (m i)
  eq_of_red p t (h.near g w.1) (word_near w hy) fun _ R => R.word w hy R.pg (.id _) (R.isQuo h) fun i => congrArg R.r (e i)

theorem Generates.frame {s} (h : Generates H T s) (hx : IsResiduallyTrivialRep H T t x) (hc : IsResiduallyTrivialRep H T t c) (e : ∀ g ∈ s, triangularAlgebraMul t (x g) Y = triangularAlgebraMul t Y (c g)) :
    ∀ g ∈ H, triangularAlgebraMul t (x g) Y = triangularAlgebraMul t Y (c g) := fun g m => eq_of_cong fun d => by
  obtain ⟨R⟩ := exists_red p t d
  have key (a) (k : a ∈ Submonoid.closure ((fun g => (R.r (x g), R.r (c g))) '' s)) : ∃ y z, Near y ∧ Near z ∧ a = (R.r y, R.r z) ∧ triangularAlgebraMul t y Y = triangularAlgebraMul t Y z := by
    induction k using Submonoid.closure_induction with
    | mem _ k => obtain ⟨g, m, rfl⟩ := k; exact ⟨_, _, hx.near g (h.le m), hc.near g (h.le m), rfl, e g m⟩
    | one => exact ⟨1, 1, near_one, near_one, by rw [R.one]; rfl, by simp⟩
    | mul _ _ _ _ k k' =>
      obtain ⟨y, z, a, b, rfl, e⟩ := k
      obtain ⟨y', z', a', b', rfl, e'⟩ := k'
      exact ⟨triangularAlgebraMul t y y', triangularAlgebraMul t z z', near_mul a a', near_mul b b', by rw [R.mul a a', R.mul b b']; rfl,
        by rw [Gal.orderMul_assoc, e', ← Gal.orderMul_assoc, e, Gal.orderMul_assoc]⟩
  obtain ⟨y, z, a, b, k, e⟩ := key _ (h.gen _ _ (pgroup_prod R.pg R.pg) (quo_prod (R.isQuo hx) (R.isQuo hc)) g m)
  rw [Prod.mk.injEq, R.eq (hx.near g m) a, R.eq (hc.near g m) b, cong_iff, cong_iff] at k
  rw [cong_iff, Gal.map_orderMul, Gal.map_orderMul, k.1, k.2, ← Gal.map_orderMul, e, Gal.map_orderMul]

theorem IsPair.exists_hom {w q τ φ} (h : IsPair H w q τ φ) {a b : Mat n B} (ha : Near a) (hb : Near b) (comm : triangularAlgebraMul t a b = triangularAlgebraMul t b a) (e : opow t a q = 1) :
    ∃ c, IsResiduallyTrivialRep (w.D ⊓ H) .univ t c ∧ c τ = a ∧ c φ = b := by
  refine (exists_isResiduallyTrivialRep_of_forall_pow (t := t) (b := ![τ, φ]) (y := ![a, b]) (by rw [Matrix.range_cons_cons_empty]; exact h.gen) (Fin.forall_fin_two.2 ⟨ha, hb⟩) fun d R => ?_).imp
    fun c k => ⟨k.1, k.2 0, k.2 1⟩
  refine (h.ex R.G (R.r a) (R.r b) R.pg ?_ (by rw [← R.pow ha, e, R.one])).imp fun f k => ⟨k.1, Fin.forall_fin_two.2 k.2⟩
  rw [commute_iff_eq, ← R.mul ha hb, comm, R.mul hb ha]

theorem present (st : IsStable D.F S.set) (sol : Solves D.k.toSubgroup S.set) (h : IsGens D.k S.set b) {sg : ι → Bool} (eig : ∀ i, IsEig D.k (sg i) (b i))
    (hy : ∀ i, Near (y i)) (par : ∀ i, if sg i then triangularAlgebraMul t (y i)ᵀ (y i) = 1 else (y i)ᵀ = y i)
    (loc : ∀ w ∈ S, ∃ v : Place p, w ∈ v.prime D.F ∧ ∃ c s, IsResiduallyTrivialRep (v.D ⊓ D.k) .univ t c ∧ Generates (v.D ⊓ D.k) .univ s ∧ ∀ g ∈ s, Word D.k S.set t b y g (c g)) :
    ∃ x, IsPr D.k S.set t x ∧ ∀ i, x (b i) = y i := by
  have cj {G : Type} [Group G] {f : 𝔾 p → G} (q : IsQuo D.k S.set f) {k} (m : k ∈ D.F) : IsQuo D.k S.set fun g => f (k * g * k⁻¹) :=
    quo_conj q k (D.galois_k.conj_mem k m) fun w h => by simpa using st _ (inv_mem (show k ∈ D.F.toSubgroup from m)) _ h
  have un {G : Type} [Group G] {f : 𝔾 p → G} (q : IsQuo D.k S.set f) := quo_le q le_rfl
  have sgn {e} (R : Red p t e) (i) : (R.r (y i)ᵀ)⁻¹ = if sg i then R.r (y i) else (R.r (y i))⁻¹ := by
    have := par i
    split_ifs at this ⊢
    · rw [inv_eq_iff_mul_eq_one, ← R.mul (near_tr (hy i)) (hy i), this, R.one]
    · rw [this]
  refine (exists_isResiduallyTrivialRep_of_forall_pow (t := t) h.generates hy fun e R => climb sol h R.pg (y := fun i => R.r (y i)) (fun w hw => ?_) _ (.id _) Function.surjective_id).imp
    fun x ⟨hx, v⟩ => ⟨⟨hx, fun g m => ?_⟩, v⟩
  · obtain ⟨v, ⟨k, hk, rfl⟩, c, s, hc, gen, wd⟩ := loc w hw
    have base : Lifts D.k S.set b (fun i => R.r (y i)) v := fun G _ _ π su f q e => ⟨_, R.isQuo hc,
      gen_ext gen (R.pg.of_surjective π su) (quo_map (R.isQuo hc) π) (quo_le q inf_le_right) fun g m => (R.word (wd g m) hy (R.pg.of_surjective π su) π q e).symm⟩
    have inn {v k} (m : k ∈ D.k.toSubgroup) (l : Lifts D.k S.set b (fun i => R.r (y i)) v) : Lifts D.k S.set b (fun i => R.r (y i)) (k • v) :=
      l.smul (D.k_le_F m) fun G _ _ π su f q e => by
        obtain ⟨a, ha⟩ := su (f k)
        refine ⟨cj q (D.k_le_F m), (MulAut.conj a).toMonoidHom, (MulAut.conj a).surjective, fun i => ?_⟩
        rw [q.mul _ (mul_mem m (h.mem i)) _ (inv_mem m), q.mul _ m _ (h.mem i), show f k⁻¹ = (f k)⁻¹ from (toHom q).map_inv ⟨k, m⟩]
        simp [ha, e]
    by_cases m : k ∈ D.E.E.toSubgroup
    · exact inn ⟨hk, m⟩ base
    obtain ⟨θ, su, hθ⟩ := R.exists_aut
    rw [show k • v = (k * complexConjugation p) • complexConjugation p • v by rw [smul_smul, mul_assoc, complexConjugation_sq₂, mul_one]]
    refine inn ⟨mul_mem hk D.c_mem, (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2 (iff_of_false m fun m => D.c_notMem ⟨D.c_mem, m⟩)⟩
      (base.smul D.c_mem fun G _ _ π s f q e => ⟨cj q D.c_mem, θ, su, fun i => ?_⟩)
    rw [eig i G f (R.pg.of_surjective π s) (un q), hθ _ (hy i), sgn, e, apply_ite π, map_inv]
  have N := hx.near _ (D.galois_k.conj_mem _ D.c_mem g m)
  refine eq_of_red p t (near_mul (near_tr N) (hx.near g m)) near_one fun e R => ?_
  obtain ⟨θ, -, hθ⟩ := R.exists_aut
  rw [R.mul (near_tr N) (hx.near g m), R.one, ← inv_eq_iff_mul_eq_one, ← hθ _ N]
  refine gen_ext h.generates R.pg (quo_map (cj (R.isQuo hx) D.c_mem) θ) (R.isQuo hx) (Set.forall_mem_range.2 fun i => ?_) g m
  refine (congrArg θ (eig i _ _ R.pg (un (R.isQuo hx)))).trans ?_
  cases s : sg i <;> simp [v, hθ _ (hy i), sgn, s]

end ArtinAllFields.EF.MC.ParallelDensity
