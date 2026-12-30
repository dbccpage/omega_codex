import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Banach
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Separation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Parameter
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Rank
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC.CohomologyPosition
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing Filter Topology
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι Λ A : Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] [IsCNL Λ]
  [CommRing A] [IsCNL A] {t : Bool} {j : Unr p →+* Λ} {f : Λ →+* A} {r : MatRep K.fixingSubgroup ι Λ} {T : Λ}
namespace GeneratorProjection
variable [HasQuad K] {n : ℕ}

abbrev red (n : ℕ) : A →+* A ⧸ maximalIdeal A ^ (n + 1) := Ideal.Quotient.mk _

theorem red_ext {a b : A} (h : ∀ n, red n a = red n b) : a = b := (IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)).2 fun n =>
  SModEq.sub_mem.2 (by simpa using Ideal.pow_le_pow_right n.le_succ (Ideal.Quotient.eq.1 (h n)))

theorem red_lift (a : ∀ n, A ⧸ maximalIdeal A ^ (n + 1)) (h : ∀ m n (l : m ≤ n), Ideal.Quotient.factorPow _ (Nat.add_le_add_right l 1) (a n) = a m) :
    ∃ b, ∀ n, a n = red n b := by
  choose c hc using fun n => Ideal.Quotient.mk_surjective (a n)
  have k {m n} (l : m ≤ n) : c m - c n ∈ maximalIdeal A ^ (m + 1) := Ideal.Quotient.eq.1 (by simpa [← hc] using (h m n l).symm)
  obtain ⟨b, hb⟩ := IsPrecomplete.prec' (I := maximalIdeal A) c fun l => SModEq.sub_mem.2 (by simpa using Ideal.pow_le_pow_right (Nat.le_succ _) (k l))
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hb
  exact ⟨b, fun n => hc n ▸ Ideal.Quotient.eq.2 (by simpa using add_mem (k n.le_succ) (hb (n + 1)))⟩

variable (j f T) in
structure InfinitesimalNbhd (n : ℕ) where
  x : BanachPoint j T
  π : x.R →+* A ⧸ maximalIdeal A ^ (n + 1)
  inj : Function.Injective π
  eq : ∀ a, π (x.e a) = red n (f a)
  rat : x.Rat ⊥

namespace InfinitesimalNbhd
variable (X : InfinitesimalNbhd j f T n)

theorem ker (a) : X.x.e a = 0 ↔ f a ∈ maximalIdeal A ^ (n + 1) := by rw [← map_eq_zero_iff _ X.inj, X.eq, Ideal.Quotient.eq_zero_iff_mem]

theorem out {y : BanachPoint j T} (h : y.LiesOnNeighbourhood f n) : ∃ g : X.x.R →+* y.R, Continuous g ∧ ∀ a, g (X.x.e a) = y.e a :=
  (X.rat.lift y fun a e => h a (ringJacobson_eq_maximalIdeal A ▸ (X.ker a).1 e)).imp fun _ k => ⟨k.1, k.2.1⟩

theorem into {x : BanachPoint j T} (π : x.R →+* _) (eq : ∀ a, π (x.e a) = red n (f a)) (h : x.Rat (RingHom.ker π)) :
    ∃ g : x.R →+* X.x.R, Continuous g ∧ (∀ a, g (x.e a) = X.x.e a) ∧ ∀ b, X.π (g b) = π b := by
  obtain ⟨g, c, e, z⟩ := h.lift X.x fun a k => X.inj (by rwa [X.eq, ← eq, map_zero])
  refine ⟨g, c, e, fun b => ?_⟩
  obtain ⟨m, a, k⟩ := (h.frac b).exists
  have := (congrArg X.π (z _ k)).trans ((map_zero _).trans (RingHom.mem_ker.1 k).symm)
  simp only [map_sub, map_mul, map_pow, e, X.eq, ← eq, sub_left_inj] at this
  exact ((x.scale.unit.map π).pow m).mul_left_cancel this

theorem frac {N} (v : Fin N → X.x.R) : ∃ (m : ℕ) (b : Fin N → Λ), ∀ l, X.x.e (b l) = X.x.e T ^ m * v l :=
  (eventually_all.2 fun l => X.rat.frac (v l)).exists.imp fun _ h => ⟨_, fun l => (sub_eq_zero.1 (h l).choose_spec).symm⟩
end InfinitesimalNbhd

variable (t j f r T) in
def Sect (w : K.fixingSubgroup → ι → A) : Prop := ∀ n, ∃ (u : A) (z : _), IsUnit u ∧ cm (red n) (cm f z) = cm (red n) (u • w) ∧
  ∀ x : BanachPoint j T, x.LiesOnNeighbourhood f n → x.IsPositionCocycle t r (cm x.e z)

variable (t j f r T) in
def formsAt : Submodule A (Form K.fixingSubgroup ι A) :=
  ⨅ n, Submodule.span A (Form.map f '' {c | Kills t j f r T n c}) ⊔ maximalIdeal A ^ (n + 1) • ⊤

namespace Data
variable (D : Data f r T) {d : Form K.fixingSubgroup ι A} {w : K.fixingSubgroup → ι → A}

include D in
theorem isForm : IsForm t j f r d ↔ d ∈ formsAt t j f r T := by
  rw [formsAt, Submodule.mem_iInf, ← ringJacobson_eq_maximalIdeal]; exact ⟨D.par.formAt, fun h => ⟨T, D.par, h⟩⟩

include D in
theorem pair_sect (h : IsForm t j f r d) (s : Sect t j f r T w) : pair d w = 0 := red_ext fun n => by
  obtain ⟨u, z, un, e, k⟩ := s n
  rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
  refine (sup_le (c := Submodule.comap (pair.flip w) (maximalIdeal A ^ (n + 1))) (Submodule.span_le.2 ?_)
    (Submodule.smul_le.2 fun a m c _ => ?_)) ((Submodule.mem_iInf _).1 (D.isForm.1 h) n)
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨m, hc⟩ := hc.exists
    have := Ideal.Quotient.eq_zero_iff_mem.2 (separate D.char D.par.mem D.elementT m (a := pair c z) fun x a b => by
      rw [map_pair, ← val_eq]; exact hc x a b _ (k x b))
    rw [map_pair, map_pair, e, ← map_pair, map_smul, Ideal.Quotient.eq_zero_iff_mem] at this
    exact (Ideal.unit_mul_mem_iff_mem _ un).1 this
  · rw [Submodule.mem_comap, map_smul]; exact Ideal.mul_mem_right _ _ m

variable (t j) in
structure Sol (Q : Fin D.N → K.fixingSubgroup → ι → A) : Prop where
  edge : AtEdge f r
  dec : ∀ n (X : InfinitesimalNbhd j f T n), ∃ q : Fin D.N → _, (∀ l, D.Dec X.x t (D.Y X.x.e l) (q l)) ∧ ∀ l g i, X.π (q l g i) = red n (Q l g i)

variable (j) in
theorem good (h : AtEdge f r) : ∀ᶠ k in atTop, ∀ x : BanachPoint j T, x.Close f k → D.Good x := by
  filter_upwards [D.par.isCut j D.odd h, D.par.isUnit j h D.unit, D.par.isUnit j h D.det] with k a b c x m
  exact ⟨a x m _ fun _ => rfl, b x m, c x m⟩

variable (j) in
include D in
theorem exists_close (h : AtEdge f r) (n k) : ∃ X : InfinitesimalNbhd j f T n, X.x.Close f k :=
  have ⟨x, π, a, b, c, d⟩ := exists_point_rat_close j h D.par.mem D.elementT n k; ⟨⟨x, π, a, b, c⟩, d⟩

variable (j) in
theorem exists_good (h : AtEdge f r) (n) : ∃ X : InfinitesimalNbhd j f T n, D.Good X.x :=
  (D.good j h).exists.elim fun k g => (D.exists_close j h n k).imp fun _ => g _

variable (t j) in
theorem exists_sol (h : AtEdge f r) : ∃ Q, D.Sol t j Q := by
  choose X g using D.exists_good j h
  choose q d using fun n l => (g n).exists_dec t (z := D.Y (X n).x.e l) (cm_mem _ _)
  choose Q hQ using fun l a i => red_lift (fun n => (X n).π (q n l a i)) fun m n le => by
    obtain ⟨φ, c, e, k⟩ := (X m).into ((Ideal.Quotient.factorPow _ (Nat.add_le_add_right le 1)).comp (X n).π) (by simp [InfinitesimalNbhd.eq])
      ((X n).rat.imp fun _ h b l => (h b l).imp fun _ h => bot_le (a := RingHom.ker _) h)
    rw [(g m).unique (d m l) ((d n l).map c e)]; exact (k _).symm
  refine ⟨Q, h, fun n Y => ?_⟩
  obtain ⟨φ, c, e, k⟩ := Y.into (X n).π (X n).eq ((RingHom.injective_iff_ker_eq_bot _).1 (X n).inj ▸ (X n).rat)
  exact ⟨_, fun l => (d n l).map c e, fun _ _ _ => (k _).trans (hQ ..)⟩

theorem sect_of (h : AtEdge f r) (k : ∀ n (X : InfinitesimalNbhd j f T n), ∃ z ∈ D.sub X.x t, ∀ g i, X.π (z g i) = red n (w g i)) : Sect t j f r T w := fun n => by
  obtain ⟨X, -⟩ := D.exists_good j h n
  obtain ⟨z, hz, k⟩ := k n X
  obtain ⟨m, b, hb⟩ := X.frac (D.co X.x.e z)
  obtain ⟨y, e⟩ : ∃ y, cm X.x.e y = X.x.e (T ^ m * D.Δ) • z := ⟨∑ l, b l • (D.y l).1, by
    simp only [map_mul, map_pow, mul_smul, expand (mem_sub.1 hz).1, map_sum, map_smulₛₗ, hb, Finset.smul_sum, Y]⟩
  refine ⟨_, y, (D.elementT.pow m).mul D.unit, by ext g i; simpa [X.eq, k] using congrArg X.π (congrFun₂ e g i), fun x o => ?_⟩
  obtain ⟨φ, c, q⟩ := X.out o
  rw [D.in_iff, show cm x.e y = cm φ (cm X.x.e y) by ext; simp [q], e]
  exact sub_map c q (Submodule.smul_mem _ _ hz)

namespace Sol
variable {D} {Q Q' : Fin D.N → K.fixingSubgroup → ι → A} (s : D.Sol t j Q)
include s

theorem left (l) : Sect t j f r T (D.Y f l - Q l) :=
  D.sect_of s.edge fun n X => have ⟨q, d, e⟩ := s.dec n X; ⟨_, (d l).1, fun _ _ => by simp [Y, X.eq, e]⟩
theorem right (l) : Sect (!t) j f r T (Q l) := D.sect_of s.edge fun n X => have ⟨_, d, e⟩ := s.dec n X; ⟨_, (d l).2.1, e l⟩

theorem isForm (a) : IsForm t j f r (D.form f (tab Q a)) := D.isForm.2 <| (Submodule.mem_iInf _).2 fun n => by
  obtain ⟨X, -⟩ := D.exists_good j s.edge n
  obtain ⟨q, d, e⟩ := s.dec n X
  obtain ⟨m, b, hb⟩ := X.frac (tab q a)
  have k : Kills t j f r T n (D.form (.id Λ) b) := (D.good j s.edge).mono fun k g x cl o z hz => by
    obtain ⟨φ, c, e⟩ := X.out o
    rw [val_eq, map_form, pair_form, show x.e ∘ b = x.e T ^ m • tab (fun l => cm φ (q l)) a from funext fun l => by simpa [e, tab] using congrArg φ (hb l),
      smul_dotProduct, RingHom.comp_id, (g x cl).kill (fun l => (d l).map c e) (D.in_iff.1 hz), smul_zero]
  rw [← Submodule.smul_mem_iff_of_isUnit _ (D.elementT.pow m)]
  refine (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_image_of_mem (a := {c | Kills t j f r T n c}) (Form.map f) k)))).1 (Submodule.mem_sup_right ?_)
  rw [map_form, RingHom.comp_id, form, form, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun l _ => ?_
  rw [smul_smul, ← sub_smul]
  exact Submodule.smul_mem_smul (Ideal.Quotient.eq.1 (by simpa [X.eq, tab, e] using (congrArg X.π (hb l)).symm)) trivial

theorem on_gen (a l) : pair (D.form f (tab Q a)) (D.Y f l) = f D.Δ * tab Q a l := red_ext fun n => by
  obtain ⟨X, g⟩ := D.exists_good j s.edge n
  obtain ⟨q, d, e⟩ := s.dec n X
  simpa [pair_form, dotProduct, tab, co, Y, ← map_pair, X.eq, e] using congrArg X.π (g.proj d (d l) a)

theorem split (s' : D.Sol (!t) j Q') (cyc : ∀ v, pair d (bd r f v) = 0) (l) : pair d (D.Y f l - Q l - Q' l) = 0 := red_ext fun n => by
  obtain ⟨X, g⟩ := D.exists_good j s.edge n
  obtain ⟨q, a, e⟩ := s.dec n X
  obtain ⟨q', a', e'⟩ := s'.dec n X
  obtain ⟨v, k⟩ := g.exists_bd (sub_mem (a l).1 (t.not_not ▸ (a' l).2.1 : q' l ∈ _)) (by rw [sub_right_comm]; exact sub_mem (a' l).1 (a l).2.1)
  choose u hu using fun i => Ideal.Quotient.mk_surjective (X.π (v i))
  rw [← cyc u, map_pair, map_pair]; congr 1; ext g i
  simpa [Y, X.eq, e, e', bd_apply, Matrix.mulVec, dotProduct, hu] using congrArg X.π (congrFun₂ k g i)

theorem card {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → _} {m} (P : IsPivotMinor (tab Q) a m) :
    2 * Fintype.card σ = Module.finrank ℚ_[p] K * Fintype.card ι := by
  obtain ⟨k, g, rk⟩ := ((D.good j s.edge).and (D.par.rank j D.odd s.edge !t)).exists
  obtain ⟨X, cl⟩ := D.exists_close j s.edge 0 k
  obtain ⟨q, d, e⟩ := s.dec 0 X
  have ker (a) (h : f a ∈ nonunits A) : X.x.e a = 0 := (X.ker a).2 (by simpa using h)
  have un {b : X.x.R} (ne : b ≠ 0) : IsUnit b := by
    obtain ⟨m, a, h⟩ := (X.rat.frac b).exists
    rw [Ideal.mem_bot, sub_eq_zero] at h
    obtain ⟨n, c, k⟩ := s.edge.curve a (by_contra fun u => ne ((X.x.scale.unit.pow m).mul_right_eq_zero.1 (h.trans (ker a u)))) T D.par.mem
    replace k := ker _ k
    rw [map_sub, sub_eq_zero, map_mul, map_pow, ← h] at k
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (k ▸ X.x.scale.unit.pow n))
  have P' := IsPivotMinor.transfer (Q := tab Q) (g := .id A) P Function.injective_id (red 0) (P.unit.map _)
  rw [show (tab Q).map (red 0) = (tab q).map X.π from Matrix.ext fun _ _ => (e ..).symm] at P'
  have := X.inj.nontrivial
  rw [← (g _ cl).finrank d (P'.transfer X.inj (.id _) (un fun h => P'.unit.ne_zero ((X.π.map_det _).symm.trans ((congrArg X.π h).trans (map_zero _)))))]
  exact rk _ cl ⟨exists_pair_ne _, mul_comm, fun h => (un h).exists_right_inv⟩ ker _ fun _ => rfl

end Sol
end Data
end GeneratorProjection
end ArtinAllFields.EF.MC.CohomologyPosition
