import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LocalAbelianLifts
import Gln.ArtinConjecture.AllFields.GaloisPoints.Properties
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
namespace ArtinAllFields.Gal.Pres
open ArtinSoluble
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Frame F} {S : F.Lev} {R R' : Type} [CommRing R] [CommRing R']
  {P : GPt F n R} {𝔪 : Ideal R} {v : F.Prime} {s : Bool} {i k : Fin (n + 1)}

def wilds (F : Fld E) : Finset F.Prime := (wildLev F).primes
@[simp] theorem mem_wilds : v ∈ wilds F ↔ Wild v := mem_wildLev
def tames (S : F.Lev) : Finset F.Prime := S.primes.filter fun v => ¬ Wild v
theorem card_tames : (tames S).card = tamePrimeCount S.primes := rfl
theorem mem_tames (h : S.IsDeep) : v ∈ tames S ↔ Deep v ∧ v.place ∈ S := by
  rw [tames, Finset.mem_filter, S.mem_primes]
  exact ⟨fun a => ⟨(h _ a.1).resolve_left a.2, a.1⟩, fun a => ⟨a.2, a.1.not_wild⟩⟩
theorem card_primes (S : F.Lev) : S.primes.card = (wilds F).card + tamePrimeCount S.primes := by
  rw [← Finset.card_filter_add_card_filter_not (s := S.primes) Wild]
  congr 2; ext v; simpa using fun h : Wild v => h.mem S
theorem sum_wilds (F : Fld E) : ∑ v ∈ wilds F, v.place.locDeg F.G = 2 * F.d := by
  rw [← Finset.sum_fiberwise _ up]; simp only [wilds, sum_locDeg]; simp

def pos (n : ℕ) (s : Bool) : Finset (Fin (n + 1) × Fin (n + 1)) := {q | Out s q.1 q.2}
@[simp] theorem mem_pos {q} : q ∈ pos n s ↔ Out s q.1 q.2 := by simp [pos]
def du (n : ℕ) : ℕ := ∑ i : Fin (n + 1), i.1
theorem du_mul_two (n : ℕ) : du n * 2 = (n + 1) * n := by rw [du, Fin.sum_univ_eq_sum_range (·), Finset.sum_range_id_mul_two]; rfl
@[simp] theorem card_pos : (pos n s).card = du n := by
  rw [pos, Finset.card_filter]
  cases s
  · rw [Fintype.sum_prod_type_right]; simp [Out, du, Finset.filter_gt_eq_Iio]
  · rw [Fintype.sum_prod_type]; simp [Out, du, Finset.filter_gt_eq_Iio]
theorem out_cases (s : Bool) (i k : Fin (n + 1)) : Out s i k ∨ i = k ∨ Out (!s) i k := by cases s <;> simp [Out] <;> omega
theorem out_ne (h : Out s i k) : i ≠ k := by rintro rfl; simp [Out] at h
theorem out_not (h : Out (!s) i k) : ¬ Out s i k := by cases s <;> simp [Out] at h ⊢ <;> omega

theorem root_adm (α : Root F n) : Adm (up α.v) α.i α.k := by unfold Root.i Root.k Adm; split_ifs <;> simp
theorem root_out (α : Root F n) : Out (!up α.v) α.i α.k := by unfold Root.i Root.k Out; cases up α.v <;> simp

def OnRoot (P : GPt F n R) (α : Root F n) : Prop :=
  (∀ g ∈ Dec α.v, P.δ α.v α.i g = P.δ α.v α.k g) ∧ ∀ g ∈ Tors α.v, (P.loc α.v g).y α.i α.k = 0
theorem onRoot_map (f : R →+* R') (α : Root F n) : OnRoot (P.map f) α ↔ P.rootIdeal α ≤ RingHom.ker f := by
  rw [GPt.rootIdeal, Ideal.span_le, Set.union_subset_iff, Set.image_subset_iff, Set.image_subset_iff]
  simp [OnRoot, Set.subset_def, sub_eq_zero]

def Near (b : Frame F) (𝔪 : Ideal R) (P : GPt F n R) : Prop := ∀ c, P.coord c - (b.o n R).coord c ∈ 𝔪

theorem map_o (f : R →+* R') (c) : f ((b.o n R).coord c) = (b.o n R').coord c := by
  cases c <;> simp only [Frame.o, GPt.coord, Pi.one_apply, El.one_y, El.one_e, Matrix.one_apply, Matrix.of_apply, Pi.zero_apply, apply_ite f,
    map_one, map_zero]
theorem near_map (f : R →+* R') {I} : Near b I (P.map f) ↔ Near b (I.comap f) P := by simp [Near, map_o]
theorem Near.map (h : Near b 𝔪 P) (f : R →+* R') : Near b (𝔪.map f) (P.map f) := (near_map f).2 fun c => Ideal.le_comap_map (h c)
theorem Near.t (h : Near b 𝔪 P) (j) : P.t j ∈ 𝔪 := sub_zero (P.t j) ▸ h (.t j)
theorem Near.x (h : Near b 𝔪 P) (g) : P.x g - 1 ∈ el 𝔪 := ⟨fun i k => h (.y g i k), fun j => h (.e g j)⟩
theorem Near.hom (h : Near b 𝔪 P) (H : IsPt b S ℤ P) : IsHom P.t 𝔪 P.x := by
  refine ⟨H.one, H.mul, (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, h.x⟩
  simp only [El.ext_iff, ← Matrix.ext_iff, funext_iff, Filter.eventually_and, Filter.eventually_all]
  exact ⟨fun i k => (isCont_int_iff.1 (H.cont_y i k)).eventually_eq g, fun j => (isCont_int_iff.1 (H.cont_e j)).eventually_eq g⟩

structure Shape (S : F.Lev) (P : GPt F n R) : Prop where
  uni : ∀ v, IsUni (!up v) (P.k v)
  k_tame : ∀ v, ¬ Wild v → P.k v = 1
  η_zero : ∀ w, ¬ (Deep w ∧ w.place ∈ S) → P.η w = 0

theorem Shape.map (h : Shape S P) (f : R →+* R') : Shape S (P.map f) :=
  ⟨fun v => uni_map f (h.uni v), fun v a => by simp [h.k_tame v a], fun w a => by ext; simp [h.η_zero w a]⟩
theorem Shape.k_eq (h : Shape S P) (a : ¬ (Wild v ∧ Out (up v) i k)) : P.k v i k = (1 : Mat n R) i k := by
  obtain o | rfl | o := out_cases (up v) i k
  · rw [h.k_tame v fun w => a ⟨w, o⟩]
  · simp [(h.uni v).2]
  · simp [(h.uni v).1 i k o, out_ne o]

end ArtinAllFields.Gal.Pres
