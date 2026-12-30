import Gln.ArtinConjecture.AllFields.CharacterSpaces.Lowering
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Chart
noncomputable section
namespace ArtinAllFields.EF.Sh.PatchedCrossing
open ArtinSoluble Fld.Lev Common
variable {p N m : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O A R : Type} [CommRing O] [CommRing A] [CommRing R] {J : ℕ → Bool} {K : Ideal R}

def fam (x : Pt O (S.Tor N) R) (J : ℕ → Bool) : Ideal R := (S.famIdeal O fun _ => {i : Fin N | J i}).map x

abbrev edge (x : Pt O (S.Tor N) R) (m : ℕ) : Ideal R := fam x (m < ·)

theorem fam_map (y : Pt O (S.Tor N) A) (g : A →+* R) (J) : fam (y.map g) J = (fam y J).map g := (Ideal.map_map y g).symm

theorem fam_le {x : Pt O (S.Tor N) R} : fam x J ≤ K ↔ ∀ a ∈ S.U, Ideal.Quotient.mk K (x.chr fun i => if J i then a else 1) = 1 := by
  rw [fam, famIdeal, Pt.map_augIdeal, Ideal.span_le, Set.image_image, Set.image_subset_iff]
  simp only [torusElementOfFamily_const, Ideal.Quotient.mk_eq_one_iff_sub_mem, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

variable {x : Pt O (S.Tor (N + 1)) R}

theorem fam_trunc (u : (S.GlobalCharacterIdeal O (Fin.last N)).map x ≤ K) : fam (x.pull (S.trunc N)) J ≤ K ↔ fam x J ≤ K := by
  simp only [fam_le]
  refine forall₂_congr fun a m => ?_
  have := (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (Sheet.map_globalCharacterIdeal_le_iff.1 u a m)
  rw [← trunc_mul_emb (S := S) fun i : Fin (N + 1) => if J i then a else 1]
  cases h : J N <;> simp [h, this]

theorem edge_last (x : Pt O (S.Tor (N + 2)) R) : edge x N = (S.GlobalCharacterIdeal O (Fin.last _)).map x := eq_of_forall_ge_iff fun K => by
  have (a : S.H) : (fun i : Fin (N + 2) => if decide (N < i) then a else 1) = S.emb (Fin.last _) a := funext fun i => by
    induction i using Fin.lastCases with
    | last => simp [emb_eq]
    | cast i => simp [emb_eq, i.is_le.not_gt]
  simp only [fam_le, Sheet.map_globalCharacterIdeal_le_iff, Ideal.Quotient.mk_eq_one_iff_sub_mem, this]

theorem proper_iff : ({i | J i} : Finset (Fin (N + 1))) ≠ ∅ ∧ ({i | J i} : Finset (Fin (N + 1))) ≠ .univ ↔ ¬ ∀ i ≤ N, J i = J 0 := by
  simp only [Ne, Finset.eq_univ_iff_forall, Finset.eq_empty_iff_forall_notMem, Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_iff, Nat.lt_succ_iff]
  cases h : J 0 <;> grind

theorem bdry_iff [P : K.IsPrime] : ¬ (S.bdry O _).map x ≤ K ↔ ∀ J, fam x J ≤ K → ∀ i ≤ N, J i = J 0 := by
  rw [Ideal.map_le_iff_le_comap, bdry, (P.comap x).prod_le]
  refine ⟨fun h J l => not_not.1 fun n => h ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, proper_iff.2 n⟩, Ideal.le_comap_of_map_le l⟩, fun h ⟨I, m, l⟩ => ?_⟩
  obtain ⟨J, rfl⟩ : ∃ J : ℕ → Bool, I = ({i | J i} : Finset (Fin (N + 1))) := ⟨fun i => Fin.ofNat _ i ∈ I, by ext; simp⟩
  exact proper_iff.1 (Finset.mem_filter.1 m).2 (h J (Ideal.map_le_of_le_comap l))

theorem const_last {x : Pt O (S.Tor (N + 2)) R} (c : fam x (fun _ => true) ≤ K) (n : ¬ edge x N ≤ K) (h : fam x J ≤ K) (e : ∀ i ≤ N, J i = J 0) :
    ∀ i ≤ N + 1, J i = J 0 := by
  suffices J (N + 1) = J 0 by grind
  refine not_not.1 fun ne => n (fam_le.2 fun a m => ?_)
  replace c := fam_le.1 c a m
  replace h := fam_le.1 h a m
  cases z : J 0
  · have (i : Fin (N + 2)) : J i = decide (N < i) := by have := e i; grind
    simpa only [this] using h
  · have (i : Fin (N + 2)) : J i = !decide (N < i) := by have := e i; grind
    refine (mul_one _).symm.trans (.trans ?_ c)
    rw [← h, ← map_mul, ← Units.val_mul, ← map_mul]
    refine congrArg (fun t => Ideal.Quotient.mk K (x.chr t)) (funext fun i => ?_)
    simp only [Pi.mul_apply, this]
    cases decide (N < i) <;> simp

def Flag (x : Pt O (S.Tor (N + 1)) R) (m : ℕ) (𝔮 : ℕ → Ideal R) : Prop := ∀ k, m < k → k ≤ N → (p : R) ∉ 𝔮 k ∧
  (∀ j < N, j = m ∨ k ≤ j → edge x j ≤ 𝔮 k) ∧ ∀ J, fam x J ≤ 𝔮 k → ∀ j < k, j ≠ m → J (j + 1) = J j

theorem flag_map {y : Pt O (S.Tor (N + 1)) A} {g : A →+* R} {𝔮} : Flag (y.map g) m 𝔮 ↔ Flag y m fun k => (𝔮 k).comap g := by
  simp only [Flag, edge, fam_map, Ideal.map_le_iff_le_comap, Ideal.mem_comap, map_natCast]

theorem Flag.trunc {x : Pt O (S.Tor (N + 2)) R} {𝔮} (h : Flag x m 𝔮) : Flag (x.pull (S.trunc _)) m 𝔮 := fun k l le => by
  obtain ⟨a, b, c⟩ := h k l (by omega)
  simp only [edge, fam_trunc (edge_last x ▸ b N N.lt_succ_self (.inr le))]
  exact ⟨a, fun j l => b j (by omega), c⟩

end ArtinAllFields.EF.Sh.PatchedCrossing
