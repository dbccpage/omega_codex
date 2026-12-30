import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.Specialization
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.FiniteLevelAndLimit
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.GaloisStableLevels
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisHeckeCommutation
section gen
variable {S : Type} [CommRing S] (Op : Ideal S → Prop) (rk : ℕ → ℕ)
  (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) S) (u v : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) S)

def Eqn (a : Ideal S) (h : ∀ i, Matrix (Fin (rk i)) (Fin (rk (i + 1))) (S ⧸ a)) : Prop :=
  ((u 0).map (Ideal.Quotient.mk a) - (v 0).map (Ideal.Quotient.mk a) = h 0 * (d 0).map (Ideal.Quotient.mk a)) ∧
  ∀ i, (u (i + 1)).map (Ideal.Quotient.mk a) - (v (i + 1)).map (Ideal.Quotient.mk a) =
    (d i).map (Ideal.Quotient.mk a) * h i + h (i + 1) * (d (i + 1)).map (Ideal.Quotient.mk a)

theorem eqn_factor {a b : Ideal S} (hab : a ≤ b) {h} (he : Eqn rk d u v a h) :
    Eqn rk d u v b (fun i => (h i).map (Ideal.Quotient.factor hab)) := by
  have e : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) S),
      (M.map (Ideal.Quotient.mk a)).map (Ideal.Quotient.factor hab) = M.map (Ideal.Quotient.mk b) := fun M => by
    ext; simp
  refine ⟨?_, fun i => ?_⟩
  · have h0 := congrArg (fun M => M.map (Ideal.Quotient.factor hab)) he.1
    simp only [Matrix.map_mul, Matrix.map_sub _ (map_sub _), e] at h0
    exact h0
  · have h1 := congrArg (fun M => M.map (Ideal.Quotient.factor hab)) (he.2 i)
    simp only [Matrix.map_mul, Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), e] at h1
    exact h1

def sys : {a : Ideal S // Op a} ⥤ Type where
  obj a := {h // Eqn rk d u v a.1 h}
  map f := TypeCat.ofHom fun h => ⟨_, eqn_factor rk d u v f.le h.2⟩
  map_id a := by
    ext h i j k
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (h.1 i j k)
    change Ideal.Quotient.factor (le_refl a.1) (h.1 i j k) = h.1 i j k
    rw [← hz]; rfl
  map_comp f g := by
    ext h i j k
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (h.1 i j k)
    change Ideal.Quotient.factor (f ≫ g).le (h.1 i j k) = Ideal.Quotient.factor g.le (Ideal.Quotient.factor f.le (h.1 i j k))
    rw [← hz]; rfl

theorem chainHomotopic_of_forall_quotient (hb : ∃ top, ∀ i, top < i → rk i = 0) (hfin : ∀ a, Op a → Finite (S ⧸ a))
    (hinf : ∀ a b, Op a → Op b → Op (a ⊓ b)) (htop : Op ⊤)
    (hc : ∀ x : ∀ a : {a : Ideal S // Op a}, S ⧸ a.1,
      (∀ a b : {a : Ideal S // Op a}, ∀ h : a.1 ≤ b.1, Ideal.Quotient.factor h (x a) = x b) →
        ∃! s : S, ∀ a : {a : Ideal S // Op a}, Ideal.Quotient.mk a.1 s = x a)
    (H : ∀ a, Op a → ArtinGalois.Fam.ChainHomotopic (fun i => (d i).map (Ideal.Quotient.mk a))
      (fun i => (u i).map (Ideal.Quotient.mk a)) (fun i => (v i).map (Ideal.Quotient.mk a))) :
    ArtinGalois.Fam.ChainHomotopic d u v := by
  obtain ⟨top, hb⟩ := hb
  haveI : Nonempty {a : Ideal S // Op a} := ⟨⟨⊤, htop⟩⟩
  haveI : IsDirected {a : Ideal S // Op a} (· ≥ ·) :=
    ⟨fun a b => ⟨⟨a.1 ⊓ b.1, hinf _ _ a.2 b.2⟩, show a.1 ⊓ b.1 ≤ a.1 from inf_le_left, show a.1 ⊓ b.1 ≤ b.1 from inf_le_right⟩⟩
  haveI : ∀ a, Finite ((sys Op rk d u v).obj a) := fun a => by
    haveI := hfin a.1 a.2
    refine Finite.of_injective (fun h (i : Fin (top + 1)) => h.1 i.val) fun h h' e => Subtype.ext (funext fun i => ?_)
    by_cases hi : i < top + 1
    · exact congrFun e ⟨i, hi⟩
    · ext j; have := hb i (by omega); have := j.2; omega
  haveI : ∀ a, Nonempty ((sys Op rk d u v).obj a) := fun a => by
    obtain ⟨h, h0, h1⟩ := H a.1 a.2
    exact ⟨⟨h, h0, h1⟩⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system (sys Op rk d u v)
  have hx : ∀ i j k, ∃! z : S, ∀ a : {a : Ideal S // Op a}, Ideal.Quotient.mk a.1 z = (s a).1 i j k := by
    intro i j k
    exact hc (fun a => (s a).1 i j k) fun a b hab =>
      congrArg (fun M : {h // Eqn rk d u v b.1 h} => M.1 i j k) (hs (homOfLE (show a ≤ b from hab)))
  choose z hz _ using hx
  let h : ∀ i, Matrix (Fin (rk i)) (Fin (rk (i + 1))) S := fun i => Matrix.of fun j k => z i j k
  have eh : ∀ a : {a : Ideal S // Op a}, ∀ i, (h i).map (Ideal.Quotient.mk a.1) = (s a).1 i :=
    fun a i => Matrix.ext fun j k => hz i j k a
  have sep : ∀ {m n : ℕ} (M N : Matrix (Fin m) (Fin n) S),
      (∀ a : {a : Ideal S // Op a}, M.map (Ideal.Quotient.mk a.1) = N.map (Ideal.Quotient.mk a.1)) → M = N :=
    fun M N e => Matrix.ext fun j k =>
      (hc (fun a => Ideal.Quotient.mk a.1 (N j k)) (fun a b hab => Ideal.Quotient.factor_mk hab _)).unique
        (fun a => congrFun (congrFun (e a) j) k) fun _ => rfl
  refine ⟨h, sep _ _ fun a => ?_, fun i => sep _ _ fun a => ?_⟩
  · rw [Matrix.map_mul, Matrix.map_sub _ (map_sub _), eh]; exact (s a).2.1
  · rw [Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, eh, eh]
    exact (s a).2.2 i

end gen

open ArtinGalois.Fam in
theorem lift_open {B : Base} {D : Datum B} {c : Coef B} (h51 : IwasawaCompleteForOpenIdeals) (hfin : OpenFin) (n : ℕ) (rk : ℕ → ℕ)
    (hb : ∃ top, ∀ i, top < i → rk i = 0)
    (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n)) (u v : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n))
    (H : ∀ 𝔞 : Ideal (LevelWeightDiamondAlgebra D c n), IsOpenLevelIdeal n 𝔞 → ChainHomotopic (fun i => (d i).map (Ideal.Quotient.mk 𝔞))
      (fun i => (u i).map (Ideal.Quotient.mk 𝔞)) (fun i => (v i).map (Ideal.Quotient.mk 𝔞))) :
    ChainHomotopic d u v := by
  refine chainHomotopic_of_forall_quotient (IsOpenLevelIdeal n) rk d u v hb (fun a ha => (hfin B D c n a ha).2) ?_ ?_ (h51 B D c n) H
  · rintro a b ⟨⟨k, hk⟩, l, hl⟩ ⟨⟨k', hk'⟩, l', hl'⟩
    exact ⟨⟨k + k', by rw [pow_add]; exact ⟨a.mul_mem_right _ hk, b.mul_mem_left _ hk'⟩⟩,
      l + l', le_inf ((Ideal.pow_le_pow_right (Nat.le_add_right l l')).trans hl)
        ((Ideal.pow_le_pow_right (Nat.le_add_left l' l)).trans hl')⟩
  · exact ⟨⟨0, Submodule.mem_top⟩, 0, le_top⟩

end ArtinGaloisProofs.GaloisHeckeCommutation
