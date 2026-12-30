import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.BernsteinRelations
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.KoszulPermutation.KoszulRescaling
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.KoszulPermutation.PermutationGluing
noncomputable section
open scoped Classical Polynomial TensorProduct
namespace ArtinAllFields.EF.An.Places
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory _root_.ArtinAllFields.Cx Sh
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] (V : Places p K) (𝒱 : Weight N) (k : V.ι → ℤ) (e : ℕ)

def _root_.ArtinAllFields.EF.An.IsIsogenyHomotopyEquivUpTo {R G : Type} [CommRing R] [Group G] (u : ℕ) {A B : RepCochainComplex R G} (f : A ⟶ B) : Prop :=
  ∃ g, Nonempty (Homotopy (f ≫ g) (u • 𝟙 _)) ∧ Nonempty (Homotopy (g ≫ f) (u • 𝟙 _))

theorem _root_.ArtinAllFields.EF.An.IsIsogenyHomotopyEquivUpTo.qIsog_comp {R G : Type} [CommRing R] [Group G] {u : ℕ} {v : R} {A B D : RepCochainComplex R G} {f : A ⟶ B} {g : B ⟶ D}
    (h : IsIsogenyHomotopyEquivUpTo u f) (k : IsIsogenyQuasiIsoUpToScalar v g) : IsIsogenyQuasiIsoUpToScalar (u ^ 2 * v) (f ≫ g) := by
  intro i x y hx hy
  obtain ⟨f', ⟨s⟩, ⟨t⟩⟩ := h
  have cf : ∀ (i j : ℤ) (z : A.X i), (f.f j).hom ((A.d i j).hom z) = (B.d i j).hom ((f.f i).hom z) :=
    fun i j z => (congrArg (fun φ => φ.hom z) (f.comm i j)).symm
  have cf' : ∀ (i j : ℤ) (z : B.X i), (f'.f j).hom ((B.d i j).hom z) = (A.d i j).hom ((f'.f i).hom z) :=
    fun i j z => (congrArg (fun φ => φ.hom z) (f'.comm i j)).symm
  have cg : ∀ (i j : ℤ) (z : B.X i), (g.f j).hom ((B.d i j).hom z) = (D.d i j).hom ((g.f i).hom z) :=
    fun i j z => (congrArg (fun φ => φ.hom z) (g.comm i j)).symm
  have dd : ∀ (i j l : ℤ) (z : A.X i), (A.d j l).hom ((A.d i j).hom z) = 0 :=
    fun i j l z => congrArg (fun φ => φ.hom z) (A.d_comp_d i j l)
  have hc : ∀ {E : RepCochainComplex R G} {φ : E ⟶ E} (s : Homotopy φ (u • 𝟙 E)) (l m n : ℤ), l + 1 = m → m + 1 = n → ∀ z : E.X m,
      (φ.f m).hom z = (s.hom n m).hom ((E.d m n).hom z) + (E.d l m).hom ((s.hom m l).hom z) + (u : R) • z := by
    intro E φ s l m n hl hn z
    have := congrArg (fun φ => φ.hom z) (s.comm m)
    rw [dNext_eq s.hom (show (ComplexShape.up ℤ).Rel m n from hn),
      prevD_eq s.hom (show (ComplexShape.up ℤ).Rel l m from hl)] at this
    rw [Nat.cast_smul_eq_nsmul]; exact this
  have s1 : (f'.f (i + 1)).hom ((f.f (i + 1)).hom x) = (A.d i (i + 1)).hom ((s.hom (i + 1) i).hom x) + (u : R) • x := by
    have := hc s i (i + 1) (i + 1 + 1) rfl rfl x
    simpa [hx] using this
  have hfx : (B.d _ (i + 1 + 1)).hom ((f.f (i + 1)).hom x) = 0 := by rw [← cf, hx, map_zero]
  have t1 : (f.f (i + 1)).hom ((f'.f (i + 1)).hom ((f.f (i + 1)).hom x)) =
      (B.d i (i + 1)).hom ((t.hom (i + 1) i).hom ((f.f (i + 1)).hom x)) + (u : R) • (f.f (i + 1)).hom x := by
    have := hc t i (i + 1) (i + 1 + 1) rfl rfl ((f.f (i + 1)).hom x)
    simpa [hfx] using this
  obtain ⟨a, b, ha, hb⟩ := k i ((f.f (i + 1)).hom x) y hfx (by simpa using hy)
  set c := (t.hom (i + 1) i).hom ((f.f (i + 1)).hom x) - (f.f i).hom ((s.hom (i + 1) i).hom x) with hc'
  have hdc : (B.d i (i + 1)).hom c = 0 := by
    rw [s1, map_add, map_smul, cf] at t1
    rw [hc', map_sub, add_right_cancel t1, sub_self]
  have tc : (f.f i).hom ((f'.f i).hom c) = (B.d (i - 1) i).hom ((t.hom i (i - 1)).hom c) + (u : R) • c := by
    have := hc t (i - 1) i (i + 1) (sub_add_cancel i 1) rfl c
    simpa [hdc] using this
  have ta : (f.f i).hom ((f'.f i).hom a) = v • (t.hom (i + 1) i).hom ((f.f (i + 1)).hom x) +
      (B.d (i - 1) i).hom ((t.hom i (i - 1)).hom a) + (u : R) • a := by
    have := hc t (i - 1) i (i + 1) (sub_add_cancel i 1) rfl a
    simpa [← ha] using this
  refine ⟨(u : R) • ((f'.f i).hom a - v • (s.hom (i + 1) i).hom x) - v • (f'.f i).hom c,
    (u : R) ^ 2 • b - (g.f (i - 1)).hom ((u : R) • (t.hom i (i - 1)).hom a - v • (t.hom i (i - 1)).hom c), ?_, ?_⟩
  · simp only [map_sub, map_smul, ← cf', ← ha, hdc, map_zero, s1]
    module
  · have e : (f.f i).hom ((u : R) • ((f'.f i).hom a - v • (s.hom (i + 1) i).hom x) - v • (f'.f i).hom c) =
        (u : R) ^ 2 • a + (B.d (i - 1) i).hom ((u : R) • (t.hom i (i - 1)).hom a - v • (t.hom i (i - 1)).hom c) := by
      simp only [map_sub, map_smul, ta, tc]
      rw [hc']
      simp only [map_sub]
      module
    show _ = (g.f i).hom ((f.f i).hom _) + _
    rw [e, map_add, map_smul, cg, mul_smul, hb]
    simp only [map_sub, map_smul]
    module

theorem perm (b : ℕ) : ∃ c : ℕ, ∀ (R : Type) [CommRing R], IsNilpotent (p : R) → ∀ (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (x : V.ι → Fin N → R),
    (∀ u i, x u i ∣ p ^ b) → (∀ u i i', i ≠ i' → V.q u * x u i - x u i' ∣ p ^ b) → ∀ π : V.ι → Equiv.Perm (Fin N),
    ∃ f : V.test (V.alg 𝒱 k j) e (fun u => x u ∘ π u) ⟶ V.test (V.alg 𝒱 k j) e x, IsIsogenyHomotopyEquivUpTo (p ^ c) f := by
  obtain ⟨c, hc⟩ := ArtinAllFieldsProofs.KoszulPermutation.PermJoinCore.perm_core V 𝒱 k e b
  exact ⟨c, fun R _ nil j x hx hq π => let ⟨f, g, h1, h2⟩ := hc R nil j x hx hq π; ⟨f, g, h1, h2⟩⟩

theorem rescale (b : ℕ) : ∃ c : ℕ, ∀ (R : Type) [CommRing R] (M : ∀ u, LocalMonoidModule N R (V.𝒦 u)), V.Good M → ∀ x,
    ∃ f : V.test M (e + b) (p ^ b • x) ⟶ V.test M e x, IsIsogenyHomotopyEquivUpTo (p ^ c) f := by
  refine ⟨∑ a : V.ι × Fin N, b * (N - a.2), fun R _ M h x => ?_⟩
  let c : V.ι × Fin N → R := fun a => (p : R) ^ (b * (N - a.2))
  have hop (a) : V.op M (e + b) (p ^ b • x) a = c a • V.op M e x a := by
    have hn : p ^ ((e + b) * (N - a.2)) * V.q a.1 ^ (N - a.2).choose 2 =
        p ^ (b * (N - a.2)) * (p ^ (e * (N - a.2)) * V.q a.1 ^ (N - a.2).choose 2) := by ring
    have hp : ∏ i ∈ Finset.Ici a.2, (p ^ b • x) a.1 i = c a * ∏ i ∈ Finset.Ici a.2, x a.1 i := by
      simp [c, nsmul_eq_mul, Finset.prod_mul_distrib, pow_mul]
    rw [op, op, hn, hp, mul_smul (p ^ (b * (N - a.2))), mul_smul (c a) (∏ i ∈ Finset.Ici a.2, x a.1 i), smul_sub,
      ← Nat.cast_smul_eq_nsmul R (p ^ (b * (N - a.2))), Nat.cast_pow]
  have hmap {W : Rep.{0} R (GA K N)} (r : R) (S : W ⟶ W) : one.map (r • S) = r • one.map S :=
    HomologicalComplex.from_single_hom_ext (by
      rw [HomologicalComplex.smul_f_apply, HomologicalComplex.single_map_f_self, HomologicalComplex.single_map_f_self,
        Linear.smul_comp, Linear.comp_smul])
  have hops : V.ops M (e + b) (p ^ b • x) = ArtinAllFieldsProofs.KoszulPermutation.kosSmul (V.ops M e x) c :=
    congrArg (Kos.of (one.obj (V.ind M))) (funext fun a => by rw [hop, hmap, h.ops_U]; rfl)
  obtain ⟨f, g, hfg, hgf⟩ := ArtinAllFieldsProofs.KoszulPermutation.kos_smul_isog (V.ops M e x) c
  rw [test, test, hops]
  have hc : ∀ A : RepCochainComplex R (GA K N), (∏ a, c a) • 𝟙 A = (p ^ ∑ a : V.ι × Fin N, b * (N - a.2)) • 𝟙 A := fun A => by
    rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, Finset.prod_pow_eq_pow_sum]
  exact ⟨f, g, ⟨.ofEq (hfg.trans (hc _))⟩, ⟨.ofEq (hgf.trans (hc _))⟩⟩

end ArtinAllFields.EF.An.Places
