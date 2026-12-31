import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.RetractData.CohomologyRetract
noncomputable section
namespace ArtinSoluble.L.PatchedFamilies.OrdinarySummand
open CategoryTheory ArtinGaloisProofs.CochainHomotopyLifting Filter

open Ideal.Quotient in
theorem exists_ultra {S : Type} [CommRing S] (I : ℕ → Ideal S) (I0 : Ideal S) (h0 : ∀ k, I0 ≤ I k)
    (hs : ∀ k, I (k + 1) ≤ I k) (hf : ∀ k, Finite (S ⧸ I k))
    (hL : ∀ a : ∀ k, S ⧸ I k, (∀ k, factor (hs k) (a (k + 1)) = a k) → ∃! x : S ⧸ I0, ∀ k, factor (h0 k) x = a k) :
    ∃ Λ : (∀ k, S ⧸ I k) →+* S ⧸ I0, ∀ a, Λ (fun k => factor (h0 k) a) = a := by
  have ge : ∀ m, ∀ᶠ k in hyperfilter ℕ, I k ≤ I m := fun m =>
    ((eventually_ge_atTop m).mono fun k h => antitone_nat_of_succ_le hs h).filter_mono Nat.hyperfilter_le_atTop
  have key : ∀ x : ∀ k, S ⧸ I k, ∃! a : S ⧸ I0,
      ∀ m, ∀ᶠ k in hyperfilter ℕ, ∀ h : I k ≤ I m, factor h (x k) = factor (h0 m) a := fun x => by
    have : ∀ m, ∃ b, ∀ᶠ k in hyperfilter ℕ, ∀ h : I k ≤ I m, factor h (x k) = b := fun m =>
      Ultrafilter.eventually_exists_iff.1 ((ge m).mono fun k h => ⟨factor h (x k), fun _ => rfl⟩)
    choose b hb using this
    obtain ⟨a, ha, hu⟩ := hL b fun m => by
      obtain ⟨k, h, h1, h2⟩ := ((ge (m + 1)).and ((hb m).and (hb (m + 1)))).exists
      rw [← h2 h, ← h1 (h.trans (hs m)), factor_comp_apply]
    refine ⟨a, fun m => ha m ▸ hb m, fun a' h' => hu a' fun m => ?_⟩
    obtain ⟨k, h, h1, h2⟩ := ((ge m).and ((hb m).and (h' m))).exists
    rw [← h2 h, h1 h]
  choose Λ h hu using key
  refine ⟨RingHom.mk' ⟨⟨Λ, (hu _ _ fun m => by simp).symm⟩, fun x y => (hu _ _ fun m => ?_).symm⟩
    fun x y => (hu _ _ fun m => ?_).symm, fun a => (hu _ _ fun m => by simp).symm⟩
  all_goals filter_upwards [h x m, h y m] with k h1 h2 hk; simp [h1 hk, h2 hk]

section ret
variable {R Ω Ω' : Type} [CommRing R] {P X Y : CochainComplex (ModuleCat.{0} R) ℕ}

def Ret (s : Ω → (P ⟶ P)) (t : Ω → (X ⟶ X)) (U : Ω' → (X ⟶ X)) : Prop :=
  ∃ (i : P ⟶ X) (r : X ⟶ P), Hq (i ≫ r) (𝟙 P) ∧ (∀ ω, Hq (s ω ≫ i) (i ≫ t ω)) ∧
    ∀ ω, ∃ u v, Hq (u ≫ v) (𝟙 P) ∧ Hq (v ≫ u) (𝟙 P) ∧ Hq (u ≫ i) (i ≫ U ω)

variable {s : Ω → (P ⟶ P)} {t : Ω → (X ⟶ X)} {U : Ω' → (X ⟶ X)}
theorem Ret.map {t' : Ω → (Y ⟶ Y)} {U' : Ω' → (Y ⟶ Y)} (h : Ret s t U) {a : X ⟶ Y} {b : Y ⟶ X} (hab : Hq (a ≫ b) (𝟙 X))
    (ht : ∀ ω, Hq (t ω ≫ a) (a ≫ t' ω)) (hU : ∀ ω, Hq (U ω ≫ a) (a ≫ U' ω)) : Ret s t' U' := by
  obtain ⟨i, r, h1, h2, h3⟩ := h
  have key : ∀ {x y z}, Hq (x ≫ i) (i ≫ y) → Hq (y ≫ a) (a ≫ z) → Hq (x ≫ i ≫ a) ((i ≫ a) ≫ z) := fun h h' => by
    have := h.whiskerR a
    simp only [Category.assoc] at this ⊢
    exact this.trans (h'.whiskerL i)
  refine ⟨i ≫ a, b ≫ r, Hq.trans (by simpa using (hab.whiskerL i).whiskerR r) h1, fun ω => key (h2 ω) (ht ω), fun ω => ?_⟩
  obtain ⟨u, v, e1, e2, e3⟩ := h3 ω
  exact ⟨u, v, e1, e2, key e3 (hU ω)⟩

theorem ret_conj {a : Y ⟶ X} {b : X ⟶ Y} (hab : Nonempty (Homotopy (a ≫ b) (𝟙 _)))
    (hba : Nonempty (Homotopy (b ≫ a) (𝟙 _))) : Ret s (fun ω => a ≫ t ω ≫ b) (fun ω => a ≫ U ω ≫ b) ↔ Ret s t U := by
  have h := Hq.of_homotopy hba.some
  have h1 : ∀ x : X ⟶ X, Hq ((a ≫ x ≫ b) ≫ a) (a ≫ x) := fun x => by simpa using h.whiskerL (a ≫ x)
  have h2 : ∀ x : X ⟶ X, Hq (x ≫ b) (b ≫ a ≫ x ≫ b) := fun x => by simpa using h.symm.whiskerR (x ≫ b)
  exact ⟨fun r => r.map (Hq.of_homotopy hab.some) (fun _ => h1 _) fun _ => h1 _,
    fun r => r.map h (fun _ => h2 _) fun _ => h2 _⟩
end ret

variable {A0 : Type} [CommRing A0] {A : ℕ → Type} [∀ k, CommRing (A k)]

structure Tow (φ : ∀ k, A0 →+* A k) where
  rk : ℕ → ℕ
  d0 : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A0
  dd0 : ∀ i, d0 (i + 1) * d0 i = 0
  d : ∀ k i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (A k)
  dd : ∀ k i, d k (i + 1) * d k i = 0
  red : ∀ k i a b, d k i a b = φ k (d0 i a b)

theorem exists_lin (Λ : (∀ k, A k) →+* A0) {r s : ℕ} (L : ∀ k, (Fin r → A k) →ₗ[A k] (Fin s → A k)) :
    ∃ L0 : (Fin r → A0) →ₗ[A0] (Fin s → A0), ∀ x : ∀ k, Fin r → A k,
      L0 (fun a => Λ fun k => x k a) = fun a => Λ fun k => L k (x k) a := by
  choose m hm using fun k => Matrix.toLin'.surjective (L k)
  refine ⟨Matrix.toLin' (.of fun a b => Λ fun k => m k a b), fun x => funext fun a => ?_⟩
  simp only [← hm, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, ← map_mul, ← map_sum]
  congr 1; ext k; simp

namespace Tow
variable {φ : ∀ k, A0 →+* A k} (P X Y : Tow φ) (Λ : (∀ k, A k) →+* A0)
def K (k : ℕ) := ArtinGalois.Fam.toCC P.rk (P.d k) (P.dd k)
def K0 := ArtinGalois.Fam.toCC P.rk P.d0 P.dd0
def lam (q : ℕ) : (∀ k, (P.K k).X q) →+ P.K0.X q :=
  .mk' (fun x (a : Fin (P.rk q)) => Λ fun k => x k a) fun x y => funext fun a => Λ.map_add (fun k => x k a) fun k => y k a
def down (k q : ℕ) (x : P.K0.X q) : (P.K k).X q := fun a : Fin (P.rk q) => φ k (x a)
variable {P X Y}
def Red (f : ∀ k, P.K k ⟶ X.K k) (f0 : P.K0 ⟶ X.K0) : Prop :=
  ∀ k q x, ev (f k) q (P.down k q x) = X.down k q (ev f0 q x)
def IsLim (f : ∀ k, P.K k ⟶ X.K k) (f0 : P.K0 ⟶ X.K0) : Prop :=
  ∀ q x, ev f0 q (P.lam Λ q x) = X.lam Λ q fun k => ev (f k) q (x k)

theorem lin {q q' : ℕ} (L : ∀ k, (P.K k).X q →ₗ[A k] (X.K k).X q') :
    ∃ L0 : P.K0.X q →ₗ[A0] X.K0.X q', ∀ x, L0 (P.lam Λ q x) = X.lam Λ q' fun k => L k (x k) := exists_lin Λ L

variable {Λ} {f g : ∀ k, P.K k ⟶ X.K k} {f0 g0 : P.K0 ⟶ X.K0}
theorem IsLim.id : IsLim Λ (fun k => 𝟙 (P.K k)) (𝟙 _) := fun _ _ => rfl
theorem IsLim.comp {g : ∀ k, X.K k ⟶ Y.K k} {g0} (hf : IsLim Λ f f0) (hg : IsLim Λ g g0) :
    IsLim Λ (fun k => f k ≫ g k) (f0 ≫ g0) := fun q x => by rw [ev_comp, hf, hg]; rfl

variable (hΛ : ∀ a, Λ (fun k => φ k a) = a)
include hΛ
theorem lam_down {q} (x : P.K0.X q) : P.lam Λ q (fun k => P.down k q x) = x := funext fun a => hΛ (x a)
theorem lam_surj {q} (x : P.K0.X q) : ∃ y, P.lam Λ q y = x := ⟨_, lam_down hΛ x⟩
theorem lam_d (q q' : ℕ) (x) :
    ArtinGaloisProofs.CochainHomotopyLifting.dd P.K0 q q' (P.lam Λ q x) = P.lam Λ q' fun k => ArtinGaloisProofs.CochainHomotopyLifting.dd (P.K k) q q' (x k) := by
  by_cases h : q + 1 = q'
  · subst h
    have e : ∀ {R : Type} [CommRing R] (d hd) (x), ArtinGaloisProofs.CochainHomotopyLifting.dd (ArtinGalois.Fam.toCC (R := R) P.rk d hd) q (q + 1) x =
        (d q).mulVec x := fun d hd x => by
      simp only [ArtinGaloisProofs.CochainHomotopyLifting.dd, ArtinGalois.Fam.toCC, CochainComplex.of_d]; rfl
    have key : ∀ (x : ∀ k, Fin (P.rk q) → A k) a,
        (P.d0 q).mulVec (fun a => Λ fun k => x k a) a = Λ fun k => (P.d k q).mulVec (x k) a := fun x a => by
      have : (fun k => (P.d k q).mulVec (x k) a) = ∑ b, (fun k => φ k (P.d0 q a b)) * fun k => x k b := by
        ext k; simp [Matrix.mulVec, dotProduct, P.red]
      rw [this]; simp only [map_sum, map_mul, hΛ]; rfl
    exact (e _ _ _).trans ((funext (key x)).trans (congrArg (P.lam Λ _) (funext fun k => (e _ _ (x k)).symm)))
  · simp only [ArtinGaloisProofs.CochainHomotopyLifting.dd, HomologicalComplex.shape (c := .up ℕ) _ q q' h]
    exact (map_zero _).symm

theorem exists_lim (f : ∀ k, P.K k ⟶ X.K k) : ∃ f0, IsLim Λ f f0 := by
  choose L hL using fun q => lin Λ fun k => ev (f k) q
  refine ⟨⟨fun q => ModuleCat.ofHom (L q), fun q q' _ => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩, hL⟩
  obtain ⟨x, rfl⟩ := lam_surj hΛ x
  change ArtinGaloisProofs.CochainHomotopyLifting.dd X.K0 q q' (L q _) = L q' (ArtinGaloisProofs.CochainHomotopyLifting.dd P.K0 q q' _)
  simp only [hL, lam_d hΛ, ev_d]

theorem Red.isLim (h : Red f f0) : IsLim Λ f f0 := by
  obtain ⟨f1, h1⟩ := exists_lim hΛ f
  have : ∀ q x, ev f1 q x = ev f0 q x := fun q x => by
    simpa only [h _ q x, lam_down hΛ] using h1 q fun k => P.down k q x
  exact fun q x => (this _ _).symm.trans (h1 q x)

theorem IsLim.hq (hf : IsLim Λ f f0) (hg : IsLim Λ g g0) (h : ∀ k, Hq (f k) (g k)) : Hq f0 g0 := by
  choose H hH using h
  choose L hL using fun q => lin Λ fun k => H k q
  refine ⟨L, fun q x => ?_⟩
  obtain ⟨x, rfl⟩ := lam_surj hΛ x
  have hn : ∀ y, nx L q (P.lam Λ (q + 1) y) = X.lam Λ q fun k => nx (H k) q (y k) := hL (q + 1)
  rw [hf, hg, hL, lam_d hΛ, lam_d hΛ, hn, ← map_sub, ← map_add]
  exact congrArg _ (funext fun k => hH k q (x k))

theorem ret_lim {Ω Ω' : Type} (P X : Tow φ) (s : Ω → ∀ k, P.K k ⟶ P.K k) (t : Ω → ∀ k, X.K k ⟶ X.K k)
    (U : Ω' → ∀ k, X.K k ⟶ X.K k) (s0 : Ω → (P.K0 ⟶ P.K0)) (t0 : Ω → (X.K0 ⟶ X.K0)) (U0 : Ω' → (X.K0 ⟶ X.K0))
    (hs : ∀ ω, Red (s ω) (s0 ω)) (ht : ∀ ω, Red (t ω) (t0 ω)) (hU : ∀ ω, Red (U ω) (U0 ω))
    (h : ∀ k, Ret (fun ω => s ω k) (fun ω => t ω k) fun ω => U ω k) : Ret s0 t0 U0 := by
  choose i r h1 h2 u v h3 h4 h5 using h
  obtain ⟨i0, hi⟩ := exists_lim hΛ i
  obtain ⟨r0, hr⟩ := exists_lim hΛ r
  refine ⟨i0, r0, (hi.comp hr).hq hΛ .id h1,
    fun ω => (((hs ω).isLim hΛ).comp hi).hq hΛ (hi.comp ((ht ω).isLim hΛ)) fun k => h2 k ω, fun ω => ?_⟩
  obtain ⟨u0, hu⟩ := exists_lim hΛ fun k => u k ω
  obtain ⟨v0, hv⟩ := exists_lim hΛ fun k => v k ω
  exact ⟨u0, v0, (hu.comp hv).hq hΛ .id fun k => h3 k ω, (hv.comp hu).hq hΛ .id fun k => h4 k ω,
    (hu.comp hi).hq hΛ (hi.comp ((hU ω).isLim hΛ)) fun k => h5 k ω⟩

end Tow
end ArtinSoluble.L.PatchedFamilies.OrdinarySummand
