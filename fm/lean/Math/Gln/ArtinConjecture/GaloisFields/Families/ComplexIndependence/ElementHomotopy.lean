import Mathlib
set_option autoImplicit false
open CategoryTheory
namespace ArtinGaloisProofs.CochainHomotopyLifting
variable {R : Type} [CommRing R] {P Q X Y : CochainComplex (ModuleCat.{0} R) ℕ}

abbrev ev (φ : P ⟶ Q) (j : ℕ) : P.X j →ₗ[R] Q.X j := (φ.f j).hom
abbrev dd (P : CochainComplex (ModuleCat.{0} R) ℕ) (i j : ℕ) : P.X i →ₗ[R] P.X j := (P.d i j).hom

abbrev nx (h : ∀ j, P.X j →ₗ[R] Q.X (j - 1)) (j : ℕ) : P.X (j + 1) →ₗ[R] Q.X j := h (j + 1)

def Hq (φ ψ : P ⟶ Q) : Prop := ∃ h : ∀ j, P.X j →ₗ[R] Q.X (j - 1),
  ∀ j x, ev φ j x - ev ψ j x = dd Q (j - 1) j (h j x) + nx h j (dd P j (j + 1) x)

theorem ev_d (φ : P ⟶ Q) (i j : ℕ) (x : P.X i) : dd Q i j (ev φ i x) = ev φ j (dd P i j x) := by
  exact congrArg (fun u => u.hom x) (φ.comm i j)

theorem d_sq (P : CochainComplex (ModuleCat.{0} R) ℕ) (i j k : ℕ) (x : P.X i) : dd P j k (dd P i j x) = 0 := by
  exact congrArg (fun u => u.hom x) (P.d_comp_d i j k)

theorem d_self (P : CochainComplex (ModuleCat.{0} R) ℕ) (x : P.X 0) : dd P 0 0 x = 0 := by
  simp [dd]

theorem ev_comp (φ : P ⟶ Q) (ψ : Q ⟶ X) (j : ℕ) (x : P.X j) : ev (φ ≫ ψ) j x = ev ψ j (ev φ j x) := rfl

theorem Hq.rfl' (φ : P ⟶ Q) : Hq φ φ := ⟨fun _ => 0, by intros; simp⟩

theorem Hq.symm {φ ψ : P ⟶ Q} : Hq φ ψ → Hq ψ φ := by
  rintro ⟨h, e⟩
  refine ⟨fun j => -h j, fun j x => ?_⟩
  have := e j x
  simp only [LinearMap.neg_apply, map_neg]
  rw [← neg_sub, this]
  abel

theorem Hq.trans {φ ψ χ : P ⟶ Q} : Hq φ ψ → Hq ψ χ → Hq φ χ := by
  rintro ⟨h, e⟩ ⟨k, e'⟩
  refine ⟨fun j => h j + k j, fun j x => ?_⟩
  simp only [LinearMap.add_apply, map_add]
  rw [← sub_add_sub_cancel _ (ev ψ j x), e, e']
  abel

theorem Hq.whiskerL (a : X ⟶ P) {φ ψ : P ⟶ Q} : Hq φ ψ → Hq (a ≫ φ) (a ≫ ψ) := by
  rintro ⟨h, e⟩
  refine ⟨fun j => h j ∘ₗ ev a j, fun j x => ?_⟩
  simp only [ev_comp, LinearMap.comp_apply, e, ev_d]

theorem Hq.whiskerR {φ ψ : P ⟶ Q} (b : Q ⟶ X) : Hq φ ψ → Hq (φ ≫ b) (ψ ≫ b) := by
  rintro ⟨h, e⟩
  refine ⟨fun j => ev b (j - 1) ∘ₗ h j, fun j x => ?_⟩
  simp only [ev_comp, LinearMap.comp_apply, ← map_sub, e, map_add, ev_d, nx]
  rfl

theorem exists_lift_of_forall_mem_range {M N L : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
    [Module.Projective R M] (g : M →ₗ[R] N) (u : L →ₗ[R] N) (h : ∀ x, ∃ y, u y = g x) :
    ∃ v : M →ₗ[R] L, ∀ x, u (v x) = g x := by
  obtain ⟨v, hv⟩ := Module.projective_lifting_property u.rangeRestrict
    (g.codRestrict (LinearMap.range u) fun x => LinearMap.mem_range.2 (h x)) u.surjective_rangeRestrict
  exact ⟨v, fun x => congrArg Subtype.val (LinearMap.congr_fun hv x)⟩

def InjectiveOnCohomology (f : P ⟶ X) : Prop := ∀ i z, dd P i (i + 1) z = 0 → (∃ y, dd X (i - 1) i y = ev f i z) →
  ∃ q, dd P (i - 1) i q = z

def CohomologyImageContained (f : P ⟶ X) (e : X ⟶ X) (m : ℕ) : Prop := ∀ i, i ≤ m → ∀ x, dd X i (i + 1) x = 0 →
  ∃ z y, dd P i (i + 1) z = 0 ∧ ev e i x = ev f i z + dd X (i - 1) i y

def pw (e : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | r + 1 => pw e r ≫ e

theorem elementwiseHomotopic_pow_comm {f : P ⟶ X} {a : P ⟶ P} {e : X ⟶ X} (h : Hq (a ≫ f) (f ≫ e)) :
    ∀ r, Hq (pw a r ≫ f) (f ≫ pw e r)
  | 0 => by simpa [pw] using Hq.rfl' f
  | r + 1 => by
      have h1 : Hq ((pw a r ≫ a) ≫ f) ((pw a r ≫ f) ≫ e) := by simpa using h.whiskerL (pw a r)
      have h2 := (elementwiseHomotopic_pow_comm h r).whiskerR e
      simpa [pw] using h1.trans h2

variable {f : P ⟶ X} {a : P ⟶ P} {e : X ⟶ X} {m : ℕ}

theorem exists_lift (hae : Hq (a ≫ f) (f ≫ e)) (hinj : InjectiveOnCohomology f) (himg : CohomologyImageContained f e m)
    (hP : ∀ j, Module.Projective R (Q.X j)) (hb : ∀ j, m < j → ∀ x : Q.X j, x = 0) (φ : Q ⟶ X) :
    ∃ (g : Q ⟶ P) (r : ℕ), Hq (φ ≫ pw e r) (g ≫ f) := by
  obtain ⟨H, hH⟩ := hae
  have main : ∀ t, t ≤ m + 1 → ∃ (r : ℕ) (g : ∀ j, Q.X j →ₗ[R] P.X j) (s : ∀ j, Q.X j →ₗ[R] X.X (j - 1)),
      ∀ j, m + 1 - t ≤ j → (∀ x, dd P j (j + 1) (g j x) = g (j + 1) (dd Q j (j + 1) x)) ∧
        ∀ x, ev (pw e r) j (ev φ j x) - ev f j (g j x) = dd X (j - 1) j (s j x) + nx s j (dd Q j (j + 1) x) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨0, fun _ => 0, fun _ => 0, fun j hj => ⟨fun x => by simp, fun x => ?_⟩⟩
      simp [hb j (by omega) x]
    | succ t ih =>
      intro ht
      obtain ⟨r, g, s, hgs⟩ := ih (by omega)
      set k := m + 1 - (t + 1) with hk
      have hk1 : m + 1 - t = k + 1 := by omega
      rw [hk1] at hgs
      have := hP k
      obtain ⟨hc, he⟩ := hgs (k + 1) le_rfl
      set u : Q.X k →ₗ[R] P.X (k + 1) := dd P k (k + 1) ∘ₗ g k - g (k + 1) ∘ₗ dd Q k (k + 1) with hu
      set v : Q.X k →ₗ[R] X.X k :=
        ev (pw e r) k ∘ₗ ev φ k - ev f k ∘ₗ g k - dd X (k - 1) k ∘ₗ s k - nx s k ∘ₗ dd Q k (k + 1) with hv
      have hdu : ∀ x, dd P (k + 1) (k + 1 + 1) (u x) = 0 := by
        intro x
        simp [u, d_sq, hc]
      have hdv : ∀ x, dd X k (k + 1) (v x) + ev f (k + 1) (u x) = 0 := by
        intro x
        have h0 := he (dd Q k (k + 1) x)
        simp only [d_sq, map_zero, add_zero] at h0
        simp only [u, v, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, d_sq, sub_zero, ev_d] at h0 ⊢
        have h1 : ev (pw e r) (k + 1) (ev φ (k + 1) (dd Q k (k + 1) x)) - ev f (k + 1) (g (k + 1) (dd Q k (k + 1) x))
            = dd X k (k + 1) (nx s k (dd Q k (k + 1) x)) := h0
        clear h0; rename' h1 => h0
        linear_combination (norm := abel) h0
      have hq : ∀ x, ∃ q, dd P k (k + 1) q = u x := fun x => hinj (k + 1) _ (hdu x)
        ⟨-(v x), (map_neg (dd X k (k + 1)) (v x)).trans (neg_eq_of_add_eq_zero_right (hdv x))⟩
      obtain ⟨q, hq⟩ := exists_lift_of_forall_mem_range u (dd P k (k + 1)) hq
      have hcyc : ∀ x, dd X k (k + 1) (v x + ev f k (q x)) = 0 := by
        intro x
        rw [map_add, ev_d, hq, hdv]
      let σ : (↥(LinearMap.ker (dd P k (k + 1))) × X.X (k - 1)) →ₗ[R] X.X k :=
        LinearMap.coprod (ev f k ∘ₗ (LinearMap.ker (dd P k (k + 1))).subtype) (dd X (k - 1) k)
      obtain ⟨zy, hzy⟩ := exists_lift_of_forall_mem_range (ev e k ∘ₗ (v + ev f k ∘ₗ q)) σ fun x => by
        obtain ⟨z, y, hz, h⟩ := himg k (by omega) _ (hcyc x)
        exact ⟨(⟨z, hz⟩, y), h.symm⟩
      let z : Q.X k →ₗ[R] P.X k := (LinearMap.ker (dd P k (k + 1))).subtype ∘ₗ LinearMap.fst R _ _ ∘ₗ zy
      let y : Q.X k →ₗ[R] X.X (k - 1) := LinearMap.snd R _ _ ∘ₗ zy
      have hz : ∀ x, dd P k (k + 1) (z x) = 0 := fun x => (zy x).1.2
      have hzy' : ∀ x, ev e k (v x + ev f k (q x)) = ev f k (z x) + dd X (k - 1) k (y x) := fun x => (hzy x).symm
      refine ⟨r + 1, Function.update (fun j => ev a j ∘ₗ g j) k (ev a k ∘ₗ g k + z - ev a k ∘ₗ q),
        Function.update (fun j => ev e (j - 1) ∘ₗ s j - H j ∘ₗ g j) k
          (ev e (k - 1) ∘ₗ s k - H k ∘ₗ g k + y + H k ∘ₗ q), fun j hj => ?_⟩
      have hnext : j + 1 ≠ k := by omega
      have pwev : ∀ x, ev (pw e (r + 1)) j x = ev e j (ev (pw e r) j x) := fun _ => rfl
      have hHe : ∀ w, ev f j (ev a j w) - ev e j (ev f j w) = dd X (j - 1) j (H j w) + nx H j (dd P j (j + 1) w) :=
        hH j
      rcases eq_or_lt_of_le hj with hjk | hjk
      · subst hjk
        refine ⟨fun x => ?_, fun x => ?_⟩
        · simp only [Function.update_self, Function.update_of_ne hnext, LinearMap.sub_apply, LinearMap.add_apply,
            LinearMap.comp_apply, map_sub, map_add, ev_d, hz, add_zero, hq]
          simp [u]
        · have h1 := hzy' x
          have h2 := hHe (g k x)
          have h3 := hHe (q x)
          simp only [Function.update_self, Function.update_of_ne hnext, LinearMap.sub_apply, LinearMap.add_apply,
            LinearMap.comp_apply, map_sub, map_add, pwev, hq] at h1 h2 h3 ⊢
          simp only [v, u, LinearMap.sub_apply, LinearMap.comp_apply, map_sub] at h1 h3
          rw [← ev_d e (k - 1) k] at h1
          have hn1 : ev e (k + 1 - 1) (s (k + 1) (dd Q k (k + 1) x)) =
              ev e k (nx s k (dd Q k (k + 1) x)) := rfl
          linear_combination (norm := abel) h1 - h2 + h3 - hn1
      · obtain ⟨h1, h2⟩ := hgs j (by omega)
        refine ⟨fun x => ?_, fun x => ?_⟩
        · simp only [Function.update_of_ne hnext, Function.update_of_ne (Nat.ne_of_gt hjk), LinearMap.comp_apply,
            ev_d, h1]
        · have h3 := congrArg (ev e j) (h2 x)
          have h4 := hHe (g j x)
          simp only [Function.update_of_ne hnext, Function.update_of_ne (Nat.ne_of_gt hjk), LinearMap.sub_apply,
            LinearMap.comp_apply, map_sub, map_add, pwev, h1] at h3 h4 ⊢
          rw [← ev_d e (j - 1) j] at h3
          have hn1 : ev e (j + 1 - 1) (s (j + 1) (dd Q j (j + 1) x)) =
              ev e j (nx s j (dd Q j (j + 1) x)) := rfl
          linear_combination (norm := abel) h3 - h4 - hn1
  obtain ⟨r, g, s, h⟩ := main (m + 1) le_rfl
  simp only [Nat.sub_self, Nat.zero_le, forall_true_left] at h
  refine ⟨{ f := fun j => ModuleCat.ofHom (g j), comm' := ?_ }, r, s, fun j x => (h j).2 x⟩
  rintro i _ rfl
  ext x
  exact (h i).1 x

def nullMap (h : ∀ j, P.X j →ₗ[R] Q.X (j - 1)) : P ⟶ Q where
  f j := ModuleCat.ofHom (dd Q (j - 1) j ∘ₗ h j + nx h j ∘ₗ dd P j (j + 1))
  comm' := by
    rintro i _ rfl
    ext x
    change dd Q i (i + 1) (dd Q (i - 1) i (h i x) + nx h i (dd P i (i + 1) x)) =
      dd Q (i + 1 - 1) (i + 1) (h (i + 1) (dd P i (i + 1) x)) + nx h (i + 1) (dd P (i + 1) (i + 1 + 1) (dd P i (i + 1) x))
    rw [map_add, d_sq, d_sq, map_zero, zero_add, add_zero]
    rfl

theorem ev_null (h : ∀ j, P.X j →ₗ[R] Q.X (j - 1)) (j : ℕ) (x : P.X j) :
    ev (nullMap h) j x = dd Q (j - 1) j (h j x) + nx h j (dd P j (j + 1) x) := rfl

theorem Hq.sub_null (φ : P ⟶ Q) (h : ∀ j, P.X j →ₗ[R] Q.X (j - 1)) : Hq φ (φ - nullMap h) :=
  ⟨h, fun j x => by
    rw [← ev_null]
    simp [ev]⟩

theorem unique_lift (hae : Hq (a ≫ f) (f ≫ e)) (hinj : InjectiveOnCohomology f) (himg : CohomologyImageContained f e m)
    (hP : ∀ j, Module.Projective R (Q.X j)) (hb : ∀ j, m < j → ∀ x : Q.X j, x = 0) (g : Q ⟶ P)
    (hg : Hq (g ≫ f) 0) : ∃ r : ℕ, Hq (g ≫ pw a r) 0 := by
  obtain ⟨H, hH⟩ := hae
  obtain ⟨S0, hS0⟩ := hg
  have main : ∀ t, t ≤ m + 1 → ∃ (r : ℕ) (G : Q ⟶ P) (S : ∀ j, Q.X j →ₗ[R] X.X (j - 1)),
      Hq (g ≫ pw a r) G ∧ (∀ j x, ev f j (ev G j x) = dd X (j - 1) j (S j x) + nx S j (dd Q j (j + 1) x)) ∧
        (∀ j, m + 1 - t ≤ j → ∀ x, ev G j x = 0) ∧ ∀ j, m + 1 - t ≤ j → j ≠ 0 → ∀ x, S j x = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨0, g, S0, by simpa [pw] using Hq.rfl' g, fun j x => ?_, fun j hj x => ?_, fun j hj _ x => ?_⟩
      · simpa [ev] using hS0 j x
      · simp [hb j (by omega) x]
      · simp [hb j (by omega) x]
    | succ t ih =>
      intro ht
      obtain ⟨r, G, S, hG, hfG, hG0, hS0⟩ := ih (by omega)
      set k := m + 1 - (t + 1) with hk
      have hk1 : m + 1 - t = k + 1 := by omega
      rw [hk1] at hG0 hS0
      have hPk := hP k
      have hGk : ∀ x, ∃ q, dd P (k - 1) k q = ev G k x := fun x => hinj k _
        (by rw [ev_d]; exact hG0 (k + 1) le_rfl _)
        ⟨S k x, by
          have : nx S k (dd Q k (k + 1) x) = 0 := hS0 (k + 1) le_rfl (by omega) _
          rw [hfG k x, this, add_zero]⟩
      obtain ⟨q, hq⟩ := exists_lift_of_forall_mem_range (ev G k) (dd P (k - 1) k) hGk
      let Q' : ∀ j, Q.X j →ₗ[R] P.X (j - 1) := Function.update (fun _ => 0) k q
      let G1 := G - nullMap Q'
      let S1 : ∀ j, Q.X j →ₗ[R] X.X (j - 1) := fun j => S j - ev f (j - 1) ∘ₗ Q' j
      have hQ0 : ∀ j, j ≠ k → ∀ x, Q' j x = 0 := fun j hj x => by simp [Q', Function.update_of_ne hj]
      have hG1 : Hq (g ≫ pw a r) G1 := hG.trans (Hq.sub_null _ _)
      have hfG1 : ∀ j x, ev f j (ev G1 j x) = dd X (j - 1) j (S1 j x) + nx S1 j (dd Q j (j + 1) x) := by
        intro j x
        have h1 : ev G1 j x = ev G j x - ev (nullMap Q') j x := rfl
        have h2 : nx S1 j (dd Q j (j + 1) x) = nx S j (dd Q j (j + 1) x) - ev f j (nx Q' j (dd Q j (j + 1) x)) := rfl
        rw [h1, h2, map_sub, hfG, ev_null, map_add]
        simp only [S1, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, ev_d]
        abel
      have hG10 : ∀ j, k ≤ j → ∀ x, ev G1 j x = 0 := by
        intro j hj x
        have h1 : ev G1 j x = ev G j x - ev (nullMap Q') j x := rfl
        have h2 : nx Q' j (dd Q j (j + 1) x) = 0 := hQ0 (j + 1) (by omega) _
        rw [h1, ev_null, h2, add_zero]
        rcases eq_or_lt_of_le hj with h | h
        · subst h; simp [Q', hq]
        · rw [hG0 j h, hQ0 j (Nat.ne_of_gt h), map_zero, sub_zero]
      have hS10 : ∀ j, k < j → ∀ x, S1 j x = 0 := fun j hj x => by
        simp [S1, hS0 j hj (by omega), hQ0 j (Nat.ne_of_gt hj)]
      clear_value G1 S1
      clear hG hfG hG0 hS0 hGk hq hQ0
      obtain hk0 | ⟨l, hl⟩ : k = 0 ∨ ∃ l, k = l + 1 := by cases k <;> simp
      · exact ⟨r, G1, S1, hG1, hfG1, hG10, fun j _ hj x => hS10 j (by omega) x⟩
      rw [hl] at hG10 hS10 ⊢
      have hPl := hP (l + 1)
      have hcyc : ∀ x, dd X l (l + 1) (nx S1 l x) = 0 := by
        intro x
        have h := hfG1 (l + 1) x
        rw [hG10 (l + 1) le_rfl, map_zero] at h
        have : nx S1 (l + 1) (dd Q (l + 1) (l + 1 + 1) x) = 0 := hS10 (l + 1 + 1) (by omega) _
        rw [this, add_zero] at h
        exact h.symm
      let σ : (↥(LinearMap.ker (dd P l (l + 1))) × X.X (l - 1)) →ₗ[R] X.X l :=
        LinearMap.coprod (ev f l ∘ₗ (LinearMap.ker (dd P l (l + 1))).subtype) (dd X (l - 1) l)
      obtain ⟨zy, hzy⟩ := exists_lift_of_forall_mem_range (ev e l ∘ₗ nx S1 l) σ fun x => by
        obtain ⟨z, y, hz, h⟩ := himg l (by omega) _ (hcyc x)
        exact ⟨(⟨z, hz⟩, y), h.symm⟩
      let z : Q.X (l + 1) →ₗ[R] P.X l := (LinearMap.ker (dd P l (l + 1))).subtype ∘ₗ LinearMap.fst R _ _ ∘ₗ zy
      let y : Q.X (l + 1) →ₗ[R] X.X (l - 1) := LinearMap.snd R _ _ ∘ₗ zy
      have hz : ∀ x, dd P l (l + 1) (z x) = 0 := fun x => (zy x).1.2
      have hzy' : ∀ x, ev e l (nx S1 l x) = ev f l (z x) + dd X (l - 1) l (y x) := fun x => (hzy x).symm
      let Z : ∀ j, Q.X j →ₗ[R] P.X (j - 1) := Function.update (fun _ => 0) (l + 1) z
      let U : ∀ j, Q.X j →ₗ[R] X.X (j - 1) := Function.update
        (Function.update (fun _ => 0) l (-(y ∘ₗ dd Q l (l + 1)))) (l + 1) (dd X (l - 1) l ∘ₗ y)
      have hZ0 : ∀ j, j ≠ l + 1 → ∀ x, Z j x = 0 := fun j hj x => by simp [Z, Function.update_of_ne hj]
      have hU0 : ∀ j, j ≠ l + 1 → j ≠ l → ∀ x, U j x = 0 := fun j hj hj' x => by
        simp [U, Function.update_of_ne hj, Function.update_of_ne hj']
      have hUl : ∀ x, U l x = -y (dd Q l (l + 1) x) := fun x => by simp [U]
      have hUl1 : ∀ x, nx U l x = dd X (l - 1) l (y x) := fun x => by simp [U, nx]
      have hUU : ∀ j x, dd X (j - 1) j (U j x) + nx U j (dd Q j (j + 1) x) = 0 := by
        intro j x
        by_cases h : j = l
        · subst h
          simp [hUl, hUl1]
        have h2 : nx U j (dd Q j (j + 1) x) = 0 := by
          by_cases h' : j + 1 = l
          · subst h'
            change U (j + 1) (dd Q j (j + 1) x) = 0
            rw [hUl, d_sq, map_zero, neg_zero]
          · exact hU0 (j + 1) (by omega) h' _
        rw [h2, add_zero]
        by_cases h1 : j = l + 1
        · subst h1
          change dd X l (l + 1) (nx U l x) = 0
          rw [hUl1, d_sq]
        · rw [hU0 j h1 h, map_zero]
      refine ⟨r + 1, G1 ≫ a - nullMap Z,
        fun j => ev e (j - 1) ∘ₗ S1 j + H j ∘ₗ ev G1 j - ev f (j - 1) ∘ₗ Z j - U j, ?_, ?_, ?_, ?_⟩
      · have : Hq ((g ≫ pw a r) ≫ a) (G1 ≫ a) := hG1.whiskerR a
        exact (by simpa [pw] using this : Hq (g ≫ pw a (r + 1)) (G1 ≫ a)).trans (Hq.sub_null _ _)
      · intro j x
        have h1 : ev (G1 ≫ a - nullMap Z) j x = ev a j (ev G1 j x) - ev (nullMap Z) j x := rfl
        have h2 : ev f j (ev a j (ev G1 j x)) - ev e j (ev f j (ev G1 j x)) =
            dd X (j - 1) j (H j (ev G1 j x)) + nx H j (dd P j (j + 1) (ev G1 j x)) := hH j (ev G1 j x)
        have h3 : ∀ w : Q.X (j + 1), nx (fun j => ev e (j - 1) ∘ₗ S1 j + H j ∘ₗ ev G1 j - ev f (j - 1) ∘ₗ Z j - U j)
            j w = ev e j (nx S1 j w) + nx H j (ev G1 (j + 1) w) - ev f j (nx Z j w) - nx U j w := fun w => rfl
        rw [h1, h3, ev_null]
        rw [hfG1, map_add, ← ev_d e, ev_d G1] at h2
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add, ev_d] at h2 ⊢
        linear_combination (norm := abel) h2 + hUU j x
      · intro j hj x
        have h1 : ev (G1 ≫ a - nullMap Z) j x = ev a j (ev G1 j x) - ev (nullMap Z) j x := rfl
        have h2 : nx Z j (dd Q j (j + 1) x) = 0 := hZ0 (j + 1) (by omega) _
        rw [h1, hG10 j hj, map_zero, ev_null, h2, add_zero, zero_sub, neg_eq_zero]
        by_cases h : j = l + 1
        · subst h
          simp only [Z, Function.update_self]
          exact hz x
        · rw [hZ0 j h, map_zero]
      · intro j hj _ x
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, hG10 j hj, map_zero, add_zero]
        rcases eq_or_lt_of_le hj with h | h
        · subst h
          change ev e l (nx S1 l x) - ev f l (Z (l + 1) x) - nx U l x = 0
          simp only [Z, Function.update_self]
          rw [hzy', hUl1]
          abel
        · rw [hS10 j h, hZ0 j (by omega), hU0 j (by omega) (by omega), map_zero, map_zero, sub_zero, sub_zero]
  obtain ⟨r, G, S, hG, -, hG0, -⟩ := main (m + 1) le_rfl
  refine ⟨r, ?_⟩
  convert hG using 1
  ext j x
  exact (hG0 j (by omega) x).symm

end ArtinGaloisProofs.CochainHomotopyLifting
