import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Layers.Chart
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.LinearAlgebra

set_option linter.unusedSectionVars false

namespace ArtinSoluble.R.Bundle

variable {R O O₀ : Type} [CommRing R] [CommRing O] [CommRing O₀] [Algebra R O] [Algebra R O₀]
variable {P G ι : Type} [Group G] {sub : ι → Subgroup G}

structure Family (O₀ : Type) [CommRing O₀] (P : Type) (sub : ι → Subgroup G) where
  mod : ι → Finset P → Submodule O₀ (P ⊕ P → G → O₀)
  isFn : ∀ {L Q}, ∀ v ∈ mod L Q, IsFn (sub L) (Q.disjSum Q) v
  act_mem : ∀ {L Q} g, ∀ v ∈ mod L Q, act g v ∈ mod L Q

namespace Family

def sum (F F' : Family O₀ P sub) : Family O₀ P sub where
  mod L Q := F.mod L Q ⊔ F'.mod L Q
  isFn v hv := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    exact (F.isFn a ha).add (F'.isFn b hb)
  act_mem g v hv := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    exact Submodule.add_mem_sup (F.act_mem g a ha) (F'.act_mem g b hb)

variable (F : Family O₀ P sub)

theorem act_mem_iSup {Q} (g : G) {x} (hx : x ∈ ⨆ L, F.mod L Q) : act g x ∈ ⨆ L, F.mod L Q :=
  (iSup_le fun L v hv => Submodule.mem_iSup_of_mem L (F.act_mem g v hv) :
    ⨆ L, F.mod L Q ≤ (⨆ L, F.mod L Q).comap (rep O₀ _ G O₀ g)) hx

def bundle (u : R) : Bundle u P G where
  lat Q m :=
    { carrier := {w | ∃ x ∈ ⨆ L, F.mod L Q, ∀ i g, algebraMap R O₀ u ^ m ∣ algebraMap R O₀ (w i g) - x i g}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := fun ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ => ⟨a + b, add_mem a1 b1, fun i g =>
        (dvd_add (a2 i g) (b2 i g)).trans (dvd_of_eq (by simp; ring))⟩
      smul_mem' := fun r _ ⟨a, a1, a2⟩ => ⟨algebraMap R O₀ r • a, Submodule.smul_mem _ _ a1, fun i g =>
        ((a2 i g).mul_left (algebraMap R O₀ r)).trans (dvd_of_eq (by
          simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring))⟩ }
  act_mem := fun _ _ g _ ⟨a, a1, a2⟩ => ⟨act g a, F.act_mem_iSup g a1, fun i _ => a2 i _⟩
  anti := fun _ _ _ h _ ⟨a, a1, a2⟩ => ⟨a, a1, fun i g => (pow_dvd_pow _ h).trans (a2 i g)⟩
  pow_mem _ _ _ := ⟨0, zero_mem _, by simp⟩

variable {u : R} {F} {Q Q' : Finset P} {Z : P ⊕ P → G → Prop} {T : Submonoid R} {L : ι}

theorem bundle_mono {F' : Family O₀ P sub} (h : ∀ L Q, F.mod L Q ≤ F'.mod L Q) : F.bundle u ≤ F'.bundle u :=
  fun Q _ _ ⟨a, a1, a2⟩ => ⟨a, iSup_mono (fun L => h L Q) a1, a2⟩

theorem saturated {m} {t : R} (ht : IsUnit (algebraMap R O₀ t)) {w} (h : t • w ∈ (F.bundle u).lat Q m) :
    w ∈ (F.bundle u).lat Q m := by
  obtain ⟨a, a1, a2⟩ := h
  obtain ⟨s, hs⟩ := ht.exists_left_inv
  exact ⟨s • a, Submodule.smul_mem _ _ a1, fun i g => ((a2 i g).mul_left s).trans (dvd_of_eq (by
    simp [mul_sub, ← mul_assoc, hs]))⟩

variable (F) in
structure ChartAt (f : O →+* O₀) (L : ι) (Q Q' : Finset P) (Z : P ⊕ P → G → Prop) : Prop where
  inj : ∀ w ∈ F.mod L Q', (∀ i g, Z i g → w i g = 0) → w = 0
  surj : ∀ v : P ⊕ P → G → O, IsFn (sub L) (Q'.disjSum Q') v →
    ∃ w, push f w ∈ F.mod L Q' ∧ ∀ i g, Z i g → w i g = v i g
  lift : ∀ v : P ⊕ P → G → O, IsFn (sub L) (Q.disjSum Q) v →
    ∃ w, push f w ∈ F.mod L Q' ∧ cut (Q.disjSum Q) (push f w) ∈ F.mod L Q ∧ ∀ i g, Z i g → w i g = v i g

variable [∀ L, (sub L).FiniteIndex]

theorem ChartAt.surj₀ {f : O →+* O₀} (h : F.ChartAt f L Q Q' Z) {v : P ⊕ P → G → O₀}
    (hv : IsFn (sub L) (Q'.disjSum Q') v) : ∃ w ∈ F.mod L Q', ∀ i g, Z i g → w i g = v i g := by
  let := f.toAlgebra
  refine hv.induction O (C := fun v => ∃ w ∈ F.mod L Q', ∀ i g, Z i g → w i g = v i g)
    ⟨0, zero_mem _, by simp⟩ (fun _ _ ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ =>
      ⟨a + b, add_mem a1 b1, fun i g z => by simp [a2 i g z, b2 i g z]⟩) fun v x hv => ?_
  obtain ⟨w, w1, w2⟩ := h.surj v hv
  exact ⟨x • push f w, Submodule.smul_mem _ _ w1, fun i g z => by
    change x * f (w i g) = f (v i g) * x
    rw [w2 i g z, mul_comm]⟩

theorem ChartAt.ext {f : O →+* O₀} (h : F.ChartAt f L Q Q' Z) {v w} (hv : v ∈ F.mod L Q')
    (hw : w ∈ F.mod L Q') (e : ∀ i g, Z i g → v i g = w i g) : v = w :=
  sub_eq_zero.1 (h.inj _ (sub_mem hv hw) fun i g z => by simp [e i g z])

theorem _root_.ArtinSoluble.R.Bundle.IsFn.sup {I M : Type} [AddCommGroup M] {N N' : Subgroup G} {Q : Finset I}
    {v : I → G → M} [N.Normal] (h : IsFn N Q v) (h' : IsFn N' Q v) : IsFn (N ⊔ N') Q v :=
  ⟨h.supp, fun i g n hn => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hn
    rw [← mul_assoc, h'.inv _ _ b hb, h.inv _ _ a ha]⟩

theorem _root_.ArtinSoluble.R.Bundle.Shape.mul_iff {B : Subgroup G} [hB : B.Normal] (hZ : Shape B Q Z) (i g) {b}
    (hb : b ∈ B) : Z i (g * b) ↔ Z i g := by
  have key : ∀ g, ∀ b ∈ B, Z i g → Z i (g * b) := fun g b hb z => by
    simpa using hZ.inv i g _ (hB.conj_mem b hb g) z
  exact ⟨fun z => by simpa using key _ _ (inv_mem hb) z, key g b hb⟩

variable [SemilatticeInf ι] [∀ L, (sub L).Normal] {p : ℕ} {𝔏 : Set ι} {safe : ι → Prop}

theorem rigid₀ (I : Ideal O₀) [IsAdicComplete I O₀] (hp : (p : O₀) ∈ I) {f : O →+* O₀}
    {B : Subgroup G} [B.Normal] (hZ : Shape B Q Z) (hB : ∀ L ∈ 𝔏, sub L ≤ B)
    (cube : Cube.HasCubes p 𝔏 safe fun L => fn O₀ (sub L) (Q'.disjSum Q') O₀)
    (chart : ∀ L ∈ 𝔏, safe L → F.ChartAt f L Q Q' Z)
    (meet : ∀ L ∈ 𝔏, safe L → ∀ L' ∈ 𝔏, safe L' → ∃ L'' ∈ 𝔏, safe L'' ∧ sub L'' ≤ sub L ⊔ sub L' ∧
      F.mod L'' Q' ≤ F.mod L Q' ∧ F.mod L'' Q' ≤ F.mod L' Q')
    (cof : ∀ L, ∃ L' ∈ 𝔏, safe L' ∧ F.mod L Q' ≤ F.mod L' Q') (c : O₀) :
    ∀ x ∈ ⨆ L, F.mod L Q', (∀ i g, Z i g → c ∣ x i g) → ∀ i g, c ∣ x i g := by
  classical
  intro x hx hc i₀ g₀
  choose s s1 s2 using fun (L : {L // L ∈ 𝔏 ∧ safe L}) (v : fn O₀ (sub L) (Q'.disjSum Q') O₀) =>
    (chart L L.2.1 L.2.2).surj₀ v.2
  have se : ∀ L v, ∀ w ∈ F.mod L.1 Q', (∀ i g, Z i g → w i g = v.1 i g) → s L v = w := fun L v w h1 h2 =>
    (chart L L.2.1 L.2.2).ext (s1 L v) h1 fun i g z => by rw [s2 L v i g z, h2 i g z]
  obtain ⟨T, hT⟩ := cube.extend (M := O₀) I hp (fun L =>
    { toFun := fun v => s L v i₀ g₀
      map_add' := fun a b => congrFun₂ (se L (a + b) _ (add_mem (s1 L a) (s1 L b))
        fun i g z => by simp [s2 _ _ i g z]) i₀ g₀
      map_smul' := fun r a => congrFun₂ (se L (r • a) _ (Submodule.smul_mem _ r (s1 L a))
        fun i g z => by simp [s2 _ _ i g z]) i₀ g₀ }) fun L L' θ h h' => by
    obtain ⟨K, k1, k2, k3, k4, k5⟩ := meet L L.2.1 L.2.2 L' L'.2.1 L'.2.2
    obtain ⟨w, w1, w2⟩ := (chart K k1 k2).surj₀ ((IsFn.sup h h').mono k3 le_rfl)
    exact congrFun₂ ((se L ⟨θ, h⟩ w (k4 w1) w2).trans (se L' ⟨θ, h'⟩ w (k5 w1) w2).symm) i₀ g₀
  have key : ∃ θ, T θ = x i₀ g₀ ∧ ∀ i g, θ.1 i g = if Z i g then x i g else 0 := by
    clear hc
    induction hx using Submodule.iSup_induction' with
    | zero => exact ⟨0, by simp, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨α, a1, a2⟩ := ha
      obtain ⟨β, b1, b2⟩ := hb
      exact ⟨α + β, by simp [a1, b1], fun i g => by by_cases z : Z i g <;> simp [a2, b2, z]⟩
    | mem L x hx =>
      obtain ⟨K, k1, k2, k3⟩ := cof L
      have h := F.isFn x (k3 hx)
      have h' : IsFn (sub K) (Q'.disjSum Q') fun i g => if Z i g then x i g else 0 :=
        ⟨fun i hi g => by simp [h.supp i hi], fun i g n hn => by
          simp [h.inv i g n hn, hZ.mul_iff i g (hB K k1 hn)]⟩
      exact ⟨⟨_, Cube.le_union (F := fun L => fn O₀ (sub L) (Q'.disjSum Q') O₀) k1 h'⟩,
        (hT ⟨K, k1, k2⟩ _ _ h').trans (congrFun₂ (se ⟨K, k1, k2⟩ ⟨_, h'⟩ x (k3 hx) fun i g z => (if_pos z).symm) i₀ g₀),
        fun _ _ => rfl⟩
  obtain ⟨θ, t1, t2⟩ := key
  have : ∀ i g, c ∣ θ.1 i g := fun i g => by by_cases z : Z i g <;> simp [t2, z, hc]
  choose η hη using this
  have e : θ.1 = c • η := funext₂ hη
  obtain ⟨K, k1, k2⟩ := cube.mem_union.1 θ.2
  obtain ⟨η', e1, e2⟩ := cube.pure K k1 c η (e ▸ k2)
  obtain rfl : θ = c • ⟨η', Cube.le_union (F := fun L => fn O₀ (sub L) (Q'.disjSum Q') O₀) k1 e1⟩ :=
    Subtype.ext (e.trans e2.symm)
  rw [← t1, map_smul]; exact Dvd.intro _ rfl

theorem rigid (hR : ∀ m (a : R), algebraMap R O₀ u ^ m ∣ algebraMap R O₀ a ↔ u ^ m ∣ a)
    (h : ∀ c, ∀ x ∈ ⨆ L, F.mod L Q, (∀ i g, Z i g → c ∣ x i g) → ∀ i g, c ∣ x i g) :
    (F.bundle u).Rigid Q Z := by
  refine ⟨fun m w ⟨x, x1, x2⟩ H i g => ?_, fun m w ⟨x, x1, x2⟩ i hi g => ?_⟩
  · simp only [← hR, dvd_iff_dvd_of_dvd_sub (x2 _ _)] at H ⊢
    exact h _ x x1 H i g
  · have : IsFn ⊥ (Q.disjSum Q) x :=
      (iSup_le fun L v hv => (F.isFn v hv).mono bot_le le_rfl : ⨆ L, F.mod L Q ≤ fn O₀ ⊥ (Q.disjSum Q) O₀) x1
    simpa [this.supp i hi, hR] using x2 i g

theorem exists_approx {N : Subgroup G} [N.FiniteIndex] {c : O}
    (approx : ∀ z : O, ∃ t ∈ T, ∃ a, c ∣ algebraMap R O a - algebraMap R O t * z) {A : Finset (P ⊕ P)}
    {x : P ⊕ P → G → O} (hx : IsFn N A x) {v : P ⊕ P → G → R}
    (e : ∀ i g, Z i g → x i g = algebraMap R O (v i g)) : ∃ t ∈ T, ∃ w : P ⊕ P → G → R,
    (∀ i g, c ∣ algebraMap R O (w i g) - algebraMap R O t * x i g) ∧ ∀ i g, Z i g → w i g = t * v i g := by
  obtain ⟨t, ht, H⟩ := common_denom (fun a : A × G ⧸ N => approx (x a.1 a.2.out)) fun _ t r ⟨a, ha⟩ =>
    ⟨r * a, (ha.mul_left (algebraMap R O r)).trans (dvd_of_eq (by simp; ring))⟩
  have : ∀ i g, ∃ a, c ∣ algebraMap R O a - algebraMap R O t * x i g ∧ (Z i g → a = t * v i g) := by
    intro i g
    by_cases z : Z i g
    · exact ⟨_, by simp [e i g z], fun _ => rfl⟩
    by_cases hi : i ∈ A
    · simpa [z, hx.out] using H (⟨i, hi⟩, g)
    · exact ⟨0, by simp [hx.supp i hi, z]⟩
  choose w w1 w2 using this
  exact ⟨t, ht, w, w1, w2⟩

theorem le_reached (hp : u ∣ p) {A : Finset (P ⊕ P)} {m : ℕ} {X : Submodule R (P ⊕ P → G → R)}
    (cube : Cube.HasCubes p 𝔏 safe fun L => fn R (sub L) A R) (hX : ∀ w, u ^ m • w ∈ X)
    (h : ∀ L ∈ 𝔏, safe L → fn R (sub L) A R ≤ reached X Z T) (hL : L ∈ 𝔏) :
    fn R (sub L) A R ≤ reached X Z T := fun v hv => by
  obtain ⟨a, ha, η, -, rfl⟩ := cube.span _ h (Cube.le_union (F := fun L => fn R (sub L) A R) hL hv) m
  obtain ⟨c, hc⟩ := hp
  exact add_mem ha ⟨1, one_mem _, _, hX (c ^ m • η), fun i g _ => by simp [hc, mul_pow, mul_assoc]⟩

section
variable (hp : u ∣ p) (f : O →ₐ[R] O₀) (hf : Function.Injective f)
  (approx : ∀ m (z : O), ∃ t ∈ T, ∃ a, algebraMap R O u ^ m ∣ algebraMap R O a - algebraMap R O t * z)
  (cube : ∀ A : Finset (P ⊕ P), Cube.HasCubes p 𝔏 safe fun L => fn R (sub L) A R)
  (chart : ∀ L ∈ 𝔏, safe L → F.ChartAt f.toRingHom L Q Q' Z) (hL : L ∈ 𝔏)
include hp hf approx cube chart hL

theorem reached_lat (m : ℕ) : fn R (sub L) (Q'.disjSum Q') R ≤ reached ((F.bundle u).lat Q' m) Z T := by
  refine le_reached hp (cube _) ((F.bundle u).pow_mem Q' m) (fun K k1 k2 v hv => ?_) hL
  obtain ⟨x, x1, x2⟩ := (chart K k1 k2).surj _ (IsFn.push hv (map_zero (algebraMap R O)))
  obtain ⟨t, ht, w, w1, w2⟩ := exists_approx (approx m) ((F.isFn _ x1).of_push (map_zero _) hf) x2
  refine ⟨t, ht, w, ⟨_, Submodule.mem_iSup_of_mem K (Submodule.smul_mem _ (algebraMap R O₀ t) x1),
    fun i g => ?_⟩, w2⟩
  simpa [Algebra.smul_def] using map_dvd f (w1 i g)

theorem reached_both (m : ℕ) : fn R (sub L) (Q.disjSum Q) R ≤ reached ((F.bundle u).both Q Q' m) Z T := by
  refine le_reached (m := m) hp (cube _) (fun w => ⟨Bundle.pow_mem _ _ _ _, by
    rw [cut_smul]; exact Bundle.pow_mem _ _ _ _⟩) (fun K k1 k2 v hv => ?_) hL
  obtain ⟨x, x1, x3, x2⟩ := (chart K k1 k2).lift _ (IsFn.push hv (map_zero (algebraMap R O)))
  obtain ⟨t, ht, w, w1, w2⟩ := exists_approx (approx m) ((F.isFn _ x1).of_push (map_zero _) hf) x2
  refine ⟨t, ht, w, ⟨⟨_, Submodule.mem_iSup_of_mem K (Submodule.smul_mem _ (algebraMap R O₀ t) x1),
    fun i g => ?_⟩, ⟨_, Submodule.mem_iSup_of_mem K (Submodule.smul_mem _ (algebraMap R O₀ t) x3),
    fun i g => ?_⟩⟩, w2⟩
  · simpa [Algebra.smul_def] using map_dvd f (w1 i g)
  · by_cases hi : i ∈ Q.disjSum Q
    · simpa [Algebra.smul_def, cut_of_mem hi] using map_dvd f (w1 i g)
    · simp [cut_of_notMem hi]

end

theorem mem_lat_iff {f : O →+* O₀} (chart : F.ChartAt f L Q Q' Z)
    (h : ∀ c, ∀ x ∈ ⨆ L, F.mod L Q', (∀ i g, Z i g → c ∣ x i g) → ∀ i g, c ∣ x i g) {m : ℕ}
    {w : P ⊕ P → G → R} (hw : IsFn (sub L) (Q'.disjSum Q') w) : w ∈ (F.bundle u).lat Q' m ↔
    ∃ x ∈ F.mod L Q', ∀ i g, algebraMap R O₀ u ^ m ∣ algebraMap R O₀ (w i g) - x i g := by
  refine ⟨fun ⟨x, x1, x2⟩ => ?_, fun ⟨x, x1, x2⟩ => ⟨x, Submodule.mem_iSup_of_mem L x1, x2⟩⟩
  obtain ⟨a, a1, a2⟩ := chart.surj₀ (hw.push (map_zero (algebraMap R O₀)))
  refine ⟨a, a1, fun i g => ?_⟩
  simpa using dvd_sub (x2 i g) (h (algebraMap R O₀ u ^ m) (a - x) (sub_mem (Submodule.mem_iSup_of_mem L a1) x1)
    (fun i g z => by simpa [a2 i g z] using x2 i g) i g)

end Family

end ArtinSoluble.R.Bundle
