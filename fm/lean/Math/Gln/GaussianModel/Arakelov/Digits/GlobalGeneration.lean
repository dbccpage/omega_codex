import Gln.GaussianModel.Arakelov.Digits.ThickDiagonal
import Gln.GaussianModel.Arakelov.Digits.Regularity

attribute [local instance high] Pi.smul' Pi.module'
noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
variable {k I σ R : Type} [CommRing k] [CommRing R] {d : ℕ} {X : Variety k}

theorem Tidy.entry {A J : Type} [CommRing A] {u : I → ℕ} {V W : I → Type} {f : ∀ i, (V i → A) → W i → R} (h : Tidy u f) (e : J → I) (v : ∀ j, V (e j) → A) (w : ∀ j, W (e j))
    (hv : Digits₁ (u <| e ·) v) : Digits (u <| e ·) fun j => f (e j) (v j) (w j) := (h e hv).seq _root_.id w

def each (U : Type) {V W : Type} (f : (V → R) →ₗ[R] W → R) : (U × V → R) →ₗ[R] U × W → R := .pi fun q => .proj q.2 ∘ₗ f ∘ₗ .funLeft R R (q.1, ·)

theorem Tidy.each {u : I → ℕ} (U : I → Type) {V W : I → Type} {f : ∀ i, (V i → R) →ₗ[R] W i → R} (h : Tidy u (f ·)) : Tidy u fun i => each (U i) (f i) :=
  fun _ e v hv => .of fun φ q => h.entry (e <| φ ·) (fun j p => v (φ j) ((q j).1, p)) (q · |>.2) (.of fun _ _ => hv.seq ..)

theorem KoszulExactOn.top [Fintype σ] [LinearOrder σ] {V : I → Type} {s : I → σ → R} {P : ℕ → (∀ i, V i → R) → Prop} (h : KoszulExactOn s P) (zero : ∀ q, P q fun _ _ => 0) {v}
    (m : P (Fintype.card σ) v) : ∃ y : σ → _, (∀ j, P (Fintype.card σ - 1) (y j)) ∧ ∀ i w, v i w = ∑ j, Koszul.sign j univ * s i j * y j i w := by
  obtain ⟨b, p, e⟩ := h (fun i w => Pi.single univ (v i w)) (fun T => by by_cases T = univ <;> simp [*])
    fun _ _ => funext fun T => sum_eq_zero fun j _ => by simp [show T.erase j ≠ univ from fun e => by simpa using congr(j ∈ $e)]
  exact ⟨fun j i w => b i w (univ.erase j), fun j => by simpa using p (univ.erase j), fun i w => by simpa [Koszul.d_apply, mul_assoc] using (congrFun (e i w) univ).symm⟩

theorem exists_free [IsNoetherianRing k] [e : Standard X] [Fintype σ] [LinearOrder σ] (x : X.System σ) (pos : 0 ≤ e.degree x.deg) :
    ∃ m : ℕ, ∀ {I : Type} (n : I → ℕ+) (V : I → Type) {a} (p : ℕ), (∀ i, m ≤ e.degree a i) →
      KoszulExactOn (V := V) (fun i j => (x.val j ^ (n i : ℕ)) ^ p) fun q v => Digits₁ (n ·) v ∧ ∀ i w, v i w ∈ X.deg ((n i : ℕ) • (a + q • p • x.deg)) := by
  refine (exists_koszul (s := x.form) x.irr_le fun _ => pos).imp fun m H I n V a p big c hc z => ?_
  have deg (n : ℕ) (T : Finset σ) : n • a + ∑ j ∈ T, (p * n) • (x.form j).deg = n • (a + #T • p • x.deg) := (congrArg _ (sum_const ((p * n) • x.deg))).trans (by module)
  obtain ⟨b, hb, e⟩ := H (Σ i, V i) (n ·.1) (fun i => (n i.1 : ℕ) • a) (fun _ i => p * n i.1) (fun i => c _ i.2) (fun i j => by simp; nlinarith [big j, (n i.1).pos])
    (fun _ => .times p) (fun T => ⟨digits₁_iff.1 (hc T).1, fun _ => deg .. ▸ (hc T).2 ..⟩) fun i => by simpa only [pow_mul'] using! z _ i.2
  exact ⟨fun i v => b ⟨i, v⟩, fun T => ⟨digits₁_iff.2 (hb T).1, fun i v => deg .. ▸ (hb T).2 ⟨i, v⟩⟩, fun i v => by simpa only [pow_mul'] using! e ⟨i, v⟩⟩

theorem exists_regular [IsNoetherianRing k] [e : Standard X] [Fintype σ] [LinearOrder σ] (x : X.System σ) (pos : 0 ≤ e.degree x.deg) :
    ∃ m : ℕ, ∀ {I : Type} (n : I → ℕ+) (Z : I → Type) {a}, (∀ i, m ≤ e.degree a i) → (Coef.free X n Z).Regular x a :=
  (exists_free x pos).imp fun m H _ n _ a big _ c => good_of_koszulExactOn fun p => H n _ p fun i => by simp; nlinarith [big i, show 0 ≤ e.degree x.deg i from pos i]

section
variable {V : Type} {h : X.G} {𝒜 : Atlas X h}

def sec (K : 𝒜.Sub V) (g : X.G) : Submodule k (V → X.A) := (.pi .univ fun _ => X.deg g) ⊓ ⨅ α, ((K α).restrictScalars k).comap ((𝒜.π α).toLinearMap.compLeft V)

theorem mem_sec {K : 𝒜.Sub V} {g v} : v ∈ sec K g ↔ (∀ p, v p ∈ X.deg g) ∧ ∀ α, 𝒜.π α ∘ v ∈ K α := by simp [sec, LinearMap.compLeft]

attribute [irreducible] sec

theorem ker_iff [Base X d] [Fintype V] {W : Type} {g g'} {f : Matrix V W X.A} (m : Pure X g' f) {v : V → X.A} (deg : ∀ p, v p ∈ X.deg g) :
    (∀ α, 𝒜.π α ∘ v ∈ 𝒜.ker f α) ↔ v ᵥ* f = 0 := by
  simp only [Submodule.mem_comap, vecMulLinear_apply, ← Chart.vecMul, Submodule.mem_bot]
  exact ⟨fun z => funext fun w => 𝒜.eq_zero (m.vecMul deg w) fun α => congrFun (z α) w, fun z α => by simp [z]⟩

namespace Frame
variable (F : Frame X d) (g : X.G)

def coord : (V → X.A) →ₗ[k] V × F.V g → k := .pi fun p => F.cov g p.2 ∘ₗ .proj p.1

def form : (V × F.V g → k) →ₗ[k] V → X.A := .pi fun p => Fintype.linearCombination k (F.vec g) ∘ₗ .funLeft k k (p, ·)

theorem form_apply (y) (p : V) : F.form g y p = ∑ q, y (p, q) • F.vec g q := rfl

theorem form_coord {v : V → X.A} (m : ∀ p, v p ∈ X.deg g) : F.form g (F.coord g v) = v := funext fun p => F.sum (m p)

variable {V : I → Type} {u : I → ℕ} {g : I → X.G} (s : ShortDeg u g)
include s

theorem tidy_coord : Tidy u fun i => F.coord (V := V i) (g i) := fun _ _ _ h => .of fun _ _ => F.cov_digits _ (s.comp _) (h.seq ..)

theorem tidy_form : Tidy u fun i => F.form (V := V i) (g i) := fun _ _ _ h => .of fun _ _ => .univ_sum ((h.seq ..).smul (F.vec_digits _ (s.comp _))) (F.cardHasFewDigits_of_shortDeg (s.comp _)).1

end Frame
end

namespace Setup
variable [e : Standard X] [base : Base X d] (S : Setup d X) {n : I → ℕ+} {V W : I → Type}

instance (u : I → ℕ) (g : X.G) : CardHasFewDigits u fun i => S.F.V (u i • g) := S.F.cardHasFewDigits_of_shortDeg (.smul .refl g)

variable (n) in
def ExactFamilyAt (K : ∀ i, S.𝒜.Sub (V i)) (a : X.G) (p : ℕ) : Prop := ∀ ⦃J : Type⦄ (φ : J → I),
  KoszulExactOn (fun i j => (S.x.val j ^ (n (φ i) : ℕ)) ^ p) fun q v => Digits₁ (n <| φ ·) v ∧ ∀ i, v i ∈ sec (K (φ i)) ((n (φ i) : ℕ) • (a + q • p • S.x.deg))

theorem exactFamilyAt_top : ∃ m : ℕ, ∀ {I : Type} (n : I → ℕ+) (V : I → Type) {a} (p), (∀ i, m ≤ e.degree a i) → S.ExactFamilyAt (V := V) n (fun _ => ⊤) a p :=
  have := base.principal
  (exists_free S.x (S.pos · |>.le)).imp fun m H I n V a p big J φ => by simpa [mem_sec] using H (n <| φ ·) (V <| φ ·) p big

variable {S} [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] {K : ∀ i, S.𝒜.Sub (V i)} {a : X.G} {p : ℕ}

theorem framed_top : Framed (n ·) fun i => sec (⊤ : S.𝒜.Sub (V i)) ((n i : ℕ) • a) :=
  Framed.top.retract _ _ (S.F.tidy_form (.smul .refl a)) (S.F.tidy_coord (.smul .refl a))
    (fun _ _ _ => mem_sec.2 ⟨fun _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (S.F.vec_mem ..), by simp⟩) fun _ _ m => ⟨trivial, S.F.form_coord _ (mem_sec.1 m).1⟩

variable (S) in
def kos {V : Type} (n p : ℕ) : Module.End k (Finset S.σ × V → X.A) := .pi fun q => .proj q.1 ∘ₗ (Koszul.d fun j => (S.x.val j ^ n) ^ p).restrictScalars k ∘ₗ .funLeft k _ (·, q.2)

theorem kos_apply {V : Type} (n p : ℕ) (c) (q : _ × V) : S.kos n p c q = Koszul.d (fun j => (S.x.val j ^ n) ^ p) (c ⟨·, q.2⟩) q.1 := rfl

theorem kos_kos {V : Type} (n p : ℕ) (c : _ × V → _) : S.kos n p (S.kos n p c) = 0 := funext fun q => congrFun (Koszul.d_d _ (c ⟨·, q.2⟩)) q.1

theorem tidy_kos : Tidy (n ·) fun i => S.kos (V := V i) (n i) p := fun _ φ c h => .of fun ψ q =>
  Digits.cases (f := fun T j => S.kos (n (φ (ψ j))) p (c (ψ j)) (T, (q j).2))
    (fun T => .finset_sum fun j _ => (Digits.const (Koszul.sign j T)).smul (((Digits.power (S.x.val j) .refl).pow p).mul (h.seq ψ fun i => (T.erase j, (q i).2)))) (q · |>.1)

def cochains {V : Type} (K : S.𝒜.Sub V) (n : ℕ) (a : X.G) (p q : ℕ) : Submodule k (Finset S.σ × V → X.A) :=
  ⨅ T, (if q ≤ #T then sec K (n • (a + #T • p • S.x.deg)) else ⊥).comap (.funLeft k _ (T, ·))

section
variable {V : Type} {K : S.𝒜.Sub V} {n q : ℕ} {c : Finset S.σ × V → X.A}

theorem mem_cochains : c ∈ cochains K n a p q ↔ ∀ T, (c ⟨T, ·⟩) ∈ sec K (n • (a + #T • p • S.x.deg)) ∧ (#T < q → ∀ v, c (T, v) = 0) :=
  Submodule.mem_iInf _ |>.trans <| forall_congr' fun T => by
    split
    next l => exact (and_iff_left (absurd · l.not_gt)).symm
    next l => exact ⟨fun (z : (c ⟨T, ·⟩) = 0) => ⟨z ▸ zero_mem _, fun _ => congrFun z⟩, fun h => funext (h.2 (not_le.1 l))⟩

theorem smul_mem_sec {v g g' l r} (h : v ∈ sec K g) (m : r ∈ X.deg g') (eq : g' + g = l := by module) : r • v ∈ sec K l :=
  mem_sec.2 ⟨fun p => X.mul_mem m ((mem_sec.1 h).1 p) eq, fun α => by convert Submodule.smul_mem _ (S.π α r) ((mem_sec.1 h).2 α); ext; simp⟩

theorem kos_mem (h : c ∈ cochains K n a p q) : S.kos n p c ∈ cochains K n a p (q + 1) := by
  rw [mem_cochains] at h ⊢
  refine fun T => ⟨?_, fun l v => d_low (fun T l => (h T).2 l v) T l⟩
  convert sum_mem fun j (m : j ∈ T) => zsmul_mem (smul_mem_sec (l := n • (a + #T • p • S.x.deg)) (h (T.erase j)).1 (X.pow_mem (X.pow_mem (S.x.mem j) n) p)
    (by rw [← card_erase_add_one m]; module)) (Koszul.sign j T)
  exact .symm (Finset.sum_apply ..)

theorem cochains_anti {q'} (l : q' ≤ q) : cochains K n a p q ≤ cochains K n a p q' := fun _ h => mem_cochains.2 fun T => (mem_cochains.1 h T).imp_right fun h k => h (k.trans_le l)
end

theorem ExactFamilyAt.contraction (h : S.ExactFamilyAt n K a p) (r) (framed : ∀ q ≥ r, Framed (n ·) fun i => sec (K i) ((n i : ℕ) • (a + q • p • S.x.deg))) :
    ∃ H : ∀ i, Module.End k (_ × V i → X.A), Tidy (n ·) (H ·) ∧ (∀ i c, H i c ∈ cochains (K i) (n i) a p 0) ∧
      ∀ i, ∀ c ∈ cochains (K i) (n i) a p r, S.kos (n i) p (H i c) + H i (S.kos (n i) p c) = c := by
  refine exists_contraction (K := fun q i => cochains (K i) (n i) a p (r + q)) (N := Fintype.card S.σ + 1)
    (fun q => .pi (K := fun T i => if r + q ≤ #T then sec (K i) _ else ⊥) (fun T => ?_) fun _ _ => Submodule.mem_iInf _) (fun _ => cochains_anti (by simp))
    (fun _ _ => cochains_anti (by simp)) tidy_kos (fun _ => kos_kos _ _) (fun _ _ m => cochains_anti (by simp) (kos_mem m)) (fun _ _ _ => kos_mem)
    (fun i => eq_bot_iff.2 fun c m => funext fun q => (mem_cochains.1 m q.1).2 (by have := q.1.card_le_univ; omega) _) fun J φ c hc m => ?_
  · by_cases l : r + q ≤ #T <;> simp only [l, ite_true, ite_false]; exacts [framed _ (by omega), .bot]
  obtain ⟨b, hb, eq⟩ := h φ (fun j v T => c j (T, v)) (fun T => ⟨.of fun _ _ => hc.seq .., fun j => (mem_cochains.1 (m j).1 T).1⟩) fun j v => funext fun T => congrFun (m j).2 (T, v)
  exact ⟨fun j q => b j q.2 q.1, (DigitsOn.iUnion (hb · |>.1)).mono fun _ _ ⟨q, e⟩ => Set.mem_iUnion.2 ⟨q.1, q.2, e⟩,
    fun j => ⟨mem_cochains.2 fun T => ⟨(hb T).2 j, by simp⟩, funext fun q => congrFun (eq j q.2) q.1⟩⟩

variable (X) in
def multiples {G : ∀ i, Matrix (W i) (V i) k} (_ : Digits₂ (n ·) G) : Coef X n W where
  obj U g := ((Coef.free X n V).obj U g).map (.mk' (fun y i p => ∑ v, G i p.1 v • y i (v, p.2)) fun _ _ => by ext; simp [sum_add_distrib])
  pure := by rintro _ _ _ ⟨y, m, rfl⟩ i p; exact sum_mem fun _ _ => Submodule.smul_mem _ _ (m.2 ..)
  mul := by
    rintro _ _ _ _ _ _ _ _ ⟨y, h, rfl⟩ m
    exact ⟨_, Coef.mul _ h m, by ext; simpa [vecMul, dotProduct, sum_mul, smul_sum] using sum_comm⟩

variable (S) in
theorem regular_multiples {G : ∀ i, Matrix (W i) (V i) k} (hG : Digits₂ (n ·) G) (h : ∀ (m : ℕ) p, S.ExactFamilyAt (V := fun _ => Unit) n (fun _ => ⊤) (a + m • S.x.deg) p) :
    (multiples X hG).Regular S.x a := fun U m => good_of_koszulExactOn fun p c hc z => by
  obtain ⟨H, tidy, mem, eq⟩ := ExactFamilyAt.contraction (h m p) 0 fun _ _ => framed_top
  refine ⟨fun i v T => H i (c i v ·.1) (T, ()), fun T => ?_, fun i v => funext fun T => ?_⟩
  · choose y hy e using hc
    refine ⟨fun i v => H i (y ·.1 i v) (T, ()), ⟨.of fun φ v => tidy.entry φ (fun j q => y q.1 _ (v j)) (fun _ => (T, ()))
      (.of fun ψ q => Digits.cases (fun T => (hy T).1.seq _ fun j => v (ψ j)) (q · |>.1)),
      fun i v => (mem_sec.1 (mem_cochains.1 (mem i _) T).1).1 ()⟩, funext₂ fun i v => ?_⟩
    beta_reduce
    rw [show (c i v ·.1) = ∑ w, G i v.1 w • fun q : _ × Unit => y q.1 i (w, v.2) from funext fun q => (congrFun₂ (e q.1) i v).symm.trans (by simp)]
    simp
  · have := eq i (c i v ·.1) (mem_cochains.2 fun T => ⟨mem_sec.2 ⟨fun _ => Coef.pure _ (hc T) i v, by simp⟩, by simp⟩)
    rw [show S.kos (n i) p (fun q : _ × Unit => c i v q.1) = 0 from funext fun q => congrFun (z i v) q.1, map_zero, add_zero] at this
    exact congrFun this (T, ())

variable (S) in
theorem basis_mem (U : I → Type) [∀ i, DecidableEq (U i)] (a : X.G) :
    (fun i (p : (U i × _) × U i) => S.F.form ((n i : ℕ) • a) (Pi.single p.1 1) p.2) ∈ (Coef.free X n _).obj U a :=
  ⟨.of fun φ p => (S.F.tidy_form (V := U) (u := (n ·)) (.smul .refl a)).entry φ (fun j => Pi.single (p j).1 1) (p · |>.2)
    (.of fun _ _ => ((Digits.const 1).ite (.const 0)).congr fun _ => (Pi.single_apply ..).symm), fun _ _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (S.F.vec_mem ..)⟩

theorem exists_inverse [∀ i, Fintype (W i)] [CardHasFewDigits (n ·) W] {c m b} {g : ∀ i, Matrix (V i) (W i) X.A} (inv : Inverses n S.x c b g) (l : Fintype.card S.σ * c ≤ m)
    (h : ∀ (m : ℕ) p, S.ExactFamilyAt (V := fun _ => Unit) n (fun _ => ⊤) (a + m • S.x.deg) p) (h' : ∀ (m : ℕ) p, S.ExactFamilyAt (V := fun _ => Unit) n (fun _ => ⊤) (a + b + m • S.x.deg) p) :
    ∃ Y : ∀ i, (W i → X.A) →ₗ[k] V i → X.A, Tidy (n ·) (Y ·) ∧ (∀ i w p, Y i w p ∈ X.deg ((n i : ℕ) • (a + m • S.x.deg))) ∧
      ∀ i v, (∀ p, v p ∈ X.deg ((n i : ℕ) • (a + m • S.x.deg))) → Y i (v ᵥ* g i) ᵥ* g i = v ᵥ* g i := by
  have (i : I) := Classical.decEq (V i); have (i : I) := Classical.decEq (W i)
  obtain ⟨A, eA⟩ : ∃ A, a + m • S.x.deg = A := ⟨_, rfl⟩
  have tidy := S.F.tidy_coord (V := W) (u := (n ·)) (.smul .refl (A + b))
  have hv := Coef.mul _ (S.basis_mem V A) inv.maps
  have hG := tidy.rows (a := fun i => .of fun z => S.F.form ((n i : ℕ) • A) (Pi.single z 1) ᵥ* g i) (.of fun φ z w => hv.1.seq φ fun j => (z j, w j))
  have lift {v} := (S.regular_multiples hG h).lift (𝒜 := S.𝒜.1) (v := v) (S.regular_multiples hG h') inv S.irr l
  rw [eA] at lift ⊢
  obtain ⟨_, ⟨y, hy, rfl⟩, eq⟩ := lift (v := fun i p => (S.F.form ((n i : ℕ) • A) (Pi.single p.1 1) ᵥ* g i) p.2)
    ⟨_, S.basis_mem W (A + b), funext₂ fun i p => by
      have := congrFun (S.F.form_coord _ fun w => hv.2 i (p.1, w)) p.2
      rw [pi_eq_sum_univ' (S.F.coord _ _)] at this
      simpa only [map_sum, map_smul, Finset.sum_apply] using! this⟩
    fun i z α => ⟨_, (Chart.vecMul _ (S.F.form _ (Pi.single z 1)) (g i)).symm⟩
  refine ⟨fun i => Fintype.linearCombination k (fun w p => y i (w, p)) ∘ₗ S.F.coord _, (tidy_sum (v := fun i w p => y i (w, p)) (.of fun _ _ _ => hy.1.seq ..)).comp tidy,
    fun i w p => (congrArg (· ∈ _) (Finset.sum_apply ..)).mpr (sum_mem fun w _ => Submodule.smul_mem _ _ (hy.2 i (w, p))), fun i v deg => ?_⟩
  rw [← S.F.form_coord _ deg, pi_eq_sum_univ' (S.F.coord _ v)]
  simp only [map_sum, map_smul, sum_vecMul, smul_vecMul]
  exact sum_congr rfl fun z _ => congrArg _ (funext fun w => .trans (congrArg (fun v => (v ᵥ* g i) w) (by ext; simp [Fintype.linearCombination_apply]; rfl)) (congrFun₂ eq i (z, w)))

theorem eventually_framed (b : IsBundle n K) (a) : ∀ᶠ m : ℕ in atTop, Framed (n ·) fun i => sec (K i) ((n i : ℕ) • (a + m • S.x.deg)) := by
  obtain ⟨r, g, maps, split, ker⟩ := (b.eventually_ker (.const 0)).exists
  obtain ⟨c, inv⟩ := (split.inverses (e := r • S.x.deg) maps.cast S.irr).exists
  obtain ⟨m₀, top⟩ := S.exactFamilyAt_top
  obtain ⟨m₁, big⟩ := eventually_atTop.1 (eventually_le S.pos a m₀)
  rw [← map_add_atTop_eq_nat m₁, eventually_map]
  refine (eventually_ge_atTop (Fintype.card S.σ * c)).mono fun m l => ?_
  obtain ⟨Y, tidy, deg, eq⟩ := exists_inverse (a := a + m₁ • S.x.deg) inv l (fun j p => top n _ p (by simpa only [add_smul, add_assoc] using big (m₁ + j) (by simp)))
    fun j p => top n _ p (by simpa only [add_smul, add_assoc] using big (m₁ + (r + j)) (by simp))
  have iff (i A v) : v ∈ sec (K i) A ↔ (∀ p, v p ∈ X.deg A) ∧ v ᵥ* g i = 0 := mem_sec.trans (and_congr_right (ker i ▸ ker_iff (maps.2 i)))
  rw [add_comm m, add_smul, ← add_assoc]
  refine (framed_top (S := S) (a := a + m₁ • S.x.deg + m • S.x.deg)).retract (fun i => .id - Y i ∘ₗ (g i).vecMulLinear.restrictScalars k) (fun _ => .id)
    (Tidy.id.sub (tidy.comp (.vecMul maps.1))) .id (fun i v h => ?_) fun i v h => ?_
  · exact (iff ..).2 ⟨fun p => sub_mem ((mem_sec.1 h).1 p) (deg i _ p), (sub_vecMul ..).trans (sub_eq_zero.2 (eq i v (mem_sec.1 h).1).symm)⟩
  · exact ⟨mem_sec.2 ⟨(mem_sec.1 h).1, by simp⟩, by simp [((iff ..).1 h).2]⟩

theorem ExactFamilyAt.framed (h : ∀ p, S.ExactFamilyAt n K a p) (b : IsBundle n K) : Framed (n ·) fun i => sec (K i) ((n i : ℕ) • a) := by
  classical
  obtain ⟨p, big⟩ := eventually_atTop.1 (eventually_framed b a)
  replace big (q) (l : 1 ≤ q) := mul_smul q p S.x.deg ▸ big (q * p) (Nat.le_mul_of_pos_left _ l)
  obtain ⟨H, tidy, mem, eq⟩ := ExactFamilyAt.contraction (h p) 1 big
  let ι (i) : (V i → X.A) →ₗ[k] Finset S.σ × V i → X.A := .pi fun q => (if q.1 = ∅ then 1 else 0 : k) • .proj q.2
  have low (i v) (m : v ∈ sec (K i) ((n i : ℕ) • a)) : ι i v ∈ cochains (K i) (n i) a p 0 := mem_cochains.2 fun T => by by_cases z : T = ∅ <;> simp [ι, z, m, ← Pi.zero_def]
  refine Framed.retract (L := fun i => cochains (K i) (n i) a p 1) (.pi (K := fun T i => if 1 ≤ #T then sec (K i) _ else ⊥) (fun T => ?_) fun _ _ => Submodule.mem_iInf _)
    (fun i => .funLeft k _ (∅, ·) ∘ₗ H i) (fun i => S.kos (n i) p ∘ₗ ι i) ((Tidy.index fun _ => (∅, ·)).comp tidy)
    (tidy_kos.comp fun _ _ _ h => .of fun _ _ => ((Digits.const 1).ite (.const 0)).smul (h.seq ..))
    (fun i c _ => by simpa using! (mem_cochains.1 (mem i c) ∅).1) fun i v m => ⟨kos_mem (low i v m), funext fun w => ?_⟩
  · by_cases l : 1 ≤ #T <;> simp only [l, ite_true, ite_false]; exacts [big _ l, .bot]
  have z : S.kos (n i) p (H i (S.kos (n i) p (ι i v)) - ι i v) = 0 := by simpa [kos_kos, sub_eq_zero] using eq i _ (kos_mem (low i v m))
  obtain ⟨_, -, e⟩ := h p (fun _ : Unit => i) (fun _ w T => (H i (S.kos (n i) p (ι i v)) - ι i v) (T, w))
    (fun T => ⟨DigitsOn.finite (Set.finite_range _), fun _ => (mem_cochains.1 (sub_mem (mem i _) (low i v m)) T).1⟩) fun _ w => funext fun T => congrFun z (T, w)
  simpa [Koszul.d_apply, sub_eq_zero, ι] using (congrFun (e () w) ∅).symm

variable (S) in
structure Positive {V : ℕ+ → Type} (E : ∀ n, S.𝒜.Sub (V n)) (a : X.G) : Prop where
  bundle : IsBundle (fun n => n) E
  exact (m p : ℕ) : S.ExactFamilyAt (fun n => n) E (a + m • S.x.deg) p

variable {V : ℕ+ → Type} [∀ n, Fintype (V n)] [CardHasFewDigits (fun n : ℕ+ => n) V] {E : ∀ n, S.𝒜.Sub (V n)} (h : S.Positive E a)
include h

theorem Positive.framed (m : ℕ) : Framed (fun n : ℕ+ => n) fun n => sec (E n) ((n : ℕ) • (a + m • S.x.deg)) := ExactFamilyAt.framed (h.exact m) h.bundle

theorem Positive.lower {m : ℕ} (l : Fintype.card S.σ ≤ m) {v} (hv : Digits₁ (n ·) v) (mem : ∀ i, v i ∈ sec (E (n i)) ((n i : ℕ) • (a + (m + 1) • S.x.deg))) :
    ∃ y : S.σ → _, (∀ j, Digits₁ (n ·) (y j) ∧ ∀ i, y j i ∈ sec (E (n i)) ((n i : ℕ) • (a + m • S.x.deg))) ∧
      ∀ i w, v i w = ∑ j, Koszul.sign j univ * S.x.val j ^ (n i : ℕ) * y j i w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨y, p, eq⟩ := (h.exact (m + 1) 1 n).top (fun _ => ⟨.zero, fun _ => zero_mem _⟩) ⟨hv, fun i => by convert mem i using 3; module⟩
  refine ⟨y, fun j => (p j).imp_right fun p i => ?_, by simpa using eq⟩
  obtain ⟨r, e⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos_iff.2 ⟨j⟩)
  convert p i using 3; rw [e, Nat.add_sub_cancel]; module

theorem Positive.generated : ∃ (U : ℕ+ → Type) (_ : ∀ n, Fintype (U n)) (_ : CardHasFewDigits (fun n : ℕ+ => n) U) (f : ∀ n, Matrix (U n) (V n) X.A), Digits₂ (fun n : ℕ+ => n) f ∧
    (∀ n p, f n p ∈ sec (E n) ((n : ℕ) • (a + Fintype.card S.σ • S.x.deg))) ∧ ∀ α, Covers (fun n : ℕ+ => n) (fun n => S.𝒜.lin α (f n)) (fun _ => .univ) (E · α) := by
  obtain ⟨c, l, f, maps, split, range⟩ := ((eventually_ge_atTop (Fintype.card S.σ)).and (h.bundle.eventually_range (.smul .refl a))).exists
  refine Nat.decreasingInduction' (P := fun c => ∃ (U : ℕ+ → Type) (_ : ∀ n, Fintype (U n)) (_ : CardHasFewDigits (fun n : ℕ+ => n) U) (f : ∀ n, Matrix (U n) (V n) X.A), Digits₂ _ f ∧
    (∀ n p, f n p ∈ sec (E n) ((n : ℕ) • (a + c • S.x.deg))) ∧ ∀ α, Covers (fun n : ℕ+ => n) (fun n => S.𝒜.lin α (f n)) (fun _ => .univ) (E · α))
    (fun c _ l ⟨U, _, _, f, hf, mem, cover⟩ => ?_) l ⟨_, _, inferInstance, f, maps.1, fun n p => ?_, fun α J φ y hy m => ?_⟩
  · obtain ⟨y, p, eq⟩ := h.lower (I := Σ n, U n) l (hf.row _ Sigma.snd) fun _ => mem ..
    refine ⟨(S.σ × U ·), inferInstance, inferInstance, fun n => .of fun q => y q.1 ⟨n, q.2⟩,
      .blocks (fun j => .of_rows (a := fun n q => y j ⟨n, q⟩) (p j).1) fun _ q w => ⟨q.1, q.2, w, rfl⟩, fun n q => (p q.1).2 ⟨n, q.2⟩, fun α J φ z hz m => ?_⟩
    obtain ⟨x, hx, e⟩ := cover α φ hz m
    refine ⟨fun j q => S.π α (Koszul.sign q.1 univ * S.x.val q.1 ^ (φ j : ℕ)) * x j q.2, .of fun _ q =>
      (((Digits.finite (fun j => (Koszul.sign j univ : X.A)) (q · |>.1)).mul (.powers _ _ .refl)).map _).mul (hx.seq ..), fun j => ⟨trivial, .trans (funext fun w => ?_) (e j).2⟩⟩
    simp only [vecMulLinear_apply, vecMul, dotProduct, map_apply, of_apply, fun q => eq ⟨φ j, q⟩, Fintype.sum_prod_type_right, map_sum, mul_sum, map_mul]
    congr! 2; ring
  · classical exact mem_sec.2 ⟨smul_add (n : ℕ) a _ ▸ maps.2 n p, fun α => range n ▸ ⟨Pi.single p 1, single_one_vecMul ..⟩⟩
  · obtain ⟨s, tidy, e⟩ := split α
    exact ⟨_, tidy φ hy, fun j => have ⟨v, q⟩ := (congrFun (range _) α).ge (m j); ⟨trivial, by simpa only [q] using e _ v⟩⟩

end Setup
end Arakelov.Digit
