import Gln.GaussianModel.Arakelov.Digits.Subbundles
import Gln.GaussianModel.Arakelov.Digits.CechLocalCohomology

attribute [local instance high] Pi.smul' Pi.module'
noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
variable {k R R' Γ Γ' I σ : Type} [CommRing k] [CommRing R] [CommRing R'] [AddCommGroup Γ] [AddCommGroup Γ'] [LinearOrder σ] {X : Variety k} [X.Projective] {n : I → ℕ+} {U V W Z : I → Type}

theorem d_map {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R' N] {s : σ → R} {s' : σ → R'} (f : M →+ N) (h : ∀ j v, f (s j • v) = s' j • f v) (c T) :
    f (Koszul.d s c T) = Koszul.d s' (f <| c ·) T := by simp [Koszul.d_apply, h]

def KoszulExactOn (s : I → σ → R) (P : ℕ → (∀ i, V i → R) → Prop) : Prop := ∀ c : ∀ i, V i → Finset σ → R, (∀ T, P #T (c · · T)) → (∀ i v, Koszul.d (s i) (c i v) = 0) →
  ∃ b : ∀ i, V i → Finset σ → R, (∀ T, P #T (b · · T)) ∧ ∀ i v, Koszul.d (s i) (b i v) = c i v

theorem d_entry (s : σ → I → R) (c : Finset σ → ∀ i, V i → R) (T i v) : Koszul.d s c T i v = Koszul.d (s · i) (c · i v) T := by simp only [Koszul.d_apply, Finset.sum_apply]; rfl

theorem exact_iff {K : Γ → AddSubgroup (∀ i, V i → R)} {s : σ → I → R} {e g} : Exact K s (fun _ => e) g ↔ KoszulExactOn (fun i j => s j i) fun q v => v ∈ K (g + q • e) := by
  have mem (c) : c ∈ chains K (fun _ : σ => e) g ↔ ∀ T, c T ∈ K (g + #T • e) := forall_congr' (by simp)
  refine ⟨fun h c m z => ?_, fun h c m _ z => ?_⟩
  · obtain ⟨b, m, e⟩ := h _ ((mem _).2 m) (by simp) (by ext; simp [d_entry, z])
    exact ⟨fun i v T => b T i v, (mem _).1 m, fun i v => funext fun T => by rw [← d_entry, e]⟩
  · obtain ⟨b, m, e⟩ := h (fun i v T => c T i v) ((mem _).1 m) fun i v => funext fun T => by rw [← d_entry, z]; rfl
    exact ⟨_, (mem _).2 m, by ext; simp [d_entry, e]⟩

abbrev plain (x : σ → R) (h : Γ) : Cover R Γ σ := {x, h}

theorem good_of_koszulExactOn {K : Γ → AddSubgroup (∀ i, V i → R)} {x : σ → I → R} {h g} (H : ∀ m : ℕ, KoszulExactOn (fun i j => x j i ^ m) fun q v => v ∈ K (g + q • m • h)) :
    (plain x h).Good K g := Cover.good_of_exact fun m => by simpa using! exact_iff.2 (H m)

theorem Cover.Good.retract {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R' N] {x : σ → R} {x' : σ → R'} {K : Γ → AddSubgroup M}
    {L : Γ' → AddSubgroup N} {h g h' g'} (good : (plain x' h').Good L g') (f : M →+ N) (r : N →+ M) (hf : ∀ j v, f (x j • v) = x' j • f v) (hr : ∀ j v, r (x' j • v) = x j • r v)
    (mf : ∀ m : ℕ, ∀ v ∈ K (g + m • h), f v ∈ L (g' + m • h') ∧ r (f v) = v) (mr : ∀ m : ℕ, ∀ v ∈ L (g' + m • h'), r v ∈ K (g + m • h)) : (plain x h).Good K g := by
  intro m c hc _ z
  have pf (m : ℕ) (j v) : f (x j ^ m • v) = x' j ^ m • f v := by induction m <;> simp [pow_succ', mul_smul, *]
  have pr (m : ℕ) (j v) : r (x' j ^ m • v) = x j ^ m • r v := by induction m <;> simp [pow_succ', mul_smul, *]
  replace mf (T : Finset σ) := mf (#T * m) (c T) (by simpa [mul_smul] using hc T)
  obtain ⟨n, b, hb, e⟩ := good m (f <| c ·) (fun T => by simpa [mul_smul] using (mf T).1) (by simp) (funext fun T => (d_map f (pf m) c T).symm.trans (by rw [z]; simp))
  refine ⟨n, (r <| b ·), fun T => by simpa [mul_smul] using mr (#T * (m + n)) _ (by simpa [mul_smul] using hb T), funext fun T => ?_⟩
  have (S : Finset σ) (v) : r ((∏ j ∈ S, x' j) ^ n • v) = (∏ j ∈ S, x j) ^ n • r v := by induction S using Finset.induction_on <;> simp [mul_pow, mul_smul, *]
  exact (d_map r (pr _) b T).symm.trans (by rw [e]; simp [raise_apply, this, mf])

variable (X n Z) in
structure Coef where
  obj (V : I → Type) : X.G → AddSubgroup (∀ i, Z i × V i → X.A)
  pure {V g f} : f ∈ obj V g → ∀ i p, f i p ∈ X.deg ((n i : ℕ) • g)
  mul {V W : I → Type} [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] {g e f} {m : ∀ i, Matrix (V i) (W i) X.A} :
    f ∈ obj V g → Maps X n (fun i => (n i : ℕ) • e) m → (fun i p => ((f i ⟨p.1, ·⟩) ᵥ* m i) p.2) ∈ obj W (g + e)

variable [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] [∀ i, Fintype (W i)] [CardHasFewDigits (n ·) W] (x : X.System σ)

def times (m : ∀ i, Matrix (V i) (W i) R) : (∀ i, Z i × V i → R) →ₗ[I → R] ∀ i, Z i × W i → R :=
  ⟨⟨fun f i p => ((f i ⟨p.1, ·⟩) ᵥ* m i) p.2, fun _ _ => funext₂ fun _ _ => add_dotProduct ..⟩, fun c _ => funext₂ fun i _ => smul_dotProduct (c i) ..⟩

omit [∀ i, Fintype (W i)] in
theorem times_apply (m : ∀ i, Matrix (V i) (W i) R) (f i) (p : Z i × W i) : times m f i p = ((f i ⟨p.1, ·⟩) ᵥ* m i) p.2 := rfl

theorem times_times (m : ∀ i, Matrix (V i) (W i) R) (m' : ∀ i, Matrix (W i) (U i) R) (f : ∀ i, Z i × V i → R) : times m' (times m f) = times (fun i => m i * m' i) f :=
  funext₂ fun i p => congrFun (vecMul_vecMul (f i ⟨p.1, ·⟩) (m i) (m' i)) p.2

variable (n) in
abbrev cover := plain (fun j i => x.val j ^ (n i : ℕ)) x.deg

variable (n) in
structure Inverses (c : ℕ) (e : X.G) (f : ∀ i, Matrix (V i) (W i) X.A) : Prop where
  maps : Maps X n (fun i => (n i : ℕ) • e) f
  out (j) : ∃ H : ∀ i, Matrix (W i) (V i) X.A, Maps X n (fun i => (n i : ℕ) • (c • x.deg - e)) H ∧ ∀ i, f i * H i * f i = x.val j ^ (c * n i) • f i

variable {x} {c m : ℕ} {e a : X.G} {f : ∀ i, Matrix (V i) (W i) X.A} {𝒜 : Atlas X x.deg}

omit [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] in
theorem Maps.scalar [∀ i, DecidableEq (V i)] {r g} (h : Digits (n ·) r) (m : ∀ i, r i ∈ X.deg (g i)) : Maps X n g fun i => r i • (1 : Matrix (V i) (V i) X.A) :=
  ⟨.smul .one h, fun i v w => by by_cases v = w <;> simp [*]⟩

omit [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] in
theorem Maps.one [∀ i, DecidableEq (V i)] : Maps X n (fun _ => 0) fun i => (1 : Matrix (V i) (V i) X.A) := by simpa using Maps.scalar (.const 1) fun _ => X.one_mem

omit [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] [∀ i, Fintype (W i)] [CardHasFewDigits (n ·) W] in
theorem Maps.submatrix {g} (h : Maps X n g f) (v : ∀ i, U i → V i) (w : ∀ i, Z i → W i) : Maps X n g fun i => (f i).submatrix (v i) (w i) := ⟨h.1.submatrix .., fun i _ _ => h.2 i ..⟩

omit [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] [∀ i, Fintype (W i)] [CardHasFewDigits (n ·) W] in
theorem Maps.sub {g f'} (h : Maps X n g f) (k : Maps X n g f') : Maps X n g fun i => f i - f' i := ⟨h.1.sub k.1, fun i _ _ => sub_mem (h.2 i ..) (k.2 i ..)⟩

variable [Fintype σ]

omit [LinearOrder σ] in
theorem Splits.inverses (s : Splits n 𝒜 f) (m : Maps X n (fun i => (n i : ℕ) • e) f) (irr : ∀ j, x.val j ∈ X.irr.radical) : ∀ᶠ c in atTop, Inverses n x c e f :=
  (eventually_all.2 fun j => s.eventually m (.smul .refl e) (irr j) (x.mem j)).mono fun _ h => ⟨m, by simpa only [smul_sub]⟩

namespace Coef
variable (C : Coef X n Z)

variable (x a) in
def Regular : Prop := ∀ V (m : ℕ), (cover n x).Good (C.obj V) (a + m • x.deg)

omit [Fintype σ] [LinearOrder σ] in
theorem acts : (cover n x).Acts (C.obj V) := ⟨fun j g v m => by
  classical
  simpa [vecMul_smul] using! C.mul m (.scalar (.power (x.val j) .refl) fun _ => X.pow_mem (x.mem j) _), .one⟩

variable {C}

theorem Regular.good (r : C.Regular x a) (s : Inverses n x c e f) (l : Fintype.card σ * c ≤ m) : (cover n x).Good (kernel (C.obj V) (times f)) (a + m • x.deg) := by
  suffices ∀ p q, Fintype.card σ ≤ p + q → p * c ≤ m → (cover n x).Good (kernel (C.obj V) (times f)) (a + m • x.deg) (q + 1) from
    (this _ 0 le_rfl l).of_le (r V m) (fun _ => inf_le_left) (C.acts.kernel _)
  clear l
  intro p q le l
  induction p generalizing q m e V W with
  | zero => exact fun m c _ low _ => ⟨0, 0, zero_mem _, by simp [show c = 0 from funext fun T => low T (by have := T.card_le_univ; omega)]⟩
  | succ p ih =>
    classical
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show c ≤ m by nlinarith)
    choose H maps eq using s.out
    let P (j i) := x.val j ^ (c * n i) • 1 - f i * H j i
    have hP (j) : Maps X n (fun i => (n i : ℕ) • c • x.deg) (P j) :=
      ((Maps.scalar (.power _ (.times c)) fun _ => X.pow_mem (x.mem j) _).cast).sub (s.maps.mul (maps j))
    have zero (j i) : P j i * f i = 0 := by simp [P, Matrix.sub_mul, eq]
    let g (i) : Matrix (σ × V i) (V i) X.A := .of fun p => P p.1 i p.2
    let ι (j i) := (1 : Matrix (σ × V i) (σ × V i) X.A).submatrix (j, ·) id
    have hg : Maps X n _ g := ⟨.blocks (hP · |>.1) fun _ p q => ⟨p.1, p.2, q, rfl⟩, fun i p => (hP p.1).2 i p.2⟩
    have ιg (j i) : ι j i * g i = P j i := one_submatrix_mul _ (.refl _) _
    have gf (i) : g i * f i = 0 := Matrix.ext fun p => congrFun (congrFun (zero p.1 i) p.2)
    refine Cover.Onto.good (M := (C.obj _ <| · + -(c • x.deg))) (f := times g) ⟨fun h => ⟨by simpa using! C.mul h hg, ?_⟩, fun _ _ j v h => ⟨c, times (ι j) v, ?_, ?_⟩⟩
      (Cover.good_twist.2 (by convert r (σ × V ·) m using 1; module)) ((Cover.good_twist (K := kernel (C.obj _) (times g))).2 ?_) (C.acts.twist _)
    · exact (times_times ..).trans (by ext; simp [gf, times_apply])
    · convert! C.mul (e := 0) h.1 ((Maps.one.submatrix _ _).cast : Maps X n _ (ι j)) using 2; dsimp only; module
    · rw [times_times]; ext i ⟨z, p⟩
      simp [ιg, times_apply, P, vecMul_sub, vecMul_smul, ← vecMul_vecMul, show (v i ⟨z, ·⟩) ᵥ* f i = 0 from funext fun w => congrFun₂ h.2 i (z, w), ← pow_mul']
    · convert ih (m := m) ⟨hg, fun j => ⟨ι j, (Maps.one.submatrix _ _).cast, fun i => by simp [Matrix.mul_assoc _ (ι j i), ιg, P, Matrix.mul_sub, ← Matrix.mul_assoc _ (f i), gf]⟩⟩
        (q + 1) (by omega) (by linarith) using 1
      module

theorem Regular.lift (r : C.Regular x a) (r' : C.Regular x (a + e)) (s : Inverses n x c e f) (irr : ∀ j, x.val j ∈ X.irr.radical) (l : Fintype.card σ * c ≤ m)
    {v} (h : v ∈ C.obj W (a + m • x.deg + e)) (mem : ∀ i z α, 𝒜.π α ∘ (v i ⟨z, ·⟩) ∈ 𝒜.range (f i) α) : ∃ y ∈ C.obj V (a + m • x.deg), times f y = v := by
  let N : Submodule (I → X.A) (∀ i, Z i × W i → X.A) := ⟨⟨⟨{v | ∀ i z α, 𝒜.π α ∘ (v i ⟨z, ·⟩) ∈ 𝒜.range (f i) α},
    fun a b i z α => by convert add_mem (a i z α) (b i z α); ext; simp⟩, fun i z α => ⟨0, by ext; simp⟩⟩,
    fun c _ a i z α => by convert Submodule.smul_mem _ (𝒜.π α (c i)) (a i z α); ext; simp⟩
  obtain ⟨B, cancel⟩ := (eventually_all.2 fun α => (𝒜.chart α).exists_pow).exists
  have acts := (C.acts (x := x) (V := W)).twist e
  suffices o : (cover n x).Onto (times f) (C.obj V) (fun g => C.obj W (g + e) ⊓ N.toAddSubgroup) (a + m • x.deg) by
    simpa using o.onto (r V m) ((r.good s l).mono (by simp)) (Cover.good_twist.2 (add_right_comm a e _ ▸ r' W m)) (fun _ => inf_le_left) C.acts
      ⟨fun j _ _ h => ⟨acts.x j h.1, N.smul_mem _ h.2⟩, .one⟩ ⟨h, mem⟩
  refine ⟨fun {_ v} h => ⟨C.mul h s.maps, fun i z α => ⟨_, (Chart.vecMul _ (v i ⟨z, ·⟩) (f i)).symm⟩⟩, fun _ _ j v h => ?_⟩
  obtain ⟨H, maps, eq⟩ := s.out j
  obtain ⟨p, pow⟩ := Ideal.radical_le_radical_iff.2 (𝒜.irr_le B) (irr j)
  have y := C.mul h.1 maps
  refine ⟨p + c, _, ((C.acts (x := x)).x j |>.pow p).mem y (by dsimp only; module), ?_⟩
  rw [map_smul, pow_add, mul_smul, one_mul, ← sub_eq_zero, ← smul_sub]
  ext i ⟨z, w⟩
  have deg := C.pure (sub_mem (C.mul y s.maps) (((C.acts (x := x)).x j |>.pow c).mem h.1 (by dsimp only; module))) i (z, w)
  refine (Ideal.span_le (I := (LinearMap.toSpanSingleton X.A X.A _).ker)).2 (Set.range_subset_iff.2 fun α => cancel α _ _ deg ?_)
    (Ideal.mem_of_dvd _ (pow_dvd_pow_of_dvd (dvd_pow_self _ (n i).ne_zero) p) pow)
  obtain ⟨b, hb⟩ := h.2 i z α
  have : 𝒜.π α ∘ ((v i ⟨z, ·⟩) ᵥ* H i ᵥ* f i) = 𝒜.π α (x.val j ^ (c * n i)) • 𝒜.π α ∘ (v i ⟨z, ·⟩) := by
    simp only [Chart.vecMul, ← hb, vecMulLinear_apply]
    rw [vecMul_vecMul b, vecMul_vecMul, ← Matrix.map_mul, ← Matrix.map_mul, eq, Chart.smul, vecMul_smul]
  simpa [sub_eq_zero, ← pow_mul', -vecMul_vecMul] using congrFun this w

variable (X n Z) in
def free : Coef X n Z where
  obj V g := ⟨⟨⟨{f | Digits₁ (n ·) f ∧ ∀ i p, f i p ∈ X.deg ((n i : ℕ) • g)}, fun a b => ⟨a.1.add b.1, fun i p => add_mem (a.2 i p) (b.2 i p)⟩⟩, .zero, fun _ _ => zero_mem _⟩,
    fun a => ⟨.of fun _ _ => (a.1.seq ..).neg, fun i p => neg_mem (a.2 i p)⟩⟩
  pure h := h.2
  mul {V _ _ s _ _ _ _} h m := ⟨.of fun e _ => .univ_sum ((h.1.seq ..).mul (m.1.seq ..)) (s.1.comp e), fun i p => smul_add (n i : ℕ) (_ : X.G) _ ▸ (m.2 i).vecMul (fun _ => h.2 ..) p.2⟩

end Coef
end Arakelov.Digit
