import Gln.GaussianModel.Arakelov.Digits.Charts
import Gln.GaussianModel.Arakelov.Digits.AdmissibleLinearMaps

noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
variable {k I J σ : Type} [CommRing k] {X : Variety k} {h g g' : X.G} {n : I → ℕ+}

section
variable {U V W : Type}

variable (X) in
def Pure (g : X.G) (f : Matrix V W X.A) : Prop := ∀ v w, f v w ∈ X.deg g

theorem Pure.vecMul [Fintype V] {f : Matrix V W X.A} (b : Pure X g' f) {v : V → X.A} (a : ∀ p, v p ∈ X.deg g) (w) : (v ᵥ* f) w ∈ X.deg (g + g') :=
  sum_mem fun _ _ => X.mul_mem (a _) (b ..)

theorem Pure.mul [Fintype V] {f : Matrix U V X.A} {f' : Matrix V W X.A} {e} (a : Pure X g f) (b : Pure X g' f') (eq : g + g' = e := by module) : Pure X e (f * f') :=
  eq ▸ fun p => b.vecMul (a p)

theorem Chart.vecMul [Fintype V] (χ : Chart X h) (v) (f : Matrix V W X.A) : χ.π ∘ (v ᵥ* f) = (χ.π ∘ v) ᵥ* f.map χ.π := funext (χ.π.toRingHom.map_vecMul f v)

theorem Chart.smul (χ : Chart X h) (a : X.A) (f : Matrix V W X.A) : (a • f).map χ.π = χ.π a • f.map χ.π := by ext; simp

variable (𝒜 : Atlas X h)

abbrev Atlas.R (α) := (𝒜.chart α).R
abbrev Atlas.π (α) := (𝒜.chart α).π
abbrev Atlas.s (α) := (𝒜.chart α).s

variable (V) in
abbrev Atlas.Sub := ∀ α, Submodule (𝒜.R α) (V → 𝒜.R α)

abbrev Atlas.lin [Fintype V] (α) (f : Matrix V W X.A) := (f.map (𝒜.π α)).vecMulLinear

abbrev Atlas.range [Fintype V] (f : Matrix V W X.A) : 𝒜.Sub W := fun α => (𝒜.lin α f).range

abbrev Atlas.comap [Fintype V] (f : Matrix V W X.A) (K : 𝒜.Sub W) : 𝒜.Sub V := fun α => (K α).comap (𝒜.lin α f)

abbrev Atlas.ker [Fintype V] (f : Matrix V W X.A) : 𝒜.Sub V := 𝒜.comap f ⊥

variable {𝒜} {K L : 𝒜.Sub V} {f : Matrix U V X.A}

def IsSheaf (K : 𝒜.Sub V) : Prop := ∀ α β g (v : V → X.A), (∀ p, v p ∈ X.deg g) → 𝒜.π α ∘ v ∈ K α → ∀ᶠ c : ℕ in atTop, 𝒜.π β (𝒜.s α).val ^ c • 𝒜.π β ∘ v ∈ K β

namespace IsSheaf
theorem top : IsSheaf (⊤ : 𝒜.Sub V) := by simp [IsSheaf]

theorem bot [X.Projective] : IsSheaf (⊥ : 𝒜.Sub V) := fun α β g v m z =>
  (𝒜.chart α).exists_pow.mono fun _ e => funext fun p => by simpa using congr(𝒜.π β $(e g _ (m p) (congrFun z p)))

theorem inf (a : IsSheaf K) (b : IsSheaf L) : IsSheaf (K ⊓ L) := fun α β g v m z => (a α β g v m z.1).and (b α β g v m z.2)

theorem comap [Fintype U] (a : IsSheaf K) (b : Pure X g f) : IsSheaf (𝒜.comap f K) := fun α β _ v m z => by
  simpa [Chart.vecMul, -eventually_atTop] using a α β _ _ (b.vecMul m) (by simpa [Chart.vecMul] using z)

end IsSheaf
end

variable [X.Projective] {U V W : I → Type}

namespace Chart
variable (χ : Chart X h)

theorem exists_cofactor {b} (m : b ∈ X.deg g) (unit : IsUnit (χ.π b)) : ∀ᶠ N : ℕ in atTop, ∃ a ∈ X.deg (N • χ.s.deg - g), b * a = χ.s.val ^ N := by
  obtain ⟨q, e⟩ := χ.desc χ.s.Away (IsScalarTower.toAlgHom ..) (IsLocalization.Away.algebraMap_isUnit _)
  obtain ⟨w, u, e⟩ := e g
  obtain ⟨N, dvd⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := χ.s.Away) χ.s.val).1 ((congrArg IsUnit (e b m)).mpr (u.mul (unit.map q)))
  refine (eventually_ge_atTop N).mono fun N l => ?_
  obtain ⟨a, e⟩ := dvd.trans (pow_dvd_pow _ l)
  exact ⟨_, X.O.proj_mem _ a, (X.O.proj_smul m ..).symm.trans ((congrArg _ e.symm).trans (X.O.proj_of_mem (X.pow_mem χ.s.mem N)))⟩

theorem eventually_lift_pow {r : I → χ.R} (hr : Digits (n ·) r) {g : I → X.G} (s : ShortDeg (n ·) g) :
    ∀ᶠ N : ℕ in atTop, χ.Lifts (n ·) (fun i => g i + (N * n i) • χ.s.deg) fun i => χ.π χ.s.val ^ (N * n i) * r i := by
  have pow {g a e} (m : a ∈ X.deg g) (s : Short (n ·) e) : χ.Lifts (n ·) (fun i => e i • g) fun i => χ.π a ^ e i := ⟨_, .power a s, fun _ => ⟨X.pow_mem m _, by simp⟩⟩
  obtain ⟨c, ⟨w, ⟨-, v, hv, inv⟩, p⟩, b, mb, ub⟩ := ((χ.eventually_pad s).and (χ.pad 0)).exists
  obtain ⟨M, a, ma, ea⟩ := (χ.exists_cofactor mb ub).exists
  obtain ⟨S, H⟩ := ((hv.mul (.power (χ.π b) .refl)).mul hr).lift_pow χ.π.toRingHom
  obtain ⟨C, H⟩ := H.exists
  have frac (r) : ∀ᶠ N : ℕ in atTop, ∃ a ∈ X.deg (N • χ.s.deg), χ.π a = χ.π (χ.s.val ^ N) * r :=
    have ⟨_, _, a, _, b, u, e⟩ := χ.frac r
    (χ.exists_cofactor b u).mono fun _ ⟨_, m, k⟩ => ⟨_, X.mul_mem a m, by simp [← k, e, mul_right_comm]⟩
  obtain ⟨B, q⟩ := (S.eventually_all.2 fun r _ => frac r).exists
  obtain ⟨f, hf, q⟩ := H ((X.deg (B • χ.s.deg)).restrictScalars ℤ) _ (X.pow_mem χ.s.mem B) q
  have le (e) (j : ℕ) : (X.deg e).restrictScalars ℤ ^ j ≤ (X.deg (j • e)).restrictScalars ℤ := by
    induction j with
    | zero => simpa [Submodule.one_le] using X.one_mem
    | succ j ih => exact Submodule.mul_le.2 fun _ a _ b => X.mul_mem (ih a) b (succ_nsmul ..).symm
  refine (eventually_ge_atTop (M + 2 * (B * C))).mono fun N l => ?_
  choose t e using fun i => Nat.exists_eq_add_of_le (show M * n i + B * C * (n i + 1) ≤ N * n i by nlinarith [Nat.mul_le_mul_left (B * C) (n i).pos])
  convert (((p.mul (pow ma .refl) fun _ => rfl).mul ⟨f, hf, fun i => (q i).imp_left (le _ _ ·)⟩ fun _ => rfl).mul
    (pow (e := t) χ.s.mem ((Short.times N).mono (by simp [e]))) fun _ => rfl) using 2 with i i
  · rw [e]; module
  · rw [e, pow_add, pow_add, pow_mul _ M, ← map_pow _ _ M, ← ea, ← mul_one (_ * r i), ← inv i]; simp; ring

theorem eventually_block {r : ∀ i, Matrix (V i) (W i) χ.R} (hr : Digits₂ (n ·) r) {g : I → X.G} (s : ShortDeg (n ·) g) (C : ℕ) : ∀ᶠ c : ℕ in atTop,
    ∃ (w : I → χ.R) (f : ∀ i, Matrix (V i) (W i) X.A), Units (n ·) w ∧ Digits₂ (n ·) f ∧ ∀ i, Pure X (g i + (n i : ℕ) • c • h) (f i) ∧ (f i).map χ.π = w i • r i ∧
      ∃ g f', Pure X g f' ∧ f i = χ.s.val ^ C • f' :=
  (χ.eventually_matrix hr (s.sub (.const (C • χ.s.deg)))).mono fun c ⟨w, u, f, hf, m, e⟩ => ⟨_, _, (Units.power χ.unit (.const C)).mul u, hf.smul (.const (χ.s.val ^ C)),
    fun i => ⟨fun v w => X.mul_mem (X.pow_mem χ.s.mem C) (m i v w) (by module), by ext v w; simpa [mul_assoc] using congr(χ.π χ.s.val ^ C * $(e i) v w), _, _, m i, rfl⟩⟩

instance : IsNoetherianRing χ.R := have := Projective.noetherian X; Algebra.FiniteType.isNoetherianRing k _

end Chart

theorem eventually_cancel {R : Type} [CommRing R] [IsNoetherianRing R] (s : R) : ∀ᶠ C : ℕ in atTop, ∀ (c : ℕ) a, s ^ c * a = 0 → s ^ C * a = 0 :=
  (LinearMap.eventually_iSup_ker_pow_eq (LinearMap.mulLeft R s)).mono fun _ top c a z => by simpa using top.le (Submodule.mem_iSup_of_mem c (b := a) (by simpa using z))

section
variable {𝒜 : Atlas X h} {U V : Type} [Fintype U] {f : Matrix U V X.A}

theorem IsSheaf.range (b : Pure X g f) : IsSheaf (𝒜.range f) := by
  rintro α β g' v m ⟨r, e⟩
  obtain ⟨N, y, -, p⟩ := ((𝒜.chart α).eventually_lift_pow (n := fun _ => 1) (.finite r id) (.const (g' - g))).exists
  simp only [PNat.val_ofNat, mul_one, id] at p
  have eq (β) : 𝒜.π β ∘ (y ᵥ* f - (𝒜.s α).val ^ N • v) = 𝒜.lin β f (𝒜.π β ∘ y) - 𝒜.π β (𝒜.s α).val ^ N • 𝒜.π β ∘ v := by ext; simp [← Chart.vecMul]
  rw [← map_add_atTop_eq_nat N]
  refine (IsSheaf.bot α β _ (y ᵥ* f - (𝒜.s α).val ^ N • v) (fun q => sub_mem (b.vecMul (p · |>.1) q) (X.mul_mem (X.pow_mem (𝒜.s α).mem N) (m q) (by module))) ?_).mono
    fun c z => ⟨𝒜.π β (𝒜.s α).val ^ c • 𝒜.π β ∘ y, by simpa [eq, smul_sub, sub_eq_zero, pow_add, mul_smul] using z⟩
  rw [eq, show 𝒜.π α ∘ y = 𝒜.π α (𝒜.s α).val ^ N • r from funext (p · |>.2), map_smul, e]; exact sub_self _

theorem IsSheaf.kills {K : 𝒜.Sub U} (s : IsSheaf K) {α β v} {C : ℕ} (cancel : ∀ (c : ℕ) a, 𝒜.π β (𝒜.s α).val ^ c * a = 0 → 𝒜.π β (𝒜.s α).val ^ C * a = 0)
    (b : Pure X g f) (zero : ∀ v ∈ K α, 𝒜.lin α ((𝒜.s α).val ^ C • f) v = 0) (m : v ∈ K β) : 𝒜.lin β ((𝒜.s α).val ^ C • f) v = 0 := by
  have eq (β v) : 𝒜.lin β ((𝒜.s α).val ^ C • f) v = 𝒜.π β (𝒜.s α).val ^ C • 𝒜.lin β f v := by
    rw [Atlas.lin, Chart.smul]; simp [vecMul_smul]
  obtain ⟨w, g', y, unit, deg, e⟩ := (𝒜.chart β).exists_vector v
  obtain ⟨c, m⟩ := (s β α g' y deg (e ▸ Submodule.smul_mem _ _ m)).exists
  have eq' (δ) : 𝒜.π δ ∘ ((𝒜.s β).val ^ c • y ᵥ* f) = 𝒜.lin δ f (𝒜.π δ (𝒜.s β).val ^ c • 𝒜.π δ ∘ y) := by ext; simp [← Chart.vecMul]
  obtain ⟨c', z⟩ := (IsSheaf.bot α β _ ((𝒜.s β).val ^ c • y ᵥ* f) (fun q => X.mul_mem (X.pow_mem (𝒜.s β).mem c) (b.vecMul deg q) rfl)
    ((eq' α).trans (((𝒜.chart α).unit.pow C).smul_eq_zero.1 ((eq ..).symm.trans (zero _ m))))).exists
  rw [eq', e, smul_smul, map_smul, smul_comm] at z
  exact (eq ..).trans (funext fun q => cancel c' _ (congrFun ((((𝒜.chart β).unit.pow c).mul unit).smul_eq_zero.1 z) q))
end

variable {𝒜 : Atlas X h} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [CardHasFewDigits (n ·) U] [CardHasFewDigits (n ·) V] [CardHasFewDigits (n ·) W]
  {K : ∀ i, 𝒜.Sub (V i)} {g : I → X.G} {f : ∀ i, Matrix (V i) (W i) X.A}

variable (n) in
structure IsBundle (K : ∀ i, 𝒜.Sub (V i)) : Prop where
  sheaf (i) : IsSheaf (K i)
  framed (α) : Framed (n ·) (K · α)

variable (X n) in
structure Maps (g : I → X.G) (f : ∀ i, Matrix (V i) (W i) X.A) : Prop where
  digits : Digits₂ (n ·) f
  forms (i) : Pure X (g i) (f i)

theorem Maps.mul {g' e : I → X.G} {f' : ∀ i, Matrix (W i) (U i) X.A} (a : Maps X n g f) (b : Maps X n g' f') (eq : ∀ i, g i + g' i = e i := by intro; module) :
    Maps X n e fun i => f i * f' i := ⟨a.1.mul b.1, fun i => (a.2 i).mul (b.2 i) (eq i)⟩

theorem Maps.cast {e : I → X.G} (a : Maps X n g f) (eq : ∀ i, g i = e i := by intro; module) : Maps X n e f := funext eq ▸ a

variable (n 𝒜) in
def Splits (f : ∀ i, Matrix (V i) (W i) X.A) : Prop :=
  ∀ α, ∃ s : ∀ i, (W i → 𝒜.R α) →ₗ[𝒜.R α] V i → 𝒜.R α, Tidy (n ·) (s ·) ∧ ∀ i v, 𝒜.lin α (f i) (s i (𝒜.lin α (f i) v)) = 𝒜.lin α (f i) v

theorem Maps.tidy (m : Maps X n g f) (α) : Tidy (n ·) fun i => 𝒜.lin α (f i) := .vecMul (m.1.map _)

theorem Atlas.lin_mul {U V W : Type} [Fintype U] [Fintype V] (f : Matrix U V X.A) (g : Matrix V W X.A) (α v) : 𝒜.lin α (f * g) v = 𝒜.lin α g (𝒜.lin α f v) := by
  simp [Matrix.map_mul]

namespace IsBundle
theorem top : IsBundle n fun i => (⊤ : 𝒜.Sub (V i)) := ⟨fun _ => .top, fun _ => .top⟩
omit [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] in
theorem bot : IsBundle n fun i => (⊥ : 𝒜.Sub (V i)) := ⟨fun _ => .bot, fun _ => .bot⟩
omit [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] in
theorem comp (b : IsBundle n K) (e : J → I) : IsBundle (n <| e ·) (K <| e ·) := ⟨fun _ => b.1 _, fun α => (b.2 α).comp e⟩

variable (b : IsBundle n K)
include b

theorem eventually_range (s : ShortDeg (n ·) g) : ∀ᶠ c : ℕ in atTop, ∃ f : ∀ i, Matrix (𝒜.ι × V i) (V i) X.A,
    Maps X n (fun i => g i + (n i : ℕ) • c • h) f ∧ Splits n 𝒜 f ∧ ∀ i, 𝒜.range (f i) = K i := by
  classical
  obtain ⟨C, cancel⟩ := (eventually_all.2 fun α => eventually_all.2 fun β => eventually_cancel (𝒜.π β (𝒜.s α).val)).exists
  choose P tidy mem fix using fun α => (b.2 α).proj
  choose r hr eq using fun α => (tidy α).matrix
  refine (eventually_all.2 fun α => (𝒜.chart α).eventually_block (hr α) s C).mono fun c H => ?_
  choose w f unit hf deg loc g' f' deg' dvd using H
  let F (i) : Matrix (𝒜.ι × V i) (V i) X.A := .of fun p => f p.1 i p.2
  have le (i β v) : 𝒜.lin β (F i) v ∈ K i β := by
    rw [vecMulLinear_apply, vecMul_eq_sum]
    refine sum_mem fun ⟨α, p⟩ _ => Submodule.smul_mem _ _ ?_
    have e (β) : (f α i).map (𝒜.π β) p = 𝒜.π β (𝒜.s α).val ^ C • 𝒜.π β ∘ f' α i p := by ext; simp [dvd]
    obtain ⟨c, m⟩ := (b.1 i α β _ _ (deg' α i p) ((Submodule.smul_mem_iff_of_isUnit _ ((𝒜.chart α).unit.pow C)).1 (by
      rw [← e, loc]; exact Submodule.smul_mem _ _ (by simpa [← eq] using! mem α i (Pi.single p 1))))).exists
    convert mem β i (𝒜.π β (𝒜.s α).val ^ C • 𝒜.π β ∘ f' α i p)
    exact (e β).trans (funext fun q => by
      simpa [mul_sub, sub_eq_zero] using cancel α β c (𝒜.π β (f' α i p q) - P β i (𝒜.π β ∘ f' α i p) q) (by simpa [mul_sub, sub_eq_zero] using (congrFun (fix β i _ m) q).symm))
  have sec (α) : ∃ s : ∀ i, _ →ₗ[𝒜.R α] _, Tidy (n ·) (s ·) ∧ ∀ i, ∀ v ∈ K i α, 𝒜.lin α (F i) (s i v) = v := by
    obtain ⟨v, hv, inv⟩ := (unit α).inv
    refine ⟨fun i => vecMulLinear (v i • (1 : Matrix (𝒜.ι × V i) _ _).submatrix (α, ·) id), .vecMul ((Digits₂.one.submatrix ..).smul hv), fun i y m => ?_⟩
    simp only [vecMulLinear_apply, vecMul_vecMul, Matrix.smul_mul]
    refine (congrArg (fun f => y ᵥ* (v i • f)) ((one_submatrix_mul (α, ·) (.refl _) ((F i).map (𝒜.π α))).trans (loc α i))).trans ?_
    rw [smul_smul, inv, one_smul, eq, fix α i y m]
  exact ⟨F, ⟨.blocks hf fun _ p q => ⟨p.1, p.2, q, rfl⟩, fun i p => deg p.1 i p.2⟩, fun α => (sec α).imp fun _ p => ⟨p.1, fun i v => p.2 i _ (le ..)⟩,
    fun i => funext fun α => le_antisymm (by rintro _ ⟨v, rfl⟩; exact le ..) fun v m => ⟨_, (sec α).choose_spec.2 i v m⟩⟩

theorem eventually_ker (s : ShortDeg (n ·) g) : ∀ᶠ c : ℕ in atTop, ∃ f : ∀ i, Matrix (V i) (𝒜.ι × V i) X.A,
    Maps X n (fun i => g i + (n i : ℕ) • c • h) f ∧ Splits n 𝒜 f ∧ ∀ i, 𝒜.ker (f i) = K i := by
  obtain ⟨C, cancel⟩ := (eventually_all.2 fun α => eventually_all.2 fun β => eventually_cancel (𝒜.π β (𝒜.s α).val)).exists
  choose P tidy mem fix using fun α => (b.2 α).proj
  choose r hr eq using fun α => Tidy.matrix (f := fun i => 1 - P α i) (Tidy.id.sub (tidy α))
  refine (eventually_all.2 fun α => (𝒜.chart α).eventually_block (hr α) s C).mono fun c H => ?_
  choose w f unit hf deg loc g' f' deg' dvd using H
  let F (i) : Matrix (V i) (𝒜.ι × V i) X.A := .of fun p q => f q.1 i p q.2
  have zero (i β v) (m : v ∈ K i β) : 𝒜.lin β (F i) v = 0 := funext fun ⟨α, q⟩ => congrFun (a := q) <| show 𝒜.lin β (f α i) v = 0 by
    rw [dvd]
    exact (b.1 i).kills (cancel α β) (deg' α i) (fun v m => by simp [← dvd, loc, vecMul_smul, eq, fix α i v m]) m
  have sec (α) : ∃ s : ∀ i, _ →ₗ[𝒜.R α] _, Tidy (n ·) (s ·) ∧ ∀ i v, s i (𝒜.lin α (F i) v) = v - P α i v := by
    obtain ⟨v, hv, inv⟩ := (unit α).inv
    refine ⟨fun i => v i • .funLeft _ _ (α, ·), (Tidy.index _).smul hv, fun i y => show v i • y ᵥ* (f α i).map _ = _ from ?_⟩
    simp [loc, vecMul_smul, smul_smul, inv, eq]
  exact ⟨F, ⟨.blocks hf fun _ p q => ⟨q.1, p, q.2, rfl⟩, fun i p q => deg q.1 i p q.2⟩,
    fun α => (sec α).imp fun _ p => ⟨p.1, fun i v => by rw [p.2, map_sub, zero _ _ _ (mem ..), sub_zero]⟩,
    fun i => funext fun α => le_antisymm (fun v (z : _ = _) => sub_eq_zero.1 (((sec α).choose_spec.2 i v).symm.trans (by rw [z, map_zero])) ▸ mem α i v) (zero i α)⟩

end IsBundle

namespace Splits
variable (s : Splits n 𝒜 f) (m : Maps X n g f)
include s m

theorem ker : IsBundle n (𝒜.ker <| f ·) := ⟨fun i => IsSheaf.bot.comap (m.2 i), fun α => have ⟨s, t, e⟩ := s α
  Framed.top.retract (fun i => .id - s i ∘ₗ 𝒜.lin α (f i)) (fun _ => .id) (Tidy.id.sub (t.comp (m.tidy α))) .id
    (fun i v _ => (map_sub ..).trans (sub_eq_zero.2 (e i v).symm)) (by simp +contextual)⟩

theorem range : IsBundle n (𝒜.range <| f ·) := ⟨fun i => .range (m.2 i), fun α => have ⟨s, t, e⟩ := s α
  Framed.top.retract _ s (m.tidy α) t (fun _ v _ => ⟨v, rfl⟩) fun i _ ⟨v, k⟩ => ⟨trivial, k ▸ e i v⟩⟩

theorem eventually (short : ShortDeg (n ·) g) {z} (irr : z ∈ X.irr.radical) (deg : z ∈ X.deg h) : ∀ᶠ c : ℕ in atTop,
    ∃ H : ∀ i, Matrix (W i) (V i) X.A, Maps X n (fun i => (n i : ℕ) • c • h - g i) H ∧ ∀ i, f i * H i * f i = z ^ (c * n i) • f i := by
  classical
  choose s tidy split using s
  choose r hr eq using fun α => (tidy α).matrix
  obtain ⟨N, pos, H⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun α =>
    (𝒜.chart α).exists_pow.and ((𝒜.chart α).eventually_lift_pow (n := fun p : Σ i, W i × V i => n p.1) (digits₂_iff.1 (hr α)) (short.neg.comp _)))).exists
  choose cancel H hH mem loc using H
  let M (α i) : Matrix (W i) (V i) X.A := .of fun w v => H α ⟨i, w, v⟩
  have key (α i) : (𝒜.s α).val ^ (N * n i) • (f i * M α i * f i) = (𝒜.s α).val ^ (2 * N * n i) • f i := by
    have : (f i * M α i * f i).map (𝒜.π α) = 𝒜.π α (𝒜.s α).val ^ (N * n i) • (f i).map (𝒜.π α) := by
      simp only [Matrix.map_mul, show (M α i).map (𝒜.π α) = 𝒜.π α (𝒜.s α).val ^ (N * n i) • r α i from Matrix.ext fun _ _ => loc .., Matrix.mul_smul, Matrix.smul_mul]
      exact congrArg _ (ext_iff_vecMul.2 fun v => by simpa [← vecMul_vecMul, eq] using split α i v)
    ext v w
    have := cancel α _ ((f i * M α i * f i) v w - (𝒜.s α).val ^ (N * n i) * f i v w) (sub_mem (((m.2 i).mul (f' := M α i) (g' := -g i + (N * n i) • (𝒜.s α).deg) (fun w v => mem α ⟨i, w, v⟩) rfl).mul (m.2 i) rfl v w)
      (X.mul_mem (X.pow_mem (𝒜.s α).mem _) (m.2 i v w) (by module))) (by simpa [sub_eq_zero, -Matrix.map_mul] using congrFun₂ this v w)
    obtain ⟨a, e⟩ := pow_dvd_pow (𝒜.s α).val (Nat.le_mul_of_pos_right N (n i).pos)
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc 2, two_mul, add_mul, pow_add, e] at this ⊢
    linear_combination a * this
  refine (eventually_radical (Ideal.radical_le_radical_iff.2 (𝒜.irr_le (2 * N)) irr) .refl (n · |>.pos)).mono fun c ⟨a, ha, e⟩ => ?_
  refine ⟨fun i => ∑ α, X.O.proj ((c * n i) • h - (2 * N * n i) • (𝒜.s α).deg) (a α i) • (𝒜.s α).val ^ (N * n i) • M α i,
    ⟨.sum fun α => (Digits₂.smul (a := M α) (digits₂_iff.2 (hH α)) (.power _ (.times N))).smul ((ha α).proj _), fun i w v => ?_⟩, fun i => ?_⟩
  · rw [Matrix.sum_apply]
    exact sum_mem fun α _ => X.mul_mem (X.O.proj_mem ..) (X.mul_mem (X.pow_mem (𝒜.s α).mem _) (mem α ⟨i, w, v⟩) rfl) (by module)
  rw [← X.O.proj_of_mem (X.pow_mem deg (c * n i)), e, map_sum, sum_smul, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun α _ => ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, key]
  rw [smul_smul, ← pow_mul]
  exact congrArg (· • f i) (X.O.proj_smul_right (X.pow_mem (𝒜.s α).mem _) ..).symm

end Splits
end Arakelov.Digit
