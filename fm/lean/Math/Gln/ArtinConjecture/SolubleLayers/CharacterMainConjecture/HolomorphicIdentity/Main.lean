import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.BoundedHolomorphicRing
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.CriticalTwistsDense
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Induced
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Shapiro
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.GaloisFormGerms
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Epsilon.Dominant
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.LinesDual
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}
  {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] {k k' : GQ → Finset ℤ} {a a' : GQ → ℤ} {χ η : Z.Twist L}
open Expansion P.Disc

variable (S) in
def HasXi (fr : Frame (.flip F τ) K) (ψ : Z.Twist K) (Q : ι → Marked p) : Prop :=
  letI O := nice (S ∪ primes K Q) F.mix (hyper (S ∪ primes K Q) F τ ψ)
  ∃ (e : O) (D : Finset ι → O) (u : AddChar (GQ → ℤ) (𝕌 p)) (μ : Polynomial O), μ.Monic ∧ atPt ψ e ≠ 0 ∧
    IsNum (.ofChar ψ.toMonoidHom) (rankOneFlipCocycles S (S ∪ primes K Q) fr ψ) Q 1 (fun J => atPt ψ (D J)) ∧
    ∀ χ ∈ hyper (S ∪ primes K Q) F τ ψ, ∀ k S' χ' v, (Typ.flip F τ).Crit k → IsAlgSeq B (S ∪ primes K Q) χ k S' χ' → fr.BK .univ χ 0 →
      Ultra.HasLim (fun m => (Typ.flip F τ).val (fixedGrp K) (S' m) (B.P false) (χ' m)) v → ∃ x, Root (atPt χ) μ x ∧
        atPt χ e * v = u k * x * form (fun J => atPt χ (D J)) (fun i => emb (χ (inK _ (Q i).τ)).1 - 1) fun i => 1 - emb (χ (inK _ (Q i).φ)).1

variable (F) in
def AllHasXi : Prop := ∀ τ (K : LimitField p), F.Induces τ → IsFixedField K.toSubgroup → (Typ.flip F τ).Over K → (∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) →
  ∀ (fr : Frame (.flip F τ) K) S ψ, IsLevel K S → IsPt S ψ → fr.Hyp (B.P false) ψ → B.wt ψ τ + B.wt ψ (Qb.conj * τ) = 1 → B.wt ψ τ ≠ B.wt ψ (Qb.conj * τ) →
  Reg S fr ψ → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : ι → Marked p), IsNew K S Q → (∀ i, ψ (inK _ (Q i).φ) = 1) → HasXi S fr ψ Q

theorem apply_mem (g) : (fun χ : Z.Twist K => emb (χ g).1) ∈ boundedHolomorphicSubalgebra₂ K T := fun χ _ σ _ γ _ => by
  have h : D.BoundaryPointRing.IsMeasure (Algebra.linearMap (Qp p) (𝕌 p) ∘ₗ LinearMap.proj (γ g)) := by exact fun _ _ _ h => (norm_algebraMap' _ _).trans_le (h _)
  convert (boundedSeriesFunctions p σ).smul_mem ⟨_, ⟨1, h.norm_coeff⟩, fun ξ => (h.ev_series ξ).symm⟩ (emb (χ g).1) using 1
  exact funext fun _ => map_mul emb _ _

theorem inComp_comb (h : F.InComp k τ T a χ) (h' : F.InComp k' τ T a' η) {θ : Z.Twist L} (u : Z.UnrOut T θ) (n : ℤ)
    (e : ∀ g, B.wt θ g = B.wt χ g + n * B.wt η g) {b : GQ → ℤ} {l} (hb : ∀ g, b g = a g + n * a' g)
    (h1 : ∀ g ∈ F.embeddingsOver₂ τ, ∀ i ∈ (l : GQ → Finset ℤ) g, i + (b : GQ → ℤ) g ≤ 0) (h2 : ∀ g ∈ F.embeddingsOver₂ (Qb.conj * τ), ∀ i ∈ l g, 1 ≤ i + b g) : F.InComp l τ T b θ := by
  obtain ⟨M, c, a1, a2, a3, a4⟩ := h.X2
  obtain ⟨N, d, -, b2, b3, b4⟩ := h'.X2
  exact ⟨h.1, u, fun g m => ⟨by simp [e, hb, (h.X1 g m).1, (h'.X1 g m).1], h1 g m⟩, fun g m => ⟨by simp [e, hb, (h.X1' g m).1, (h'.X1' g m).1], h2 g m⟩,
    M ⊓ N, c + n * d, inf_le_left.trans a1, fun g m => ⟨a2 g m, b2 g m⟩, fun g => ⟨a3 g, b3 g⟩, fun g i =>
    ⟨fun x m => by rw [e, e, (a4 g i).1 x m.1, (b4 g i).1 x m.2], by rw [e, e]; linear_combination (a4 g i).2 + n * (b4 g i).2⟩⟩

theorem inComp_wt (h : F.InComp k τ T a χ) {g} (m : g ∈ both F τ) : B.wt χ g = a g := m.elim (h.X1 g · |>.1) (h.X1' g · |>.1)

theorem exists_ser {N} {Y : Set (Z.Twist L)} (m : χ ∈ Y) {γ : Z.Coords L σ} (u : Z.UnrOut (T \ N) γ) :
    ∃ f : nice T N Y →+* MvPowerSeries σ (𝕌 p), (∀ y, (f y).constantCoeff = atPt χ y) ∧
      ∀ y a, P.Bdd a → (∀ ξ : P.Chars p σ, atPt (χ * ξ.comp γ) y = P.ev a ξ) → f y = a := by
  choose f b e using show ∀ y : nice T N Y, ∃ a, P.Bdd a ∧ ∀ ξ : P.Chars p σ, atPt (χ * ξ.comp γ) y = P.ev a ξ from fun y => y.2.2 χ m σ γ u
  have un (y a) (h : P.Bdd a) (k : ∀ ξ : P.Chars p σ, atPt (χ * ξ.comp γ) y = P.ev a ξ) : f y = a :=
    sub_eq_zero.1 (MvPowerSeries.ext fun m => norm_le_zero_iff.1 (norm_coeff_le (p := p) ((boundedSeries₂ p σ).sub_mem (b y) h)
      (fun _ => by rw [ev_sub (b y) h, ← e, k, sub_self, norm_zero]) m))
  refine ⟨.mk' ⟨⟨f, un _ _ (boundedSeries₂ p σ).one_mem (by simp)⟩, fun x y => un _ _ ((boundedSeries₂ p σ).mul_mem (b x) (b y)) fun _ => by rw [mul_ev (b x) (b y), map_mul, e, e]⟩
    fun x y => un _ (f x + f y) ((boundedSeries₂ p σ).add_mem (b x) (b y)) fun _ => by rw [add_ev (b x) (b y), map_add, e, e], fun y => ?_, un⟩
  refine .trans ?_ ((e y 1).symm.trans (congrArg (atPt · y) (mul_one χ)))
  rw [ev_eq, tsum_eq_single 0 fun n h => ?_]
  · simp [mon]; rfl
  obtain ⟨i, h⟩ := Finsupp.ne_iff.1 h
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [P.coord] using h))

theorem C0_2 (fixed : IsFixedField L.toSubgroup) (le : ∀ g ∈ L, toAbsoluteGalois p g ∈ F.k) (hT : IsLevel L T) {Y : Set (Z.Twist L)}
    (hY : ∀ {χ}, χ ∈ Y ↔ F.InComp k τ T a χ ∧ IsPt T χ) (m : χ ∈ Y) {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (f : nice T F.mix Y →+* R)
    (f0 : ∀ y, (∀ χ ∈ Y, atPt χ y = 0) → f y = 0) (f1 : ∀ y, atPt χ y ≠ 0 → IsUnit (f y)) (Θ Ξ : nice T F.mix Y) (n) (u : AddChar (GQ → ℤ) (𝕌 p)) (w)
    {μ : Polynomial (nice T F.mix Y)} (mon : μ.Monic)
    (H : ∀ χ ∈ Y, ∀ l, IsAlgPt B T χ l → Dominant F τ n l → ∃ x, Root (atPt χ) μ x ∧ atPt χ Θ = u (w + l) * x * atPt χ Ξ) : Associated (f Ξ) (f Θ) := by
  have den {k a} {Y : Set (Z.Twist L)} (hY : ∀ {χ}, χ ∈ Y ↔ F.InComp k τ T a χ ∧ IsPt T χ) (n) (y : nice T F.mix Y) :
      (∀ χ ∈ Y, ∀ l, IsAlgPt B T χ l → Dominant F τ n l → atPt χ y = 0) → ∀ χ ∈ Y, atPt χ y = 0 :=
    dense fixed le hT 1 n (Set.ext fun χ => hY.trans (and_congr_right fun h => ⟨(·.pro), .mk h.unr⟩)) y.2
  let Y₀ := {η : Z.Twist L | F.InComp (fun _ => ∅) τ T 0 η ∧ IsPt T η}
  have mul {χ η} (m : χ ∈ Y) (k : η ∈ Y₀) : χ * η ∈ Y :=
    have h := hY.1 m; have pt := (isPt_mul hT h.2 k.2).1
    hY.2 ⟨inComp_comb h.1 k.1 pt.unr 1 (by simp [twist_weight_mul]) (by simp) (h.1.X1 · · |>.2) (h.1.X1' · · |>.2), pt⟩
  by_cases z : ∀ η ∈ Y₀, ∀ l, IsAlgPt B T η l → Dominant F τ 0 l → atPt (χ * η) (Θ * Ξ) = 0
  · obtain ⟨sh, e⟩ := exists_pull (N := F.mix) (le_refl L) (subset_refl T) χ (X := Y) (Y := Y₀) fun _ => mul m
    replace e (η y) : atPt η (sh y) = atPt (χ * η) y := congr($(e η) y)
    have (θ) (k : θ ∈ Y) (l) (al : IsAlgPt B T θ l) (d : Dominant F τ n l) : atPt θ Θ = 0 ∧ atPt θ Ξ = 0 := by
      have pt := (isPt_mul hT (hY.1 k).2 (hY.1 m).2).2
      have z := den (Y := Y₀) .rfl 0 (sh (Θ * Ξ)) (by simpa only [e] using z) (θ / χ) ⟨inComp_comb (hY.1 k).1 (hY.1 m).1 pt.unr (-1) (fun g => by
        have := twist_weight_mul (B := B) (χ := θ / χ) (η := χ) g
        rw [div_mul_cancel θ χ] at this; simp [this]) (by simp) (by simp) (by simp), pt⟩
      obtain ⟨x, r, h⟩ := H θ k l al d
      rw [e, mul_div_cancel χ θ] at z
      simpa [h, r.1, (u.val_isUnit _).ne_zero] using z
    rw [f0 _ (den hY n Θ fun θ k l a d => (this θ k l a d).1), f0 _ (den hY n Ξ fun θ k l a d => (this θ k l a d).2)]
  simp only [not_forall, map_mul, mul_eq_zero, not_or] at z
  obtain ⟨η, y₀, l, al, d, z1, z2⟩ := z
  have mul' (θ) (m : θ ∈ Y) : η * θ ∈ Y := mul_comm θ η ▸ mul m y₀
  obtain ⟨sh, e⟩ := exists_pull (N := F.mix) (le_refl L) (subset_refl T) η (X := Y) (Y := Y) mul'
  replace e (θ) : (atPt θ).comp sh = atPt (θ * η) := (e θ).trans (congrArg _ (mul_comm η θ))
  rw [← e] at z1 z2
  refine associated_of_shift f mon (fun x : {x : _ × _ // x.1 ∈ Y ∧ IsAlgPt B T x.1 x.2 ∧ Dominant F τ n x.2} => atPt x.1.1)
    (fun y h => f0 _ (den hY n y fun θ k l a d => h ⟨(θ, l), k, a, d⟩)) sh (c := algebraMap _ _ (u l)) (f1 _ z1)
    (f1 _ (by rw [map_mul]; exact mul_ne_zero (u.val_isUnit l).ne_zero z2)) ?_
  rintro ⟨⟨θ, l'⟩, k, al', d'⟩
  obtain ⟨x, r, h⟩ := H θ k l' al' d'
  obtain ⟨x', r', h'⟩ := H (θ * η) (mul k y₀) (l' + l) (al'.mul fixed hT al) fun g m =>
    ⟨fun h => le_add_of_le_of_nonneg ((d' g m).1 h) ((d g m).1 h), fun h => add_le_of_le_of_nonpos ((d' g m).2 h) ((d g m).2 h)⟩
  rw [← e] at r' h'; rw [← add_assoc, u.map_add_eq_mul] at h'
  exact ⟨_, x, x', r, r', h, h'⟩

open MvPowerSeries in
theorem expansion_descend {C U : Type} [Field C] [Field U] (f : C →+* U) {θ : MvPowerSeries (ι ⊕ ι) C} (c)
    (h : θ.map f = form c (fun i => X (.inl i)) fun i => -X (.inr i)) :
    ∃ D, HasExpansion constantCoeff θ (fun i => X (.inl i)) (fun i => -X (.inr i)) D ∧ ∀ J, f (D J) = constantCoeff (c J) := by
  classical
  obtain ⟨n, le, e⟩ : ∃ n : Finset ι → (ι ⊕ ι) →₀ ℕ, (∀ J J', n J ≤ n J' ↔ J = J') ∧
      ∀ (R : Type) [CommRing R] J, mono (fun i => X (.inl i)) (fun i => -X (.inr i)) J = monomial (n J) ((-1) ^ Jᶜ.card : R) := by
    refine ⟨fun J => ∑ i ∈ J, .single (.inl i) 1 + ∑ i ∈ Jᶜ, .single (.inr i) 1, fun J J' => ⟨fun h => Finset.ext fun i => ?_, fun e => e ▸ le_rfl⟩, fun R _ J => ?_⟩
    · have a := h (.inl i); have b := h (.inr i)
      simp [Finsupp.single_apply] at a b; grind
    · simp only [mono, X_def, ← map_neg, prod_monomial, monomial_mul_monomial]; simp
  let _ := f.toAlgebra
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one C (one_ne_zero (α := U))
  have lin (x a) : π (x * f a) = π x * a := by rw [mul_comm, mul_comm _ a]; exact map_smul π a x
  have co (m) := congrArg (coeff m) h
  simp only [form, e, map_sum, coeff_mul_monomial, coeff_map] at co
  obtain ⟨d, hd⟩ : ∃ d : Finset ι → MvPowerSeries _ C, ∀ J m, (d J).coeff m = π ((c J).coeff m) := ⟨fun _ _ => _, fun _ _ => rfl⟩
  have inv (a) : π (f a) = a := by simpa [hπ] using lin 1 a
  refine ⟨fun J => constantCoeff (d J), ⟨1, d, by simp, MvPowerSeries.ext fun m => ?_, by simp⟩, fun J => ?_⟩
  · rw [one_mul, ← inv (coeff m θ), co]
    simp [form, e, coeff_mul_monomial, hd, apply_ite π, ← lin]
  · have : (c J).coeff 0 = f (θ.coeff (n J) / (-1) ^ Jᶜ.card) := by simp [co, le]
    simp only [← coeff_zero_eq_constantCoeff_apply, hd, this, inv]

theorem form_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (D) (X Y : ι → R) :
    f (form D X Y) = form (fun J => f (D J)) (fun i => f (X i)) fun i => f (Y i) := by simp [form, mono]

theorem ev_pow_X (s : σ) [DecidableEq σ] (n : ℕ) : P.Bdd ((1 + .X s) ^ n : MvPowerSeries σ (𝕌 p)) ∧
    ∀ ξ : P.Chars p σ, emb (ξ (.ofAdd (Pi.single s 1))).1 ^ n = P.ev ((1 + .X s) ^ n) ξ := by
  have x : P.Bdd (.X s : MvPowerSeries σ (𝕌 p)) := ⟨1, fun m => by rw [MvPowerSeries.coeff_X]; split_ifs <;> simp⟩
  have b := (boundedSeries₂ p σ).add_mem (one_mem _) x
  refine ⟨pow_mem b n, fun ξ => ?_⟩
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, mul_ev (pow_mem b n) b, ih, add_ev (boundedSeries₂ p σ).one_mem x]; congr 1; simp [P.coord]; congr!

end ArtinSoluble.C.Mix.HolomorphicIdentity
