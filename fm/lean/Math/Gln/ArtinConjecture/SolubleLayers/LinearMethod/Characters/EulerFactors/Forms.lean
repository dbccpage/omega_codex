import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Density
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.CriticalPoints
noncomputable section
namespace ArtinSoluble.L.CharacterCase.CharacterEulerFactors
open C C.Mix Filter
open Iwasawa (of IsPrimitive)
open System (zpFinite)
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))} {F G : P.Form W T} {x y r : Iwasawa W (Cl K.toSubgroup T)} {χ : Z.Twist K}

theorem app_mul (x) (F : P.Form W T) (c) : Gal.app (Mix.ev T W χ ∘ fun g => x * F g) c = Mix.ev T W χ x * Gal.app (Mix.ev T W χ ∘ F) c := by
  simp only [Function.comp_def, map_mul, Gal.app_mul]

theorem app_sub (c) : Gal.app (Mix.ev T W χ ∘ (F - G)) c = Gal.app (Mix.ev T W χ ∘ F) c - Gal.app (Mix.ev T W χ ∘ G) c := by
  simp only [Gal.app, Function.comp_def, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem mem_cocycleFam_ofChar_iff_isCont {H R : Type} [Group H] [TopologicalSpace H] [CommRing R] {χ : H →* Rˣ} {h : H → R} :
    (fun g _ => h g) ∈ (MatRep.ofChar χ).cocycleFam R ∅ R ↔ (∀ a b, h (a * b) = h a + χ a * h b) ∧ ArtinSoluble.IsCont R h := by
  have e (a) (y : Unit → R) (i) : (MatRep.ofChar χ).tensor R a y i = χ a * y () := by simp [MatRep.tensor, mvec]
  exact ⟨fun k => ⟨fun a b => (congrFun (k.1 a b) ()).trans (congrArg _ (e ..)), k.2.apply ()⟩,
    fun k => ⟨fun a b => funext fun i => by rw [Pi.add_apply, e, k.1], .pi fun _ => k.2, nofun⟩⟩

open Function in
theorem exists_div (hT : IsLevel K T) (hF : P.IsForm F) (hr : r ∈ nonZeroDivisors _) (h : ∀ g, P.IsComm g → r ∣ F (P.tup g)) (a : ∀ v, P.G v) :
    ∃ G, P.IsForm G ∧ ∀ g, P.IsComm g → r * G (P.tup g) = (∏ i : P.EmbeddingIndex, (of W (toCl _ T (P.loc _ (a i.1))) - 1)) * F (P.tup g) := by
  have := zpFinite hT
  let c (i : P.EmbeddingIndex) (g : P.G i.1) := a i.1 * g * (a i.1)⁻¹ * g⁻¹
  let μ v := (universalChar W K.toSubgroup T).comp (P.loc v).toMonoidHom
  have cm (i g) : c i g ∈ commutator _ := Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have one {v g} (m : g ∈ commutator _) : (μ v g).1 = 1 := congrArg Units.val (Abelianization.commutator_subset_ker (μ v) m)
  have co x i := (mem_cocycleFam_ofChar_iff_isCont (χ := μ _)).1 (hF.memCocyclesUpdate x i)
  have key (x i g) : F (P.tup (update x i (c i g))) = ((μ _ (a i.1)).1 - 1) * F (P.tup (update x i g)) - ((μ _ g).1 - 1) * F (P.tup (update x i (a i.1))) := by
    have := (co x i).1 (c i g) (g * a i.1)
    rw [show c i g * (g * a i.1) = a i.1 * g by simp [c, mul_assoc], one (cm i g), (co x i).1 (a _), (co x i).1 g] at this
    linear_combination -this
  choose! G e using fun (g : P.EmbeddingIndex → 𝔾 p) (k : r ∣ F fun i => P.loc _ (a i.1) * g i * (P.loc _ (a i.1)).1⁻¹ * (g i)⁻¹) => k
  replace e (g y) (q : y = fun i : P.EmbeddingIndex => P.loc _ (a i.1) * g i * (P.loc _ (a i.1)).1⁻¹ * (g i)⁻¹) (k : r ∣ F y) : r * G g = F y := by
    subst q; exact (e g k).symm
  have tu (x : ∀ i : P.EmbeddingIndex, P.G i.1) : P.tup (fun i => c i (x i)) = fun i => P.loc _ (a i.1) * P.tup x i * (P.loc _ (a i.1)).1⁻¹ * (P.tup x i)⁻¹ := by
    funext i; simp [Places.tup, c]
  have dv (x : ∀ i : P.EmbeddingIndex, P.G i.1) := h (fun i => c i (x i)) fun _ => cm _ _
  have e₁ x := e _ _ (tu x) (dv x)
  have inj : Injective (r * ·) := fun _ _ => (mul_cancel_left_mem_nonZeroDivisors hr).1
  refine ⟨G, ⟨fun x i => (mem_cocycleFam_ofChar_iff_isCont (χ := μ _)).2 ⟨fun g g' => inj ?_, .of_injective (LinearMap.mulLeft _ r) inj ?_⟩, fun x i j n s => inj ?_⟩, fun g hg => ?_⟩
  · simp only [mul_add, mul_left_comm r, e₁, apply_update c, key, (co _ i).1, map_mul, Units.val_mul]; ring
  · simp only [LinearMap.mulLeft_apply, e₁, apply_update c, key]
    exact .sub (.mul (.const _) (co _ i).2) (.mul (.sub (by simpa [μ] using ((isRep_universalChar W hT).cont () ()).comp (map_continuous (P.loc i.1))) (.const _)) (.const _))
  · have al := hF.alt (fun i => c i (x i)) i j n s
    simp only [mul_neg, e₁, ← al]
    refine e _ _ (funext fun l => ?_) (al ▸ (dv x).neg_right)
    rw [tu]
    exact congrArg (fun v => P.loc v (a v) * P.tup x (Equiv.swap i j l) * (P.loc v (a v)).1⁻¹ * (P.tup x (Equiv.swap i j l))⁻¹) (Equiv.apply_swap_eq_self s l)
  suffices ∀ s : Finset P.EmbeddingIndex, F (P.tup (s.piecewise (fun i => c i (g i)) g)) = (∏ i ∈ s, ((μ _ (a i.1)).1 - 1)) * F (P.tup g) from
    .trans (by rw [e₁, Finset.piecewise_univ]) (this .univ)
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert i s n ih =>
    rw [Finset.piecewise_insert, key, one (hg i), update_eq_self_iff.2 (s.piecewise_eq_of_notMem _ g n).symm, ih, Finset.prod_insert n]; ring

variable (hK : Ground B K)
include hK

theorem app_congr (hT : IsLevel K T) (hF : P.IsForm F) (hG : P.IsForm G) {k d c} (hχ : Crit B T t χ k) (hc : P.IsCharacterMultivector z t χ k d c)
    (e : ∀ g, P.IsComm g → F (P.tup g) = G (P.tup g)) : Gal.app (Mix.ev T W χ ∘ F) (P.glue c) = Gal.app (Mix.ev T W χ ∘ G) (P.glue c) := by
  have o := hχ.toIsPt.ev_of (W := W) hT
  rw [← sub_eq_zero, ← app_sub]
  refine (hF.sub hG).app_eq_zero (fun g h => sub_eq_zero.2 (e g h)) (Mix.ev T W χ).toRingHom
    (fun v => (P.exists_far hK v).imp fun a h => (sub_ne_zero.2 fun e => h.inf _ _ _ _ hχ ?_).isUnit) fun v i => ?_
  swap
  · rw [show χ _ = 1 from Units.ext (Mix.emb.injective (((o _).symm.trans e).trans (map_one _).symm))]; exact .one
  · obtain ⟨_, -, k, -⟩ := hc v
    exact (congrArg _ (funext fun g => congrArg (· - 1) (o _))).trans (k i)

variable (hω : IsBranch ω) (un : Z.UnrOut T ω)
include hω un

theorem values_congr (hT : IsLevel K T) (hF : P.IsForm F) (hG : P.IsForm G) (h : P.Values z t u ω d G y)
    (e : ∀ g, P.IsComm g → F (P.tup g) = x * G (P.tup g)) : P.Values z t u ω d F (x * y) := by
  intro χ ψ k S X c pt eq cr al hc ne
  rw [map_mul, mul_ne_zero_iff] at ne
  rw [app_congr hK hT hF (hG.mul x) ((crit_iff hK hT hω un eq).2 ⟨pt, cr, S, X, al⟩) hc e, app_mul, map_mul, mul_left_comm, mul_div_mul_left _ _ ne.1]
  exact h χ ψ k S X c pt eq cr al hc ne.2

variable (hT : Wide (halfSystemType B t) K T) (hd : P.IsDets d)
include hT hd

theorem values_unique (hF : P.IsForm F) (hG : P.IsForm G) (a : P.Values z t u ω d F x) (b : P.Values z t u ω d G y) {g} (hg : P.IsComm g) :
    x * y * (y * F (P.tup g) - x * G (P.tup g)) = 0 := by
  have := Places.Van.eq_zero (z := z) hK hT hd (fun _ : Unit => ((hF.mul y).sub (hG.mul x)).mul (x * y)) (MvPolynomial.isHomogeneous_X _ ())
    ⟨1, one_mem _, fun χ c hχ hc _ => ?_⟩ (fun v i => .single (g ⟨v, i⟩) 1) fun v i _ m => (Finset.mem_singleton.1 (Finsupp.support_single_subset m)) ▸ hg ⟨v, i⟩
  · simp only [MvPolynomial.eval_X, Places.glue, Finsupp.mapDomain_single, Finsupp.mapRange_single, Int.cast_one, Gal.app_single] at this
    exact this
  obtain ⟨ψ, e⟩ : ∃ ψ : Z.Twist K, ∀ g, (ψ g : Qp p) = (ω g : ℤ_[p]) • (χ g : Qp p) :=
    ⟨.comp ⟨Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom, .units_map _ ((continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val)⟩ ω * χ,
      fun _ => (Algebra.smul_def ..).symm⟩
  obtain ⟨pt, cr, S, X, al⟩ := (crit_iff hK hT.level hω un e).1 hχ
  rw [MvPolynomial.eval₂_X, app_mul, app_sub, app_mul, app_mul, mul_eq_zero, or_iff_not_imp_left, map_mul, mul_eq_zero, not_or]
  intro ⟨m, n⟩
  refine mul_left_cancel₀ ((Nat.cast_ne_zero (n := P.weightFactorialProduct t ((half B t).indicator 1))).2 (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _)) ?_
  linear_combination (div_eq_div_iff m n).1 ((a χ ψ _ S X c pt e cr al hc m).unique (b χ ψ _ S X c pt e cr al hc n))

theorem values_cancel (hF : P.IsForm F) (hr : r ∈ nonZeroDivisors _) (h : P.Values z t u ω d (fun g => r * F g) (r * x))
    (loc : ∀ χ k, Crit B T t χ k → Mix.ev T W χ x ≠ 0 → ∃ y, P.HasForm W T z t u ω y ∧ Mix.ev T W χ y ≠ 0) : P.Values z t u ω d F x := by
  intro χ ψ k S X c pt eq cr al hc m
  have hχ := (crit_iff hK hT.level hω un eq).2 ⟨pt, cr, S, X, al⟩
  obtain ⟨y, H, n⟩ := loc χ k hχ m
  obtain ⟨G, hG, v⟩ := H d hd
  have := app_congr hK hT.level (hF.mul (x * y * y)) (hG.mul (x * y * x)) hχ hc fun g hg => (mul_cancel_left_mem_nonZeroDivisors (mul_mem hr hr)).1 (by
    linear_combination values_unique hK hω un hT hd (hF.mul r) hG h v hg)
  simp only [app_mul, map_mul] at this
  refine (congrArg _ ((div_eq_div_iff m n).2 (mul_left_cancel₀ (mul_ne_zero m n) ?_))).mpr (v χ ψ k S X c pt eq cr al hc n)
  linear_combination P.weightFactorialProduct t k * this

end ArtinSoluble.L.CharacterCase.CharacterEulerFactors
