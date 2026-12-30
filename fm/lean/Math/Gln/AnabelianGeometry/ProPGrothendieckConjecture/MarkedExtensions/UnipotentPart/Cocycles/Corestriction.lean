import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Determinant.LevelPointValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Filter
section
variable {O O' Q S : Type} [Group O] [Group O'] [Group Q] [Fintype Q] [CommRing S] {q : O →* Q} {s : Q → O} {h : O → Q → O'} {i : O' →* O}
variable (q s h) in
private def cr (ψ : O →* S) : (O' → S) →ₗ[S] O → S where
  toFun z x := ∑ t, ψ (s (q x * t)) * z (h x t)
  map_add' a b := funext fun x => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := funext fun x => by simp [Finset.mul_sum, mul_left_comm]
omit [Group O'] in
private theorem corestriction_apply₂ (ψ : O →* S) (z x) : cr q s h ψ z x = ∑ t, ψ (s (q x * t)) * z (h x t) := rfl
private theorem sum_comp_mul_left_eq (g : Q) (f : Q → S) : ∑ t, f (g * t) = ∑ t, f t := Equiv.sum_comp (Equiv.mulLeft g) f
private theorem corestriction_cocycle₂ (hh : ∀ x t, s (q x * t) * i (h x t) = x * s t) (inj : Function.Injective i) (ψ : O →* S) (z : O' → S)
    (hz : ∀ x y, z (x * y) = z x + ψ (i x) * z y) (x y) : cr q s h ψ z (x * y) = cr q s h ψ z x + ψ x * cr q s h ψ z y := by
  have e (t) : h (x * y) t = h x (q y * t) * h y t := inj (mul_left_cancel (a := s (q (x * y) * t)) (by
    rw [hh, map_mul, map_mul, mul_assoc (q x), ← mul_assoc, hh, mul_assoc, mul_assoc, hh]))
  simp only [corestriction_apply₂]
  rw [← sum_comp_mul_left_eq (q y) fun t => ψ (s (q x * t)) * z (h x t), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [e, hz, mul_add, map_mul q, mul_assoc (q x), ← mul_assoc (ψ _), ← map_mul ψ, hh, map_mul ψ, mul_assoc]
private theorem corestriction_restriction_eq (hh : ∀ x t, s (q x * t) * i (h x t) = x * s t) (ψ η : O →* S) (e : ∀ x, η (i x) = 1) (y : O → S)
    (hy : ∀ x x', y (x * x') = y x + ψ x * y x') :
    cr q s h (η * ψ) (y ∘ i) = (∑ t, η (s t)) • y + (∑ t, η (s t) * y (s t)) • fun x => (η * ψ) x - 1 := by
  funext x
  have a (t) : η (s (q x * t)) = η x * η (s t) := by rw [← map_mul, ← hh, map_mul, e, mul_one]
  simp only [corestriction_apply₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.mul_apply, Function.comp, mul_sub, mul_one]
  rw [← sum_comp_mul_left_eq (q x) fun t => η (s t)]
  conv_rhs => enter [2, 2]; rw [← sum_comp_mul_left_eq (q x) fun t => η (s t) * y (s t)]
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have b := hy (s (q x * t)) (i (h x t))
  rw [hh, hy] at b
  linear_combination (-η (s (q x * t))) * b + ψ x * y (s t) * a t
private theorem sum_character_section_eq_zero [IsDomain S] (hh : ∀ x t, s (q x * t) * i (h x t) = x * s t) (η : O →* S) (e : ∀ x, η (i x) = 1) {x} (n : η x ≠ 1) : ∑ t, η (s t) = 0 := by
  have a (t) : η (s (q x * t)) = η x * η (s t) := by rw [← map_mul, ← hh, map_mul, e, mul_one]
  have b := sum_comp_mul_left_eq (q x) fun t => η (s t)
  simp only [a, ← Finset.mul_sum] at b
  exact (mul_eq_zero.1 (show (η x - 1) * _ = 0 by linear_combination b)).resolve_left (sub_ne_zero.2 n)
private theorem sum_trivial_characters_apply_eq_zero [IsDomain S] (D : Finset (O →* S)) (hD : ∀ χ, χ ∈ D ↔ ∀ x, χ (i x) = 1) {η} (e : η ∈ D) {x} (n : η x ≠ 1) : ∑ χ : D, χ.1 x = 0 := by
  let f : D → D := fun χ => ⟨η * χ, (hD _).2 fun y => by rw [MonoidHom.mul_apply, (hD _).1 e, (hD _).1 χ.2, mul_one]⟩
  have a : Function.Injective f := fun u v b => Subtype.ext (MonoidHom.ext fun y =>
    ((Group.isUnit y).map η).mul_left_cancel (DFunLike.congr_fun (congrArg Subtype.val b) y))
  have b := (Finite.injective_iff_bijective.1 a).sum_comp fun χ => χ.1 x
  simp only [f, MonoidHom.mul_apply, ← Finset.mul_sum] at b
  exact (mul_eq_zero.1 (show (η x - 1) * _ = 0 by linear_combination b)).resolve_left (sub_ne_zero.2 n)
end
section
variable {O R K : Type} [Group O] [TopologicalSpace O] [CommRing R] [TopologicalSpace R] [CommRing K] {θ : O →* R} {a : R →+* K}
private theorem map_mul_of_mem_Zs {y} (h : y ∈ CocycleSpan θ a) (x x') : y (x * x') = y x + a (θ x) * y x' := by
  induction h using Submodule.span_induction with
  | mem w b => obtain ⟨z, c, rfl⟩ := b; simp [c.2]
  | zero => simp
  | add u v _ _ b c => simp only [Pi.add_apply, b, c]; ring
  | smul r u _ b => simp only [Pi.smul_apply, b, smul_eq_mul]; ring
end
theorem sh_holds : RestrictionToNextLayer := by
  intro p _ E _ _ _ W _ _ L L' i n R K _ _ _ _ _ _ θ a D ζ ⟨le, nx⟩ cθ ia hζ hD
  classical
  let q := llr L n
  have inj : Function.Injective i := fun x y b => L'.inj (by rw [← le, b, le])
  have kq (x) : x ∈ Set.range i ↔ q x = 1 := (nx x).trans levelReduction_eq_one_iff_pow_dvd.symm
  obtain ⟨s, hs, s1⟩ : ∃ s : _ → L.O, (∀ t, q (s t) = t) ∧ s 1 = 1 := by
    choose s hs using llr_surjective L n
    exact ⟨fun t => s t * (s 1)⁻¹, fun t => by simp [q, hs], by simp⟩
  obtain ⟨h, hh'⟩ : ∃ h : L.O → _ → L'.O, ∀ x t, i (h x t) = (s (q x * t))⁻¹ * (x * s t) := by
    choose h b using fun x t => (kq ((s (q x * t))⁻¹ * (x * s t))).2 (by simp [hs])
    exact ⟨h, b⟩
  have hh (x t) : s (q x * t) * i.toMonoidHom (h x t) = x * s t := (congrArg _ (hh' x t)).trans (mul_inv_cancel_left _ _)
  have lq : IsLocallyConstant q := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    have b k := ((isLocallyConstant_toZModPow₉ n).comp_continuous (show Continuous fun x => (L.l x).toAdd k by fun_prop)).eventually_eq x
    exact (eventually_all.2 b).mono fun y b => toAdd.injective (funext b)
  have ch (t) : Continuous (h · t) := (i.continuous.isClosedEmbedding inj).isEmbedding.continuous_iff.2 (by
    have := (lq.comp fun u => (s (u * t))⁻¹).continuous
    exact (this.mul (continuous_id.mul continuous_const)).congr fun x => (hh' x t).symm)
  have d1 : (1 : L.O →* R) ∈ D := (hD _).2 fun _ => rfl
  refine ⟨fun z hz => ?_, fun y hy b χ => ?_⟩
  · suffices ∃ y : D → L.O → K, (∀ χ, y χ ∈ CocycleSpan (χ.1 * θ) a) ∧ z = ∑ χ, y χ ∘ i from this.imp fun y b => ⟨b.1, by rw [← b.2, sub_self]; exact zero_mem _⟩
    induction hz using Submodule.span_induction with
    | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
    | add u v _ _ b c =>
      obtain ⟨y, b, rfl⟩ := b; obtain ⟨y', c, rfl⟩ := c
      exact ⟨y + y', fun χ => add_mem (b χ) (c χ), by rw [← Finset.sum_add_distrib]; rfl⟩
    | smul r u _ b =>
      obtain ⟨y, b, rfl⟩ := b
      exact ⟨r • y, fun χ => Submodule.smul_mem _ _ (b χ), by rw [Finset.smul_sum]; rfl⟩
    | mem w b =>
      obtain ⟨z, ⟨c, hz⟩, rfl⟩ := b
      refine ⟨fun χ => (D.card : K)⁻¹ • a ∘ cr q s h (χ.1 * θ) z, fun χ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨?_, ?_⟩, rfl⟩), funext fun x => ?_⟩
      · exact continuous_finsetSum _ fun t _ => (lq.comp fun u => (χ.1 * θ) (s (u * t))).continuous.mul (c.comp (ch t))
      · exact corestriction_cocycle₂ hh inj _ _ fun x y => (hz x y).trans (by rw [MonoidHom.mul_apply]; erw [(hD _).1 χ.2, one_mul]; rfl)
      have q1 : q (i x) = 1 := (kq _).1 ⟨x, rfl⟩
      have e : ∑ χ : D, cr q s h (χ.1 * θ) z (i x) = D.card * z x := by
        simp only [corestriction_apply₂, q1, one_mul, MonoidHom.mul_apply, mul_assoc]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul]
        rw [Finset.sum_eq_single 1 _ (by simp)]
        · have : h (i x) 1 = x := inj (by simp [hh', q1, s1])
          simp [s1, this]
        intro t _ t1
        obtain ⟨k, hk⟩ : ∃ k, t.toAdd k ≠ 0 := by
          by_contra! b
          exact t1 (toAdd.injective (funext b))
        let η : L.O →* R := (AddChar.zmodChar _ hζ.pow_eq_one).toMonoidHom.comp ((AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom _ k)).comp q)
        have v (u) : η u = ζ ^ ((q u).toAdd k).val := rfl
        rw [sum_trivial_characters_apply_eq_zero (i := i.toMonoidHom) D hD (η := η) ((hD _).2 fun u => by rw [v, (kq _).1 ⟨u, rfl⟩]; simp) (by
          rw [v, hs]; exact hζ.pow_ne_one_of_pos_of_lt (by simpa) (ZMod.val_lt _)), zero_mul]
      have c0 : (D.card : K) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem d1)
      simp only [Finset.sum_apply, Function.comp, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← map_sum, e, map_mul, map_natCast]
      rw [inv_mul_cancel_left₀ c0]
  let A : (L.O →* R) → L.O →* K := fun u => a.toMonoidHom.comp u
  have B : (fun x => A (χ.1 * θ) x - 1) ∈ CoboundarySpan (χ.1 * θ) a := Submodule.subset_span rfl
  let η : D → L.O →* K := fun u => A χ * (invMonoidHom.comp (A u) :)
  have nz (u x) : A u x ≠ 0 := ((Group.isUnit x).map (A u)).ne_zero
  have v (u : D) (x) : η u x = a (χ.1 x) * (a (u.1 x))⁻¹ := rfl
  have e1 (u : D) : η u * A (u.1 * θ) = A (χ.1 * θ) := MonoidHom.ext fun x => by
    have : a (u.1 x) ≠ 0 := nz u x
    rw [MonoidHom.mul_apply, v]
    change _ * a (u.1 x * θ x) = a (χ.1 x * θ x)
    rw [map_mul, map_mul]; field_simp
  have e2 (u : D) (x) : η u (i.toMonoidHom x) = 1 := by rw [v]; erw [(hD _).1 χ.2, (hD _).1 u.2]; simp
  have e3 (u : D) (y) (hy) := e1 u ▸ corestriction_restriction_eq hh (A (u.1 * θ)) (η u) (e2 u) y hy
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 b
  have e4 : (fun x => a ((θ.comp i.toMonoidHom) x) - 1) = (fun x => A (χ.1 * θ) x - 1) ∘ i.toMonoidHom := funext fun x => by
    change a (θ (i x)) - 1 = a (χ.1 (i x) * θ (i x)) - 1
    rw [(hD _).1 χ.2, one_mul]
  have e5 := congrArg (cr q s h (A (χ.1 * θ))) hc
  rw [map_smul, e4, e3 χ _ (fun x x' => by rw [map_mul]; ring), map_sum] at e5
  erw [Finset.sum_congr rfl fun u _ => e3 u (y u) (map_mul_of_mem_Zs (hy u))] at e5
  rw [Finset.sum_add_distrib, Finset.sum_eq_single χ _ (by simp)] at e5
  · have e6 : ∑ t, η χ (s t) ≠ 0 := by
      have r x : η χ x = 1 := (v χ x).trans (mul_inv_cancel₀ (nz χ x))
      simp only [r, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [← Submodule.smul_mem_iff _ e6, eq_sub_of_add_eq e5.symm]
    exact sub_mem (Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ B) (Submodule.smul_mem _ _ B))) (sum_mem fun u _ => Submodule.smul_mem _ _ B)
  intro u _ ne
  obtain ⟨x, hx⟩ : ∃ x, η u x ≠ 1 := by
    by_contra! b
    exact ne (Subtype.ext (MonoidHom.ext fun x => ia ((mul_inv_eq_one₀ (nz u x)).1 ((v u x).symm.trans (b x))).symm))
  rw [sum_character_section_eq_zero hh _ (e2 u) hx, zero_smul]
end ProPGrothendieck.MarkedExtensions₂.B
