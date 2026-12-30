import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ShortestGauge
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Specialisation
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.LayersAndProbes
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Charts Function R.Setting

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {K K' : Type} [Field K] [Field K'] {L B : D.Layer} {Q : Finset D.Probe}
  {lam : ℤ_[p]ˣ} {F : Forms D K} {w : Lifts D K}

theorem cPl_invol : Involutive (cPl L Q) := fun z => by ext <;> simp

open Layer in
theorem cGal_top (g : (⊤ : D.Layer).Gal) : (⊤ : D.Layer).cGal g = g := by
    obtain ⟨g, rfl⟩ := toGal_surjective _ g
    rw [cGal_toGal, toGal_eq]
    exact D.mem_Kω.2 ⟨((D.cK g)⁻¹ * g).2, by simp⟩

theorem under_cPl (h : L ≤ B) (z) : under h (cPl L Q z) = cPl B Q (under h z) := by ext <;> simp
theorem under_cPl₂ (z) : under le_top (cPl L Q z) = under le_top z := by ext <;> simp [cGal_top]
theorem under_under {C : D.Layer} (h : L ≤ B) (k : B ≤ C) (z : L.Places Q) : under k (under h z) = under (h.trans k) z := by ext <;> simp

theorem move_pull (h : L ≤ B) (d : B.Places Q → K) (e v) :
    move (cPl B Q) d e v ∘ two (under h) = move (cPl L Q) (d ∘ under h) e (v ∘ two (under h)) := by
  ext k; simp only [comp_apply, mono_apply, flipPerm]; split_ifs <;> rcases k with ⟨q, g⟩ | ⟨q, g⟩ <;> simp [flipCoef]

variable (Q) in
theorem exists_prod (h : L ≤ B) : ∃ e : B.Places Q × (Layer.res h).ker ≃ L.Places Q,
    (∀ x, under h (e x) = x.1) ∧ ∀ z g k, e (z, g * k) = galMulPlaces g.1 (e (z, k)) := by
  choose s hs using Layer.res_surjective h
  have k (g : (Layer.res h).ker) : Layer.res h g = 1 := g.2
  exact ⟨⟨fun x => (x.1.1, x.2 * s x.1.2), fun z => (under h z, ⟨z.2 * (s (Layer.res h z.2))⁻¹, by simp [hs]⟩),
    fun x => by simp [hs, k], fun z => by simp⟩, fun x => by simp [hs, k], by simp [mul_assoc]⟩

variable (L Q) in
def galPerm : L.Gal →* Equiv.Perm (L.Places Q) := .mk' (fun g => .prodCongr (.refl _) (.mulLeft g)) fun a b => by ext <;> simp [mul_assoc]

variable (L Q) in
structure Good (F : Forms D K) (lam : ℤ_[p]ˣ) (w : Lifts D K) : Prop extends Solves L Q F lam w where
  ne : ∀ t, w L Q t ≠ 0
  sub : ∀ Q' ⊆ Q, ∀ t, IsPluckerVector (w L Q' t)

namespace Good
variable (h : Good L Q F lam w)
include h

theorem vec (t) : IsVec (w L Q t) := ⟨h.pluck t, h.ne t⟩

theorem exists_ne (t) : ∃ J, w L Q t (sel J) ≠ 0 := (ne_iff.1 (h.ne t)).elim fun _ => (h.isLagrangianPlucker_of_solves t).exists_ne_zero_field

theorem map [IsAlgClosed K] [CharZero K] (f : K →+* K') : Good L Q (F.map f) lam (w.map f) :=
  ⟨Solves.specialise (i := .id K) injective_id f h.toSolves h.sub, fun t e => h.ne t (funext fun a => (map_eq_zero f).1 (congrFun e a)),
    fun _ s t => (h.sub _ s t).map f⟩

theorem act_eq (t g a) : w L Q t (two (galMulPlaces g) ∘ a) = ((galPerm L Q g).sign : ℤ) * w L Q t a := by
  rw [← (h.vec t).perm, ← h.inv t g (a ∘ galPerm L Q g)]
  congr 2; ext1 ⟨q, x⟩; simp [galPerm]

theorem stable (t g) {v} (hv : v ∈ space (w L Q t)) : v ∘ two (galMulPlaces g) ∈ space (w L Q t) := by
  have := ((h.vec t).isVec_and_space_monomialTensorAction (π := two (galMulPlaces g)) ((galPerm L Q g).sumCongr (galPerm L Q g)).surjective fun _ => isUnit_one).2.ge ⟨v, hv, rfl⟩
  rw [← SignedPerm.space_unit_mul (isUnit_sign (galPerm L Q g).sign).unit]
  unfold monomialTensorAction mono at this
  simp only [h.act_eq, Finset.prod_const_one, one_mul] at this
  exact this

theorem flag_stable (g) : ∀ b, ∀ v ∈ flag (w L Q) b, v ∘ two (galMulPlaces g) ∈ flag (w L Q) b
  | false, _, hv => ⟨h.stable _ g hv.1, h.stable _ g hv.2⟩
  | true, _, hv => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    exact Submodule.add_mem_sup (h.stable _ g ha) (h.stable _ g hb)

theorem tensor_inv (X g a) : tensor (w L Q) X (two (galMulPlaces g) ∘ a) = tensor (w L Q) X a := by
  simp only [tensor, both, comp_assoc, h.act_eq, mul_mul_mul_comm (Int.cast _ : K) (w L Q _ _), sign_mul_self, one_mul]

theorem flag_pull (le : L ≤ B) : ∀ b, ∀ v ∈ flag (w B Q) b, v ∘ two (under le) ∈ flag (w L Q) b
  | false, _, hv => ⟨h.pull _ B le (h.ne _) _ hv.1, h.pull _ B le (h.ne _) _ hv.2⟩
  | true, _, hv => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    exact Submodule.add_mem_sup (h.pull _ B le (h.ne _) _ ha) (h.pull _ B le (h.ne _) _ hb)

theorem mem_iff {y} : y ∈ flag (w L Q) true ↔ ∀ z ∈ flag (w L Q) false, Charts.form (cPl L Q) z y = 0 := mem_flag_iff cPl_invol h.vec h.iso

theorem of_pull [CharZero K] (k : Good B Q F lam w) (le : L ≤ B) {v} (hv : v ∘ two (under le) ∈ flag (w L Q) true) : v ∈ flag (w B Q) true :=
  k.mem_iff.2 fun z hz => by
    obtain ⟨e, he, -⟩ := exists_prod Q le
    have := h.mem_iff.1 hv _ (h.flag_pull le _ z hz)
    rw [Charts.form, ← e.sum_comp, Fintype.sum_prod_type_right] at this
    simp only [comp_apply, two, Sum.map_inl, Sum.map_inr, under_cPl, he, Finset.sum_const, nsmul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

end Good
end ArtinSoluble.L.LagrangianBundles
