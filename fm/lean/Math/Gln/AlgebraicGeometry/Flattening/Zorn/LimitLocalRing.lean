import Gln.AlgebraicGeometry.Flattening.Zorn.InvertibleIdeals

open scoped nonZeroDivisors
open MvPolynomial

universe u

namespace FlatteningTheory.Zorn

variable {A : Type u} [CommRing A] {I : Ideal A}
  {Q : ∀ (E : Type u) [CommRing E], (A →+* E) → Prop}

def Res (I : Ideal A) (Q : ∀ (E : Type u) [CommRing E], (A →+* E) → Prop) (x : Ideal A × A) :
    Prop :=
  ∃ J, Adm I J ∧ ∀ (E : Type u) [CommRing E] (φ : A →+* E), P φ x → Inv (J.map φ) → Q E φ

lemma Res.mono {x y : Ideal A × A}
    (h : ∀ (E : Type u) [CommRing E] (φ : A →+* E), P φ y → P φ x) (hx : Res I Q x) :
    Res I Q y := by
  obtain ⟨J, hJ, H⟩ := hx
  exact ⟨J, hJ, fun E _ φ hy hi => H E φ (h E φ hy) hi⟩

def Loc (Q : ∀ (E : Type u) [CommRing E], (A →+* E) → Prop) : Prop :=
  ∀ (E : Type u) [CommRing E] (φ : A →+* E) (T : Set E), Ideal.span T = ⊤ →
    (∀ d ∈ T, Q (Localization.Away d) ((algebraMap E _).comp φ)) → Q E φ

lemma cover (hQ : Loc Q) {x : Ideal A × A} {J : Ideal A} (hJ : Adm I J) (T : Finset A)
    (hT : (T : Set A) ⊆ J)
    (hle : ∀ (E : Type u) [CommRing E] (φ : A →+* E), P φ x → J.map φ ≤ Ideal.span (φ '' T))
    (h : ∀ b ∈ T, Res I Q (x * (J, b))) : Res I Q x := by
  choose! K hK H using h
  refine ⟨J * ∏ b ∈ T, K b, hJ.mul (Finset.prod_induction K (Adm I) (fun _ _ => Adm.mul)
    (adm_one I) hK), fun E _ φ hx hi => ?_⟩
  refine hQ E φ _ (local_gen φ hT (hle E φ hx)
    (inv_of_dvd (map_dvd' φ (dvd_mul_right _ _)) hi)) ?_
  rintro d ⟨b, hb, hd⟩
  refine H b hb _ _ ((hx.loc d).mul hd) ?_
  rw [← Ideal.map_map]
  exact inv_loc (inv_of_dvd
    (map_dvd' φ ((Finset.dvd_prod_of_mem K hb).mul_left J)) hi) d

lemma exists_prime (hQ : Loc Q) (h1 : ¬ Res I Q 1) : ∃ F : Submonoid (Ideal A × A), F ≤ M I ∧
    (∀ x ∈ F, ¬ Res I Q x) ∧ ∀ x ∈ F, ∀ J, Adm I J → ∀ T : Finset A, (T : Set A) ⊆ J →
      (∀ (E : Type u) [CommRing E] (φ : A →+* E), P φ x → J.map φ ≤ Ideal.span (φ '' T)) →
      ∃ b ∈ T, (J, b) ∈ F := by
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀
    {F : Submonoid (Ideal A × A) | F ≤ M I ∧ ∀ x ∈ F, ¬ Res I Q x} (fun c hc hch y hy => by
      refine ⟨sSup c, ⟨sSup_le fun G hG => (hc hG).1, fun x hx => ?_⟩, fun G hG => le_sSup hG⟩
      obtain ⟨G, hG, hxG⟩ := (Submonoid.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hx
      exact (hc hG).2 x hxG) ⊥ ⟨bot_le, fun x hx => by rwa [Submonoid.mem_bot.1 hx]⟩
  obtain ⟨hM, hN⟩ := hF.prop
  have hmax : ∀ y ∈ M I, y ∉ F → ∃ x ∈ F, Res I Q (x * y) := by
    intro y hy hyF
    by_contra hc
    push Not at hc
    refine hyF (hF.le_of_ge (y := F ⊔ Submonoid.powers y) ⟨sup_le hM
      (Submonoid.powers_le.2 hy), fun z hz hr => ?_⟩ le_sup_left
      (Submonoid.mem_sup_right (Submonoid.mem_powers y)))
    obtain ⟨x, hx, _, ⟨k, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hz
    exact hc x hx (hr.mono fun E _ φ h => (h.left hy.2).mul ((h.right (hM hx).2).pow k))
  refine ⟨F, hM, hN, fun x hx J hJ T hT hle => ?_⟩
  by_contra hc
  push Not at hc
  choose! f hf hr using fun b (hb : b ∈ T) => hmax (J, b) ⟨hJ, hT hb⟩ (hc b hb)
  have hp : ∏ b ∈ T, f b ∈ F := prod_mem hf
  refine hN _ (mul_mem hx hp) (cover hQ hJ T hT (fun E _ φ h => hle E φ (h.left (hM hp).2))
    fun b hb => (hr b hb).mono fun E _ φ h => ?_)
  exact (P.of_prod (fun c hc => hM (hf c hc))
    ((h.left (y := (J, b)) (hT hb)).right (hM hx).2) hb).mul (h.right (hM (mul_mem hx hp)).2)

def lim (F : Submonoid (Ideal A × A)) (hM : F ≤ M I) :
    Subalgebra A (Localization (F.map (MonoidHom.snd _ _))) where
  carrier := {z | ∃ x ∈ F, ∃ j ∈ x.1, algebraMap A _ x.2 * z = algebraMap A _ j}
  mul_mem' := by
    rintro z w ⟨x, hx, j, hj, e⟩ ⟨y, hy, k, hk, e'⟩
    refine ⟨x * y, mul_mem hx hy, j * k, Ideal.mul_mem_mul hj hk, ?_⟩
    rw [Prod.snd_mul, map_mul, map_mul, ← e, ← e']; ring
  add_mem' := by
    rintro z w ⟨x, hx, j, hj, e⟩ ⟨y, hy, k, hk, e'⟩
    refine ⟨x * y, mul_mem hx hy, j * y.2 + x.2 * k,
      add_mem (Ideal.mul_mem_mul hj (hM hy).2) (Ideal.mul_mem_mul (hM hx).2 hk), ?_⟩
    rw [Prod.snd_mul, map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring
  algebraMap_mem' a := ⟨1, one_mem _, a, by simp, by simp⟩

lemma exists_lim (F : Submonoid (Ideal A × A)) (hM : F ≤ M I) :
    ∃ (O : Type u) (_ : CommRing O) (φ : A →+* O), (∀ x ∈ F, P φ x) ∧
      (∀ z : O, ∃ x ∈ F, ∃ j ∈ x.1, φ x.2 * z = φ j) ∧ ∀ e, φ e = 0 → ∃ x ∈ F, x.2 * e = 0 := by
  refine ⟨lim F hM, inferInstance, algebraMap A _, fun x hx => ?_, fun z => ?_, fun e he => ?_⟩
  · have hu : IsUnit (algebraMap A (Localization (F.map (MonoidHom.snd _ _))) x.2) :=
      IsLocalization.map_units _ (⟨x.2, x, hx, rfl⟩ : F.map (MonoidHom.snd _ _))
    refine ⟨mem_nonZeroDivisors_iff_right.2 fun z hz => Subtype.ext ?_, fun j hj => ?_⟩
    · exact hu.mul_left_eq_zero.1 (congrArg Subtype.val hz)
    · obtain ⟨z, hz⟩ := hu.dvd (a := algebraMap A _ j)
      exact ⟨⟨z, x, hx, j, hj, hz.symm⟩, Subtype.ext hz⟩
  · obtain ⟨x, hx, j, hj, e⟩ := z.2
    exact ⟨x, hx, j, hj, Subtype.ext e⟩
  · obtain ⟨⟨_, x, hx, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff
      (F.map (MonoidHom.snd _ _)) (Localization _) e).1 (congrArg Subtype.val he)
    exact ⟨x, hx, h⟩

end FlatteningTheory.Zorn
