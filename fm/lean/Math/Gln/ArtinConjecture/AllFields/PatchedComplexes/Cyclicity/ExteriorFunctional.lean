import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.ExteriorSigns
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.CyclicPatchedModules.ExteriorSigns
open CategoryTheory Ideal
variable {A : Type} [CommRing A] {r p q : ℕ} {E X : Cx A} {Φ : Frame r E X}
  {u dL : Fin (r + 1) → A} {σ : Fin (r + 1)} {g j i : ℤ} {𝔯 𝔞 𝔟 𝔠 : Ideal A} {L : Bool → A} {v : E.X j} {a b l : A}

def Beta (Φ : Frame r E X) (v : E.X j) (l : A) (𝔟 : Ideal A) (x : X.X (j - g)) (a : A) : Prop :=
  ∃ w ∈ cyc Φ.W 𝔟 (j - g), ∃ t, cl 𝔟 x = cl 𝔟 (Φ.proj.f _ w) ∧ cl 𝔟 (Φ.Θ _ j w) = (a + l * t) • cl 𝔟 v

section
variable {x y : X.X (j - g)}
theorem Beta.intro {w : Φ.W.X (j - g)} (hw : w ∈ cyc Φ.W 𝔟 (j - g)) (h1 : cl 𝔟 x = cl 𝔟 (Φ.proj.f _ w))
    (h2 : cl 𝔟 (Φ.Θ _ j w) = a • cl 𝔟 v) : Beta Φ v l 𝔟 x a := ⟨w, hw, 0, h1, by simpa⟩
theorem Beta.zero : Beta Φ v l 𝔟 (0 : X.X (j - g)) 0 := .intro (zero_mem _) (by simp) (by simp)
theorem Beta.add : Beta Φ v l 𝔟 x a → Beta Φ v l 𝔟 y b → Beta Φ v l 𝔟 (x + y) (a + b) :=
  fun ⟨_, h, t, h1, h2⟩ ⟨_, k, s, k1, k2⟩ => ⟨_, add_mem h k, t + s, by simp [h1, k1], by rw [map_add, map_add, h2, k2]; module⟩
theorem Beta.smul (c : A) : Beta Φ v l 𝔟 x a → Beta Φ v l 𝔟 (c • x) (c * a) :=
  fun ⟨_, h, t, h1, h2⟩ => ⟨_, Submodule.smul_mem _ c h, c * t, by simp [h1], by rw [map_smul, map_smul, h2]; module⟩
theorem Beta.sub (h : Beta Φ v l 𝔟 x a) (k : Beta Φ v l 𝔟 y b) : Beta Φ v l 𝔟 (x - y) (a - b) := by
  have := h.add (k.smul (-1))
  rwa [neg_one_smul, neg_one_mul, ← sub_eq_add_neg x, ← sub_eq_add_neg a] at this
theorem Beta.sum {α : Type} (s : Finset α) {x : α → X.X (j - g)} {a : α → A} (h : ∀ c, Beta Φ v l 𝔟 (x c) (a c)) :
    Beta Φ v l 𝔟 (∑ c ∈ s, x c) (∑ c ∈ s, a c) := Finset.sum_hom_rel (r := Beta Φ v l 𝔟) .zero fun c _ _ => (h c).add
theorem Beta.mono (le : 𝔟 ≤ 𝔠) : Beta Φ v l 𝔟 x a → Beta Φ v l 𝔠 x a :=
  fun ⟨w, h, t, h1, h2⟩ => ⟨w, cyc_mono le h, t, cl_mono le h1, cl_smul_mono le h2⟩
theorem Beta.congr (e : cl 𝔟 y = cl 𝔟 x) : Beta Φ v l 𝔟 x a → Beta Φ v l 𝔟 y a := fun ⟨w, h, t, h1, h2⟩ => ⟨w, h, t, e.trans h1, h2⟩
theorem Beta.change (G : Gen 𝔟 v 𝔠) (e : a - b ∈ 𝔠 ⊔ span {l}) : Beta Φ v l 𝔟 x a → Beta Φ v l 𝔟 x b := fun ⟨w, h, t, h1, h2⟩ =>
  let ⟨s, hs⟩ := mem_sup_span.1 e
  ⟨w, h, t + s, h1, h2.trans (G.eq.2 (mem_of_eq hs))⟩
end

variable [IsLocalRing A] {Z : Bool → (E ⟶ E)} {dZ : Fin (r + 1) → (E ⟶ E)}

variable (Φ p q u σ g 𝔯 L dL v Z dZ) in
structure Ctx : Prop where
  hyp : Φ.Over p q u σ g j 𝔯 L dL
  laws : Φ.Laws p u g Z dZ
  genI : Gen (ParameterIdeal u) v 𝔯
  valZ : ∀ s, cl (ParameterIdeal u) ((Z s).f j v) = L s • cl (ParameterIdeal u) v
  class_dZ_apply : ∀ a, cl (ParameterIdeal u) ((dZ a).f j v) = dL a • cl (ParameterIdeal u) v
  reg_p : Reg 𝔯 (p : A)
  reg_L : Reg (𝔯 ⊔ span {(p : A)}) (L false)

theorem exists_exteriorFunctional_data (h : Φ.Over p q u σ g j 𝔯 L dL) (hp : Reg 𝔯 (p : A)) (hL : Reg (𝔯 ⊔ span {(p : A)}) (L false)) :
    ∃ (v : E.X j) (Z dZ : _), Ctx p q Φ u dL σ g 𝔯 L v Z dZ :=
  let ⟨v, G⟩ := exists_gen h.line.toIsTop
  let ⟨Z, dZ, a, b, c⟩ := h.laws
  ⟨v, Z, dZ, h, a, G, fun s => cl_eq_smul.2 (b s v G.mem), fun s => cl_eq_smul.2 (c s v G.mem), hp, hL⟩

namespace Ctx
variable (C : Ctx p q Φ u dL σ g 𝔯 L v Z dZ)
include C
local notation "P" => spanPSupIU p u
local notation "y₀" => Frame.i₀ Φ j (j - g - r) v

theorem generator_sup_span_prime : Gen P v (𝔯 ⊔ span {(p : A)}) := (C.genI.reduce C.hyp.line C.hyp.cut.ffE (prime_regular_mod_parameterIdeal C.hyp.units) C.reg_p).1
theorem off (c : i ≠ j) {y : E.X i} (hy : y ∈ cyc E P i) : cl P y = 0 :=
  (C.genI.reduce C.hyp.line C.hyp.cut.ffE (prime_regular_mod_parameterIdeal C.hyp.units) C.reg_p).2 i c y hy
theorem augmentation_compatibility (s : Bool) : IsChainMapMod P g (Φ.aug s) := (C.laws.augmentation_compatibility s).mono le_sup_right
theorem Theta_isChainMap : IsChainMapMod P g Φ.Θ := C.laws.Theta_isChainMap.mono le_sup_right

theorem exact {w : Φ.W.X i} (hw : w ∈ cyc Φ.W 𝔟 i) :
    cl 𝔟 (Φ.proj.f i w) = 0 ↔ ∃ x ∈ cyc (Φ.B false) 𝔟 i, cl 𝔟 ((Φ.incl false).f i x) = cl 𝔟 w := by
  rw [cl_eq_zero, (C.hyp.cut.tri 𝔟).exact i w hw]
  exact exists_congr fun x => and_congr_right' (cl_eq.symm.trans eq_comm)

theorem Θ_incl (le : ParameterIdeal u ≤ 𝔟) (G : Gen 𝔟 v 𝔠) {s : Bool} {x : (Φ.B s).X (j - g)} (hx : x ∈ cyc _ 𝔟 _) :
    cl 𝔟 (Φ.Θ _ j ((Φ.incl s).f _ x)) = L s • cl 𝔟 (Φ.aug s _ j x) := by
  obtain ⟨a, ha⟩ := G.gen (((C.laws.augmentation_compatibility s).mono le).map_cyc hx j)
  rw [((C.laws.Θ_incl s).mono le).square hx j, hom_cl_smul _ ha, cl_smul_mono le (C.valZ s), ha, smul_comm]

theorem beta_zero (le : ParameterIdeal u ≤ 𝔟) (G : Gen 𝔟 v 𝔠) {x : X.X (j - g)} (h : Beta Φ v (L false) 𝔟 x a) (e : cl 𝔟 x = 0) :
    a ∈ 𝔠 ⊔ span {L false} := by
  obtain ⟨w, hw, t, h1, h2⟩ := h
  obtain ⟨b, hb, f⟩ := (C.exact hw).1 (h1.symm.trans e)
  obtain ⟨c, hc⟩ := G.gen (((C.laws.augmentation_compatibility _).mono le).map_cyc hb j)
  rw [← (C.laws.Theta_isChainMap.mono le).cl_congr f j, C.Θ_incl le G hb, hc, smul_smul] at h2
  exact mem_sup_span.2 ⟨c - t, mem_of_eq (G.eq.1 h2.symm)⟩

theorem beta_rel (le : ParameterIdeal u ≤ 𝔟) (G : Gen 𝔟 v 𝔠) {x y : X.X (j - g)} (h : Beta Φ v (L false) 𝔟 x a) (k : Beta Φ v (L false) 𝔟 y b)
    {c : A} (e : cl 𝔟 x = c • cl 𝔟 y) : a - c * b ∈ 𝔠 ⊔ span {L false} := C.beta_zero le G (h.sub (k.smul c)) (by simp [e])

theorem point : ∃ b ∈ cyc (Φ.B true) (ParameterIdeal u) (j - g), Beta Φ v (L false) (ParameterIdeal u) (Φ.proj.f _ ((Φ.incl true).f _ b)) (L true) := by
  obtain ⟨pt, h1, h2⟩ := C.laws.point
  have hb := h1.map_cyc C.genI.mem (j - g)
  refine ⟨_, hb, .intro (hom_cyc _ hb) rfl ?_⟩
  have := h2.cl_congr C.genI.mem j
  rw [comp_at _ _ (j - g) _ (by omega), mat_same] at this
  rw [C.Θ_incl le_rfl C.genI hb]
  exact congrArg _ this

theorem ends {s : Bool} {b : (Φ.B s).X i} (hb : b ∈ cyc _ P i) (l : A)
    (h : ∀ η, i + deg η = j - g → ∃ t, cl P (Φ.aug s _ j (word (Φ.capB s) η i (j - g) b)) = (l * t) • cl P v) :
    ∃ b' ∈ cyc (Φ.B s) P i, l • cl P b' = cl P b := by
  obtain ⟨n, hn⟩ := C.hyp.cut.polar
  obtain ⟨k, k1, k2⟩ := hn.ends s
  have e := k2.cl_congr hb i
  rw [mat_same, Finset.sum_apply, LinearMap.sum_apply, map_sum] at e
  change cl P b = _ at e
  change cl P b ∈ (cyc (Φ.B s) P i).map (l • cl P)
  rw [e]
  refine Submodule.sum_mem _ fun η _ => ?_
  suffices ∀ i1 i2, i + deg η = i1 → i1 + g = i2 →
    cl P (k η i2 i (Φ.aug s i1 i2 (word (Φ.capB s) η i i1 b))) ∈ (cyc (Φ.B s) P i).map (l • cl P) from this _ _ rfl rfl
  intro i1 i2 e1 e2
  rcases eq_or_ne j i2 with rfl | c
  · obtain rfl : i1 = j - g := by omega
    obtain ⟨t, ht⟩ := h η e1
    rw [(k1 η).cl_smul ht i, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ ⟨_, (k1 η).map_cyc C.generator_sup_span_prime.mem i, rfl⟩
  · rw [(k1 η).cl_zero (C.off c.symm ((C.augmentation_compatibility s).map_cyc ((isCh_deg_word (C.laws.capB_isChainMap s) η).map_cyc hb i1) i2)) i]
    exact zero_mem _

theorem ends_zero {s : Bool} {b : (Φ.B s).X i} (hb : b ∈ cyc _ P i)
    (h : ∀ η, i + deg η = j - g → cl P (Φ.aug s _ j (word (Φ.capB s) η i (j - g) b)) = 0) : b ∈ boundary₂ _ P i := by
  obtain ⟨_, -, e⟩ := C.ends hb 0 fun η c => ⟨0, by simp [h η c]⟩
  rw [← cl_eq_zero, ← e, zero_smul]

theorem ends_above (s : Bool) : ∀ i > j - g, cyc (Φ.B s) P i ≤ boundary₂ _ P i := fun i c _ hb =>
  C.ends_zero hb fun η e => by have := deg_nonneg η; omega

theorem aug_word {b : (Φ.B false).X i} (hb : b ∈ cyc _ P i) {w : Φ.W.X i} (hw : w ∈ cyc _ P i)
    (h : cl P ((Φ.incl false).f i b) = L false • cl P w) {η : List (Cap r)} (e : i + deg η = j - g) :
    cl P (Φ.aug false _ j (word (Φ.capB false) η i (j - g) b)) = cl P (Φ.Θ _ j (word Φ.capW η i (j - g) w)) := by
  have hb' := (isCh_deg_word (C.laws.capB_isChainMap _) η).map_cyc hb (j - g)
  have ch := isCh_deg_word C.laws.capW_isChainMap η
  refine C.generator_sup_span_prime.cancel C.reg_L ((C.augmentation_compatibility _).map_cyc hb' j) (C.Theta_isChainMap.map_cyc (ch.map_cyc hw (j - g)) j) ?_
  rw [← C.Θ_incl le_sup_right C.generator_sup_span_prime hb']
  exact C.Theta_isChainMap.cl_smul (((null_word (C.laws.capB_isChainMap _) C.laws.capW_isChainMap C.laws.cap_incl η).square hb (j - g)).symm.trans
    (ch.cl_smul h (j - g))) j

theorem surj {x : X.X i} (hx : x ∈ cyc X P i) : ∃ w ∈ cyc Φ.W P i, cl P x = cl P (Φ.proj.f i w) := by
  simp only [cl_eq]
  refine (C.hyp.cut.tri P).surj i (fun b hb h => C.ends_zero hb fun η e => ?_) x hx
  rw [C.aug_word hb (zero_mem _) (by simpa [cl_eq_zero] using h) e]; simp

theorem pole {w : Φ.W.X i} (hw : w ∈ cyc _ P i) (N : Submodule A (X.X i ⧸ boundary₂ X P i))
    (h : ∀ η, j - g - r + deg η = i → ∀ a : A, (L false • cl P w = 0 → a ∈ 𝔯 ⊔ span {(p : A)}) →
      a • cl P (word Φ.capX η _ i y₀) ∈ N) : cl P (Φ.proj.f i w) ∈ N := by
  obtain ⟨n, hn⟩ := C.hyp.cut.polar
  obtain ⟨k, k1, k2⟩ := hn.pole
  have e := k2.cl_congr hw i
  rw [mat_same, Finset.sum_apply, LinearMap.sum_apply, map_sum] at e
  change cl P (Φ.proj.f i w) = _ at e
  rw [e]
  refine Submodule.sum_mem _ fun η _ => ?_
  suffices ∀ i1 i2, i + (g + r - deg η) = i1 → i1 + (-g - r) = i2 →
    cl P (word Φ.capX η i2 i (Φ.i₀ i1 i2 (k η i i1 w))) ∈ N from this _ _ rfl rfl
  intro i1 i2 e1 e2
  have ch := isCh_deg_word C.laws.capX_isChainMap η
  have hk := (k1 η).map_cyc hw i1
  rcases eq_or_ne j i1 with rfl | c
  · obtain rfl : i2 = j - g - r := by omega
    obtain ⟨a, ha⟩ := C.generator_sup_span_prime.gen hk
    rw [ch.cl_smul (C.laws.iZero_isChainMap.cl_smul ha (j - g - r)) i]
    refine h η (by omega) a fun z => C.reg_L _ (C.generator_sup_span_prime.ann.1 ?_)
    rw [mul_smul, ← ha, (k1 η).smul_cl_zero z j]
  · rw [ch.cl_zero (C.laws.iZero_isChainMap.cl_zero (C.off c.symm hk) i2) i]
    exact zero_mem _

theorem spans {x : X.X i} (hx : x ∈ cyc X P i) (N : Submodule A (X.X i ⧸ boundary₂ X P i))
    (h : ∀ η, j - g - r + deg η = i → cl P (word Φ.capX η _ i y₀) ∈ N) : cl P x ∈ N := by
  obtain ⟨w, hw, e⟩ := C.surj hx
  rw [e]; exact C.pole hw N fun η c a _ => N.smul_mem a (h η c)

theorem y_cyc : y₀ ∈ cyc X P _ := C.laws.iZero_isChainMap.map_cyc C.generator_sup_span_prime.mem (j - g - r)

theorem y_ann (h : a ∈ 𝔯 ⊔ span {(p : A)} ⊔ span {L false}) : a • cl P y₀ = 0 := by
  obtain ⟨t, ht⟩ := mem_sup_span.1 h
  have h1 := C.laws.iZero_isChainMap.smul_cl_zero (C.generator_sup_span_prime.ann.2 ht) (j - g - r)
  have h2 : L false • cl P y₀ = 0 := by
    rw [← C.laws.iZero_isChainMap.cl_smul (cl_smul_mono le_sup_right (C.valZ false)) (j - g - r), cl_eq_zero]
    simpa using C.laws.i₀_Z.map_cyc C.generator_sup_span_prime.mem (j - g - r)
  rwa [sub_smul, mul_comm, mul_smul, h2, smul_zero, sub_zero] at h1

theorem kills (h : a • cl P y₀ = 0) {x : X.X i} (hx : x ∈ cyc X P i) : a • cl P x = 0 :=
  (Submodule.mem_torsionBy_iff _ _).1 (C.spans hx _ fun η e =>
    (Submodule.mem_torsionBy_iff _ _).2 ((isCh_deg_word C.laws.capX_isChainMap η).smul_cl_zero h i))

theorem acyc (h : cl P y₀ = 0) (i : ℤ) : cyc X P i ≤ boundary₂ X P i := fun x hx => by
  simpa [cl_eq_zero] using C.kills (a := 1) (by simp [h]) hx

theorem detect {x : X.X i} (hx : x ∈ cyc X P i)
    (h : ∀ η, i + deg η = j - g → Beta Φ v (L false) P (word Φ.capX η i (j - g) x) 0) : x ∈ boundary₂ X P i := by
  obtain ⟨w, hw, e⟩ := C.surj hx
  obtain ⟨b, hb, f⟩ := (C.exact (Submodule.smul_mem _ (L false) hw)).1 (by
    rw [map_smul, map_smul, ← e, C.kills (C.y_ann self_mem) hx])
  rw [map_smul] at f
  obtain ⟨b', hb', f'⟩ := C.ends hb (L false) fun η c => by
    have hw' := (isCh_deg_word C.laws.capW_isChainMap η).map_cyc hw (j - g)
    obtain ⟨a, ha⟩ := C.generator_sup_span_prime.gen (C.Theta_isChainMap.map_cyc hw' j)
    have B : Beta Φ v (L false) P (word Φ.capX η i (j - g) x) a := .intro hw' (((isCh_deg_word C.laws.capX_isChainMap η).cl_congr e (j - g)).trans
      ((null_word C.laws.capW_isChainMap C.laws.capX_isChainMap C.laws.cap_proj η).square hw (j - g))) ha
    obtain ⟨t, ht⟩ := mem_sup_span.1 (C.beta_zero le_sup_right C.generator_sup_span_prime (B.sub (h η c)) (by simp))
    exact ⟨t, by rw [C.aug_word hb hw f c, ha, C.generator_sup_span_prime.eq]; exact mem_of_eq ht⟩
  have z : L false • cl P (w - (Φ.incl false).f i b') = 0 := by rw [map_sub, smul_sub, ← f, hom_cl_smul _ f'.symm, sub_self]
  have := C.pole (sub_mem hw (hom_cyc (Φ.incl false) hb')) ⊥ fun η c a ha =>
    (isCh_deg_word C.laws.capX_isChainMap η).smul_cl_zero (C.y_ann (mem_sup_left (ha z))) i
  rwa [map_sub, map_sub, (C.exact (hom_cyc (Φ.incl false) hb')).2 ⟨b', hb', rfl⟩, sub_zero, ← e, Submodule.mem_bot, cl_eq_zero] at this

theorem mirror {η : List (Cap r)} (e : deg η = r) : ∃ c, Beta Φ v (L false) P (word Φ.capX η _ (j - g) y₀) c ∧
    (c - ∑ a, alt (some a :: η) • dL a) • cl P y₀ = 0 := by
  obtain ⟨m, m1, m2, m3⟩ := C.laws.mirror η e
  have hw := m1.map_cyc C.generator_sup_span_prime.mem (j - g)
  obtain ⟨c, hc⟩ := C.generator_sup_span_prime.gen (C.Theta_isChainMap.map_cyc hw j)
  refine ⟨c, .intro hw ?_ hc, ?_⟩
  · have := m2.cl_congr C.generator_sup_span_prime.mem (j - g)
    rw [mat_comp_at _ _ (by omega), comp_at _ _ (j - g - r) _ (by omega)] at this
    exact this.symm
  · have := cl_eq_zero.2 (m3.map_cyc C.generator_sup_span_prime.mem (j - g - r))
    rw [comp_at _ _ j _ (by omega), LinearMap.comp_apply] at this
    refine (C.laws.iZero_isChainMap.cl_smul ?_ (j - g - r)).symm.trans this
    rw [Pi.sub_apply, Pi.sub_apply, comp_at _ _ (j - g) _ (by omega), LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hc, sub_smul,
      Finset.sum_apply, Finset.sum_apply, LinearMap.sum_apply, map_sum, Finset.sum_smul]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [smul_assoc, ← cl_smul_mono le_sup_right (C.class_dZ_apply a), ← map_zsmul, Pi.smul_apply, Pi.smul_apply, mat_same]; rfl
end Ctx
end ArtinAllFields.CyclicPatchedModules.ExteriorSigns
