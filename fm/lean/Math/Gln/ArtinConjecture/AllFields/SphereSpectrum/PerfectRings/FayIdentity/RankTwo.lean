import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.FayIdentity.RankOne
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.LocallyConstantFunctions
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings.FayIdentity
open ArtinSoluble.Z.K (Af Pl idem cob)
open Kron
variable {E k : Type} [Field E] [NumberField E] [Field k] [TopologicalSpace k] [DiscreteTopology k]

section
variable {U 𝔞 𝔟 : Type} [AddCommGroup U] [AddCommGroup 𝔞] [Module E 𝔞] [One 𝔞] [AddCommGroup 𝔟] [Module E 𝔟] [One 𝔟] (D : KernelData E 𝔞 𝔟 k)
def translationDifference₂ (t : U) : (U → k) →ₗ[k] U → k := LinearMap.funLeft k k (· + t) - .id

def ΘL (b a : E) : (𝔞 × 𝔟 → k) →ₗ[k] k := D.μ ∘ₗ translationDifference₂ (b • 1, 0) ∘ₗ translationDifference₂ (0, a • 1) +
  D.α b ∘ₗ LinearMap.funLeft k k (·, (0 : 𝔟)) ∘ₗ translationDifference₂ (0, a • 1) + D.β a ∘ₗ LinearMap.funLeft k k ((0 : 𝔞), ·) ∘ₗ translationDifference₂ (b • 1, 0)

def ΘΘ (b a b' a' : E) : ((𝔞 × 𝔟) × 𝔞 × 𝔟 → k) →ₗ[k] k := ΘL D b a ∘ₗ .pi fun y => ΘL D b' a' ∘ₗ LinearMap.funLeft k k (y, ·)

lemma ΘΘ_apply (b a b' a' : E) (φ) : ΘΘ D b a b' a' φ = D.Θ b a fun y => D.Θ b' a' fun z => φ (y, z) := rfl

lemma ΘΘ_mul (b a b' a' : E) (φ ψ : 𝔞 × 𝔟 → k) : ΘΘ D b a b' a' (fun y => φ y.1 * ψ y.2) = D.Θ b a φ * D.Θ b' a' ψ := by
  show ΘL D b a (fun y => ΘL D b' a' (φ y • ψ)) = ΘL D b a φ * ΘL D b' a' ψ
  simp only [map_smul, smul_eq_mul, mul_comm _ (ΘL D b' a' ψ)]
  exact map_smul (ΘL D b a) (ΘL D b' a' ψ) φ

lemma map_dif₂ {T : Type} [AddCommGroup T] (L : (U → k) →ₗ[k] k) (e : T →+ U) (g : U → U) (φ : U → k) (c : k) (f : T → k)
    (h : ∀ t, L (fun y => φ (g y + e t)) = c * f t) (s t : T) : L (fun y => dif (e s) (dif (e t) φ) (g y)) = c * dif s (dif t f) 0 := by
  simp only [dif, mul_sub, ← h, ← map_sub, zero_add, map_add, map_zero, add_zero, add_assoc]; rfl
end

variable {p : ℕ} {P : Set (Pl E)} {χ : Eˣ →* k} (κ : Kron p 1 P χ)

variable (P) in
abbrev Z₂ : Type := (half P × half Pᶜ) × half P × half Pᶜ

variable (P) in
def j₂ : (Fin 2 → Af E) ≃ₜ Z₂ P := Homeomorph.finTwoArrow.trans ((sp P).prodCongr (sp P))
lemma j₂_apply (y) : j₂ P y = ((hl P (y 0), hl Pᶜ (y 0)), hl P (y 1), hl Pᶜ (y 1)) := rfl

variable (P) in
def pt₂ : Kron.Rat E (Fin 2) →+ Z₂ P := .mk' (fun t => ((t.1 0 • 1, t.2 0 • 1), t.1 1 • 1, t.2 1 • 1)) (by simp [add_smul])

lemma j₂_pt (t y) : j₂ P (pt P t + y) = j₂ P y + pt₂ P t := by
  rw [add_comm]
  simp only [j₂_apply, Pi.add_apply, map_add, hl_pt_eq_fst_smul, hl_compl_pt_eq_snd_smul]; rfl

def act₂ (γ : GL (Fin 2) E) (y : Z₂ P) : Z₂ P :=
  ((γ⁻¹.val 0 0 • y.1.1 + γ⁻¹.val 1 0 • y.2.1, γ.val 0 0 • y.1.2 + γ.val 0 1 • y.2.2),
    γ⁻¹.val 0 1 • y.1.1 + γ⁻¹.val 1 1 • y.2.1, γ.val 1 0 • y.1.2 + γ.val 1 1 • y.2.2)

lemma j₂_act (γ y) : j₂ P (act P γ y) = act₂ γ (j₂ P y) := by simp only [j₂_apply, hl_act_eq_sum_inv, hl_compl_act_eq_sum, Fin.sum_univ_two, act₂]

def ee : Unit ⊕ Unit ≃ Fin 2 := ⟨Sum.elim 0 1, ![.inl (), .inr ()], by decide, by decide⟩

def vx₂ (x : W E × W E) : Vx E (Fin 2) := sumVertex ee (vx 1 x.1, vx 1 x.2)

lemma allow_prod {x y z : W E × W E} (a : Edge₂ x y) (b : Edge₂ x z) (c : Edge₂ y z) :
    ((aff Unit P χ).prod (aff Unit P χ)).allowed [(vx 1 x.1, vx 1 x.2), (vx 1 y.1, vx 1 y.2), (vx 1 z.1, vx 1 z.2)] :=
  ⟨allow₃ 1 1 1 a.1 b.1 c.1, allow₃ 1 1 1 a.2 b.2 c.2⟩

lemma allow_vx₂ {x y z : W E × W E} (a : Edge₂ x y) (b : Edge₂ x z) (c : Edge₂ y z) : (aff (Fin 2) P χ).allowed [vx₂ x, vx₂ y, vx₂ z] :=
  (AffineCocycles.mor_sum P χ ee).allowed (allow_prod a b c)

def cc (φ : Z₂ P → k) (x y z : Vx E (Fin 2)) : k := I κ (j₂ P) [x, y, z] φ

lemma cc_prod : ∃ c : k, c * c = 1 ∧ ∀ U U' : Set (half P × half Pᶜ), IsTest .univ U → IsTest .univ U' → ∃ h, ∀ x y z,
    Edge₂ x y → Edge₂ x z → Edge₂ y z → cc κ ((U ×ˢ U').indicator 1) (vx₂ x) (vx₂ y) (vx₂ z) =
      c * (ed κ (U.indicator 1) x.1 y.1 * ed κ (U'.indicator 1) y.2 z.2) + del h x y z := by
  obtain ⟨u, h, -, e⟩ := κ.prod Unit Unit (Fin 2) ee
  refine ⟨(u : ℤ), by rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one], fun U U' t t' => ?_⟩
  let V := (j₁ P ⁻¹' U) ×ˢ (j₁ P ⁻¹' U')
  have hV : sumVec ee '' V = j₂ P ⁻¹' U ×ˢ U' := ((AffineCocycles.split (R := Af E) ee).image_symm_eq_preimage V).trans <| Set.ext fun y => by
    simp only [V, Set.mem_preimage, Set.mem_prod, j₁_apply, j₂_apply]; rfl
  refine ⟨fun x y => h [(vx 1 x.1, vx 1 x.2), (vx 1 y.1, vx 1 y.2)] V, fun x y z xy xz yz => ?_⟩
  have := e _ _ _ (allow_prod xy xz yz) (test_pre (j₁ P).isHomeomorph t) (test_pre (j₁ P).isHomeomorph t')
  simp only [Fintype.card_unit, mul_one, List.take, List.drop, List.map, cob] at this
  rw [cc, I_ind κ _ (allow_vx₂ xy xz yz) (t.prod t').univ, ← hV, ed, ed, I_ind κ _ (allow₂ xy.1) t, I_ind κ _ (allow₂ yz.2) t']
  simp only [del, V, vx₂, this]; ring

lemma exists_linearMap_eq_tor {M : Type} [AddCommGroup M] [Module k M] (b a b' a' : E) (c : W E × W E → W E × W E → W E × W E → M →ₗ[k] k) :
    ∃ L : M →ₗ[k] k, ∀ φ, L φ = tor b a b' a' fun x y z => c x y z φ :=
  ⟨⟨⟨fun φ => tor b a b' a' fun x y z => c x y z φ, fun _ _ => by simp only [map_add, tor_add]⟩,
    fun _ _ => by simp only [map_smul, smul_eq_mul, tor_mul, RingHom.id_apply]⟩, fun _ => rfl⟩

theorem exists_sign : ∃ c : k, ∀ b a b' a' φ, IsSch φ →
    ΘΘ (data κ) b a b' a' φ = c * tor b a b' a' fun x y z => cc κ φ (vx₂ x) (vx₂ y) (vx₂ z) := by
  obtain ⟨c, c1, e⟩ := cc_prod κ
  refine ⟨c, fun b a b' a' φ s => ?_⟩
  obtain ⟨L, hL⟩ := exists_linearMap_eq_tor b a b' a' fun x y z => I κ (j₂ P) [vx₂ x, vx₂ y, vx₂ z]
  simp only [cc] at e ⊢
  rw [← hL]
  refine schwartz_linearMap_ext_prod_indicator (ΘΘ (data κ) b a b' a') (c • L) s fun U U' t t' => ?_
  obtain ⟨h, e⟩ := e U U' t t'
  have : (U ×ˢ U').indicator (1 : Z₂ P → k) = fun y => U.indicator 1 y.1 * U'.indicator 1 y.2 :=
    funext fun ⟨_, _⟩ => Set.indicator_prod_one
  rw [LinearMap.smul_apply, hL, tor_congr e, tor_add, tor_del, tor_mul, tor_cup _ _ (ed_self_eq_zero κ (schwartz_indicator t)), add_zero, smul_eq_mul,
    ← mul_assoc, c1, one_mul, this, ΘΘ_mul, Θ_eq κ (schwartz_indicator t), Θ_eq κ (schwartz_indicator t')]

def frame (γ : GL (Fin 2) E) : Frame (LVx E (Fin 2)) (Kron.Rat E (Fin 2)) :=
  ⟨fun i j => actVx γ (sumLinearVertex ee ((1, sb i), (1, sb j))), (γ⁻¹.val 0, 0), (0, (γ.val · 0)), (γ⁻¹.val 1, 0), (0, (γ.val · 1))⟩

lemma frame_rat (γ : GL (Fin 2) E) (b a b' a' : E) : actRat γ (AffineCocycles.sumRat ee (rt b a) (rt b' a')) =
    b • (frame γ).x + a • (frame γ).l + b' • (frame γ).x' + a' • (frame γ).l' := by
  ext i <;> fin_cases i <;> simp [actRat, AffineCocycles.sumRat, sumVec, rt, ee, frame, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

lemma frame_isAligned (γ : GL (Fin 2) E) : (frame γ).Ok al := by
  have h (i j) (b a b' a' : E) (h : (b = 0 ∨ i = false) ∧ (a = 0 ∨ i = true) ∧ (b' = 0 ∨ j = false) ∧ (a' = 0 ∨ j = true)) :
      actRat γ (AffineCocycles.sumRat ee (rt b a) (rt b' a')) ∈ al ((frame γ).v i j) :=
    (actRat_mem_along γ _ _).2 (AffineCocycles.along_sum ee (rankOnePoint_mem_along h.1 h.2.1) (rankOnePoint_mem_along h.2.2.1 h.2.2.2))
  simp only [frame_rat] at h
  exact ⟨fun j => by simpa using h false j 1 0 0 0, fun j => by simpa using h true j 0 1 0 0,
    fun j => by simpa using h j false 0 0 1 0, fun j => by simpa using h j true 0 0 0 1⟩

theorem ΘΘ_frame : ∃ c : k, ∀ φ, IsSch φ → ∀ γ : GL (Fin 2) E, γ.det = 1 → ∀ b a b' a' s t,
    ΘΘ (data κ) b a b' a' (fun y => dif (pt₂ P s) (dif (pt₂ P t) φ) (act₂ γ y)) = c * dif s (dif t ((frame γ).val (cc κ φ) b a b' a')) 0 := by
  obtain ⟨c, hc⟩ := exists_sign κ
  refine ⟨c, fun φ s γ d b a b' a' => map_dif₂ _ _ _ _ _ _ fun t => ?_⟩
  have s' := schwartz_translate s (pt₂ P t)
  rw [hc _ _ _ _ _ (schwartz_comp_closedEmbedding s' (homeo_conj (j₂ P) (actHomeo P γ).isHomeomorph (j₂_act γ)).isClosedEmbedding)]
  refine congrArg _ (tor_congr fun x y z xy xz yz => ?_)
  have a := allow_vx₂ (P := P) (χ := χ) xy xz yz
  have e (x) : Prod.map id (t + ·) (Prod.map (actVx γ) (actRat γ) (vx₂ x)) = (frame γ).vx t x :=
    Prod.ext rfl ((congrArg (t + ·) (frame_rat γ _ _ _ _)).trans (by simp only [Frame.vx, add_assoc]))
  refine (I_act κ _ a s' γ _ (j₂_act γ)).trans ?_
  rw [d, map_one, one_mul]
  refine (I_tr κ _ (allowed_sym a (.inl ⟨γ, rfl⟩)) s t (· + pt₂ P t) (j₂_pt t)).trans ?_
  simp only [List.map, e, cc]

lemma closed_cc {φ : Z₂ P → k} (s : IsSch φ) : Closed al (cc κ φ) := fun w x y z a => by
  have := I_closed κ (j₂ P) (allow a) s
  simp only [cob] at this
  simp only [cc]
  linear_combination this

lemma exists_sl (a b c d : E) (h : a * d - b * c = 1) : ∃ γ : GL (Fin 2) E, γ.det = 1 ∧ γ.val = !![a, b; c, d] ∧ γ⁻¹.val = !![d, -b; -c, a] :=
  have e := (Matrix.det_fin_two_of a b c d).trans h
  ⟨Matrix.SpecialLinearGroup.toGL ⟨_, e⟩, Units.ext e, rfl, Matrix.adjugate_fin_two_of a b c d⟩

variable [Fact p.Prime] [CharP k p] (h𝔞 : IsLine p E (half P)) (h𝔟 : IsLine p E (half Pᶜ))
include h𝔞 h𝔟

lemma wild_pt₂ {t} (h : t ≠ 0) : Wild k (pt₂ P t) := by
  simp only [Ne, Prod.ext_iff, funext_iff, Fin.forall_fin_two, not_and_or] at h
  rcases h with (h | h) | h | h
  · exact .comap (.fst _ _) (.comap (.fst _ _) (h𝔞.wild k h))
  · exact .comap (.snd _ _) (.comap (.fst _ _) (h𝔞.wild k h))
  · exact .comap (.fst _ _) (.comap (.snd _ _) (h𝔟.wild k h))
  · exact .comap (.snd _ _) (.comap (.snd _ _) (h𝔟.wild k h))

lemma van_cc {φ : Z₂ P → k} (s : IsSch φ) (L : List (Kron.Rat E (Fin 2))) (hL : ∀ t ∈ L, t ≠ 0) : ∃ h, ∀ t ∈ L, Van al (cc κ φ + del h) t := by
  refine exists_van (fun φ : {φ // IsSch φ} => cc κ φ.1) (fun φ => closed_cc κ φ.2) L (fun t m φ => ?_) ⟨φ, s⟩
  obtain ⟨ψ, s, e⟩ := φ.2.exists_dif (wild_pt₂ h𝔞 h𝔟 (hL t m))
  refine ⟨⟨ψ, s⟩, fun x y z a => ?_⟩
  rw [← e]
  exact (map_sub (I κ _ _) (fun y => ψ (y + pt₂ P t)) ψ).trans (congrArg (· - _) (I_tr κ _ (allow a) s t (· + pt₂ P t) (j₂_pt t)))

theorem fay_identity (a₁ a₂ a₃ : E) (φ : Z₂ P → k) (s : IsSch φ) :
    ((data κ).Θ 1 a₁ fun y => (data κ).Θ 1 a₂ fun z => dif ((1, 0), -1, 0) (dif ((0, a₃ • 1), 0, a₃ • 1) φ) (y, z)) =
    ((data κ).Θ 1 a₁ fun y => (data κ).Θ 1 a₃ fun z => dif ((1, 0), 0) (dif (0, 0, a₂ • 1) φ) ((y.1, y.2 + z.2), z.1 - y.1, z.2)) +
    (data κ).Θ 1 a₃ fun y => (data κ).Θ (-1) a₂ fun z => dif (0, 1, 0) (dif ((0, a₁ • 1), 0) φ) ((y.1 - z.1, y.2), z.1, y.2 + z.2) := by
  obtain ⟨A, dA, a1, a2⟩ := exists_sl (1 : E) 0 0 1 (by simp)
  obtain ⟨B, dB, b1, b2⟩ := exists_sl (1 : E) 1 0 1 (by simp)
  obtain ⟨C, dC, c1, c2⟩ := exists_sl (1 : E) 0 1 1 (by simp)
  obtain ⟨h, hv⟩ := van_cc κ h𝔞 h𝔟 s ((frame A).dirs ++ (frame B).dirs ++ (frame C).dirs) (by
    simp only [frame, Frame.dirs, a1, a2, b1, b2, c1, c2, List.forall_mem_append, List.forall_mem_cons]
    simp [funext_iff])
  have e := fay_identity_of_vanishing ((closed_cc κ s).add_del h) (frame_isAligned A) (frame_isAligned B) (frame_isAligned C)
    (by simp only [frame, Frame.dirs, a1, a2, b1, b2]; simp [funext_iff])
    (by simp only [frame, Frame.dirs, a1, a2, b1, b2, c1, c2]; simp [funext_iff]) hv a₁ a₂ a₃
  obtain ⟨c, hc⟩ := ΘΘ_frame κ
  replace e := congrArg (c * · 0) e
  simp only [Frame.val_del, Pi.add_apply, mul_add, ← hc φ s A dA, ← hc φ s B dB, ← hc φ s C dC] at e
  simp only [ΘΘ_apply, act₂, frame, pt₂, AddMonoidHom.mk'_apply, a1, a2, b1, b2, c1, c2] at e
  simpa [neg_add_eq_sub, ← sub_eq_add_neg, Prod.mk_zero_zero] using e

end ArtinAllFields.SphereSpectrum.PerfectRings.FayIdentity
