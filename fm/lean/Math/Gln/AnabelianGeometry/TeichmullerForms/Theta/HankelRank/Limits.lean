import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.HankelArray
import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Patterns

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open MeasureTheory Filter Topology Nil

variable {p : ℕ} [Fact p.Prime] {U ι J : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] {σ : Embedding} {f g : U → Qbar} {F G : U → ℂ}

theorem tendsto_mul_bounded {Γ : Type} {l : Filter Γ} {E F : Γ → ℂ} (hE : Tendsto E l (𝓝 0))
    (hF : Nil.Bounded F) : Tendsto (fun y => E y * F y) l (𝓝 0) :=
  hE.zero_mul_isBoundedUnder_le (isBoundedUnder_of hF)

theorem eq_of_tendsto_sub (hF : IsNil p F) (hG : IsNil p G)
    (h : Tendsto (fun y => F y - G y) (conull U) (𝓝 0)) : F = G :=
  (hF.nilPart_eq (F := F) (by simp)).symm.trans (hG.nilPart_eq h)

theorem eq_of_mul_eq_mul (hF : IsNil p F) (hG : IsNil p G) {C : U → ℂ} (hC : ∀ᶠ y in conull U, C y ≠ 0)
    (h : ∀ y, C y * F y = C y * G y) : F = G :=
  eq_of_tendsto_sub hF hG <| tendsto_nhds_of_eventually_eq <| hC.mono fun y hy =>
    sub_eq_zero.2 (mul_left_cancel₀ hy (h y))

variable (p) in
structure HasNilLimit (σ : Embedding) (f : U → Qbar) (F : U → ℂ) : Prop where
  isNil : IsNil p F
  hasLimit : HasLimit σ f F

theorem hasNilLimit_nilPart (h : IsAlmostNil p fun y => σ (f y)) :
    HasNilLimit p σ f (nilPart p fun y => σ (f y)) := ⟨h.isNil, h.tendsto⟩

namespace HasNilLimit

variable (p σ) in
theorem const (c : Qbar) : HasNilLimit p σ (fun _ : U => c) fun _ => σ c :=
  ⟨(isNilsequence_const _).isNil, by simp [HasLimit]⟩

theorem zero : HasNilLimit p σ (fun _ : U => 0) fun _ => 0 := by simpa using const p σ (U := U) 0

theorem congr (hf : HasNilLimit p σ f F) (h : ∀ y, F y = G y) : HasNilLimit p σ f G := funext h ▸ hf

theorem eq (hf : HasNilLimit p σ f F) (hg : HasNilLimit p σ g G) (h : ∀ᶠ y in conull U, f y = g y) : F = G :=
  eq_of_tendsto_sub hf.1 hg.1 <| sub_zero (0 : ℂ) ▸
    (Tendsto.sub hg.2 hf.2).congr' (h.mono fun y h => by simp [h])

theorem eq_zero (hf : HasNilLimit p σ f F) (h : ∀ᶠ y in conull U, f y = 0) (y : U) : F y = 0 :=
  congrFun (hf.eq zero h) y

theorem add (hf : HasNilLimit p σ f F) (hg : HasNilLimit p σ g G) :
    HasNilLimit p σ (fun y => f y + g y) fun y => F y + G y :=
  ⟨hf.1.add hg.1, by simpa [HasLimit, add_sub_add_comm] using Tendsto.add hf.2 hg.2⟩

theorem mul (hf : HasNilLimit p σ f F) (hg : HasNilLimit p σ g G) :
    HasNilLimit p σ (fun y => f y * g y) fun y => F y * G y := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  simp only [HasLimit, map_mul]
  convert ((Tendsto.mul hf.2 hg.2).add (tendsto_mul_bounded hf.2 hg.1.bounded)).add
    (tendsto_mul_bounded hg.2 hf.1.bounded) using 2 <;> ring

theorem neg (hf : HasNilLimit p σ f F) : HasNilLimit p σ (fun y => -f y) fun y => -F y := by
  simpa using (const p σ (-1)).mul hf

theorem sub (hf : HasNilLimit p σ f F) (hg : HasNilLimit p σ g G) :
    HasNilLimit p σ (fun y => f y - g y) fun y => F y - G y := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {f : ι → U → Qbar} {F : ι → U → ℂ} (s : Finset ι) (h : ∀ i, HasNilLimit p σ (f i) (F i)) :
    HasNilLimit p σ (fun y => ∑ i ∈ s, f i y) fun y => ∑ i ∈ s, F i y := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih

theorem prod {f : ι → U → Qbar} {F : ι → U → ℂ} (s : Finset ι) (h : ∀ i, HasNilLimit p σ (f i) (F i)) :
    HasNilLimit p σ (fun y => ∏ i ∈ s, f i y) fun y => ∏ i ∈ s, F i y := by
  induction s using Finset.cons_induction with
  | empty => simpa using const p σ (U := U) 1
  | cons i s _ ih => simpa only [Finset.prod_cons] using (h i).mul ih

theorem eval {f : ι → U → Qbar} {F : ι → U → ℂ} (h : ∀ i, HasNilLimit p σ (f i) (F i))
    (P : MvPolynomial ι Qbar) : HasNilLimit p σ (fun y => P.eval (f · y)) fun y => P.eval₂ σ.hom (F · y) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using const p σ (U := U) a
  | add P Q hP hQ => simpa using hP.add hQ
  | mul_X P i hP => simpa using hP.mul (h i)

theorem comp (hf : HasNilLimit p σ f F) (φ : V →ₗ[ℚ_[p]] U) (hφ : Function.Surjective φ) :
    HasNilLimit p σ (fun y => f (φ y)) fun y => F (φ y) :=
  ⟨hf.1.comp φ, Tendsto.comp hf.2 (map_conull φ.toAddMonoidHom hφ).le⟩

theorem translate (hf : HasNilLimit p σ f F) (a : U) :
    HasNilLimit p σ (fun y => f (y + a)) fun y => F (y + a) :=
  ⟨hf.1.translate a, Tendsto.comp hf.2 (tendsto_add_conull a)⟩

theorem array [Fintype J] {I : ℕ} (hf : HasNilLimit p σ f F) (n : Fin I × Fin I) (j : J) :
    HasNilLimit p σ (fun z => f (arrayPoint n j z)) fun z => F (arrayPoint n j z) :=
  ⟨hf.1.comp (arrayMap p U n j), Tendsto.comp hf.2 (tendsto_arrayPoint n j)⟩

end HasNilLimit

variable [FiniteDimensional ℚ_[p] U]

theorem IsFraction.ae_hasNilLimit_div (hg : IsFraction p g) (h0 : ∃ᶠ y in conull U, g y ≠ 0) :
    ∀ᵐ σ : Embedding, ∀ {f F G}, IsNil p F → HasNilLimit p σ g G →
      HasNilLimit p σ f (fun y => G y * F y) → HasNilLimit p σ (fun y => f y / g y) F := by
  filter_upwards [hg.inv.ae_boundedInDensity] with σ hσ f F G hF hG hf
  have := Tendsto.sub hf.2 (tendsto_mul_bounded hG.2 hF.bounded)
  rw [sub_zero] at this
  refine ⟨hF, (hσ.tendsto_mul this).congr' ((hg.eventually_ne_zero h0).mono fun y h => ?_)⟩
  have : σ (g y) ≠ 0 := by simpa
  simp only [map_inv₀, map_div₀]
  field_simp
  ring

theorem HasRelation.exists_expansion [Fintype ι] [DecidableEq ι] [Fintype J] {h : ι → U → Qbar} {j : ι → J}
    (hr : HasRelation h j) (hh : ∀ l, IsFraction p (h l))
    (hlim : ∃ᵐ σ, ∃ g : ι → U → ℂ, ∀ l, HasNilLimit p σ (h l) (g l)) :
    ∃ L : Finset ι, L.Nonempty ∧ ∀ l₀ ∈ L, ∀ e : J → ℕ, e (j l₀) = 1 → ∃ (s : ι → U) (c : ι → U → Qbar),
      (∀ l, j l = j l₀ → s l = 0) ∧ (∀ l, IsFraction p (c l)) ∧ (∃ᶠ u in conull U, c l₀ u ≠ 0) ∧
      ∀ σ (g : ι → U → ℂ), (∀ l, HasNilLimit p σ (h l) (g l)) →
        ∃ C : ι → U → ℂ, (∀ l, HasNilLimit p σ (c l) (C l)) ∧ ∀ (ω : Curvature p U) u,
          C l₀ u * component ω (g l₀) u =
            -∑ l ∈ L.erase l₀, C l u * component ω (g l) (e (j l) • u + s l) := by
  classical
  obtain ⟨I, n, P, ⟨l, hl⟩, hr⟩ := hr.exists_linear
  let A := {n' // n' ≠ n} × ι
  let c (l : ι) (z : ArraySpace U J I) := (P l).eval fun a => h a.2 (arrayPoint a.1.1 (j a.2) z)
  let C (σ : Embedding) (g : ι → U → ℂ) (l : ι) (z : ArraySpace U J I) :=
    (P l).eval₂ σ.hom fun a => g a.2 (arrayPoint a.1.1 (j a.2) z)
  have hC {σ} {g : ι → U → ℂ} (hg : ∀ l, HasNilLimit p σ (h l) (g l)) (l) :
      HasNilLimit p σ (c l) (C σ g l) := .eval (fun a : A => (hg a.2).array _ _) _
  refine ⟨Finset.univ.filter fun l => ∃ᶠ z in conull _, c l z ≠ 0, ⟨l, by simpa using hl⟩,
    fun l₀ hl₀ e he => ?_⟩
  obtain ⟨σ₀, ⟨g₀, hg₀⟩, hσ₀⟩ := (hlim.and_eventually <|
    (IsFraction.eval (fun a : A => (hh a.2).array a.1.1 (j a.2)) (P l₀)).ae_limit_ne_zero
      (Finset.mem_filter.1 hl₀).2).exists
  obtain ⟨z₀, hz₀⟩ := (hσ₀ _ (hC hg₀ l₀).2).exists
  let d (i i' : Fin I) : ℕ := if i = i' then 0 else 1
  let w (u : U) : ArraySpace U J I := (fun j => e j • u, fun i => d i n.1 • u, fun i => d i n.2 • u)
  have hw (a j u z) :
      arrayPoint a j (w u + z) = (e j + d a.1 n.1 + d a.2 n.2) • u + arrayPoint a j z := by
    simp only [arrayPoint, w, add_smul, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    abel
  obtain ⟨z, hz⟩ := add_left_surjective (w (arrayPoint n (j l₀) z₀)) z₀
  have hz0 : arrayPoint n (j l₀) z = 0 := by simpa [hw, he, d] using congrArg (arrayPoint n (j l₀)) hz
  have hline {σ} {g : ι → U → ℂ} (hg : ∀ l, HasNilLimit p σ (h l) (g l)) (l) :
      HasNilLimit p σ (fun u => c l (w u + z)) fun u => C σ g l (w u + z) := by
    refine .eval (fun a : A => ?_) _
    simp only [hw, ← Nat.cast_smul_eq_nsmul ℚ_[p]]
    refine ((hg a.2).translate _).comp (LinearMap.lsmul ℚ_[p] U _) fun u =>
      ⟨_, smul_inv_smul₀ (Nat.cast_ne_zero.2 fun h => a.1.2 (Prod.ext ?_ ?_)) u⟩ <;> grind
  refine ⟨fun l => arrayPoint n (j l) z, fun l u => c l (w u + z), fun l hl => by simp only [hl, hz0],
    fun l => .eval (fun a : A => ?_) _,
    not_eventually.1 fun h => hz₀ (hz ▸ (hline hg₀ l₀).eq_zero h _), fun σ g hg => ⟨_, hline hg, fun ω u => ?_⟩⟩
  · simp only [hw, ← Nat.cast_smul_eq_nsmul ℚ_[p]]
    exact ((hh a.2).translate _).comp (LinearMap.lsmul ℚ_[p] U _)
  have key (z) : ∑ l, C σ g l z * component ω (g l) (arrayPoint n (j l) z) = 0 := by
    have hs (l) : IsSplit p fun x => C σ g l (arrayShift n x + z) := .eval₂ _ (fun a : A => by
      simp only [arrayPoint_arrayShift]
      split_ifs with h1 h2
      · exact absurd (Prod.ext h1 h2) a.1.2
      · simpa using IsSplit.fst ((hg a.2).1.translate _)
      · simpa using IsSplit.snd ((hg a.2).1.translate _)
      · exact .const _) _
    simpa [component_translate (hg _).1.isAlmostNil] using
      sum_mul_component_eq_zero hs (fun l => (hg l).1.translate (arrayPoint n (j l) z)) (fun x => by
        refine .trans (Finset.sum_congr rfl fun l _ => ?_) ((HasNilLimit.sum .univ fun l =>
          (hC hg l).mul ((hg l).array n (j l))).eq_zero hr (arrayShift n x + z))
        rw [arrayPoint_arrayShift, ite_eq_left rfl, ite_eq_left rfl]) ω 0
  have key := key (w u + z)
  rw [← Finset.sum_filter_of_ne (p := fun l => ∃ᶠ z in conull _, c l z ≠ 0),
    ← Finset.add_sum_erase _ _ hl₀] at key
  · simpa only [hw, d, ite_true, add_zero, he, one_smul, hz0] using eq_neg_of_add_eq_zero_left key
  · exact fun l _ h => not_eventually.1 fun h0 => left_ne_zero_of_mul h ((hC hg l).eq_zero h0 _)

end MainClauses.AnabelianReciprocity.Forms.Theta
