import Gln.AnabelianGeometry.CoveringTowers.Cyclic.BrauerCharts

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer

open IsLocalRing Cech Matrix

variable {S V ι : Type} [CommRing S] [CommRing V] [IsLocalRing V] [Algebra S V] {t : S} {f : ι → S}

theorem IsCompletion.exists_equations (hV : IsCompletion V t) {I : Type} [Fintype I]
    (E : Submodule (ResidueField V) (I → ResidueField V)) :
    ∃ s : I → I → S, ∀ x, x ∈ E ↔ ∀ a, ∑ b, s a b • x b = 0 := by
  classical
  obtain ⟨F, hF⟩ := E.exists_isCompl
  obtain ⟨π, hπ⟩ : ∃ π : Module.End (ResidueField V) (I → ResidueField V), ∀ x, x ∈ E ↔ π x = 0 :=
    ⟨F.subtype ∘ₗ (E.quotientEquivOfIsCompl F hF).toLinearMap ∘ₗ E.mkQ, fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, map_eq_zero_iff _ F.injective_subtype,
        LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
      simp⟩
  choose v hv using fun a : I × I => residue_surjective (LinearMap.toMatrix' π a.1 a.2)
  obtain ⟨d, hd, h⟩ := hV.exists_denominator v 1
  choose s hs using h
  refine ⟨fun a b => s (a, b), fun x => ?_⟩
  have (a b : I) : s (a, b) • x b = algebraMap S _ d * (LinearMap.toMatrix' π a b * x b) := by
    rw [Algebra.smul_def, ← residue_algebraMap, ← hV.residue_eq (hs _), map_mul, hv, mul_assoc]
    rfl
  have hd : algebraMap S (ResidueField V) d ≠ 0 := (residue_ne_zero_iff_isUnit _).2 hd
  simp only [this, ← Finset.mul_sum, mul_eq_zero, hd, false_or]
  rw [hπ, ← LinearMap.toMatrix'_mulVec, funext_iff]
  rfl

theorem IsCompletion.exists_stationary [IsNoetherianRing S] (hV : IsCompletion V t) (hf : IsCover V f)
    {I M : Type} [Fintype I] [AddCommGroup M] [Module S M]
    (E : Submodule (ResidueField V) (I → ResidueField V)) (φ : M →ₗ[S] ι → I → ResidueField V)
    (hφ : ∀ c α, φ c α ∈ E) (B : ℕ → Submodule S M) (hB : Monotone B)
    (hc : ∀ j, ∀ c ∈ B j, ∀ a α β, φ c β a - φ c α a ∈ away (1 : Submodule S _) (f α * f β)) :
    ∃ m, ∀ j, ∀ c ∈ B j, ∃ c' ∈ B m, ∃ y ∈ E, ∀ α a,
      φ c α a - φ c' α a - y a ∈ away (1 : Submodule S _) (f α) := by
  have := hf.finite
  obtain ⟨o⟩ := hf.nonempty
  obtain ⟨s, hs⟩ := hV.exists_equations E
  let C (j : ℕ) : Submodule S (I → S) :=
    { carrier := {r | ∃ c ∈ B j, ∃ x : I → ResidueField V,
        (∀ α a, φ c α a - x a ∈ away (1 : Submodule S _) (f α)) ∧
          ∀ a, algebraMap S _ (r a) = ∑ b, s a b • x b}
      zero_mem' := ⟨0, zero_mem _, 0, by simp, by simp⟩
      add_mem' := fun ⟨c, hc, x, hx, h⟩ ⟨c', hc', x', hx', h'⟩ => ⟨c + c', add_mem hc hc', x + x',
        fun α a => by simpa [add_sub_add_comm] using add_mem (hx α a) (hx' α a),
        by simp [h, h', Finset.sum_add_distrib]⟩
      smul_mem' := fun r _ ⟨c, hc, x, hx, h⟩ => ⟨r • c, Submodule.smul_mem _ _ hc, r • x,
        fun α a => by simpa [smul_sub] using Submodule.smul_mem _ r (hx α a),
        by simp [h, Finset.mul_sum, Algebra.smul_def, mul_left_comm]⟩ }
  have hC : Monotone C := fun _ _ h _ ⟨c, hc, hx⟩ => ⟨c, hB h hc, hx⟩
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance ⟨C, hC⟩
  refine ⟨m, fun j c hcj => ?_⟩
  choose b hb hcb using fun a => coboundary_one (hf.depth.of_le (by norm_num)) hf.bijective
    (hc j c hcj a) fun _ _ _ => by ring
  obtain ⟨x, hx⟩ : ∃ x : I → ResidueField V, ∀ α a, φ c α a - x a ∈ away (1 : Submodule S _) (f α) :=
    ⟨fun a => φ c o a - b a o, fun α a => by convert hb a α using 1; linear_combination hcb a o α⟩
  have (a : I) : ∃ r, algebraMap S _ r = ∑ b, s a b • x b :=
    Submodule.mem_one.1 <| hf.mem_one fun α => by
      simpa [smul_sub, (hs _).1 (hφ c α) a] using
        Submodule.sum_mem _ (t := .univ) fun b _ => Submodule.smul_mem _ (s a b) (hx α b)
  choose r hr using this
  obtain ⟨c', hc', x', hx', hr'⟩ : r ∈ C m :=
    (hm _ (le_max_left m j)).ge (hC (le_max_right m j) ⟨c, hcj, x, hx, hr⟩)
  refine ⟨c', hc', x - x', (hs _).2 fun a => by simp [smul_sub, ← hr, ← hr'], fun α a => ?_⟩
  rw [Pi.sub_apply, sub_sub_sub_comm]
  exact sub_mem (hx α a) (hx' α a)

variable {n : ℕ} {κ : ι → Type} [∀ α, Fintype (κ α)]

variable (t f) in
structure IsBundle (w l : ∀ α, κ α → Fin n → V) : Prop where
  mem_chart : ∀ α β i j, l α i ⬝ᵥ w β j ∈ chart V t (f α * f β)
  residue : ∀ α β i j, ∃ s : S, residue V (l α i ⬝ᵥ w β j) = algebraMap S _ s
  sum : ∀ α x y, ∑ i, (y ⬝ᵥ w α i) * (l α i ⬝ᵥ x) = algebraMap S V (f α) ^ 2 * (y ⬝ᵥ x)

namespace IsBundle

variable {w l : ∀ α, κ α → Fin n → V} (h : IsBundle t f w l)
include h

theorem symm : IsBundle t f l w where
  mem_chart α β i j := by rw [dotProduct_comm, mul_comm]; exact h.mem_chart _ _ _ _
  residue α β i j := by rw [dotProduct_comm]; exact h.residue _ _ _ _
  sum α x y := by
    rw [dotProduct_comm y x, ← h.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, dotProduct_comm x, dotProduct_comm y]

theorem dotProduct_mem {α : ι} {g : S} (hg : f α ∣ g) {x y : Fin n → V}
    (hy : ∀ i, y ⬝ᵥ w α i ∈ chart V t g) (hx : ∀ i, l α i ⬝ᵥ x ∈ chart V t g) : y ⬝ᵥ x ∈ chart V t g :=
  mem_chart_of_pow_mul 2 hg (h.sum α x y ▸ sum_mem fun i _ => mul_mem (hy i) (hx i))

theorem exists_sub_smul (hf : IsCover V f) {α : ι} {τ : V} {x : Fin n → V}
    (hx : ∀ i, ∃ a ∈ chart V t (f α), τ ∣ l α i ⬝ᵥ x - a) :
    ∃ c, ∀ i, l α i ⬝ᵥ x - τ * (l α i ⬝ᵥ c) ∈ chart V t (f α) := by
  choose a ha hx using hx
  choose r hr using fun i => ((hf.isUnit α).pow 2).mul_right_dvd.2 (hx i)
  refine ⟨∑ j, r j • w α j, fun i => mem_chart_of_pow_mul 2 dvd_rfl ?_⟩
  rw [mul_sub, ← h.sum, dotProduct_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  convert mul_mem (chart_mul_self_le (h.mem_chart α α i j)) (ha j) using 1
  rw [dotProduct_smul, smul_eq_mul]
  linear_combination (l α i ⬝ᵥ w α j) * hr j

variable [IsDomain V] (hV : IsCompletion V t)
include hV

theorem residue_sub_mem {j : ℕ} {x : Fin n → V} {c : ι → Fin n → V}
    (hc : ∀ α i, l α i ⬝ᵥ x - algebraMap S V t ^ j * (l α i ⬝ᵥ c α) ∈ chart V t (f α))
    (α β γ : ι) (k : κ γ) :
    IsLocalRing.residue V (l γ k ⬝ᵥ (c β - c α)) ∈ away (1 : Submodule S _) (f α * f β) := by
  have hl (i) : l α i ⬝ᵥ (c β - c α) ∈ chart V t (f α * f β) := by
    have := h.dotProduct_mem (dvd_mul_left _ _) (x := x - algebraMap S V t ^ j • c β)
      (h.mem_chart α β i) fun i => chart_mono (dvd_mul_left _ _) (by simpa using hc β i)
    refine hV.mem_chart_of_parameter_mul (k := j) ?_
    convert sub_mem (chart_mono (dvd_mul_right _ (f β)) (hc α i)) this using 1
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  choose s hs using h.residue γ α k
  obtain ⟨e, he⟩ := Submodule.smul_mem _ (f β ^ 2) <| Submodule.sum_mem _ (t := .univ) fun i _ =>
    Submodule.smul_mem _ (s i) (hV.residue_mem (hl i))
  have := congrArg (IsLocalRing.residue V) (h.sum α (c β - c α) (l γ k))
  simp only [map_sum, map_mul, map_pow, hs, residue_algebraMap] at this
  refine ⟨e + 2, ?_⟩
  convert he using 1
  simp only [Algebra.smul_def, this, map_pow, map_mul]
  ring

variable [IsNoetherianRing S] (hf : IsCover V f)
include hf

theorem exists_mittagLeffler : ∃ m, ∀ (j : ℕ) (x : Fin n → V),
    (∀ α i, ∃ a ∈ chart V t (f α), algebraMap S V t ^ (m + j) ∣ l α i ⬝ᵥ x - a) →
    ∃ y, ∀ α i, ∃ a ∈ chart V t (f α),
      algebraMap S V t ^ (m + j + 1) ∣ l α i ⬝ᵥ (x - algebraMap S V t ^ j • y) - a := by
  have := hf.finite
  have := Fintype.ofFinite ι
  let B (j : ℕ) : Submodule S (ι → Fin n → V) :=
    { carrier := {c | ∃ x, ∀ α i, l α i ⬝ᵥ x - algebraMap S V t ^ j * (l α i ⬝ᵥ c α) ∈ chart V t (f α)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, fun α i => by
        simpa [mul_add, add_sub_add_comm] using add_mem (hx α i) (hy α i)⟩
      smul_mem' := fun r _ ⟨x, hx⟩ => ⟨r • x, fun α i => by
        simpa [smul_sub] using Subalgebra.smul_mem _ (hx α i) r⟩ }
  have ht (α : ι) (j : ℕ) : algebraMap S V t ^ j ∈ chart V t (f α) :=
    pow_mem (Subalgebra.algebraMap_mem _ _) _
  have hB : Monotone B := monotone_nat_of_le_succ fun j c ⟨x, hx⟩ =>
    ⟨algebraMap S V t • x, fun α i => by
      convert mul_mem (ht α 1) (hx α i) using 1
      rw [dotProduct_smul, smul_eq_mul]
      ring⟩
  let φ : (ι → Fin n → V) →ₗ[S] ι → (Σ α, κ α) → ResidueField V :=
    { toFun c α a := IsLocalRing.residue V (l a.1 a.2 ⬝ᵥ c α)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp only [Pi.smul_apply, dotProduct_smul]; rfl }
  let Λ := (Matrix.of fun a : Σ α, κ α => IsLocalRing.residue V ∘ l a.1 a.2).mulVecLin
  have hΛ (x : Fin n → V) (a) :
      Λ (IsLocalRing.residue V ∘ x) a = IsLocalRing.residue V (l a.1 a.2 ⬝ᵥ x) :=
    ((IsLocalRing.residue V).map_dotProduct (l a.1 a.2) x).symm
  obtain ⟨m, hm⟩ := hV.exists_stationary hf (LinearMap.range Λ) φ
    (fun c α => ⟨_, funext (hΛ (c α))⟩) B hB fun j c ⟨x, hx⟩ a α β => by
      simpa [φ] using h.residue_sub_mem hV hx α β a.1 a.2
  refine ⟨m, fun j x hx => ?_⟩
  choose c hc using fun α => h.exists_sub_smul hf (hx α)
  obtain ⟨c', ⟨x', hx'⟩, _, ⟨y, rfl⟩, hy⟩ := hm _ c ⟨x, hc⟩
  obtain ⟨y, rfl⟩ := (residue_surjective (R := V)).comp_left y
  refine ⟨x' + algebraMap S V t ^ m • y, fun α i => ?_⟩
  obtain ⟨a, ha, e⟩ := exists_lift (t := t) (hf.isUnit α) (hy α ⟨α, i⟩)
  obtain ⟨d, hd⟩ : algebraMap S V t ∣ l α i ⬝ᵥ c α - l α i ⬝ᵥ c' α - l α i ⬝ᵥ y - a := by
    rw [hV.dvd_sub_iff, e, hΛ]
    rfl
  refine ⟨_, add_mem (sub_mem (hc α i) (mul_mem (ht α j) (hx' α i))) (mul_mem (ht α (m + j)) ha), d, ?_⟩
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linear_combination algebraMap S V t ^ (m + j) * hd

theorem exists_section : ∃ x : Fin n → V, (∀ k, IsUnit (x k)) ∧ ∀ α i, l α i ⬝ᵥ x ∈ chart V t (f α) := by
  have := hf.finite
  obtain ⟨m, hm⟩ := h.exists_mittagLeffler hV hf
  obtain ⟨b, hb, hs⟩ := hV.exists_denominator (fun a : Σ α, κ α => l a.1 a.2 ⬝ᵥ 1) (m + 1)
  obtain ⟨x, hx⟩ := exists_limit hV.isPrecomplete (fun j (x : Fin n → V) => (∀ k, IsUnit (x k)) ∧
      ∀ α i, ∃ a ∈ chart V t (f α), algebraMap S V t ^ (m + (j + 1)) ∣ l α i ⬝ᵥ x - a)
    ⟨algebraMap S V b • 1, fun _ => hb.mul isUnit_one, fun α i => by
      obtain ⟨s, hs⟩ := hs ⟨α, i⟩
      exact ⟨_, Subalgebra.algebraMap_mem _ s, by rwa [dotProduct_smul]⟩⟩ fun j x hx => by
      obtain ⟨y, hy⟩ := hm _ x hx.2
      exact ⟨_, ⟨fun k => isUnit_of_residue_eq (by simp [hV.algebraMap_eq_zero]) (hx.1 k), hy⟩,
        fun k => by simp⟩
  refine ⟨x, fun k => ?_, fun α i => mem_chart_of_approx fun j => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := hx 0
    exact isUnit_of_residue_eq (hV.residue_eq (hxy k)) (hy.1 k)
  · obtain ⟨y, hy, hxy⟩ := hx j
    obtain ⟨a, ha, hya⟩ := hy.2 α i
    refine ⟨a, ha, ?_⟩
    rw [← sub_add_sub_cancel _ (l α i ⬝ᵥ y), ← dotProduct_sub]
    exact (Finset.dvd_sum fun k _ => (hxy k).mul_left _).add ((pow_dvd_pow _ (by omega)).trans hya)

end IsBundle

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer
