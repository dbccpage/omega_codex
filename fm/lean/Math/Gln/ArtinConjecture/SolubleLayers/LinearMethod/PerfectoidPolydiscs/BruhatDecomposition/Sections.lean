import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
noncomputable section
open Filter Topology Set
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_left productMap_right)
namespace ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition.HoledPerfectoidDisc
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {Ω Ω' : Geo p} (𝔅 : FarguesFontaineRing Λ) {Z : Set (Pt p R)} {Z' : Set (Pt p S)}

theorem mem_times {φ : R →ₐ[ℂ_[p]] Ω} {ψ : S →ₐ[ℂ_[p]] Ω} (h : .of φ ∈ Z) (k : .of ψ ∈ Z') : .of (productMap φ ψ) ∈ times Z Z' :=
  ⟨by rwa [Pt.comap_of, productMap_left], by rwa [Pt.comap_of, productMap_right]⟩

theorem ball_le {ρ : ℝ} (h : ρ ∈ Ioo 0 1) : ball Λ.B1.D ρ ⊆ spec Λ.B1.D := subset_biUnion_of_mem h

theorem bdd (M : ℝ) : ∀ᶠ ρ in 𝓝[<] 1, ρ ∈ Ioo 0 1 ∧ ∀ {Ω : Geo p} (φ : Hol Λ.B1.D →ₐ[ℂ_[p]] Ω), .of φ ∈ spec Λ.B1.D → ‖𝔅.one φ‖ ≤ M → .of φ ∈ ball Λ.B1.D ρ := by
  obtain ⟨r, r1, h⟩ := 𝔅.bdd_one M
  filter_upwards [Ioo_mem_nhdsLT one_pos, Ioo_mem_nhdsLT r1] with ρ a b
  exact ⟨a, fun φ m le f B k => h φ m le f B fun x hx => k x (hx.trans b.1.le)⟩

variable (Z) in
inductive Sec : (∀ Ω : Geo p, (R →ₐ[ℂ_[p]] Ω) → 𝔅.B Ω) → Prop
  | one (y : Hol Λ.B1.D →ₐ[ℂ_[p]] R) : MapsTo (Pt.comap y) Z (spec _) → Sec fun _ φ => 𝔅.one (φ.comp y)
  | ent (y : Hol (EntryDisc F) →ₐ[ℂ_[p]] R) : MapsTo (Pt.comap y) Z (spec _) → Sec fun _ φ => 𝔅.ent (φ.comp y)
  | const (k : K) : Sec fun _ _ => algebraMap K _ k
  | sub {s t} : Sec s → Sec t → Sec fun Ω φ => s Ω φ - t Ω φ
  | mul {s t} : Sec s → Sec t → Sec fun Ω φ => s Ω φ * t Ω φ

variable {𝔅}

theorem Sec.cont {s} (h : Sec 𝔅 Z s) : ∃ n : Pt p R → ℝ, ContinuousOn n Z ∧ ∀ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → n (.of φ) = ‖s Ω φ‖ := by
  let I := {y : Hol Λ.B1.D →ₐ[ℂ_[p]] R // MapsTo (Pt.comap y) Z (spec _)}
  let J := {y : Hol (EntryDisc F) →ₐ[ℂ_[p]] R // MapsTo (Pt.comap y) Z (spec _)}
  obtain ⟨P, e⟩ : ∃ P : MvPolynomial (I ⊕ J) K, ∀ Ω φ,
      s Ω φ = P.aeval (Sum.elim (fun i : I => 𝔅.one (φ.comp i.1)) fun j : J => 𝔅.ent (φ.comp j.1)) := by
    induction h with
    | one y h => exact ⟨.X (.inl ⟨y, h⟩), by simp⟩
    | ent y h => exact ⟨.X (.inr ⟨y, h⟩), by simp⟩
    | const k => exact ⟨.C k, by simp⟩
    | sub _ _ a b => obtain ⟨P, a⟩ := a; obtain ⟨Q, b⟩ := b; exact ⟨P - Q, by simp [a, b]⟩
    | mul _ _ a b => obtain ⟨P, a⟩ := a; obtain ⟨Q, b⟩ := b; exact ⟨P * Q, by simp [a, b]⟩
  simpa only [e] using 𝔅.cont R I J (·.1) (·.1) P Z (·.2) (·.2)

theorem Sec.map {s} (h : Sec 𝔅 Z s) (f : R →ₐ[ℂ_[p]] S) (hf : MapsTo (Pt.comap f) Z' Z) : Sec 𝔅 Z' fun Ω φ => s Ω (φ.comp f) := by
  induction h with
  | one y h => exact .one (f.comp y) (h.comp hf)
  | ent y h => exact .ent (f.comp y) (h.comp hf)
  | const k => exact .const k
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b

variable (𝔅) in
def Ext (i : Ω →ₐ[ℂ_[p]] Ω') (x : 𝔅.B Ω) (y : 𝔅.B Ω') : Prop := ∃ s, Sec 𝔅 {.of (.id ℂ_[p] Ω)} s ∧ s Ω (.id _ _) = x ∧ s Ω' i = y

variable {i : Ω →ₐ[ℂ_[p]] Ω'} {x x' : 𝔅.B Ω} {y y' : 𝔅.B Ω'}

theorem Sec.ext {s} (h : Sec 𝔅 Z s) {φ : R →ₐ[ℂ_[p]] Ω} (m : .of φ ∈ Z) : Ext 𝔅 i (s Ω φ) (s Ω' (i.comp φ)) :=
  ⟨_, h.map φ (mapsTo_singleton.2 m), rfl, rfl⟩

namespace Ext
theorem one {φ} (m : .of φ ∈ spec Λ.B1.D) : Ext 𝔅 i (𝔅.one φ) (𝔅.one (i.comp φ)) := ⟨_, .one φ (mapsTo_singleton.2 m), rfl, rfl⟩
theorem ent {φ} (m : .of φ ∈ spec (EntryDisc F)) : Ext 𝔅 i (𝔅.ent φ) (𝔅.ent (i.comp φ)) := ⟨_, .ent φ (mapsTo_singleton.2 m), rfl, rfl⟩
theorem const (k : K) : Ext 𝔅 i (algebraMap K _ k) (algebraMap K _ k) := ⟨_, .const k, rfl, rfl⟩
theorem mul : Ext 𝔅 i x y → Ext 𝔅 i x' y' → Ext 𝔅 i (x * x') (y * y') := by rintro ⟨_, a, rfl, rfl⟩ ⟨_, b, rfl, rfl⟩; exact ⟨_, a.mul b, rfl, rfl⟩
theorem smul (h : Ext 𝔅 i x y) (k : K) : Ext 𝔅 i (k • x) (k • y) := by simpa only [Algebra.smul_def] using (const k).mul h
theorem prod {J : Type} [Fintype J] {x : J → 𝔅.B Ω} {y : J → 𝔅.B Ω'} (h : ∀ j, Ext 𝔅 i (x j) (y j)) : Ext 𝔅 i (∏ j, x j) (∏ j, y j) :=
  Finset.prod_hom_rel (by simpa using const (𝔅 := 𝔅) (i := i) 1) fun j _ _ => (h j).mul

theorem norm (h : Ext 𝔅 i x y) (hi : ∀ a, ‖i a‖ = ‖a‖) : ‖y‖ = ‖x‖ := by
  obtain ⟨s, h, rfl, rfl⟩ := h
  obtain ⟨n, -, e⟩ := h.cont
  have : Pt.of i = .of (.id ℂ_[p] Ω) := Pt.ext hi
  rw [← e _ _ this, ← e _ _ rfl, this]

theorem eq_iff (hi : ∀ a, ‖i a‖ = ‖a‖) : Ext 𝔅 i x y → Ext 𝔅 i x' y' → (x = x' ↔ y = y') := by
  rintro ⟨_, a, rfl, rfl⟩ ⟨_, b, rfl, rfl⟩
  rw [← norm_sub_eq_zero_iff, ← norm ⟨_, a.sub b, rfl, rfl⟩ hi, norm_sub_eq_zero_iff]
end Ext

theorem prime (h : x ∈ 𝔅.W Ω) (ne : x ≠ 0) : ∃ θ : MulRingSeminorm (𝔅.B Ω), θ x = 0 ∧ (∀ c ∈ 𝔅.W Ω, θ c = 0 → ∃ k : K, c = k • x) ∧
    ∀ j, ∀ c ∈ 𝔅.W Ω ^ (j + 1), θ c = 0 → ∃ r ∈ 𝔅.W Ω ^ j, c = x * r := by
  have pos := norm_pos_iff.2 ne
  obtain ⟨M, H⟩ := 𝔅.eval (max ‖x‖ ‖x‖⁻¹) (by positivity)
  obtain ⟨θ, z, H⟩ := H Ω x h (inv_le_of_inv_le₀ pos le_sup_right) le_sup_left
  have k (j c) (hc : c ∈ 𝔅.W Ω ^ (j + 1)) (e : θ c = 0) : ∃ r ∈ 𝔅.W Ω ^ j, c = x * r := by
    simpa only [e, mul_zero, norm_le_zero_iff, sub_eq_zero] using (H j).2.1 c hc
  refine ⟨θ, z, fun c hc e => ?_, k⟩
  obtain ⟨r, hr, rfl⟩ := k 0 c (by simpa) e
  obtain ⟨k, rfl⟩ := Submodule.mem_one.1 (pow_zero (𝔅.W Ω) ▸ hr)
  exact ⟨k, by rw [Algebra.smul_def, mul_comm]⟩

variable (𝔅) in
theorem bezout {A : ℝ} (h : 0 < A) (n : ℕ) : ∃ M ≥ 0, ∀ (Ω : Geo p) (y : Fin n → 𝔅.B Ω), ∀ b ∈ 𝔅.W Ω, ‖b‖ ≤ A →
    (∀ j, y j ∈ 𝔅.W Ω ∧ A⁻¹ ≤ ‖y j‖ ∧ ‖y j‖ ≤ A ∧ ∀ k : K, A⁻¹ ≤ ‖b - k • y j‖) →
    ∀ x ∈ 𝔅.W Ω ^ (n + 1), ∃ v ∈ 𝔅.W Ω ^ n, ‖v‖ ≤ M * ‖x‖ ∧ ∃ r ∈ 𝔅.W Ω, b * v - x = (∏ j, y j) * r := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun Ω y b _ _ _ x hx => ⟨0, Submodule.zero_mem _, by simp, -x, by simpa using hx, by simp⟩⟩
  | succ n ih =>
  obtain ⟨C, C0, ih⟩ := ih
  obtain ⟨M, H⟩ := 𝔅.eval A h
  let E := |M n| * (A * |M 0|) * |M (n + 2)|
  refine ⟨E + A * C * A * (1 + A * E), by positivity, fun Ω y b hb le hy x hx => ?_⟩
  obtain ⟨m, lo, hi, far⟩ := hy 0
  obtain ⟨θ, z, H⟩ := H Ω _ m lo hi
  have mm {j} {a c : 𝔅.B Ω} (ha : a ∈ 𝔅.W Ω) (hc : c ∈ 𝔅.W Ω ^ j) : a * c ∈ 𝔅.W Ω ^ (j + 1) := by
    rw [pow_succ']; exact Submodule.mul_mem_mul ha hc
  have θb : 1 ≤ A * (|M 0| * θ b) := by
    obtain ⟨r, hr, e⟩ := (H 0).2.1 b (by simpa)
    obtain ⟨k, rfl⟩ := Submodule.mem_one.1 (pow_zero (𝔅.W Ω) ▸ hr)
    rw [mul_comm, ← Algebra.smul_def] at e
    exact (inv_le_iff_one_le_mul₀' h).1 ((far k).trans (e.trans (by grw [← le_abs_self])))
  obtain ⟨v, hv, e, bv⟩ : ∃ v ∈ 𝔅.W Ω ^ (n + 1), θ (x - b * v) = 0 ∧ ‖v‖ ≤ E * ‖x‖ := by
    obtain ⟨v, hv, e⟩ := (H n).2.2 b x fun e => by norm_num [e] at θb
    obtain ⟨r, hr, k⟩ := (H n).2.1 v hv
    refine ⟨_, Submodule.sub_mem _ hv (mm m hr), (apply_nonneg θ _).antisymm' ?_, k.trans ?_⟩
    · rw [mul_sub, ← sub_add]; exact (map_add_le_add θ _ _).trans (by simp [e, z])
    replace e : θ x = θ b * θ v := by simpa [e, sub_eq_zero] using abs_sub_map_le_sub θ x (b * v)
    calc _ ≤ |M n| * (A * (|M 0| * θ b)) * θ v := by grw [← θb, mul_one, ← le_abs_self]
      _ = |M n| * (A * |M 0|) * θ x := by rw [e]; ring
      _ ≤ _ := by grw [(H (n + 2)).1 x hx, le_abs_self (M (n + 2)), ← mul_assoc]
  obtain ⟨x', hx', k⟩ := (H _).2.1 _ (Submodule.sub_mem _ hx (mm hb hv))
  rw [e, mul_zero, norm_le_zero_iff, sub_eq_zero] at k
  have bx : ‖x'‖ ≤ A * (‖x‖ + A * (E * ‖x‖)) := by
    rw [← inv_mul_le_iff₀ h]; grw [lo, ← norm_mul, ← k, norm_sub_le, norm_mul, le, bv]
  obtain ⟨w, hw, bw, r, hr, e⟩ := ih Ω (fun j => y j.succ) b hb le (fun _ => hy _) x' hx'
  refine ⟨_, Submodule.add_mem _ hv (mm m hw), ?_, r, hr, by rw [Fin.prod_univ_succ]; linear_combination y 0 * e - k⟩
  grw [norm_add_le, norm_mul, bv, hi, bw, bx]; exact le_of_eq (by ring)

theorem exists_legs {j} (h : x ∈ 𝔅.W Ω ^ (j + 1)) :
    ∃ χ : Fin (j + 1) → Hol Λ.B1.D →ₐ[ℂ_[p]] Ω, (∀ j, .of (χ j) ∈ spec Λ.B1.D) ∧ ∏ j, 𝔅.one (χ j) = x := by
  obtain ⟨y, m, rfl⟩ := 𝔅.factor Ω j x h
  choose χ a b using fun j => (𝔅.isSec_one Ω).bij.2.2 (m j)
  exact ⟨χ, a, by simp only [b]⟩

theorem closed_dvd (hZ : IsSpace Z) {s c} (hs : Sec 𝔅 Z s) (hc : Sec 𝔅 Z c) {j}
    (H : ∀ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → c Ω φ ≠ 0 ∧ s Ω φ ∈ 𝔅.W Ω ^ (j + 1)) :
    ClosedCond Z fun Ω φ => ∃ r ∈ 𝔅.W Ω, s Ω φ = c Ω φ * r := by
  have pr : MapsTo (Pt.comap includeLeft) (times Z (spec Λ.B1.D)) Z := fun _ h => h.1
  obtain ⟨n, cn, hn⟩ := ((hs.map _ pr).sub ((hc.map _ pr).mul (.one includeRight fun _ h => h.2))).cont
  have zero (Ω ψ m) := (hn Ω ψ m).congr_left.trans norm_sub_eq_zero_iff
  refine ⟨closure (Pt.comap includeLeft '' (times Z (spec Λ.B1.D) ∩ n ⁻¹' {0})), isClosed_closure, fun Ω φ m => ⟨fun cl => ?_, ?_⟩⟩; swap
  · rintro ⟨r, hr, e⟩
    obtain ⟨χ, k, rfl⟩ := (𝔅.isSec_one Ω).bij.2.2 hr
    exact subset_closure ⟨_, ⟨mem_times m k, (zero _ _ (mem_times m k)).2 (by rwa [productMap_left, productMap_right])⟩,
      by rw [Pt.comap_of, productMap_left]⟩
  obtain ⟨V, le, cV, nV⟩ := hZ _ m
  obtain ⟨O, o, mO, sub⟩ := mem_nhdsWithin.1 nV
  obtain ⟨n₁, c₁, h₁⟩ := hs.cont
  obtain ⟨n₂, c₂, h₂⟩ := hc.cont
  obtain ⟨M, hM⟩ := cV.bddAbove_image ((c₁.div c₂ fun z m => by
    obtain ⟨Ω, φ, rfl⟩ := z.exists_geo; rw [h₂ _ _ m]; exact norm_ne_zero_iff.2 (H _ _ m).1).mono le)
  obtain ⟨ρ, hρ, bd⟩ := (bdd 𝔅 M).exists
  have cT := BerkovichPoints.isCompact_times cV (isCompact_ball Λ.B1.D hρ.2)
  have sT : times V (ball Λ.B1.D ρ) ⊆ times Z (spec _) := fun _ h => ⟨le h.1, ball_le hρ h.2⟩
  obtain ⟨z, ⟨hz, z0⟩, e⟩ := closure_minimal (by
      rintro _ ⟨mO, z, ⟨hz, z0⟩, rfl⟩
      obtain ⟨Ω, ψ, rfl⟩ := z.exists_geo
      refine ⟨_, ⟨⟨sub ⟨mO, hz.1⟩, bd (ψ.comp includeRight) hz.2 (hM ⟨_, sub ⟨mO, hz.1⟩, ?_⟩)⟩, z0⟩, rfl⟩
      have m : .of (ψ.comp includeLeft) ∈ Z := hz.1
      rw [Pi.div_apply, Pt.comap_of, h₁ _ _ m, h₂ _ _ m, (zero _ _ hz).1 z0, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 (H _ _ m).1)])
    ((cT.of_isClosed_subset ((cn.mono sT).preimage_isClosed_of_isClosed cT.isClosed (isClosed_singleton (x := 0))) inter_subset_left).image
      (Pt.continuous_comap includeLeft)).isClosed (o.inter_closure ⟨mO, cl⟩)
  obtain ⟨Ω', i, ψ, hi, rfl, e⟩ := Pt.exists_lift φ z e
  obtain ⟨r, hr, er⟩ : ∃ r ∈ 𝔅.W Ω', s Ω' (i.comp φ) = c Ω' (i.comp φ) * r :=
    ⟨𝔅.one (ψ.comp includeRight), (𝔅.isSec_one Ω').bij.1 (sT hz).2, by rw [← ‹_ = i.comp φ›]; exact (zero _ _ (sT hz)).1 z0⟩
  obtain ⟨χ, mχ, eχ⟩ := exists_legs (H _ _ m).2
  rw [Ext.eq_iff hi (.prod fun j => .one (mχ j)) (hs.ext m)] at eχ
  suffices ∃ (j : _) (k : K), s Ω' (i.comp φ) = c Ω' (i.comp φ) * k • 𝔅.one (i.comp (χ j)) from let ⟨j, k, e⟩ := this
    ⟨_, Submodule.smul_mem _ k ((𝔅.isSec_one Ω).bij.1 (mχ j)), (Ext.eq_iff hi (hs.ext m) ((hc.ext m).mul (.smul (.one (mχ j)) k))).2 e⟩
  by_cases ne : s Ω' (i.comp φ) = 0; · exact ⟨0, 0, by simpa⟩
  obtain ⟨θ, z, d, -⟩ := prime hr (right_ne_zero_of_mul (er ▸ ne))
  have := congrArg θ (eχ.trans er)
  rw [map_prod, map_mul, z, mul_zero, Finset.prod_eq_zero_iff] at this
  obtain ⟨j, mj, hj⟩ := this
  obtain ⟨k, hk⟩ := d _ ((𝔅.isSec_one Ω').bij.1 (mem_of_eq_of_mem (x := Pt.of (i.comp (χ j))) (Pt.ext fun _ => hi _) (mχ j))) hj
  exact ⟨j, k⁻¹, by rw [hk, inv_smul_smul₀ fun e => ne (eχ.symm.trans (Finset.prod_eq_zero mj (by rw [hk, e, zero_smul]))), er]⟩

end ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition.HoledPerfectoidDisc
