import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.Periods
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace ArtinGaloisProofs.SupercuspidalWhittakerSupport
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem unitriangular_blockUnipotent {i : ℕ} (z : RamanujanSelberg.Blk (m + 1) i → x.K) : UniT (RamanujanSelberg.uni z) := by
  intro a b hab
  show (1 + RamanujanSelberg.blk z) a b = _
  rw [Matrix.add_apply, RamanujanSelberg.blk, of_apply, dif_neg, add_zero]
  rintro ⟨h1, h2⟩
  have := Fin.le_def.1 hab
  omega

def sp (i : Fin m) : RamanujanSelberg.Blk (m + 1) (i.val + 1) := ⟨(i.castSucc, i.succ), by simp, by simp⟩

theorem sup_uni (i : Fin m) (z : RamanujanSelberg.Blk (m + 1) (i.val + 1) → x.K) :
    (∑ a, ∑ b : Fin (m + 1), if a.val + 1 = b.val then (RamanujanSelberg.uni z).val a b else 0) = z (sp i) := by
  rw [Finset.sum_eq_single i.castSucc, Finset.sum_eq_single i.succ]
  · show (if _ then (1 + RamanujanSelberg.blk z) _ _ else _) = _
    rw [if_pos (by simp), Matrix.add_apply, one_apply_ne (by simp [Fin.ext_iff]), zero_add, RamanujanSelberg.blk, of_apply,
      dif_pos ⟨by simp, by simp⟩]
    rfl
  · intro b _ hb
    exact if_neg fun h => hb (Fin.ext (by simpa using h.symm))
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h
    · show (1 + RamanujanSelberg.blk z) a b = 0
      rw [Matrix.add_apply, one_apply_ne (fun e => by subst e; omega), zero_add, RamanujanSelberg.blk, of_apply, dif_neg]
      rintro ⟨h1, h2⟩
      exact ha (Fin.ext (by simp only [Fin.val_castSucc]; omega))
    · rfl
  · simp

def Law (ψ : AddChar x.K Circle) (σ : LocalCorrespondence.Irr x (m + 1)) (Λ : σ.V →ₗ[ℂ] ℂ) : Prop :=
  ∀ u : x.G (m + 1), u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b,
    Λ (σ.π u b) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b

variable {ψ : AddChar x.K Circle} {σ : LocalCorrespondence.Irr x (m + 1)} {Λ : σ.V →ₗ[ℂ] ℂ}

theorem key (h : Law ψ σ Λ) {D : x.G (m + 1)} {d : Fin (m + 1) → x.K} (hD : D.val = diagonal d)
    (i : Fin m) (z : RamanujanSelberg.Blk (m + 1) (i.val + 1) → x.K) (b : σ.V) :
    Λ (σ.π D (σ.π (RamanujanSelberg.uni z) b)) = (ψ (d i.castSucc / d i.succ * z (sp i)) : ℂ) * Λ (σ.π D b) := by
  have hd : ∀ a, d a ≠ 0 := fun a e => by
    have h1 : D.val.det ≠ 0 := (Matrix.isUnits_det_units D).ne_zero
    rw [hD, det_diagonal] at h1
    exact h1 (Finset.prod_eq_zero (Finset.mem_univ a) e)
  let z' : RamanujanSelberg.Blk (m + 1) (i.val + 1) → x.K := fun p => d p.1.1 / d p.1.2 * z p
  have e : D * RamanujanSelberg.uni z = RamanujanSelberg.uni z' * D := by
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [Units.val_mul, Units.val_mul, hD, diagonal_mul, mul_diagonal]
    show d a * (1 + RamanujanSelberg.blk z) a b = (1 + RamanujanSelberg.blk z') a b * d b
    simp only [Matrix.add_apply, RamanujanSelberg.blk, of_apply, one_apply]
    split_ifs with h1 h2 h2
    · subst h1; omega
    · subst h1; ring
    · simp only [z', zero_add]; field_simp [hd b]
    · simp
  have hu := unitriangular_blockUnipotent z'
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply,
    h _ (fun a b (l : b < a) => by rw [hu a b l.le, one_apply_ne l.ne']) (fun a => by rw [hu a a le_rfl, one_apply_eq]),
    sup_uni]
  rfl

theorem upper (hψ : ψ ≠ 1) (h : Law ψ σ Λ) (a : σ.V) (i : Fin m) :
    ∃ A : ℝ, ∀ (D : x.G (m + 1)) (d : Fin (m + 1) → x.K), D.val = diagonal d → Λ (σ.π D a) ≠ 0 →
      ‖d i.castSucc / d i.succ‖ ≤ A := by
  let f : x.K → x.G (m + 1) := fun z => RamanujanSelberg.uni fun p => if p = sp i then z else 0
  have hf : Continuous f := by
    refine Units.continuous_iff.2 ⟨continuous_matrix fun p q => ?_, continuous_matrix fun p q => ?_⟩
    · show Continuous fun z => (1 + RamanujanSelberg.blk fun r => if r = sp i then z else 0 : Matrix _ _ x.K) p q
      simp only [Matrix.add_apply, RamanujanSelberg.blk, of_apply]
      split_ifs <;> fun_prop
    · show Continuous fun z => (1 - RamanujanSelberg.blk fun r => if r = sp i then z else 0 : Matrix _ _ x.K) p q
      simp only [Matrix.sub_apply, RamanujanSelberg.blk, of_apply]
      split_ifs <;> fun_prop
  have h0 : f 0 = 1 := by
    refine Units.ext (Matrix.ext fun p q => ?_)
    show (1 + RamanujanSelberg.blk fun r => if r = sp i then (0 : x.K) else 0) p q = _
    simp [Matrix.add_apply, RamanujanSelberg.blk]
  have ho : f ⁻¹' {g | σ.π g a = a} ∈ 𝓝 0 :=
    ((σ.smooth a).preimage hf).mem_nhds (by simp [h0])
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ho
  obtain ⟨z₀, hz⟩ : ∃ z, ψ z ≠ 1 := AddChar.ne_one_iff.1 hψ
  refine ⟨‖z₀‖ / ε, fun D d hD hne => not_lt.1 fun hlt => hz ?_⟩
  set r := d i.castSucc / d i.succ with hr
  have hrpos : 0 < ‖r‖ := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hε.le) hlt
  have hm : σ.π (f (z₀ / r)) a = a := hb (by
    rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ hrpos]
    rw [div_lt_iff₀ hε] at hlt
    linarith)
  have hk := key h hD i (fun p => if p = sp i then z₀ / r else 0) a
  rw [show σ.π (RamanujanSelberg.uni fun p => if p = sp i then z₀ / r else 0) a = a from hm, if_pos rfl, ← hr,
    mul_div_cancel₀ _ (norm_pos_iff.1 hrpos)] at hk
  have : ((ψ z₀ : Circle) : ℂ) = 1 := mul_right_cancel₀ hne (hk.symm.trans (one_mul _).symm)
  exact Circle.coe_eq_one.1 this

theorem lower (hc : Continuous ψ) (hψ : ψ ≠ 1) (h : Law ψ σ Λ) (hs : σ.SC) (a : σ.V) (i : Fin m) :
    ∃ B : ℝ, 0 < B ∧ ∀ (D : x.G (m + 1)) (d : Fin (m + 1) → x.K), D.val = diagonal d → Λ (σ.π D a) ≠ 0 →
      B ≤ ‖d i.castSucc / d i.succ‖ := by
  suffices H : ∃ B : ℝ, 0 < B ∧ ∀ (D : x.G (m + 1)) (d : Fin (m + 1) → x.K), D.val = diagonal d →
      ‖d i.castSucc / d i.succ‖ < B → Λ (σ.π D a) = 0 by
    obtain ⟨B, hB, hh⟩ := H
    exact ⟨B, hB, fun D d hD hne => not_lt.1 fun hl => hne (hh D d hD hl)⟩
  have ha : a ∈ Submodule.span ℂ {c | ∃ (u : RamanujanSelberg.Blk (m + 1) (i.val + 1) → x.K) (b : σ.V), c = σ.π (RamanujanSelberg.uni u) b - b} := by
    rw [hs (i.val + 1) (Nat.succ_pos _) (by omega)]; trivial
  induction ha using Submodule.span_induction with
  | mem c hcm =>
    obtain ⟨u, b, rfl⟩ := hcm
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (SymplecticTransfer.LB.psi_nhds hc hψ)
    refine ⟨ε / (‖u (sp i)‖ + 1), by positivity, fun D d hD hl => ?_⟩
    have h1 : ψ (d i.castSucc / d i.succ * u (sp i)) = 1 := hb (by
      rw [mem_ball_zero_iff, norm_mul]
      rw [lt_div_iff₀ (by positivity)] at hl
      nlinarith [norm_nonneg (d i.castSucc / d i.succ)])
    rw [map_sub, map_sub, key h hD i u b, h1]
    simp
  | zero => exact ⟨1, one_pos, by simp⟩
  | add c c' _ _ p q =>
    obtain ⟨B, hB, p⟩ := p
    obtain ⟨B', hB', q⟩ := q
    refine ⟨min B B', lt_min hB hB', fun D d hD hl => ?_⟩
    rw [map_add, map_add, p D d hD (hl.trans_le (min_le_left _ _)), q D d hD (hl.trans_le (min_le_right _ _)), add_zero]
  | smul t c _ p =>
    obtain ⟨B, hB, p⟩ := p
    exact ⟨B, hB, fun D d hD hl => by rw [map_smul, map_smul, p D d hD hl, smul_zero]⟩

end ArtinGaloisProofs.SupercuspidalWhittakerSupport
