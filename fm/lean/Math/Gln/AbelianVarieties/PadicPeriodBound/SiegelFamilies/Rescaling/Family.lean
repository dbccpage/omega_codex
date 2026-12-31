import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.StandardFamily

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.L
open Raw
variable {K₀ K₁ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {X : Sc K₁ n} {Z : Lin n g} {c : Fin g → ℕ}

theorem partialDeriv_const_mul_comp_smul {σ : Type} [Fintype σ] [DecidableEq σ] (k : σ) (F : (σ → ℂ) → ℂ) (a t : ℂ) :
    partialDerivAt k (fun z => a * F (t • z)) = fun z => a * t * partialDerivAt k F (t • z) := by
  funext z
  have e : (fun z => a * F (t • z)) = a • fun z => F (t • z) := rfl
  unfold partialDerivAt
  rw [e, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul]
  rfl

theorem partialDeriv_comp_smul₂ {σ : Type} [Fintype σ] [DecidableEq σ] (k : σ) (F : (σ → ℂ) → ℂ) (t : ℂ) :
    partialDerivAt k (fun z => F (t • z)) = fun z => t * partialDerivAt k F (t • z) := by
  simpa only [one_mul] using partialDeriv_const_mul_comp_smul k F 1 t

theorem partialDeriv_comp_smul₃ (k : Fin g) (F : (Fin g → ℂ) → ℂ) (t : ℂ) : pd k (fun z => F (t • z)) = fun z => t * pd k F (t • z) :=
  partialDeriv_comp_smul₂ k F t

theorem second_partialDeriv_comp_smul (k k' : Fin g) (F : (Fin g → ℂ) → ℂ) (t : ℂ) :
    pd k (pd k' fun z => F (t • z)) = fun z => t * t * pd k (pd k' F) (t • z) := by
  rw [partialDeriv_comp_smul₃]; exact partialDeriv_const_mul_comp_smul k (pd k' F) t t

def Jet (Φ : Raw K₀ n g) (R : Set (Fn n)) : Prop :=
  (∀ k i j, ∃ c : Φ.ι × Φ.ι → R, ∀ y ∈ Φ.T, ∀ z, pd k (Φ.θ i y) z * Φ.θ j y z - Φ.θ i y z * pd k (Φ.θ j y) z =
    ∑ p, (c p).1 y * (Φ.θ p.1 y z * Φ.θ p.2 y z)) ∧
  (∀ k k' i, ∃ c : Φ.ι × Φ.ι → R, ∀ y ∈ Φ.T, ∀ z, Φ.θ i y z * pd k (pd k' (Φ.θ i y)) z -
    pd k (Φ.θ i y) z * pd k' (Φ.θ i y) z = ∑ p, (c p).1 y * (Φ.θ p.1 y z * Φ.θ p.2 y z)) ∧
  (∀ ν, ∃ c : Mx g R, ∀ y ∈ Φ.T, ∀ i j, partialDerivAt ν (fun ξ => Φ.per (Φ.sec y ξ) i j) 0 = ∑ s, (c i s).1 y * Φ.per y s j) ∧
  ∀ ν i, ∃ (α : Fin g × Fin g → R) (c : R), ∀ y ∈ Φ.T, ∀ x, partialDerivAt ν (fun ξ => Φ.Ψ i x (Φ.sec y ξ) 0) 0 =
    c.1 y * Φ.Ψ i x y 0 + ∑ s, (α s).1 y * pd s.1 (pd s.2 (Φ.Ψ i x y)) 0

theorem fam_jet (h : Φ.Fam l) : Rel Φ Φ.Reg ∧ Jet Φ Φ.Reg := ⟨⟨h.zero, h.null, h.add⟩, h.wr, h.hs, h.conn, h.heat⟩

theorem rel_fin {R : Set (Fn n)} (h : Rel Φ R) : ∃ R' ⊆ R, R'.Finite ∧ Rel Φ R' := by
  obtain ⟨⟨c, r, h1⟩, h2, h3⟩ := h
  choose c2 h2 using h2
  choose c3 h3 using h3
  let f : (Φ.ι ⊕ Φ.ι) ⊕ (Φ.ι × Φ.ι) ⊕ (Φ.ι × Φ.ι × Φ.ι × Φ.ι × Φ.ι × Φ.ι) → R :=
    Sum.elim (Sum.elim c r) (Sum.elim (fun s => c2 s.1 s.2) fun s => c3 s.1 s.2.1 s.2.2)
  refine ⟨Set.range fun j => (f j).1, by rintro _ ⟨j, rfl⟩; exact (f j).2, Set.finite_range _,
    ⟨fun i => ⟨_, .inl (.inl i), rfl⟩, fun i => ⟨_, .inl (.inr i), rfl⟩, h1⟩, fun i => ⟨fun s => ⟨_, .inr (.inl (i, s)), rfl⟩, h2 i⟩,
    fun i j => ⟨fun s => ⟨_, .inr (.inr (i, j, s)), rfl⟩, h3 i j⟩⟩

theorem jet_fin {R : Set (Fn n)} (h : Jet Φ R) : ∃ R' ⊆ R, R'.Finite ∧ Jet Φ R' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  choose c1 h1 using h1
  choose c2 h2 using h2
  choose c3 h3 using h3
  choose c4 c5 h4 using h4
  let f : ((Fin g × Φ.ι × Φ.ι × Φ.ι × Φ.ι) ⊕ (Fin g × Fin g × Φ.ι × Φ.ι × Φ.ι)) ⊕ (Fin n × Fin (g + g) × Fin (g + g)) ⊕
      (Fin n × Φ.ι × Fin g × Fin g) ⊕ (Fin n × Φ.ι) → R :=
    Sum.elim (Sum.elim (fun s => c1 s.1 s.2.1 s.2.2.1 s.2.2.2) fun s => c2 s.1 s.2.1 s.2.2.1 s.2.2.2)
      (Sum.elim (fun s => c3 s.1 s.2.1 s.2.2) (Sum.elim (fun s => c4 s.1 s.2.1 s.2.2) fun s => c5 s.1 s.2))
  refine ⟨Set.range fun j => (f j).1, by rintro _ ⟨j, rfl⟩; exact (f j).2, Set.finite_range _,
    fun k i j => ⟨fun s => ⟨_, .inl (.inl (k, i, j, s)), rfl⟩, h1 k i j⟩,
    fun k i j => ⟨fun s => ⟨_, .inl (.inr (k, i, j, s)), rfl⟩, h2 k i j⟩,
    fun ν => ⟨fun i s => ⟨_, .inr (.inl (ν, i, s)), rfl⟩, h3 ν⟩,
    fun ν i => ⟨fun s => ⟨_, .inr (.inr (.inl (ν, i, s))), rfl⟩, ⟨_, .inr (.inr (.inr (ν, i))), rfl⟩, h4 ν i⟩⟩

theorem relations_rescale {t : ℂ} {R R' : Set (Fn n)} (h : Rel Φ R) (π : R → R') (hπ : ∀ f, ∀ τ ∈ Φ.T, (π f).1 τ = f.1 τ) :
    Rel (rescaleFamily Φ X t) R' := by
  obtain ⟨⟨c, r, h1⟩, h2, h3⟩ := h
  refine ⟨⟨fun i => π (c i), fun i => π (r i), fun y hy => ?_⟩, fun i => ?_, fun i j => ?_⟩
  · simp only [hπ _ y hy]
    exact ⟨fun i => (congrArg (Φ.θ i y) (smul_zero t)).trans ((h1 y hy).1 i), (h1 y hy).2⟩
  · obtain ⟨c, k⟩ := h2 i
    refine ⟨fun s => π (c s), fun y hy z => ?_⟩
    have := k y hy (t • z)
    rw [← smul_add] at this
    simp only [hπ _ y hy]
    exact this
  · obtain ⟨c, k⟩ := h3 i j
    refine ⟨fun s => π (c s), fun y hy z w => ?_⟩
    have := k y hy (t • z) (t • w)
    rw [← smul_add, ← smul_sub] at this
    simp only [hπ _ y hy]
    exact this

theorem exists_nat_diagonal_mul_eq {t q : ℕ} (ht : t ≠ 0) (i k : Fin (g + g)) : ∃ m : ℕ, dg g t i * (t ^ 3 * q) = m * t * dg g t k := by
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
    simp only [dg, Fin.addCases_left, Fin.addCases_right]
  exacts [⟨t ^ 2 * q, by push_cast; field_simp⟩, ⟨q, by field_simp⟩, ⟨t ^ 4 * q, by push_cast; field_simp⟩,
    ⟨t ^ 2 * q, by push_cast; ring⟩]

theorem jet_rescale {t q : ℕ} (ht : t ≠ 0) (hs : X.s = t ^ 3 * q) {R R' : Set (Fn n)} (h : Jet Φ R) (π : ℕ → R → R')
    (hπ : ∀ m f, ∀ τ ∈ Φ.T, (π m f).1 τ = m * t * f.1 τ) : Jet (rescaleFamily Φ X t) R' := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  obtain ⟨h1, h2, h3, h4⟩ := h
  have eθ : ∀ (i : Φ.ι) y, (rescaleFamily Φ X t).θ i y = fun z => Φ.θ i y ((t : ℂ) • z) := fun _ _ => rfl
  refine ⟨fun k (i j : Φ.ι) => ?_, fun k k' (i : Φ.ι) => ?_, fun ν => ?_, fun ν (i : Φ.ι) => ?_⟩
  · obtain ⟨c, e⟩ := h1 k i j
    refine ⟨fun s => π 1 (c s), fun y hy z => ?_⟩
    have := congrArg ((t : ℂ) * ·) (e y hy ((t : ℂ) • z))
    simp only [Finset.mul_sum] at this
    rw [eθ i, eθ j, partialDeriv_comp_smul₃, partialDeriv_comp_smul₃]
    refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun s _ => ?_))
    rw [hπ _ _ y hy, Nat.cast_one, one_mul, mul_assoc]; rfl
  · obtain ⟨c, e⟩ := h2 k k' i
    refine ⟨fun s => π t (c s), fun y hy z => ?_⟩
    have := congrArg ((t : ℂ) * t * ·) (e y hy ((t : ℂ) • z))
    simp only [Finset.mul_sum] at this
    rw [eθ i, second_partialDeriv_comp_smul, partialDeriv_comp_smul₃, partialDeriv_comp_smul₃]
    refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun s _ => ?_))
    rw [hπ _ _ y hy, ← mul_assoc]; rfl
  · obtain ⟨c, e⟩ := h3 ν
    choose m hm using exists_nat_diagonal_mul_eq (g := g) (q := q) ht
    refine ⟨fun i s => π (m i s) (c i s), fun y hy i j => ?_⟩
    simp only [period_rescale]
    refine (congrFun (partialDeriv_const_mul_comp_smul ν (fun ξ => Φ.per (Φ.sec y ξ) i j) _ X.s) 0).trans ?_
    simp only [smul_zero, e y hy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hπ _ _ y hy, hs, hm i s]; ring
  · obtain ⟨α, c, e⟩ := h4 ν i
    refine ⟨fun s => π q (α s), π (t ^ 2 * q) c, fun y hy x => ?_⟩
    have eΨ : ∀ y, (rescaleFamily Φ X t).Ψ i x y = fun z => Φ.Ψ i x y ((t : ℂ) • z) := fun y => funext (psi_rescale ht' i x y)
    simp only [eΨ, second_partialDeriv_comp_smul, smul_zero, hπ _ _ y hy]
    refine (congrFun (partialDeriv_comp_smul₂ ν (fun ξ => Φ.Ψ i x (Φ.sec y ξ) 0) X.s) 0).trans ?_
    simp only [smul_zero, e y hy, Finset.mul_sum, mul_add, hs]
    congr 1
    · push_cast; ring
    · exact Finset.sum_congr rfl fun s _ => by ring

theorem fam_resc (hB : BrgRow) (hK : AllQ fun Φ _ => Kl Φ) (hA : ApartRow) (h : Adm Φ X) {t q : ℕ} (ht : t ≠ 0) (hs : X.s = t ^ 3 * q)
    (hl : 2 * l ∣ X.b) (hS : Std Φ Z c) (hb : Bas Φ l) {R R' : Set (Fn n)} (h1 : Rel Φ R) (h2 : Jet Φ R')
    (k1 : ∀ f ∈ R, (fun τ => f τ.1) ∈ RegK (rescaleFamily Φ X t) K₁) (k2 : ∀ f ∈ R', (fun τ => t * f τ.1) ∈ RegK (rescaleFamily Φ X t) K₁) :
    Std (rescaleFamily Φ X t) Z c ∧ Bas (rescaleFamily Φ X t) l ∧ (rescaleFamily Φ X t).Fam l := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have s1 := standard_rescale h ht' hb.b_dvd.2.1 hS
  have s2 := base_rescale h ht' hl hb
  choose π hπ eπ using fun f : R => (hB _ _ _ (rescaleFamily Φ X t) h.b_ne _).1 (k1 f.1 f.2)
  choose ρ hρ eρ using fun (m : ℕ) (f : R') => (hB _ _ _ (rescaleFamily Φ X t) h.b_ne _).1 (mul_mem (natCast_mem _ m) (k2 f.1 f.2))
  have s3 : Rel (rescaleFamily Φ X t) (rescaleFamily Φ X t).Reg := relations_rescale h1 (fun f => ⟨π f, hπ f⟩) fun f τ hτ => (eπ f ⟨τ, hτ⟩).symm
  obtain ⟨j1, j2, j3, j4⟩ : Jet (rescaleFamily Φ X t) (rescaleFamily Φ X t).Reg := jet_rescale ht hs h2 (fun m f => ⟨ρ m f, hρ m f⟩) fun m f τ hτ =>
    (eρ m f ⟨τ, hτ⟩).symm.trans (mul_assoc _ _ _).symm
  exact ⟨s1, s2, ⟨s2.b_dvd.1, h.b_ne, hl⟩, ⟨s2.dom.1, s2.dom.2.1, fun y hy => (s2.dom.2.2 y hy).1⟩, s2.chart, s2.an, s2.etale,
    hK _ _ _ _ _ _ _ s1 s2 s3, s3.1, s3.2.1, s3.2.2, j1, j2, j3, j4, hA _ _ _ _ _ _ _ s1 s2 s3⟩

end MumfordTateTateForms.LG.LevelRing.L
