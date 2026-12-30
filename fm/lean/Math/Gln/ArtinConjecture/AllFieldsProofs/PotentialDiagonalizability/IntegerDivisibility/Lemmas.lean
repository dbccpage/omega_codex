import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.IntegerRingNormDivisibility
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped Matrix Topology
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem dvd_of_norm_le {E : PadicCoeffField p} (a b : OE E) (hb : (b : Qp p) ≠ 0)
    (h : ‖(a : Qp p)‖ ≤ ‖(b : Qp p)‖) : b ∣ a := by
  have hbE : (b : Qp p) ∈ E := b.2.1
  have haE : (a : Qp p) ∈ E := a.2.1
  have hz : ‖(a : Qp p) / (b : Qp p)‖ ≤ 1 := by
    rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
  refine ⟨⟨(a : Qp p) / (b : Qp p), div_mem haE hbE, hz⟩, ?_⟩
  apply Subtype.ext
  show (a : Qp p) = (b : Qp p) * ((a : Qp p) / (b : Qp p))
  field_simp

theorem unif_dvd {E : PadicCoeffField p} (ϖ : OE E) (hu : IsUnif E (ϖ : Qp p)) (a : OE E) (ha : ‖(a : Qp p)‖ < 1) : ϖ ∣ a :=
  dvd_of_norm_le a ϖ hu.2.1 (hu.2.2.2 _ a.2.1 ha)

theorem pow_dvd {E : PadicCoeffField p} (a : OE E) (k : ℕ) (ha : ‖(a : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ k) : (p : OE E) ^ k ∣ a := by
  apply dvd_of_norm_le
  · push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  · push_cast
    rw [norm_pow]
    exact ha

theorem toLocalRep_apply {E : PadicCoeffField p} (ρ : Γ p → GL (Fin n) (OE E)) (g : Γ p) (i j : Fin n) :
    (toL ρ g).val i j = ((ρ g).val i j : Qp p) := rfl

theorem sub_one_apply {E : PadicCoeffField p} (ρ : Γ p → GL (Fin n) (OE E)) (g : Γ p) (i j : Fin n) :
    ((((ρ g).val - 1) i j : OE E) : Qp p) = ((toL ρ g).val - 1) i j := by
  simp only [Matrix.sub_apply, Matrix.one_apply, toLocalRep_apply]
  split_ifs <;> simp

theorem gl_inj {E : PadicCoeffField p} {x y : GL (Fin n) (OE E)}
    (h : ∀ i j, ((x.val i j : OE E) : Qp p) = (y.val i j : Qp p)) : x = y :=
  Units.ext (Matrix.ext fun i j => Subtype.ext (h i j))

theorem map_mul_of_toLocalRep_mul {E : PadicCoeffField p} (ρ : Γ p → GL (Fin n) (OE E)) (a b : Γ p)
    (h : toL ρ (a * b) = toL ρ a * toL ρ b) : ρ (a * b) = ρ a * ρ b := by
  have h2 : toL ρ (a * b) = Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρ a * ρ b) := by
    rw [map_mul]; exact h
  exact gl_inj fun i j => congrArg (fun M : GL (Fin n) (Qp p) => M.val i j) h2

theorem cont_of {E : PadicCoeffField p} (H : Subgroup (Γ p)) (V : LRep p n) (hV1 : IsRepL H V)
    (ρ : Γ p → GL (Fin n) (OE E)) (hV : ∀ g ∈ H, toL ρ g = V g) (k : ℕ) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
      ∀ g ∈ U, g ∈ H → ∀ i j, (p : OE E) ^ k ∣ ((ρ g).val - 1) i j := by
  obtain ⟨hop, hhom, hcont⟩ := hV1
  have h1 : V 1 = 1 := by
    have h11 := hhom 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at h11
    exact (mul_left_cancel (a := V 1) (b := 1) (c := V 1) (by rw [mul_one]; exact h11)).symm
  have hca : ContinuousAt (fun g => (V g).val) 1 := hcont.continuousAt (hop.mem_nhds (one_mem _))
  have ht : Filter.Tendsto (fun g => (V g).val) (𝓝 1) (𝓝 (1 : Matrix (Fin n) (Fin n) (Qp p))) := by
    have := hca.tendsto
    simp only [h1, Units.val_one] at this
    exact this
  have hr : (0 : ℝ) < ‖(p : Qp p)‖ ^ k :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) _
  have hev : ∀ᶠ g in 𝓝 (1 : Γ p), ∀ i j, ‖((V g).val - 1) i j‖ < ‖(p : Qp p)‖ ^ k := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    have hij : Filter.Tendsto (fun g => ((V g).val - 1) i j) (𝓝 1) (𝓝 0) := by
      have e1 : Filter.Tendsto (fun g => (V g).val i j) (𝓝 1) (𝓝 ((1 : Matrix (Fin n) (Fin n) (Qp p)) i j)) :=
        ((continuous_apply j).tendsto _).comp (((continuous_apply i).tendsto _).comp ht)
      have e2 := e1.sub (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) (Qp p)) i j))
      rw [sub_self] at e2
      simpa only [Matrix.sub_apply] using e2
    have := (Metric.tendsto_nhds.1 hij) _ hr
    simpa only [dist_zero_right] using this
  obtain ⟨S, hS, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qp p) _).1 hev
  refine ⟨S.fixingSubgroup, S.fixingSubgroup_isOpen, fun g hg hgH i j => ?_⟩
  apply pow_dvd
  rw [sub_one_apply, hV g hgH]
  exact (hsub hg i j).le

end ArtinAllFieldsProofs.IntegerRingNormDivisibility
