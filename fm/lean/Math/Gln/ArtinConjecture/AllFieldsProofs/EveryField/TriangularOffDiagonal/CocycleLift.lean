import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularOffDiagonal.Continuity
import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open PowerSeries IsLocalRing
namespace ArtinAllFieldsProofs.TriangularFamilyFilling
variable {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O]
variable {G : Type} [Group G] [TopologicalSpace G]

def Kill {A : Type} [CommRing A] (α β : G → A) (D : A) : Prop :=
  ∀ C : G × G → A, ArtinSoluble.IsCont A C → (∀ g h k, α g * C (h, k) - C (g * h, k) + C (g, h * k) - C (g, h) * β k = 0) →
    ∃ Y : G → A, ArtinSoluble.IsCont A Y ∧ ∀ g h, D * C (g, h) = α g * Y h - Y (g * h) + Y g * β h

theorem Kill.mul_right {A : Type} [CommRing A] {α β : G → A} {D : A} (h : Kill α β D) (c : A) : Kill α β (D * c) := by
  intro C hC hc
  obtain ⟨Y, hY, hY'⟩ := h C hC hc
  refine ⟨fun g => c * Y g, isCont_const_mul c hY, fun g h' => ?_⟩
  linear_combination c * hY' g h'

theorem Kill.dvd {A : Type} [CommRing A] {α β : G → A} {D D' : A} (h : Kill α β D) (hd : D ∣ D') : Kill α β D' := by
  obtain ⟨c, rfl⟩ := hd; exact h.mul_right c

theorem Kill.add {A : Type} [CommRing A] {α β : G → A} {D₀ D₁ : A} (h₀ : Kill α β D₀) (h₁ : Kill α β D₁) :
    Kill α β (D₀ + D₁) := by
  intro C hC hc
  obtain ⟨Y₀, c₀, e₀⟩ := h₀ C hC hc
  obtain ⟨Y₁, c₁, e₁⟩ := h₁ C hC hc
  exact ⟨fun g => Y₀ g + Y₁ g, isCont_add c₀ c₁, fun g h' => by linear_combination e₀ g h' + e₁ g h'⟩

theorem jac_eq (B : Type) [CommRing B] [IsLocalRing B] : Ring.jacobson B = maximalIdeal B := by
  rw [← Ideal.jacobson_bot]; exact IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top

theorem C_mem_max {a : O} (ha : a ∈ maximalIdeal O) : C a ∈ maximalIdeal (PowerSeries O) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, constantCoeff_C]
  exact (mem_maximalIdeal _).1 ha

theorem e_C (e : PowerSeries O →ₐ[O] O) (a : O) : e (C a) = a := e.commutes a

theorem e_mem_max (e : PowerSeries O →ₐ[O] O) [IsLocalHom e] {a : PowerSeries O}
    (ha : a ∈ maximalIdeal (PowerSeries O)) : e a ∈ maximalIdeal O := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  exact fun hu => (mem_maximalIdeal _).1 ha (isUnit_of_map_unit e a hu)

theorem eX_mem (e : PowerSeries O →ₐ[O] O) [IsLocalHom e] : e X ∈ maximalIdeal O := by
  apply e_mem_max
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, constantCoeff_X]
  exact not_isUnit_zero

theorem pi_mem (e : PowerSeries O →ₐ[O] O) [IsLocalHom e] : X - C (e X) ∈ maximalIdeal (PowerSeries O) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, map_sub, constantCoeff_X, constantCoeff_C,
    zero_sub, IsUnit.neg_iff]
  exact (mem_maximalIdeal _).1 (eX_mem e)

theorem pi_ne (e : PowerSeries O →ₐ[O] O) : X - C (e X) ≠ 0 := by
  intro h0
  have := congrArg (PowerSeries.coeff 1) h0
  simp [coeff_X] at this

theorem isCont_C {T : Type} [TopologicalSpace T] {z : T → O} (cz : ArtinSoluble.IsCont O z) :
    ArtinSoluble.IsCont (PowerSeries O) (fun t => C (z t)) := by
  refine isCont_map (C : O →+* PowerSeries O) (fun a ha => ?_) cz
  rw [jac_eq] at ha ⊢; exact C_mem_max ha

theorem isCont_e (e : PowerSeries O →ₐ[O] O) [IsLocalHom e] {T : Type} [TopologicalSpace T] {f : T → PowerSeries O}
    (cf : ArtinSoluble.IsCont (PowerSeries O) f) : ArtinSoluble.IsCont O (fun t => e (f t)) := by
  have := isCont_map (e : PowerSeries O →+* O) (fun a ha => ?_) cf
  · simpa using this
  · rw [jac_eq] at ha ⊢; exact e_mem_max e ha

theorem exists_eval_div (e : PowerSeries O →ₐ[O] O) [IsLocalHom e] (f : PowerSeries O) :
    ∃ q, f = C (e f) + (X - C (e X)) * q := by
  have hx := eX_mem e
  have hmap : PowerSeries.map (residue O) (X - C (e X)) = X := by
    rw [map_sub, PowerSeries.map_X, PowerSeries.map_C, (residue_eq_zero_iff _).2 hx, map_zero, sub_zero]
  have hg : PowerSeries.map (residue O) (X - C (e X)) ≠ 0 := by rw [hmap]; exact PowerSeries.X_ne_zero
  obtain ⟨q, r, hqr⟩ := PowerSeries.exists_isWeierstrassDivision f hg
  have hdeg : r.degree ≤ 0 := by
    have h1 := hqr.degree_lt
    have h2 : PowerSeries.map (Ideal.Quotient.mk (maximalIdeal O)) (X - C (e X)) = X := hmap
    rw [h2, order_X, ENat.toNat_one, Nat.cast_one] at h1
    exact Nat.WithBot.lt_one_iff_le_zero.1 h1
  obtain ⟨c, rfl⟩ : ∃ c, r = Polynomial.C c := ⟨_, Polynomial.eq_C_of_degree_le_zero hdeg⟩
  have heq := hqr.eq_mul_add
  rw [Polynomial.coe_C] at heq
  have he : e f = c := by
    rw [heq, map_add, map_mul, map_sub, e_C, e_C, sub_self, zero_mul, zero_add]
  refine ⟨q, ?_⟩
  rw [he]; nth_rewrite 1 [heq]; ring

variable {α β : G → PowerSeries O}

theorem pointLift (hα : ∀ g h, α (g * h) = α g * α h) (hβ : ∀ g h, β (g * h) = β g * β h)
    (cα : ArtinSoluble.IsCont (PowerSeries O) α) (cβ : ArtinSoluble.IsCont (PowerSeries O) β) {D : PowerSeries O} (hD : Kill α β D)
    (e : PowerSeries O →ₐ[O] O) [IsLocalHom e] (z : G → O) (cz : ArtinSoluble.IsCont O z)
    (hz : ∀ g h, z (g * h) = e (α g) * z h + z g * e (β h)) :
    ∃ Z : G → PowerSeries O, ArtinSoluble.IsCont (PowerSeries O) Z ∧ (∀ g h, Z (g * h) = α g * Z h + Z g * β h) ∧
      ∀ g, e (Z g) = e D * z g := by
  obtain ⟨π, hπdef⟩ : ∃ π : PowerSeries O, π = X - C (e X) := ⟨_, rfl⟩
  have hπ : π ≠ 0 := hπdef ▸ pi_ne e
  have heπ : e π = 0 := by rw [hπdef, map_sub, e_C, sub_self]
  choose qα hqα using fun g => exists_eval_div e (α g)
  choose qβ hqβ using fun g => exists_eval_div e (β g)
  rw [← hπdef] at hqα hqβ
  have cqα : ArtinSoluble.IsCont (PowerSeries O) qα :=
    isCont_of_mul_left hπ (f := fun g => α g - C (e (α g))) (isCont_sub cα (isCont_C (isCont_e e cα)))
      (fun g => by linear_combination hqα g)
  have cqβ : ArtinSoluble.IsCont (PowerSeries O) qβ :=
    isCont_of_mul_left hπ (f := fun g => β g - C (e (β g))) (isCont_sub cβ (isCont_C (isCont_e e cβ)))
      (fun g => by linear_combination hqβ g)
  obtain ⟨c, hcdef⟩ : ∃ c : G × G → PowerSeries O, ∀ x, c x = qα x.1 * C (z x.2) + C (z x.1) * qβ x.2 :=
    ⟨_, fun _ => rfl⟩
  have hΦ : ∀ g h, C (z (g * h)) - α g * C (z h) - C (z g) * β h = -(π * c (g, h)) := by
    intro g h
    rw [hcdef, hz, map_add, map_mul, map_mul]
    linear_combination (-C (z h)) * hqα g + (-C (z g)) * hqβ h
  have hgen : ∀ g h k, α g * (C (z (h * k)) - α h * C (z k) - C (z h) * β k)
      - (C (z (g * h * k)) - α (g * h) * C (z k) - C (z (g * h)) * β k)
      + (C (z (g * (h * k))) - α g * C (z (h * k)) - C (z g) * β (h * k))
      - (C (z (g * h)) - α g * C (z h) - C (z g) * β h) * β k = 0 := by
    intro g h k; rw [hα g h, hβ h k, mul_assoc g h k]; ring
  have hcoc : ∀ g h k, α g * c (h, k) - c (g * h, k) + c (g, h * k) - c (g, h) * β k = 0 := by
    intro g h k
    have := hgen g h k
    rw [hΦ h k, hΦ (g * h) k, hΦ g (h * k), hΦ g h] at this
    have h2 : π * (α g * c (h, k) - c (g * h, k) + c (g, h * k) - c (g, h) * β k) = 0 := by
      linear_combination -this
    exact (mul_eq_zero.1 h2).resolve_left hπ
  have cc : ArtinSoluble.IsCont (PowerSeries O) c := by
    have : c = fun x => qα x.1 * C (z x.2) + C (z x.1) * qβ x.2 := funext hcdef
    rw [this]
    exact isCont_add (isCont_mul (isCont_comp cqα continuous_fst) (isCont_comp (isCont_C cz) continuous_snd))
      (isCont_mul (isCont_comp (isCont_C cz) continuous_fst) (isCont_comp cqβ continuous_snd))
  obtain ⟨Y, cY, hY⟩ := hD c cc hcoc
  refine ⟨fun g => D * C (z g) - π * Y g, isCont_sub (isCont_const_mul D (isCont_C cz)) (isCont_const_mul π cY),
    fun g h => ?_, fun g => ?_⟩
  · have h1 := hΦ g h; have h2 := hY g h
    linear_combination D * h1 - π * h2
  · simp only [map_sub, map_mul, e_C, heπ, zero_mul, sub_zero]

theorem twoLift (hα : ∀ g h, α (g * h) = α g * α h) (hβ : ∀ g h, β (g * h) = β g * β h)
    (cα : ArtinSoluble.IsCont (PowerSeries O) α) (cβ : ArtinSoluble.IsCont (PowerSeries O) β) {D : PowerSeries O} (hD : Kill α β D)
    (e : Bool → (PowerSeries O →ₐ[O] O)) (he : ∀ t, IsLocalHom (e t)) (z : Bool → G → O)
    (cz : ∀ t, ArtinSoluble.IsCont O (z t)) (hz : ∀ t g h, z t (g * h) = e t (α g) * z t h + z t g * e t (β h)) :
    ∃ Z : G → PowerSeries O, ArtinSoluble.IsCont (PowerSeries O) Z ∧ (∀ g h, Z (g * h) = α g * Z h + Z g * β h) ∧
      (∀ g, Z g ∈ maximalIdeal (PowerSeries O)) ∧
      ∀ t g, e t (Z g) = e t (D * C (e false X - e true X)) * z t g := by
  have := he false; have := he true
  obtain ⟨Z₀, c₀, h₀, e₀⟩ := pointLift hα hβ cα cβ hD (e false) (z false) (cz false) (hz false)
  obtain ⟨Z₁, c₁, h₁, e₁⟩ := pointLift hα hβ cα cβ hD (e true) (z true) (cz true) (hz true)
  refine ⟨fun g => (X - C (e true X)) * Z₀ g - (X - C (e false X)) * Z₁ g,
    isCont_sub (isCont_const_mul _ c₀) (isCont_const_mul _ c₁), fun g h => by beta_reduce; rw [h₀, h₁]; ring,
    fun g => Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (pi_mem (e true))) (Ideal.mul_mem_right _ _ (pi_mem (e false))),
    fun t g => ?_⟩
  cases t
  · simp only [map_sub, map_mul, e_C, e₀, sub_self, zero_mul, sub_zero]; ring
  · simp only [map_sub, map_mul, e_C, e₁, sub_self, zero_mul, zero_sub]; ring

end ArtinAllFieldsProofs.TriangularFamilyFilling
