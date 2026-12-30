import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

lemma changeCoeff_doubleCoset_hecke {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
    {U : Subgroup Γ} (D : Fac F L T a Γ U) (ι A A' : Type) [CommRing A] [CommRing A'] (w : Pl L)
    (V : Subgroup (Gv w a)) (ψ : Gv w a → A) (g : Gv w a) (φ : A →+* A') (hF : TameTaylorWilesSystems.T.FinIdx)
    (hV : V = Kx w a ∨ ∃ b, V = Par w b) (f : Γ → ι → A) :
    pf φ (hkR (D.tr w A ι) V V ψ g f) = hkR (D.tr w A' ι) V V (fun h => φ (ψ h)) g (pf φ f) := by
  have hfin : Finite (V ⧸ cap V V g) := by
    rcases hV with rfl | ⟨b, rfl⟩
    · exact (hF L w a _ _ g).1
    · exact (hF L w a b b g).1
  have := Fintype.ofFinite (V ⧸ cap V V g)
  simp only [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply]
  ext x i
  simp [pf, Finset.sum_apply, Fac.tr, map_sum, map_mul]

lemma repOn_map {Γ A A' ι : Type} [Group Γ] [CommRing A] [CommRing A'] [Fintype ι] [DecidableEq ι]
    {U : Subgroup Γ} {τ : Γ → Matrix ι ι A} (h : RepOn U τ) (φ : A →+* A') :
    RepOn U fun g => (τ g).map φ :=
  ⟨by simp [h.1], fun a ha b hb => by simp [h.2 a ha b hb, Matrix.map_mul]⟩

namespace Ctx
variable (c : Ctx)

theorem exists_baseChange_basis_algebraicForms (k : c.κ) : ∃ (d : ℕ) (b : Fin d → c.Γ → c.ι → OE c.E), ∀ (A' : Type) [CommRing A']
    (φ : OE c.E →+* A'), LinearIndependent A' (fun i => pf φ (b i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (b i)) = AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ := c.formsFreeBaseChange₂ c.Γ (OE c.E) c.ι c.Δ c.U (c.τ k) (c.𝒜 k).rep (c.𝒜 k).small

def D0 (k : c.κ) : ℕ := Classical.choose (c.exists_baseChange_basis_algebraicForms k)
def b0 (k : c.κ) : Fin (c.D0 k) → c.Γ → c.ι → OE c.E := Classical.choose (Classical.choose_spec (c.exists_baseChange_basis_algebraicForms k))

lemma b0_spec (k : c.κ) (A' : Type) [CommRing A'] (φ : OE c.E →+* A') :
    LinearIndependent A' (fun i => pf φ (c.b0 k i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (c.b0 k i)) = AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ :=
  Classical.choose_spec (Classical.choose_spec (c.exists_baseChange_basis_algebraicForms k)) A' φ

lemma sphericalHecke_mem_algebraicForms (k : c.κ) (A' : Type) [CommRing A'] (φ : OE c.E →+* A') {w : Pl c.L} (hw : Gd c.F c.T w)
    (f : c.Γ → c.ι → A') (hf : f ∈ AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ) :
    c.Tw A' w f ∈ AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ := by
  have hadm : Adm c.F c.T (∅ : Finset (Pl c.L)) 0 (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A') :=
    ⟨fun w h => absurd h (Finset.notMem_empty w), fun w h => absurd h (Finset.notMem_empty w)⟩
  have := c.hkS c.a c.F c.L c.T c.Γ c.U c.Δ c.D c.ι A' (fun g => (c.τ k g).map φ) ∅ 0 1 w (Kx w c.a) 1
    (diagonalPowerOnSet (c.unif w) (firstS c.a 1)) c.finIdx (repOn_map (c.𝒜 k).rep φ)
    (fun w hw g h => by simp only [(c.𝒜 k).inv w hw g h]) hadm hw (fun w' h => absurd h (Finset.notMem_empty w'))
    (fun h => absurd h (Finset.notMem_empty w)) (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ => rfl) f
  rw [S_empty] at this
  exact this hf

end Ctx
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

lemma mat_congr {A X : Type} [CommRing A] [AddCommGroup X] [Module A X] {D : ℕ} (b : Fin D → X)
    (hb : LinearIndependent A b) (O O' : X →ₗ[A] X) (hO' : ∀ k, O' (b k) ∈ Submodule.span A (Set.range b))
    (h : ∀ k, O (b k) = O' (b k)) : mat b O = mat b O' := by
  refine mat_uniq b hb O (mat b O') (fun x => ?_) (fun k => h k ▸ hO' k)
  rw [mat_spec b O' hO' x]
  simp [basisCombination_apply, map_sum, map_smul, h]

lemma comm_of_pieces {K V X : Type} [Field K] [AddCommGroup V] [Module K V] (P : X → Submodule K V)
    (O1 O2 : Module.End K V) (h1 : ∀ x, ∃ s : K, ∀ f ∈ P x, O1 f = s • f)
    (h2 : ∀ x, ∃ s : K, ∀ f ∈ P x, O2 f = s • f) : ∀ f ∈ ⨆ x, P x, O1 (O2 f) = O2 (O1 f) := by
  intro f hf
  refine Submodule.iSup_induction P (motive := fun f => O1 (O2 f) = O2 (O1 f)) hf ?_ ?_ ?_
  · intro x f hf
    obtain ⟨s1, e1⟩ := h1 x; obtain ⟨s2, e2⟩ := h2 x
    rw [e2 f hf, map_smul, e1 f hf, map_smul, e2 f hf, smul_smul, smul_smul, mul_comm]
  · simp
  · intro f g hf hg; simp only [map_add, hf, hg]

namespace Ctx
variable (c : Ctx)

def T0 (k : c.κ) (j : c.J0) : Matrix (Fin (c.D0 k)) (Fin (c.D0 k)) (OE c.E) :=
  mat (c.b0 k) (c.Tw (OE c.E) j.1.1)

lemma changeCoeff_id {Γ ι A : Type} [CommRing A] (f : Γ → ι → A) : pf (RingHom.id A) f = f := rfl

lemma b0_mem (k : c.κ) (A' : Type) [CommRing A'] (φ : OE c.E →+* A') (i : Fin (c.D0 k)) :
    pf φ (c.b0 k i) ∈ AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ := by
  rw [← (c.b0_spec k A' φ).2]; exact Submodule.subset_span ⟨i, rfl⟩

lemma sphericalHecke_basis_mem_span (k : c.κ) (A' : Type) [CommRing A'] (φ : OE c.E →+* A') {w : Pl c.L} (hw : Gd c.F c.T w)
    (i : Fin (c.D0 k)) : c.Tw A' w (pf φ (c.b0 k i)) ∈
      Submodule.span A' (Set.range fun i => pf φ (c.b0 k i)) := by
  rw [(c.b0_spec k A' φ).2]; exact c.sphericalHecke_mem_algebraicForms k A' φ hw _ (c.b0_mem k A' φ i)

lemma T0_map (k : c.κ) (j : c.J0) (A' : Type) [CommRing A'] (φ : OE c.E →+* A') :
    (c.T0 k j).map φ = mat (fun i => pf φ (c.b0 k i)) (c.Tw A' j.1.1) := by
  have hb := (c.b0_spec k (OE c.E) (RingHom.id _)).1
  refine (mat_map φ ⟨⟨pf φ, by ext; simp [pf]⟩, by intros; ext; simp [pf]⟩ (fun _ _ => by ext; simp [pf]) (c.b0 k) (c.b0_spec k A' φ).1
    (c.Tw (OE c.E) j.1.1) (c.Tw A' j.1.1) (fun i => c.sphericalHecke_basis_mem_span k (OE c.E) (RingHom.id _) j.2.1 i) ?_).symm
  intro i
  have := changeCoeff_doubleCoset_hecke c.D c.ι (OE c.E) A' j.1.1 _ 1 (diagonalPowerOnSet (c.unif j.1.1) (firstS c.a 1)) φ c.finIdx (.inl rfl) (c.b0 k i)
  simp only [Pi.one_apply, map_one] at this
  exact this.symm

def P0 (k : c.κ) (x : (c.𝒜 k).X) : Submodule (Ql c.l) (c.Γ → c.ι → Ql c.l) :=
  (c.𝒜 k).V x ⊓ c.D.S c.Δ (fun g => (c.τ k g).map (↑)) ∅ 0 1

lemma admissible_empty_level (A : Type) [CommRing A] : Adm c.F c.T (∅ : Finset (Pl c.L)) 0 (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A) :=
  ⟨fun w h => absurd h (Finset.notMem_empty w), fun w h => absurd h (Finset.notMem_empty w)⟩

lemma algebraicForms_le_iSup_pieces (k : c.κ) : (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (io c.E)) ≤ ⨆ x, c.P0 k x := by
  intro f hf
  have := (c.𝒜 k).span ∅ 0 1 (c.admissible_empty_level _)
  exact this (by rw [S_empty]; exact hf)

lemma P0_eig (k : c.κ) (x : (c.𝒜 k).X) (j : c.J0) :
    ∀ f ∈ c.P0 k x, c.Tw (Ql c.l) j.1.1 f = (gen ((c.𝒜 k).r x) j.1.2.2⁻¹).val.trace • f := fun f hf =>
  SphericalAtGoodPlaces.eig c.D (c.𝒜 k) (c.admissible_empty_level _) x j.2.1 (fun w h => absurd h (Finset.notMem_empty w)) j.2.2.1
    (c.unif_spec j.1.1) j.2.2.2 hf

lemma T0_comm (k : c.κ) (j j' : c.J0) : c.T0 k j * c.T0 k j' = c.T0 k j' * c.T0 k j := by
  apply Matrix.map_injective (f := io c.E) Subtype.val_injective
  simp only
  rw [Matrix.map_mul, Matrix.map_mul, c.T0_map, c.T0_map]
  have hb := (c.b0_spec k (Ql c.l) (io c.E)).1
  have sp := fun (w : Pl c.L) (hw : Gd c.F c.T w) i => c.sphericalHecke_basis_mem_span k (Ql c.l) (io c.E) hw i
  rw [← mat_mul _ hb _ _ (sp _ j.2.1) (sp _ j'.2.1), ← mat_mul _ hb _ _ (sp _ j'.2.1) (sp _ j.2.1)]
  refine mat_congr _ hb _ _ (fun i => ?_) (fun i => ?_)
  · rw [(c.b0_spec k (Ql c.l) (io c.E)).2]
    exact c.sphericalHecke_mem_algebraicForms k (Ql c.l) (io c.E) j'.2.1 _ (c.sphericalHecke_mem_algebraicForms k (Ql c.l) (io c.E) j.2.1 _ (c.b0_mem k _ _ i))
  · exact comm_of_pieces (c.P0 k) _ _ (fun x => ⟨_, c.P0_eig k x j⟩) (fun x => ⟨_, c.P0_eig k x j'⟩) _
      (c.algebraicForms_le_iSup_pieces k (c.b0_mem k _ _ i))

end Ctx
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

lemma completeLocal_integers {l : ℕ} [Fact l.Prime] (E : Cf l) (fd : FiniteDimensional ℚ_[l] E) : IsCompleteNoetherianLocal₇ (OE E) := by
  obtain ⟨_, _, noeth, _, _i, comp, _⟩ := oEx l E fd
  exact ⟨noeth, comp⟩

namespace Ctx
variable (c : Ctx)

lemma frob_gal (j : c.J0) : j.1.2.2 ∈ Gal c.L := j.2.2.2.1

lemma tr_mem (g : G) (hg : g ∈ Gal c.L) : (c.ρb g).val.trace ∈ (rs c.E).range :=
  Subring.sum_mem _ fun i _ => c.res.ovr.2.2 g hg i i

def a0 (j : c.J0) : OE c.E :=
  Classical.choose (c.tr_mem j.1.2.2⁻¹ (inv_mem (c.frob_gal j)))

lemma a0_spec (j : c.J0) : rs c.E (c.a0 j) = (c.ρb j.1.2.2⁻¹).val.trace :=
  Classical.choose_spec (c.tr_mem j.1.2.2⁻¹ (inv_mem (c.frob_gal j)))

theorem e0_ex (k : c.κ) : ∃ e ∈ Algebra.adjoin (OE c.E) (Set.range (c.T0 k)), e * e = e ∧
    ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (fun j => Matrix.toLin' ((c.T0 k j).map φ)) (fun j => φ (c.a0 j)) ⊤ =
        LinearMap.range (Matrix.toLin' (e.map φ)) := c.locBC (OE c.E) (c.D0 k) c.J0 (c.T0 k) c.a0 (completeLocal_integers c.E c.res.fd)
  (fun i j => c.T0_comm k i j)

def e0 (k : c.κ) : Matrix (Fin (c.D0 k)) (Fin (c.D0 k)) (OE c.E) := Classical.choose (c.e0_ex k)

lemma e0_adj (k : c.κ) : c.e0 k ∈ Algebra.adjoin (OE c.E) (Set.range (c.T0 k)) :=
  (Classical.choose_spec (c.e0_ex k)).1
lemma e0_idem (k : c.κ) : c.e0 k * c.e0 k = c.e0 k := (Classical.choose_spec (c.e0_ex k)).2.1
lemma e0_loc (k : c.κ) (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A') (h1 : IsCompleteNoetherianLocal₇ A')
    (h2 : IsLocalHom φ) : Loc (maximalIdeal A') (fun j => Matrix.toLin' ((c.T0 k j).map φ))
      (fun j => φ (c.a0 j)) ⊤ = LinearMap.range (Matrix.toLin' ((c.e0 k).map φ)) :=
  (Classical.choose_spec (c.e0_ex k)).2.2 A' φ h1 h2

lemma e0_comm (k : c.κ) (j : c.J0) : c.e0 k * c.T0 k j = c.T0 k j * c.e0 k :=
  (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c.e0_adj k)
    (by rintro _ ⟨j', rfl⟩; exact c.T0_comm k j j')).symm.eq

end Ctx
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

lemma cl_field (K : Type) [Field K] : IsCompleteNoetherianLocal₇ K := by
  refine ⟨inferInstance, ?_⟩
  have h0 : maximalIdeal K = ⊥ := maximalIdeal_eq_bot
  rw [h0]; infer_instance

lemma loc_field {K M J : Type} [Field K] [AddCommGroup M] [Module K M] (O : J → Module.End K M) (a : J → K)
    (S : Submodule K M) (f : M) :
    f ∈ Loc (maximalIdeal K) O a S ↔ f ∈ S ∧ ∀ j, ∃ n : ℕ, ((O j - a j • 1) ^ n) f = 0 := by
  have z : ∀ r ∈ maximalIdeal K, r = 0 := fun r h => by
    by_contra h'; exact (mem_maximalIdeal _).1 h (isUnit_iff_ne_zero.2 h')
  refine ⟨fun ⟨hS, h⟩ => ⟨hS, fun j => ?_⟩, fun ⟨hS, h⟩ => ⟨hS, fun j N => ?_⟩⟩
  · obtain ⟨n, hn⟩ := h j 1
    refine ⟨n, ?_⟩
    rw [pow_one] at hn
    refine Submodule.smul_induction_on (p := fun x : M => x = 0) hn ?_ ?_
    · intro r hr m _; simp [z r hr]
    · intro x y hx hy; simp [hx, hy]
  · obtain ⟨n, hn⟩ := h j
    exact ⟨n, by rw [hn]; exact Submodule.zero_mem _⟩

lemma range_idempotent_map_eq_range_factor {A : Type} [CommRing A] {D d : ℕ} {e : Matrix (Fin D) (Fin D) A} {C : Matrix (Fin D) (Fin d) A}
    {R : Matrix (Fin d) (Fin D) A} (h1 : R * C = 1) (h2 : C * R = e) {A' : Type} [CommRing A'] (φ : A →+* A') :
    LinearMap.range (Matrix.toLin' (e.map φ)) = LinearMap.range (Matrix.toLin' (C.map φ)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨R.map φ *ᵥ x, by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      ← Matrix.map_mul, h2]⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨C.map φ *ᵥ x, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← h2, Matrix.map_mul,
      Matrix.mul_assoc, ← Matrix.map_mul, h1, Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.mul_one]

lemma inj_C {A : Type} [CommRing A] {D d : ℕ} {C : Matrix (Fin D) (Fin d) A} {R : Matrix (Fin d) (Fin D) A}
    (h1 : R * C = 1) {A' : Type} [CommRing A'] (φ : A →+* A') : Function.Injective (Matrix.toLin' (C.map φ)) := by
  intro x y h
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at h
  have := congr_arg (fun v => R.map φ *ᵥ v) h
  simpa [Matrix.mulVec_mulVec, ← Matrix.map_mul, h1, Matrix.map_one _ (map_zero φ) (map_one φ)] using this

namespace Ctx
variable (c : Ctx)

theorem exists_factorization_baseIdempotent (k : c.κ) : ∃ (d : ℕ) (C : Matrix (Fin (c.D0 k)) (Fin d) (OE c.E))
    (R : Matrix (Fin d) (Fin (c.D0 k)) (OE c.E)), R * C = 1 ∧ C * R = c.e0 k := free_idem (c.e0 k) (c.e0_idem k)
def d0 (k : c.κ) : ℕ := Classical.choose (c.exists_factorization_baseIdempotent k)
def C0 (k : c.κ) : Matrix (Fin (c.D0 k)) (Fin (c.d0 k)) (OE c.E) :=
  Classical.choose (Classical.choose_spec (c.exists_factorization_baseIdempotent k))
def R0 (k : c.κ) : Matrix (Fin (c.d0 k)) (Fin (c.D0 k)) (OE c.E) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (c.exists_factorization_baseIdempotent k)))
lemma retraction_mul_inclusion (k : c.κ) : c.R0 k * c.C0 k = 1 :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (c.exists_factorization_baseIdempotent k)))).1
lemma inclusion_mul_retraction (k : c.κ) : c.C0 k * c.R0 k = c.e0 k :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (c.exists_factorization_baseIdempotent k)))).2

abbrev kE : Type := ResidueField (OE c.E)
abbrev rE : OE c.E →+* c.kE := residue (OE c.E)

def FmE (k : c.κ) : Submodule c.kE (c.Γ → c.ι → c.kE) := AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map c.rE

lemma forms_independent_of_coefficientSystem (k k' : c.κ) : c.FmE k = c.FmE k' := by
  have e : ∀ u ∈ c.U, (c.τ k u).map c.rE = (c.τ k' u).map c.rE := fun u hu => by
    ext i j
    simp only [Matrix.map_apply]
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact c.cong k k' u hu i j
  ext f
  simp only [FmE, AlgebraicForms₃, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu x => by rw [← e u hu]; exact h2 u hu x⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu x => by rw [e u hu]; exact h2 u hu x⟩

end Ctx
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

namespace Ctx
variable (c : Ctx)

def ResidualLocalisedForms (k : c.κ) : Submodule c.kE (c.Γ → c.ι → c.kE) :=
  c.FmE k ⊓ ⨅ j : c.J0, (c.Tw c.kE j.1.1).maxGenEigenspace (c.rE (c.a0 j))

lemma LE_eq (k k' : c.κ) : c.ResidualLocalisedForms k = c.ResidualLocalisedForms k' := by simp only [ResidualLocalisedForms, c.forms_independent_of_coefficientSystem k k']

lemma mem_LE (k : c.κ) (f : c.Γ → c.ι → c.kE) :
    f ∈ c.ResidualLocalisedForms k ↔ f ∈ Loc (maximalIdeal c.kE) (fun j : c.J0 => c.Tw c.kE j.1.1) (fun j => c.rE (c.a0 j))
      (c.FmE k) := by
  rw [loc_field]
  simp only [ResidualLocalisedForms, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]

lemma LE_map (k : c.κ) : c.ResidualLocalisedForms k = Submodule.map (cb fun i => pf c.rE (c.b0 k i))
    (LinearMap.range (Matrix.toLin' ((c.C0 k).map c.rE))) := by
  have hb := (c.b0_spec k c.kE c.rE).1
  have hsp := (c.b0_spec k c.kE c.rE).2
  have hloc := c.e0_loc k c.kE c.rE (cl_field _) inferInstance
  rw [range_idempotent_map_eq_range_factor (c.retraction_mul_inclusion k) (c.inclusion_mul_retraction k)] at hloc
  ext f
  constructor
  · intro hf
    have hS : f ∈ c.FmE k := (c.mem_LE k f).1 hf |>.1
    rw [FmE, ← hsp, ← range_basisCombination] at hS
    obtain ⟨x, rfl⟩ := hS
    refine ⟨x, ?_, rfl⟩
    rw [← hloc]
    have := (basisCombination_mem_localization_iff (maximalIdeal c.kE) _ hb (fun j : c.J0 => c.Tw c.kE j.1.1) (fun j => c.rE (c.a0 j))
      (fun j i => c.sphericalHecke_basis_mem_span k c.kE c.rE j.2.1 i) x).1 (by rw [hsp]; exact (c.mem_LE k _).1 hf)
    simpa only [c.T0_map] using this
  · rintro ⟨x, hx, rfl⟩
    rw [← hloc] at hx
    rw [c.mem_LE k, FmE, ← hsp]
    refine (basisCombination_mem_localization_iff (maximalIdeal c.kE) _ hb (fun j : c.J0 => c.Tw c.kE j.1.1) (fun j => c.rE (c.a0 j))
      (fun j i => c.sphericalHecke_basis_mem_span k c.kE c.rE j.2.1 i) x).2 ?_
    simpa only [c.T0_map] using hx

lemma finrank_LE (k : c.κ) : Module.finrank c.kE (c.ResidualLocalisedForms k) = c.d0 k := by
  have hb := (c.b0_spec k c.kE c.rE).1
  rw [c.LE_map k, ← LinearMap.range_comp]
  have inj : Function.Injective ((cb fun i => pf c.rE (c.b0 k i)) ∘ₗ Matrix.toLin' ((c.C0 k).map c.rE)) :=
    fun x y h => inj_C (c.retraction_mul_inclusion k) c.rE (cb_injective_of_linearIndependent _ hb h)
  rw [LinearMap.finrank_range_of_inj inj]
  simp

end Ctx
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

lemma det_ne_of_inj {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (h : Function.Injective (Matrix.toLin' M)) : M.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv (h (by rw [Matrix.toLin'_apply, hMv, map_zero]))

theorem rebase {A : Type} [CommRing A] [IsLocalRing A] {D d d' : ℕ} (e : Matrix (Fin D) (Fin D) A)
    (C : Matrix (Fin D) (Fin d) A) (R : Matrix (Fin d) (Fin D) A) (h1 : R * C = 1) (h2 : C * R = e)
    (C' : Matrix (Fin D) (Fin d') A) (he : e * C' = C') (hd : d' = d)
    (hred : Function.Injective (Matrix.toLin' (C'.map (residue A)))) :
    ∃ R' : Matrix (Fin d') (Fin D) A, R' * C' = 1 ∧ C' * R' = e := by
  subst hd
  set Z := R * C'
  have hC' : C' = C * Z := by rw [← he, ← h2, Matrix.mul_assoc]
  have hZ : Function.Injective (Matrix.toLin' (Z.map (residue A))) := by
    intro x y h
    apply hred
    simp only [Matrix.toLin'_apply] at h ⊢
    rw [hC', Matrix.map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
  have hdet : IsUnit Z.det := by
    have h0 : residue A Z.det ≠ 0 := by
      rw [RingHom.map_det]; exact det_ne_of_inj _ hZ
    by_contra hu
    exact h0 ((residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hu))
  refine ⟨Z⁻¹ * R, ?_, ?_⟩
  · rw [Matrix.mul_assoc]; exact Matrix.nonsing_inv_mul Z hdet
  · rw [hC', Matrix.mul_assoc, ← Matrix.mul_assoc Z, Matrix.mul_nonsing_inv Z hdet, Matrix.one_mul, h2]

end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

theorem loc_free {A : Type} [CommRing A] [IsLocalRing A] (hA : IsCompleteNoetherianLocal₇ A) (hLoc : TameTaylorWilesSystems.T.LocalisationIdempotentBaseChange) {Γ ι : Type}
    {D : ℕ} (b : Fin D → Γ → ι → A) (S : ∀ (A' : Type) [CommRing A'], (A →+* A') → Submodule A' (Γ → ι → A'))
    (hS : ∀ (A' : Type) [CommRing A'] (φ : A →+* A'), LinearIndependent A' (fun i => pf φ (b i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (b i)) = S A' φ)
    {J : Type} (O : ∀ (A' : Type) [CommRing A'], J → Module.End A' (Γ → ι → A'))
    (hO : ∀ (A' : Type) [CommRing A'] (φ : A →+* A') j, ∀ f ∈ S A' φ, O A' j f ∈ S A' φ)
    (hbc : ∀ (A' : Type) [CommRing A'] (φ : A →+* A') j f, pf φ (O A j f) = O A' j (pf φ f))
    (hcomm : ∀ j j', ∀ f ∈ S A (RingHom.id A), O A j (O A j' f) = O A j' (O A j f)) (a : J → A) :
    ∃ (e : Matrix (Fin D) (Fin D) A) (d : ℕ) (C : Matrix (Fin D) (Fin d) A) (R : Matrix (Fin d) (Fin D) A),
      e ∈ Algebra.adjoin A (Set.range fun j => mat b (O A j)) ∧ R * C = 1 ∧ C * R = e ∧
      ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : A →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
        Loc (maximalIdeal A') (O A') (fun j => φ (a j)) (S A' φ) =
          ↑(Submodule.map (cb fun i => pf φ (b i)) (LinearMap.range (Matrix.toLin' (C.map φ)))) := by
  have hb := (hS A (RingHom.id A)).1
  have hspan := (hS A (RingHom.id A)).2
  have mem : ∀ (A' : Type) [CommRing A'] (φ : A →+* A') j i,
      O A' j (pf φ (b i)) ∈ Submodule.span A' (Set.range fun i => pf φ (b i)) := by
    intro A' _ φ j i
    rw [(hS A' φ).2]; apply hO A' φ j; rw [← (hS A' φ).2]; exact Submodule.subset_span ⟨i, rfl⟩
  have map_operatorMatrix : ∀ (A' : Type) [CommRing A'] (φ : A →+* A') j,
      (mat b (O A j)).map φ = mat (fun i => pf φ (b i)) (O A' j) := by
    intro A' _ φ j
    exact (mat_map φ ⟨⟨pf φ, by ext; simp [pf]⟩, by intros; ext; simp [pf]⟩ (fun _ _ => by ext; simp [pf]) b
      (hS A' φ).1 (O A j) (O A' j) (fun i => mem A (RingHom.id A) j i) (fun i => (hbc A' φ j (b i)).symm)).symm
  have comm : ∀ j j', mat b (O A j) * mat b (O A j') = mat b (O A j') * mat b (O A j) := by
    intro j j'
    have m1 := mem A (RingHom.id A) j
    have m2 := mem A (RingHom.id A) j'
    rw [← mat_mul b hb _ _ m1 m2, ← mat_mul b hb _ _ m2 m1]
    refine mat_congr b hb _ _ (fun i => ?_) (fun i => ?_)
    · have := hO A (RingHom.id A) j' _ (hO A (RingHom.id A) j (b i)
        (by rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩))
      rw [← hspan] at this; exact this
    · exact hcomm j j' _ (by rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨e, he, hee, hL⟩ := hLoc A D J (fun j => mat b (O A j)) a hA comm
  obtain ⟨d, C, R, h1, h2⟩ := free_idem e hee
  refine ⟨e, d, C, R, he, h1, h2, fun A' _ _ φ hA' hφ => ?_⟩
  have hL' := hL A' φ hA' hφ
  rw [range_idempotent_map_eq_range_factor h1 h2] at hL'
  ext f
  simp only [Submodule.map_coe, Set.mem_image, SetLike.mem_coe]
  constructor
  · intro hf
    have hS' := hf.1
    rw [← (hS A' φ).2, ← range_basisCombination] at hS'
    obtain ⟨x, rfl⟩ := hS'
    refine ⟨x, ?_, rfl⟩
    rw [← SetLike.mem_coe, ← hL']
    have := (basisCombination_mem_localization_iff (maximalIdeal A') _ (hS A' φ).1 (O A') (fun j => φ (a j)) (mem A' φ) x).1
      (by rw [(hS A' φ).2]; exact hf)
    simpa only [map_operatorMatrix] using this
  · rintro ⟨x, hx, rfl⟩
    rw [← SetLike.mem_coe, ← hL'] at hx
    rw [← (hS A' φ).2]
    refine (basisCombination_mem_localization_iff (maximalIdeal A') _ (hS A' φ).1 (O A') (fun j => φ (a j)) (mem A' φ) x).2 ?_
    simpa only [map_operatorMatrix] using hx

theorem loc_free' {A : Type} [CommRing A] [IsLocalRing A] (hA : IsCompleteNoetherianLocal₇ A) (hLoc : TameTaylorWilesSystems.T.LocalisationIdempotentBaseChange) {Γ ι : Type}
    {D : ℕ} (b : Fin D → Γ → ι → A) (S : ∀ (A' : Type) [CommRing A'], (A →+* A') → Submodule A' (Γ → ι → A'))
    (hS : ∀ (A' : Type) [CommRing A'] (φ : A →+* A'), LinearIndependent A' (fun i => pf φ (b i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (b i)) = S A' φ)
    {J : Type} (O : ∀ (A' : Type) [CommRing A'], (A →+* A') → J → Module.End A' (Γ → ι → A'))
    (hO : ∀ (A' : Type) [CommRing A'] (φ : A →+* A') j, ∀ f ∈ S A' φ, O A' φ j f ∈ S A' φ)
    (hbc : ∀ (A' : Type) [CommRing A'] (φ : A →+* A') j f, pf φ (O A (RingHom.id A) j f) = O A' φ j (pf φ f))
    (hcomm : ∀ j j', ∀ f ∈ S A (RingHom.id A), O A (RingHom.id A) j (O A (RingHom.id A) j' f) =
      O A (RingHom.id A) j' (O A (RingHom.id A) j f)) (a : J → A) :
    ∃ (e : Matrix (Fin D) (Fin D) A) (d : ℕ) (C : Matrix (Fin D) (Fin d) A) (R : Matrix (Fin d) (Fin D) A),
      e ∈ Algebra.adjoin A (Set.range fun j => mat b (O A (RingHom.id A) j)) ∧ R * C = 1 ∧ C * R = e ∧
      ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : A →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
        Loc (maximalIdeal A') (O A' φ) (fun j => φ (a j)) (S A' φ) =
          ↑(Submodule.map (cb fun i => pf φ (b i)) (LinearMap.range (Matrix.toLin' (C.map φ)))) := by
  have hb := (hS A (RingHom.id A)).1
  have hspan := (hS A (RingHom.id A)).2
  have mem : ∀ (A' : Type) [CommRing A'] (φ : A →+* A') j i,
      O A' φ j (pf φ (b i)) ∈ Submodule.span A' (Set.range fun i => pf φ (b i)) := by
    intro A' _ φ j i
    rw [(hS A' φ).2]; apply hO A' φ j; rw [← (hS A' φ).2]; exact Submodule.subset_span ⟨i, rfl⟩
  have map_operatorMatrix : ∀ (A' : Type) [CommRing A'] (φ : A →+* A') j,
      (mat b (O A (RingHom.id A) j)).map φ = mat (fun i => pf φ (b i)) (O A' φ j) := by
    intro A' _ φ j
    exact (mat_map φ ⟨⟨pf φ, by ext; simp [pf]⟩, by intros; ext; simp [pf]⟩ (fun _ _ => by ext; simp [pf]) b
      (hS A' φ).1 (O A (RingHom.id A) j) (O A' φ j) (fun i => mem A (RingHom.id A) j i)
      (fun i => (hbc A' φ j (b i)).symm)).symm
  have comm : ∀ j j', mat b (O A (RingHom.id A) j) * mat b (O A (RingHom.id A) j') =
      mat b (O A (RingHom.id A) j') * mat b (O A (RingHom.id A) j) := by
    intro j j'
    have m1 := mem A (RingHom.id A) j
    have m2 := mem A (RingHom.id A) j'
    rw [← mat_mul b hb _ _ m1 m2, ← mat_mul b hb _ _ m2 m1]
    refine mat_congr b hb _ _ (fun i => ?_) (fun i => ?_)
    · have := hO A (RingHom.id A) j' _ (hO A (RingHom.id A) j (b i)
        (by rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩))
      rw [← hspan] at this; exact this
    · exact hcomm j j' _ (by rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨e, he, hee, hL⟩ := hLoc A D J (fun j => mat b (O A (RingHom.id A) j)) a hA comm
  obtain ⟨d, C, R, h1, h2⟩ := free_idem e hee
  refine ⟨e, d, C, R, he, h1, h2, fun A' _ _ φ hA' hφ => ?_⟩
  have hL' := hL A' φ hA' hφ
  rw [range_idempotent_map_eq_range_factor h1 h2] at hL'
  ext f
  simp only [Submodule.map_coe, Set.mem_image, SetLike.mem_coe]
  constructor
  · intro hf
    have hS' := hf.1
    rw [← (hS A' φ).2, ← range_basisCombination] at hS'
    obtain ⟨x, rfl⟩ := hS'
    refine ⟨x, ?_, rfl⟩
    rw [← SetLike.mem_coe, ← hL']
    have := (basisCombination_mem_localization_iff (maximalIdeal A') _ (hS A' φ).1 (O A' φ) (fun j => φ (a j)) (mem A' φ) x).1
      (by rw [(hS A' φ).2]; exact hf)
    simpa only [map_operatorMatrix] using this
  · rintro ⟨x, hx, rfl⟩
    rw [← SetLike.mem_coe, ← hL'] at hx
    rw [← (hS A' φ).2]
    refine (basisCombination_mem_localization_iff (maximalIdeal A') _ (hS A' φ).1 (O A' φ) (fun j => φ (a j)) (mem A' φ) x).2 ?_
    simpa only [map_operatorMatrix] using hx

end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

namespace Ctx
variable (c : Ctx)

def k₀ : c.κ := Classical.choose c.ex
def dd : ℕ := c.d0 c.k₀

instance fdLE (k : c.κ) : FiniteDimensional c.kE (c.ResidualLocalisedForms k) := by
  rw [c.LE_map k]; infer_instance

lemma d0_eq (k : c.κ) : c.d0 k = c.dd := by
  rw [dd, ← c.finrank_LE, ← c.finrank_LE, c.LE_eq]

def γB : Module.Basis (Fin c.dd) c.kE (c.ResidualLocalisedForms c.k₀) :=
  Module.finBasisOfFinrankEq c.kE (c.ResidualLocalisedForms c.k₀) (c.finrank_LE c.k₀)
def γ (i : Fin c.dd) : c.Γ → c.ι → c.kE := c.γB i

lemma linearIndependent_gamma : LinearIndependent c.kE c.γ :=
  c.γB.linearIndependent.map' (c.ResidualLocalisedForms c.k₀).subtype (Submodule.ker_subtype _)

lemma γ_mem (k : c.κ) (i : Fin c.dd) : c.γ i ∈ c.ResidualLocalisedForms k := by rw [c.LE_eq k c.k₀]; exact (c.γB i).2

lemma z_ex (k : c.κ) (i : Fin c.dd) : ∃ z : Fin (c.d0 k) → c.kE,
    cb (fun m => pf c.rE (c.b0 k m)) ((c.C0 k).map c.rE *ᵥ z) = c.γ i := by
  have := c.γ_mem k i
  rw [c.LE_map k] at this
  obtain ⟨_, ⟨z, rfl⟩, h⟩ := this
  exact ⟨z, h⟩

def zl (k : c.κ) (i : Fin c.dd) (m : Fin (c.d0 k)) : OE c.E :=
  Classical.choose (residue_surjective (Classical.choose (c.z_ex k i) m))

lemma residue_lift_eq_choose (k : c.κ) (i : Fin c.dd) : (fun m => c.rE (c.zl k i m)) = Classical.choose (c.z_ex k i) :=
  funext fun m => Classical.choose_spec (residue_surjective (Classical.choose (c.z_ex k i) m))

def C0' (k : c.κ) : Matrix (Fin (c.D0 k)) (Fin c.dd) (OE c.E) := c.C0 k * Matrix.of fun m i => c.zl k i m

lemma idempotent_mul_inclusionMatrix (k : c.κ) : c.e0 k * c.C0' k = c.C0' k := by
  rw [C0', ← c.inclusion_mul_retraction k, Matrix.mul_assoc, ← Matrix.mul_assoc (c.R0 k), c.retraction_mul_inclusion k, Matrix.one_mul]

lemma basisComb_incl_mulVec (k : c.κ) (v : Fin c.dd → c.kE) :
    cb (fun m => pf c.rE (c.b0 k m)) ((c.C0' k).map c.rE *ᵥ v) = cb c.γ v := by
  have hz : ∀ i, cb (fun m => pf c.rE (c.b0 k m)) ((c.C0 k).map c.rE *ᵥ fun m => c.rE (c.zl k i m)) = c.γ i :=
    fun i => by rw [c.residue_lift_eq_choose]; exact Classical.choose_spec (c.z_ex k i)
  rw [C0', Matrix.map_mul, ← Matrix.mulVec_mulVec]
  have : (Matrix.of fun m i => c.zl k i m).map c.rE *ᵥ v = ∑ i, v i • fun m => c.rE (c.zl k i m) := by
    ext m; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [this, Matrix.mulVec_sum, map_sum, basisCombination_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, map_smul, hz]

lemma C0'_inj (k : c.κ) : Function.Injective (Matrix.toLin' ((c.C0' k).map c.rE)) := by
  intro v w h
  simp only [Matrix.toLin'_apply] at h
  have := congr_arg (cb fun m => pf c.rE (c.b0 k m)) h
  rw [c.basisComb_incl_mulVec, c.basisComb_incl_mulVec] at this
  exact cb_injective_of_linearIndependent _ c.linearIndependent_gamma this

theorem exists_retraction_inclusionMatrix (k : c.κ) : ∃ R' : Matrix (Fin c.dd) (Fin (c.D0 k)) (OE c.E), R' * c.C0' k = 1 ∧
    c.C0' k * R' = c.e0 k :=
  rebase (c.e0 k) (c.C0 k) (c.R0 k) (c.retraction_mul_inclusion k) (c.inclusion_mul_retraction k) (c.C0' k) (c.idempotent_mul_inclusionMatrix k) (c.d0_eq k).symm (c.C0'_inj k)

def R0' (k : c.κ) : Matrix (Fin c.dd) (Fin (c.D0 k)) (OE c.E) := Classical.choose (c.exists_retraction_inclusionMatrix k)
lemma reindexed_retraction_mul_inclusion (k : c.κ) : c.R0' k * c.C0' k = 1 := (Classical.choose_spec (c.exists_retraction_inclusionMatrix k)).1
lemma reindexed_inclusion_mul_retraction (k : c.κ) : c.C0' k * c.R0' k = c.e0 k := (Classical.choose_spec (c.exists_retraction_inclusionMatrix k)).2

def LocalisedHeckeMatrix₂ (k : c.κ) (j : c.J0) : Matrix (Fin c.dd) (Fin c.dd) (OE c.E) := c.R0' k * c.T0 k j * c.C0' k

lemma incl_mul_heckeMatrix (k : c.κ) (j : c.J0) : c.C0' k * c.LocalisedHeckeMatrix₂ k j = c.T0 k j * c.C0' k := by
  rw [LocalisedHeckeMatrix₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c.reindexed_inclusion_mul_retraction k, c.e0_comm k j, Matrix.mul_assoc, c.idempotent_mul_inclusionMatrix k]

end Ctx
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

lemma cb_single_one {A X : Type} [CommRing A] [AddCommGroup X] [Module A X] {D : ℕ} (b : Fin D → X) (i : Fin D) :
    cb b (Pi.single i (1 : A)) = b i := by
  simp [basisCombination_apply, Pi.single_apply]

namespace Ctx
variable (c : Ctx)

lemma cb_Mt_reduction (k : c.κ) (j : c.J0) (v : Fin c.dd → c.kE) :
    cb (A := c.kE) c.γ ((c.LocalisedHeckeMatrix₂ k j).map c.rE *ᵥ v) = c.Tw c.kE j.1.1 (cb (A := c.kE) c.γ v) := by
  rw [← c.basisComb_incl_mulVec k, Matrix.mulVec_mulVec, ← Matrix.map_mul, c.incl_mul_heckeMatrix, Matrix.map_mul, ← Matrix.mulVec_mulVec,
    c.T0_map, mat_spec _ _ (fun i => c.sphericalHecke_basis_mem_span k c.kE c.rE j.2.1 i), c.basisComb_incl_mulVec k]

lemma Mt_map_rE_eq (k k' : c.κ) (j : c.J0) : (c.LocalisedHeckeMatrix₂ k j).map c.rE = (c.LocalisedHeckeMatrix₂ k' j).map c.rE := by
  have hO : ∀ i, c.Tw c.kE j.1.1 (c.γ i) ∈ Submodule.span c.kE (Set.range c.γ) := fun i => by
    rw [← cb_single_one (A := c.kE) c.γ i, ← c.cb_Mt_reduction k j, ← range_basisCombination]; exact ⟨_, rfl⟩
  rw [← mat_uniq c.γ c.linearIndependent_gamma _ _ (c.cb_Mt_reduction k j) hO, ← mat_uniq c.γ c.linearIndependent_gamma _ _ (c.cb_Mt_reduction k' j) hO]

def j0 (k : c.κ) : (Fin c.dd → OE c.E) →ₗ[OE c.E] (Fin (c.D0 k) → Ql c.l) where
  toFun y := (c.C0' k).map (io c.E) *ᵥ fun i => (y i : Ql c.l)
  map_add' y y' := by
    rw [← Matrix.mulVec_add]; rfl
  map_smul' o y := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, Algebra.smul_def]
    show _ = (o : Ql c.l) * _
    push_cast; ring

lemma baseChange_inclusion_eq_mulVec (k : c.κ) (w : Ql c.l ⊗[OE c.E] (Fin c.dd → OE c.E)) :
    jQ (c.j0 k) w = (c.C0' k).map (io c.E) *ᵥ TensorProduct.piScalarRight (OE c.E) (Ql c.l) (Ql c.l) (Fin c.dd) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul s y =>
    rw [LinearMap.liftBaseChange_tmul, TensorProduct.piScalarRight_apply]
    show s • ((c.C0' k).map (io c.E) *ᵥ fun i => (y i : Ql c.l)) = _
    rw [← Matrix.mulVec_smul]
    congr 1
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, TensorProduct.piScalarRightHom_tmul]
    rw [Algebra.smul_def, mul_comm]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, Matrix.mulVec_add]

end Ctx
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
variable {l : ℕ} [Fact l.Prime]

lemma exists_finset_le {R M X : Type} [Ring R] [AddCommGroup M] [Module R M] (N : Submodule R M) (hN : N.FG)
    (P : X → Submodule R M) (h : N ≤ ⨆ x, P x) : ∃ s : Finset X, N ≤ ⨆ x ∈ s, P x :=
  CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ ((Submodule.fg_iff_compact N).1 hN) P h

theorem pieces_range (E : Cf l) (fd : FiniteDimensional ℚ_[l] E) {D : ℕ} {J : Type}
    (T : J → Matrix (Fin D) (Fin D) (OE E)) (a : J → OE E) (e : Matrix (Fin D) (Fin D) (OE E))
    (he : e ∈ Algebra.adjoin (OE E) (Set.range T)) (hee : e * e = e)
    (hL : ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE E →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (fun j => Matrix.toLin' ((T j).map φ)) (fun j => φ (a j)) ⊤ =
        LinearMap.range (Matrix.toLin' (e.map φ)))
    {X : Type} (P : X → Submodule (Ql l) (Fin D → Ql l)) (μ : X → J → Ql l)
    (hP : ∀ x, ∀ z ∈ P x, ∀ j, (T j).map (io E) *ᵥ z = μ x j • z) (s : Finset X)
    (htop : (⊤ : Submodule (Ql l) (Fin D → Ql l)) ≤ ⨆ x ∈ s, P x) :
    (∀ x, (∀ j, ‖μ x j - a j‖ < 1) → ∀ z ∈ P x, e.map (io E) *ᵥ z = z) ∧
    LinearMap.range (Matrix.toLin' (e.map (io E))) ≤
      ⨆ x ∈ s.filter (fun x => P x ≠ ⊥ ∧ ∀ j, ‖μ x j - a j‖ < 1), P x := by
  have ei := fun x z (hz : z ∈ P x) (h0 : z ≠ 0) =>
    eig_idem E fd T a e he hee hL z h0 (μ x) (hP x z hz)
  have good : ∀ x, (∀ j, ‖μ x j - a j‖ < 1) → ∀ z ∈ P x, e.map (io E) *ᵥ z = z := fun x hx z hz => by
    by_cases h0 : z = 0
    · simp [h0]
    · exact (ei x z hz h0).1 hx
  refine ⟨good, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hz : Matrix.toLin' (e.map (io E)) y ∈ ⨆ x ∈ s, P x := htop Submodule.mem_top
  rw [Submodule.mem_iSup_finset_iff_exists_sum] at hz
  obtain ⟨v, hv⟩ := hz
  have fix : e.map (io E) *ᵥ (Matrix.toLin' (e.map (io E)) y) = Matrix.toLin' (e.map (io E)) y := by
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, hee]
  rw [← fix, ← hv, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun x hx => ?_
  by_cases hg : P x ≠ ⊥ ∧ ∀ j, ‖μ x j - a j‖ < 1
  · rw [good x hg.2 _ (v x).2]
    exact Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem (Finset.mem_filter.2 ⟨hx, hg⟩) (v x).2)
  · by_cases h0 : (v x : Fin D → Ql l) = 0
    · rw [h0, Matrix.mulVec_zero]; exact Submodule.zero_mem _
    · have hne : P x ≠ ⊥ := fun hb => h0 ((Submodule.eq_bot_iff _).1 hb _ (v x).2)
      have : ∃ j, ¬ ‖μ x j - a j‖ < 1 := by
        by_contra h; push Not at h; exact hg ⟨hne, h⟩
      rw [(ei x _ (v x).2 h0).2 this]; exact Submodule.zero_mem _

end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

lemma trace_generic_conj {l a : ℕ} [Fact l.Prime] (X : GL (Fin a) (Ol l)) (r : Rep a (Ol l)) (g : G) :
    (gen (cj X r) g).val.trace = (gen r g).val.trace := by
  have h : gen (cj X r) g = Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X * gen r g *
      (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X)⁻¹ := by
    simp [gen, cj, map_mul, map_inv]
  rw [h, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]

namespace Ctx
variable (c : Ctx)

lemma irreducible_residual_restrict : Irr (Gal c.L) c.ρb := fun V hV =>
  c.res.irr V fun h hh v hv => hV h hh.1 v hv

lemma apos : 0 < c.a := c.res.odd.pos

lemma lift_of_cg (r : Rep c.a (Ol c.l)) (hr : IsRep (Gal c.L) r) (hc : HasSameResidualTraces c.L c.ρb r) :
    ∃ X : GL (Fin c.a) (Ol c.l), cj X r ∈ Lifts (Gal c.L) c.ρb :=
  c.lift c.l c.a (Gal c.L) c.ρb r c.apos c.res.ovr.1 c.irreducible_residual_restrict hr hc

lemma exists_lift : ∃ σ : Rep c.a (Ol c.l), σ ∈ Lifts (Gal c.L) c.ρb := by
  obtain ⟨k, x, -, hx⟩ := c.ex
  obtain ⟨X, hX⟩ := c.lift_of_cg _ ((c.𝒜 k).cont x) hx
  exact ⟨_, hX⟩

lemma cg_of_close (r : Rep c.a (Ol c.l)) (hr : IsRep (Gal c.L) r) (Q : Finset (Pl c.L))
    (h : ∀ (w : Pl c.L) (P : Ideal Zb) (φ : G), Gd c.F c.T w → Ov w P → (∀ w' ∈ Q, Apart c.F w w') →
      IsFrob c.L P φ → (red r φ⁻¹).val.trace = (c.ρb φ⁻¹).val.trace) : HasSameResidualTraces c.L c.ρb r := by
  obtain ⟨σ, hσ⟩ := c.exists_lift
  by_contra hn
  have hn' : ¬ HasSameResidualTraces c.L (red σ) r := fun hc => hn fun g hg => by rw [hc g hg, hσ.2 g hg]
  obtain ⟨w, P, φ, hw, hP, hap, hφ, hne⟩ := ReducedTraces.frob_sep c.splitDense c.res.cm hσ.1 hr Q hn'
  apply hne
  rw [h w P φ hw hP hap hφ, hσ.2 _ (inv_mem hφ.1)]

end Ctx
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

lemma comap_iSup_le {K V W X : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Injective f) (P : X → Submodule K W) (hP : ∀ x, P x ≤ LinearMap.range f)
    (s : Finset X) : (⨆ x ∈ s, P x).comap f ≤ ⨆ x ∈ s, (P x).comap f := by
  intro z hz
  rw [Submodule.mem_comap, Submodule.mem_iSup_finset_iff_exists_sum] at hz
  obtain ⟨μ, hμ⟩ := hz
  have : ∀ x, ∃ y, f y = μ x := fun x => hP x (μ x).2
  choose y hy using this
  have hz : z = ∑ x ∈ s, y x := hf (by rw [map_sum]; simp only [hy]; exact hμ.symm)
  rw [hz]
  exact Submodule.sum_mem _ fun x hx =>
    Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx (by rw [Submodule.mem_comap, hy]; exact (μ x).2))

namespace Ctx
variable (c : Ctx)

def cbQ (k : c.κ) : (Fin (c.D0 k) → Ql c.l) →ₗ[Ql c.l] (c.Γ → c.ι → Ql c.l) :=
  cb fun i => pf (io c.E) (c.b0 k i)

lemma baseLevelCombination_injective (k : c.κ) : Function.Injective (c.cbQ k) := cb_injective_of_linearIndependent _ (c.b0_spec k _ (io c.E)).1

lemma range_baseLevelCombination (k : c.κ) : LinearMap.range (c.cbQ k) = AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (io c.E) :=
  (range_basisCombination _).trans (c.b0_spec k _ (io c.E)).2

lemma P0_le (k : c.κ) (x : (c.𝒜 k).X) : c.P0 k x ≤ LinearMap.range (c.cbQ k) := by
  rw [c.range_baseLevelCombination]
  intro f hf
  have := hf.2
  rw [S_empty] at this
  exact this

def BaseLevelPieceCoords (k : c.κ) (x : (c.𝒜 k).X) : Submodule (Ql c.l) (Fin (c.D0 k) → Ql c.l) := (c.P0 k x).comap (c.cbQ k)

def μ0 (k : c.κ) (x : (c.𝒜 k).X) (j : c.J0) : Ql c.l := (gen ((c.𝒜 k).r x) j.1.2.2⁻¹).val.trace

lemma mulVec_eq_smul_of_mem_baseLevelPieceCoords (k : c.κ) (x : (c.𝒜 k).X) : ∀ z ∈ c.BaseLevelPieceCoords k x, ∀ j,
    (c.T0 k j).map (io c.E) *ᵥ z = c.μ0 k x j • z := by
  intro z hz j
  apply c.baseLevelCombination_injective k
  have h1 := mat_spec (fun i => pf (io c.E) (c.b0 k i)) (c.Tw (Ql c.l) j.1.1)
    (fun i => c.sphericalHecke_basis_mem_span k _ (io c.E) j.2.1 i) z
  rw [← c.T0_map] at h1
  rw [cbQ, h1, map_smul]
  exact c.P0_eig k x j _ hz

lemma exists_finset_top_le_iSup_baseLevelPieceCoords (k : c.κ) : ∃ s : Finset (c.𝒜 k).X, (⊤ : Submodule (Ql c.l) (Fin (c.D0 k) → Ql c.l)) ≤
    ⨆ x ∈ s, c.BaseLevelPieceCoords k x := by
  have hfg : (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (io c.E)).FG := by
    rw [← c.range_baseLevelCombination, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := Ql c.l) (M := Fin (c.D0 k) → Ql c.l)).map _
  obtain ⟨s, hs⟩ := exists_finset_le _ hfg (c.P0 k) (c.algebraicForms_le_iSup_pieces k)
  refine ⟨s, fun z _ => comap_iSup_le _ (c.baseLevelCombination_injective k) _ (c.P0_le k) s ?_⟩
  rw [Submodule.mem_comap]
  apply hs
  rw [← c.range_baseLevelCombination]; exact ⟨z, rfl⟩

def s0 (k : c.κ) : Finset (c.𝒜 k).X := Classical.choose (c.exists_finset_top_le_iSup_baseLevelPieceCoords k)
lemma s0_spec (k : c.κ) : (⊤ : Submodule (Ql c.l) (Fin (c.D0 k) → Ql c.l)) ≤ ⨆ x ∈ c.s0 k, c.BaseLevelPieceCoords k x :=
  Classical.choose_spec (c.exists_finset_top_le_iSup_baseLevelPieceCoords k)

def isResiduallyCongruentPoint (k : c.κ) (x : (c.𝒜 k).X) : Prop :=
  c.BaseLevelPieceCoords k x ≠ ⊥ ∧ ∀ j, ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1

lemma pieces0 (k : c.κ) :
    (∀ x, (∀ j, ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1) → ∀ z ∈ c.BaseLevelPieceCoords k x, (c.e0 k).map (io c.E) *ᵥ z = z) ∧
    LinearMap.range (Matrix.toLin' ((c.e0 k).map (io c.E))) ≤
      ⨆ x ∈ (c.s0 k).filter (fun x => c.BaseLevelPieceCoords k x ≠ ⊥ ∧ ∀ j, ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1), c.BaseLevelPieceCoords k x :=
  pieces_range c.E c.res.fd (c.T0 k) c.a0 (c.e0 k) (c.e0_adj k) (c.e0_idem k) (c.e0_loc k) (c.BaseLevelPieceCoords k) (c.μ0 k)
    (c.mulVec_eq_smul_of_mem_baseLevelPieceCoords k) (c.s0 k) (c.s0_spec k)

end Ctx
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

namespace Ctx
variable (c : Ctx)

def X0 (k : c.κ) : Type :=
  {x // x ∈ (c.s0 k).filter (fun x => c.BaseLevelPieceCoords k x ≠ ⊥ ∧ ∀ j, ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1)}

instance (k : c.κ) : Finite (c.X0 k) := by unfold X0; infer_instance

lemma norm_eigenvalue_sub_lt_one (k : c.κ) (x : c.X0 k) : ∀ j, ‖c.μ0 k x.1 j - (c.a0 j : Ql c.l)‖ < 1 :=
  (Finset.mem_filter.1 x.2).2.2

lemma baseLevelPieceCoords_ne_bot (k : c.κ) (x : c.X0 k) : c.BaseLevelPieceCoords k x.1 ≠ ⊥ := (Finset.mem_filter.1 x.2).2.1

lemma res_trace_of_close (r : Rep c.a (Ol c.l)) (j : c.J0)
    (h : ‖(gen r j.1.2.2⁻¹).val.trace - (c.a0 j : Ql c.l)‖ < 1) :
    (red r j.1.2.2⁻¹).val.trace = (c.ρb j.1.2.2⁻¹).val.trace := by
  rw [← c.a0_spec j, ReducedTraces.trace_red]
  have : ((c.a0 j : Ql c.l)) = ((⟨(c.a0 j : Ql c.l), (c.a0 j).2.2⟩ : Ol c.l) : Ql c.l) := rfl
  rw [ReducedTraces.trace_gen, this] at h
  exact (ReducedTraces.res_eq_iff _ _).2 h

lemma hasSameResidualTraces_point (k : c.κ) (x : c.X0 k) : HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r x.1) :=
  c.cg_of_close _ ((c.𝒜 k).cont x.1) ∅ fun w P φ hw hP _ hφ =>
    c.res_trace_of_close _ ⟨(w, P, φ), hw, hP, hφ⟩ (c.norm_eigenvalue_sub_lt_one k x ⟨(w, P, φ), hw, hP, hφ⟩)

def LiftConjugatingMatrix (k : c.κ) (x : c.X0 k) : GL (Fin c.a) (Ol c.l) :=
  Classical.choose (c.lift_of_cg _ ((c.𝒜 k).cont x.1) (c.hasSameResidualTraces_point k x))
def rr (k : c.κ) (x : c.X0 k) : Rep c.a (Ol c.l) := cj (c.LiftConjugatingMatrix k x) ((c.𝒜 k).r x.1)
lemma pointRep_mem_lifts (k : c.κ) (x : c.X0 k) : c.rr k x ∈ Lifts (Gal c.L) c.ρb :=
  Classical.choose_spec (c.lift_of_cg _ ((c.𝒜 k).cont x.1) (c.hasSameResidualTraces_point k x))

def GoodGeometricFrobenius : Set G := {g | ∃ j : c.J0, g = j.1.2.2⁻¹}

lemma goodGeometricFrobenius_subset_gal : c.GoodGeometricFrobenius ⊆ Gal c.L := by
  rintro _ ⟨j, rfl⟩; exact inv_mem (c.frob_gal j)

lemma gal_subset_closure_goodGeometricFrobenius : (Gal c.L : Set G) ⊆ closure c.GoodGeometricFrobenius :=
  c.splitDense c.F c.L c.T ∅ (closure c.GoodGeometricFrobenius) c.res.cm isClosed_closure fun w P φ hw hP _ hφ =>
    subset_closure ⟨⟨(w, P, φ), hw, hP, hφ⟩, rfl⟩

def t00 (k : c.κ) (g : G) : Module.End (OE c.E) (Fin c.dd → OE c.E) :=
  if h : ∃ j : c.J0, g = j.1.2.2⁻¹ then Matrix.toLin' (c.LocalisedHeckeMatrix₂ k (Classical.choose h)) else 0
def BaseLevelHeckeOperator (k : c.κ) (g : G) : Module.End (Ql c.l) (Fin (c.D0 k) → Ql c.l) :=
  if h : ∃ j : c.J0, g = j.1.2.2⁻¹ then Matrix.toLin' ((c.T0 k (Classical.choose h)).map (io c.E)) else 0

lemma baseChange_inclusion_injective (k : c.κ) : Function.Injective (jQ (c.j0 k)) := by
  intro w w' h
  rw [c.baseChange_inclusion_eq_mulVec, c.baseChange_inclusion_eq_mulVec] at h
  exact (TensorProduct.piScalarRight (OE c.E) (Ql c.l) (Ql c.l) (Fin c.dd)).injective
    (inj_C (c.reindexed_retraction_mul_inclusion k) (io c.E) h)

lemma range_baseChange_inclusion (k : c.κ) : LinearMap.range (jQ (c.j0 k)) = LinearMap.range (Matrix.toLin' ((c.C0' k).map (io c.E))) := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩; rw [c.baseChange_inclusion_eq_mulVec]; exact ⟨_, rfl⟩
  · rintro ⟨v, rfl⟩
    refine ⟨(TensorProduct.piScalarRight (OE c.E) (Ql c.l) (Ql c.l) (Fin c.dd)).symm v, ?_⟩
    rw [c.baseChange_inclusion_eq_mulVec, LinearEquiv.apply_symm_apply, Matrix.toLin'_apply]

lemma baseLevelPieceCoords_le_range (k : c.κ) (x : c.X0 k) : c.BaseLevelPieceCoords k x.1 ≤ LinearMap.range (jQ (c.j0 k)) := by
  intro z hz
  rw [c.range_baseChange_inclusion, ← range_idempotent_map_eq_range_factor (c.reindexed_retraction_mul_inclusion k) (c.reindexed_inclusion_mul_retraction k)]
  refine ⟨z, ?_⟩
  rw [Matrix.toLin'_apply]
  exact (c.pieces0 k).1 x.1 (c.norm_eigenvalue_sub_lt_one k x) z hz

lemma range_le_iSup_baseLevelPieceCoords (k : c.κ) : LinearMap.range (jQ (c.j0 k)) ≤ ⨆ x : c.X0 k, c.BaseLevelPieceCoords k x.1 := by
  rw [c.range_baseChange_inclusion, ← range_idempotent_map_eq_range_factor (c.reindexed_retraction_mul_inclusion k) (c.reindexed_inclusion_mul_retraction k)]
  refine (c.pieces0 k).2.trans (iSup₂_le fun x hx => ?_)
  exact le_iSup (fun x : c.X0 k => c.BaseLevelPieceCoords k x.1) ⟨x, hx⟩

end Ctx
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

namespace Ctx
variable (c : Ctx)

lemma hc0 (k : c.κ) : ∀ g ∈ c.GoodGeometricFrobenius, ∀ m, c.j0 k (c.t00 k g m) = c.BaseLevelHeckeOperator k g (c.j0 k m) := by
  rintro g hg m
  have h : ∃ j : c.J0, g = j.1.2.2⁻¹ := hg
  simp only [t00, BaseLevelHeckeOperator, dif_pos h, Matrix.toLin'_apply, j0, LinearMap.coe_mk, AddHom.coe_mk]
  have e1 : (fun i => ((c.LocalisedHeckeMatrix₂ k (Classical.choose h) *ᵥ m) i : Ql c.l)) =
      (c.LocalisedHeckeMatrix₂ k (Classical.choose h)).map (io c.E) *ᵥ fun i => (m i : Ql c.l) := by
    ext i; exact RingHom.map_mulVec (io c.E) _ m i
  rw [e1, Matrix.mulVec_mulVec, ← Matrix.map_mul, c.incl_mul_heckeMatrix, Matrix.map_mul, ← Matrix.mulVec_mulVec]

lemma heckeOperator_eq_trace_smul (k : c.κ) : ∀ g ∈ c.GoodGeometricFrobenius, ∀ x : c.X0 k, ∀ v ∈ c.BaseLevelPieceCoords k x.1,
    c.BaseLevelHeckeOperator k g v = (gen (c.rr k x) g).val.trace • v := by
  rintro g hg x v hv
  have h : ∃ j : c.J0, g = j.1.2.2⁻¹ := hg
  simp only [BaseLevelHeckeOperator, dif_pos h, Matrix.toLin'_apply]
  rw [c.mulVec_eq_smul_of_mem_baseLevelPieceCoords k x.1 v hv, μ0, rr, trace_generic_conj, ← Classical.choose_spec h]

theorem t0_ex (k : c.κ) : ∃ t : G → Module.End (OE c.E) (Fin c.dd → OE c.E), (∀ g ∈ c.GoodGeometricFrobenius, t g = c.t00 k g) ∧
      (∀ g ∈ Gal c.L, ∀ x : c.X0 k, ∀ w ∈ (c.BaseLevelPieceCoords k x.1).comap (jQ (c.j0 k)),
        (t g).baseChange (Ql c.l) w = (gen (c.rr k x) g).val.trace • w) ∧
      ∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
        t g' m - t g m = ((c.l : OE c.E) ^ n) • m' :=
  exists_extension_hecke_operators c.hmext c.res.fd c.L (c.rr k) (c.j0 k) (c.baseChange_inclusion_injective k) (fun x : c.X0 k => c.BaseLevelPieceCoords k x.1) (c.baseLevelPieceCoords_le_range k)
    (c.range_le_iSup_baseLevelPieceCoords k) (c.t00 k) (c.BaseLevelHeckeOperator k) c.GoodGeometricFrobenius c.goodGeometricFrobenius_subset_gal c.gal_subset_closure_goodGeometricFrobenius (fun x => (c.pointRep_mem_lifts k x).1) (c.hc0 k)
    (c.heckeOperator_eq_trace_smul k)

def t0 (k : c.κ) : G → Module.End (OE c.E) (Fin c.dd → OE c.E) := Classical.choose (c.t0_ex k)
lemma t0_Dn (k : c.κ) : ∀ g ∈ c.GoodGeometricFrobenius, c.t0 k g = c.t00 k g := (Classical.choose_spec (c.t0_ex k)).1
lemma t0_act (k : c.κ) : ∀ g ∈ Gal c.L, ∀ x : c.X0 k, ∀ w ∈ (c.BaseLevelPieceCoords k x.1).comap (jQ (c.j0 k)),
    (c.t0 k g).baseChange (Ql c.l) w = (gen (c.rr k x) g).val.trace • w :=
  (Classical.choose_spec (c.t0_ex k)).2.1
lemma t0_cont (k : c.κ) : ∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
    c.t0 k g' m - c.t0 k g m = ((c.l : OE c.E) ^ n) • m' :=
  (Classical.choose_spec (c.t0_ex k)).2.2

def M0 (k : c.κ) : PolarisedDeformation.HeckeModule c.E (Gal c.L) c.a (Fin c.dd → OE c.E) where
  X := c.X0 k
  fin := inferInstance
  r := c.rr k
  W x := (c.BaseLevelPieceCoords k x.1).comap (jQ (c.j0 k))
  top := iSup_comap_eq_top (c.j0 k) (c.baseChange_inclusion_injective k) (fun x : c.X0 k => c.BaseLevelPieceCoords k x.1) (c.baseLevelPieceCoords_le_range k) (c.range_le_iSup_baseLevelPieceCoords k)
  ne x := comap_ne_bot (c.j0 k) _ (c.baseLevelPieceCoords_le_range k x) (c.baseLevelPieceCoords_ne_bot k x)
  t := c.t0 k
  act := c.t0_act k

end Ctx
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

def BaseLevelRankPos (c : Ctx) : Prop := 0 < c.dd

def M0Base (c : Ctx) : Prop := ∀ k x, PolarisedDeformation.GPt c.F c.L c.T c.ρb (Fin.elim0 : Fin 0 → Ideal Zb) ((c.M0 k).r x)

def BaseLevelOccurrence (c : Ctx) : Prop := ∀ k, (∀ z, ∃ x, (c.𝒜 k).OccursAtLevel₂ ∅ 0 1 x ∧
    AutomorphyLiftingStatement.Iso (Gal c.L) (gen ((c.M0 k).r z)) (gen ((c.𝒜 k).r x))) ∧
  ∀ x, (c.𝒜 k).OccursAtLevel₂ ∅ 0 1 x → HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r x) →
    ∃ z, AutomorphyLiftingStatement.Iso (Gal c.L) (gen ((c.M0 k).r z)) (gen ((c.𝒜 k).r x))

def M0Cong (c : Ctx) : Prop := ∀ k k', ∀ g ∈ Gal c.L, ∀ m i,
  (c.M0 k).t g m i - (c.M0 k').t g m i ∈ maximalIdeal (OE c.E)

end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

def GalQ : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L] (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (q N : ℕ) (Q : PolarisedDeformation.TaylorWilesData₂ E q), PolarisedDeformation.Res F L T E ρb → Q.Ok F L T ρb N →
  (∀ i, ∃ w : Pl L, Ov w (Q.P i) ∧ Gd F T w ∧ IsFrob L (Q.P i) (Q.φ i) ∧
    l ^ (N + 2) ∣ Ideal.absNorm w.asIdeal - 1 ∧
    ∀ j, j ≠ i → ∀ w' : Pl L, Ov w' (Q.P j) → Apart F w w') ∧
  ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (∀ i, ¬ Same F (Q.P i) P) → loc F P ≤ Gal L →
    ∃ w : Pl L, Ov w P ∧ Gd F T w ∧ ∀ i, ∀ w' : Pl L, Ov w' (Q.P i) → Apart F w w'

end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

def blk (a m : ℕ) : ℕ := if m = a then 0 else 1

structure TaylorWilesLevelData₃ (c : Ctx) : Type where
  q : ℕ
  N : ℕ
  Q : PolarisedDeformation.TaylorWilesData₂ c.E q
  ok : Q.Ok c.F c.L c.T c.ρb N
  galQ : GalQ
  hN : c.a ≤ c.l ^ N

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

lemma w_ex (i : Fin d.q) : ∃ w : Pl c.L, Ov w (d.Q.P i) ∧ Gd c.F c.T w ∧ IsFrob c.L (d.Q.P i) (d.Q.φ i) ∧
    c.l ^ (d.N + 2) ∣ Ideal.absNorm w.asIdeal - 1 ∧ ∀ j, j ≠ i → ∀ w' : Pl c.L, Ov w' (d.Q.P j) → Apart c.F w w' :=
  (d.galQ c.l c.a c.E c.F c.L c.T c.ρb d.q d.N d.Q c.res d.ok).1 i

def w (i : Fin d.q) : Pl c.L := Classical.choose (d.w_ex i)
lemma taylorWilesPlace_liesOver (i : Fin d.q) : Ov (d.w i) (d.Q.P i) := (Classical.choose_spec (d.w_ex i)).1
lemma taylorWilesPlace_good (i : Fin d.q) : Gd c.F c.T (d.w i) := (Classical.choose_spec (d.w_ex i)).2.1
lemma w_frob (i : Fin d.q) : IsFrob c.L (d.Q.P i) (d.Q.φ i) := (Classical.choose_spec (d.w_ex i)).2.2.1
lemma w_norm (i : Fin d.q) : c.l ^ (d.N + 2) ∣ Ideal.absNorm (d.w i).asIdeal - 1 :=
  (Classical.choose_spec (d.w_ex i)).2.2.2.1
lemma w_apart (i j : Fin d.q) (h : j ≠ i) : Apart c.F (d.w i) (d.w j) :=
  (Classical.choose_spec (d.w_ex i)).2.2.2.2 j h _ (d.taylorWilesPlace_liesOver j)

def TaylorWilesPlaces₄ : Finset (Pl c.L) := Finset.univ.image d.w

def β (i : Fin d.q) : Multiset (kl c.l) := (c.ρb (d.Q.φ i)⁻¹).val.charpoly.roots
def αb (i : Fin d.q) : kl c.l := (rs c.E (d.Q.α i))⁻¹
def n (i : Fin d.q) : ℕ := (d.β i).count (d.αb i)

def idx (v : Pl c.L) (h : ∃ i, d.w i = v) : Fin d.q := Classical.choose h
lemma w_idx (v : Pl c.L) (h : ∃ i, d.w i = v) : d.w (d.idx v h) = v := Classical.choose_spec h


def bQ (v : Pl c.L) : Fin c.a → ℕ :=
  if h : ∃ i, d.w i = v then (if d.n (d.idx v h) = c.a then 0 else b2 c.a (d.n (d.idx v h))) else 0

def ℓ (v : Pl c.L) : Fv v → ZMod (c.l ^ d.N) :=
  if h : c.l ^ d.N ∣ Ideal.absNorm v.asIdeal - 1 then
    Classical.choose (c.tameLog c.L v (c.l ^ d.N) (pow_pos (Fact.out : c.l.Prime).pos _) h) else 0

def χA (v : Pl c.L) (j : Fin c.a) (y : Fv v) : PolarisedDeformation.DiamondGroupRing c.E d.q d.N :=
  if h : ∃ i, d.w i = v then
    (if j.val = blk c.a (d.n (d.idx v h)) then AddMonoidAlgebra.single (Pi.single (d.idx v h) (d.ℓ v y)) 1 else 1)
  else 1

def ϖ (v : Pl c.L) : (Fv v)ˣ :=
  if h : ∃ i, d.w i = v then
    (if h2 : rc v (d.Q.P (d.idx v h)) (d.Q.φ (d.idx v h))⁻¹ ≠ 0 then Units.mk0 _ h2 else c.unif v)
  else c.unif v

def TaylorWilesPlaceHypotheses (i : Fin d.q) : Prop :=
  Finite (rs c.E).range ∧ (∀ b ∈ d.β i, b ∈ (rs c.E).range) ∧ d.αb i ∈ (rs c.E).range ∧
    (d.β i).card = c.a ∧ (d.β i).count (d.αb i) = d.n i ∧ 2 ^ c.a < Nat.card (rs c.E).range

def cc (i : Fin d.q) : ℕ → kl c.l :=
  if h : d.TaylorWilesPlaceHypotheses i then Classical.choose (c.hyp (kl c.l) (rs c.E).range c.a (d.n i) (d.β i) (d.αb i) h.1 h.2.1
    h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2) else 0

def lft (z : kl c.l) : OE c.E := if h : z ∈ (rs c.E).range then Classical.choose h else 0

def ct (i : Fin d.q) (j : ℕ) : OE c.E := lft (d.cc i j)
def αt (i : Fin d.q) : OE c.E := lft (d.αb i)
def xv (i : Fin d.q) : OE c.E :=
  ∑ j ∈ Finset.range (d.n i + 1), d.ct i j * (Multiset.replicate (d.n i) (d.αt i)).esymm j

def Vop (A' : Type) [CommRing A'] (ψ' : OE c.E →+* A') (χ' : ∀ v : Pl c.L, Fin c.a → Fv v → A') (i : Fin d.q) :
    Module.End A' (c.Γ → c.ι → A') :=
  ∑ j ∈ Finset.range (d.n i + 1), ψ' (d.ct i j) •
    hkR (c.D.tr (d.w i) A' c.ι) (Par (d.w i) (d.bQ (d.w i))) (Par (d.w i) (d.bQ (d.w i)))
      (chB (d.w i) (d.bQ (d.w i)) (χ' (d.w i))) (diagonalPowerOnSet (d.ϖ (d.w i)) (lastIndices c.a j))

def JT : Type := {j : c.J0 // ∀ w' ∈ d.TaylorWilesPlaces₄, Apart c.F j.1.1 w'}

def OpQ (A' : Type) [CommRing A'] (ψ' : OE c.E →+* A') (χ' : ∀ v : Pl c.L, Fin c.a → Fv v → A') :
    d.JT ⊕ Fin d.q → Module.End A' (c.Γ → c.ι → A')
  | .inl j => c.Tw A' j.1.1.1
  | .inr i => d.Vop A' ψ' χ' i
def aQ : d.JT ⊕ Fin d.q → OE c.E
  | .inl j => c.a0 j.1
  | .inr i => d.xv i

def TaylorWilesLevelForms (k : c.κ) (A' : Type) [CommRing A'] (ψ' : OE c.E →+* A') (χ' : ∀ v : Pl c.L, Fin c.a → Fv v → A') :
    Submodule A' (c.Γ → c.ι → A') :=
  c.D.S c.Δ (fun g => (c.τ k g).map ψ') d.TaylorWilesPlaces₄ d.bQ χ'

abbrev alg : OE c.E →+* PolarisedDeformation.DiamondGroupRing c.E d.q d.N := algebraMap (OE c.E) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

def groupRingResidueMap : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* kl c.l := (rs c.E).comp (PolarisedDeformation.aug c.E d.q d.N).toRingHom

def TrQ (A' : Type) [CommRing A'] : Module.End A' (c.Γ → c.ι → A') :=
  ((List.finRange d.q).map fun i =>
    hkR (c.D.tr (d.w i) A' c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1).prod

def LQk (k : c.κ) : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  d.TaylorWilesLevelForms k (kl c.l) (rs c.E) 1 ⊓ ⨅ j, (d.OpQ (kl c.l) (rs c.E) 1 j).maxGenEigenspace (rs c.E (d.aQ j))
def L0k (k : c.κ) : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  AlgebraicForms₃ c.Δ c.U (fun g => (c.τ k g).map (rs c.E)) ⊓
    ⨅ j : d.JT, (c.Tw (kl c.l) j.1.1.1).maxGenEigenspace (rs c.E (c.a0 j.1))

def TraceMapBijective (c : Ctx) (d : TaylorWilesLevelData₃ c) : Prop := ∀ k, Set.BijOn (d.TrQ (kl c.l)) (d.LQk k) (d.L0k k)

def TaylorWilesLevelLattice (c : Ctx) (d : TaylorWilesLevelData₃ c) : Prop :=
  ∃ (DA : c.κ → ℕ) (bA : ∀ k, Fin (DA k) → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
    (eQ : ∀ k, Matrix (Fin (DA k)) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (CQ : ∀ k, Matrix (Fin (DA k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (RQ : ∀ k, Matrix (Fin c.dd) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)),
  (∀ k (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'),
    LinearIndependent A' (fun i => pf φ (bA k i)) ∧
    Submodule.span A' (Set.range fun i => pf φ (bA k i)) = d.TaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))) ∧
  (∀ k, RQ k * CQ k = 1 ∧ CQ k * RQ k = eQ k ∧ eQ k * eQ k = eQ k ∧
    eQ k ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (bA k) (d.OpQ _ d.alg d.χA j))) ∧
  (∀ k (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
    Loc (maximalIdeal A') (d.OpQ A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) (fun j => φ (d.alg (d.aQ j)))
      (d.TaylorWilesLevelForms k A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) =
      ↑(Submodule.map (cb fun i => pf φ (bA k i)) (LinearMap.range (Matrix.toLin' ((CQ k).map φ))))) ∧
  (∀ k (j : d.JT), (RQ k * mat (bA k) (c.Tw _ j.1.1.1) * CQ k).map (PolarisedDeformation.aug c.E d.q d.N) = c.LocalisedHeckeMatrix₂ k j.1) ∧
  ∀ k k' (j : d.JT) r s, (RQ k * mat (bA k) (c.Tw _ j.1.1.1) * CQ k) r s -
    (RQ k' * mat (bA k') (c.Tw _ j.1.1.1) * CQ k') r s ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)

def TaylorWilesConditionAtDatum (c : Ctx) (d : TaylorWilesLevelData₃ c) : Prop :=
  ∃ (M : c.κ → PolarisedDeformation.HeckeModule c.E (Gal c.L) c.a (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (τ : Fin d.q → G),
    (∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L) ∧
    (∀ k x, PolarisedDeformation.GPt c.F c.L c.T c.ρb d.Q.P ((M k).r x) ∧ (∀ P ∈ c.T, c.S k P ((M k).r x)) ∧ ∀ i, ∃ cst,
      PolarisedDeformation.IsTaylorWilesConditionIntegral c.L (d.Q.P i) (d.Q.φ i) (d.Q.α i : Ql c.l) ((M k).r x) (τ i) cst ∧
      ∀ w ∈ (M k).W x, (PolarisedDeformation.diamondGenerator c.E d.q d.N c.dd i).baseChange (Ql c.l) w = cst • w) ∧
    (∀ k, ∀ g ∈ Gal c.L, ∀ m, (fun j => PolarisedDeformation.aug c.E d.q d.N ((M k).t g m j)) =
      (c.M0 k).t g fun j => PolarisedDeformation.aug c.E d.q d.N (m j)) ∧
    ∀ k k', ∀ g ∈ Gal c.L, ∀ m j, (M k).t g m j - (M k').t g m j ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)

def HeckeModulesFromLattice (c : Ctx) (d : TaylorWilesLevelData₃ c) : Prop := TaylorWilesLevelLattice c d → TaylorWilesConditionAtDatum c d

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

namespace Ctx
variable (c : Ctx)

lemma occurs_empty_iff_piece_ne_bot (k : c.κ) (x : (c.𝒜 k).X) : (c.𝒜 k).OccursAtLevel₂ ∅ 0 1 x ↔ c.P0 k x ≠ ⊥ := Iff.rfl

lemma baseLevelPieceCoords_ne_bot_iff (k : c.κ) (x : (c.𝒜 k).X) : c.BaseLevelPieceCoords k x ≠ ⊥ ↔ c.P0 k x ≠ ⊥ := by
  rw [Submodule.ne_bot_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨z, hz, h0⟩
    exact ⟨_, hz, fun h => h0 (c.baseLevelCombination_injective k (by rw [h, map_zero]))⟩
  · rintro ⟨f, hf, h0⟩
    obtain ⟨z, rfl⟩ := c.P0_le k x hf
    exact ⟨z, hf, fun h => h0 (by rw [h, map_zero])⟩

lemma close_of_cg (k : c.κ) (x : (c.𝒜 k).X) (h : HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r x)) (j : c.J0) :
    ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1 := by
  have h1 := h _ (inv_mem (c.frob_gal j))
  rw [← c.a0_spec j, ReducedTraces.trace_red] at h1
  rw [μ0, ReducedTraces.trace_gen]
  exact (ReducedTraces.res_eq_iff _ ⟨(c.a0 j : Ql c.l), (c.a0 j).2.2⟩).1 h1

lemma t0_cong_Dn (k k' : c.κ) (g : G) (hg : g ∈ c.GoodGeometricFrobenius) (m : Fin c.dd → OE c.E) (i : Fin c.dd) :
    c.t0 k g m i - c.t0 k' g m i ∈ maximalIdeal (OE c.E) := by
  have h : ∃ j : c.J0, g = j.1.2.2⁻¹ := hg
  rw [c.t0_Dn k g hg, c.t0_Dn k' g hg]
  simp only [t00, dif_pos h, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun n _ => ?_
  rw [← sub_mul]
  refine Ideal.mul_mem_right _ _ ?_
  have e := congr_fun (congr_fun (c.Mt_map_rE_eq k k' (Classical.choose h)) i) n
  simp only [Matrix.map_apply] at e
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
  exact e

end Ctx

theorem baseLevelRankPos₂ (c : Ctx) : BaseLevelRankPos c := by
  obtain ⟨k, x, ho, hcg⟩ := c.ex
  obtain ⟨z, hz, h0⟩ := (Submodule.ne_bot_iff _).1 ((c.baseLevelPieceCoords_ne_bot_iff k x).2 ho)
  have hfix := (c.pieces0 k).1 x (c.close_of_cg k x hcg) z hz
  show 0 < c.dd
  rw [← c.d0_eq k]
  by_contra hd
  have hd0 : c.d0 k = 0 := by omega
  have : IsEmpty (Fin (c.d0 k)) := by rw [hd0]; infer_instance
  have he : c.e0 k = 0 := by
    rw [← c.inclusion_mul_retraction k]; ext i j; simp [Matrix.mul_apply]
  rw [he] at hfix
  apply h0
  rw [← hfix]
  ext i
  simp [Matrix.mulVec, dotProduct]

theorem m0Cong (c : Ctx) : M0Cong c := by
  intro k k' g hg m i
  show c.t0 k g m i - c.t0 k' g m i ∈ _
  obtain ⟨U, hU, h1⟩ := c.t0_cont k g hg 1
  obtain ⟨U', hU', h2⟩ := c.t0_cont k' g hg 1
  obtain ⟨g', ⟨hgU, hgU'⟩, hgD⟩ :=
    mem_closure_iff_nhds.1 (c.gal_subset_closure_goodGeometricFrobenius hg) (U ∩ U') (Filter.inter_mem hU hU')
  obtain ⟨m1, e1⟩ := h1 g' hgU (c.goodGeometricFrobenius_subset_gal hgD) m
  obtain ⟨m2, e2⟩ := h2 g' hgU' (c.goodGeometricFrobenius_subset_gal hgD) m
  have hl : (c.l : OE c.E) ∈ maximalIdeal (OE c.E) := by
    rw [mem_maximalIdeal, mem_nonunits_iff, unit_iff, not_not]
    exact norm_natCast_coefficientRing_lt_one
  have f1 := congr_fun e1 i
  have f2 := congr_fun e2 i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_one] at f1 f2
  have key : c.t0 k g m i - c.t0 k' g m i =
      (c.t0 k g' m i - c.t0 k' g' m i) - c.l * m1 i + c.l * m2 i := by
    rw [← f1, ← f2]; ring
  rw [key]
  exact add_mem (sub_mem (c.t0_cong_Dn k k' g' hgD m i) (Ideal.mul_mem_right _ _ hl))
    (Ideal.mul_mem_right _ _ hl)

end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

def groupRingFactorGenerator (i : Fin d.q) : PolarisedDeformation.DiamondGroupRing c.E d.q d.N := AddMonoidAlgebra.single (Pi.single i 1) 1

def TaylorWilesForPiece (c : Ctx) (d : TaylorWilesLevelData₃ c) : Prop := ∀ (τ : Fin d.q → G),
  (∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) (τ i)) = 1) →
  ∀ k (x : (c.𝒜 k).X) (ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l) (f : c.Γ → c.ι → Ql c.l), ψ.comp d.alg = io c.E → f ≠ 0 →
  f ∈ (c.𝒜 k).V x ⊓ d.TaylorWilesLevelForms k (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) →
  (∀ j : d.JT, ‖(gen ((c.𝒜 k).r x) j.1.1.2.2⁻¹).val.trace - (c.a0 j.1 : Ql c.l)‖ < 1) →
  (∀ i, ∃ μ : Ql c.l, ‖μ - (d.xv i : Ql c.l)‖ < 1 ∧
    ∃ n : ℕ, ((d.Vop (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) i - μ • 1) ^ n) f = 0) →
  ∀ σ ∈ Lifts (Gal c.L) c.ρb, AutomorphyLiftingStatement.Iso (Gal c.L) (gen σ) (gen ((c.𝒜 k).r x)) →
  ∀ i, PolarisedDeformation.IsTaylorWilesConditionIntegral c.L (d.Q.P i) (d.Q.φ i) (d.Q.α i : Ql c.l) σ (τ i) (ψ (d.groupRingFactorGenerator i))

def TauEx (c : Ctx) (d : TaylorWilesLevelData₃ c) : Prop :=
  ∃ τ : Fin d.q → G, ∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) (τ i)) = 1

def TaylorWilesForPieceCases (c : Ctx) (d : TaylorWilesLevelData₃ c) (triv : Bool) : Prop := ∀ (τ : Fin d.q → G),
  (∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) (τ i)) = 1) →
  ∀ k (x : (c.𝒜 k).X) (ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l) (f : c.Γ → c.ι → Ql c.l), ψ.comp d.alg = io c.E → f ≠ 0 →
  f ∈ (c.𝒜 k).V x ⊓ d.TaylorWilesLevelForms k (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) →
  (∀ j : d.JT, ‖(gen ((c.𝒜 k).r x) j.1.1.2.2⁻¹).val.trace - (c.a0 j.1 : Ql c.l)‖ < 1) →
  (∀ i, ∃ μ : Ql c.l, ‖μ - (d.xv i : Ql c.l)‖ < 1 ∧
    ∃ n : ℕ, ((d.Vop (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) i - μ • 1) ^ n) f = 0) →
  ∀ σ ∈ Lifts (Gal c.L) c.ρb, AutomorphyLiftingStatement.Iso (Gal c.L) (gen σ) (gen ((c.𝒜 k).r x)) →
  ∀ i, (ψ (d.groupRingFactorGenerator i) = 1 ↔ triv = true) →
    PolarisedDeformation.IsTaylorWilesConditionIntegral c.L (d.Q.P i) (d.Q.φ i) (d.Q.α i : Ql c.l) σ (τ i) (ψ (d.groupRingFactorGenerator i))

def TaylorWilesResidualStep (c : Ctx) (d : TaylorWilesLevelData₃ c) : Prop := ∀ k i, ∀ y ∈ d.LQk k,
  (∀ s ∈ lastIndices c.a (d.n i), ∃ M : ℕ,
    ((hkR (c.D.tr (d.w i) (kl c.l) c.ι) (IwahoriSubgroup₃ (d.w i) c.a) (IwahoriSubgroup₃ (d.w i) c.a) 1 (diagonalPowerOnSet (d.ϖ (d.w i)) {s}) -
      d.αb i • 1) ^ M) y = 0) ∧
  (hkR (c.D.tr (d.w i) (kl c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1 y = 0 → y = 0)

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
variable {l : ℕ} [Fact l.Prime]

lemma pow_mem_G {K M : Type} [Field K] [AddCommGroup M] [Module K M] (G : Submodule K M) (B : Module.End K M)
    (hB : ∀ w ∈ G, B w ∈ G) : ∀ k, ∀ w ∈ G, (B ^ k) w ∈ G := fun k => by
  induction k with
  | zero => intro w hw; simpa using hw
  | succ k ih => intro w hw; rw [pow_succ', Module.End.mul_apply]; exact hB _ (ih w hw)

lemma pow_kill {K M : Type} [Field K] [AddCommGroup M] [Module K M] (G : Submodule K M) (A : Module.End K M)
    {m : ℕ} (hm : ∀ w ∈ G, (A ^ m) w = 0) {k : ℕ} (hk : m ≤ k) : ∀ w ∈ G, (A ^ k) w = 0 := by
  intro w hw
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, pow_add, Module.End.mul_apply, hm w hw, map_zero]

lemma nil_add {K M : Type} [Field K] [AddCommGroup M] [Module K M] (G : Submodule K M) (A B : Module.End K M)
    (hc : Commute A B) (hB : ∀ w ∈ G, B w ∈ G) {m n : ℕ}
    (hm : ∀ w ∈ G, (A ^ m) w = 0) (hn : ∀ w ∈ G, (B ^ n) w = 0) : ∀ w ∈ G, ((A + B) ^ (m + n)) w = 0 := by
  intro w hw
  rw [hc.add_pow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, Module.End.mul_apply]
  by_cases h : k < m
  · rw [pow_kill G B hn (by omega) w hw, map_zero, nsmul_zero]
  · rw [pow_kill G A hm (by omega) _ (pow_mem_G G B hB _ w hw), nsmul_zero]

abbrev IntegralMatrixOperator {E : Cf l} {D : ℕ} (x : Matrix (Fin D) (Fin D) (OE E)) : Module.End (Ql l) (Fin D → Ql l) :=
  Matrix.toLin' (x.map (io E))

lemma Xo_map_mul {E : Cf l} {D : ℕ} (x y : Matrix (Fin D) (Fin D) (OE E)) : IntegralMatrixOperator (x * y) = IntegralMatrixOperator x * IntegralMatrixOperator y := by
  unfold IntegralMatrixOperator; rw [Matrix.map_mul, Matrix.toLin'_mul]; rfl

lemma commute_Xo_of_commute {E : Cf l} {D : ℕ} {x y : Matrix (Fin D) (Fin D) (OE E)} (h : Commute x y) :
    Commute (IntegralMatrixOperator x) (IntegralMatrixOperator y) := by
  unfold Commute SemiconjBy; rw [← Xo_map_mul, ← Xo_map_mul, h.eq]

lemma adjoin_nil {E : Cf l} {D : ℕ} {J : Type} (T : J → Matrix (Fin D) (Fin D) (OE E))
    (hT : ∀ i j, Commute (T i) (T j)) (μ : J → Ql l) (G : Submodule (Ql l) (Fin D → Ql l))
    (hG : ∀ j, ∀ w ∈ G, IntegralMatrixOperator (T j) w ∈ G)
    (hnil : ∀ j, ∃ n : ℕ, ∀ w ∈ G, ((IntegralMatrixOperator (T j) - μ j • 1) ^ n) w = 0) :
    ∀ x ∈ Algebra.adjoin (OE E) (Set.range T), (∀ w ∈ G, IntegralMatrixOperator x w ∈ G) ∧
      ∃ s : Ql l, ∃ n : ℕ, ∀ w ∈ G, ((IntegralMatrixOperator x - s • 1) ^ n) w = 0 := by
  have cT : ∀ x ∈ Algebra.adjoin (OE E) (Set.range T), ∀ j, Commute x (T j) := fun x hx j =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx (by rintro _ ⟨i, rfl⟩; exact hT j i)).symm
  have cxy : ∀ x ∈ Algebra.adjoin (OE E) (Set.range T), ∀ y ∈ Algebra.adjoin (OE E) (Set.range T),
      Commute x y := fun x hx y hy =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy (by rintro _ ⟨i, rfl⟩; exact cT x hx i)
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x h => obtain ⟨j, rfl⟩ := h; exact ⟨hG j, μ j, hnil j⟩
  | algebraMap o =>
    have hX : IntegralMatrixOperator (algebraMap (OE E) (Matrix (Fin D) (Fin D) (OE E)) o) = (o : Ql l) • 1 := by
      ext v i; simp [IntegralMatrixOperator, Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
    refine ⟨fun w hw => by rw [hX]; exact G.smul_mem _ hw, (o : Ql l), 1, fun w _ => by simp [hX]⟩
  | add x y hx' hy' hx hy =>
    obtain ⟨sx, s, m, hm⟩ := hx
    obtain ⟨sy, t, n, hn⟩ := hy
    have hX : IntegralMatrixOperator (x + y) = IntegralMatrixOperator x + IntegralMatrixOperator y := by simp [IntegralMatrixOperator, Matrix.map_add]
    refine ⟨fun w hw => by rw [hX]; exact G.add_mem (sx w hw) (sy w hw), s + t, m + n, ?_⟩
    have e : IntegralMatrixOperator (x + y) - (s + t) • 1 = (IntegralMatrixOperator x - s • 1) + (IntegralMatrixOperator y - t • 1) := by rw [hX, add_smul]; abel
    rw [e]
    refine nil_add G _ _ ?_ (fun w hw => G.sub_mem (sy w hw) (G.smul_mem _ hw)) hm hn
    exact ((commute_Xo_of_commute (cxy x hx' y hy')).sub_right (Commute.smul_right (Commute.one_right _) _)).sub_left
      (Commute.smul_left (Commute.one_left _) _)
  | mul x y hx' hy' hx hy =>
    obtain ⟨sx, s, m, hm⟩ := hx
    obtain ⟨sy, t, n, hn⟩ := hy
    have c := commute_Xo_of_commute (cxy x hx' y hy')
    refine ⟨fun w hw => by rw [Xo_map_mul, Module.End.mul_apply]; exact sx _ (sy w hw), s * t, m + n, ?_⟩
    have e : IntegralMatrixOperator (x * y) - (s * t) • 1 = (IntegralMatrixOperator x - s • 1) * IntegralMatrixOperator y + s • (IntegralMatrixOperator y - t • 1) := by
      rw [Xo_map_mul, sub_mul, smul_sub, mul_smul, smul_mul_assoc, one_mul]; abel
    rw [e]
    have cA : Commute (IntegralMatrixOperator x - s • 1) (IntegralMatrixOperator y) := c.sub_left (Commute.smul_left (Commute.one_left _) _)
    refine nil_add G _ _ ?_ (fun w hw => G.smul_mem _ (G.sub_mem (sy w hw) (G.smul_mem _ hw))) ?_ ?_
    · have cAB : Commute (IntegralMatrixOperator x - s • 1) (IntegralMatrixOperator y - t • 1) := cA.sub_right (Commute.smul_right (Commute.one_right _) _)
      have cYB : Commute (IntegralMatrixOperator y) (IntegralMatrixOperator y - t • 1) := (Commute.refl _).sub_right (Commute.smul_right (Commute.one_right _) _)
      exact (cAB.mul_left cYB).smul_right s
    · intro w hw
      rw [cA.mul_pow, Module.End.mul_apply]
      exact hm _ (pow_mem_G G _ sy m w hw)
    · intro w hw
      rw [smul_pow, LinearMap.smul_apply, hn w hw, smul_zero]

lemma idem_pow {R : Type} [Ring R] (P : R) (h : P * P = P) : ∀ k : ℕ, (P - 1) ^ (k + 1) = (-1) ^ k * (P - 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, mul_assoc, show (P - 1) * (P - 1) = -(P - 1) by
      simp only [sub_mul, mul_sub, h, mul_one, one_mul]; abel, pow_succ]
    noncomm_ring

lemma eig_pow {K M : Type} [Field K] [AddCommGroup M] [Module K M] (X : Module.End K M) (v : M) (c μ : K)
    (h : X v = c • v) : ∀ n : ℕ, ((X - μ • 1) ^ n) v = (c - μ) ^ n • v := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply, h, LinearMap.smul_apply,
      Module.End.one_apply, ← sub_smul, smul_smul, pow_succ', mul_comm]

theorem eig_idem_gen (E : Cf l) (fd : FiniteDimensional ℚ_[l] E) {D : ℕ} {J : Type}
    (T : J → Matrix (Fin D) (Fin D) (OE E)) (hT : ∀ i j, Commute (T i) (T j)) (a : J → OE E)
    (e : Matrix (Fin D) (Fin D) (OE E)) (he : e ∈ Algebra.adjoin (OE E) (Set.range T)) (hee : e * e = e)
    (hL : ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE E →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (fun j => Matrix.toLin' ((T j).map φ)) (fun j => φ (a j)) ⊤ =
        LinearMap.range (Matrix.toLin' (e.map φ)))
    (v : Fin D → Ql l) (hv0 : v ≠ 0) (μ : J → Ql l) (hv : ∀ j, ∃ n : ℕ, ((IntegralMatrixOperator (T j) - μ j • 1) ^ n) v = 0)
    (hcl : ∀ j, ‖μ j - a j‖ < 1) : e.map (io E) *ᵥ v = v := by
  set G : Submodule (Ql l) (Fin D → Ql l) := ⨅ j, (IntegralMatrixOperator (T j)).maxGenEigenspace (μ j) with hGdef
  have hvG : v ∈ G := Submodule.mem_iInf _ |>.2 fun j => (Module.End.mem_maxGenEigenspace _ _ _).2 (hv j)
  have hG : ∀ j, ∀ w ∈ G, IntegralMatrixOperator (T j) w ∈ G := fun j w hw => (Submodule.mem_iInf _).2 fun i =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (commute_Xo_of_commute (hT i j)) (μ i) ((Submodule.mem_iInf _).1 hw i)
  have hnil : ∀ j, ∃ n : ℕ, ∀ w ∈ G, ((IntegralMatrixOperator (T j) - μ j • 1) ^ n) w = 0 := fun j =>
    ⟨(IntegralMatrixOperator (T j)).maxGenEigenspaceIndex (μ j), fun w hw => by
      have := (Submodule.mem_iInf _).1 hw j
      rw [Module.End.maxGenEigenspace_eq, Module.End.mem_genEigenspace_nat] at this
      exact this⟩
  have : Nontrivial G := ⟨⟨⟨v, hvG⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨v0, hv0ne, hv0e⟩ := CommonEigenvectors.common_eig (fun j => (IntegralMatrixOperator (T j)).restrict (hG j)) fun i j => by
    ext w : 1; exact Subtype.ext (LinearMap.congr_fun (commute_Xo_of_commute (hT i j)).eq w.1)
  have hv0' : (v0 : Fin D → Ql l) ≠ 0 := fun h => hv0ne (Subtype.ext h)
  have hv0μ : ∀ j, (T j).map (io E) *ᵥ (v0 : Fin D → Ql l) = μ j • (v0 : Fin D → Ql l) := by
    intro j
    obtain ⟨cj, hcj⟩ := hv0e j
    have hX : IntegralMatrixOperator (T j) v0 = cj • (v0 : Fin D → Ql l) := congrArg Subtype.val hcj
    obtain ⟨n, hn⟩ := hnil j
    have := hn v0 v0.2
    rw [eig_pow _ _ cj (μ j) hX] at this
    have hc : cj = μ j := by
      rcases smul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 (pow_eq_zero_iff'.1 h).1
      · exact absurd h hv0'
    rw [← hc]; exact hX
  have e0 := (eig_idem E fd T a e he hee hL v0 hv0' μ hv0μ).1 hcl
  obtain ⟨-, s, n, hn⟩ := adjoin_nil T hT μ G hG hnil e he
  have hs : s = 1 := by
    have := hn v0 v0.2
    rw [eig_pow _ _ 1 s (by rw [one_smul]; exact e0)] at this
    rcases smul_eq_zero.1 this with h | h
    · exact (sub_eq_zero.1 (pow_eq_zero_iff'.1 h).1).symm
    · exact absurd h hv0'
  subst hs
  have hn' := hn v hvG
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp at hn'; exact absurd hn' hv0
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hpos
    have hidem : IntegralMatrixOperator e * IntegralMatrixOperator e = IntegralMatrixOperator e := by rw [← Xo_map_mul, hee]
    rw [zero_add, one_smul, idem_pow _ hidem, Module.End.mul_apply] at hn'
    have : (IntegralMatrixOperator e - 1) v = 0 := by
      have h1 : ((-1 : Module.End (Ql l) (Fin D → Ql l)) ^ k) ((IntegralMatrixOperator e - 1) v) = 0 := hn'
      have h2 : ((-1 : Module.End (Ql l) (Fin D → Ql l)) ^ k) * ((-1) ^ k) = 1 := by
        rw [← pow_add]; exact Even.neg_one_pow (α := Module.End (Ql l) (Fin D → Ql l)) ⟨k, rfl⟩
      have := congrArg ((-1 : Module.End (Ql l) (Fin D → Ql l)) ^ k) h1
      rw [← Module.End.mul_apply, h2, map_zero] at this
      simpa using this
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at this
    simpa [IntegralMatrixOperator, Matrix.toLin'_apply] using this

end
end TameTaylorWilesSystems.TaylorWilesLevels
end
