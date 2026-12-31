import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.CompletedGroupRing
open Matrix

variable {ℓ : ℕ} [Fact ℓ.Prime] {G H : Type} [Group G] [TopologicalSpace G] [Group H]
  [TopologicalSpace H]

@[ext] theorem ext {a b : CompletedGroupRing ℓ G} (h : ∀ N, component ℓ N a = component ℓ N b) :
    a = b := Subtype.ext (funext h)

theorem mapDomain_component (a : CompletedGroupRing ℓ G) {M N : OpenNormalSubgroup G} (h : M ≤ N) :
    MonoidAlgebra.mapDomain (QuotientGroup.map M.toSubgroup N.toSubgroup (.id G) h)
      (component ℓ M a) = component ℓ N a := a.2 M N h

@[simp] theorem component_of (N : OpenNormalSubgroup G) (g : G) :
    component ℓ N (of ℓ g) = MonoidAlgebra.single (g : G ⧸ N.toSubgroup) 1 := rfl

theorem component_map (f : G →* H) (hf : Continuous f) (N : OpenNormalSubgroup H)
    (a : CompletedGroupRing ℓ G) : component ℓ N (map ℓ f hf a) = MonoidAlgebra.mapDomain
      (QuotientGroup.map (preimage f hf N).toSubgroup N.toSubgroup f le_rfl)
      (component ℓ (preimage f hf N) a) := rfl

@[simp] theorem map_of (f : G →* H) (hf : Continuous f) (g : G) :
    map ℓ f hf (of ℓ g) = of ℓ (f g) := ext fun _ => MonoidAlgebra.mapDomain_single

@[simp] theorem map_const_smul (f : G →* H) (hf : Continuous f) (c : ℤ_[ℓ])
    (a : CompletedGroupRing ℓ G) : map ℓ f hf (c • a) = c • map ℓ f hf a := ext fun N =>
  map_smul ((MonoidAlgebra.mapDomainAlgHom ℤ_[ℓ] ℤ_[ℓ]
    (QuotientGroup.map (preimage f hf N).toSubgroup N.toSubgroup f le_rfl)).comp
      (component ℓ (preimage f hf N))) c a

variable (ℓ) in
def lift {A : Type} [Ring A] [Algebra ℤ_[ℓ] A] (N : OpenNormalSubgroup G) (r : G →* A)
    (h : N.toSubgroup ≤ r.ker) : CompletedGroupRing ℓ G →ₐ[ℤ_[ℓ]] A :=
  (MonoidAlgebra.lift ℤ_[ℓ] A _ (QuotientGroup.lift N.toSubgroup r h)).comp (component ℓ N)

@[simp] theorem lift_of {A : Type} [Ring A] [Algebra ℤ_[ℓ] A] (N : OpenNormalSubgroup G) (r : G →* A)
    (h : N.toSubgroup ≤ r.ker) (g : G) : lift ℓ N r h (of ℓ g) = r g := by
  simp [lift]

variable (G) in
def permutationMatrix (S k : Type) [Fintype S] [DecidableEq S] [MulAction G S] [Semiring k] :
    G →* Matrix S S k where
  toFun g := .of fun x y => if g • y = x then 1 else 0
  map_one' := by ext x y; simp [one_apply, eq_comm]
  map_mul' g h := by ext x y; simp [mul_apply, mul_smul]

variable [IsTopologicalGroup G] [CompactSpace G] (R : OpenSubgroup G)

theorem core_smul {g : G} (h : g ∈ (core R).toSubgroup) (y : G ⧸ R.toSubgroup) : g • y = y :=
  Equiv.congr_fun (R.toSubgroup.normalCore_eq_ker.le h) y

variable (ℓ) [Fintype (G ⧸ R.toSubgroup)] [DecidableEq (G ⧸ R.toSubgroup)]

def permutationHom :
    CompletedGroupRing ℓ G →ₐ[ℤ_[ℓ]] Matrix (G ⧸ R.toSubgroup) (G ⧸ R.toSubgroup) ℚ_[ℓ] :=
  lift ℓ (core R) (permutationMatrix G _ _) fun g h => by
    rw [MonoidHom.mem_ker]
    ext x y
    simp [permutationMatrix, core_smul R h, one_apply, eq_comm]

theorem coe_permutationHom : ⇑(permutationHom ℓ R) = permutation ℓ R := by
  ext a x y
  simp only [permutationHom, lift, AlgHom.comp_apply, MonoidAlgebra.lift_apply, permutation,
    Finsupp.sum, Matrix.sum_apply, of_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  generalize (component ℓ (core R) a).coeff g = c
  conv_lhs => rw [← QuotientGroup.out_eq' g, QuotientGroup.lift_mk]
  by_cases h : g.out • y = x <;> simp [permutationMatrix, h, ← Algebra.algebraMap_eq_smul_one]

@[simp] theorem permutation_of (g : G) : permutation ℓ R (of ℓ g) = permutationMatrix G _ _ g := by
  rw [← coe_permutationHom, permutationHom, lift_of]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.CompletedGroupRing
