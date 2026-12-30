import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.RealForm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
open Filter Topology Nil Siegel Siegel.Theta ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {U m : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]

def Solenoid (_ : U →ₗ[ℚ_[p]] m ⊕ m → ℚ_[p]) : Type := U × (m ⊕ m → ℝ)
deriving AddCommGroup

variable (ι : U →ₗ[ℚ_[p]] m ⊕ m → ℚ_[p])

def ofVector : U →+ Solenoid ι := .inl _ _

def ofReal : (m ⊕ m → ℝ) →+ Solenoid ι := .inr _ _

theorem exists_eq_ofVector_add (w : Solenoid ι) : ∃ y x, w = ofVector ι y + ofReal ι x :=
  ⟨w.1, w.2, (Prod.fst_add_snd w).symm⟩

def ofAdele : (U × (m ⊕ m → ℚ)) × (m ⊕ m → ℝ) →+ Solenoid ι :=
  .mk' (fun q => ofVector ι q.1.1 + ofReal ι (q.2 - realCoord q.1)) fun _ _ => by
    simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub]; abel

@[instance_reducible] def solenoidBasis : AddGroupFilterBasis (Solenoid ι) :=
  have B := ((hasBasis_deep ι).prod (𝓝 (0 : m ⊕ m → ℝ)).basis_sets).map (ofAdele ι)
  addGroupFilterBasisOfComm (map (ofAdele ι) (deep ι ×ˢ 𝓝 0)).sets ⟨_, univ_mem⟩
    (fun _ _ hs ht => ⟨_, inter_mem hs ht, subset_rfl⟩)
    (fun _ hs => let ⟨_, hq, h⟩ := B.mem_iff.1 hs; h ⟨0, ⟨zero_mem _, mem_of_mem_nhds hq.2⟩, map_zero _⟩)
    (fun _ hs => by
      obtain ⟨q, hq, h⟩ := B.mem_iff.1 hs
      obtain ⟨t, ht, ht'⟩ := exists_nhds_zero_half hq.2
      refine ⟨_, B.mem_of_mem (i := (q.1, t)) ⟨hq.1, ht⟩, ?_⟩
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact h ⟨a + b, ⟨add_mem ha.1 hb.1, ht' _ ha.2 _ hb.2⟩, map_add ..⟩)
    fun _ hs => by
      obtain ⟨q, hq, h⟩ := B.mem_iff.1 hs
      refine ⟨_, B.mem_of_mem (i := (q.1, Neg.neg ⁻¹' q.2)) ⟨hq.1, neg_mem_nhds_zero _ hq.2⟩, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      exact h ⟨-a, ⟨neg_mem ha.1, ha.2⟩, map_neg ..⟩

instance instTopologicalSpaceSolenoid : TopologicalSpace (Solenoid ι) := (solenoidBasis ι).topology

instance instIsTopologicalAddGroupSolenoid : IsTopologicalAddGroup (Solenoid ι) := (solenoidBasis ι).isTopologicalAddGroup

theorem nhds_zero_solenoid : 𝓝 0 = map (ofAdele ι) (deep ι ×ˢ 𝓝 0) :=
  (solenoidBasis ι).nhds_zero_hasBasis.eq_of_same_basis (basis_sets _)

theorem tendsto_ofAdele : Tendsto (ofAdele ι) (deep ι ×ˢ 𝓝 0) (𝓝 0) := (nhds_zero_solenoid ι).ge

@[fun_prop] theorem continuous_ofReal : Continuous (ofReal ι) := continuous_of_continuousAt_zero _ <| by
  simpa [ContinuousAt, Function.comp_def, ofAdele] using
    (tendsto_ofAdele ι).comp ((tendsto_zero_approach.mono_right (approach_le ι 0)).prodMk tendsto_id)

theorem tendsto_ofVector (y : U) (x : m ⊕ m → ℝ) :
    Tendsto (fun n => ofVector ι (y + n.1)) (approach ι x) (𝓝 (ofVector ι y + ofReal ι x)) := by
  have := (tendsto_ofAdele ι).comp ((tendsto_id'.2 (approach_le ι x)).prodMk
    (tendsto_sub_nhds_zero_iff.2 (tendsto_realCoord ι x)))
  simpa [ofAdele] using (this.add_const (ofReal ι x)).const_add (ofVector ι y)

variable {ι} in
theorem exists_lattice_subset {s : Set (Solenoid ι)} (hs : s ∈ 𝓝 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ k : m ⊕ m → ℤ, ofReal ι (fun i => N * k i) ∈ s := by
  obtain ⟨N, hN, h⟩ := (hasBasis_deep ι).mem_iff.1 ((tendsto_ofAdele ι).comp (tendsto_id.prodMk tendsto_const_nhds) hs)
  refine ⟨N, hN, fun k => ?_⟩
  have : (0, fun i => (N * k i : ℚ)) ∈ near ι N := fun i => by simpa using (isNear_zero_iff (p := p) hN).2 ⟨k i, rfl⟩
  have : ofAdele ι (-(0, fun i => (N * k i : ℚ)), 0) ∈ s := h (neg_mem this)
  simp only [ofAdele, AddMonoidHom.mk'_apply, map_neg] at this
  simpa [realCoord] using this

variable [Fintype m]

def lift (F : U → ℂ) (w : Solenoid ι) : ℂ := realForm ι (fun z => F (w.1 + z)) w.2

variable {ι} {F : U → ℂ}

theorem lift_add (y : U) (x : m ⊕ m → ℝ) :
    lift ι F (ofVector ι y + ofReal ι x) = realForm ι (fun z => F (y + z)) x := by
  rw [lift, show (ofVector ι y + ofReal ι x).1 = y from add_zero y, show (ofVector ι y + ofReal ι x).2 = x from zero_add x]

theorem IsSection.lift_ofVector (h : IsSection ι F) (y : U) : lift ι F (ofVector ι y) = F y :=
  (h.translate y).realForm_zero.trans (by rw [add_zero])

theorem IsSection.continuous_lift_mul_conj (h : IsSection ι F) (a b : U) :
    Continuous fun w => lift ι F (w + ofVector ι a) * conj (lift ι F (w + ofVector ι b)) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  obtain ⟨y, x, rfl⟩ := exists_eq_ofVector_add ι w
  have key (a) := (h.translate (y + a)).tendsto_realForm (l := deep ι ×ˢ 𝓝 0) (v := fun q => q.2 + x - realCoord q.1)
    (x := x) tendsto_fst (by simpa using (tendsto_snd (f := deep ι) (g := 𝓝 0)).add_const x)
  have h₁ (a) : ofVector ι y + ofReal ι x + ofVector ι a = ofVector ι (y + a) + ofReal ι x := by rw [map_add]; abel
  have h₂ (a q) : ofVector ι y + ofReal ι x + ofAdele ι q + ofVector ι a =
      ofVector ι (y + a + q.1.1) + ofReal ι (q.2 + x - realCoord q.1) := by
    simp only [ofAdele, AddMonoidHom.mk'_apply, map_add, map_sub]; abel
  rw [ContinuousAt, ← map_add_left_nhds_zero, nhds_zero_solenoid, map_map, tendsto_map'_iff]
  simp only [Function.comp_def, h₁, h₂, lift_add]
  refine ((key a).mul (key b).star).congr fun q => ?_
  rw [Complex.star_def, map_mul, mul_mul_mul_comm, Complex.mul_conj']
  simp [norm_e, add_assoc]

theorem frequently_ofVector_mem (hι : LinearIndependent ℚ fun i => LinearMap.proj i ∘ₗ ι) {w : Solenoid ι}
    {s : Set (Solenoid ι)} (hs : s ∈ 𝓝 w) : ∃ᶠ y in conull U, ofVector ι y ∈ s := by
  obtain ⟨y, x, rfl⟩ := exists_eq_ofVector_add ι w
  have := approach_neBot hι x
  obtain ⟨n, hn⟩ := ((tendsto_ofVector ι y x).eventually (eventually_mem_nhds_iff.2 hs)).exists
  exact frequently_of_approach _ ((tendsto_ofVector ι (y + n.1) 0).eventually_mem (by simpa using hn))

end MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
