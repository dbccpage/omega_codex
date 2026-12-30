import Gln.ArtinConjecture.GaloisFields.Adeles.UnitaryGroups.DiscreteCocompact
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.QuadraticAdeleCocompact
open NumberField Matrix Set Topology MeasureTheory IsDedekindDomain ArtinGalois.UGrp ArtinGalois.QuasiSplitUnitaryReduction
open UnitaryWhittaker.Red (VanishesBelowDepth)
open UnitaryWhittaker.UnitaryCuspidalDecay (dl)
open UnitaryWhittaker.LatticeUnimodularity (depth_dl caU nilpotentCayleyTransform nilpotentCayleyTransform_mul_dl depth_nilpotentCayleyTransform_sub_linear depth_nilpotentCayleyTransform_sub_one nilpotentCayleyTransform_map continuous_nilpotentCayleyTransform HalfSkewProjection Qp_map_add dl_Qp_eq_neg Dp_Qp Qp_add_self_eq_of_dl_eq_neg halfSkewProjection_map continuous_Qp pd depth_pd Dp_pd' pd_skew pow_eq_zero_of_depth_one sub_mul_eq_linear_remainders mul_diag)
attribute [local instance] adelicUnitaryTopology borelAdelicGroup

variable {Kp : Type} [Field Kp] [NumberField Kp] {N : ℕ} {D : Datum Kp (Fin N)} (u : QuasiSplitBorel D) {wt : Fin N → ℤ}

theorem τinv (i : Fin N) : u.τ (u.τ i) = i := u.inj (by rw [u.neg, u.neg, neg_neg])

abbrev AdelicHermitianMatrix (D : Datum Kp (Fin N)) : Matrix (Fin N) (Fin N) (AKd D.d) := D.H.map (φd D.d)

theorem hSA (i j : Fin N) : AdelicHermitianMatrix D i j = if j = u.τ i then 1 else 0 := by
  show φd D.d (D.H i j) = _
  rw [u.hS]; split_ifs <;> simp

include u in
theorem HA_mul_self_eq_one : AdelicHermitianMatrix D * AdelicHermitianMatrix D = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [mul_apply, Finset.sum_eq_single (u.τ i) (fun k _ h => by rw [hSA u, if_neg h, zero_mul]) (by simp), hSA u,
    if_pos rfl, one_mul, hSA u, τinv u, one_apply]
  simp [eq_comm]

theorem mat_mul (g h : UnitaryAdelicPoints₂ D) : mat D (g * h) = mat D g * mat D h := rfl
theorem mat_one : mat D (1 : UnitaryAdelicPoints₂ D) = 1 := rfl

theorem mem_iff {g : GL (Fin N) (AKd D.d)} : g ∈ UnitaryAdelicPoints₂ D ↔ g.val * dl u.τ g.val = 1 := by
  have hτ := τinv u
  rw [UnitaryWhittaker.UnitaryCuspidalDecay.dl_eq_mul_conjTranspose_mul (hSA u) hτ, mul_eq_one_comm]
  show g.valᴴ * AdelicHermitianMatrix D * g.val = AdelicHermitianMatrix D ↔ _
  constructor
  · intro h
    rw [Matrix.mul_assoc (AdelicHermitianMatrix D) , Matrix.mul_assoc, h, HA_mul_self_eq_one u]
  · intro h
    have := congrArg (AdelicHermitianMatrix D * ·) h
    simp only [← Matrix.mul_assoc, HA_mul_self_eq_one u, Matrix.one_mul, Matrix.mul_one] at this
    exact this

theorem matrix_mul_adjoint_eq_one (g : UnitaryAdelicPoints₂ D) : mat D g * dl u.τ (mat D g) = 1 := (mem_iff u).1 g.2
theorem mat_dl' (g : UnitaryAdelicPoints₂ D) : dl u.τ (mat D g) * mat D g = 1 := mul_eq_one_comm.1 (matrix_mul_adjoint_eq_one u g)
theorem mat_inv (g : UnitaryAdelicPoints₂ D) : mat D g⁻¹ = dl u.τ (mat D g) :=
  (left_inv_eq_right_inv (show mat D g⁻¹ * mat D g = 1 by rw [← mat_mul, inv_mul_cancel, mat_one]) (matrix_mul_adjoint_eq_one u g))

def eM {R : Type} [CommRing R] [TopologicalSpace R] {a : R} {ι : Type} :
    Matrix ι ι (Q R a) ≃ₜ (ι → ι → R) × (ι → ι → R) where
  toFun M := (fun i j => (M i j).re, fun i j => (M i j).im)
  invFun p := Matrix.of fun i j => ⟨p.1 i j, p.2 i j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_pi fun i => continuous_pi fun j => continuous_re.comp (continuous_id.matrix_elem i j)).prodMk
    (continuous_pi fun i => continuous_pi fun j => continuous_im.comp (continuous_id.matrix_elem i j))
  continuous_invFun := continuous_matrix fun i j => cont_mk
    ((continuous_apply_apply i j).comp continuous_fst)
    ((continuous_apply_apply i j).comp continuous_snd)

theorem emb_ind : IsInducing (Subtype.val : UnitaryAdelicPoints₂ D → GL (Fin N) (AKd D.d)) := by
  refine ⟨?_⟩
  have e :=
    (Homeomorph.prodAssoc _ _ _).isInducing.comp
      (((eM (R := A Kp) (a := algebraMap Kp (A Kp) D.d) (ι := Fin N)).isInducing.prodMap
        (eM (R := A Kp) (a := algebraMap Kp (A Kp) D.d) (ι := Fin N)).isInducing).comp (SymplecticTransfer.gl_closedEmb (A := AKd D.d)).isInducing)
  rw [e.eq_induced, induced_compose]
  show TopologicalSpace.induced _ _ = _
  refine congrArg₂ TopologicalSpace.induced (funext fun g => ?_) ?_
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;> rfl
  · rfl

theorem isClosed_GA : IsClosed (UnitaryAdelicPoints₂ D : Set (GL (Fin N) (AKd D.d))) :=
  isClosed_eq ((Units.continuous_val.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
    Units.continuous_val) continuous_const

theorem emb_cl : IsClosedEmbedding (Subtype.val : UnitaryAdelicPoints₂ D → GL (Fin N) (AKd D.d)) :=
  ⟨⟨emb_ind, Subtype.val_injective⟩, by rw [Subtype.range_coe_subtype]; exact isClosed_GA⟩

instance : T2Space (A Kp) := GT.San.Xi.symm.t2Space
instance : LocallyCompactSpace (A Kp) := inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing Kp × AutomorphicRepresentationsGL.FiniteAdeles₄ Kp))
instance : SecondCountableTopology (A Kp) := GT.San.Xi.secondCountableTopology

instance tgG : IsTopologicalGroup (UnitaryAdelicPoints₂ D) := emb_ind.topologicalGroup (UnitaryAdelicPoints₂ D).subtype
instance t2G : T2Space (UnitaryAdelicPoints₂ D) := emb_cl.isEmbedding.t2Space
instance lcG : LocallyCompactSpace (UnitaryAdelicPoints₂ D) := emb_cl.locallyCompactSpace
instance scG : SecondCountableTopology (UnitaryAdelicPoints₂ D) := by
  have : SecondCountableTopology (GL (Fin N) (AKd D.d)) := by
    have : SecondCountableTopology (Matrix (Fin N) (Fin N) (AKd D.d)) :=
      inferInstanceAs (SecondCountableTopology (Fin N → Fin N → AKd D.d))
    exact SymplecticTransfer.gl_closedEmb.isInducing.secondCountableTopology
  exact emb_ind.secondCountableTopology
instance borelSpaceGroup : BorelSpace (UnitaryAdelicPoints₂ D) := ⟨rfl⟩

theorem mat_cont : Continuous (mat D) := Units.continuous_val.comp emb_ind.continuous

theorem pre_cpt {K : Set (GL (Fin N) (AKd D.d))} (h : IsCompact K) : IsCompact {g : UnitaryAdelicPoints₂ D | g.1 ∈ K} :=
  emb_cl.isCompact_preimage h

theorem ent_cpt {C : Set (AKd D.d)} (hC : IsCompact C) :
    IsCompact {m : Matrix (Fin N) (Fin N) (AKd D.d) | ∀ a b, m a b ∈ C} :=
  isCompact_pi_infinite (s := fun _ : Fin N => {r : Fin N → AKd D.d | ∀ b, r b ∈ C}) fun _ => isCompact_pi_infinite fun _ => hC

theorem cpt_of {C : Set (AKd D.d)} (hC : IsCompact C) : IsCompact {g : UnitaryAdelicPoints₂ D | ∀ a b, mat D g a b ∈ C ∧ mat D g⁻¹ a b ∈ C} := by
  have h := pre_cpt (D := D) (SymplecticTransfer.gl_closedEmb.isCompact_preimage ((ent_cpt hC).prod (ent_cpt hC)))
  convert h using 1
  ext g
  exact ⟨fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩, fun h a b => ⟨h.1 a b, h.2 a b⟩⟩

theorem rat_mat (γ : UnitaryRationalPoints₃ D) : mat D (rat D γ) = (γ.1.val).map (φd D.d) := rfl

instance countable_rationalPoints : Countable (ΓU D) := by
  have : Countable (Matrix (Fin N) (Fin N) (Q Kp D.d)) := inferInstanceAs (Countable (Fin N → Fin N → Q Kp D.d))
  have : Countable (GL (Fin N) (Q Kp D.d)) := Units.val_injective.countable
  exact (rat D).rangeRestrict_surjective.countable

theorem fin_inter {K : Set (UnitaryAdelicPoints₂ D)} (hK : IsCompact K) : (K ∩ (ΓU D : Set (UnitaryAdelicPoints₂ D))).Finite := by
  have hC : IsCompact (⋃ a, ⋃ b, (fun g => mat D g a b) '' K) :=
    isCompact_iUnion fun a => isCompact_iUnion fun b => hK.image (mat_cont.matrix_elem a b)
  have hf := fin_rat D.d hC
  have hM : {γ : UnitaryRationalPoints₃ D | rat D γ ∈ K}.Finite := by
    refine Set.Finite.of_finite_image (f := fun γ : UnitaryRationalPoints₃ D => γ.1.val)
      ((Set.Finite.pi fun _ : Fin N => Set.Finite.pi fun _ : Fin N => hf).subset ?_)
      fun x _ y _ e => Subtype.ext (Units.ext e)
    rintro _ ⟨γ, hγ, rfl⟩ a - b -
    exact Set.mem_iUnion₂.2 ⟨a, b, rat D γ, hγ, rfl⟩
  refine (hM.image (rat D)).subset ?_
  rintro _ ⟨hx, γ, rfl⟩
  exact ⟨γ, hx, rfl⟩

instance discΓ : DiscreteTopology (ΓU D) := SymplecticTransfer.disc_of_inter (S := (ΓU D : Set (UnitaryAdelicPoints₂ D))) fun _ hK => fin_inter hK

theorem mem_unipotentRadical_iff₂ {g : UnitaryAdelicPoints₂ D} : g ∈ unitaryUnipotentRadical₂ D wt ↔ SymplecticTransfer.Rad wt (mat D g) := SymplecticTransfer.mem_unipotentRadicalGL

theorem isClosed_unipotentRadical₂ (wt : Fin N → ℤ) : IsClosed (unitaryUnipotentRadical₂ D wt : Set (UnitaryAdelicPoints₂ D)) :=
  (SymplecticTransfer.isClosed_unipotentRadicalGL wt).preimage emb_ind.continuous

variable (hw : ∀ i, wt (u.τ i) = -wt i)

def DepthCongruenceSubgroup₂ (k : ℕ) : Subgroup (UnitaryAdelicPoints₂ D) where
  carrier := {g | VanishesBelowDepth wt (k + 1) (mat D g - 1)}
  mul_mem' {a b} ha hb := by
    have e : mat D (a * b) - 1 = (mat D a - 1) * (mat D b - 1) + (mat D a - 1) + (mat D b - 1) := by
      rw [mat_mul]; noncomm_ring
    show VanishesBelowDepth wt (k + 1) (mat D (a * b) - 1)
    rw [e]
    exact (((UnitaryWhittaker.Red.VanishesBelowDepth.mul ha hb).mono (by omega)).add ha).add hb
  one_mem' := fun a c _ => sub_self _
  inv_mem' {a} ha := by
    show VanishesBelowDepth wt (k + 1) (mat D a⁻¹ - 1)
    rw [mat_inv u, show dl u.τ (mat D a) - 1 = dl u.τ (mat D a - 1) by rw [UnitaryWhittaker.UnitaryCuspidalDecay.twistedAdjoint_sub, UnitaryWhittaker.UnitaryCuspidalDecay.twistedAdjoint_one₂ (τinv u)]]
    exact depth_dl hw ha

theorem mem_depthCongruenceSubgroup_iff {k : ℕ} {g : UnitaryAdelicPoints₂ D} : g ∈ DepthCongruenceSubgroup₂ u hw k ↔ VanishesBelowDepth wt (k + 1) (mat D g - 1) := Iff.rfl
theorem depthCongruenceSubgroup_anti {k l : ℕ} (h : l ≤ k) : DepthCongruenceSubgroup₂ u hw k ≤ DepthCongruenceSubgroup₂ u hw l := fun _ hg =>
  (mem_depthCongruenceSubgroup_iff u hw).2 (((mem_depthCongruenceSubgroup_iff u hw).1 hg).mono (by omega))
theorem mem_depthCongruenceSubgroup_zero_iff {g : UnitaryAdelicPoints₂ D} : g ∈ DepthCongruenceSubgroup₂ u hw 0 ↔ g ∈ unitaryUnipotentRadical₂ D wt := by
  rw [mem_unipotentRadical_iff₂, mem_depthCongruenceSubgroup_iff]
  constructor
  · intro h a c hac
    exact sub_eq_zero.1 (h a c (by push_cast; omega))
  · intro h a c hac
    exact sub_eq_zero.2 (h a c (by push_cast at hac; omega))
theorem depth_zero_of_mem_depthCongruenceSubgroup {g : UnitaryAdelicPoints₂ D} {k : ℕ} (h : g ∈ DepthCongruenceSubgroup₂ u hw k) : VanishesBelowDepth wt 0 (mat D g) := by
  have := (((mem_depthCongruenceSubgroup_iff u hw).1 h).mono (d' := 0) (by omega)).add UnitaryWhittaker.Red.Dp_one
  simpa using this
theorem conj_mem_depthCongruenceSubgroup₂ {k : ℕ} {w y : UnitaryAdelicPoints₂ D} (h : w ∈ DepthCongruenceSubgroup₂ u hw 0) (hy : y ∈ DepthCongruenceSubgroup₂ u hw k) : w * y * w⁻¹ ∈ DepthCongruenceSubgroup₂ u hw k := by
  have c : mat D w * mat D w⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel, mat_one]
  have e : mat D (w * y * w⁻¹) - 1 = mat D w * (mat D y - 1) * mat D w⁻¹ := by
    rw [mat_mul, mat_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, c]
  rw [mem_depthCongruenceSubgroup_iff, e]
  have := ((depth_zero_of_mem_depthCongruenceSubgroup u hw h).mul ((mem_depthCongruenceSubgroup_iff u hw).1 hy)).mul (depth_zero_of_mem_depthCongruenceSubgroup u hw ((DepthCongruenceSubgroup₂ u hw 0).inv_mem h))
  simpa using this
theorem eq_one_of_mem_depthCongruenceSubgroup₂ {m : ℕ} (hm : ∀ a c, wt a - wt c < m) {k : ℕ} (hk : m ≤ k) {g : UnitaryAdelicPoints₂ D} (h : g ∈ DepthCongruenceSubgroup₂ u hw k) : g = 1 := by
  have := ((mem_depthCongruenceSubgroup_iff u hw).1 h).eq_zero fun a c => by have := hm a c; omega
  exact Subtype.ext (Units.ext (sub_eq_zero.1 this))

end ArtinGaloisProofs.QuadraticAdeleCocompact
