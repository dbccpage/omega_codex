import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionDefs
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Padic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC.CohomologyPosition.CocycleGenerators
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing Filter Topology
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι Λ A : Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] [IsCNL Λ]
  [CommRing A] [IsCNL A] {f : Λ →+* A} {r : MatRep K.fixingSubgroup ι Λ}

scoped instance instCompactSpaceSubtypeAlgEquivPadicPadicAlgClMemSubgroupFixingSubgroup_artinConjecture_1 : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact

theorem p_mem (h : AtEdge f r) : (p : Λ) ∈ maximalIdeal Λ := fun u => h.char (by simpa using IsUnit.map f u)

theorem exists_det (h : AtEdge f r) : ∃ g, ∀ (φ : ℤ_[p] →+* Λ) u, IsUnit (f (r g - φ u • 1).det) := by
  obtain ⟨χ, -, m, nil, -, w, -, un⟩ := h.scalar
  generalize weilToGalois w = g at un
  refine ⟨g, fun φ u => ?_⟩
  have k : IsUnit (f (χ g - φ u)) := by
    by_cases e : IsUnit (1 - u)
    · exact .map f (not_not.1 fun n => (maximalIdeal Λ).sub_mem n (m g) (by simpa using e.map φ))
    · obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p.le e)
      obtain rfl : u = 1 - p * c := by rw [← e]; ring
      exact not_not.1 fun n => (maximalIdeal A).sub_mem n (Ideal.mul_mem_right (f (φ c)) (maximalIdeal A) h.char) (by convert un using 1; simp; ring)
  let q := (residue A).comp f
  have n : IsNilpotent (q.mapMatrix (r g - χ g • 1)) := ⟨_, (map_pow ..).symm.trans (Matrix.ext fun i k => (residue_eq_zero_iff _).2 (nil g i k))⟩
  refine IsUnit.of_map (residue A) _ (show IsUnit (q _) from ?_)
  rw [q.map_det, ← Matrix.isUnit_iff_isUnit_det]
  convert n.isUnit_add_left_of_commute ((k.map (residue A)).map (algebraMap _ (Matrix ι ι (ResidueField A)))) (Algebra.commutes _ _).symm using 1
  ext i j
  by_cases e : i = j <;> simp [q, Matrix.algebraMap_matrix_apply, e]

theorem regular (h : AtEdge f r) (φ : ℤ_[p] →+* Λ) : Regular f r fun g => φ (fixingCyclotomicCharacter g) := by
  obtain ⟨g, k⟩ := exists_det h
  replace k (u) : IsUnit ((r g).map f - f (φ u) • 1).det := by
    convert k φ u using 1
    rw [f.map_det]; congr 1; ext i j; by_cases e : i = j <;> simp [e]
  have key (M : Matrix ι ι A) (u : IsUnit M.det) (v) (m : ∀ i, (M *ᵥ v) i ∈ nonunits A) (i) : v i ∈ nonunits A := by
    rw [← Matrix.one_mulVec v, ← M.nonsing_inv_mul u, ← Matrix.mulVec_mulVec]
    exact (maximalIdeal A).sum_mem fun j _ => Ideal.mul_mem_left _ _ (m j)
  refine ⟨fun v m => key _ (k 1) v ?_, fun v m => key _ (Matrix.isUnit_det_transpose _ (k (fixingCyclotomicCharacter g))) v ?_⟩
  · simpa only [map_one, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec] using m g
  · simpa only [Matrix.mulVec_transpose, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one] using m g

open ArtinSoluble.Net ArtinSoluble.Model

theorem card_cocycles {H : Subgroup K.fixingSubgroup} {s : Stage H} {X : Type} [AddCommGroup X] {π : Representation ℤ K.fixingSubgroup X} (h : s.Mod p π) :
    Nat.card {x // (Eqns.cocycle ∅).Sol ℤ (fun g => π g) x} =
      Nat.card (LocEuler.eqv (fun g => (π g).toAddMonoidHom) fun g => pmul (A := ZMod (p ^ s.k)) (fixingCyclotomicCharacter g : ℤ_[p])) * Nat.card X ^ (Module.finrank ℚ_[p] K + 1) := by
  have := h.finite
  rw [LocEuler.card_eqv_pmul h.torsion, K.finrank_eq_fixingSubgroup_index, mul_comm]
  have := LocEuler.card_Z_padic K.fixingSubgroup_isOpen (τ := ⟨fun g => (π g).toAddMonoidHom, by simp, fun _ _ _ => by simp⟩)
    ⟨h.finite, ⟨_, h.torsion⟩, mem_of_superset s.U.mem_nhds_one h.trivial⟩
  refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun z => Eqns.sol_cocycle.trans ⟨fun c => ⟨c.mul, ?_⟩, fun c => ⟨c.1, ?_, by simp⟩⟩)) this
  swap
  · have h1 : z 1 = 0 := by simpa using c.mul 1 1
    exact h1 ▸ (isCont_int_iff.1 c.cont).eventually_eq 1
  · refine .of_isLocallyConstant ((IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_)
    rw [← map_mul_left_nhds_one, eventually_map]
    exact c.2.mono fun a e => by rw [c.1, e]; simp

theorem card_hom {X : Type} [AddCommGroup X] [Finite X] {k : ℕ} (h : ∀ x : X, p ^ k • x = 0) : Nat.card (X →+ ZMod (p ^ k)) = Nat.card X := by
  have := LocEuler.card_eqv_pmul h Empty.elim Empty.elim
  rw [Set.range_eq_empty, AddSubgroup.closure_empty, AddSubgroup.index_bot] at this
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ (g : Empty) => g.elim)).symm.trans this

theorem counts (H : Subgroup K.fixingSubgroup) : Counts H fixingCyclotomicCharacter (Eqns.cocycle ∅) (invEqns _) 0 (Module.finrank ℚ_[p] K + 1) := by
  have fin (X : Type) [AddCommGroup X] [Finite X] (k : ℕ) : Finite (X →+ ZMod (p ^ k)) := DFunLike.finite _
  refine ⟨fun s X _ π h => ?_, fun s X _ π h => have := h.finite; Set.toFinite _, fun s X X' _ _ π π' B h => ?_⟩
  · have := h.finite
    exact Nat.finite_of_card_ne_zero ((card_cocycles h).trans_ne (mul_pos Nat.card_pos (pow_pos Nat.card_pos _)).ne')
  have := h.left.finite
  have := h.right.finite
  have a : Function.Injective B := (injective_iff_map_eq_zero _).2 fun x e => h.sepLeft x (DFunLike.congr_fun e)
  have b : Function.Injective B.flip := (injective_iff_map_eq_zero _).2 fun x e => h.sepRight x (DFunLike.congr_fun e)
  have c := b.bijective_of_nat_card_le (by rw [card_hom h.left.torsion, ← card_hom h.right.torsion]; exact Nat.card_le_card_of_injective _ a)
  rw [card_cocycles h.left, pow_zero, mul_one]
  refine congrArg (· * _) (Eq.symm <| Nat.card_congr (((Equiv.funUnique Unit X').trans (.ofBijective _ c)).subtypeEquiv fun y => sol_invEqns.trans (forall_congr' fun g => ?_)))
  rw [← b.eq_iff, DFunLike.ext_iff, (π.apply_bijective g).2.forall]
  refine forall_congr' fun x => ?_
  rw [B.flip_apply, h.equiv, pmul_zmod]
  exact eq_comm

theorem sols {G R : Type} (B : Type) [Group G] [TopologicalSpace G] [CommRing B] [CommRing R] [Algebra B R] (r : MatRep G ι R) :
    (∀ (M : Type) [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower B R M] b,
      (Eqns.cocycle ∅).Sol B (fun g => r.tensor M g) b ↔ b ∈ r.cocycleFam B ∅ M) ∧
    ∀ (M : Type) [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower B R M] b,
      (invEqns G).Sol B (fun g => r.tensor M g) b ↔ b () ∈ (r.tensor M).invariants :=
  ⟨fun _ _ _ _ _ _ => Eqns.sol_cocycle, fun _ _ _ _ _ _ => sol_invEqns⟩

theorem exists_presents (hp : (p : Λ) ∈ maximalIdeal Λ) (c : r.Cont Λ) (φ : ℤ_[p] →+* Λ) : ∃ (m n : ℕ) (D : Matrix (Fin m) (Fin n) Λ) (u : _),
    Presents (r.cocycleFam Λ ∅) D u ∧ n = m + (Module.finrank ℚ_[p] K + 1) * Fintype.card ι ∧
    ∀ g, ∃ X : Matrix (Fin n) (Fin m) Λ, D * X = (r g - φ (fixingCyclotomicCharacter g) • 1).det • 1 := by
  have hε : Continuous (fixingCyclotomicCharacter (K := K)) := (cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val
  obtain ⟨r', c', e⟩ : ∃ r' : MatRep K.fixingSubgroup ι Λ, r'.Cont Λ ∧ ∀ g, r' g = φ (fixingCyclotomicCharacter g) • (r g⁻¹)ᵀ :=
    ⟨r.dual.twist ((Units.map φ.toMonoidHom).comp fixingCyclotomicCharacter), c.dual.twist (IsCont.padic hp φ (Units.continuous_val.comp hε)), fun _ => rfl⟩
  obtain ⟨m, n, D, u, u', P, P', k⟩ := (counts _).presents hε (Eqns.bounded_cocycle _) bounded_invEqns hp c c'
    (fun ψ g => by rw [e, padicHom_unique hp φ ψ]) (r.cocycleFam Λ ∅) (fun M _ i _ _ => letI := i; (r'.tensor M).invariants.comap (LinearMap.proj ()))
    (sols Λ r).1 (sols Λ r').2
  refine ⟨m, n, D, u, P, by simpa using k, fun g => ?_⟩
  have kill {M : Type} [AddCommGroup M] [Module Λ M] (b : ι → M) (h : mvec (r' g⁻¹) b = b) (i) : (r g - φ (fixingCyclotomicCharacter g) • 1).det • b i = 0 := by
    have z : mvec (r g - φ (fixingCyclotomicCharacter g) • 1)ᵀ b = 0 := funext fun i => by
      simpa [mvec, e, Finset.smul_sum, smul_smul, ← mul_assoc, ← map_mul, sub_smul, Matrix.one_apply, sub_eq_zero] using congrArg (φ (fixingCyclotomicCharacter g) • · i) h
    have := congrArg (mvec (r g - φ (fixingCyclotomicCharacter g) • 1)ᵀ.adjugate) z
    rw [← matVec_mul, Matrix.adjugate_mul, Matrix.det_transpose] at this
    simpa [mvec, Matrix.one_apply] using congrFun this i
  generalize (r g - φ (fixingCyclotomicCharacter g) • 1).det = Δ at kill
  have z : Δ • LinearMap.id (R := Λ) (M := RowCoker Dᵀ) = 0 := LinearMap.ext_on P'.span_univ (by rintro _ ⟨_, i, rfl⟩; exact kill _ (P'.univ_mem g⁻¹) i)
  choose X hX using fun j => (Submodule.mem_span_range_iff_exists_fun Λ).1
    ((Submodule.Quotient.mk_eq_zero _ (x := Δ • Pi.single j 1)).1 (LinearMap.congr_fun z (RowCoker.gen _ j)))
  exact ⟨.of fun l j => X j l, Matrix.ext fun i j => by simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, mul_comm] using congrFun (hX j) i⟩

theorem exists_gens {G : Type} [Group G] [TopologicalSpace G] {r : MatRep G ι Λ} {m n} {D : Matrix (Fin m) (Fin n) Λ} {u} (P : Presents (r.cocycleFam Λ ∅) D u)
    {X : Matrix (Fin n) (Fin m) Λ} {Δ : Λ} (e : D * X = Δ • 1) : ∃ (y : Fin n → contCocycles Λ r.lin ∅) (L : Fin n → Form G ι Λ),
    ∀ (M : Type) [AddCommGroup M] [Module Λ M], ∀ z ∈ contCocycles Λ (r.tensor M) ∅, ∀ g i, Δ • z g i = ∑ l, (y l).1 g i • (L l).sum fun a c => c • z a.1 a.2 := by
  have k : D * (Δ • 1 - X * D : Matrix (Fin n) (Fin n) Λ) = 0 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, e]
  have v : mvec (Δ • 1 - X * D) (RowCoker.gen D) = Δ • RowCoker.gen D := funext fun l => by
    have : mvec (X * D) (RowCoker.gen D) l = 0 := by rw [matVec_mul, RowCoker.rel]; simp [mvec]
    simpa [mvec, sub_smul, Matrix.one_apply] using this
  generalize Δ • 1 - X * D = Y at k v
  have ex (l) : ∃ L : Form G ι Λ, (L.sum fun a c => c • Submodule.mkQ _ (u a.1 a.2)) = RowCoker.gen D l :=
    Finsupp.mem_span_range_iff_exists_finsupp.1 (Submodule.span_mono (by rintro _ ⟨g, i, rfl⟩; exact ⟨(g, i), rfl⟩) (P.span_univ.ge trivial))
  choose L hL using ex
  refine ⟨fun l => ⟨fun g i => (u g * Y) i l, (P Λ).mapsTo (x := (Y · l)) (funext (congrFun₂ k · l))⟩, L, fun M _ _ z hz g i => ?_⟩
  obtain ⟨F, -, rfl⟩ := (P.represents M).surjOn hz
  simp only [← F.map_smul, ← map_finsuppSum, hL, ← map_sum]
  refine congrArg F (show _ = mvec (u g * Y) (RowCoker.gen D) i from ?_)
  rw [matVec_mul, v, ← RowCoker.matVec_gen]
  exact congrFun ((matVecLin _ (u g)).map_smul Δ _).symm i

theorem eq_of_quot {R : Type} [NormedCommRing R] [IsUltrametricDist R] [Algebra Λ R] (h : IsPoint (algebraMap Λ R)) {z}
    (hz : z ∈ Blk.cocycles fun g => (r g).map (algebraMap Λ R)) {x y : R}
    (H : ∀ N : Submodule Λ R, (fun g i => N.mkQ (z g i)) ∈ contCocycles Λ (r.tensor (R ⧸ N)) ∅ → N.mkQ x = N.mkQ y) : x = y := by
  obtain ⟨C, ρ, -, -, b⟩ := h
  refine eq_of_forall_dist_le fun δ pos => ?_
  let N : Submodule Λ R :=
    { carrier := {x | ∀ a : Λ, ‖a • x‖ ≤ δ}
      add_mem' u v a := by rw [smul_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (u a) (v a))
      zero_mem' a := by simpa using pos.le
      smul_mem' c x u a := by rw [smul_smul]; exact u _ }
  suffices N.mkQ x = N.mkQ y by simpa [dist_eq_norm] using (Submodule.Quotient.eq N).1 this 1
  refine H N ⟨fun g g' => funext fun i => ?_, .of_isLocallyConstant ((IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_), by simp⟩
  · change _ = _ + mvec (r g) (fun j => N.mkQ (z g' j)) i
    rw [← map_matVec, ← map_add, hz.2, ← matVec_map_algebraMap (R' := R)]; rfl
  · have := hz.1
    have t (i) : ∀ᶠ g' in 𝓝 g, C * ‖z g' i - z g i‖ < δ := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
    refine (eventually_all.2 t).mono fun g' t => funext fun i => (Submodule.Quotient.eq N).2 fun a => ?_
    rw [Algebra.smul_def]
    exact (norm_mul_le_of_le (by simpa using b 0 a (by simp)) le_rfl).trans (t i).le

end ArtinAllFields.EF.MC.CohomologyPosition.CocycleGenerators
