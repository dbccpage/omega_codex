import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Members
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.CurveMembersJacobian

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Filter Matrix Module Family GlobalMembers

variable {p g : ℕ} [Fact p.Prime] {k P : Type} [Field k] [Group P] [TopologicalSpace P] {j : k →+* ℂ}
  {C : Curve p k P}

namespace LevelJacobian

section level
variable {U : Subgroup P} (J : LevelJacobian j C U)

def tateClass (x : P) : Fin (J.g + J.g) → PadicAlgCl p := algebraMap ℚ_[p] _ ∘ coordinates J.basis x

theorem tateClass_eq {x y : P} {M : Matrix _ _ ℚ_[p]} (h : coordinates J.basis y = M *ᵥ coordinates J.basis x) :
    J.tateClass y = M.map (algebraMap ℚ_[p] _) *ᵥ J.tateClass x :=
  funext fun i => (congrArg (algebraMap ℚ_[p] _) (congrFun h i)).trans (RingHom.map_mulVec ..)

theorem tateClass_conj (δ x : P) : J.tateClass (δ * x * δ⁻¹) = (J.deck δ).map Int.cast *ᵥ J.tateClass x := by
  simpa [Function.comp_def] using J.tateClass_eq (J.coordinates_conj δ x)

theorem dotProduct_tateClass_mem (c : Fin (J.g + J.g) → PadicAlgCl p) : (c ⬝ᵥ J.tateClass ·) ∈ layer p U :=
  ⟨continuous_const.dotProduct (continuous_pi fun i => (continuous_algebraMap _ _).comp (J.basis i).2.1),
    fun x hx => by simp [tateClass, CurveMembers.coordinates_of_notMem _ hx], fun x hx y hy => by
      simp [dotProduct, tateClass, coordinates, (J.basis _).2.2.2 x hx y hy, mul_add, Finset.sum_add_distrib]⟩

theorem span_tateClass : Submodule.span (PadicAlgCl p) (Set.range J.tateClass) = ⊤ := by
  refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun _ _)).2 fun i =>
    Submodule.span_subset_span ℚ_[p] _ _ ?_
  have := Submodule.apply_mem_span_image_of_mem_span ((Algebra.linearMap ℚ_[p] (PadicAlgCl p)).compLeft _)
    ((span_coordinates J.basis).ge (Submodule.mem_top (x := Pi.single i 1)))
  rw [← Set.range_comp] at this
  exact Set.mem_of_eq_of_mem (by ext; simp [Pi.single_apply]) this

theorem deck_eq_one {u : P} (hu : u ∈ U) : J.deck u = 1 :=
  map_injective Int.cast_injective <| eq_of_mulVec_coordinates J.basis fun x => by
    ext i
    simp only [← J.coordinates_conj]
    simpa [coordinates] using IsClass.conj (J.basis i).2 hu x

theorem le_genus [IsTopologicalGroup P] [CompactSpace P] [U.Normal] (hP : IsProSurfaceGroup p g P)
    (hU : IsOpen (U : Set P)) : g ≤ J.g := by
  obtain ⟨a, b, hab⟩ := hP.exists_presentation
  have := U.quotient_finite_of_isOpen hU
  suffices LinearIndependent ℚ_[p] fun i => coordinates J.basis (Sum.elim a b i ^ U.index) by
    have := this.fintype_card_le_finrank
    simp only [Fintype.card_sum, Fintype.card_fin, finrank_pi] at this
    omega
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  let e (m : Fin g ⊕ Fin g) : Multiplicative ℤ_[p] := .ofAdd (if m = i then 1 else 0)
  obtain ⟨ε, ha, hb⟩ := exists_padicCharacter hab (e ∘ .inl) (e ∘ .inr)
  have hε : ∀ m, ε (Sum.elim a b m) = e m := Sum.forall.2 ⟨congrFun ha, congrFun hb⟩
  obtain ⟨d, hd, -⟩ := (isHomologyBasis_coordinates hU J.basis).existsUnique (fun x => ((ε x).toAdd : ℤ_[p]))
    (continuous_subtype_val.comp (map_continuous ε)).continuousOn (by simp)
  have := congrArg (d ⬝ᵥ ·) hc
  simp only [dotProduct_sum, dotProduct_smul, ← hd _ (U.pow_index_mem _), map_pow, hε] at this
  rw [Fintype.sum_eq_single i fun m hm => by simp [e, hm]] at this
  simpa [e, U.index_ne_zero_of_finite] using this

end level

variable {t : Character p P} (J : LevelJacobian j C t.ker)

def twist : P →* Matrix (Fin (J.g + J.g)) (Fin (J.g + J.g)) (PadicAlgCl p) where
  toFun γ := (t γ).1⁻¹ • (J.deck γ).map Int.cast
  map_one' := by simp
  map_mul' γ δ := by simp [Subvarieties.intCast_mul, smul_smul]

theorem twist_eq {γ δ : P} (h : t γ = t δ) : J.twist γ = J.twist δ := by
  simp [twist, h, J.deck.eq_iff.2 (J.deck_eq_one (t.eq_iff.1 h))]

theorem twist_tateClass (γ x : P) : J.twist γ *ᵥ J.tateClass x = (t γ).1⁻¹ • J.tateClass (γ * x * γ⁻¹) := by
  simp [twist, tateClass_conj, smul_mulVec]

section average
variable [Fintype (P ⧸ t.ker)]

def average : Matrix (Fin (J.g + J.g)) (Fin (J.g + J.g)) (PadicAlgCl p) := ∑ q : P ⧸ t.ker, J.twist q.out

theorem twist_mul_average (γ : P) : J.twist γ * J.average = J.average := by
  rw [average, Finset.mul_sum]
  refine Fintype.sum_equiv (.mulLeft (γ : P ⧸ t.ker)) _ _ fun q => (map_mul ..).symm.trans (J.twist_eq ?_)
  exact t.eq_iff.2 (QuotientGroup.eq.1 (by simp))

theorem average_tateClass {α : MulAut P} (hα : ∀ γ, t (α γ) = t γ) {M : Matrix _ _ (PadicAlgCl p)}
    (hM : ∀ x, J.tateClass (α x) = M *ᵥ J.tateClass x) (x : P) :
    J.average *ᵥ J.tateClass (α x) = M *ᵥ J.average *ᵥ J.tateClass x := by
  simp only [average, sum_mulVec, mulVec_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [J.twist_tateClass _ x, ← J.twist_eq (hα _), twist_tateClass]
  simp [mulVec_smul, ← hM, hα]

theorem mem_range_average (v : Fin (J.g + J.g) → PadicAlgCl p) :
    v ∈ LinearMap.range J.average.mulVecLin ↔ ∀ γ, (J.deck γ).map Int.cast *ᵥ v = (t γ).1 • v := by
  suffices _ ↔ ∀ γ, J.twist γ *ᵥ v = v from this.trans (by simp [twist, smul_mulVec, inv_smul_eq_iff₀])
  refine ⟨?_, fun h => ⟨(Fintype.card (P ⧸ t.ker) : PadicAlgCl p)⁻¹ • v, ?_⟩⟩
  · rintro ⟨w, rfl⟩ γ
    simp [twist_mul_average]
  · simp only [mulVecLin_apply, mulVec_smul, average, sum_mulVec, h, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul (PadicAlgCl p), inv_smul_smul₀ (by simp)]

def component (i : Fin (J.g + J.g)) : cohomology t :=
  ⟨fun x => (J.average *ᵥ J.tateClass x) i, J.dotProduct_tateClass_mem _, fun γ x =>
    congrFun ((J.average_tateClass (α := MulAut.conj γ) (by simp) (J.tateClass_conj γ) x).trans
      ((J.mem_range_average _).1 ⟨_, rfl⟩ γ)) i⟩

def incl : Member t →ₗ[PadicAlgCl p] Fin (J.g + J.g) → PadicAlgCl p :=
  .pi fun i => Dual.eval _ _ (J.component i)

theorem incl_memberClass (x : P) : J.incl (memberClass t x) = J.average *ᵥ J.tateClass x := rfl

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (hP : IsProSurfaceGroup p g P)
  (ht : IsOpen (t.ker : Set P))
include hP ht

theorem incl_injective : Function.Injective J.incl := by
  refine (injective_iff_map_eq_zero _).2 fun m hm => LinearMap.ext fun f => ?_
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, f.1 x = c ⬝ᵥ J.tateClass x := exists_dotProduct hP ht J.basis f.2.1
  have : Fintype.card (P ⧸ t.ker) • f = ∑ i, c i • J.component i := by
    ext x
    trans c ⬝ᵥ J.average *ᵥ J.tateClass x
    · simp [average, sum_mulVec, dotProduct_sum, twist_tateClass, ← hc, f.2.2]
    · simp [component, dotProduct]
  simpa [show ∀ i, m (J.component i) = 0 from congrFun hm] using congrArg m this

theorem mem_range_incl (v : Fin (J.g + J.g) → PadicAlgCl p) :
    v ∈ LinearMap.range J.incl ↔ ∀ γ, (J.deck γ).map Int.cast *ᵥ v = (t γ).1 • v := by
  have := hP.finiteDimensional_cohomology ht
  rw [← mem_range_average, LinearMap.range_eq_map, LinearMap.range_eq_map, ← span_memberClass,
    ← J.span_tateClass, Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
  rfl

theorem incl_memberAction {α : MulAut P} (hα : FixesCharacter t α) {M : Matrix _ _ (PadicAlgCl p)}
    (hM : ∀ x, J.tateClass (α x) = M *ᵥ J.tateClass x) (m : Member t) :
    J.incl (memberAction t α m) = M *ᵥ J.incl m := by
  have := hP.finiteDimensional_cohomology ht
  refine LinearMap.congr_fun (LinearMap.ext_on_range (f := J.incl ∘ₗ memberAction t α)
    (g := M.mulVecLin ∘ₗ J.incl) (span_memberClass t) fun x => ?_) m
  simp [memberAction_memberClass hα, incl_memberClass, J.average_tateClass hα.apply_eq hM]

end average
end LevelJacobian

theorem curveMembersAreEigenspaces (hp : p ≠ 2) (jacobians : JacobiansExist p) : CurveMembersAreEigenspaces p := by
  intro g P _ _ _ _ _ _ k _ κ C t hP hg ht hne
  obtain ⟨J : LevelJacobian _ C t.ker⟩ := nonempty_levelJacobian hp jacobians hP κ C ⟨⟨t.ker, ht⟩, t.normal_ker⟩
  have := t.ker.quotient_finite_of_isOpen ht
  have := Fintype.ofFinite (P ⧸ t.ker)
  obtain ⟨δ, hδ⟩ : ∃ δ, ∀ γ, ∃ n : ℕ, t (δ ^ n) = t γ := by
    have := isCyclic_of_injective_ringHom ((Units.coeHom _).comp (QuotientGroup.kerLift t))
      (Units.val_injective.comp (QuotientGroup.kerLift_injective t))
    obtain ⟨δ, hδ⟩ := QuotientGroup.exists_mk.1 (IsCyclic.exists_monoid_generator (α := P ⧸ t.ker))
    exact ⟨δ, fun γ => (hδ γ).imp fun n h => congrArg (QuotientGroup.kerLift t) h⟩
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Fact.out).1 <| orderOf_dvd_of_pow_eq_one (x := t δ) <|
    DFunLike.congr_fun (Character.exists_pow_eq_one hP.1 ht).choose_spec δ
  refine ⟨{ J with
    φ := J.deck δ, isHom := J.isHom δ, eigenvalue := t δ, incl := J.incl
    injective := J.incl_injective hP ht
    mem_range v := (J.mem_range_incl hP ht v).trans ⟨fun h => h δ, fun h γ => ?_⟩
    equivariant := ?_ }, a, 1, Nat.pos_of_ne_zero fun h => hne (MonoidHom.ext fun γ => ?_), one_pos,
    by simpa [← ha] using IsPrimitiveRoot.orderOf (t δ), fun ζ hζ => ?_⟩
  · obtain ⟨n, hn⟩ := hδ γ
    rw [← hn, ← J.deck.eq_iff.2 (J.deck_eq_one (t.eq_iff.1 hn)), map_pow, map_pow, Units.val_pow_eq_pow_val]
    clear hn
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Subvarieties.intCast_mul, ← mulVec_mulVec, h, mulVec_smul, ih, pow_succ', mul_smul]
  · filter_upwards [J.equivariant, C.eventually_inv_mul_aut_mem ⟨t.ker, ht⟩] with σ h hσ σ' hσ'
    obtain ⟨γ, hγ, h⟩ := h σ' hσ'
    exact ⟨γ, hγ, J.incl_memberAction hP ht ⟨C.continuous_aut σ, fun x => t.eq_iff.2 (hσ x)⟩
      fun x => J.tateClass_eq (h x)⟩
  · rw [h, pow_zero, orderOf_eq_one_iff] at ha
    simpa [ha, eq_comm] using hδ γ
  · rw [Nat.cast_one, one_mul]
    exact J.isLieEigenvalue (hg.trans (J.le_genus hP ht)) δ ζ fun n hn =>
      (hζ.pow_eq_one_iff_dvd n).2 (ha ▸ orderOf_dvd_of_pow_eq_one (by simpa using hn))

end MainClauses.AnabelianReciprocity.ProP.Motives
