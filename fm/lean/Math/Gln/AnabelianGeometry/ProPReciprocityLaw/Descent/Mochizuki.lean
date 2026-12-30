import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.HodgeTate.Galois
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.HodgeTate.Torelli
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Rigid
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Germs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent
open Filter Topology Module Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism AnabelianReciprocityLaw.DeRham

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} {ψ : Character p P} {β : P → ℂ_[p]}

theorem indicator_mem_cohomology (hψ : IsOpen (ψ.ker : Set P)) {n : ℕ} {e : Fin n → P} {b : Fin n → P → ℤ_[p]}
    (dual : IsDualBasis ψ.ker e b) (hβ : IsCharacter ψ.ker β) (eigen : IsEigenclass ψ β) (l : Dual (PadicAlgCl p) ℂ_[p]) :
    (ψ.ker : Set P).indicator (l ∘ β) ∈ cohomology ψ := by
  classical
  have clopen : IsClopen (ψ.ker : Set P) := ⟨ψ.ker.isClosed_of_isOpen hψ, hψ⟩
  refine ⟨⟨continuous_indicator (by simp [clopen.frontier_eq, -MonoidHom.coe_ker]) ?_, fun x hx => Set.indicator_of_notMem hx _,
    fun x hx y hy => ?_⟩, fun γ x => ?_⟩
  · rw [clopen.1.closure_eq]
    refine (IsCharacter.sum (dual.padic (PadicAlgCl p)).2 fun i => l (β (e i))).1.congr fun γ hγ => ?_
    rw [Function.comp_apply, ← (dual.padic ℂ_[p]).eq_sum hβ γ hγ, Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (l _), ← smul_eq_mul _ (l _), ← l.map_smul,
      Algebra.smul_def]
    rfl
  · simp only [Set.indicator_apply, SetLike.mem_coe, hx, hy, mul_mem hx hy, ite_true, Function.comp_apply, hβ.2 x hx y hy, map_add]
  · by_cases hx : ψ x = 1
    · simp [hx, eigen γ x hx]
    · simp [hx]

abbrev localAut {P : Type} [Group P] [TopologicalSpace P] (X : Curve p (PadicAlgCl p) P) (σ : LocalGroup p) : MulAut P :=
  X.aut σ.toRingEquiv

variable (X Y : Curve p (PadicAlgCl p) P)

theorem isLocalAction : IsLocalAction X.E (localAut X) where
  small M := localGalois_le_globalGalois (X.eventually_inv_mul_aut_mem M.toOpenSubgroup)
  lifts s := (eventually_map.1 <| (X.eventually_mem_galois.and ((eventually_all_finset s).2 fun y _ =>
    X.eventually_lift_eq y)).filter_mono localGalois_le_globalGalois).mono fun σ h =>
      ⟨continuousAut _ (X.continuous_aut σ.toRingEquiv), rfl, _, X.lift_algebraMap _ h.1, X.lift_smul _, h.2⟩

variable [RiemannExistence] (hP : IsProSurfaceGroup p g P)
include hP

theorem weightZero_le (hg : 3 ≤ g) (h : ∀ᶠ ψ in generic p P, AgreeProjectively ψ (localGalois p) X.aut Y.aut) :
    weightZero (localAut X) ⊤ ≤ weightZero (localAut Y) ⊤ := by
  obtain ⟨_, _, pencil⟩ := X.exists_isCanonicalPencil (by omega) hP
  obtain ⟨_, _, pencil'⟩ := Y.exists_isCanonicalPencil (by omega) hP
  obtain ⟨B, _, _, _, _, _, _, _, _, _, _, ⟨T⟩⟩ :=
    exists_equivariantTheory (P := P) (X.toCover hP.1 pencil) (Genus.isTateField_padicAlgCl p)
  obtain ⟨B', _, _, _, _, _, _, _, _, _, _, ⟨T'⟩⟩ :=
    exists_equivariantTheory (P := P) (Y.toCover hP.1 pencil') (Genus.isTateField_padicAlgCl p)
  obtain ⟨S, hS, h⟩ := eventually_generic.1 (h.and (hP.eventually_ne_one (by omega)))
  have hX := isLocalAction X
  have hY := isLocalAction Y
  refine fun β hβ => (T'.hasRatio_zero_iff hY (whole P)).1 <| hasRatio_zero_of_generic T.isUnit_sub
    (T'.hasManyForms (hg.trans (Y.le_genus_level hP ⊤))) (algebraMap (PadicAlgCl p) ℂ_[p]) (S := S) (fun y hy => ?_)
    (fun ψ hψ gen β eigen zero => ?_) ((T.hasRatio_zero_iff hX (whole P)).2 hβ)
  · obtain ⟨ε, hε⟩ := hS y hy
    have iso := AddMonoidHomClass.isometry_of_norm _ (norm_padic (p := p) (C := ℂ_[p]))
    exact ⟨fun γ => padic ℂ_[p] (ε γ).toAdd, ⟨(iso.continuous.comp ε.continuous).continuousOn, by simp⟩,
      (map_ne_zero_iff _ iso.injective).2 hε⟩
  let M : OpenNormalSubgroup P := ⟨⟨ψ.ker, hψ⟩, ψ.normal_ker⟩
  have := ψ.ker.quotient_finite_of_isOpen hψ
  obtain ⟨agree, ne⟩ := h ψ hψ gen
  refine (T'.hasRatio_zero_iff hY M).2 (mem_weightZero_of_twist (T.hasWeights hX M) (T'.hasWeights hY M) ?_ ?_
    (fun a γ hγ => (eigen a γ hγ).trans (Algebra.smul_def ..).symm) ((T.hasRatio_zero_iff hX M).1 zero))
  · obtain ⟨f, independent⟩ := exists_linearIndependent_of_le_finrank (hP.finrank_cohomology hψ ne).ge
    obtain ⟨c, ⟨i, hi⟩, zero⟩ := T'.exists_kernel hψ (β := fun i γ => (f i).1 γ • 1) (by rw [Y.genus_eq hP]; omega)
      (fun i => ⟨((f i).2.1.1.smul continuous_const).continuousOn, fun a ha b hb => by rw [(f i).2.1.2.2 a ha b hb, add_smul]⟩)
      fun i a γ _ => by rw [(f i).2.2, mul_smul]
    refine ⟨_, (T'.hasRatio_zero_iff hY M).1 zero, fun a γ _ => by simp [(f _).2.2, mul_smul, Finset.smul_sum], ?_⟩
    contrapose! hi
    refine (forall_dual_apply_eq_zero_iff (PadicAlgCl p) _).1 fun l =>
      Fintype.linearIndependent_iff.1 independent (l ∘ c) (Subtype.ext (funext fun γ => ?_)) i
    by_cases hγ : γ ∈ ψ.ker
    · simpa [mul_comm (l _)] using congrArg l (hi γ hγ)
    · simp [(f _).2.1.2.1 γ hγ]
  · obtain ⟨_, _, dual⟩ := X.exists_isDualBasis hP.1 M.toOpenSubgroup
    filter_upwards [eventually_map.1 agree, eventually_mem_iff (hX.1 M), eventually_mem_iff (hY.1 M)] with σ ⟨c, hc⟩ a b
    refine ⟨algebraMap _ _ c, fun β hβ eigen γ hγ => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff (PadicAlgCl p) _).1 fun l => ?_)⟩
    rw [← Algebra.smul_def, map_sub, map_smul, sub_eq_zero]
    exact (Set.indicator_of_mem ((b γ).1 hγ) (l ∘ β)).symm.trans <|
      (hc _ (indicator_mem_cohomology hψ dual hβ eigen l) γ).trans (congrArg _ (Set.indicator_of_mem ((a γ).1 hγ) _))

theorem frequently_weightZero_le (hg : 2 ≤ g)
    (h : ∃ᶠ V : OpenNormalSubgroup P in atBot, AgreeGenerically p V.toSubgroup (localGalois p) X.aut Y.aut)
    (M : OpenNormalSubgroup P) : ∃ V ≤ M, weightZero (localAut X) V.toSubgroup ≤ weightZero (localAut Y) V.toSubgroup := by
  obtain ⟨ψ, hψ, ne⟩ := (eventually_isOpen_ker.and (hP.eventually_ne_one (by omega))).exists
  obtain ⟨V, h, le, proper⟩ := (h.and_eventually ((eventually_le_atBot M).and (eventually_le_atBot ⟨⟨ψ.ker, hψ⟩, ψ.normal_ker⟩))).exists
  have := compactSpace_of_isOpen V.isOpen'
  have index : 1 < V.toSubgroup.index := Subgroup.one_lt_index_of_ne_top fun e => ne (MonoidHom.ext fun γ => proper (e.ge trivial))
  exact ⟨V, le, fun β hβ => (mem_weightZero_restrict ((isLocalAction Y).1 V)).1 <|
    weightZero_le (P := .of V.toSubgroup) (X.restrict V.toOpenSubgroup) (Y.restrict V.toOpenSubgroup) (hP.of_isOpen (by omega) V.isOpen)
      (Nat.succ_le_succ (Nat.mul_le_mul index (show 1 ≤ g - 1 by omega))) h ((mem_weightZero_restrict ((isLocalAction X).1 V)).2 hβ)⟩

theorem exists_algEquiv (hg : 2 ≤ g)
    (h : ∃ᶠ V : OpenNormalSubgroup P in atBot, AgreeGenerically p V.toSubgroup (localGalois p) X.aut Y.aut) :
    ∃ ε : X.E ≃ₐ[PadicAlgCl p] Y.E, ∀ (γ : P) y, ε (γ • y) = γ • ε y := by
  have := nonempty_openNormalSubgroup P
  obtain ⟨_, _, pencil⟩ := X.exists_isCanonicalPencil hg hP
  obtain ⟨_, _, pencil'⟩ := Y.exists_isCanonicalPencil hg hP
  obtain ⟨B, _, _, _, _, _, _, _, _, _, _, ⟨T⟩⟩ :=
    exists_equivariantTheory (P := P) (X.toCover hP.1 pencil) (Genus.isTateField_padicAlgCl p)
  obtain ⟨B', _, _, _, _, _, _, _, _, _, _, ⟨T'⟩⟩ :=
    exists_equivariantTheory (P := P) (Y.toCover hP.1 pencil') (Genus.isTateField_padicAlgCl p)
  obtain ⟨N, hN, iso⟩ := ((X.eventually_adjoin_polar hg hP pencil).and (X.eventually_isomorphic Y.toUniversalCover hg hP)).exists
  refine (exists_algHom_of_kernels T.toTheory T'.toTheory (N := N) (fun M β => ⟨fun hβ => ?_, fun hβ => ?_⟩) hN).elim iso
  · obtain ⟨V, le, h⟩ := frequently_weightZero_le X Y hP hg h M
    obtain ⟨w, -, -, hw⟩ := T'.exists_ratio M β hβ.1
    rwa [(hw.mono le).unique (T'.tate V) <| (T'.hasRatio_zero_iff (isLocalAction Y) V).2 <|
      h ((T.hasRatio_zero_iff (isLocalAction X) V).1 (hβ.mono le))] at hw
  · obtain ⟨V, le, h⟩ := frequently_weightZero_le Y X hP hg (h.mono fun _ => .symm) M
    obtain ⟨w, -, -, hw⟩ := T.exists_ratio M β hβ.1
    rwa [(hw.mono le).unique (T.tate V) <| (T.hasRatio_zero_iff (isLocalAction X) V).2 <|
      h ((T'.hasRatio_zero_iff (isLocalAction Y) V).1 (hβ.mono le))] at hw

omit hP in
variable (p) in
theorem genericMochizuki : GenericMochizuki p :=
  fun _ P _ _ _ _ _ X Y hg hP => exists_algEquiv (P := .of P) X Y hP hg

end MainClauses.AnabelianReciprocity.ProP.Descent
